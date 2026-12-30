"""Produce or unpack a plain text transcript of the Lean project on MathDB.
Run with Python 3.11 or later. Extraction only writes files. It never runs them.
"""
from pathlib import Path, PurePosixPath
import argparse, hashlib, re

header = """JSP-001038 | Lean sources | Xiru An (Dawn), with OpenAI Codex

This plain text attachment contains the entire local Lean project.
The imported constantterm/gln repository is pinned in lake-manifest.json.
See CheckJSP.lean for the theorem and REPRODUCE.md for the build.
Each file starts after a line giving its SHA-256, UTF-8 byte count and path.
A single separator newline follows the indicated bytes.

Use the script at the pinned GitHub revision to extract into an empty directory.
python3 transcript.py unpack JSP001038-Lean.txt extracted
""".encode()
marker = b'===== JSP001038 FILE '
allowed = {'lean-toolchain','GLN-LICENSE','lakefile.toml','flath-audit.txt','imports.json',
           'sources.json','origin.json','lake-manifest.json','REPRODUCE.md','STATEMENT.md',
           'SOURCES.md','reproduce.py'}

def valid(path):
    p=PurePosixPath(path)
    return (not p.is_absolute() and '..' not in p.parts and str(p)==path and
        (path in allowed or re.fullmatch(r'[A-Za-z0-9_]+(?:/[A-Za-z0-9_]+)*\.lean',path)))

def pack(root,output):
    paths=[p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file()]
    paths=sorted(p for p in paths if valid(p))
    if len(paths)!=303+len(allowed) or not allowed.issubset(paths):
        raise ValueError('Check the exported project')
    with output.open('xb') as stream:
        stream.write(header)
        for p in sorted(paths,key=lambda p:(p not in ['CheckJSP.lean','Solution.lean','REPRODUCE.md'],p)):
            b=(root/p).read_bytes()
            b.decode('utf-8')
            stream.write(marker+f'{hashlib.sha256(b).hexdigest()} {len(b)} {p}\n'.encode())
            stream.write(b+b'\n')

def unpack(source,root):
    root.mkdir(parents=True,exist_ok=False)
    with source.open('rb') as stream:
        if stream.read(len(header))!=header: raise ValueError('Unrecognized transcript')
        while line:=stream.readline():
            if not line.startswith(marker): raise ValueError(line[:80])
            h,size,p=line[len(marker):].decode().strip().split()
            if not valid(p) or not 0<=int(size)<4000000: raise ValueError(p)
            data=stream.read(int(size))
            if hashlib.sha256(data).hexdigest()!=h or stream.read(1)!=b'\n':
                raise ValueError(p)
            dest=root/p
            dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open('xb') as f: f.write(data)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['pack','unpack'])
    parser.add_argument('source',type=Path)
    parser.add_argument('destination',type=Path)
    args=parser.parse_args()
    (pack if args.mode=='pack' else unpack)(args.source,args.destination)
