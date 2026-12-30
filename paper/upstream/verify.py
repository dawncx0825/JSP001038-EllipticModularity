"""Offline file and Git tree comparison. Does not invoke Lean or execute the upstream code."""
import hashlib, re, sys, zipfile
from pathlib import Path
base=Path(__file__).resolve().parent
commit="9924a353b78b2920c20fdf585ae0e302d6206451"
def oid(kind,data):
    return hashlib.sha1(kind+b" "+str(len(data)).encode()+b"\0"+data).digest()
def check(ok,description):
    if not ok: raise ValueError(description)
def treeid(d):
    chunks=[]
    for k in sorted(d, key=lambda n:n+(b"/" if isinstance(d[n],dict) else b"")):
        v=d[k]
        chunks.append((b"40000 "+k+b"\0"+treeid(v)) if isinstance(v,dict) else b"100644 "+k+b"\0"+v)
    return oid(b"tree",b"".join(chunks))
raw=(base/"commit.txt").read_bytes()
check(oid(b"commit",raw).hex()==commit,'commit')
tree={}; files=0; deps={}
with zipfile.ZipFile(sys.argv[1] if len(sys.argv)>1 else base/"gln-9924a353.zip") as z:
    for m in z.infolist():
        if m.is_dir(): continue
        f=m.filename
        parts=f.encode().split(b"/")
        node=tree
        for v in parts[:-1]: node=node.setdefault(v,{})
        check(parts[-1] not in node,f)
        data=z.read(m)
        node[parts[-1]]=oid(b"blob",data)
        files+=1
        if f.endswith(".lean"):
            deps[f[:-5].replace("/",".")]=re.findall(r"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+(?:all[ \t]+)?([^ \n\t\r]+)",data.decode())
    if (base/"selection.zip").exists():
        with zipfile.ZipFile(base/"selection.zip") as small:
            for name in small.namelist(): check(small.read(name)==z.read(name),name)
            print('Byte-identical files in selection:',len(small.namelist()))
root=treeid(tree).hex()
check(raw.startswith(('tree '+root+'\n').encode()),'tree')
print('Commit',commit)
print('Tree',root)
print('All files',files,'Lean files',len(deps))
print('Textual import index only, not an elaboration or kernel check.')
for target in ('Results.Main','Results.All','Results.AllFields.WeilDeligne.LocalGlobalCompatibility','Results.Clauses.AbelianVarieties.AbstractNumberField.FromModel'):
    seen=set();todo=[target];others=set()
    while todo:
        m=todo.pop()
        if m in seen: continue
        if m not in deps: others.add(m);continue
        seen.add(m);todo.extend(deps[m])
    print(target, len(seen),'local modules; Challenge reachable:', 'Challenge' in seen,'external roots:',sorted({s.split('.')[0] for s in others})[:14])
