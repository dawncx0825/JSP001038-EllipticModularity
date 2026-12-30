"""Check the source manifest and compile the proof against the pinned gln tree.
Python 3.11+, Linux, Lean 4.34.1. Run in the directory of this script.
"""
import argparse, concurrent.futures as cf, hashlib, json, os, re, subprocess as sp
from pathlib import Path
from graphlib import TopologicalSorter

gln_commit = '9924a353b78b2920c20fdf585ae0e302d6206451'
gln_tree = '67b01c7c25b2ab0d38bded4db7c131a31dd541ce'
lean_commit = '5045d0056413266e57c625dcd7c365b10e377c52'
here = Path(__file__).resolve().parent
os.chdir(here)
def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def rel(m, suffix):
    if not re.fullmatch(r'\w+(\.\w+)*',m):
        raise ValueError(m)
    return Path(m.replace('.','/')+suffix)

def source_plan():
    files=json.loads(Path('sources.json').read_text())
    graph,external={},set()
    def visit(m):
        if m not in files:
            external.add(m)
            return
        if m in graph:
            return
        p=rel(m,'.lean')
        if digest(p)!=files[m]:
            raise ValueError(p)
        s=p.read_text()
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|Test\d+|Preview)\b',s):
            raise ValueError(p)
        names=re.findall(r'(?m)^import (\S+)$',s)
        graph[m]=[n for n in names if n in files]
        for n in names:
            visit(n)
    visit('CheckJSP')
    if graph.keys()!=files.keys() or sorted(external)!=json.loads(Path('imports.json').read_text()):
        raise ValueError('Import graph changed')
    roots=sorted(n for n in external if n.split('.')[0]!='Mathlib')
    if (len(graph),len(roots))!=(302,32):
        raise ValueError('Unexpected dependency count')
    print('Sources verified',len(graph),'gln roots',len(roots),flush=True)
    return graph,roots

def git(root,*args):
    return sp.check_output(['git',*args],cwd=root,text=True).strip()

def upstream(root,roots):
    if git(root,'rev-parse','HEAD')!=gln_commit or git(root,'rev-parse','HEAD^{tree}')!=gln_tree:
        raise ValueError('Wrong gln revision')
    if git(root,'status','--porcelain','--untracked-files=normal'):
        raise ValueError('Use a clean gln checkout')
    env=os.environ.copy()
    env.pop('LEAN_PATH',None)
    def lake(*args):
        sp.run(['lake',*args],check=True,cwd=root,env=env)
    lake('exe','cache','get')
    manifest=json.loads((root/'lake-manifest.json').read_text())
    for pkg in manifest['packages']:
        base=root/manifest['packagesDir']/pkg['name']
        if git(base,'rev-parse','HEAD')!=pkg['rev']:
            raise ValueError(pkg['name'])
    lake('build','+Mathlib:olean',*['+'+m+':olean' for m in roots])
    paths=sp.check_output(['lake','env','printenv','LEAN_PATH'],cwd=root,env=env,text=True).strip()
    return [(root/p).resolve() for p in paths.split(os.pathsep) if p]

def verify(m,out,env,replay):
    p=rel(m,'.lean')
    obj=out/rel(m,'.olean')
    obj.parent.mkdir(exist_ok=True,parents=True)
    log=out/(m+'.log')
    r=sp.run(['lean','-j2','-DwarningAsError=true','-o',str(obj),str(p)],
             stdout=sp.PIPE,stderr=sp.STDOUT,text=True,env=env)
    log.write_text(r.stdout)
    if r.returncode or not obj.is_file():
        print(r.stdout,flush=True)
        raise RuntimeError(m)
    names=re.findall(r"(?m)^#print axioms (\S+)",p.read_text())
    found=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",r.stdout)
    if [n for n,_ in found]!=names or 'sorryAx' in r.stdout:
        raise ValueError(log)
    for n,s in found:
        if not {a.strip() for a in s.split(',')} <= {'propext','Classical.choice','Quot.sound'}:
            raise ValueError((n,s))
    if replay or m in {'Geometry','Solution','CheckJSP'}:
        with log.open('a') as f:
            sp.run(['leanchecker','-v',m],env=env,stdout=f,stderr=sp.STDOUT,check=True)
        print('Replayed',m,flush=True)
    print('Verified',m,digest(obj),len(found),flush=True)

def main():
    parser=argparse.ArgumentParser()
    source=parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--plan',action='store_true')
    source.add_argument('--gln',type=Path,help='Clean checkout at '+gln_commit)
    source.add_argument('--prebuilt',action='store_true',help='Trust a previously checked upstream LEAN_PATH')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--replay-all',action='store_true')
    parser.add_argument('--out',type=Path,default=Path('build'))
    args=parser.parse_args()
    graph,roots=source_plan()
    plan=TopologicalSorter(graph)
    plan.prepare()
    if args.plan:
        print('\n'.join(roots))
        return
    version=sp.check_output(['lean','--version'],text=True).strip()
    if lean_commit not in version:
        raise ValueError(version)
    print(version,flush=True)
    if args.prebuilt:
        libs=[Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    else:
        libs=upstream(args.gln.resolve(),roots)
    for n in roots:
        if not any((p/rel(n,'.olean')).is_file() for p in libs):
            raise FileNotFoundError(n)
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join(str(p) for p in [out,*libs])
    env['LEAN_NUM_THREADS']='2'
    active={}
    with cf.ThreadPoolExecutor(args.jobs) as pool:
        while plan.is_active():
            for n in plan.get_ready():
                active[pool.submit(verify,n,out,env,args.replay_all)]=n
            for future in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
                future.result()
                plan.done(active.pop(future))
    print((out/'Solution.log').read_text(),(out/'CheckJSP.log').read_text())

if __name__=='__main__':
    main()
