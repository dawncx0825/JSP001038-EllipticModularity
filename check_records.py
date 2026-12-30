"""Check build records against this copy of the proof. Does not run Lean."""
from pathlib import Path
import hashlib, json, re, gzip, subprocess, sys

base=Path(__file__).resolve().parent
lean=base/'lean'
logs=base/'logs'
subprocess.run([sys.executable,lean/'reproduce.py','--plan'],check=True,stdout=subprocess.DEVNULL)
sources=json.loads((lean/'sources.json').read_text())
assert len(sources)==302
assert hashlib.sha256((base/'paper/Modularity.pdf').read_bytes()).hexdigest()=='3bd9de152b455f3063d61812695bf1d1aa50c46dbbd83337b85f78cc1cb542f3'
obj=json.loads((logs/'assembled-hashes.json').read_text())
assert sources.keys()==obj.keys()
for n,(s,h) in obj.items():
    assert s==sources[n] and re.fullmatch('[a-f0-9]{64}',h),n
fresh=(logs/'build.log').read_text()
rows=re.findall(r'(?m)^Verified (\S+) ([0-9a-f]{64}) (\d+)$',fresh)
assert len(rows)==len(sources) and {r[0] for r in rows}==sources.keys()
assert '5045d0056413266e57c625dcd7c365b10e377c52' in fresh
nmismatch=[]
for n,h,c in rows:
    if obj[n][1]!=h: nmismatch.append(n)
    s=(lean/(n.replace('.','/')+'.lean')).read_text()
    assert s.count('#print axioms')==int(c),n
print('Local modules',len(rows),'axiom reports',sum(int(r[2]) for r in rows))
print('Local object differences between builds',nmismatch)
assert not nmismatch
original=(logs/'original.log').read_text()
for n in ['Geometry','Solution','CheckJSP']:
    assert 'Replayed '+n+'\n' in fresh
    assert 'replaying '+n+'\n' in original
    assert 'Checking '+n+' '+sources[n] in original
    assert 'Verified '+n+' '+obj[n][1] in original
    for name in re.findall(r'^#print axioms (\S+)',(lean/(n+'.lean')).read_text(),re.M):
        assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in original,name
for report in [fresh,original]:
    assert 'sorryAx' not in report and 'error:' not in report and 'warning:' not in report
    assert "'check_JSP001038' depends on axioms: [propext, Classical.choice, Quot.sound]" in report
counts={m:int(k) for m,k in (line.split('\t') for line in (logs/'counts.tsv').read_text().splitlines())}
assert 'Challenge' not in counts and {'CheckJSP','Geometry','Solution'}<=counts.keys()
expected=f'root check_JSP001038 declarations {sum(counts.values())} modules {len(counts)} axioms #[propext, Classical.choice, Quot.sound]'
assert expected in (logs/'inspect.log').read_text()
print(expected)
table=hashlib.sha256()
seen=set()
with gzip.open(logs/'upstream.tsv.gz','rt') as f:
    for line in f:
        m,s,h=line.strip().split('\t')
        assert m not in seen and re.fullmatch('[a-f0-9]{128}',s+h)
        seen.add(m)
        table.update(f'{m}\t{s}\n'.encode())
assert len(seen)==73078 and 'Challenge' not in seen
assert table.hexdigest()=='cb1c6a9026a40183105a3fce1e3fa98c20615b21da9d49502cdf7cd719f0595f'
print('gln modules',len(seen),'source inventory hash',table.hexdigest())
