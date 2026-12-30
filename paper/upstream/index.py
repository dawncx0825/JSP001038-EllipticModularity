"""Build the offline companion and audit the manuscript links, using pypdf."""
from html import escape as esc
from pathlib import Path
from urllib.parse import unquote
from zipfile import ZipFile
from hashlib import sha256
import re
import pypdf
base=Path(__file__).resolve().parent
paper=base.parent
root='https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/'
pdf=paper/'Modularity.pdf'
src=(paper/'Modularity.typ').read_text()
reader=pypdf.PdfReader(pdf)
pages=src.split('#pagebreak()')
assert len(pages)==len(reader.pages)==13
refs=[]
for i,(page,typ) in enumerate(zip(reader.pages,pages),1):
    title=re.search(r'^= (.+)$',typ,re.M)[1]
    assert len(page.extract_text())>1800
    links={unquote(x.get_object().get('/A',{}).get('/URI','')) for x in page.get('/Annots',[])}
    outputs={s[len(root):] for s in links if s.startswith(root) and '#L' in s}
    pattern=r'(?:#src\((\d+),(\d+)\)|#link\(gln\+"([^"]+\.lean)#L(\d+)-L(\d+)"\))\[([^\]]+)\]'
    group=[]
    for x,y,path,a,b,label in re.findall(pattern,typ):
        path=path or 'Challenge.lean'
        a,b=int(a or x),int(b or y)
        key=f'{path}#L{a}-L{b}'
        group.append((path,a,b,key,label.strip(chr(96))))
    assert outputs=={r[3] for r in group},(i,outputs.symmetric_difference({r[3] for r in group}))
    refs.append((i,title,group))
html=['''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>JSP-001038 · Proof index</title>
<style>
body{max-width:1080px;margin:auto;padding:1.5rem;font:16px/1.55 system-ui;color:#162e43}
a{color:#135e82}header{border-bottom:3px solid #17735b;padding-bottom:1em}
h1,h2{font-family:Georgia,serif}h2{margin-top:2em}small{color:#416274}
summary{cursor:pointer;padding:.75em 0}summary:hover{background:#eff6f8}
details{border-bottom:1px solid #d0dce2}pre{font:13px/1.65 monospace;white-space:pre-wrap;overflow-wrap:anywhere}
.line{display:block;padding-left:5em;text-indent:-4.5em}.n{color:#546776;user-select:none;display:inline-block;text-indent:0;width:4.5em}
.hi{background:#e0f4ed}.def{background:#eef1f4}nav{display:flex;gap:.8em;flex-wrap:wrap}code{overflow-wrap:anywhere}
</style><header id="top"><small>JSP-001038 &nbsp; / &nbsp; constantterm/gln &nbsp; / &nbsp; 9924a353</small>
<h1>Proof index for the elliptic curve argument</h1>
<p>Open a row for the original Lean source. Green marks the cited range inside a complete source file. Grey shows a definition excerpt from Challenge.lean, which is never used here as a proof. The section links open the accompanying paper. The paper supplies the rank-two arguments and cohomological calculations.</p>
<p>Upstream text by the authors of constantterm/gln, under the Apache License 2.0. Line numbers, highlighting and excerpts added here. This companion does not run Lean. <a href="#license">License</a> · <a href="selection.zip">Original files</a> · <a href="../Modularity.pdf">PDF</a></p><nav>''']
html += [f'<a href="#s{i}">§{i}</a>' for i,t,g in refs]
html.append('</nav></header>')
proofs=defs=0
with ZipFile(base/'gln-9924a353.zip') as z,ZipFile(base/'selection.zip') as small:
    for i,t,g in refs:
        html.append(f'<h2 id="s{i}"><a href="../Modularity.pdf#page={i}">{i}. {esc(t)}</a></h2>')
        if not g: html.append('<p>See the statement, calculations or classical sources in the paper. No gln line citation in this section.</p>')
        for name,a,b,key,label in g:
            definition=name=='Challenge.lean'
            data=z.read(name)
            if not definition:
                assert data==small.read(name)
                proofs+=1
            else: defs+=1
            lines=data.decode().splitlines()
            assert 1<=a<=b<=len(lines),(name,a,b)
            tag='Definition' if definition else 'Source'
            html.append(f'<details><summary><small>{tag} · {a}–{b}</small> &nbsp; {esc(label)}</summary>')
            html.append(f'<a href="{esc(root+key)}"><code>{esc(name)}</code></a>')
            def block(lo,hi,kind):
                html.append('<pre>')
                for n in range(lo,hi+1):
                    html.append(f'<span class="line {kind}"><span class="n">{n}</span>{esc(lines[n-1])}</span>')
                html.append('</pre>')
            if not definition and a>1:
                html.append('<details><summary>Preceding lines</summary>')
                block(1,a-1,'')
                html.append('</details>')
            block(a,b,'def' if definition else 'hi')
            if not definition and b<len(lines):
                html.append('<details><summary>Remaining lines</summary>')
                block(b+1,len(lines),'')
                html.append('</details>')
            html.append('</details>')
        html.append('<small><a href="#top">Back to index</a></small>')
    html.append('<details id="license"><summary>Apache License 2.0</summary><pre>'+esc(small.read('LICENSE').decode())+'</pre></details></html>')
out=base/'Proofs.html'
out.write_text(''.join(html).replace('</details>','</details>\n')+'\n')
print('Link inspection of the submitted PDF with pypdf.')
print('Pages:',len(pages),'Upstream source ranges:',proofs,'Definition ranges:',defs)
print('PDF links match manuscript by page. Line ranges checked against the pinned archive.')
print('Document integrity only. No Lean verification inferred.')
for f in [pdf,paper/'Modularity.typ',base/'selection.zip',out]:
    print(sha256(f.read_bytes()).hexdigest(),f.name)
for i,t,g in refs:
    for name,a,b,key,label in g: print(i,key)
