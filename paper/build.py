"""Build the paper and both figures from the adjacent Markdown manuscript.

Python 3.12 with ReportLab, pypdf and standard Windows Cambria/Calibri fonts.
Only the math commands and Markdown features used in this version are supported.
"""
from reportlab.pdfgen import canvas
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase.pdfmetrics import registerFont,stringWidth,getFont
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from pathlib import Path
from pypdf import PdfReader
import os
import re
import time
start=time.process_time()
here=Path(__file__).resolve().parent
source=(here/'manuscript.md').read_text(encoding="utf-8")
if not __debug__:
    raise SystemExit('Run without optimization to enable the layout checks')
fontdir=Path(os.environ.get('PAPER_FONTS','C:/Windows/Fonts'))
for k,v in dict(R='cambria.ttc',I='cambriai.ttf',B='cambriab.ttf',Sans='calibri.ttf',SB='calibrib.ttf').items():
    registerFont(TTFont(k,str(fontdir/v)))
W,H=A4
l=57
r=W-l
w=r-l
ink='#172634'
navy='#102F47'
green='#00685E'
muted='#465F73'
rule='#B3C9C9'
fout=here/'primitive-words-fixed-count.pdf'
os.environ['SOURCE_DATE_EPOCH']='1797638400'
cv=canvas.Canvas(str(fout),pagesize=A4,invariant=1,pageCompression=1)
cv.setCreator("Alext512's Research Lab | OpenAI Codex | ReportLab")
cv.setTitle(source.splitlines()[0][2:])
cv.setAuthor('OpenAI Codex')
cv.setSubject('Context-free grammars for primitive words and signed cyclic lists')
cv.setKeywords('primitive words, context-free languages, fixed counts, Lean 4')


def write(x,y,s,font,size,color=ink,align='left',sp=0):
    assert all(ord(c) in getFont(font).face.charToGlyph for c in s),(s,font)
    length=stringWidth(s,font,size)+max(0,len(s)-1)*sp
    if align=="right": x-=length
    if align=="center": x-=length/2
    t=cv.beginText(x,y)
    t.setFillColor(HexColor(color))
    t.setFont(font,size)
    t.setCharSpace(sp)
    t.textOut(s)
    t.setCharSpace(0)
    cv.drawText(t)
    return x+length


def line(x1,y,x2,color,sw):
    cv.setStrokeColor(HexColor(color))
    cv.setLineWidth(sw)
    cv.line(x1,y,x2,y)


def math(src,sz,dy=0):
    src=src.replace(r'\{','{').replace(r'\}','}').replace(r'\,','¤').replace("'",'′')
    src=src.replace(r'\mathcal F','ℱ')
    repl={'notin':'∉', 'cap':'∩', 'setminus':'∖', 'star':'∗', 'epsilon':'ε',
          'Delta':'Δ', 'prod':'∏', 'cdots':'⋯', 'in':'∈', 'subseteq':'⊆',
          'quad':'§', 'qquad':'§', 'to':'→', 'ldots':'…', 'Longrightarrow':'⇒',
          'ge':'≥', 'le':'≤', 'ell':'ℓ', 'sum':'∑', 'left':'', 'right':'', 'ne':'≠'}
    src=re.sub(r'\\([A-Za-z]+)',lambda m:repl[m.group(1)],src)
    assert '\\' not in src,src
    src=src.replace(' ','').replace('-','−')
    t=[]
    p=0
    while p<len(src):
        c=src[p]
        p+=1
        if c in '^_':
            if src[p]=='{':
                p+=1
                a=p
                d=1
                while d:
                    if src[p]=='{':d+=1
                    if src[p]=='}':d-=1
                    p+=1
                part=src[a:p-1]
            else:
                part=src[p]
                p+=1
            g=math(part,sz*.73,dy+sz*(.47 if c=='^' else -.24))
            if c=='_' and p<len(src) and src[p]=='^':
                p+=1
                if src[p]=='{':
                    end=src.index('}',p+1)
                    upper=math(src[p+1:end],sz*.73,dy+sz*.50)
                    p=end+1
                else:
                    upper=math(src[p],sz*.73,dy+sz*.50)
                    p+=1
                t.extend(upper)
                t.append(('',"R",sz,dy,-sum(x[-1] for x in upper)))
                g.append(('',"R",sz,dy,max(0,sum(x[-1] for x in upper)-sum(x[-1] for x in g))))
            t.extend(g)
            t.append(('',"R",sz,dy,sz*.055))
            continue
        italic=c.isalpha() and c not in 'Δℱℓ'
        font='I' if italic else 'R'
        gap=sz*(.16 if c in '=<>≥≤∈∉→⇒⊆≠' else .092 if c in '+−' and p>1 and src[p-2] not in '({=' else 0)
        if c=='¤':
            t.append(('','R',sz,dy,.17*sz))
            continue
        if c=='§':
            t.append(('','R',sz,dy,sz*1.65))
            continue
        if c in ('∑','∏'):gap=.03*sz
        if c=='′':gap=.005*sz
        if gap:t.append(('',"R",sz,dy,gap))
        t.append((c,font,sz,dy,stringWidth(c,font,sz)))
        if gap:t.append(('',"R",sz,dy,gap))
        if c==',':t.append(('',"R",sz,dy,sz*.13))
    return t
def width(g):return sum(x[-1] for x in g)


def writegroup(x,y,g,color=ink):
    for st,ft,sz,dy,wi in g:
        if st:write(x,y+dy,st,ft,sz,color)
        x+=wi
    return x


def words(src,sz):
    links=[]
    def reg(m):
        links.append(m.group(2))
        return ' '.join('~'+str(len(links)-1)+v for v in m.group(1).split())
    src=re.sub(r'\[([^\]]+)\]\(([^)]+)\)',reg,src)
    assert len(links)<10
    src=re.sub(r'\*\*(.*?)\*\*',lambda m:' '.join('!'+v for v in m.group(1).split()),src)
    src=re.sub(r'\*(.*?)\*',lambda m:' '.join('%'+v for v in m.group(1).split()),src)
    res=[]
    for t in re.findall(r'(?:[^ $\n]|\$[^$]+\$)+',src):
        ft='R'
        url=None
        if t[0] in '!%~':
            ft={'!':'B','%':'I','~':'I'}[t[0]]
            if t[0]=='~':
                url=links[int(t[1])]
                t=t[2:]
            else:
                t=t[1:]
        group=[]
        for ix,part in enumerate(t.split('$')):
            if ix%2:
                group+=math(part,sz*1.015)
            elif part:
                group.append((part,ft,sz,0,stringWidth(part,ft,sz)))
        res.append((group,url,width(group)))
    return res


def lines(tokens,space):
    n=len(tokens)
    best=[(1e12,0)]*n+[(0,n)]
    for i in range(n-1,-1,-1):
        d=-space
        for j in range(i,n):
            d+=space+tokens[j][2]
            if d>w:break
            cost=best[j+1][0]+((w-d)**2 if j<n-1 else max(0,100-d)**2*.54)
            best[i]=min(best[i],(cost,j+1))
    i=0
    while i<n:
        j=best[i][1]
        assert j>i
        yield tokens[i:j]
        i=j


def figure(name,top,draw):
    # Shared paths for the manuscript SVGs and the typeset figures.
    from xml.sax.saxutils import escape
    h=236 if name=='triples' else 150
    if not draw:return h
    ochre='#9C4B13'
    svg=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{w*1.35:.1f}" height="{h*1.35:.1f}" viewBox="0 0 {w:.2f} {h}">']
    def poly(pts,color,sz=1.6,fill=None):
        p=cv.beginPath()
        p.moveTo(l+pts[0][0],top-pts[0][1])
        for x,y in pts[1:]: p.lineTo(l+x,top-y)
        if fill:
            cv.setFillColor(HexColor(fill))
            p.close()
        cv.setLineWidth(sz)
        cv.setStrokeColor(HexColor(color))
        cv.drawPath(p,stroke=int(sz>0),fill=int(bool(fill)))
        tag='polygon' if fill else 'polyline'
        pts=' '.join(f'{x:.3f},{y:.3f}' for x,y in pts)
        svg.append(f'<{tag} stroke="{color}" stroke-width="{sz}" fill="{fill or "none"}" points="{pts}"/>')
    def label(x,y,msg,c=navy,sz=11.2,center=False,bold=False):
        write(l+x,top-y,msg,'SB' if bold else 'Sans',sz,c,'center' if center else 'left')
        align='middle' if center else 'start'
        svg.append(f'<text x="{x}" y="{y}" text-anchor="{align}" font-size="{sz}" font-weight="{700 if bold else 400}" font-family="Calibri, sans-serif" fill="{c}">{escape(msg)}</text>')
    poly([(0,0),(w,0),(w,h),(0,h)],rule,0,'#F3F8F9')
    blue='#245887'
    def rect(x,y,width,height,c):
        poly([(x,y),(x+width,y),(x+width,y+height),(x,y+height)],c,0,c)
    if name=='triples':
        import ast
        desc=source.split('![Rows ')[1].split('](triples.svg)')[0]
        grid=desc.split('.')[0].split(', ')
        table=ast.literal_eval(desc.split('through I are ')[1].rstrip('.'))
        key=dict(zip('ABCDEFGHI',table,strict=True))
        assert len(grid)==5 and all(len(row)==7 for row in grid)
        assert all(len(triple)==3 and max(triple)==2 and sum(triple)==0 and all(triple) for triple in key.values())
        for row in grid+list(zip(*grid)):
            assert all(sum(key[x][c] for x in row)==0 for c in range(3))
        label(18,23,'FIVE BY SEVEN   /   VECTOR ENTRIES',green,10.6,False,True)
        label(319,23,'KEY   /   DOUBLED VALUES',green,10.6,False,True)
        for a,row in enumerate(grid):
            for j,letter in enumerate(row):
                x=18+40*j
                y=37+33*a
                rect(x,y,38,31,'#D6E8ED' if a%2==0 else '#E4EFF0')
                label(x+19,y+21,letter,navy,14,True,True)
        for a,(letter,triple) in enumerate(key.items()):
            y=50+19.2*a
            label(320,y,letter,blue,12.4,False,True)
            for j,value in enumerate(triple):
                label(361+38*j,y,str(value).replace('-','−'),navy,12.4,True)
        label(18,222,'Each line sums to the zero vector.',muted,11.3)
    else:
        assert name=='translate'
        label(16,19,'THREE TRANSLATES   /   EXAMPLE IN SECTION 17',green,10.5,False,True)
        from math import pi,cos,sin
        left=119
        wid=(w-left-15)/6
        for k in range(6):
            x=left+k*wid
            label(x+wid/2,36,'Block '+str(k),navy,10.1,True,True)
            rect(x+1,41,wid-2,76,'#F9E3D0' if k%3==1 else '#DBEBEA')
        for i,desc in enumerate(['Original pair','Shift by 20','Shift by 40']):
            y=54+25*i
            label(15,y+4,desc,navy if i!=1 else green,11.7,False,i==1)
            for v in [(10*i)%30,(6+10*i)%30]:
                x=left+(v+.5)*wid/5
                col=ochre if (v//5)%3==1 else green
                poly([(x+3.9*cos(j*pi/8),y+3.9*sin(j*pi/8)) for j in range(16)],col,0,col)
        label(15,137,'Each dot marks a small block. Only the middle pair avoids both open blocks in orange.',muted,11.3)
    svg.append('</svg>')
    (here/(name+'.svg')).write_bytes(('\n'.join(svg)+'\n').encode())
    return h


def renderpage(n,part,sz,lead,sep,draw):
    header,body=part.strip().split('\n\n',1)
    head=header.split('. ',1)[1]
    if draw:
        cv.bookmarkPage('s'+str(n))
        cv.addOutlineEntry(head,'s'+str(n))
        end=write(l,H-39,"ALEXT512'S RESEARCH LAB   /   FORMAL LANGUAGES",'SB',9,green,sp=1.05)
        assert end < r-118
        write(r,H-39,'19 DECEMBER 2026','Sans',9,muted,'right',sp=.55)
        line(l,H-50,r,rule,.65)
        line(l,52,r,rule,.65)
        write(l,34,'Primitive words at every fixed separator count','Sans',9.4,muted)
        write(r,34,f'{n}   /   {len(pages)}','SB',9.8,green,'right')
    y=H-84
    if n==1:
        if draw:
            title=source.splitlines()[0][2:]
            write(l,y,title,"B",min(24,w/stringWidth(title,"B",1)),navy)
            write(l,y-20,source.splitlines()[2],"Sans",11.4,green)
        y-=48
    if draw:
        write(l,y,f'{n:02d}','SB',13 if n==1 else 16,green)
        write(l+27,y,head,'SB' if n==1 else 'B',14.2 if n==1 else min(20.3,(w-27)/stringWidth(head,'B',1)),navy)
    y-=24 if n==1 else 29
    ref=False
    for para in body.strip().split('\n\n'):
        if para.startswith('!['):
            name=para.split('](')[1].split('.')[0]
            y-=figure(name,y+5,draw)+sep+6
        elif para.startswith('$'):
            expr=para.strip('$').strip()
            tag=''
            if r'\tag' in expr:
                expr,tag=expr.strip().split(r'\tag')
                tag='('+tag.strip('{}')+')'
            g=math(expr,sz*1.11)
            assert width(g)<w-(40 if tag else 0),(expr,width(g),w)
            if draw:
                writegroup(l+(w-width(g))/2,y-2,g,navy)
                if tag: write(r-3,y-2,tag,'R',sz*.95,muted,'right')
            y-=lead+sep+3.5
        elif para.startswith('###'):
            ref=True
            y-=4
            if draw:write(l,y,para[4:],"SB",12.5,green)
            y-=17
        else:
            v=sz if not ref else sz*.94
            sp=stringWidth(' ','R',v)*1.055
            for ln in lines(words(para,v),sp):
                x=l
                if draw:
                    for gr,url,wi in ln:
                        writegroup(x,y,gr,green if url else ink)
                        if url:cv.linkURL(url,(x,y-2.5,x+wi,y+v*.85),relative=0,thickness=0)
                        x+=wi+sp
                y-=lead*(.914 if ref else 1)
            y-=sep
    if draw:cv.showPage()
    return y+lead+sep
pages=source.split('\n## ')[1:]
for n,part in enumerate(pages,1):
    size=12.8
    lead=17.3
    sep=7.1
    pos=renderpage(n,part,size,lead,sep,False)
    while pos<75:
        if sep>5.6:sep-=.25
        elif lead>size*1.25:lead-=.15
        else:
            size-=.12
            assert size>=10.5, (n, pos)
        pos=renderpage(n,part,size,lead,sep,False)
    while pos>109 and lead<19.5:
        lead+=.13
        sep+=.18
        pos=renderpage(n,part,size,lead,sep,False)
    bottom=renderpage(n,part,size,lead,sep,True)
    print(f'Section {n:02d}   bottom baseline {bottom:.2f} pt')
cv.save()
doc=PdfReader(fout)
assert len(doc.pages)==len(pages)==18
assert doc.metadata.author=='OpenAI Codex'
assert doc.metadata.creator.startswith("Alext512's Research Lab")
actual={ann.get_object()['/A']['/URI'] for page in doc.pages for ann in page.get('/Annots',[])}
assert actual==set(re.findall(r'\]\((https?://[^)]+)\)',source))
assert len(doc.outline)==18
assert all('�' not in page.extract_text() for page in doc.pages)
assert all('\\' not in page.extract_text() for page in doc.pages)
assert '∩' in doc.pages[0].extract_text()
assert '∉' in doc.pages[4].extract_text()
assert 'FIVE BY SEVEN' in doc.pages[9].extract_text()
assert 'THREE TRANSLATES' in doc.pages[14].extract_text()
assert 'denominators' in doc.pages[16].extract_text()
assert 'fixed_grammar' in doc.pages[17].extract_text()
print('CPU',time.process_time()-start)
print([len(page.extract_text()) for page in doc.pages])
print('bytes',fout.stat().st_size)
