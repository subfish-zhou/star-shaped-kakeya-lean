"""Replay an entire rectangular proof cover from raw signed integer dual coefficients and rational geometry."""
from fractions import Fraction as F
from pathlib import Path
from itertools import pairwise
from functools import lru_cache
from time import monotonic
import sys,json
from isoaudit import Audit,Verify,PI0,check_pi
from preciseaudit import Audit as Direct
from auditcover import joined,ext,COST
def run(tag):
 st=monotonic();a=json.loads(Path(tag+'.json').read_text());tar=F(a['target']);low=F(a.get('low',a.get('lowHeight')));top=F(a.get('high',a.get('maxHeight')));assert not a['missing']
 if a.get('strip'):
    from stripcert import check
    check(tar);assert top==F('.27')
 else:assert top==2*tar
 join=joined
 if a.get('strip'):
    from structural import tail
    btail=PI0*tail()
    def join(v,J):
        if J>=btail:return J
        c=min(v,btail);return c+(1-c/btail)*J
 rows=a.get('boxes',a.get('cells'));rows=[(list(map(F,r[0])),r[1],r[2] if len(r)==4 else 1080) for r in rows]
 check_pi();fits=[]
 for f in [Path('iso_basegrid_2160_3200_1_10.json'),*Path('.').glob('strongbase_*.json')]:
    d=json.loads(f.read_text());
    if F(d['H'])==low:fits.append((d.get('floor_e11',d.get('floor',0)*10),str(f),d))
 assert fits;_,_,d=max(fits,key=lambda row:row[0]);assert F(d['H'])==low
 before=Verify(d['N'],d['M'],96,low).replay(d['rows'],d['den']);assert before>=tar
 capfile=min(((F(json.loads(v.read_text())['H']) if 'H' in json.loads(v.read_text()) else F(v.stem.split('_')[-2]+'/'+v.stem.split('_')[-1])),v) for v in [*Path('.').glob('provedbase_*.json'),*Path('.').glob('broad_*.json')] if (F(json.loads(v.read_text())['H']) if 'H' in json.loads(v.read_text()) else F(v.stem.split('_')[-2]+'/'+v.stem.split('_')[-1]))>=top)
 H,f=capfile;d=json.loads(f.read_text());after=Verify(d.get('N',1080),d.get('M',1600),96,H).replay(d['rows'],d['den']);outside=join(after,ext(F('1.7'),low));assert outside>=tar and 5*PI0/72>tar
 levels=sorted({low,top,*[q for r,_,n in rows for q in r[2:4]]});assert levels[0]==low and levels[-1]==top
 for t,h in pairwise(levels):
    pieces=sorted((x[0],x[1]) for x,_,n in rows if x[2]<=t and h<=x[3]);last=F('.5')
    for l,r in pieces:
        assert l<=last and l<r and F('.5')<=l<r<=F('1.7');last=max(last,r)
    assert last==F('1.7')
 items={}
 for r,file,n in rows:
    a,b,t,h=r;d=json.loads(Path(file).read_text());a0,b0,t0,h0=map(F,d[:4]);assert a0<=a<b<=b0 and t0<=t<h<=h0;items[(h0,n,file)]=(a0,b0,t0)
 cost={};prev=None;best=F(2)
 print('base',float(before),'general',float(after),'exterior',float(outside),'boxes',len(rows),'unique',len(items),flush=True)
 for j,((h,n,file),(a,b,t)) in enumerate(sorted(items.items())):
    if (h,n)!=prev:
        if prev:
            Audit.cap.cache_clear();Audit.inside.cache_clear()
        o=Audit(n,n*40//27,96,h);prev=(h,n)
    d=json.loads(Path(file).read_text());v=join(o.replay2(d[4],10**12,(a,b,t)),ext(a,t))
    if v<tar:
        # The direct residual and isotonic residual are independently valid dual evaluations.
        v=max(v,join(Direct(n,n*40//27,96,h).replay2(d[4],10**12,(a,b,t)),ext(a,t)))
    assert v>=tar,(file,float(v),float(tar));cost[file]=int(v*COST//1);best=min(best,v)
    if j%30==0:print('verified',j,'min',float(best),'time',round(monotonic()-st,1),flush=True)
 out={'target':str(tar),'valid':True,'boxes':len(rows),'unique':len(items),'small':str(int(before*COST//1)),'general':str(int(after*COST//1)),'exterior':str(int(outside*COST//1)),'minimum_box':str(int(best*COST//1)),'cost':cost}
 Path('verified_'+tag+'.json').write_text(json.dumps(out,separators=(',',':')));print('FINAL',tag,out['target'],out['minimum_box'],round(monotonic()-st,1),flush=True)
if __name__=='__main__':run(sys.argv[1])
