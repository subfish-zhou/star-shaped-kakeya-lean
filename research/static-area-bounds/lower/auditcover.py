"""Replay and validate coverage of the whole physical parameter range for a proposed rational lower bound."""
from preciseaudit import Verify,Audit,PI0,check_pi
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from itertools import pairwise
from collections import defaultdict
import hashlib,json,sys,time,os
COST=10**10
def ext(x,t):
 if x<=1:return F(0)
 if x<=2:return t*(x-1)**2/(2*x)
 return t/2*(1-1/(x*(x-1)))
def joined(v,J):
 B=5*PI0/72
 if J>=B:return J
 c=min(v,B);return c+(1-c/B)*J
def choose(files,threshold):
 tables=[];data={}
 for f in files:
    s=Path(f).read_bytes();a,b,t,h,rows=json.loads(s);a,b,t,h=map(F,(a,b,t,h));key=hashlib.sha256(s).hexdigest()
    tables.append((t,h,a,b,key,str(f)));data[key]=rows
 hset=sorted(set(q for row in tables for q in row[:2]))
 start=F('.10');end=2*threshold
 levels=sorted({start,end,*[x for x in hset if start<x<end]})
 active=[r for r in tables if r[0]<end and r[1]>start and r[2]<F('1.7') and r[3]>F('.5')]
 return active,data,levels
def check(target,recache=False):
 st=time.monotonic();target=F(target);check_pi();generalH=max(2*target,F('.292'));smallH=F('.10')
 path=Path(f'provedbase_{generalH.numerator}_{generalH.denominator}.json')
 if not path.exists():
    # A table for a larger H is valid for the smaller one. Use the smallest available such cap.
    caps=[(F(int(x.stem.split('_')[-2]),int(x.stem.split('_')[-1])),x) for x in Path('.').glob('provedbase_*.json')];generalH,path=min((q,x) for q,x in caps if q>=generalH)
 cachefile=Path('rationalboxes.json');cs=json.loads(cachefile.read_text()) if cachefile.exists() and not recache else {}
 def save():tmp=cachefile.with_suffix(f'.{os.getpid()}.json');tmp.write_text(json.dumps(cs,separators=(',',':')));tmp.replace(cachefile)
 def getbase(path,H):
    v=json.loads(path.read_text());val=Verify(1080,1600,96,H).replay(v['rows'],v['den'])
    return F(val*COST//1,COST)
 low=getbase(Path('provedbase_1_10.json'),smallH);univ=getbase(path,generalH)
 outside=joined(univ,ext(F('1.7'),smallH));print('base',low,'general',univ,'exterior',float(outside),flush=True)
 files=list(Path('.').glob('boxes_*/*.json'))+list(Path('.').glob('precise_*/*.json'))
 tables,data,levels=choose(files,target);proof=[];uncovered=[];audits={};best=F('.5')
 for t,h in pairwise(levels):
    valid=[r for r in tables if r[0]<=t and h<=r[1]];xs=sorted({F('.5'),F('1.7'),*[v for r in valid for v in r[2:4] if F('.5')<v<F('1.7')]})
    for a,b in pairwise(xs):
        opt=[r for r in valid if r[2]<=a and b<=r[3]];opt.sort(key=lambda r:(-(r[5].startswith('precise')), -cs.get(r[4],0),-r[0],r[1]))
        win=None
        for t0,h0,a0,b0,key,file in opt:
            if key not in cs:
                if h0 not in audits:audits[h0]=Audit(1080,1600,96,h0)
                v=audits[h0].replay2(data[key],10**12,(a0,b0,t0))
                cs[key]=int(joined(v,ext(a0,t0))*COST//1);save()
            if win is None or cs[key]>win[0]:win=(cs[key],file)
            if cs[key]>=COST*target:break
        if win is None or win[0]<COST*target:uncovered.append([str(t),str(h),str(a),str(b),win])
        else:proof.append([str(t),str(h),str(a),str(b),win[0],win[1]]);best=min(best,F(win[0],COST))
    print('checked',str(t),str(h),'uncovered',len(uncovered),'best',float(best),'time',round(time.monotonic()-st,1),flush=True)
    # Each group's cached certificate uses the exact cap, so dropping the old large coefficient arrays is safe.
    if len(audits)>3:
       audits.clear();Audit.cap.cache_clear();Audit.inside.cache_clear()
 ok=not uncovered and min(low,outside)>=target
 Path(f'manifest_{target.numerator}_{target.denominator}.json').write_text(json.dumps({'target':str(target),'small':str(low),'universal':str(univ),'outer':str(outside),'cells':proof,'missing':uncovered,'valid':ok},separators=(',',':')))
 print('FINAL',ok,'missing',uncovered[:24],len(uncovered),'count',len(proof),flush=True)
if __name__=='__main__':check(sys.argv[1],len(sys.argv)>2)
