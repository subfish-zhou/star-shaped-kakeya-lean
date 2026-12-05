from verify_series import *
import itertools,time
BASE=D
def missingcells(bs,S):
    assert G%D==0 and G%S==0;u=G//S
    cells=[]
    for a,b,p,q,z,s,active in bs:
        if active:continue
        l=a*(G//D);r=b*(G//D)
        points=[l,*range((l//u+1)*u,r,u),r]
        cells.extend(itertools.pairwise(points))
    return cells

def stateaction(bs,K,R,S):
    checks(bs,D);active=[b[:6] for b in bs if b[6]];cells=missingcells(bs,S)
    assert active and R%K==0;cost=[];floors=np.zeros((2,len(cells)),np.int64)
    weights=np.array([2*(r-l) for l,r in cells],np.int64)
    for side in (0,1):
        shells=[0]*(R+1)
        for i in reversed(range(R)):
            width=sum(h-l for l,h in section(active,R,i,side,False))
            shells[i]=shells[i+1]+(2*i+1)*width
        cost.append([ceildiv(shells[i*(R//K)]*UNIT,2*R*R*G) for i in range(K+1)])
        if not len(cells):continue
        for i in range(1,K+1):
            seg=section(active,K,i,side,True)
            k=0
            for j,(l,r) in enumerate(cells):
                while k<len(seg) and seg[k][1]<l:k+=1
                if k<len(seg) and seg[k][0]<=l and r<=seg[k][1]:floors[side,j]=i
    p=np.zeros((K+1,K+1),np.int64);np.add.at(p,(floors[0],floors[1]),weights)
    return np.array(cost,dtype=np.int64),p

def getstate(bs,K,R,S):
 path=Path(f'uppercache_{K}_{R}_{S}');path.mkdir(exist_ok=True);file=path/(compactkey(bs)+'.npz')
 if file.exists():
    a=np.load(file);return a['c'],a['p']
 c,p=stateaction(bs,K,R,S);tmp=file.with_suffix(f'.{os.getpid()}.npz');np.savez_compressed(tmp,c=c,p=p);tmp.replace(file);return c,p

def cached_exact_one(K):
 # This additional competitor is evaluated only for near-filled baselines in the fast discrete checker.
 # The simpler through-origin and fixed complete actions suffice elsewhere.
 from exactone import completion
 file=Path(f'onegrid_{K}.npy')
 if file.exists():return np.load(file)
 a=np.empty((K+1,K+1),np.int64)
 for i in range(K+1):
    for j in range(i,K+1):
        p,q=F(i,K),F(j,K)
        v=min((1-p*p-q*q)/2 if i+j<K else 0,F(1,4))
        if i+j>=K:v=F(0)
        elif i+j>=(3*K)//5:v=min(v,completion(p,q),completion(q,p))
        else:v=F(1,4)
        # F(1/4) is always a valid complete centered width-one template, even above zero floors.
        a[i,j]=a[j,i]=ceildiv(v.numerator*UNIT,v.denominator)
 np.save(file,a);return a

def origin(K):
 a=np.zeros((K+1,K+1),np.int64)
 for i in range(K+1):
    for j in range(K+1):
        p=F(i,K);q=F(j,K)
        if p+q>=1:continue
        # Through-origin chords, choose the split t minimizing the added area (t^2-p^2)_+/2+((1-t)^2-q^2)_+/2.
        t=min(max(F(1,2),p),1-q)
        v=(t*t-p*p+(1-t)**2-q*q)/2
        a[i,j]=ceildiv(v.numerator*UNIT,v.denominator)
 return a

def intbell(costs,probs,V,depth):
 lib=ct.CDLL(str(Path('libintegerbell.so').resolve()));st=lib.iterate;st.argtypes=[ct.c_int,ct.c_int,LL,LL,LL,LL,II]
 C=np.ascontiguousarray(costs,dtype=np.int64);P=np.ascontiguousarray(probs,dtype=np.int64)
 val=np.ascontiguousarray(V,dtype=np.int64);hist=[];prev=[]
 for it in range(depth):
    old=val.copy();choice=np.full(old.shape,-1,np.int32)
    st(len(C),len(old),C.ctypes.data_as(LL),P.ctypes.data_as(LL),old.ctypes.data_as(LL),val.ctypes.data_as(LL),choice.ctypes.data_as(II))
    assert np.all(val>=0) and np.all(val<=old)
    print('iteration',it+1,'global upper e-9',ceildiv(355*int(val[0,0]),113),'state0',int(choice[0,0]),'gain e-9',int(np.max(old-val)),'used',len(np.unique(choice)),flush=True)
    hist.append(choice);prev.append(val.copy())
    if np.array_equal(val,old):break
 return val,hist,prev

def floordata(bs,K,S):
 cells=missingcells(bs,S);act=[b[:6] for b in bs if b[6]];st=np.zeros((len(cells),2),np.int32)
 for t in range(2):
    for i in range(1,K+1):
        sect=section(act,K,i,t,True);k=0
        for j,(l,r) in enumerate(cells):
            while k<len(sect) and sect[k][1]<l:k+=1
            if k<len(sect) and sect[k][0]<=l and r<=sect[k][1]:st[j,t]=i
 return np.array(cells,np.int64),st

def maskout(cells,rec):
 mask=np.ones(len(cells),bool);k=0;seg=[]
 for l,r,*_ in rec:
    if seg and seg[-1][1]==l:seg[-1][1]=r
    else:seg.append([l,r])
 for j,(l,r) in enumerate(cells):
    while k<len(seg) and seg[k][1]<r:k+=1
    if k<len(seg) and seg[k][0]<=l and r<=seg[k][1]:mask[j]=False
 return mask

def go(out,V0,steps):
 dll=ct.CDLL(str(Path('libguarded.so').resolve())).guarded
 dll.argtypes=[ct.c_int,ct.c_int,II,LL,LL,LL,LL,II];groups=[];names=[]
 for off in range(0,len(out),14):
    cc=[];pp=[];gg=[]
    for nm,i,j,c,p,m in out[off:off+14]:
       names.extend([(nm,i,j,0),(nm,i,j,1)]);cc.extend([c,c[::-1]]);pp.extend([p,p.T]);gg.extend([(i,j),(j,i)])
    groups.append((np.ascontiguousarray(cc),np.ascontiguousarray(pp),np.ascontiguousarray(gg,np.int32)))
 val=V0.copy();hist=[]
 for ep in range(steps):
    old=val.copy();choice=np.full(val.shape,-1,np.int32);off=0
    for c,p,g in groups:
       ch=np.full(val.shape,-1,np.int32)
       dll(len(c),len(val),g.ctypes.data_as(II),c.ctypes.data_as(LL),p.ctypes.data_as(LL),old.ctypes.data_as(LL),val.ctypes.data_as(LL),ch.ctypes.data_as(II));idx=ch>=0;choice[idx]=ch[idx]+off;off+=len(c)
    hist.append(choice);print('guard iteration',ep+1,'upper e-9',ceildiv(355*int(val[0,0]),113),'gain',int(np.max(old-val)),'choice',names[choice[0,0]] if choice[0,0]>=0 else '-',flush=True)
    if np.array_equal(old,val):break
 return val,hist,names

def refs(bs,T):
 pairs=[]
 for k,(l,r,p,v,z,sw,ac) in enumerate(bs):
    if not ac:continue
    for i in range(T+1):
        t=F(i,T);q=(l+(r-l)*t)/BASE;x=(p+(v-p)*t)/BASE;f=F(z,BASE)
        h=x*(f-q);p0=x if sw==0 else 1-x;H=h if sw==0 else -h
        for sg in (1,-1):
            for j in (-1,0,1):
                y=sg*q+j;inter=sg*H;pairs.append(((y,inter,p0,y+inter/p0),(y,inter,1-p0,y-inter/(1-p0))))
 return list(dict.fromkeys(pairs))

def feasible(ref,l,r,a,p,side):
 if p<=a:return F(-10),F(10)
 if ref is None:return F(10),F(-10)
 q,h,length,z=ref
 if p>length:return F(10),F(-10)
 lo=F(-10);hi=F(10)
 for s in (a,p):
    v=-s*z if side else s*z;w=(-s*q if side else s*q)+h
    if side:lo=max(lo,min(v,w)+s*r);hi=min(hi,max(v,w)+s*l)
    else:lo=max(lo,min(v,w)-s*l);hi=min(hi,max(v,w)-s*r)
 return lo,hi

scan=ct.CDLL(str(Path('libdilute.so').resolve())).scan
scan.argtypes=[ct.c_int,ct.c_int,ct.c_int64,ct.c_int64,LL,LL,LL,LL,II]
def legacy_dilute(K,A,V=None):
 C,W,U=prepare(A,K);V=origin(K) if V is None else np.ascontiguousarray(V.copy(),dtype=np.int64)
 best=np.full(V.shape,-1,np.int32);scan(len(A),K+1,RATE,UNIT,*(z.ctypes.data_as(LL) for z in (C,W,U,V)),best.ctypes.data_as(II))
 return V,best

TRACE=Path('../proofs/price_tables')
def spec(name):
    return json.loads((TRACE/(name+'.json')).read_text())
def legacy_bell(name):
    z=spec(name);k,r,s=[z[a] for a in ['K','R','S']];cost=[];hist=[]
    for _,bs in z['actions']:
        c,h=getstate(bs,k,r,s);cost.extend([c,c[::-1]]);hist.extend([h,h.T])
    base=np.minimum(origin(k),cached_exact_one(k))
    return intbell(cost,hist,base,6)[0]
def legacy_gate(v):
    z=spec('gateA');k,r,s=(z[a] for a in ['K','R','S'])
    marks={}
    for key,row in spec('gateA_marks'):marks.setdefault(key,[]).append(row)
    data=[]
    for j,(nm,bs) in enumerate(z['actions']):
        c,h=getstate(bs,k,r,s);data.append((nm,0,0,c,h,[]))
        for aa,bb,grid,refn,split,rec in marks.get(j,[]):
            a,b=F(aa),F(bb);eligible=set(missingcells(bs,grid));rr=refs(bs,refn)
            for l,u,pv,x,y in rec:
                assert (l,u) in eligible and 0<=pv<=split
                p=F(pv,split);left,right=F(l,G),F(u,G)
                al,ah=feasible(rr[x][0] if x>=0 else None,left,right,a,p,0)
                bl,bh=feasible(rr[y][1] if y>=0 else None,left,right,b,1-p,1)
                assert max(al,bl)<=min(ah,bh)
            cells,lo=floordata(bs,k,s);active=maskout(cells,rec)
            prob=np.zeros_like(h);weights=2*np.diff(cells,axis=1).ravel()
            np.add.at(prob,(lo[active,0],lo[active,1]),weights[active])
            assert np.all(prob<=h)
            data.append((nm,ceildiv(a.numerator*k,a.denominator),ceildiv(b.numerator*k,b.denominator),c,prob,[]))
    return go(data,v,20)[0]
def record(name):
    file=Path('reconstructed')/(name+'.npz');file.parent.mkdir(exist_ok=True)
    if file.exists():return file
    print('reconstructing',name,flush=True)
    if name=='bellB':v=legacy_bell(name)
    elif name=='dilutep240':
        v,_=legacy_dilute(240,actions(36,1),np.load(record('bellB'))['table'])
    elif name=='gateA':v=legacy_gate(np.load(record('dilutep240'))['table'])
    else:
        z=spec(name);k=z['K']
        if 'patterns' in z:
            pats=[tuple(tuple(map(F,row)) for row in z['patterns'][j]) for j in z['used']]
            vv,_=compute_leaf(k,pats);assert int(vv[0])==z['units']
            np.savez_compressed(file,K=k,v=vv);return file
        if z.get('quadratic'):
            v=np.load(record(z['seed'].removesuffix('.npz')))['table'].copy()
            for i in range(k+1):
                rem=np.maximum(0,k-i-np.arange(k+1,dtype=np.int64))
                v[i]=np.minimum(v[i],(rem*rem*UNIT+3*k*k-1)//(3*k*k))
        else:v=origin(k) if name=='policy160' else leaf(k,record(z.get('leaf',z.get('parts')).removesuffix('.npz')))
        for seed in z['seed'].split(','):
            if seed!='none' and not z.get('quadratic'):v=np.minimum(v,rescale(close(np.load(record(seed.removesuffix('.npz')))['table']),k))
        rs=[(b,False) for nm,b in z.get('regular',z.get('actions',[]))]+[(b,True) for nm,b in z.get('free',[])]
        N=2*len(rs);M=k+1;cs=np.empty((N,2,M),np.int64);ps=np.empty((M,M,N),np.int32)
        for j,(b,free) in enumerate(rs):
            if name=='policy160':c,h=getstate(b,k,z['R'],z['S'])
            elif not free:c,h=eventstate(b,k,z['R'])
            elif len(b[0])==6:c,h=statefree(b,k,z['R'])
            else:c,h=state(b,k,z['R'])
            ss=h.cumsum(0).cumsum(1);assert ss[-1,-1]<G
            cs[2*j]=c;cs[2*j+1]=c[::-1];ps[:,:,2*j]=ss;ps[:,:,2*j+1]=ss.T
        dt=prepare(actions(14 if name=='policy160' else 18,2),k);gd=np.zeros((N,2),np.int32)
        for j in range(z.get('rounds',3)):
            w,_=opt(cs,ps,gd,dt,v);v=close(w)
        bound=ceildiv(355*int(v[0,0]),113)
        print(name,'raw upper, units 1e-9',bound,flush=True)
        assert bound<=z['units'],(name,bound,z['units'])
    np.savez_compressed(file,table=v);return file
if __name__=='__main__':
    n=sys.argv[1] if len(sys.argv)>1 else max(q.stem for q in TRACE.glob('precfinal*.json'))
    print('upper in units of 1e-9',ceildiv(355*int(np.load(record(n))['table'][0,0]),113))
