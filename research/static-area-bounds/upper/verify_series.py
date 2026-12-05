from verify_upper import *
from oneparticle import solve as compute_leaf
def rescale(V,K):
    M=len(V)-1;out=np.full((K+1,K+1),10**10,np.int64);q=np.arange(K+1)
    for s in [0,1]:
        p=np.minimum(M,(q*M)//K+s);ca=np.array([ceildiv(max(0,int(i)**2*K*K-int(j)**2*M*M)*UNIT,2*K*K*M*M) for i,j in zip(p,q)],np.int64)
        for t in [0,1]:
            u=np.minimum(M,(q*M)//K+t);cb=np.array([ceildiv(max(0,int(i)**2*K*K-int(j)**2*M*M)*UNIT,2*K*K*M*M) for i,j in zip(u,q)],np.int64)
            out=np.minimum(out,V[np.ix_(p,u)]+ca[:,None]+cb)
    return out

def leaf(K,src):
 d=np.load(src);M=int(d['K']);v=d['v'];a=np.zeros((K+1,K+1),np.int64)
 for j in range(K):
    p=K-j;i=np.arange(p,dtype=np.int64);ind=i*M//p
    a[i,j]=(v[ind]*p*p+10*K*K-1)//(10*K*K)
 return np.minimum(a,a.T)


def from_records():
    config=json.load(open('expanded1536.json'))
    pats=[tuple(tuple(map(F,row)) for row in config['patterns'][i]) for i in config['used']]
    vv,_=compute_leaf(config['K'],pats)
    assert int(vv[0])==config['units']
    np.savez_compressed('leaf_replay.npz',K=config['K'],v=vv)
    prior=None
    for name in json.load(open('series.json')):
        spec=json.load(open(name))
        k,shells=spec['K'],spec['R'];assert shells%k==0
        entries=[(b,False) for _,b in spec['regular']]+[(b,True) for _,b in spec['free']]
        num=2*len(entries);m=k+1
        costs=np.empty((num,2,m),np.int64);cdf=np.empty((m,m,num),np.int32)
        for j,(blocks,free) in enumerate(entries):
            c,h=(state if free else eventstate)(blocks,k,shells)
            s=h.cumsum(0).cumsum(1);assert s[-1,-1]<G
            costs[2*j]=c;costs[2*j+1]=c[::-1];cdf[:,:,2*j]=s;cdf[:,:,2*j+1]=s.T
        v=leaf(k,'leaf_replay.npz')
        if prior is not None:v=np.minimum(v,rescale(close(prior),k))
        dt=prepare(actions(18,2),k);gd=np.zeros((num,2),np.int32)
        for _ in range(3):
            w,_=opt(costs,cdf,gd,dt,v);v=close(w)
        val=ceildiv(355*int(v[0,0]),113);assert val==spec['units']
        print(name,'verified physical upper in units of 1e-9 =',val,flush=True)
        prior=v
        del costs,cdf,dt,gd,s,h
if __name__=='__main__':from_records()
