"""python xform.py n smax : the linear programme in pattern coordinates.  With x_H = probability of the exact pattern H on n labels,
   P - 2/2^n = sum lambda_c (pattern times slacks)_c + sum_H s_H x_H + (identities between marginals) mu,   lambda, s >= 0.
Writes D (slack columns), R (marginal identities), g (objective minus goal), ring (support of the extremal example)."""
import sys,time,os,pickle,resource; from core import *; from scipy.sparse import csc_matrix,save_npz
from itertools import permutations
def build(n,smax,keep=lambda c:True,log=True):
    N=n; T=time.time(); pid={}; pats=[]
    for rows in patt(N,n):
        u,inv=np.unique(table(rows),return_inverse=True); pid[rows]=(inv+len(pats)).astype(np.int32); pats+=[(rows,int(b)) for b in u]
    V=len(pats)
    def ids(rows,b): pr,perm=normal(rows); return pid[pr][movebits(b,pairs(rows),pairs(pr),perm)]
    def extend(rows,b,S,f):
        """all ways to add len(S) labels; f(choice of rows, conflict arrays of z_a with x_a) = weights"""
        used0=max(rows)+1; K=len(pairs(rows)); out=np.zeros(V)
        def rec(rw,mu,ch,used):
            if len(rw)==N:
                P=pairs(rw); z=np.arange(1<<(len(P)-K),dtype=np.int64); pos={p:i-K for i,p in enumerate(P)}
                w=f(ch,[((z>>pos[(x,len(rows)+a)])&1) if (x,len(rows)+a) in pos else 0*z for a,x in enumerate(S)])
                if w is None: return
                out[:]+=mu*np.bincount(ids(rw,(z<<K)|b),weights=np.broadcast_to(w,z.shape),minlength=V); return
            for j in range(used+1):
                c=n-used if j==used else 1
                if c>0: rec(rw+(j,),mu*c,ch+(j,),max(used,j+1))
        rec(tuple(rows),1.,(),used0); return out
    def reps(k): return [(rows,int(b)) for rows in patt(k,n) for b in np.unique(table(rows))]
    def sp(L): 
        return csc_matrix((np.concatenate([a[1] for a in L]),np.concatenate([a[0] for a in L]),np.cumsum([0]+[len(a[0]) for a in L])),shape=(V,len(L)))
    names=[];L=[];seen=set()
    for s in range(1,smax+1):
        for rows,b in reps(N-s):
            for S in I.combinations_with_replacement(range(N-s),s):
                if not keep((rows,b,S)): continue
                def f(ch,e):
                    w=1.
                    for j,a in zip(ch,e): w=w*((.5 if j==0 else 0.)-a)
                    return w
                v=extend(rows,b,S,f); nz=np.nonzero(v)[0]; k=(nz.tobytes(),v[nz].tobytes()); k=hash(k)
                if k in seen: continue
                seen.add(k); L.append((nz.astype(np.int32),v[nz])); names.append((rows,b,S))
        if log: print('slacks',s,'columns',len(names),'nonzeros',sum(len(a[0]) for a in L),'%.0f s'%(time.time()-T),flush=True)
    D=sp(L); L=[]; seen=set()
    for rows,b in reps(N-1):
        used=max(rows)+1; K=len(pairs(rows)); l=[]
        for j in range(min(used+1,n)):
            r=rows+(j,); z=np.arange(1<<(len(pairs(r))-K),dtype=np.int64); l.append(np.bincount(ids(r,(z<<K)|b),minlength=V).astype(float))
        for x in l[1:]:
            v=x-l[0]; nz=np.nonzero(v)[0]
            if len(nz): 
                k=hash((nz.tobytes(),v[nz].tobytes()))
                if k not in seen: seen.add(k); L.append((nz.astype(np.int32),v[nz]))
    R=sp(L); print('identities',R.shape[1],'nonzeros',R.nnz,'patterns',V,'%.0f s'%(time.time()-T),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,'MB',flush=True)
    tr=tuple(range(n)); g=np.zeros(V); g[ids(tr,np.array([0]))]+=1; low=patt(N,n)[0]; g-=2/2**n*np.bincount(pid[low],minlength=V)
    # the ring: s=1 conflicts with the next row, s=0 with the previous one
    x0=np.zeros(V); sg=((np.arange(1<<N)[:,None]>>np.arange(N))&1).astype(np.int8)
    for rows in patt(N,n):
        P=pairs(rows); k=max(rows)+1; cnt=np.zeros(1<<len(P)); m=0
        for p in permutations(range(1,n),k-1):
            p=(0,)+p; m+=1; b=np.zeros(1<<N,np.int64)
            for i,(u,v) in enumerate(P):
                a,c=p[rows[u]],p[rows[v]]
                if (a+1)%n==c: b|=((sg[:,u]==1)&(sg[:,v]==0)).astype(np.int64)<<i
                if (c+1)%n==a: b|=((sg[:,v]==1)&(sg[:,u]==0)).astype(np.int64)<<i
            np.add.at(cnt,b,1)
        cnt/=m*2**N; q=np.bincount(pid[rows],weights=cnt,minlength=V); c=np.bincount(pid[rows],minlength=V); x0[c>0]=q[c>0]/c[c>0]
    print('ring: value',g@x0,'support',int((x0>0).sum()),'slack terms at the ring',abs(D.T@x0).max(),'identities',abs(R.T@x0).max(),'%.0f s'%(time.time()-T),flush=True)
    return dict(n=n,D=D,R=R,g=g,x0=x0,names=names,pats=pats)
if __name__=='__main__':
    n,smax=map(int,sys.argv[1:3]); d=os.environ['TMPDIR']+'/seven'; os.makedirs(d,exist_ok=True)
    pickle.dump(build(n,smax),open(d+'/x%d_%d.pkl'%(n,smax),'wb'),4)
