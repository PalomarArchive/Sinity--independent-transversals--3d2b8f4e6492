"""python cheap.py n rounds : certificates with free pairs, few and cheap terms.  Term = E[prod_F c prod_A (1-c) prod_S (1/2-m(x))], cost 2^|A| n^|S|.
Coordinates t_F; the terms t_F themselves are the slack variables.  Column generation over all (F,A,S)."""
import sys,time,os,pickle; from terms import *; from scipy.optimize._highspy import _core as hc
n,ROUNDS=int(sys.argv[1]),int(sys.argv[2]); T0=time.time(); d=os.environ['TMPDIR']+'/seven'; C=Coords(n,n); r=len(C.key); SM=2
h=objective(C); h[0]-=2/2**n
# value of t_F at the ring: exact by enumeration
def ringval(rows,b):
    P=[p for i,p in enumerate(pairs(rows)) if b>>i&1]; k=max(rows)+1 if rows else 0; tot=0; m=0
    from itertools import permutations
    if not rows: return 1.
    for p in permutations(range(1,n),k-1):
        p=(0,)+p; m+=1; v=1.; sg={}
        for a,c in P:
            x,y=p[rows[a]],p[rows[c]]
            if (x+1)%n==y: q=((a,1),(c,0))
            elif (y+1)%n==x: q=((a,0),(c,1))
            else: v=0; break
            for u,s in q:
                if sg.setdefault(u,s)!=s: v=0
            if not v: break
        if v: tot+=v/2**len(rows)
    return tot/m
t0=np.array([ringval(*k) for k in C.key]); E=t0>0; assert abs(h@t0)<1e-12; print('coordinates',r,'equations',E.sum(),'%.0f s'%(time.time()-T0),flush=True)
# families: all rows types with k<=n-|S| labels, |S|<=SM; t-form index arrays
fam=[]
for s in range(SM+1):
    for rows in patt(n-s,n):
        K=len(pairs(rows)); b=np.arange(1<<K,dtype=np.int64); used0=max(rows)+1
        for S in I.combinations_with_replacement(range(n-s),s):
            rep=True
            for g in gens(rows):          # crude symmetry reduction
                if tuple(sorted(g[x] for x in S))<S: rep=False
            if not rep: continue
            parts_=[]
            def rec(a,rw,ed,w,used):
                if a==s:
                    P1=pairs(rw); pos={p:i for i,p in enumerate(P1)}; add=sum(1<<pos[e] for e in ed); pr,perm=normal(rw); parts_.append((w,C.tab[pr][movebits(b|add,P1,pairs(pr),perm)])); return
                rec(a+1,rw,ed,w*.5,used); m=len(rw)
                for j in range(used+1):
                    c=n-used if j==used else 1
                    if j!=rows[S[a]] and c>0: rec(a+1,rw+(j,),ed+[(S[a],m)],-w*c,max(used,j+1))
            rec(0,rows,[],1.,used0); fam.append((rows,S,parts_,K))
print('families',len(fam),flush=True)
pw=[3**i for i in range(16)]
def column(f,F,A):
    rows,S,parts_,K=fam[f]; z=np.array([F]); sg=np.array([1.])
    for i in range(K):
        if A>>i&1: z=np.r_[z,z|1<<i]; sg=np.r_[sg,-sg]
    v=np.zeros(r)
    for w,ix in parts_: v+=w*np.bincount(ix[z],weights=sg,minlength=r)
    return v
cols={}; info=[]; wt=[]
H=hc._Highs(); H.setOptionValue('output_flag',False); inf=H.getInfinity() if hasattr(H,'getInfinity') else 1e30
for i in range(r): H.addRow(h[i] if E[i] else -inf,h[i],0,np.array([],np.int32),np.array([],float))
def add(f,F,A,w):
    v=column(f,F,A); nz=np.nonzero(abs(v)>1e-12)[0]; k=(nz.tobytes(),np.round(v[nz],9).tobytes())
    if k in cols or len(nz)==1 and v[nz[0]]==1 and not E[nz[0]]: return False
    cols[k]=1; info.append((f,F,A)); wt.append(w); H.addCol(w,0.,inf,len(nz),nz.astype(np.int32),v[nz]); return True
def cost(A,s): return 2.**bin(A).count('1')*(n**s)
# start: exact patterns (densities and slack products), a feasible set by the first experiments
warm='warm' in sys.argv; look={(a[0],a[1]):f for f,a in enumerate(fam)}
if warm:
    for rows,F,A,S,x in pickle.load(open(d+'/cheap%d.pkl'%n,'rb'))['terms']: add(look[rows,S],F,A,cost(A,len(S)))
for f,(rows,S,_,K) in enumerate(fam):
    if warm: break
    for b in (np.unique(table(rows)).tolist() if K and not S else range(1<<K)):   # with slack labels: every pattern, repeats are dropped

        A=((1<<K)-1)&~b; add(f,b,A,cost(A,len(S)))
# relax the equations by costly artificials is not needed: the start is feasible
print('start columns',len(info),'%.0f s'%(time.time()-T0),flush=True)
def price(y,top):
    out=[]
    for f,(rows,S,parts_,K) in enumerate(fam):
        v=np.zeros(1<<K)
        for w,ix in parts_: v+=w*y[ix]
        v=v.reshape((2,)*K) if K else v; c=np.array([1.]) # axis 0 = highest bit
        a=v
        for ax in range(K):
            a=np.moveaxis(a,0,-1); a=np.stack([a[...,0],a[...,1],a[...,0]-a[...,1]],-1); c=np.multiply.outer(c,[1.,1.,2.]).ravel()
        a=a.ravel(); q=a/(c*n**len(S)); q=np.where(q>1+1e-6,q,0); m=min(top,np.count_nonzero(q))
        if not m: continue
        ix=np.argpartition(-q,m-1)[:m]
        for i in ix.tolist():
            F=A=0; x=i
            for bit in range(K):          # last axis processed is the lowest bit
                x,t=divmod(x,3); F|=(t==1)<<bit; A|=(t==2)<<bit
            out.append((q[i],f,F,A))
    out.sort(reverse=True); return out
for it in range(ROUNDS):
    H.run(); st=str(H.getModelStatus()); sol=H.getSolution(); x=np.array(sol.col_value); y=np.array(sol.row_dual); obj=x@np.array(wt); sup=np.nonzero(x>1e-9)[0]; act=np.array(sol.row_value); tf=(np.abs(h-act)>1e-9).sum()
    kc=sum(cost(info[j][2],len(fam[info[j][0]][1])) for j in sup)
    cand=price(y,400)
    print(it,st,'objective %.4f'%obj,'columns',len(info),'terms used',len(sup),'+ t_F',tf,'kernel cost %.0f'%(kc+tf),'best ratio %.3f'%(cand[0][0] if cand else 0),'%.0f s'%(time.time()-T0),flush=True)
    pickle.dump(dict(n=n,terms=[(fam[info[j][0]][0],info[j][1],info[j][2],fam[info[j][0]][1],x[j]) for j in sup]),open(d+'/cheap%d.pkl'%n,'wb'))
    k=0
    for q,f,F,A in cand:
        k+=add(f,F,A,cost(A,len(fam[f][1])))
        if k>=600: break
    if not k: break
H.run(); sol=H.getSolution(); x=np.array(sol.col_value); pickle.dump(info,open(d+'/pool%d.pkl'%n,'wb'))
# fewer terms: reweighted objective, cost / (last weight + eps), on the columns found
pool=np.array(wt); best=kc+tf
for k in range(12):
    w=pool/(x+1e-2); 
    for j in range(len(info)): H.changeColCost(j,float(w[j]))
    H.run(); sol=H.getSolution(); x=np.array(sol.col_value); act=np.array(sol.row_value); tf=(np.abs(h-act)>1e-9).sum(); sup=np.nonzero(x>1e-9)[0]
    kc=sum(cost(info[j][2],len(fam[info[j][0]][1])) for j in sup); print('reweighted',k,str(H.getModelStatus()),'terms',len(sup),'+ t_F',tf,'kernel cost %.0f'%(kc+tf),'%.0f s'%(time.time()-T0),flush=True)
    if kc+tf<best and 'Optimal' in str(H.getModelStatus()):
        best=kc+tf; pickle.dump(dict(n=n,terms=[(fam[info[j][0]][0],info[j][1],info[j][2],fam[info[j][0]][1],x[j]) for j in sup]),open(d+'/cheap%d.pkl'%n,'wb'))
