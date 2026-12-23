# Section 11 of the paper: a row that cannot be deleted (d = 3, n = 7).
# NumPy only finds approximate laws; every printed bound is proved in integers.
# C(G) = inf_w Z(G,w)/prod GM_i(w).  Upper bound: any rational w.  Lower bound: 2^H(P) for any law P on transversals with exactly uniform marginals.
import itertools,sys,time
from fractions import Fraction as F
import numpy as np
d=3;k=6;t0=time.time()
lab=[('r',j) for j in range(6)]+[(i,j) for i in range(k) for j in range(6)]   # in row i: 0,1,2=X  3,4=Ya  5=Yb
E=set()
def add(E,u,v): assert u[0]!=v[0]; E.add(frozenset((u,v)))
for i in range(k):
    for a in range(3):
        add(E,('r',i),(i,a))
        for b in (3,4): add(E,(i,a),((i+1)%k,b))
def deg(E):
    D={v:0 for v in lab}
    for e in E:
        for v in e: D[v]+=1
    return D
D=deg(E);print('edges',len(E),'max degree',max(D.values()),'degree 0:',[v for v in lab if D[v]==0])
lost={v:sum(1 for e in E if v in e and any(u[0]=='r' for u in e)) for v in lab if v[0]!='r'}
print('labels that lost degree:',sum(x>0 for x in lost.values()),'each',set(x for x in lost.values() if x))

B=62
def lg(p,up):       # integer bound for 2^20*log2(p), 0<p<=1 a Fraction; up: upper bound else lower
    n=p.numerator<<B;x=-(-n//p.denominator) if up else n//p.denominator
    e=0
    while x<(1<<B): x<<=1;e-=1      # now 1<=x/2^B<2 (or =2 excluded)
    r=e
    for _ in range(20):
        x=x*x; x=-(-x>>B) if up else x>>B
        r*=2
        if x>=(2<<B): r+=1; x=-(-x//2) if up else x//2
    return r+(1 if up else 0)
def Hlow(ps): return F(sum(int(p*(1<<60))*(-lg(p,True)) for p in ps if p>0),1<<80)     # lower bound of the entropy in bits
def its(rows,E):
    T=np.array(list(itertools.product(range(6),repeat=len(rows))),dtype=np.int8);ok=np.ones(len(T),bool)
    ix={r:a for a,r in enumerate(rows)}
    for e in E:
        (r,a),(s,b)=tuple(e)
        if r in ix and s in ix: ok&=~((T[:,ix[r]]==a)&(T[:,ix[s]]==b))
    return T[ok].astype(int)
def ipf(T,it=3000,tol=1e-13):
    n=T.shape[1];w=np.ones((n,6));p=np.ones(len(T))
    for z in range(it):
        err=0
        for i in range(n):
            m=np.bincount(T[:,i],p,6);err=max(err,abs(m/m.sum()-1/6).max());f=1/(6*m);p=p*f[T[:,i]];w[i]*=f
        if err<tol: break
    return p/p.sum(),w,err
def exact(T,p):     # rational law with exactly uniform marginals near p
    n=T.shape[1];S=1<<50;P=[F(int(x*S),S) for x in p]
    vec=lambda t:[1]+[int(t[i]==a) for i in range(n) for a in range(5)]
    R=5*n+1;M=1000003;piv=[];cols=[]
    for j in np.argsort(-p):
        v=vec(T[j]);
        for c,row in piv:
            if v[c]%M: q=v[c];v=[(x-q*y)%M for x,y in zip(v,row)]
        c=next((c for c in range(R) if v[c]%M),None)
        if c is None: continue
        q=pow(v[c],-1,M);piv.append((c,[x*q%M for x in v]));cols.append(j)
        if len(cols)==R: break
    assert len(cols)==R
    rhs=[F(1)]+[F(1,6)]*(R-1);cur=[sum(P,F(0))]+[F(sum(int(P[j]*S) for j in np.nonzero(T[:,i]==a)[0]),S) for i in range(n) for a in range(5)]
    A=[[F(x) for x in r]+[rhs[i]-cur[i]] for i,r in enumerate(zip(*[vec(T[j]) for j in cols]))]
    for c in range(R):
        q=next(i for i in range(c,R) if A[i][c]);A[c],A[q]=A[q],A[c];iv=1/A[c][c];A[c]=[x*iv if x else x for x in A[c]]
        for i in range(R):
            if i!=c and A[i][c]: f=A[i][c];A[i]=[x-f*y if y else x for x,y in zip(A[i],A[c])]
    for c,j in enumerate(cols): P[j]+=A[c][R]
    assert min(P)>=0 and sum(P)==1
    for i in range(n):
        m=[F(0)]*6
        for x,q in zip(T[:,i],P): m[x]+=q
        assert m==[F(1,6)]*6
    return P
def Cup(T,w):       # exact upper bound of C as pair (Z, prod over rows of prod of weights = GM^6)
    W=[[F(round(x*4096),4096) for x in r] for r in w];Z=F(0)
    for t in T:
        q=F(1)
        for i,a in enumerate(t): q*=W[i][a]
        Z+=q
    g=F(1)
    for r in W:
        for x in r: g*=x
    return Z,g
# upper bound of C(G): weights 1 on r, (x,a,b) on X,Ya,Yb
x,a,b=F(17291,10000),F(12332,10000),F(1272,10000);Z=F(0);N=0
adjT=its(list(range(k)),E);cX=(adjT<3).sum(1);cA=((adjT==3)|(adjT==4)).sum(1)
for (u,v),m in zip(*np.unique(np.stack([cX,cA],1),axis=0,return_counts=True)): u,v,m=int(u),int(v),int(m);Z+=m*(6-u)*x**u*a**v*b**(6-u-v);N+=m*(6-u)
CG=Z/(x**3*a**2*b)       # product of the six GM's is x^3 a^2 b
print('ITs of G-r',len(adjT),'N(G)',N,'C(G) <=',float(CG),' D(G) >=',7*np.log2(6)-np.log2(float(CG)))
lCG=F(lg(CG/6**7,True),1<<20)          # log2(C(G)/6^7) <= lCG
# matchings: symmetric matrices, zero diagonal, row sums <=3, at most one row below 3
prs=list(itertools.combinations(range(k),2));mats=[]
def rec(i,s,cur):
    if i==len(prs):
        if sum(q<3 for q in s)<=1: mats.append(tuple(cur))
        return
    u,v=prs[i]
    for m in range(min(3-s[u],3-s[v])+1):
        s2=list(s);s2[u]+=m;s2[v]+=m
        # rows whose pairs are finished may be short only once
        if sum(s2[z]<3 for z in range(u))>1: continue
        rec(i+1,s2,cur+[m])
rec(0,[0]*6,[])
def canon(m):
    M=dict(zip(prs,m));return max(tuple(M[tuple(sorted(((u+s)%6,(v+s)%6)))] for u,v in prs) for s in range(6))
reps=sorted(set(map(canon,mats)));print('maximal matchings by matrix',len(mats),'up to rotation',len(reps),flush=True)
def edges(m):
    nx=[0]*6;o=[]
    for (u,v),c in zip(prs,m):
        for _ in range(c): o.append(frozenset(((u,nx[u]),(v,nx[v]))));nx[u]+=1;nx[v]+=1
    return o
res=[]
for q,m in enumerate(reps):
    new=edges(m);G1=[e for e in E if not any(z[0]=='r' for z in e)]+new
    D1=deg(G1);assert all(D1[v]<=3 for v in D1) and all(sum(v in e for e in new)<=lost[v] for v in lost)
    T=its(list(range(k)),G1);p,w,err=ipf(T);P=exact(T,p)
    h=Hlow(P)                                   # log2 C(G') >= h
    # loss = D(G)-D(G') = log2(C(G')/6^6) - log2(C(G)/6^7) ; log2 6 <= -lg(1/6,lower)
    L=h-6*F(-lg(F(1,6),False),1<<20)-lCG
    res.append((L,m,len(T),err));
    if q%50==0: print(q,round(time.time()-t0),float(L),flush=True)
res.sort();print('PROVED: loss >= %.6f bits for all %d classes (least three below)'%(float(res[0][0]),len(res)), 'all > 1:',all(r[0]>1 for r in res))
for L,m,n,e in res[:3]: print(float(L),[(u,v,c) for (u,v),c in zip(prs,m) if c],'ITs',n,'marginal error before repair %.0e'%e)
# other rows: delete row 0. lower bound of C(G) by a law, upper bound of C(G0') by weights
rows=['r']+list(range(k));TG=its(rows,E);p,w,e=ipf(TG);PG=exact(TG,p);hG=Hlow(PG);print('log2 C(G) >=',float(hG))
l0={v:sum(1 for e in E if v in e and any(u[0]==0 for u in e)) for v in lab if v[0]!=0}
S=[('r',0),(1,3),(1,4)];X=[(5,0),(5,1),(5,2)]
new=[frozenset((S[i],X[j])) for i in range(3) for j in range(3) if i!=j]
G0=[e for e in E if not any(z[0]==0 for z in e)]+new
assert all(sum(v in e for e in new)<=l0[v] for v in l0) and max(deg(G0).values())<=3
R0=['r',1,2,3,4,5];T0=its(R0,G0);p,w,e=ipf(T0);w=w/np.exp(np.log(w).mean(1,keepdims=True));Z0,g=Cup(T0,w)
lC0=F(lg(Z0/6**6,True),1<<20)-F(lg(g/2**20,False),1<<20)/6-F(20,6)
print("row 0: loss <=",float(lC0+7*F(-lg(F(1,6),False),1<<20)-hG))
# looser rule: ring completion
ring=[e for e in E if not any(z[0]=='r' for z in e)]+[frozenset(((i,a),((i+1)%k,5))) for i in range(k) for a in range(3)]
Tr=its(list(range(k)),ring);print('looser rule: X_i joined to Y_(i+1)b: max degree',max(deg(ring).values()),'N =',len(Tr),'; C(G\') <= N, 3C(G\') <=',3*len(Tr),' < C(G), since C(G) >=',2**float(hG))
print('seconds',round(time.time()-t0))
