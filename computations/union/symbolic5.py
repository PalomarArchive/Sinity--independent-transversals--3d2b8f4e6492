"""Exact check of five_rows_certificate.json: signs, and identity (3.2) of the paper by comparing coefficients.
Every term is expanded into monomials E[product of conflict indicators]. After averaging over the orders of the rows a monomial
depends only on its graph without isolated labels, up to isomorphism (labels, rows). Equal coefficients of all classes prove the
identity for all weighted conflict graphs on five rows of mass 1. No random graphs are used.
Usage: python3 symbolic5.py five_rows_certificate.json   (needs NumPy, only for arrays of integers)"""
import itertools as I, json, sys, time
from fractions import Fraction as F
from math import lcm, factorial
import numpy as np
t0=time.time(); C=json.load(open(sys.argv[1])); n=5; S=C['scale']
PR=[(i,j) for j in range(6) for i in range(j)]; BIT={e:b for b,e in enumerate(PR)}
def mask(ed):
    m=0
    for a,b in ed: m|=1<<BIT[min(a,b),max(a,b)]
    return m
tab={}
def table(shape):
    """for k labels grouped in rows of the given sizes: least mask in the orbit, for every mask"""
    if shape in tab: return tab[shape]
    row=[i for i,s in enumerate(shape) for _ in range(s)]; k=len(row); nb=k*(k-1)//2; best=np.arange(1<<nb,dtype=np.int64)
    al=np.arange(1<<nb,dtype=np.int64)
    for p in I.permutations(range(k)):
        if any((row[a]==row[b])!=(row[p[a]]==row[p[b]]) for a,b in I.combinations(range(k),2)): continue
        im=np.zeros(1<<nb,dtype=np.int64)
        for b in range(nb):
            i,j=PR[b]; im|=((al>>b)&1)<<BIT[min(p[i],p[j]),max(p[i],p[j])]
        np.minimum(best,im,out=best)
    tab[shape]=best; return best
memo={}
def canon(rows,m):
    key=(rows,m)
    if key in memo: return memo[key]
    ed=[PR[b] for b in range(15) if m>>b&1]; assert all(rows[a]!=rows[b] for a,b in ed)
    use=sorted({v for e in ed for v in e}); g={}
    for v in use: g.setdefault(rows[v],[]).append(v)
    gr=sorted(g.values(),key=len,reverse=True); pos={v:i for i,v in enumerate(v for x in gr for v in x)}
    sh=tuple(map(len,gr)); r=(sh,int(table(sh)[mask([(pos[a],pos[b]) for a,b in ed])])) if use else ((),0)
    memo[key]=r; return r
T={}
def put(rows,m,c):
    if c:
        k=canon(rows,m); T[k]=T.get(k,0)+c
def cross(rows): return [b for b,(i,j) in enumerate(PR) if j<len(rows) and rows[i]!=rows[j]]
def expand(rows,vec):
    """vec[mask]=coefficient of 'exactly these conflicts'  ->  coefficients of monomials (in place)"""
    for b in cross(rows):
        for m in [m for m in vec if not m>>b&1]:
            x=vec[m]
            if x: vec[m|1<<b]=vec.get(m|1<<b,0)-x
    return vec
# left side minus right side
for m,x in expand((0,1,2,3,4),{0:F(1)}).items(): put((0,1,2,3,4),m,x)
put((0,),0,-F(factorial(5),5**5))
g={}
for r,ed,c in C['densities']:
    assert len(r)==6 and set(r)<=set(range(n)) and all(r[a]!=r[b] for a,b in ed) and F(c)>0
    v=g.setdefault(tuple(r),{}); v[mask(ed)]=v.get(mask(ed),0)+F(c)
for r,v in g.items():
    for m,x in expand(r,v).items(): put(r,m,-x)
print('densities',len(C['densities']),round(time.time()-t0),'s',flush=True)
g={}; forced=F(0)
def cliqueprob(r,ed):      # P(exactly these conflicts) for 5 equal cliques
    ok=sum(all((c[a]==c[b])==((a,b) in ed) for a,b in I.combinations(range(len(r)),2) if r[a]!=r[b]) for c in I.product(range(5),repeat=len(r)))
    return F(ok,5**len(r))
for r,ed,xy,c in C['slack']:
    assert len(r)==5 and set(r)<=set(range(n)) and all(r[a]!=r[b] for a,b in ed) and xy in ed and F(c)>0
    v=g.setdefault((tuple(r),tuple(xy)),{}); v[mask(ed)]=v.get(mask(ed),0)+F(c); forced+=F(c)*cliqueprob(r,{tuple(e) for e in ed})
for (r,(x,y)),v in g.items():
    P=expand(r,v)
    for m,c in P.items(): put(r,m,-c)
    for j in range(n):
        ex=1<<BIT[x,5] if r[x]!=j else 0; ey=1<<BIT[y,5] if r[y]!=j else 0
        for m,c in P.items():
            if ex: put(r+(j,),m|ex,c)
            if ey: put(r+(j,),m|ey,c)
            if ex and ey: put(r+(j,),m|ex|ey,-c)
print('slack',len(C['slack']),'total weight at 5 cliques',forced,'expected',5*(sum(F(1,i) for i in range(1,6))-1)*F(24,625),round(time.time()-t0),'s',flush=True)
for s in C['squares']:
    Z0=[[F(x) for x in r] for r in s['Z']]; N=len(Z0); assert all(len(r)==i+1 for i,r in enumerate(Z0))
    D=lcm(*[x.denominator for r in Z0 for x in r]); Z=np.array([[int(Z0[max(i,j)][min(i,j)]*D) for j in range(N)] for i in range(N)],dtype=object)
    # positive definite: D*S*2^80*(Z/(D S)) - R R^T part is strictly diagonally dominant
    R=np.array([r+[0]*(N-len(r)) for r in s['R']],dtype=object); E=Z*2**80-R.dot(R.T)*(D*S)
    assert all(E[i,i]>sum(abs(E[i,j]) for j in range(N) if j!=i) for i in range(N))
    K=np.array(s['K'],dtype=object); nf=len(s['flags']); assert K.shape==(N,nf); Y=K.T.dot(Z).dot(K)
    ro=tuple(s['rows']); assert len(ro)==2; rc={tuple(e) for e in s['conflicts']}
    root=[(1 if rc else 0,1)]+([(1,-1)] if not rc and ro[0]!=ro[1] else [])      # monomials of 1(root)
    # flags in the monomial basis (conflicts among labels 2,3 and with the root)
    idx={}; col=[]
    for a,ed in s['flags']:
        r=ro+tuple(a); assert all(e[1]>1 and r[e[0]]!=r[e[1]] for e in ed); vec={mask(ed):1}
        for b in cross(r):
            if b==0: continue
            for m in list(vec):
                if not m>>b&1: vec[m|1<<b]=vec.get(m|1<<b,0)-vec[m]
        col.append({idx.setdefault((tuple(a),m),len(idx)):c for m,c in vec.items()})
    M=np.zeros((nf,len(idx)),dtype=object)
    for i,c in enumerate(col):
        for k,x in c.items(): M[i,k]=x
    Q=M.T.dot(Y).dot(M); mon=list(idx)
    shift=lambda m: mask([(v if v<2 else v+2 for v in PR[b]) for b in range(6) if m>>b&1])
    sh=[shift(m) for _,m in mon]
    for i,(a,m) in enumerate(mon):
        for j in range(i,len(mon)):
            q=Q[i,j]
            if q==0: continue
            b=mon[j][0]
            for e,sg in root: put(ro+a+b,m|sh[j]|e,-F(q*sg*(1 if i==j else 2),D*S))
    print('square',ro,sorted(rc),'positive definite, size',N,'flags',nf,round(time.time()-t0),'s',flush=True)
bad=[k for k,x in T.items() if x!=0]
print('classes met',len(T),'coefficients that differ',len(bad),bad[:5]); print('IDENTITY PROVED' if not bad else 'FAILS')
