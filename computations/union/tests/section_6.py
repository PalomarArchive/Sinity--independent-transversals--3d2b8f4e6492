"""Exact test of Steps 2 to 4 in the proof of Theorem 6.1, and of Theorem 6.2(b), in integers.
Usage: python3 section_6.py   (standard library, 65 seconds)"""
import random, time, itertools
from math import lcm
random.seed(6123); st=dict(graphs=0,stuck=0,multi=0,tight=0,members=0,b_graphs=0,b_sets=0)
def gen(sz,ok,dens):
    N=sum(sz); row=[i for i,s in enumerate(sz) for _ in range(s)]; nb=[set() for _ in range(N)]
    ps=[(a,b) for a in range(N) for b in range(a+1,N) if row[a]!=row[b]]; random.shuffle(ps)
    for a,b in ps:
        if random.random()>dens: continue
        nb[a].add(b); nb[b].add(a)
        if not all(ok(x,y,nb) for x in (a,b) for y in nb[x]): nb[a].discard(b); nb[b].discard(a)
    return row,nb
def pits(row,nb,n,full=False):
    P=[()]
    for i in range(n):
        Q=[t+(v,) for t in P for v in range(len(row)) if row[v]==i and not any(u in nb[v] for u in t)]
        P=Q if full else P+Q
    return P
def search(W,row,nb,n):
    """vacant search, all rows roots; returns None (transversal) or (centres,B lists,X)"""
    R=set(range(n)); X={}; cen=[]; B=[]
    while R:
        S=set(R).union(*B) if B else set(R)
        cov=set().union(*[nb[a] for a in cen],*[nb[X[i]] for i in S if i in X]) if (cen or X) else set()
        c=[y for y in W if row[y] in S and y not in cov]
        if not c: return cen,B,X
        y=random.choice(c); hit={i for i,x in X.items() if x in nb[y]}
        if hit: assert not hit&S; cen.append(y); B.append(hit); continue
        while True:
            i=row[y]; assert not any(x in nb[y] for x in X.values()); X[i]=y
            if i in R: R.discard(i); cen=[]; B=[]; break
            j=next(j for j in range(len(B)) if i in B[j]); B[j].discard(i); cen=cen[:j+1]; B=B[:j+1]
            if B[j]: break
            y=cen.pop(); B.pop()
    return None
t0=time.time()
while time.time()-t0<45:
    n=random.randint(2,5); sz=[random.randint(1,4) for _ in range(n)]; N=sum(sz)
    row0=[i for i,s in enumerate(sz) for _ in range(s)]; L=60; p=[]
    for s in sz:
        c=sorted(random.sample(range(1,L),s-1)) if random.random()<.5 else [L*k//s for k in range(1,s)]
        p+=[b-a for a,b in zip([0]+c,c+[L])]
    m=lambda A: sum(p[v] for v in A)
    row,nb=gen(sz,lambda x,y,nb:m(nb[x]|nb[y])<=L,random.choice([.5,1,1])); st['graphs']+=1
    AP=pits(row,nb,n)
    for _ in range(8):
        w=[random.choice([0,1,1,2,3]) for _ in range(N)]
        if not any(w): continue
        V=[v for v in range(N) if w[v]]; rows=sorted({row[v] for v in V}); ren={r:i for i,r in enumerate(rows)}
        r2={v:ren[row[v]] for v in V}; nv=[nb[v]&set(V) for v in range(N)]
        top={};
        for v in V: top[r2[v]]=max(top.get(r2[v],0),w[v])
        W=[v for v in V if w[v]==top[r2[v]]]; res=search(W,r2,nv,len(rows))
        if res is None: continue
        cen,B,X=res; st['stuck']+=1; T=[[X[i] for i in b] for b in B]; Y=set(sum(T,[])); RB=set().union(*B)
        assert Y and Y<=set(W) and len(Y)==len(RB) and all(not nv[y]&Y for y in Y)
        st['multi']+=any(len(t)>1 for t in T)
        c=[0]*N; NY=set().union(*[nv[y] for y in Y]); W0=[v for v in W if r2[v] in RB and v not in NY]
        for v in NY: c[v]=len(nv[v]&Y)
        for v in W0: c[v]=1; assert any(v in nv[a] for a in cen)
        pc=sum(p[v]*c[v] for v in V); assert pc==sum(m(nv[y]) for y in Y)+m(W0)
        mid=0
        for a,t in zip(cen,T):
            assert all(x in nv[a] for x in t); s=random.choice(t); mid+=sum(m(nv[x]) for x in t if x!=s)+m(nv[s]|nv[a])
        assert pc<=mid<=L*len(Y); st['tight']+=pc==L*len(Y)
        O=[M for M in AP if all(w[v] for v in M)]; nu=max(sum(w[v] for v in M) for M in O)
        for M in O:
            if sum(w[v] for v in M)==nu: st['members']+=1; assert sum(c[v] for v in M)>=len(Y)
t0=time.time()
while time.time()-t0<20:
    n=random.randint(2,5); sz=[random.randint(1,5) for _ in range(n)]; rw=[i for i,s in enumerate(sz) for _ in range(s)]
    row,nb=gen(sz,lambda x,y,nb:len(nb[x]|nb[y])<=min(sz[rw[x]],sz[rw[y]]),1); IT=[set(t) for t in pits(row,nb,n,True)]; L=lcm(*sz); st['b_graphs']+=1
    for x in range(len(row)): assert sum(L//sz[row[u]] for u in nb[x])<=L
    for _ in range(30):
        C=set(); q=0
        for v in random.sample(range(len(row)),len(row)):
            if q+L//sz[row[v]]<L: C.add(v); q+=L//sz[row[v]]
        st['b_sets']+=1; assert any(not t&C for t in IT)
print("no violation",st)
