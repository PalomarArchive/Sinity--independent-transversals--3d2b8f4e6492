"""Test of the main claim in the proof of Theorem 6.3, for any row sizes: if a set W of labels contains no independent transversal,
then it contains a partial transversal Y with p.c <= |Y| and with c_s <= n_s for all s. Y is found by trying all of them. Exact arithmetic.
Usage: python3 theorem_6_3_direct.py   (standard library, 45 seconds)"""
import random, time, itertools as I
from fractions import Fraction as F
random.seed(2312)
def ind(W,rows,row,nb):
    P=[()]
    for r in rows: P=P+[t+(v,) for t in P for v in W if row[v]==r and not any(u in nb[v] for u in t)]
    return P[1:]
def f(Y,W,row,nb,sz):
    R={row[y] for y in Y}; NY=set().union(*[nb[y] for y in Y])
    return sum(F(1,sz[row[v]]) for y in Y for v in nb[y])+sum(F(1,sz[row[v]]) for v in W if row[v] in R and v not in NY)-len(Y)
def graph(sz,small1,dens,first=()):
    row=[i for i,s in enumerate(sz) for _ in range(s)]; N=len(row); b=max(sz); nb=[set() for _ in row]
    ps=[(x,y) for x in range(N) for y in range(x+1,N) if row[x]!=row[y]]; random.shuffle(ps); ps=list(first)+ps
    for i,(x,y) in enumerate(ps):
        if y in nb[x] or (i>=len(first) and random.random()>dens): continue
        nb[x].add(y); nb[y].add(x)
        ok=not small1 or all(sz[row[v]]==b or len(nb[v])<=1 for v in (x,y))
        if not ok or any(len(nb[u]|nb[v])>min(sz[row[u]],sz[row[v]]) for u in (x,y) for v in nb[u]): nb[x].discard(y); nb[y].discard(x)
    return row,nb
t0=time.time(); st=dict(sets=0,largest=F(-9),mixed=0)
while time.time()-t0<45:
    b=random.randint(3,6); n=random.randint(2,6); sz=[random.choice([b,b,random.randint(2,b)]) for _ in range(n)]
    if max(sz)<b: continue
    row,nb=graph(sz,True,random.choice([.7,1,1])); N=len(row)
    for _ in range(6):
        Vp={v for v in range(N) if random.random()<random.choice([.6,.9,1])}
        if not Vp: continue
        rows=sorted({row[v] for v in Vp}); nv=[nb[v]&Vp for v in range(N)]
        W=[v for v in Vp if random.random()<.6]
        for r in rows:
            if not any(row[v]==r for v in W): W.append(random.choice([v for v in Vp if row[v]==r]))
        order=W[:]; random.shuffle(order)
        P=ind(W,rows,row,nv)
        while any(len(t)==len(rows) for t in P):          # shrink W until no transversal, keep one label per row
            c=[v for v in order if v in W and sum(row[u]==row[v] for u in W)>1]
            if not c: break
            W.remove(c[0]); P=ind(W,rows,row,nv)
        if any(len(t)==len(rows) for t in P): continue
        st['sets']+=1; best=None
        for Y in P:
            R={row[y] for y in Y}; NY=set().union(*[nv[y] for y in Y]); c=[0]*(b+1); m=[0]*(b+1)
            for y in Y:
                m[sz[row[y]]]+=sz[row[y]]
                for v in nv[y]: c[sz[row[v]]]+=1
            for v in W:
                if row[v] in R and v not in NY: c[sz[row[v]]]+=1
            if all(sum(c[:s+1])<=sum(m[:s+1]) for s in range(b+1)):
                q=f(Y,W,row,nv,sz); assert q<=0; best=q if best is None else min(best,q)
        assert best is not None,(sz,nb,W,Vp); st['largest']=max(st['largest'],best); st['mixed']+=len({sz[r] for r in rows})>1
print('no violation',{k:str(v) for k,v in st.items()})
