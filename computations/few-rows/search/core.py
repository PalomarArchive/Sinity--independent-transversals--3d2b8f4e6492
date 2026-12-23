"""Conflict patterns: rows (sorted by size of the row class), conflicts as bits.  Coordinates t_F, F without isolated labels.
Everything is averaged over the orders of the rows.  coords(n,N) builds lookup tables: pattern of <=N labels in <=n rows, bits -> coordinate id."""
import numpy as np, itertools as I
from functools import lru_cache
@lru_cache(None)
def pairs(rows): return tuple((i,j) for j in range(len(rows)) for i in range(j) if rows[i]!=rows[j])
def parts(k,m,p):
    if k==0: yield (); return
    if p==0: return
    for a in range(min(k,m),0,-1):
        for q in parts(k-a,a,p-1): yield (a,)+q
def patt(k,n): return [tuple(r for r,c in enumerate(p) for _ in range(c)) for p in parts(k,k,n)]
def movebits(b,src,dst,perm):
    pos={p:i for i,p in enumerate(dst)}; out=np.zeros_like(b)
    for i,(x,y) in enumerate(src): u,v=sorted((perm[x],perm[y])); out|=((b>>i)&1)<<pos[u,v]
    return out
@lru_cache(None)
def gens(rows):
    k=len(rows); g=[[i for i in range(k) if rows[i]==r] for r in sorted(set(rows))]; out=[]
    for x in g:
        for u,v in zip(x,x[1:]): p=list(range(k)); p[u],p[v]=v,u; out.append(tuple(p))
    for x,y in zip(g,g[1:]):
        if len(x)==len(y):
            p=list(range(k))
            for u,v in zip(x,y): p[u],p[v]=v,u
            out.append(tuple(p))
    return out
@lru_cache(None)
def table(rows):
    P=pairs(rows); a=np.arange(1<<len(P),dtype=np.int32); lab=a.copy(); ims=[movebits(a,P,P,p) for p in gens(rows)]
    while True:
        new=lab
        for im in ims: new=np.minimum(new,new[im])
        if (new==lab).all(): return lab
        lab=new
@lru_cache(None)
def normal(rows):
    by={}
    for i,r in enumerate(rows): by.setdefault(r,[]).append(i)
    g=sorted(by.values(),key=lambda x:-len(x)); perm=[0]*len(rows); c=0; pr=[]
    for r,x in enumerate(g):
        for i in x: perm[i]=c; c+=1; pr.append(r)
    return tuple(pr),tuple(perm)
class Coords:
    def __init__(s,n,N,keep=lambda rows:True):
        s.n,s.N=n,N; s.tab={():np.zeros(1,np.int32)}; s.key=[((),0)]; s.reps={():[0]}
        for k in range(1,N+1):
            for rows in patt(k,n):
                if not keep(rows): continue
                lab=table(rows); u,inv=np.unique(lab,return_inverse=True); P=pairs(rows); ids=np.zeros(len(u),np.int32); s.reps[rows]=u.tolist()
                for i,b in enumerate(u.tolist()):
                    used={a for q,p in enumerate(P) if b>>q&1 for a in p}
                    iso=next((a for a in range(k) if a not in used),None)
                    if iso is None: ids[i]=len(s.key); s.key.append((rows,b))
                    else:
                        r=tuple(x for a,x in enumerate(rows) if a!=iso); m={a:(a if a<iso else a-1) for a in range(k)}
                        E=[(m[P[q][0]],m[P[q][1]]) for q in range(len(P)) if b>>q&1]; ids[i]=s.id(r,E)
                s.tab[rows]=ids[inv]; table.cache_clear() if len(P)>18 else None
    def bits(s,rows,E): P=pairs(rows); pos={p:i for i,p in enumerate(P)}; return sum(1<<pos[tuple(sorted(e))] for e in E)
    def id(s,rows,E): pr,perm=normal(rows); return int(s.tab[pr][s.bits(pr,[(perm[a],perm[b]) for a,b in E])])
    def ids(s,rows,b): pr,perm=normal(rows); return s.tab[pr][movebits(b,pairs(rows),pairs(pr),perm)]
