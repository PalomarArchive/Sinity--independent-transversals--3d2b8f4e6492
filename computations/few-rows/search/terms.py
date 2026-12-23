"""Expansion of the building blocks in the coordinates t_F."""
from core import *
from fractions import Fraction
def supersets(rows,b):
    K=len(pairs(rows)); z=np.array([0],dtype=np.int64); sg=np.array([1.])
    for i in range(K):
        if not b>>i&1: z=np.concatenate([z,z|1<<i]); sg=np.concatenate([sg,-sg])
    return z|b,sg
def density(C,rows,b):
    z,sg=supersets(rows,b); return np.bincount(C.tab[rows][z],weights=sg,minlength=len(C.key))
def slackprod(C,rows,b,S):
    """density of the exact pattern (rows,b) times prod_{x in S} (1/2 - conflict mass of x), mean over the orders of the rows"""
    n=C.n; z,sg=supersets(rows,b); out=np.zeros(len(C.key)); S=tuple(S)
    def rec(a,rw,edges,w,used):
        if a==len(S):
            P0=pairs(rows); P1=pairs(rw); pos={p:i for i,p in enumerate(P1)}; add=sum(1<<pos[e] for e in edges)
            pr,perm=normal(rw); out[:]+=w*np.bincount(C.tab[pr][movebits(z|add,P1,pairs(pr),perm)],weights=sg,minlength=len(out)); return
        rec(a+1,rw,edges,w*.5,used)
        x=S[a]; m=len(rw)
        for j in range(used+1):
            if j==rows[x]: continue
            c=n-used if j==used else 1
            if c<=0: continue
            rec(a+1,rw+(j,),edges+[(x,m)],-w*c,max(used,j+1))
    rec(0,rows,[],1.,max(rows)+1 if rows else 0); return out
def objective(C):
    n=C.n; return density(C,tuple(range(n)),0)
