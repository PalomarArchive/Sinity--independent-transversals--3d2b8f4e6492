"""Equality for n=4,5: (1) the density patterns H'_j are exactly the patterns of n+1 labels in at most n rows that do not occur in a
disjoint union of cliques; (2) some union term has the pattern 'n-1 labels of one row, all in conflict with one label of another row'.
Usage: python3 equality_check.py four_rows_certificate.json five_rows_certificate.json   (needs NumPy)
"""
import itertools as I, json, sys
from fractions import Fraction as F
import numpy as np
def parts(k,m,mx=99):
    if k==0: yield (); return
    if m==0: return
    for x in range(min(k,mx),0,-1):
        for r in parts(k-x,m-1,x): yield (x,)+r
for f,n,dk,sk in ((sys.argv[1],4,'rest','union'),(sys.argv[2],5,'densities','slack')):
    C=json.load(open(f)); k=n+1; pr=list(I.combinations(range(k),2)); bit={e:i for i,e in enumerate(pr)}; tab={}; non={}
    for sh in parts(k,n):
        row=[i for i,s in enumerate(sh) for _ in range(s)]; cross=sum(1<<bit[e] for e in pr if row[e[0]]!=row[e[1]])
        al=np.arange(1<<len(pr)); best=al.copy()
        for q in I.permutations(range(k)):
            if any((row[a]==row[b])!=(row[q[a]]==row[q[b]]) for a,b in pr): continue
            im=np.zeros_like(al)
            for (a,b),i in bit.items(): im|=((al>>i)&1)<<bit[tuple(sorted((q[a],q[b])))]
            np.minimum(best,im,out=best)
        tab[sh]=best; bad=set()
        for m in np.unique(best):
            m=int(m)
            if m&~cross: continue
            comp=list(range(k))
            for (a,b),i in bit.items():
                if m>>i&1: x,y=comp[a],comp[b]; comp=[x if c==y else c for c in comp]
            if any(comp[a]==comp[b] and row[a]!=row[b] and not m>>bit[a,b]&1 for a,b in pr): bad.add(m)
        non[sh]=bad
    seen=set()
    for rows,ed,c in C[dk]:
        assert F(c)>0 and len(rows)==k; g={}
        for v,x in enumerate(rows): g.setdefault(x,[]).append(v)
        gr=sorted(g.values(),key=len,reverse=True); pos={v:i for i,v in enumerate(v for x in gr for v in x)}
        key=(tuple(map(len,gr)),int(tab[tuple(map(len,gr))][sum(1<<bit[tuple(sorted((pos[a],pos[b])))] for a,b in ed)]))
        assert key not in seen; seen.add(key)
    want={(sh,m) for sh,b in non.items() for m in b}
    star=[(rows,ed,xy,c) for rows,ed,xy,c in C[sk] if len(rows)==n and sorted(rows.count(x) for x in set(rows))==[1,n-1] and len(ed)==n-1 and F(c)>0]
    print(n,'density patterns',len(seen),'equal to all patterns outside clique unions:',seen==want,'| star terms',star)
