"""python equality.py n: the two finite facts used for equality, from full_<n>.json alone.
(a) a pattern of n labels has a positive coefficient exactly if it does not occur in the ring of n rows;
(b) there is a term with n-1 labels of one row, no conflicts, and one slack factor."""
import sys,json
import numpy as np
from itertools import permutations,product
n=int(sys.argv[1]); J=json.load(open('full_%d.json'%n)); assert J['rows']==n
assert all(int(t[3])>0 for t in J['terms']) and int(J['denominator'])>0
def parts(k,m):
    if k==0: yield (); return
    for a in range(min(k,m),0,-1):
        for q in parts(k-a,a): yield (a,)+q
listed={}; fact_b=False; kinds={0:0,1:0,2:0}
for rows,con,S,w in J['terms']:
    kinds[len(S)]+=1; assert len(rows)==n-len(S)
    if not S: listed.setdefault(tuple(rows),[]).append(con)
    if len(S)==1 and set(rows)=={0} and not con: fact_b=True
total=inring=0; types=0; bad=0
for p in parts(n,n):
    rows=tuple(r for r,c in enumerate(p) for _ in range(c)); types+=1; k=len(p)
    P=[(i,j) for j in range(n) for i in range(j) if rows[i]!=rows[j]]; pos={e:a for a,e in enumerate(P)}; K=len(P)
    code=np.arange(1<<K,dtype=np.int64)
    # symmetries: swap neighbours inside a row class, swap two classes of equal size
    cls=[[i for i in range(n) if rows[i]==r] for r in range(k)]; perms=[]
    for c in cls:
        for u,v in zip(c,c[1:]): q=list(range(n)); q[u],q[v]=v,u; perms.append(q)
    for c,d in zip(cls,cls[1:]):
        if len(c)==len(d):
            q=list(range(n))
            for u,v in zip(c,d): q[u],q[v]=v,u
            perms.append(q)
    images=[]
    for q in perms:
        im=np.zeros_like(code)
        for a,(i,j) in enumerate(P): im|=((code>>a)&1)<<pos[tuple(sorted((q[i],q[j])))]
        images.append(im)
    L=np.zeros(1<<K,bool)
    for con in listed.pop(rows,[]): L[sum(1<<pos[tuple(sorted(e))] for e in con)]=True
    R=np.zeros(1<<K,bool)
    # ring: rows Z/n, halves 0 and 1; half 1 of row i is joined completely to half 0 of row i+1
    H=np.array(list(product((0,1),repeat=n)),dtype=np.int64)
    for q in permutations(range(1,n),k-1):
        q=(0,)+q; c=np.zeros(len(H),np.int64)
        for a,(i,j) in enumerate(P):
            x,y=q[rows[i]],q[rows[j]]
            if (x+1)%n==y: c|=((H[:,i]==1)&(H[:,j]==0)).astype(np.int64)<<a
            if (y+1)%n==x: c|=((H[:,j]==1)&(H[:,i]==0)).astype(np.int64)<<a
        R[c]=True
    lab=code.copy()
    while True:
        new=lab
        for im in images: new=np.minimum(new,new[im])
        if (new==lab).all(): break
        lab=new
    m=len(code); hitL=np.zeros(m,bool); np.logical_or.at(hitL,lab[L],True); hitR=np.zeros(m,bool); np.logical_or.at(hitR,lab[R],True)
    reps=lab==code; total+=int(reps.sum()); inring+=int((reps&hitR).sum()); bad+=int((reps&(hitL==hitR)).sum())
assert not listed, 'row types not in normal form: %s'%list(listed)[:3]
print('n',n,'terms by slack factors',kinds,'patterns',total,'in the ring',inring,'exceptions',bad,'fact (b)',fact_b)
assert bad==0 and fact_b
