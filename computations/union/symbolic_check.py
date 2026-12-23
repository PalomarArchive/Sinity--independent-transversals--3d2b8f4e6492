"""Exact check of four_rows_certificate.json: signs, and identity (3.2) of the paper by comparing coefficients.
Usage: python3 symbolic_check.py four_rows_certificate.json
A term is expanded into monomials E[prod of conflict indicators]. After averaging over the orders of the rows a
monomial depends only on its graph without isolated labels, up to isomorphism. So equal coefficients of these
classes prove the identity for ALL graphs, weighted or not. No random graphs are used."""
import json,sys,itertools
from fractions import Fraction as F
from functools import lru_cache
C=json.load(open(sys.argv[1]))
@lru_cache(None)
def canon(rows,edges):
    used=sorted({v for e in edges for v in e})
    if not used: return ((),())
    best=None
    # labels grouped by row; try all orders of labels, rows renamed by first appearance
    for p in itertools.permutations(used):
        pos={v:i for i,v in enumerate(p)};ren={};rr=[]
        for v in p: rr.append(ren.setdefault(rows[v],len(ren)))
        if any(rr[i]>rr[i+1] for i in range(len(rr)-1)): continue
        k=(tuple(rr),tuple(sorted(tuple(sorted((pos[a],pos[b]))) for a,b in edges)))
        if best is None or k<best: best=k
    return best
def E(*a): return frozenset(tuple(sorted(e)) for e in a)
def mul(P,Q):
    R={}
    for a,x in P.items():
        for b,y in Q.items():
            k=a|b;R[k]=R.get(k,0)+x*y      # e*e=e for the same two samples
    return R
def exact(rows,idx,edges):
    """polynomial of the indicator: the labels idx have exactly the conflicts `edges`"""
    ed={tuple(sorted(e)) for e in edges}
    assert all(rows[a]!=rows[b] for a,b in ed)
    P={E():F(1)}
    for a,b in itertools.combinations(sorted(idx),2):
        if rows[a]==rows[b]: continue
        P=mul(P,{E((a,b)):F(1)} if (a,b) in ed else {E():F(1),E((a,b)):F(-1)})
    return P
def add(T,rows,P,c):
    for k,x in P.items():
        g=canon(tuple(rows),k);T[g]=T.get(g,F(0))+c*x
def psd(Y):
    n=len(Y);A=[[F(x) for x in r] for r in Y];rank=0
    assert all(len(r)==n for r in A) and all(A[i][j]==A[j][i] for i in range(n) for j in range(n))
    for i in range(n):
        d=A[i][i]
        if d<0: return None
        if d==0:
            if any(A[i][j]!=0 for j in range(i,n)): return None
            continue
        rank+=1
        for j in range(i+1,n):
            if A[j][i]!=0:
                f=A[j][i]/d
                for k in range(i,n): A[j][k]-=f*A[i][k]
    return rank
def terms():
    out=[]
    for s in C['squares']:
        t=s['rows'];n0=len(t);T={};fl=s['flags'];Y=s['Y']
        assert len(fl)==len(Y)
        for i,(ra,ea) in enumerate(fl):
            pa=exact(t+ra,range(n0+len(ra)),[*map(tuple,s['conflicts'])]+[tuple(e) for e in ea])
            for j in range(i,len(fl)):
                y=F(Y[i][j])
                if y==0: continue
                rb,eb=fl[j];sh=lambda v: v if v<n0 else v+len(ra)
                rows=t+ra+rb
                pb=exact(rows,list(range(n0))+list(range(n0+len(ra),len(rows))),[*map(tuple,s['conflicts'])]+[tuple(map(sh,e)) for e in eb])
                add(T,rows,mul(pa,pb),y*(1 if i==j else 2))
        out.append(('square',T))
    T={}
    for rows,ed,(x,y),c in C['union']:
        assert F(c)>0 and [x,y] in ed and len(rows)==4
        P=exact(rows,range(4),ed);add(T,rows,P,F(c))
        for j in range(4):
            q={}
            if rows[x]!=j: q[E((x,4))]=F(1)
            if rows[y]!=j: q[E((y,4))]=F(1)
            if len(q)==2: q[E((x,4),(y,4))]=F(-1)
            add(T,rows+[j],mul(P,q),-F(c))
    out.append(('union',T));T={}
    for rows,ed,c in C['rest']:
        assert F(c)>0 and len(rows)==5
        add(T,rows,exact(rows,range(5),ed),F(c))
    out.append(('rest',T));return out
if __name__=='__main__':
    print('ranks of Y (None = not PSD):',[(len(s['Y']),psd(s['Y'])) for s in C['squares']], 'union',len(C['union']),'rest',len(C['rest']))
    L={};add(L,[0,1,2,3],exact([0,1,2,3],range(4),[]),F(1));add(L,[0,1,2,3],{E():F(1)},F(-3,32))
    R={}
    for name,T in terms():
        for k,x in T.items(): R[k]=R.get(k,F(0))+x
    keys=set(L)|set(R);bad=[k for k in keys if L.get(k,0)!=R.get(k,0)]
    print('classes of monomials met',len(keys),'coefficients that differ',len(bad))
    for k in bad[:8]: print(k,L.get(k,0),R.get(k,0),float(R.get(k,0)))
    # all classes possible on five labels in at most four rows, and all graphs
    al=set();gr={}
    for rows in itertools.product(range(4),repeat=5):
        if list(rows)!=sorted(rows) or any(b-a>1 for a,b in zip(rows,rows[1:])) or rows[0]: continue
        pr=[p for p in itertools.combinations(range(5),2) if rows[p[0]]!=rows[p[1]]]
        for m in range(1<<len(pr)):
            e=E(*[pr[i] for i in range(len(pr)) if m>>i&1]);al.add(canon(rows,e))
    print('dimension bound: classes without isolated labels on <=5 labels in <=4 rows:',len(al))
