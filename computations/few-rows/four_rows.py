"""python four_rows.py: expands the 13 terms of linear_4.json in the mean densities t_F and compares them with p - 1/8.
Prints, for every graph F (rows of its labels, adjacent pairs), the coefficient on the left and the contribution of each term."""
import json, itertools as I
from fractions import Fraction as Q
J=json.load(open('linear_4.json')); n=4
def canon(rows,E):
    used=sorted({v for e in E for v in e})
    if not used: return ((),())
    best=None
    R=sorted({rows[v] for v in used}); by=[[v for v in used if rows[v]==r] for r in R]
    for p in I.permutations(by):
        if [len(b) for b in p]!=sorted([len(b) for b in p],reverse=True): continue
        for loc in I.product(*[list(I.permutations(b)) for b in p]):
            order=[v for b in loc for v in b]; new={v:i for i,v in enumerate(order)}
            rr=tuple(i for i,b in enumerate(loc) for _ in b); ee=tuple(sorted(tuple(sorted((new[a],new[b]))) for a,b in E))
            k=(rr,ee)
            if best is None or k<best: best=k
    return best
def expand(rows,adj,non,sl):
    out={}
    def add(R,E,c):
        k=canon(R,E); out[k]=out.get(k,0)+c
    for m in range(1<<len(non)):
        E=[tuple(e) for e in adj]+[tuple(e) for i,e in enumerate(non) if m>>i&1]; c=Q((-1)**bin(m).count('1'))
        poly=[(list(rows),E,c)]
        for v in sl:
            q=[]
            for R,G,y in poly:
                q.append((R,G,y/2)); u=sorted(set(R)); w=len(R)
                for j in u:
                    if j!=R[v]: q.append((R+[j],G+[(v,w)],-y))
                if n>len(u): q.append((R+[max(R)+1],G+[(v,w)],-y*(n-len(u))))
            poly=q
        for R,G,y in poly: add(R,G,y)
    return {k:v for k,v in out.items() if v}
tot={}; ex=[]
for t in J['terms']:
    e=expand(t['rows'],t['conflict'],t['free_of_conflict'],t['slack']); ex.append((Q(t['weight']),t,e))
    for k,v in e.items(): tot[k]=tot.get(k,0)+Q(t['weight'])*v
L=expand([0,1,2,3],[],[list(p) for p in I.combinations(range(4),2)],[]); L[((),())]-=Q(1,8)
keys=sorted(set(L)|set(tot),key=lambda k:(len(k[1]),len(k[0]),k))
assert all(L.get(k,0)==tot.get(k,0) for k in keys)
if __name__=='__main__':
    print('coordinates',len(keys))
    for k in keys: print(k,'left',L.get(k,0),'|',' '.join('%d:%s'%(i+1,w*e[k]) for i,(w,t,e) in enumerate(ex) if k in e))
