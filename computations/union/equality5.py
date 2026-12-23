"""The two facts about five_rows_certificate.json used in the case of equality (Section 3.2 of the paper):
(1) the density patterns are exactly the six-label patterns in at most five rows that do not occur in disjoint cliques;
(2) some slack term has four labels of one row, all in conflict with a label y of another row, with xy one of these conflicts.
Also: every graph on at most 4 labels that is no union of classes extends to such patterns only (part of 1), and a small test that a
graph that is no union of classes shows it on at most 4 labels.
Usage: python3 equality5.py five_rows_certificate.json"""
import itertools as I, json, sys
C=json.load(open(sys.argv[1]))
PR=[(i,j) for j in range(6) for i in range(j)]
def shapes(k,mx,parts):
    if k==0: yield (); return
    if parts==0: return
    for x in range(min(k,mx),0,-1):
        for r in shapes(k-x,x,parts-1): yield (x,)+r
def rowsof(sh): return [i for i,s in enumerate(sh) for _ in range(s)]
def clique(row,E):                       # is there a partition into classes with: conflict <=> same class, for labels of different rows
    k=len(row); c=list(range(k))
    for a,b in E:
        x,y=c[a],c[b]; c=[x if z==y else z for z in c]
    return all(row[a]==row[b] or (c[a]!=c[b]) or (a,b) in E for a,b in I.combinations(range(k),2))
canon={}
for sh in shapes(6,6,5):
    row=rowsof(sh); al=[p for p in I.permutations(range(6)) if all((row[a]==row[b])==(row[p[a]]==row[p[b]]) for a,b in I.combinations(range(6),2))]
    gens=[]
    for a in range(5):                   # generators: swaps inside a row, swaps of neighbouring rows of equal size
        if row[a]==row[a+1]: p=list(range(6)); p[a],p[a+1]=a+1,a; gens.append(p)
    st=[sum(sh[:i]) for i in range(len(sh))]
    for i in range(len(sh)-1):
        if sh[i]==sh[i+1]:
            p=list(range(6))
            for t in range(sh[i]): p[st[i]+t],p[st[i+1]+t]=st[i+1]+t,st[i]+t
            gens.append(p)
    cr=[e for e in PR if row[e[0]]!=row[e[1]]]; seen={}
    for bits in range(1<<len(cr)):
        E=frozenset(e for b,e in enumerate(cr) if bits>>b&1)
        if E in seen: continue
        seen[E]=E; q=[E]
        while q:
            X=q.pop()
            for p in gens:
                Y=frozenset(tuple(sorted((p[a],p[b]))) for a,b in X)
                if Y not in seen: seen[Y]=E; q.append(Y)
    canon[sh]=(row,seen)
allp={(sh,E):clique(canon[sh][0],E) for sh in canon for E in set(canon[sh][1].values())}
def key(rows,ed):
    g={}
    for v,r in enumerate(rows): g.setdefault(r,[]).append(v)
    gr=sorted(g.values(),key=len,reverse=True); pos={v:i for i,v in enumerate(v for x in gr for v in x)}; sh=tuple(map(len,gr))
    return sh,canon[sh][1][frozenset(tuple(sorted((pos[a],pos[b]))) for a,b in ed)]
dens={key(r,e) for r,e,c in C['densities']}; bad={k for k,x in allp.items() if not x}
print('patterns',len(allp),'not in cliques',len(bad),'density patterns',len(dens),'same set',dens==bad)
star=[(r,e,xy,c) for r,e,xy,c in C['slack'] if sorted(map(r.count,set(r)))==[1,4] and len(e)==4]
print('star terms in the slack part:',star)
n=0                                       # locality: checked on all graphs with at most 6 labels
for (sh,E),x in allp.items():
    row=canon[sh][0]
    loc=all(clique([row[v] for v in S],{(S.index(a),S.index(b)) for a,b in E if a in S and b in S}) for k in (3,4) for S in I.combinations(range(6),k))
    assert loc==x; n+=1
print('locality on at most 4 labels: patterns',n,'no exception')
