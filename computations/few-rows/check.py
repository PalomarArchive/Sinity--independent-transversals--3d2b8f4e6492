"""python check.py FILE graphs seed : evaluates both sides of the identity in linear_<n>.json from the definitions, in integers and fractions, on random
weighted conflict graphs (without any degree condition).  Shares no code with the search."""
import sys,json; import numpy as np; from itertools import permutations,product; from fractions import Fraction as F
C=json.load(open(sys.argv[1])); n=C['rows']; rng=np.random.default_rng(int(sys.argv[3])); terms=C['terms']; assert F(C['goal'])==F(2,2**n)
for t in terms:
    assert F(t['weight'])>0; a={tuple(e) for e in t['conflict']}; b={tuple(e) for e in t['free_of_conflict']}; R=t['rows']; assert not a&b and all(i<j and R[i]!=R[j] for i,j in a|b) and all(0<=x<len(R) for x in t['slack']) and max(R)<n
groups={}
for t in terms: groups.setdefault((tuple(t['rows']),tuple(t['slack'])),[]).append(t)
for trial in range(int(sys.argv[2])):
    M=int(rng.integers(3,9)); sz=[int(rng.integers(1,4 if n<6 else 3)) for _ in range(n)]; w=[]
    for s in sz: cut=np.sort(rng.choice(np.arange(1,M),s-1,replace=False)); w.append(np.diff(np.r_[0,cut,M]).astype(np.int64))
    p=float(rng.choice([.05,.1,.2,.4])); A={}
    for r in range(n):
        for s in range(r): X=(rng.random((sz[r],sz[s]))<p).astype(np.int64); A[r,s]=X; A[s,r]=X.T
    sl=[M-2*sum(A[r,s]@w[s] for s in range(n) if s!=r) for r in range(n)]      # slack times 2M
    def tuples(rr): return np.array(list(product(*[range(sz[r]) for r in rr])),dtype=np.int64).reshape(-1,len(rr))
    t=tuples(range(n)); W=np.ones(len(t),np.int64)
    for i in range(n): W*=w[i][t[:,i]]
    for (r,s),X in A.items(): W*=1-X[t[:,r],t[:,s]]
    left=F(int(W.sum()),M**n)-F(C['goal']); tot={}
    for q in permutations(range(n)):
        for (rows,S),L in groups.items():
            rr=tuple(q[r] for r in rows); key=(rr,S)
            if key not in tot:
                t=tuples(rr); W=np.ones(len(t),np.int64); P=[(i,j) for j in range(len(rr)) for i in range(j) if rr[i]!=rr[j]]; ix={e:a for a,e in enumerate(P)}
                for i,r in enumerate(rr): W*=w[r][t[:,i]]
                for x in S: W*=sl[rr[x]][t[:,x]]
                code=np.zeros(len(t),np.int64)
                for a,(i,j) in enumerate(P): code|=A[rr[i],rr[j]][t[:,i],t[:,j]]<<a
                v=F(0); D=M**len(rr)*(2*M)**len(S)
                for u in L:
                    f=sum(1<<ix[tuple(e)] for e in u['conflict']); g=sum(1<<ix[tuple(e)] for e in u['free_of_conflict']); v+=F(u['weight'])*int(W[(code&f==f)&(code&g==0)].sum())
                tot[key]=[v/D,0]
            tot[key][1]+=1
    right=sum(v*c for v,c in tot.values())/len(list(permutations(range(n))))
    print('labels',sz,'mass unit 1/%d'%M,'least slack',min(int(x.min()) for x in sl),'/',2*M,'P - goal =',left,'EQUAL' if left==right else 'DIFFERENT %s'%float(right),flush=True); assert left==right
