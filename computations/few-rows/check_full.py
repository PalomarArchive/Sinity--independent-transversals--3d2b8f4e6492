"""python check_full.py FILE graphs seed [density] : both sides of the identity in full_<n>.json from the definitions, in integers, on random weighted conflict graphs without degree condition.
Uses only the file.  Terms: [rows, conflicts, slack labels, numerator]; all other pairs in different rows are free of conflict."""
import sys,json; import numpy as np; from itertools import permutations,product; from fractions import Fraction as F
C=json.load(open(sys.argv[1])); n=C['rows']; rng=np.random.default_rng(int(sys.argv[3])); den=int(C['denominator']); assert F(C['goal'])==F(2,2**n); groups={}
for rows,con,S,w in C['terms']:
    P={p:i for i,p in enumerate((i,j) for j in range(len(rows)) for i in range(j) if rows[i]!=rows[j])}; w=int(w); assert w>0 and max(rows)<n and all(0<=x<len(rows) for x in S)
    g=groups.setdefault((tuple(rows),tuple(S)),{}); c=sum(1<<P[tuple(e)] for e in con); g[c]=g.get(c,0)+w
print('terms',len(C['terms']),'kinds',len(groups),flush=True)
for trial in range(int(sys.argv[2])):
    M=int(rng.integers(3,7)); sz=[int(rng.integers(1,3)) for _ in range(n)]; w=[]
    for s in sz: cut=np.sort(rng.choice(np.arange(1,M),s-1,replace=False)); w.append(np.diff(np.r_[0,cut,M]).astype(np.int64))
    p=float(sys.argv[4]) if len(sys.argv)>4 else float(rng.choice([.05,.1,.2,.4])); A={}
    for r in range(n):
        for s in range(r): X=(rng.random((sz[r],sz[s]))<p).astype(np.int64); A[r,s]=X; A[s,r]=X.T
    sl=[M-2*sum(A[r,s]@w[s] for s in range(n) if s!=r) for r in range(n)]
    def tuples(rr): return np.array(list(product(*[range(sz[r]) for r in rr])),dtype=np.int64).reshape(-1,len(rr))
    def weights(rr,S):
        t=tuples(rr); W=np.ones(len(t),np.int64); a=0; code=np.zeros(len(t),np.int64)
        for i,r in enumerate(rr): W*=w[r][t[:,i]]
        for x in S: W*=sl[rr[x]][t[:,x]]
        for j in range(len(rr)):
            for i in range(j):
                if rr[i]!=rr[j]: code|=A[rr[i],rr[j]][t[:,i],t[:,j]]<<a; a+=1
        return code,W
    code,W=weights(tuple(range(n)),()); left=F(int(W[code==0].sum()),M**n)-F(C['goal']); right=F(0)
    for (rows,S),L in groups.items():
        k=max(rows)+1; tot=0; cnt=0
        for q in permutations(range(n),k):
            code,W=weights(tuple(q[r] for r in rows),S); cnt+=1; tot+=sum(L.get(c,0)*x for c,x in zip(code.tolist(),W.tolist()))
        right+=F(tot,cnt*M**len(rows)*(2*M)**len(S))
    right/=den; print('labels',sz,'mass unit 1/%d'%M,'least slack',min(int(x.min()) for x in sl),'/',2*M,'P - goal =',left,'EQUAL' if left==right else 'DIFFERENT %s'%float(right),flush=True); assert left==right
