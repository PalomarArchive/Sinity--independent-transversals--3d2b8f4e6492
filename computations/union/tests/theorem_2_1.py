"""Test of the proof of Theorem 2.1, in floating point: for random matrices with row sums 1 and column sums c_j <= 1 it builds
unit vectors v_j with sum c_j v_j v_j^T = I and compares p, the mixed discriminant D and n!/n^n. The proof says p >= D >= n!/n^n.
Usage: python3 theorem_2_1.py   (standard library)"""
import random,itertools,math
random.seed(3)
# projection of rank n with prescribed diagonal, by Givens rotations
def horn(c,n):
    m=len(c); # start: diag 1^n 0^(m-n), rows of frame W (m x n), rotate pairs to fix norms
    W=[[1.0 if i==j else 0.0 for j in range(n)] for i in range(m)]
    todo=list(range(m)); need=sorted(range(m),key=lambda j:c[j]); out={}
    # repeatedly: smallest target t; take two rows with norms a<=t<=b, rotate so one has norm t
    rows=[W[i] for i in range(m)]
    for j in need[:-1]:
        t=c[j]; nr=[sum(x*x for x in r) for r in rows]
        k=min(range(len(rows)),key=lambda i:abs(nr[i]-t))
        if abs(nr[k]-t)<1e-7: out[j]=rows.pop(k); continue
        order=sorted(range(len(rows)),key=lambda i:nr[i])
        lo=max((i for i in order if nr[i]<=t+1e-12),key=lambda i:nr[i]); hi=min((i for i in order if nr[i]>=t-1e-12 and i!=lo),key=lambda i:nr[i])
        a,b=0.0,math.pi/2; f=lambda th:sum((math.cos(th)*x+math.sin(th)*y)**2 for x,y in zip(rows[lo],rows[hi]))
        for _ in range(80):
            q=(a+b)/2
            if f(q)<t:a=q
            else:b=q
        s,co=math.sin(a),math.cos(a); u=[co*x+s*y for x,y in zip(rows[lo],rows[hi])]; v=[-s*x+co*y for x,y in zip(rows[lo],rows[hi])]
        out[j]=u; rows=[r for i,r in enumerate(rows) if i not in(lo,hi)]+[v]
    out[need[-1]]=rows[0]; return [out[j] for j in range(m)]
def det(M):
    M=[r[:] for r in M]; n=len(M); d=1
    for i in range(n):
        p=max(range(i,n),key=lambda k:abs(M[k][i]))
        if abs(M[p][i])<1e-14:return 0
        if p!=i:M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for k in range(i+1,n):
            q=M[k][i]/M[i][i]; M[k]=[x-q*y for x,y in zip(M[k],M[i])]
    return d
cnt=0;w1=w2=9;err=0
while cnt<400:
    n=random.choice((2,3,4)); m=random.randint(n,n+3)
    a=[[random.random()**3 for _ in range(m)] for _ in range(n)]
    for _ in range(300):
        a=[[x/sum(r) for x in r] for r in a]; c=[sum(a[i][j] for i in range(n)) for j in range(m)]
        a=[[a[i][j]/max(1,c[j]) for j in range(m)] for i in range(n)]
    a=[[x/sum(r) for x in r] for r in a]; c=[sum(a[i][j] for i in range(n)) for j in range(m)]
    if max(c)>1+1e-9: continue
    W=horn([min(1,x) for x in c],n)
    err=max([err]+[abs(sum(W[j][p]*W[j][q] for j in range(m))-(p==q)) for p in range(n) for q in range(n)]+[abs(sum(x*x for x in W[j])-c[j]) for j in range(m)])
    V=[[x/math.sqrt(c[j]) for x in W[j]] for j in range(m)]
    P=Dm=0
    for J in itertools.permutations(range(m),n):
        p=math.prod(a[i][J[i]] for i in range(n)); P+=p; Dm+=p*det([V[j] for j in J])**2
    b=math.factorial(n)/n**n; w1=min(w1,P/Dm); w2=min(w2,Dm/b); cnt+=1
print("400 matrices, error of sum c_j v_j v_j^T = I:",err,"least p/D",w1,"least D/(n!/n^n)",w2)
assert err<1e-6 and min(w1,w2)>1-1e-6; print("no violation")
