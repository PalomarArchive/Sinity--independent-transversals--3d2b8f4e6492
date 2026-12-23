"""Runs the proof of Theorem 6.3 as an algorithm and checks each count in it, in integers.
Two row sizes: k+1 (labels with at most one conflict) and n with k+1 < n <= 2k (at most n-k conflicts).
Usage: python3 theorem_6_3.py SECONDS SEED   (standard library)"""
import random,sys,time
from fractions import Fraction as F
secs=float(sys.argv[1]); random.seed(int(sys.argv[2]))
def find_it(rows,W,nb,row):
    rows=sorted(rows,key=lambda i:len(W[i])); M=[]
    def rec(i):
        if i==len(rows): return True
        for v in W[rows[i]]:
            if all(v not in nb[u] for u in M):
                M.append(v)
                if rec(i+1): return True
                M.pop()
        return False
    return {row[v]:v for v in M} if rec(0) else None
def search(M,r,W,nb,row):
    """M an IT of W on its rows, r another row. Returns (M', {leaf: centre}, rows) or None if an IT with r exists."""
    M=dict(M); X=[]            # list of (centre, its leaves)
    while True:
        Y={y for _,L in X for y in L}; R={r}|{row[y] for y in Y}; dom=Y|{a for a,_ in X}
        new=[v for i in R for v in W[i] if not nb[v]&dom]
        if not new: return M,{y:a for a,L in X for y in L},R-{r}
        a=random.choice(new); L=[y for y in M.values() if y in nb[a]]
        if L: X.append((a,L)); continue
        if row[a]==r: return None
        j=next(j for j,(_,L) in enumerate(X) if M[row[a]] in L); old=M[row[a]]; M[row[a]]=a
        X=X[:j+1]; X[j]=(X[j][0],[y for y in X[j][1] if y!=old])
        if not X[j][1]: X.pop()  # this centre is now free; it is found again as a new label
cnt={}; t0=time.time()
while time.time()-t0<secs:
    k=random.choice([2,2,2,3,4]); n=random.randint(k+2,2*k); m=random.randint(3,8 if k==2 else 6)
    size=[random.choice([k+1,n]) for _ in range(m)]; row=[i for i in range(m) for _ in range(size[i])]; N=len(row)
    cap=[size[row[v]]-k for v in range(N)]; nb=[set() for _ in range(N)]
    pairs=[(x,y) for x in range(N) for y in range(x) if row[x]!=row[y]]; random.shuffle(pairs)
    for x,y in pairs:
        if len(nb[x])<cap[x] and len(nb[y])<cap[y] and random.random()<.95: nb[x].add(y); nb[y].add(x)
    keep=random.choice([1,1,.9,.7]); V1={v for v in range(N) if random.random()<keep}; nb=[b&V1 for b in nb]
    W={i:[v for v in V1 if row[v]==i] for i in range(m)}; W={i:w for i,w in W.items() if w}
    while find_it(W,W,nb,row):
        big=[i for i in W if len(W[i])>1]
        if not big: break
        i=random.choice(big); W[i].remove(random.choice(W[i]))
    if find_it(W,W,nb,row): continue
    S=[i for i in W if size[i]==k+1]; order=S+[i for i in W if size[i]==n]; Q=[]
    for i in order:                      # small rows first; stop at the first row that cannot be added
        M=find_it(Q,W,nb,row) or {}
        if find_it(Q+[i],W,nb,row): Q.append(i)
        elif i in S or not set(S)-set(Q): r=i; break
    M,cen,R0=search(M,r,W,nb,row)
    Y=set(cen); small_root=size[r]==k+1
    assert Y and all(set(W[i])<=set().union(*(nb[y]|nb[cen[y]] for y in Y)) for i in R0|{r})
    assert all(len(nb[y]|nb[cen[y]])<=size[row[y]] for y in Y)
    if not small_root:
        while True:
            RY={row[y] for y in Y}; add=[i for i in S if i not in RY and any(row[v]==i for y in Y for v in nb[y])]
            if not add: break
            Y.add(M[add[0]])
    RY={row[y] for y in Y}; assert len(RY)==len(Y) and not any(x in nb[y] for x in Y for y in Y)
    NY=set().union(*(nb[y] for y in Y)); c={v:sum(v in nb[y] for y in Y) for v in NY}
    for i in RY:
        for v in W[i]: c.setdefault(v,1)
    tot=sum(c.values()); sm=sum(x for v,x in c.items() if size[row[v]]==k+1)
    assert tot<=sum(size[i] for i in RY) and sm<=sum(size[i] for i in RY if size[i]==k+1)
    f=sum(F(x,size[row[v]]) for v,x in c.items())-len(Y); assert f<=0
    key=(k,'small root' if small_root else 'large root, %s rows added'%('no' if len(Y)==len(cen) else 'some')); a=cnt.get(key,(0,-9)); cnt[key]=(a[0]+1,max(a[1],f))
for q in sorted(cnt): print(q,cnt[q][0],'sets W, largest f(Y)',cnt[q][1])
