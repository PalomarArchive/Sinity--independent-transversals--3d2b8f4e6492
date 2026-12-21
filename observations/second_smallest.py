import random, itertools, sys
def count(n,adj):
    # adj: dict vertex->set ; vertex=(row,label)
    tot=0
    def rec(i,chosen):
        nonlocal tot
        if i==n: tot+=1; return
        for a in range(4):
            v=(i,a)
            if all(u not in adj[v] for u in chosen): rec(i+1,chosen+[v])
    rec(0,[]); return tot
def ring(n):
    adj={(i,a):set() for i in range(n) for a in range(4)}
    for i in range(n):
        j=(i+1)%n
        for a in (0,1):
            for b in (2,3):
                adj[(i,a)].add((j,b)); adj[(j,b)].add((i,a))
    return adj
def is_ring(n,adj):
    # every vertex degree 2 with both neighbours in one row, links are K22, row graph a single n-cycle
    link={}
    for v,N in adj.items():
        if len(N)!=2 or len({u[0] for u in N})!=1: return False
        link.setdefault(tuple(sorted((v[0],next(iter(N))[0]))),set()).add(v)
    if len(link)!=n: return False
    for (i,j),S in link.items():
        if len(S)!=4: return False
        A=[v for v in S if v[0]==i]
        if len(A)!=2 or adj[A[0]]!=adj[A[1]]: return False
    # connectivity of row graph
    seen={0}; st=[0]
    while st:
        x=st.pop()
        for (i,j) in link:
            y=j if i==x else i if j==x else None
            if y is not None and y not in seen: seen.add(y); st.append(y)
    return len(seen)==n
def mutate(n,adj):
    adj={v:set(s) for v,s in adj.items()}
    E=[(u,v) for u in adj for v in adj[u] if u<v]
    for _ in range(random.choice([1,1,2,3])):
        if E:
            u,v=random.choice(E); adj[u].discard(v); adj[v].discard(u); E.remove((u,v))
    V=list(adj)
    for _ in range(200):
        u,v=random.sample(V,2)
        if u[0]!=v[0] and len(adj[u])<2 and len(adj[v])<2 and v not in adj[u]:
            adj[u].add(v); adj[v].add(u)
    return adj
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 3)
n=int(sys.argv[1])
best=None
for start in range(int(sys.argv[3]) if len(sys.argv)>3 else 30):
    adj=mutate(n,ring(n)) if start%2 else mutate(n,{(i,a):set() for i in range(n) for a in range(4)})
    c=count(n,adj)
    for step in range(400):
        a2=mutate(n,adj)
        if is_ring(n,a2): continue
        c2=count(n,a2)
        if c2<=c or is_ring(n,adj): adj,c=a2,c2
    if not is_ring(n,adj) and (best is None or c<best[0]): best=(c,adj)
c,adj=best
print('n',n,'min non-ring found',c,'ratio to 2^(n+1)',c/2**(n+1))
links={}
for u in adj:
    for v in adj[u]:
        if u<v: links.setdefault((u[0],v[0]),[]).append((u[1],v[1]))
for k in sorted(links): print(k,sorted(links[k]))
