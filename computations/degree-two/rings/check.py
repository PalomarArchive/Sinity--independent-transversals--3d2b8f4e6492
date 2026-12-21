"""Degree two, equality basis through six rows. All scores are times six."""
from functools import cache
from itertools import combinations, product


def components(n, first=(1,0)):
    if not n:
        yield ()
    for k in range(1,n+1):
        for c in range(1+(k>=3)):
            if (k,c)>=first:
                for rest in components(n-k,(k,c)):
                    yield ((k,c),)+rest


def matching(V, edge):
    @cache
    def value(S):
        if not S:
            return 1
        i = min(S)
        T = S-{i}
        return V*value(T)-sum(edge[i][j]*value(T-{j}) for j in T if edge[i][j])
    return value


def motif(n,parts):
    H = [[0]*n for _ in range(n)]
    j = 0
    for size,cycle in parts:
        for i in range(j,j+size-1):
            H[i][i+1] = H[i+1][i] = 1
        if cycle:
            H[j][j+size-1] = H[j+size-1][j] = 1
        j += size
    S = frozenset(range(n))
    p = matching(1,H)
    rhs = p(S)
    for t in combinations(S,3):
        rhs += max(0,sum(H[i][j] for i,j in combinations(t,2))-1)*p(S-set(t))
    for i,j in combinations(S,2):
        if H[i][j]:
            for a in S-{i,j}:
                for b in S-{i,j,a}:
                    if H[i][a] and H[j][b]:
                        rhs -= p(S-{i,j,a,b})
    assert rhs<=int(not any(map(any,H)))


def profiles():
    # List each link by its four sets of neighbors, excluding a full 2-by-2.
    ans = [set() for _ in range(9)]
    options = [frozenset(z) for h in range(3) for z in combinations(range(4),h)]
    for rows in product(options,repeat=4):
        if any(len(a & b)>=2 for a,b in combinations(rows,2)):
            continue
        deg = [sum(j in row for row in rows) for j in range(4)]
        if max(deg)>2:
            continue
        ends = [(len(row)==1)+(deg[j]==1) for row in rows for j in row]
        ans[len(ends)].add((ends.count(1),ends.count(2)))
    assert all(ans)
    return ans


def matrices(n,deficit):
    # Generate upper triangles with nonincreasing entries in tied columns.
    g = [[0]*n for _ in range(n)]
    rem = [8-x for x in deficit]
    def visit(i,j):
        if i==n-1:
            if not rem[i]:
                yield g
            return
        if j==n:
            if not rem[i]:
                yield from visit(i+1,i+2)
            return
        hi = min(rem[i],rem[j])
        if j>i+1 and deficit[j-1]==deficit[j] and all(g[r][j-1]==g[r][j] for r in range(i)):
            hi = min(hi,g[i][j-1])
        lo = rem[i] if j==n-1 else 0
        for a in range(lo,hi+1):
            g[i][j] = g[j][i] = a
            rem[i] -= a
            rem[j] -= a
            yield from visit(i,j+1)
            rem[i] += a
            rem[j] += a
    yield from visit(0,1)


def margin(g,loss,links):
    n = len(g)
    V = frozenset(range(n))
    p = matching(4,g)
    extra = 6*(p(V)-2**(n+1))
    penalty = [0]*n
    for i,j in combinations(V,2):
        if not g[i][j]:
            continue
        A = V-{i,j}
        cap = 3*4**(n-3)
        one = min([cap]+[3*p(A-{k}) for k in A if g[i][k] or g[j][k]])
        both = one+cap
        for k in A:
            for l in A:
                if not g[i][k] or not g[j][l]:
                    continue
                if k==l:
                    both = min(both,4*p(A-{k}),6*p(A-{k}))
                else:
                    both = min(both,3*p(A-{k})+3*p(A-{l})-6*p(A-{k,l}))
        extra += min(one*u+both*v for u,v in links[g[i][j]])
        for a in (i,j):
            penalty[a] = max(penalty[a],one,both-one)
    return extra-sum(cost*d for cost,d in zip(penalty,loss))


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    links = profiles()
    for n in range(3,7):
        for shape in components(n):
            motif(n,shape)
        for pair in ((0,0),(1,1),(2,0)):
            loss = pair+(0,)*(n-2)
            values = [margin(g,loss,links) for g in matrices(n,loss)]
            assert min(values)>0
            print(n,pair,len(values),min(values))


if __name__=='__main__':
    main()
