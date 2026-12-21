"""Integer verifier for degree two with double hits. Run without -O."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prices import GROUP, PAST, PRICE, TRANSFERS, UNIT, WEIGHT

if not __debug__:
    raise RuntimeError("this certificate needs assertions")

RANKS = range(13)
R = 12 * lcm(*(13 * comb(12, r) for r in RANKS))
INNER = 10**20
MAX_GIVE = {2: 2, 6: 2, 7: 1, 10: 2}
MAX_GET = {1: 3, 5: 3, 9: 2, 11: 2}
STATES = (None, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 1)

def price(*t):
    return PRICE.get(t, 0)

def series(a,b):
    """Lower bound, in units 1/INNER, with absolute error below 100 units."""
    assert 0 <= 3*a <= b
    p = INNER*a//b
    lo = 0
    for j in range(1,38,2):
        lo += 2*(p//j)
        p = p*a*a//(b*b)
    return lo

LOG2 = series(1,3)

@cache
def loglo(a,b):
    assert min(a,b) > 0
    e = a.bit_length()-b.bit_length()
    if e >= 0:
        b <<= e
    else:
        a <<= -e
    if a < b:
        a *= 2
        e -= 1
    assert b <= a < 2*b
    return (series(a-b,a+b) + e*(LOG2 + 100*(e < 0)))*UNIT//INNER

def active(state, hits):
    if hits is None:
        return state
    assert state <= (4,2,1,1)[hits]
    return state + (4,8,10,10)[hits]

def check_prices():
    for r in RANKS:
        assert len(WEIGHT[r]) == len(PAST[r]) == 11
        assert min(PAST[r]) > 0
        m = min(STATES[k]*WEIGHT[r][k-1] for k in range(1,12))
        assert m > 0
        for (i,j),(delta,got,gave) in TRANSFERS.items():
            assert i in MAX_GET and j in MAX_GIVE
            assert delta[r] >= 0 and delta[r]*min(MAX_GIVE[j],12-r) < m
    assert len(VECTORS)==14
    for k,v in PRICE.items():
        assert k[0] not in ('single','q3unit','c9')
        if k[0] == 'rem':
            assert v >= 0
        if k[0] is False:
            _,a,b = k
            assert a < b
            if not a%2 and b%2:
                assert v <= 0
            if a%2 and not b%2:
                assert v >= 0

@cache
def atom(n, earlier, hist, count, state, inside, limit):
    """The fixed transfers use sixths of a unit, the rest lie in a simplex."""
    assert count > 0 and hist[state-1] > 0
    ans = 0
    for r in RANKS:
        t = r-earlier
        if not 0 <= t <= 13-n:
            continue
        weight = R//(13*comb(12,r))*comb(13-n,t)
        g = WEIGHT[r]
        num = 6*sum(x*y for x,y in zip(hist,g))
        den = 12*count*UNIT
        tax = 0
        for edge,z in inside:
            delta,got,gave = TRANSFERS[edge]
            assert (z>0 and edge[0]==state) or (z<0 and edge[1]==state)
            num += count*z*delta[r]
            tax += z*(got[r] if z>0 else gave[r])
        cost = loglo(num, den)
        for (a,b),(delta,got,gave) in TRANSFERS.items():
            if a == state:
                cost = min(cost, loglo(num+6*count*limit*delta[r],den)-limit*got[r])
            if b == state:
                cost = min(cost, loglo(num-6*count*limit*delta[r],den)+limit*gave[r])
        ans += weight*(cost+UNIT-g[state-1]-((tax+5)//6))
    return ans

@cache
def move(a,b):
    _,got,gave = TRANSFERS[a,b]
    return sum((12-r)*(got[r]-gave[r]) for r in RANKS)*(R//156)

def rows():
    worst = 10**30
    for q,boundary in ((0,(1,1,2,2,4,4,8,8)), (2,(3,5,2,4,8,8)), (3,(3,5,6,8,8))):
        for z in range(1<<len(boundary)):
            used = [a for j,a in enumerate(boundary) if z>>j&1]
            k = 4-sum(any(a>>i&1 for a in used) for i in range(4))
            if not k:
                continue
            d = sum(a.bit_count() for a in used) - (4-k)
            u = sum(a.bit_count()==2 for a in used)
            if not q:
                bias = price('tot',k) + d*price('twice',k)
                bias += sum(v*price('don',k,y) for y,v in enumerate((4-k,k-1,1)))
            else:
                bias = price('row',k+4,u) + d*price('twice',k+4)
            total = R*bias
            a = active(k,u if q else None)
            for s in range(1<<len(used)):
                mask = 0
                g = 0
                for j,m in enumerate(used):
                    if s>>j&1:
                        mask |= m
                        g += m.bit_count() == 2
                h = active(4-mask.bit_count(),g if q else None)
                for r in RANKS:
                    t = r-s.bit_count()
                    if 0 <= t <= 12-len(used):
                        w = R//(13*comb(12,r))*comb(12-len(used),t)
                        c = PAST[r][h-1]
                        total += w*(loglo(c,UNIT) - (WEIGHT[r][a-1]*(c-UNIT)+UNIT-1)//UNIT)
            worst = min(worst,total)
    assert worst >= -R*10000, worst
    print("minimum row slack in price units",worst//R,flush=True)

def paired(z):
    if not z:
        yield ()
        return
    for j in range(1,len(z)):
        for t in paired(z[1:j]+z[j+1:]):
            yield ((z[0],z[j]),)+t

def deletion(boundary,perms):
    fees = set()
    n = len(boundary)
    slots = tuple(i for i,t in enumerate(boundary) for _ in range(t.bit_count()))
    F = [sum(not any(x>>j&1 and y>>i&1 for j,y in enumerate(boundary))
             for i in range(4)) for x in range(1<<n)]
    for pairs in paired(slots):
        def survives(x):
            return all(i==j or not (x>>i & x>>j & 1) for i,j in pairs)
        if any(not f and survives(x) for x,f in enumerate(F)):
            continue
        costs = []
        for x,f in enumerate(F):
            if f:
                s = sum(survives(sum(1<<p[j] for j in range(n) if x>>j&1)) for p in perms)
                costs.append(24*s//f - 12*len(perms))
            else:
                costs.append(0)
        fees.add(tuple(costs))
    return sorted(fees)

REM = (deletion((3,5,2,4,8,8),[(i,1-i,2+i,3-i,j,9-j) for i in range(2) for j in (4,5)]),
       deletion((3,5,6,8,8),[p+(j,7-j) for p in permutations(range(3)) for j in (3,4)]))

def fee(role, mask):
    q = int(role==3)
    return sum(costs[mask]*price('rem',q,j,role) for j,costs in enumerate(REM[q]))
def bits(m):
    while m:
        x = m & -m
        yield x.bit_length()-1
        m -= x

def pack(*labels):
    return sum(1<<i for i in labels)

def graph(n, edges):
    g = [0]*(4*n)
    for a,b in edges:
        assert a//4!=b//4
        g[a] |= 1<<b
        g[b] |= 1<<a
    assert max(x.bit_count() for x in g)<=2
    return g

def status(x,F,v):
    if v<0:
        return 0
    return 2 if x[v//4]==v else F[v//4]>>v&1

def spoke(x,F,w,c,v,other,role):
    return price('wing',role,F[0].bit_count(),status(x,F,v),status(x,F,c),
                 F[w//4].bit_count(),status(x,F,w),other)

def code(x,F,g,P,i,j,v):
    a = P[i]
    for h,t in enumerate(x):
        if h not in (i,j):
            a &= ~g[t]
    return (F[i].bit_count()*3+status(x,F,v))*10 + 2*a.bit_count() + ((a>>v&1) if v>=0 else 0)

def directed(x,F,g,P,v,rows):
    i = v//4
    endpoints = list(bits(g[v]))
    tri = len(endpoints)==2 and bool(g[endpoints[0]]>>endpoints[1]&1)
    z = 0
    if tri:
        report = tuple((m.bit_count(),tuple(sorted(g[w].bit_count() for w in bits(m)))) for m in P)
        sizes = tuple(sorted(report))
        z += 3*price('tri',sizes,report[i]) - sum(price('tri',sizes,t) for t in report)
    for j in set(rows):
        actual = list(bits(g[v]&P[j]))
        assert len(actual)<=rows.count(j)
        for w in actual+[-1]*(rows.count(j)-len(actual)):
            a,b = code(x,F,g,P,i,j,v),code(x,F,g,P,j,i,w)
            if a%2 or b%2:
                z += price(tri,a,b)-price(tri,b,a)
    return z

class Bucket:
    def __init__(self,P,g):
        self.P,self.g,self.n = P,g,len(P)
        self.data = {}
        for x in product(*(tuple(bits(m)) for m in P)):
            lost = 0
            for v in x:
                lost |= g[v]
            if not lost & pack(*x):
                self.data[x] = tuple(m & ~lost for m in P)
    def root(self,v,hits=None,rows=()):
        # A root earns a selected-label price from each earlier set and
        # a correction on each transfer for which this root becomes free.
        n,P,g,X = self.n,self.P,self.g,self.data
        i = v//4
        other = tuple(j for j in range(n) if j!=i)
        assert P[i]>>v & 1
        I = {x:active(F[i].bit_count(),hits(x) if hits else None) for x,F in X.items()}
        total = 0
        # The true transfers inside the star and an upper bound on the
        # number of distinct possible exterior rows with a transfer.
        exposure = {}
        for x,F in X.items():
            if x[i]!=v:
                continue
            m = F[i].bit_count()
            local = {}
            for j in other:
                options = F[j]^(1<<x[j])
                mass = Counter()
                for w in bits(options):
                    y = x[:j]+(w,)+x[j+1:]
                    m2 = X[y][i].bit_count()
                    if m==1 and m2>1:
                        mass[I[x],I[y]] += 6//options.bit_count()
                    elif m>1 and m2==1:
                        mass[I[y],I[x]] -= 6//options.bit_count()
                if mass:
                    local[j] = mass
            u = 0
            if m==1:
                u = min(4-P[i].bit_count(),MAX_GET[I[x]]-len(local))
            if m==2:
                other_free = next(bits(F[i]^(1<<v)))
                u = 2-g[other_free].bit_count()
            if I[x]==7:
                u = int(not local and all(g[w].bit_count()<2 for w in bits(F[i]^(1<<v))))
            assert 0<=u<=13-n
            exposure[x] = (u,local)
        for t in range(1<<(n-1)):
            past = tuple(j for r,j in enumerate(other) if t>>r&1)
            H = defaultdict(lambda:[0]*11)
            C = Counter()
            for x,k in I.items():
                key = tuple(x[j] for j in past)
                H[key][k-1] += 1
                if x[i]==v:
                    C[key] += 1
            cells = Counter()
            for x,(u,local) in exposure.items():
                key = tuple(x[j] for j in past)
                moved = Counter()
                for j,mass in local.items():
                    if j not in past:
                        moved.update(mass)
                cells[key,I[x],u,tuple(sorted(moved.items()))] += 1
            for (key,k,u,moved),num in cells.items():
                for cap in range(u+1):
                    total += num*comb(u,cap)*atom(n+u,len(past)+u-cap,tuple(H[key]),C[key],k,moved,cap)
        for x,F in X.items():
            state = status(x,F,v)
            k = F[i].bit_count()
            cost = price('tot',k)*(state==2)
            cost += price('f',k)*((state==1)-(k-1)*(state==2))
            cost += price('b',k)*((state==0)-(4-k)*(state==2))
            if hits is None:
                cost += price('don',k,state)
            if (g[v]&pack(*x)).bit_count()==2:
                cost += price('twice',k+4*int(hits is not None))
            if rows:
                cost += directed(x,F,g,P,v,rows)
            total -= R*cost
            if k!=1 or state:
                continue
            for j in set(w//4 for w in bits(g[v]) if x[w//4]==w):
                options = F[j]^(1<<x[j])
                for b in bits(options):
                    y = x[:j]+(b,)+x[j+1:]
                    fresh = X[y][i]&~F[i]
                    if fresh>>v&1:
                        share = options.bit_count()*fresh.bit_count()
                        val = move(I[x],I[y])
                        total += val//share
        return total

results = {}
def accept(key, instance, count, net, detail):
    m = len(instance.data)*count
    if not m:
        return
    gap = 4*net-GROUP*m*R
    if gap < 0:
        raise AssertionError((key,instance.P,instance.g,detail,m,net/(m*R),gap/(m*R)))
    state = results.setdefault(key,[0,10**50])
    state[0] += 1
    state[1] = min(state[1],gap//(m*R))

def cycle_size(mask):
    a,b,c,s,t = [mask>>j&1 for j in range(5)]
    A = {0,1,2,3} - ({1,2} if a else set()) - ({2} if b else set()) - ({3} if s else set())
    B = {4,5,6,7} - ({5,6} if c else set()) - ({6} if b else set()) - ({7} if t else set())
    return len(set(product(A,B))-{(0,4),(0,5),(1,4)})

def cycle_vectors():
    # Exterior labels a,b,c and two spare-contact slots at either end.
    sizes = tuple(map(cycle_size,range(32)))
    scale = 2*lcm(*set(f for f in sizes if f))
    vectors = set()
    for law in paired((0,0,1,1,2,2,3,4,5,6)):
        if any(i==j or (i in (3,4) and j in (5,6)) for i,j in law):
            continue
        vector = []
        for mask,f in enumerate(sizes):
            a,b,c,s,t = [mask>>j&1 for j in range(5)]
            survivors = 0
            for i,j in product((3,4),(5,6)):
                for y,z in (([a,b,c],(s,t)),([c,b,a],(t,s))):
                    active = y + [int(h==i)*z[0] for h in (3,4)] + [int(h==j)*z[1] for h in (5,6)]
                    survivors += not any(active[u] and active[v] for u,v in law)
            if not f and survivors:
                break
            vector.append((scale//(2*f))*survivors-scale if f else 0)
        else:
            vectors.add(tuple(vector))
    return scale,sorted(vectors)

SCALE, VECTORS = cycle_vectors()

def cycle_cost(mask):
    assert cycle_size(mask)>0
    value = sum(pay[mask]*price('rem','cyc',j) for j,pay in enumerate(VECTORS))
    return price('cyc',mask) + (value+SCALE-1)//SCALE

def donor_charges(B,v):
    """Ordinary root or bridge. Optionally its row has one other donor."""
    yield 0
    choices = []
    if B.P[0].bit_count()<4:
        choices.append(-1)
    w = next((w for w in bits(B.P[0]) if w!=v and not B.g[w]),None)
    if w is not None:
        choices.append(w)
    for w in choices:
        amount = 0
        for x,F in B.data.items():
            m = F[0].bit_count()
            s,d = status(x,F,v),status(x,F,w)
            amount += price('only',m,d)
            for t,count in enumerate((4-m,m-1,1)):
                amount += price('self',m,d,t)*(3*(s==t)-count+(d==t))
        yield R*amount

def donor_price(B,w):
    return 3*R*sum(price('only',F[w//4].bit_count(),status(x,F,w)) for x,F in B.data.items())

def central(kind, P, edges, mates):
    """A is 0,1,2,3. Donors 4 and 8 hit 01 and 02 respectively."""
    g = graph(3,edges)
    B = Bucket(P,g)
    if not B.data:
        return
    def rho(x):
        return int(x[1]==4)+int(x[2]==8)
    gain = B.root(0,rho,(1,2))
    for j,w in enumerate((4,8),1):
        hit = None
        if j<=kind:
            y = mates[j-1]
            hit = lambda x: int(x[0]==j)+int(y<0 or (y<12 and x[y//4]==y))
        gain += B.root(w,hit,(0,0))
        if hit is None:
            gain += donor_price(B,w)
    for x,F in B.data.items():
        k = F[0].bit_count()
        masks = int(x[1]==4) + 2*(x[2]==8) + 16*(not (P[0]&8))
        cost = price('row',k+4,rho(x))-price('tot',k)
        cost -= price('extra',kind,k,status(x,F,3),rho(x))
        for j,w in enumerate((4,8),1):
            if j<=kind:
                tag = ('mut',kind)
                cost += price(tag,F[j].bit_count(),status(x,F,w))-price(tag,k,status(x,F,j))
            else:
                cost -= spoke(x,F,w,0,j,int(x[3-j]==12-w),kind)
            if not P[0]>>j&1 or (x[j]!=w and g[x[j]]>>j&1):
                masks |= 2<<j
        if kind==1:
            # In the center star the choices of b and c are exterior.
            mask = (int(x[2]==8) + 2*int(not (P[0]&4)) + 4*int(not (P[1]&32))
                    + 8*int(not (P[0]&8)) + 16*int(not (P[1]&128)))
            cost -= price('cyc',mask)
        gain -= R*(cost+fee(kind,masks))
    accept('center'+str(kind),B,3,gain,mates)

def check_centers():
    front = [(0,4),(0,8)]
    for w,z in product(range(4),range(2)):
        A = 1+2*w+8*z
        E = front + [(j,4*j) for j in (1,2) if A>>j&1]
        for a,b in combinations(range(5),2):
            b -= 1 # 0 <= a <= b <= 3
            for t in range(min(a,2)+1):
                central(0,[A,((2<<a)-1)<<4,((2<<b)-1)<<8],
                        E+[(5+i,9+i) for i in range(t)],())
    # Nine-cycle with a,b,c in three separate rows. B contains 4,5,6,7.
    for a,b,c,d,e in product(range(2),range(2),range(2),range(2),range(4)):
        A = 3+4*a+8*b
        P = 1+2*c+4*(a*c)+8*d
        E = front+[(1,4)]+[(j,y) for j,y,t in ((2,8,a),(1,5,c)) if t]
        central(1,[A,P<<4,((2<<e)-1)<<8],E,(12 if c else -1,))
    # All three on one additional row. The label opposite A1's other
    # contact is c=10, and that opposite A2's other contact is 6.
    E = front+[(1,4),(1,5),(2,8),(2,9),(9,6),(6,10),(10,5)]
    for s in product((7,15),repeat=3):
        central(2,[v<<(4*i) for i,v in enumerate(s)],E,(10,6))
@cache
def components():
    # Canonical color sequences of paths and cycles before imposing link tests.
    answer = []
    def walk(w):
        if w:
            if w <= w[::-1]:
                answer.append((w,False))
            if (len(w)>2 and w[-1]!=w[0] and
                all(w<=r[i:]+r[:i] for r in (w,w[::-1]) for i in range(len(w)))):
                answer.append((w,True))
        for j in range(3):
            if w[-1:]!=(j,) and w.count(j)<4:
                walk(w+(j,))
    walk(())
    return sorted(answer,key=lambda t:-len(t[0]))

@cache
def multisets(a,b,c):
    if a+b+c==0:
        return [()]
    ans = []
    for i,(w,cycle) in enumerate(components()):
        x,y,z = (w.count(j) for j in range(3))
        if x<=a and y<=b and z<=c:
            for tail in multisets(a-x,b-y,c-z):
                if not tail or i<=tail[0]:
                    ans.append((i,)+tail)
    return ans

def allowed(g):
    for j in range(3):
        q = [e>>(4*j)&15 for e in g if (e>>(4*j)&15).bit_count()==2]
        if len(q)>3 or len(set(q))!=len(q) or len(set().union(*(set(bits(z)) for z in q)))>3:
            return False
    for i,j in combinations(range(3),2):
        L = [g[t]>>(4*j)&15 for t in range(4*i,4*i+4)]
        U = [g[t]>>(4*i)&15 for t in range(4*j,4*j+4)]
        e = sum(z.bit_count() for z in L)
        if e>3:
            return False
        if e==3 and not any(z.bit_count()==2 and any(U[h].bit_count()==2 for h in bits(z)) for z in L):
            return False
    return True

def triples(sizes):
    for indices in multisets(*sizes):
        offset = [0,4,8]
        edges = []
        for i in indices:
            w,cycle = components()[i]
            path = []
            for c in w:
                path.append(offset[c])
                offset[c]+=1
            if cycle:
                path.append(path[0])
            edges.extend(zip(path,path[1:]))
        g = graph(3,edges)
        if allowed(g):
            yield g

def check_triangle():
    # Each outside donor conflicts with the two core labels of other indices.
    for a,b,c in product(range(4),repeat=3):
        if not a<=b<=c:
            continue
        for h in triples((a,b,c)):
            if any((z>>(4*j)&15).bit_count()>1 for z in h for j in range(3)):
                continue
            g = graph(4,[(j,7+4*i) for i in range(3) for j in range(3) if j!=i])
            for v,z in enumerate(h):
                g[4+v] |= z<<4
            for A in (7,15):
                P = [A]+[(((1<<p)-1)|8)<<(4*j) for j,p in enumerate((a,b,c),1)]
                B = Bucket(P,g)
                if not B.data:
                    continue
                def rho(x):return sum(x[j]%4==3 for j in (1,2,3))
                gain = sum(B.root(v,rho) for v in range(3))
                gain += sum(B.root(v)+donor_price(B,v) for v in (7,11,15))
                for x,F in B.data.items():
                    k = F[0].bit_count()
                    r = rho(x)
                    cost = price('row',k+4,r)-price('tot',k)
                    cost -= price('extra',3,k,status(x,F,3),min(2,r))
                    cost += fee(3,(1<<r)-1+8*(A==7))
                    gain -= R*cost
                accept('triangle',B,6,gain,(a,b,c))

def check_bridge():
    # In a separate nine-cycle put b first, then A and B. The order of
    # the four labels in A and B is the physical order used in the cycle.
    for count,a,c,e,f in product(range(1,5),range(2),range(2),range(2),range(2)):
        U = [1+6*a+8*e,1+6*c+8*f]
        P = [(1<<count)-1,U[0]<<4,U[1]<<8]
        E = [(4,8)] + [(4,9),(0,10)]*c + [(8,5),(0,6)]*a
        B = Bucket(P,graph(3,E))
        if not B.data:
            continue
        gain = B.root(0,None,(1,2))
        for x,F in B.data.items():
            for i,j in ((1,2),(2,1)):
                mask = (int(not (P[i]>>(4*i+1)&1)) + 2*int(x[0]==0) + 4*int(not (P[j]>>(4*j+1)&1))
                        + 8*int(not (P[i]>>(4*i+3)&1)) + 16*int(not (P[j]>>(4*j+3)&1)))
                gain -= R*cycle_cost(mask)
        for charge in donor_charges(B,0):
            accept('bridge',B,1,gain-charge,U)

def check_ordinary():
    for a,b,c in product(range(1,5),repeat=3):
        if b<c:
            continue
        P = [((1<<n)-1)<<(4*i) for i,n in enumerate((a,b,c))]
        for g in triples((a,b,c)):
            B = Bucket(P,g)
            if not B.data:
                continue
            # A recipient with at least one visible double hit cannot
            # supply an ordinary root or spare in this triple.
            clear = [all((q&m).bit_count()<=1 for q in g) for m in P]
            for v in range(a):
                if any((g[v]&u).bit_count()>1 for u in P):
                    continue
                if clear[0]:
                    gain = B.root(v,None,(1,2))
                    for charge in donor_charges(B,v):
                        accept('ordinary',B,1,gain-charge,v)
                    other = [g[j].bit_count() for j in range(a) if j!=v]
                    if max(other,default=0)<=1:
                        spare(B,v,a,sum(other))
                for j in (1,2):
                    if not clear[j]:
                        continue
                    w = next(bits(g[v]&P[j]),-1)
                    if w<0 or g[w]&~P[0]:
                        continue
                    if any(g[l]&P[0] for l in bits(P[j]) if l!=w):
                        continue
                    center = next(bits(g[w]&~(1<<v)),-1)
                    if center<0 and a>2:
                        continue
                    # The other donor is outside the star. Thus no
                    # second visible donor may hit the root row.
                    if any((g[l]&P[0]).bit_count()>1 for l in range(4,12) if l!=w):
                        continue
                    def rho(x):
                        return int(center<0) + int(x[j]==w)
                    gain = B.root(v,rho,(1,2))
                    for role in (0,1):
                        if role and (not clear[3-j] or any(g[l] for l in range(a) if l not in (v,center))):
                            continue
                        pay = sum(spoke(x,F,w,center,v,int(center<0),role) for x,F in B.data.items())
                        accept('wing'+str(role),B,1,gain-R*pay,(v,w,center))

def spare(B,v,a,contact):
    for m in {4:(0,),3:(0,),2:(0,1),1:(1,2)}[a]:
        if m==0 and contact>a-2:
            continue
        gain = B.root(v,lambda x:m,(1,2))
        for role in (0,1,2,3):
            if contact>max(0,2-role):
                continue
            if role==3 and (a,m) not in ((4,0),(2,1),(1,2)):
                continue
            pay = sum(price('extra',role,F[0].bit_count(),status(x,F,v),m) for x,F in B.data.items())
            accept('spare',B,1,gain-R*pay,(v,m,role))

def verify():
    check_prices()
    rows()
    check_centers()
    check_triangle()
    check_bridge()
    check_ordinary()
    for key,(n,slack) in sorted(results.items()):
        print(key,n,slack)
    print("inequalities",sum(n for n,_ in results.values()))
    assert GROUP - 10000 >= 53340*(UNIT//10**6)
    assert 13*53340*(UNIT//10**6)>-loglo(1,2)
    print("verified: gain at least 0.053340; 13 times this exceeds log 2")

if __name__=='__main__':
    verify()
