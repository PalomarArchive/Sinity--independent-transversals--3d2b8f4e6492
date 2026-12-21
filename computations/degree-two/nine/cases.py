"""The nine-cycle boundary cases. Labels 8,9,... are in the third row."""
from collections import Counter
from itertools import combinations, permutations, product

AB=((0,4),(0,5),(1,4))
ARC=((1,2),(2,6),(5,6))  # neighborhoods of a,b,c in A,B

def slots(k,E,D):
    d=Counter(v for e in (*E,*D) for v in e)
    assert all(v in range(4*k) and d[v]<=2 for v in d)
    return [i for i in range(4*k) for _ in range(2-d[i])]

def partitions(L):
    if not L:
        yield ()
        return
    x,*tail=L
    for T in partitions(tail):
        yield ((x,),)+T
    for i,y in enumerate(tail):
        if x!=y:
            for T in partitions(tail[:i]+tail[i+1:]):
                yield ((x,y),)+T

def allowed(T):
    # Double hits among unoccupied labels of the third row.
    pairs=[e for e in T if len(e)==2 and e[0]>=8]
    return (not pairs or (len(pairs) in (2,3) and len(set(pairs))==len(pairs)
                          and len(set().union(*pairs))==3))

def symmetry(kind,edge,T):
    # The remaining labels of the third row are exchangeable.
    spare={'a':(9,10,11),'b':(9,10,11),'z':(9,10,11),'ac':(10,11),'abc':(11,)}[kind]
    for p in permutations(spare):
        for exchange in ([False,True] if kind in ('b','z','ac') else [False]):
            m=dict(zip(spare,p))
            if exchange:
                m[3],m[7]=7,3
            def image(L):
                return tuple(sorted(tuple(sorted(m.get(v,v) for v in e)) for e in L))
            yield image(edge),image(T)

def leftover(kind,edge,T):
    if edge:return False
    pairs=tuple(e for e in T if len(e)==2)
    if kind=='abc':
        return len(pairs)==2 and pairs[0]==pairs[1]
    if kind in ('a','b','z'):
        rest=[e for e in pairs if e!=(3,7)]
        return not rest or (kind=='a' and len(rest)==1 and rest[0][0]==7)
    return False

def matrices(kind):
    # Internal edges and named outside labels before the spare contacts.
    if kind=='b':
        return AB+((2,8),(6,8)), (ARC[0],ARC[2])
    if kind=='a':
        return AB+((1,8),(2,8)), (ARC[1],ARC[2])
    if kind=='z':
        return AB+((3,8),(7,8)), ARC
    if kind=='ac':
        return AB+((1,8),(2,8),(5,9),(6,9)), (ARC[1],)
    assert kind=='abc'
    return AB+((1,8),(2,8),(2,9),(6,9),(5,10),(6,10)), ()

def extras():
    # A repeated exclusion index denotes a dummy boundary label.
    for kind in ('a','b','z'):
        for (k,E,D,_),left in cases(kind):
            if not left:continue
            if kind=='z' and (3,7) in D:continue  # Two common neighbors.
            # For kind a, cases() visits sorted boundaries. The first retained
            # representative of a lone pair joining 7 to a spare uses label 9.
            extra=(7,9) in D
            for end in ([9,10] if extra else [9]):
                i=D.index((end,))
                yield (k,E,D,((i,i),)),False
            if kind=='z':
                yield (k,E,D,((D.index(ARC[0]),D.index((9,))),)),False
            if kind=='b' and D.count((3,7))==1:
                yield (k,E,D,((D.index((3,7)),D.index((9,))),)),False

def cases(kind):
    if kind=='extra':
        yield from extras()
        return
    if kind=='two':
        T=ARC+((3,7),(3,),(7,))
        for j in range(3):
            yield (2,AB,T,((j,3),)),False
        return
    H,P=matrices(kind)
    contacts=[()]
    if kind=='a':contacts+=[((7,9),)]
    if kind=='b':
        contacts.extend([((3,9),),((7,9),),((3,9),(7,9)),((3,9),(7,10))])
    seen=set()
    for edge in contacts:
        E=H+edge
        for T in sorted(set(tuple(sorted(t)) for t in partitions(slots(3,E,P)))):
            if (edge,T) in seen or not allowed(T):continue
            seen.update(symmetry(kind,edge,T))
            yield (3,E,P+T,()),leftover(kind,edge,T)

def key(kind,case):
    k,E,D,X=case
    if kind=='two':return kind+'_'+str(X[0][0])
    def name(L):
        return '.'.join(''.join(format(x,'x') for x in pair) for pair in L)
    if kind=='extra':return 'extra_'+name(D)+'_'+name(X)
    H,P=matrices(kind)
    return kind+'_'+name(E[len(H):])+'_'+name(D[len(P):])

def singletons(D,exclude):
    """Interchangeable pairs of indices representing the same singleton."""
    fixed={v for e in exclude for v in e}
    return [(i,j) for i,j in combinations(range(len(D)),2)
            if D[i]==D[j] and len(D[i])==1 and i not in fixed and j not in fixed]

def completions(case):
    k,E,D,X=case
    assert all(0<=i<j<4*k and i//4!=j//4 for i,j in E)
    assert all(1<=len(e)<=2 and len(set(e))==len(e) for e in D)
    assert not slots(k,E,D)
    legal=[t for t in product(*(range(4*i,4*i+4) for i in range(k)))
           if all(e not in E for e in combinations(t,2))]
    blocked=[sum(1<<i for i,e in enumerate(D) if any(v in t for v in e)) for t in legal]
    for S in range(1<<len(D)):
        if any(S>>i&1 and S>>j&1 for i,j in X):continue
        z=sum((mask&S)==0 for mask in blocked)
        if z<2**k:yield S,z

KINDS=('two','ac','abc','b','a','z','extra')



