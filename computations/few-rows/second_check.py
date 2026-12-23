# Independent exact check of full_n.json. Written from the definitions and the file format only.
# Formal variables: T_F = mean over injective row placements of E prod_{uv in F} c(u,v), F a graph with labels in rows
# (no isolated labels, up to renaming). Python integers, no modulus.
import sys, json, itertools, time, random
from array import array
from math import factorial
t0=time.time()
def log(*a): print('[%6.1fs]'%(time.time()-t0),*a,flush=True)

class Type:                       # n labels, row sizes given by a partition
    def __init__(s,part):
        s.part=part; s.rows=[r for r,k in enumerate(part) for _ in range(k)]
        n=len(s.rows); s.n=n
        s.pairs=[(i,j) for i in range(n) for j in range(i+1,n) if s.rows[i]!=s.rows[j]]
        s.idx={p:k for k,p in enumerate(s.pairs)}
        s.start=[sum(part[:r]) for r in range(len(part))]
    def group(s):                 # all label permutations that map rows onto rows
        R=range(len(s.part))
        for sg in itertools.permutations(R):
            if any(s.part[sg[r]]!=s.part[r] for r in R): continue
            for loc in itertools.product(*[list(itertools.permutations(range(k))) for k in s.part]):
                yield [s.start[sg[r]]+loc[r][i] for r in R for i in range(s.part[r])]
    def orbits(s):
        e=len(s.pairs); C=7; tabs=[]
        for g in s.group():
            im=[]
            for (i,j) in s.pairs:
                a,b=g[i],g[j]
                im.append(1<<s.idx[(a,b) if a<b else (b,a)])
            t=[]
            for c in range(3):
                bits=im[c*C:(c+1)*C]; tab=[0]*(1<<C)
                for m in range(1,1<<len(bits)):
                    l=m&-m; tab[m]=tab[m^l]|bits[l.bit_length()-1]
                t.append(tab)
            tabs.append(t)
        s.order=len(tabs)
        s.orb=array('i',[-1])*(1<<e); s.rep=[]
        orb=s.orb
        for m in range(1<<e):
            if orb[m]>=0: continue
            k=len(s.rep); s.rep.append(m); a,b,c=m&127,(m>>7)&127,m>>14
            for x,y,z in tabs: orb[x[a]|y[b]|z[c]]=k
def partitions(n,mx=None):
    if n==0: yield (); return
    for k in range(min(n,mx or n),0,-1):
        for r in partitions(n-k,k): yield (k,)+r

class Classes:
    def __init__(s,n):
        s.n=n; s.types={}
        for p in partitions(n):
            t=Type(p); t.orbits(); s.types[p]=t
        s.cache={}
    def key(s,rows,edges):        # class of F after dropping isolated labels, padded by single labels in new rows
        used=sorted({v for e in edges for v in e}); byrow={}
        for v in used: byrow.setdefault(rows[v],[]).append(v)
        blocks=sorted(byrow.values(),key=lambda b:-len(b))
        pad=s.n-len(used)
        assert pad>=0
        part=tuple(len(b) for b in blocks)+(1,)*pad
        new={v:i for i,v in enumerate(v for b in blocks for v in b)}
        t=s.types[part]; m=0
        for a,b in edges:
            a,b=new[a],new[b]
            if a>b:a,b=b,a
            m|=1<<t.idx[(a,b)]
        return part,t.orb[m]

def moebius(a,e):                 # coefficient of prod_F c from exact patterns
    N=len(a)
    for k in range(e):
        h=1<<k
        for base in range(0,N,2*h):
            for i in range(base,base+h):
                x=a[i]
                if x: a[i+h]-=x

def load(fn):
    d=json.load(open(fn)); return d
def wellformed(d,cl):
    n=d['rows']; den=int(d['denominator']); seen=set(); st=[0,0,0]; least=[None]*3
    from fractions import Fraction
    assert Fraction(d['goal'])==Fraction(2,2**n) and den>0
    for rows,edges,sl,c in d['terms']:
        c=int(c); assert c>0
        assert len(rows)+len(sl)==n and 0<=len(sl)<=2
        assert all(0<=x<len(rows) for x in sl)                       # factor belongs to a label of the pattern
        assert all(0<=r<n for r in rows)
        es={tuple(sorted(e)) for e in edges}
        assert len(es)==len(edges) and all(rows[a]!=rows[b] and 0<=a and b<len(rows) for a,b in es)
        k=(tuple(rows),frozenset(es),tuple(sorted(sl))); assert k not in seen; seen.add(k)
        st[len(sl)]+=1
        if least[len(sl)] is None or c<least[len(sl)]: least[len(sl)]=c
    return st,[l/den for l in least]

def difference(d,cl):             # 4*2^n*den*(P - goal - right side), as {class: integer}
    n=d['rows']; den=int(d['denominator']); S=4*2**n; D={}
    def add(k,x):
        if x: D[k]=D.get(k,0)+x
    groups={}
    def put(rows,edges,sl,c):
        groups.setdefault((tuple(rows),tuple(sl)),[]).append((edges,c))
    put(range(n),[],[],S*den)
    add(cl.key([],[]),-S*den*2//2**n)
    for rows,edges,sl,c in d['terms']: put(rows,edges,sl,-S*int(c))
    for (rows,sl),lst in groups.items():
        L=len(rows); pairs=[(i,j) for i in range(L) for j in range(i+1,L) if rows[i]!=rows[j]]
        idx={p:k for k,p in enumerate(pairs)}; e=len(pairs); a=[0]*(1<<e)
        for edges,c in lst: a[sum(1<<idx[tuple(sorted(x))] for x in edges)]+=c
        moebius(a,e)
        if not sl:                # first sum over the orbits of this row type
            part=tuple(len(list(g)) for _,g in itertools.groupby(rows))
            t=cl.types.get(part)
            if t and t.pairs==pairs:
                s=[0]*len(t.rep); orb=t.orb
                for m,x in enumerate(a):
                    if x: s[orb[m]]+=x
                it=[(t.rep[k],x) for k,x in enumerate(s) if x]
            else: it=[(m,x) for m,x in enumerate(a) if x]
        else: it=[(m,x) for m,x in enumerate(a) if x]
        for m,x in it:
            F=[pairs[k] for k in range(e) if m>>k&1]
            # multiply by prod (1/2 - sum over rows j != row(v) of a new label in row j joined to v)
            poly=[(list(rows),F,x)]
            for v in sl:
                q=[]
                for R,G,y in poly:
                    assert y%2==0
                    q.append((R,G,y//2)); used=set(R); w=len(R)
                    for j in used:
                        if j!=rows[v]: q.append((R+[j],G+[(v,w)],-y))
                    free=n-len(used)
                    if free: 
                        nj=max(R)+1; q.append((R+[nj],G+[(v,w)],-y*free))
                poly=q
            for R,G,y in poly: add(cl.key(R,G),y)
    return D

def ring_classes(n,cl):           # exact n-label patterns that occur in the ring of n rows
    out=set()
    for p,t in cl.types.items():
        for pos in itertools.permutations(range(n),len(p)):
            if pos[0]!=0: continue            # rotation
            for h in itertools.product((0,1),repeat=n):
                m=0
                for k,(i,j) in enumerate(t.pairs):
                    a,b=pos[t.rows[i]],pos[t.rows[j]]
                    if (h[i]==1 and h[j]==0 and (a+1)%n==b) or (h[j]==1 and h[i]==0 and (b+1)%n==a): m|=1<<k
                out.add((p,t.orb[m]))
    return out
def pattern_class(cl,rows,edges):  # exact pattern, isolated labels kept
    byrow={}
    for v,r in enumerate(rows): byrow.setdefault(r,[]).append(v)
    bl=sorted(byrow.values(),key=lambda b:-len(b)); part=tuple(map(len,bl))
    new={v:i for i,v in enumerate(v for b in bl for v in b)}; t=cl.types[part]; m=0
    for a,b in edges:
        a,b=sorted((new[a],new[b])); m|=1<<t.idx[(a,b)]
    return part,t.orb[m]

def direct(d,seed,k=2):           # both sides from the definitions on one random weighted graph, k labels per row
    n=d['rows']; rnd=random.Random(seed); W=6
    w=[]
    for r in range(n):
        a=rnd.randint(1,W-1); w.append([a,W-a])
    lab=[(r,i) for r in range(n) for i in range(k)]
    c={}
    for x in lab:
        for y in lab:
            if x[0]<y[0]:
                b=rnd.random()<0.35; c[x,y]=c[y,x]=b
            elif x[0]==y[0]: c[x,y]=False
    m={x:sum(w[y[0]][y[1]] for y in lab if c[x,y]) for x in lab}      # over W
    byp={}
    for rows,edges,sl,co in d['terms']:
        byp.setdefault(tuple(rows),{}).setdefault(frozenset(tuple(sorted(e)) for e in edges),[]).append((sl,int(co)))
    den=int(d['denominator']); tot=0       # tot = sum, scaled by n! * W^n * 4... each slack is (W-2m)/(2W)
    for rows,tab in byp.items():
        L=len(rows); u=len(set(rows)); assert set(rows)==set(range(u))
        pairs=[(i,j) for i in range(L) for j in range(i+1,L) if rows[i]!=rows[j]]
        mult=factorial(n-u)
        for pos in itertools.permutations(range(n),u):
            for h in itertools.product(range(k),repeat=L):
                x=[(pos[rows[i]],h[i]) for i in range(L)]
                g=tab.get(frozenset(p for p in pairs if c[x[p[0]],x[p[1]]]))
                if g:
                    pr=mult
                    for q in x: pr*=w[q[0]][q[1]]
                    for sl,co in g:
                        z=co*pr*4
                        for s in sl: z=z*(W-2*m[x[s]])//2
                        tot+=z
    P=0
    for h in itertools.product(range(k),repeat=n):
        x=list(enumerate(h))
        if not any(c[a,b] for a,b in itertools.combinations(x,2)):
            pr=1
            for q in x: pr*=w[q[0]][q[1]]
            P+=pr
    lhs=(P*2**n-2*W**n)*4*factorial(n)*den
    return lhs==tot*2**n, P, W**n, max(m.values())/W

if __name__=='__main__':
    fn=sys.argv[1]; mode=sys.argv[2:] ; d=load(fn); n=d['rows']
    if 'direct' in mode:
        for s in range(int(mode[1])): log('direct',s,direct(d,s))
        sys.exit()
    cl=Classes(n); log('types',len(cl.types),'patterns on n labels',sum(len(t.rep) for t in cl.types.values()))
    nz=sum(1 for p,t in cl.types.items() for m in t.rep if len({v for k,e in enumerate(t.pairs) if m>>k&1 for v in e})==n or all(q==1 for q in p[1:]) and False)
    st,least=wellformed(d,cl); log('terms by number of factors',st,'least weights',least)
    D=difference(d,cl); bad=[k for k,x in D.items() if x]
    log('coordinates',len(D),'nonzero differences',len(bad),'bits of largest summand not needed: exact integers')
    ring=ring_classes(n,cl); have={pattern_class(cl,r,e) for r,e,s,c in d['terms'] if not s}
    allp={(p,k) for p,t in cl.types.items() for k in range(len(t.rep))}
    log('ring patterns',len(ring),'with weight in ring',len(have&ring),'outside ring',len(allp-ring),'of these without weight',len(allp-ring-have))
    log('term (n-1 labels of one row)*slack present',any(len(set(r))==1 and len(s)==1 for r,e,s,c in d['terms']))
    # controls
    if 'controls' in mode:
        import copy
        for what in range(4):
            dd=copy.deepcopy(d); T=dd['terms']; rnd=random.Random(what)
            if what==0: i=rnd.randrange(len(T)); T[i][3]=str(int(T[i][3])+1)
            if what==1: i=next(i for i in range(len(T)//2,len(T)) if T[i][1] and not T[i][2]); T[i][1]=T[i][1][1:]
            if what==2: i=next(i for i,t in enumerate(T) if len(t[2])==1 and t[1]); T[i][2]=[(T[i][2][0]+1)%(n-1)]
            if what==3: dd['goal']='x'; T.pop()
            log('control',what,'nonzero differences',sum(1 for x in difference(dd,cl).values() if x))
