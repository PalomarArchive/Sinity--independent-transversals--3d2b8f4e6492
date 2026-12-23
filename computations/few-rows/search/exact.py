"""python exact.py n : exact version of a vertex solution of cheap.py.  Solves the linear system on the support in rationals, checks all signs and the
identity in every coordinate t_F with fractions, writes linear_<n>.json (format of the Lean checker)."""
import sys,os,pickle,json,time; from terms import *; from fractions import Fraction as Fr; from math import lcm
n=int(sys.argv[1]); T=time.time(); D=pickle.load(open(os.environ['TMPDIR']+'/seven/cheap%d.pkl'%n,'rb')); C=Coords(n,n); r=len(C.key); terms=D['terms']
def column(rows,F,A,S):
    """expansion as integers times 1/2^|S|"""
    K=len(pairs(rows)); s=len(S); out={}; z=[(F,1)]
    for i in range(K):
        if A>>i&1: z+=[(a|1<<i,-g) for a,g in z]
    def rec(a,rw,ed,w,used):
        if a==s:
            P1=pairs(rw); pos={p:i for i,p in enumerate(P1)}; add=sum(1<<pos[e] for e in ed); pr,perm=normal(rw); b=np.array([q|add for q,_ in z],dtype=np.int64)
            for c,(_,g) in zip(C.tab[pr][movebits(b,P1,pairs(pr),perm)].tolist(),z): out[c]=out.get(c,0)+g*w
            return
        rec(a+1,rw,ed,w,used); m=len(rw)
        for j in range(used+1):
            c=n-used if j==used else 1
            if j!=rows[S[a]] and c>0: rec(a+1,rw+(j,),ed+[(S[a],m)],-2*w*c,max(used,j+1))
    rec(0,rows,[],1,max(rows)+1); return {c:v for c,v in out.items() if v}
cols=[column(*t[:4]) for t in terms]; den=[2**len(t[3]) for t in terms]
tr=tuple(range(n)); h={}
for c,v in column(tr,0,(1<<len(pairs(tr)))-1,()).items(): h[c]=h.get(c,0)+v
h[0]-=Fr(2,2**n)
xf=[t[4] for t in terms]; res=np.zeros(r)
for c,v in h.items(): res[c]+=float(v)
for col,q,x in zip(cols,den,xf):
    for c,v in col.items(): res[c]-=v/q*x
free=[c for c in range(r) if res[c]>1e-7]; print('terms',len(terms),'plain t_F',len(free),'worst residual elsewhere %.1e'%max(abs(res[c]) for c in range(r) if res[c]<=1e-7))
# exact solve on the coordinates that are not free
rowsx={}
for j,col in enumerate(cols):
    for c,v in col.items(): rowsx.setdefault(c,{})[j]=Fr(v,den[j])
fs=set(free); eqs=[(dict(rowsx.get(c,{})),Fr(h.get(c,0))) for c in set(rowsx)|set(h) if c not in fs]
piv={}; m=len(cols)
eqs.sort(key=lambda e:len(e[0]))
import heapq
pending=eqs; order=[]
while pending:
    pending.sort(key=lambda e:len(e[0])); a,b=pending.pop(0)
    if not a: assert b==0,'inconsistent'; continue
    j=min(a,key=lambda j:(sum(j in e[0] for e in pending),j)); p=a[j]; a={k:v/p for k,v in a.items()}; b=b/p; order.append((j,a,b)); new=[]
    for e,f in pending:
        if j in e:
            q=e[j]
            for k,v in a.items():
                w=e.get(k,0)-q*v
                if w: e[k]=w
                else: e.pop(k,None)
            f=f-q*b
        new.append((e,f))
    pending=new
x=[None]*m; piv={j for j,_,_ in order}
fr=[j for j in range(m) if j not in piv]
for j in fr: x[j]=Fr(xf[j]).limit_denominator(1<<20)
for j,a,b in reversed(order): x[j]=b-sum(v*x[k] for k,v in a.items() if k!=j)
assert all(v>0 for v in x),('negative',min(map(float,x))); print('rank',len(piv),'free unknowns',len(fr),'largest change %.1e'%max(abs(float(a)-b) for a,b in zip(x,xf)))
rs={c:Fr(v) for c,v in h.items()}
for col,q,v in zip(cols,den,x):
    for c,w in col.items(): rs[c]=rs.get(c,0)-Fr(w,q)*v
assert all(v>=0 for v in rs.values()) and all(v==0 or c in fs for c,v in rs.items())
out=[]
for (rows,F,A,S,_),v in zip(terms,x): P=pairs(rows); out.append((rows,[p for i,p in enumerate(P) if F>>i&1],[p for i,p in enumerate(P) if A>>i&1],S,v))
for c,v in rs.items():
    if v: rows,b=C.key[c]; out.append((rows,[p for i,p in enumerate(pairs(rows)) if b>>i&1],[],(),v))
dn=lcm(*[t[4].denominator for t in out]); cost=sum(2**len(t[2])*n**len(t[3]) for t in out)
json.dump(dict(rows=n,goal='1/%d'%2**(n-1),terms=[dict(rows=list(t[0]),conflict=t[1],free_of_conflict=t[2],slack=list(t[3]),weight=str(t[4])) for t in out]),open('linear_%d.json'%n,'w'),separators=(',',':'))
print('EXACT: n',n,'terms',len(out),'with slack',sum(1 for t in out if t[3]),'kernel cost',cost,'common denominator bits',dn.bit_length(),'smallest weight %.2e'%min(float(t[4]) for t in out),'%.0f s'%(time.time()-T))
