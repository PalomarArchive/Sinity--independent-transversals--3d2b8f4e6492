"""python symbolic.py n : checks the identity of full_<n>.json in every coordinate t_F (F without isolated labels), modulo 9 primes of 30 bits.
A coefficient of the difference times the denominator is an integer (after a factor 4) far below the product of the primes, so zero modulo all of them means zero.
Independent of xform.py, margin.py and round.py; it shares with them only the relabelling tables of core.py."""
import sys,json,time; from core import *
n=int(sys.argv[1]); T=time.time(); J=json.load(open('full_%d.json'%n)); den=int(J['denominator']); C=Coords(n,n); r=len(C.key); print('coordinates',r,'%.0f s'%(time.time()-T),flush=True)
def isprime(a): return all(pow(b,a-1,a)==1 for b in (2,3,5,7,11,13)) and all(a%q for q in range(3,40000,2))
P=[]; a=(1<<30)-1
while len(P)<9: P+=[a]*isprime(a); a-=2
P=np.array(P,dtype=np.int64); tot=np.zeros((9,r),np.int64); size=0
groups={}
for rows,con,S,w in J['terms']: groups.setdefault((tuple(rows),tuple(S)),[]).append((con,int(w))); size+=int(w)*4**(len(rows)+len(S))
tr=tuple(range(n)); groups.setdefault((tr,()),[]).append(([],-den))       # minus P(no conflict); the constant 2/2^n is added at the end
print('kinds',len(groups))
for (rows,S),L in groups.items():
    K=len(pairs(rows)); W=np.zeros((9,1<<K),np.int64)
    for con,w in L:
        b=C.bits(rows,con); W[:,b]=(W[:,b]+np.array([w%int(p) for p in P]))%P
    for i in range(K):                                                 # exact pattern -> monomials
        V=W.reshape(9,-1,2,1<<i); V[:,:,1]=(V[:,:,1]-V[:,:,0])%P[:,None,None]
    bits=np.arange(1<<K,dtype=np.int64); half=(P+1)//2
    def rec(a,rw,ed,w,used):
        if a==len(S):
            P1=pairs(rw); pos={p:i for i,p in enumerate(P1)}; add=sum(1<<pos[e] for e in ed); pr,perm=normal(rw); ix=C.tab[pr][movebits(bits|add,P1,pairs(pr),perm)]
            for q in range(9):
                v=W[q]*(w[q]%P[q])%P[q]                                # sums below 2^30 * 2^21 < 2^53: exact in bincount
                tot[q]=(tot[q]+np.bincount(ix,weights=v,minlength=r).astype(np.int64))%P[q]
            return
        rec(a+1,rw,ed,w*half%P,used); m=len(rw)
        for j in range(used+1):
            c=n-used if j==used else 1
            if j!=rows[S[a]] and c>0: rec(a+1,rw+(j,),ed+[(S[a],m)],-w*c%P,max(used,j+1))
    rec(0,rows,[],np.ones(9,np.int64),max(rows)+1)
tot[:,0]=(tot[:,0]+np.array([2*den//2**n%int(p) if 2*den%2**n==0 else None for p in P]))%P
prod=1
for p in P: prod*=int(p)
print('bound on a coefficient 2^%d, product of primes 2^%d'%((size*2**(n*(n-1)//2)).bit_length(),prod.bit_length())); print('nonzero coordinates',int((tot!=0).any(0).sum()),'IDENTITY HOLDS' if not tot.any() else 'FAILS','%.0f s'%(time.time()-T))
