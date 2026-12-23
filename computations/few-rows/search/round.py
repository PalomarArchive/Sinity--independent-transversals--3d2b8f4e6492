"""python round.py n smax family bits : exact certificate from a solution of margin.py with positive margin.
lambda (slack terms) and mu (identities between marginals) are rounded to multiples of 2^-bits; the equations on the ring are then solved exactly by
correcting a few of them; the pattern weights s = g - D lambda - R mu are computed exactly and must be positive off the ring and zero on it."""
import sys,os,pickle,time,json; import numpy as np,scipy.linalg as sl; from scipy.sparse import diags,hstack; from fractions import Fraction as Fr; from math import lcm; from core import pairs
n,smax,fam,bits=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]); d=os.environ['TMPDIR']+'/seven'; T=time.time()
Q=pickle.load(open(d+'/m%d_%d_%s.pkl'%(n,smax,fam),'rb')); X=pickle.load(open(d+'/x%d_%d.pkl'%(n,smax),'rb')); D,R,g,names,pats,x0=X['D'].tocsc(),X['R'].tocsc(),X['g'],X['names'],X['pats'],X['x0']; on=Q['on']; J=Q['J']; L=Q['L']; assert Q['nf']==0
y,s,_,_,_=Q['point']; tau=1-y[L]; print('margin',tau); D=D[:,J]; R=R[:,Q['J2']]; nr=np.sqrt(np.asarray(X['R'].multiply(X['R']).sum(0)).ravel())[Q['J2']]
lam=tau+y[:L]; mu=y[L+1:]/nr; print('least slack weight %.2e largest %.2e'%(lam.min(),lam.max()))
D4=D.copy(); D4.data=np.round(4*D.data); assert abs(D4-4*D).max()<1e-9; assert abs(R.data-np.round(R.data)).max()==0
gi=[Fr(float(a)) for a in g]                    # multiples of 2/2^n: exact in floating point
# D4 lambda/4 + R mu + s = g
one=1<<bits; li=[int(round(a*one)) for a in lam]; mi=[int(round(a*one)) for a in mu]; v=li+mi; A=hstack([D4,4*R]).tocsr(); A.data=np.round(A.data).astype(np.int64); m=A.shape[1]
def apply(v,rows):                              # exact, v integers or fractions
    out=[]
    for i in rows: a,b=A.indptr[i],A.indptr[i+1]; out.append(sum(int(c)*v[j] for j,c in zip(A.indices[a:b].tolist(),A.data[a:b].tolist())))
    return out
ring=np.nonzero(on)[0]; AE=A[ring].toarray().astype(float); sc=np.r_[np.minimum(lam,1),np.ones(m-L)]
q,r,p=sl.qr(AE*sc,mode='economic',pivoting=True); k=int((abs(np.diag(r))>1e-9*abs(r[0,0])).sum()); p=p[:k]; print('equations on the ring',len(ring),'rank',k,flush=True)
res=[4*one*gi[i]-c for i,c in zip(ring,apply(v,ring))]                      # in units 1/(4 one)
M=[[Fr(int(c)) for c in AE[i,p]]+[res[i]] for i in range(len(ring))]; rk=0; piv=[]
for c in range(k):
    cand=[i for i in range(rk,len(M)) if M[i][c]]; assert cand; i=min(cand,key=lambda i:(M[i][c].numerator.bit_length()+M[i][c].denominator.bit_length(),sum(1 for a in M[i] if a))); M[rk],M[i]=M[i],M[rk]; f=M[rk][c]; M[rk]=[a/f if a else a for a in M[rk]]
    for i in range(len(M)):
        if i!=rk and M[i][c]: f=M[i][c]; M[i]=[a-f*b if b else a for a,b in zip(M[i],M[rk])]
    rk+=1
assert all(not M[i][-1] for i in range(k,len(M))),'ring equations inconsistent'
cor=[M[i][-1] for i in range(k)]; v=[Fr(a) for a in v]; 
for j,c in zip(p,cor): v[j]+=c
dn=lcm(*[c.denominator for c in cor]); vi=[int(a*dn) for a in v]; print('largest correction %.1e'%max(abs(float(c))/one for c in cor),'extra denominator bits',dn.bit_length(),'%.0f s'%(time.time()-T),flush=True)
tot=apply(vi,range(A.shape[0])); si=[4*one*dn*gi[i]-c for i,c in enumerate(tot)]; assert all(a.denominator==1 for a in si); si=[int(a) for a in si]; den=4*one*dn
assert all(a>0 for a in vi[:L]) and all((a==0) if o else (a>0) for a,o in zip(si,on)); print('EXACT: slack terms',L,'least %.2e'%(min(vi[:L])/(one*dn)),'pattern terms',sum(a>0 for a in si),'least %.2e'%(min(a for a in si if a>0)/den),'denominator bits',den.bit_length(),'%.0f s'%(time.time()-T),flush=True)
E=lambda c:[p for i,p in enumerate(pairs(c[0])) if c[1]>>i&1]
json.dump(dict(rows=n,goal='1/%d'%2**(n-1),denominator=str(den),comment='exact patterns: every pair of labels in different rows that is not listed is free of conflict',
 terms=[[list(names[j][0]),E(names[j]),list(names[j][2]),str(4*a)] for j,a in zip(J,vi[:L])]+[[list(c[0]),E(c),[],str(a)] for c,a in zip(pats,si) if a]),open('full_%d.json'%n,'w'),separators=(',',':'))
