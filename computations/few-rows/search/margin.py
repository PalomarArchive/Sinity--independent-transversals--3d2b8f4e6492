"""python margin.py n smax family [free2] : largest margin tau such that a certificate exists with every slack weight >= tau and every pattern weight >= tau (off the ring).
tau > 0: certificate with an interior.  tau < 0: the family fails, the dual solution x is a pseudo-density that shows it.
Primal-dual predictor-corrector method for  min kappa,  tau = 1 - kappa."""
import sys,time,os,pickle,resource,gc; import numpy as np, scipy.linalg as sl; from scipy.sparse import hstack,diags,csc_matrix; from collections import Counter; from core import pairs
n,smax,fam=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; d=os.environ['TMPDIR']+'/seven'; T=time.time(); mem=lambda:resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024
X=pickle.load(open(d+'/x%d_%d.pkl'%(n,smax),'rb')); D,R,g,x0,names=X['D'].tocsc(),X['R'].tocsc(),X['g'],X['x0'],X['names']; pats=X['pats']; del X
E=lambda c:bin(c[1]).count('1'); two=lambda c:max(Counter(c[0]).values())<=2
extra=set()
if '+' in fam:      # cAB+k: the violated two-slack terms and the k worst one-slack terms from price.py
    b0,k1=fam.split('+'); vl=pickle.load(open(d+'/viol%d_%s.pkl'%(n,b0),'rb')); extra=set([c for c in vl if len(c[2])>1]+[c for c in vl if len(c[2])==1][:int(k1)])
def F(c):
    if c in extra: return True
    if fam=='all': return True
    if fam=='two': return two(c)
    a,b=int(fam[1]),int(fam[2]); return E(c)<=a and (len(c[2])<2 or E(c)<=b)          # cAB: at most A conflicts, at most B with two slacks
J=[j for j,c in enumerate(names) if F(c)]; free=np.array([False]*len(J))
if 'free2' in sys.argv:      # two slacks at labels in different rows, not in conflict: either sign (maximal conflict strengths)
    free=np.array([len(names[j][2])==2 and names[j][0][names[j][2][0]]!=names[j][0][names[j][2][1]] and not dict(zip(pairs(names[j][0]),[names[j][1]>>i&1 for i in range(99)]))[names[j][2]] for j in J])
J=[j for j,f in zip(J,free) if not f]+[j for j,f in zip(J,free) if f]; nf=int(free.sum()); D=D[:,J]; L=len(J)-nf
R=R@diags(1/np.sqrt(np.asarray(R.multiply(R).sum(0)).ravel())); G=np.asfortranarray((R.T@R).toarray()); c,p,rk,_=sl.lapack.dpstrf(G,lower=1,tol=1e-9,overwrite_a=1); J2=np.sort(p[:rk]-1); R=R[:,J2]; del G,c; gc.collect()
on=x0>1e-14; e=1.*(~on)+np.asarray(D[:,:L].sum(1)).ravel()     # lambda = tau + lambda', s = tau + s'
sg=np.abs(e).max(); B=hstack([D[:,:L],csc_matrix(-e[:,None]),D[:,L:],R]).tocsr(); b=g-e; P=L+1; m=B.shape[1]; BE=B[on].toarray(); bE=b[on]; B=B[~on]; b=b[~on]; Bt=B.T.tocsr(); M=B.shape[0]
q,r,p=sl.qr(BE.T,mode='economic',pivoting=True); k=int((abs(np.diag(r))>1e-9*abs(r[0,0])).sum()); p=np.sort(p[:k]); BE=BE[p]; bE=bE[p]; del q,r
print('family',fam,'slack columns',L,'free',nf,'identities',rk,'inequalities',M,'equations',k,'nonzeros',B.nnz,'%.0f s'%(time.time()-T),mem(),'MB',flush=True)
cst=np.zeros(m); cst[L]=1.; pos=np.arange(m)<P; y=np.zeros(m); y[:P]=10.; y[L]=2.; s=np.full(M,10.); x=np.full(M,1./M); z=np.full(P,1./M); nu=np.zeros(k); ch=1000; sv=d+'/m%d_%d_%s%s.pkl'%(n,smax,fam,'f' if nf else '')
if 'restart' in sys.argv: y,s,x,z,nu=pickle.load(open(sv,'rb'))['point']
for it in range(120):
    t1=time.time(); rp=b-B@y-s; rE=bE-BE@y; rd=-(cst+Bt@x+BE.T@nu); rd[:P]+=z; mu=(x@s+z@y[:P])/(M+P)
    pobj=y[L]; dobj=-(x@b)-nu@bE
    print(it,'margin %.3e dual %.3e'%(1-pobj,1-dobj),'residual %.1e %.1e dual %.1e mu %.1e'%(abs(rp).max(),abs(rE).max(),abs(rd).max(),mu),'%.0f s'%(time.time()-T),mem(),'MB',flush=True)
    pickle.dump(dict(point=(y,s,x,z,nu),J=J,L=L,nf=nf,J2=J2,on=on,margin=1-pobj),open(sv+'.tmp','wb')); os.replace(sv+'.tmp',sv)
    if max(abs(rp).max(),abs(rE).max())<1e-7 and abs(pobj-dobj)<1e-6*max(1,abs(pobj)): print('DONE'); break
    if '--first' in sys.argv and 1-pobj>1e-6 and max(abs(rp).max(),abs(rE).max())<1e-9: print('MARGIN POSITIVE'); break
    w=x/s; K=np.zeros((m,m),order='F'); BW=(diags(w)@B).tocsc()
    for a in range(0,m,ch): K[:,a:a+ch]=(Bt@BW[:,a:a+ch]).toarray()
    del BW; dg=np.einsum('ii->i',K); rho=np.median(dg); dg[:P]+=z/y[:P]; dg+=1e-13*dg; dg+=1e-14*rho; del dg
    for a in range(0,m,ch): K[:,a:a+ch]+=rho*(BE.T@BE[:,a:a+ch])
    K,inf=sl.lapack.dpotrf(K,lower=1,overwrite_a=1,clean=0)
    if inf: print('factorisation stops',inf); break
    Y,_=sl.lapack.dpotrs(K,np.asfortranarray(BE.T),lower=1); Sch=BE@Y; Sch=(Sch+Sch.T)/2
    def step(rcs,rcy):
        rhs=rd+Bt@(w*rp-rcs/s); rhs[:P]+=rcy/y[:P]
        a,_=sl.lapack.dpotrs(K,np.asfortranarray((rhs+rho*(BE.T@rE))[:,None]),lower=1); a=a[:,0]
        dn=np.linalg.lstsq(Sch,BE@a-rE,rcond=1e-14)[0]; dy=a-Y@dn
        ds=rp-B@dy; dx=(rcs-x*ds)/s; dz=(rcy-z*dy[:P])/y[:P]; return dy,ds,dx,dz,dn
    def ratio(v,dv): q=(dv/v).min(); return min(1.,-1/q) if q<0 else 1.
    dy,ds,dx,dz,dn=step(-x*s,-z*y[:P]); ap=min(ratio(y[:P],dy[:P]),ratio(s,ds)); ad=min(ratio(x,dx),ratio(z,dz))
    mua=((x+ad*dx)@(s+ap*ds)+(z+ad*dz)@(y[:P]+ap*dy[:P]))/(M+P); sig=max((mua/mu)**3,1e-4)
    dy,ds,dx,dz,dn=step(sig*mu-x*s-dx*ds,sig*mu-z*y[:P]-dz*dy[:P]); del K
    ap=.95*min(ratio(y[:P],dy[:P]),ratio(s,ds)); ad=.95*min(ratio(x,dx),ratio(z,dz)); y=y+ap*dy; s=s+ap*ds; x=x+ad*dx; z=z+ad*dz; nu=nu+ad*dn
