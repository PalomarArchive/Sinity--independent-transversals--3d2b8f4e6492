"""python price.py n smax family smaxAll : which terms outside the family are violated by the dual solution of margin.py?"""
import sys,os,pickle; import numpy as np,scipy.linalg as sl; from scipy.sparse import hstack,diags,csc_matrix; from collections import Counter
n,smax,fam,sA=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]); d=os.environ['TMPDIR']+'/seven'
Q=pickle.load(open(d+'/m%d_%d_%s.pkl'%(n,smax,fam),'rb')); X=pickle.load(open(d+'/x%d_%d.pkl'%(n,sA),'rb')); D,R,names=X['D'].tocsc(),X['R'].tocsc(),X['names']; on=Q['on']; J=Q['J']
if sA!=smax: X2=pickle.load(open(d+'/x%d_%d.pkl'%(n,smax),'rb')); n2=[X2['names'][j] for j in J]; pos={c:j for j,c in enumerate(names)}; J=[pos[c] for c in n2]; R=X2['R'].tocsc()
y,s,x,z,nu=Q['point']; xi=np.zeros(D.shape[0]); xi[~on]=x
# multipliers on the ring from: identities and tight slack columns
R=R@diags(1/np.sqrt(np.asarray(R.multiply(R).sum(0)).ravel())); R=R[:,Q['J2']]; e=1.*(~on)+np.asarray(D[:,J[:Q['L']]].sum(1)).ravel()
B=hstack([D[:,J[:Q['L']]],csc_matrix(-e[:,None]),D[:,J[Q['L']:]],R]).tocsr()[on].toarray(); q,r,p=sl.qr(B.T,mode='economic',pivoting=True); k=int((abs(np.diag(r))>1e-9*abs(r[0,0])).sum()); p=np.sort(p[:k]); t=np.zeros(on.sum()); t[p]=nu; xi[on]=t
print('check: identities',abs(R.T@xi).max(),'least value on the family',(D[:,J].T@xi).min())
v=D.T@xi; inJ=np.zeros(len(names),bool); inJ[J]=True; nn=np.array([len(c[2]) for c in names]); size=np.sqrt(np.asarray(D.multiply(D).sum(0)).ravel())
E=np.array([bin(c[1]).count('1') for c in names]); bad=np.nonzero(~inJ&(v<-1e-9))[0]; print('excluded',(~inJ).sum(),'violated',len(bad))
print('by (slacks, conflicts): (violated, all excluded, worst)',{k:(int(((nn==k[0])&(E==k[1])&~inJ&(v<-1e-9)).sum()),c,'%.1e'%v[(nn==k[0])&(E==k[1])&~inJ].min()) for k,c in sorted(Counter(zip(nn[~inJ].tolist(),E[~inJ].tolist())).items())})
o=bad[np.argsort(v[bad])]; 
from core import pairs
for j in o[:25]: print('%.2e'%v[j],names[j][0],[p for i,p in enumerate(pairs(names[j][0])) if names[j][1]>>i&1],names[j][2])
pickle.dump([names[j] for j in o],open(d+'/viol%d_%s.pkl'%(n,fam),'wb'))
