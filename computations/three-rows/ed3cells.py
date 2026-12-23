#!/usr/bin/env python3
"""Short exact proof of the scalar step of Appendix A.2 of the paper (rational arithmetic only): 269 cells.

REGION, notation and STATEMENT are those of ed3check.py, here for exactly 1/100 <= u <= 1/2.
A cell is {a in a triangle} x {c/(1-2u) in a triangle} x {u in an interval}.  In barycentric coordinates of the cell
every quantity is a homogeneous polynomial.  In each cell the program expands the polynomials of one alternative:
  digits 0-2: L_i-J;  3: -R;  4-6: p_i(1-p_i)-h_j-h_k-R;  7: the four polynomials P-(23/16+C/2)R, P-(13/12+a_i+c_i)R.
All coefficients are >= 0, so the polynomials are >= 0 on the cell.  (If R <= 0 at a point of a cell 7, alternative (2) holds.)
TREE describes the subdivision in prefix order: a digit is a cell with its alternative; a letter halves an edge,
a,b,c of the a-triangle, d,e,f of the c-triangle, g the u-interval.  The start is the whole region.
The tree was found by a floating-point search; nothing here depends on that.
"""
from fractions import Fraction as Q
from itertools import product
TREE = "gfegc3ac3gac3a03303cg3gc3g3ac303cd7aa711gacb0703gab0c70d71gab0c70d7b1d7e170a0g3a0bag30d710fgbec3daffec30fgc3acg30a0g303c60g30606agc3agc3a0303cg300e36gbec3daaac6c60663daaac6c60663ac3aggc3a0aa0330063gcbba3633ggaaacb63c60b6c36b6c36cb636aaaaaaac6c60666666666c3ac3edaac6063daac6063dae0ac6063agc3a0303gaac606363gaacb63c60b6c36c76acb6b630c76c3ac3gagc3a0303a0ga0303cac7edc767b6g2c767a0d6eabac606a0a0776gc3d0d3eac3gac3a033033cag3c7c707a0g3ba060d0d3eaceaaac1c1g1c15111aac3c3533gd0d5eeac1acg300e10155033ccbggde0f70aa7e17e1f61b0ba7b0b0770c7gdf707000"
# polynomial: (degrees (a,c,u), {exponents (3 of a, 3 of c, 2 of u): coefficient})
def con(k): return ((0,0,0),{(0,)*8:Q(k)})
def mul(x,y):
    r={}
    for e,s in x[1].items():
        for f,t in y[1].items():
            g=tuple(map(int.__add__,e,f)); r[g]=r.get(g,0)+s*t
    return (tuple(map(int.__add__,x[0],y[0])),r)
def unit(i): return tuple(int(i==j) for j in range(8))
ONE=[((1,0,0),{unit(i):Q(1) for i in (0,1,2)}),((0,1,0),{unit(i):Q(1) for i in (3,4,5)}),((0,0,1),{unit(i):Q(1) for i in (6,7)})]
def add(x,y,s=1):                      # x + s y, after raising both to the same degrees
    for i in range(3):
        while x[0][i]<y[0][i]: x=mul(x,ONE[i])
        while y[0][i]<x[0][i]: y=mul(y,ONE[i])
    r=dict(x[1])
    for e,t in y[1].items(): r[e]=r.get(e,0)+s*t
    return (x[0],r)
def nonneg(x): return all(t>=0 for t in x[1].values())
def check(t,A,C,u):
    U=((0,0,1),{unit(6):u[0],unit(7):u[1]}); W=add(con(1),U,-2)
    a=[((1,0,0),{unit(k):A[k][i] for k in range(3)}) for i in range(3)]
    c=[mul(((0,1,0),{unit(3+k):C[k][i] for k in range(3)}),W) for i in range(3)]
    p=[add(add(U,a[i]),c[i]) for i in range(3)]; UU=mul(U,U)
    if t<3:
        J=add(add(con(1),U,Q(-2,3)),UU,Q(1,6))
        L=mul(p[t],add(mul(add(con(2),a[t],-1),add(con(1),U,-1)),mul(add(con(1),a[t],-1),c[t]),-1))
        return nonneg(add(L,J,-1))
    R=add(add(mul(con(Q(1,3)),U),UU,Q(1,6)),mul(mul(a[0],a[1]),a[2]))
    for i in range(3): R=add(R,mul(a[i],c[i]),-1)
    if t==3: return all(v<=0 for v in R[1].values())
    q=[mul(x,add(con(1),x,-1)) for x in p]; h=[add(x,mul(x,x),Q(-1,2)) for x in c]
    if t<7:
        i=t-4; return nonneg(add(add(add(q[i],h[(i+1)%3],-1),h[(i+2)%3],-1),R,-1))
    P=con(0)
    for i in range(3): P=add(add(P,q[i]),h[i],-1)
    return all(nonneg(add(P,mul(f,R),-1)) for f in [add(con(Q(31,16)+Q(0)),U,-1)]+[add(con(Q(13,12)),add(a[i],c[i])) for i in range(3)])
def mid(x,y): return tuple((s+t)/2 for s,t in zip(x,y))
def main():
    pos=0; n=[0]*8; o,z,h,t=Q(1),Q(0),Q(1,2),Q(1,3)
    stack=[(((o,z,z),(h,h,z),(t,t,t)),((o,z,z),(z,o,z),(z,z,o)),(Q(1,100),h))]
    while stack:
        A,C,u=stack.pop(); k=TREE[pos]; pos+=1
        if k.isdigit():
            assert check(int(k),A,C,u),('NOT PROVED',k,A,C,u); n[int(k)]+=1; continue
        m='abcdefg'.index(k)
        if m==6: x=(u[0]+u[1])/2; stack+=[(A,C,(x,u[1])),(A,C,(u[0],x))]; continue
        T=A if m<3 else C; i=m%3; j=(i+1)%3; x=mid(T[i],T[j])
        T1=tuple(x if s==j else T[s] for s in range(3)); T2=tuple(x if s==i else T[s] for s in range(3))
        stack+=[(T2,C,u),(T1,C,u)] if m<3 else [(A,T2,u),(A,T1,u)]
    assert pos==len(TREE)
    print('PROVED on 1/100 <= u <= 1/2. cells %d; alternatives (1): %d, (2): %d, (3): %d, (4): %d'%(sum(n),sum(n[:3]),n[3],sum(n[4:7]),n[7]))
main()
