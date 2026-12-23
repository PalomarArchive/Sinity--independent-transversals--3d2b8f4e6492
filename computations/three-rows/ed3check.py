#!/usr/bin/env python3
"""Exact proof of the scalar step of Appendix A.2 of the paper (integers only, no rounding, no floating point).

REGION.  a1 >= a2 >= a3 >= 0, a1+a2+a3 = 1;  c1,c2,c3 >= 0, c1+c2+c3 = C = 1-2u;  1/100 <= u <= 1/2.
Program covers the larger region 1/128 <= u <= 1/2.
Notation:  p_i = u+a_i+c_i,  h_i = c_i-c_i^2/2,  J = 1-2u/3+u^2/6,
           L_i = p_i((2-a_i)(1-u)-(1-a_i)c_i),  R = u/3+u^2/6+a1a2a3-sum a_i c_i,  P = sum p_i(1-p_i)-sum h_i.
STATEMENT.  At every point of the region at least one of these holds:
  (1) L_i >= J for some i;
  (2) R <= 0;
  (3) p_i(1-p_i)-h_j-h_k >= R for some i, {i,j,k}={1,2,3};
  (4) R > 0 and P >= max(13/12+max(a_i+c_i), 23/16+C/2) R.
With (1)-(4) of the appendix each alternative gives Z >= J(u) >= 2^-u, that is ED-def for three rows and A = 1.

METHOD.  Bisection of boxes in (a1,a3,c1,c2,u); a2 and c3 follow from the sums.  All corners are integers
divided by M = 2^40, bisection is exact (an odd width stops the program), and each test compares integers.
Bounds used on a box:
  (1) L_i increases with c_i on [0,1-2u] (derivative >= (a_i-u)^2+u-u^2 at the right end, L_i concave in c_i), so
      take the lower c_i. If that is <= 1-u on the box, L_i-J is concave in a_i and in u separately: four corners.
  (2) upper R: upper u; a1a2 <= min(product of upper ends, (1-a3)^2/4); lower sum a_i c_i: lower ends, and
      the part of C not yet assigned gets the least lower a_i.
  (3),(4) p(1-p) is least at an end of the interval of p; h increases on [0,1].
"""
import sys
K = 40; M = 1 << K; M2 = M*M; M3 = M2*M; M4 = M3*M

def test(b):
    (a1l,a1h),(a3l,a3h),(c1l,c1h),(c2l,c2h),(ul,uh) = b
    al = (a1l, max(M-a1h-a3h, a3l), a3l); ah = (a1h, min(M-a1l-a3l, a1h), a3h)
    cl = (c1l, c2l, max(0, M-2*uh-c1h-c2h)); ch = (c1h, c2h, M-2*ul-c1l-c2l)
    if al[1] > ah[1] or ch[2] < 0: return 0                      # box misses the region
    for i in range(3):                                          # (1), scaled by 6 M^3
        c = cl[i]
        if c <= M-uh and all(6*(u+a+c)*((2*M-a)*(M-u)-(M-a)*c) >= 6*M3-4*u*M2+u*u*M
                             for a in (al[i],ah[i]) for u in (ul,uh)): return 1
    low = sum(x*y for x,y in zip(al,cl)) + max(0, M-2*uh-sum(cl))*min(al)
    R = 8*uh*M2 + 4*uh*uh*M + min(24*ah[0]*ah[1], 6*(M-al[2])**2)*ah[2] - 24*low*M    # upper R times 24 M^3
    if R <= 0: return 2
    q = []; h = []
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        lo = max(ul+al[i]+cl[i], M-uh+al[i]-ch[j]-ch[k]); hi = min(uh+ah[i]+ch[i], M-ul+ah[i]-cl[j]-cl[k])
        q.append(2*min(lo*(M-lo), hi*(M-hi))); c = min(M, ch[i]); h.append(2*c*M-c*c)     # times 2 M^2
    H = sum(h)
    if any(12*M*(q[i]-H+h[i]) >= R for i in range(3)): return 3
    f = max(52*M+48*max(x+y for x,y in zip(ah,ch)), 69*M+24*(M-2*ul))                     # factor times 48 M
    if 48*12*M2*(sum(q)-H) >= f*R: return 4
    return -1

def main():
    root = ((M//4,M),(0,M*3//8),(0,M),(0,M),(M//128,M//2))      # contains the region: a1>=1/3, a3<=1/3
    count = [0]*5; depth = 0; stack = [(root,0)]
    while stack:
        b,d = stack.pop(); depth = max(depth,d); t = test(b)
        if t >= 0: count[t] += 1; continue
        w = max(range(5), key=lambda i:(b[i][1]-b[i][0])*(2 if i==4 else 1)); l,h = b[w]
        if (h-l) % 2 or d >= 100: sys.exit('NOT PROVED: box %s' % (b,))
        x = (l+h)//2
        stack.append((b[:w]+((x,h),)+b[w+1:],d+1)); stack.append((b[:w]+((l,x),)+b[w+1:],d+1))
    print('PROVED on 1/128 <= u <= 1/2. boxes %d, depth %d; outside %d, alternatives (1)-(4): %d %d %d %d'
          % (sum(count),depth,*count))
main()
