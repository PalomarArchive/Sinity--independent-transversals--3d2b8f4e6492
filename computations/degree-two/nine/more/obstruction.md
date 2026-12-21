# A limit of pointwise deletion for separated receiving rows

Sinity

Use the [deletion inequality](README.md). Take a nonempty collection of rows of types $q_2$ and $q_3$, with at most one $q_3$ row. Assume there are no edges among these rows and every boundary index touches only one of them. Use all boundary subsets in the pointwise test, without any restrictions from the outside graph. Then **no probability distribution of moves satisfies the test**. This concerns only the stated deletion technique.

## The local edges forced by zero completions

In a $q_2$ row the donors $x,y$ hit $01,02$ and the other boundary indices $p,q,s,t$ hit $1,2,3,3$ respectively. The graph $H$ of pairs blocking all the nonspares is the path with edges $xy,xq,yp$. At a $q_3$ row, $H$ is the triangle of donors, and $s,t$ again hit the spare.

For each edge $uv$ of $H$, the selections $\{u,v,s\}$ and $\{u,v,t\}$ each give zero completions, even with every other index unselected. Thus every positive-probability move must hit both selections. For each edge of $H$ absent from the move, each of $s,t$ has to be joined to one of its endpoints. Both $s,t$ have degree allowance one, and the allowance at each vertex of $H$ equals its degree in $H$. This leaves three cases.

1. The move contains $H$. One incidence each remains at $s,t$.
2. Exactly one edge is absent. The slots $s,t$ join its two ends in some order. All allowances are exhausted.
3. Two edges sharing a donor $x$ are absent. Both $s,t$ join $x$, and the remaining edge of $H$ is present. One incidence remains at each of the two other ends of the missing edges.

Indeed, two or more missing edges must have a common endpoint, and no vertex of $H$ has degree greater than two. With only one missing edge its endpoints have just one incidence apiece available. Call the indices with one incidence remaining the **ends** of their row. Cases 1 and 3 have two ends each. All further edges form a matching on the ends. Complete the matching arbitrarily, allowing two ends in the same row to be paired. A duplicate of a prescribed edge has no effect. Adding edges only decreases survival, so a lower bound on the resulting survival suffices.

## Weights

On each $q_2$ row give weight two in total to the four choices of a donor and one of $s,t$, uniformly. Give weight four in total to the two choices of both $p,q$ and one of $s,t$, uniformly. Give weight six in total to the two choices of a single donor, uniformly. These groups have respectively one, one and two completions, so the weighted sum of the local completion count divided by two is $9$.

On the possible $q_3$ row give weight one to each choice of a donor and one of $s,t$. Each has one completion, so the weighted sum of the completion count divided by two is $3$.

Use the product weights. Since rows are separated, the expected surviving weight of any law satisfying the pointwise test must be at most the product of these targets. We show that every move consistent with the zero-completion constraints strictly exceeds it.

In case 2 a $q_2$ row has surviving weight $11$ if the missing edge joins the two donors, and $19/2$ if the missing edge meets a peripheral slot. For a $q_3$ row it is $4$. These closed rows already beat their respective targets.

In cases 1 and 3, after the specified local edges have been imposed and before matching the ends, no surviving selection uses both ends. The weights are as follows.

| Type | Case | Neither end | First end only | Second end only |
|---|---|---:|---:|---:|
| $q_2$ | 1 | 6 | 3 | 3 |
| $q_2$ | 3 | 3 | 4 | 4 |
| $q_3$ | 1 | 0 | 3 | 3 |
| $q_3$ | 3 | 0 | 2 | 2 |

For example, in case 3 at $q_2$ with missing edges $xy,xq$, the imposed edges are $xs,xt,yp$ and the ends are $y,q$. The single-donor choices contribute three each to neither and to $y$, the donor-plus-spare choices contribute one to $y$, and the remaining choices contribute four to $q$.

Replacing any case 1 weights by the corresponding case 3 weights cannot increase survival. With all other choices fixed, either zero, one or both ends may be forbidden. For each of these three possibilities the sum of allowed entries is no larger after the replacement.

## Cycles

After contracting the two ends of each row, the completed matching gives a disjoint union of cycles, allowing loops and parallel edges. Orient each cycle and name the ends left and right along that orientation. For weights $(a,b,b)$ in the table, the transition matrix from the preceding right-end bit to the current right-end bit is
$$
 M(a,b)=\begin{pmatrix}a+b&b\\a&b\end{pmatrix}.
$$
If the previous right end is selected, the current left end is forbidden. The trace of the product around a cycle therefore counts the surviving weight, including for a loop.

With all open rows using case 3 weights, write $T=M(3,4)$ and $U=M(0,2)$. On a cycle of $m$ rows of type $q_2$ the trace of $T^m$ exceeds $9^m$, since the two eigenvalues of $T$ are $(11\pm\sqrt{57})/2$ and the larger exceeds $9$.

For a cycle of length $m$ containing the one $q_3$ row, put $g_m=\operatorname{tr}(UT^{m-1})$. The characteristic polynomial of $T$ gives
$$
 g_1=4,\quad g_2=28,\quad g_3=244,\quad g_4=2236,\qquad
 g_m=11g_{m-1}-16g_{m-2}\quad(m\ge3).
$$
These first four values each exceed $3\cdot9^{m-1}$. Moreover $g_4>9g_3$, and a ratio greater than $9$ implies the next ratio is greater than $11-16/9>9$. Thus every component beats its target. Multiplying gives the required contradiction.

