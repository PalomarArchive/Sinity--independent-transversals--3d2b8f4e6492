# A constructive proof of Theorem 6.1 for equal weights

This text belongs to Section 6 of the paper *Independent transversals under a union condition*. The proof in the paper is shorter but not constructive. The proof here is an induction on integer weights, after Aharoni, Berger and Ziv, *Independent systems of representatives in weighted graphs*, Combinatorica 27 (2007), in the version of Graf, Harris and Haxell. It gives an algorithm; `tests/constructive_proof.py` runs it and checks every step on small graphs. A second AI agent has read the proof. It is not verified in Lean.

There are $n$ rows of $r$ labels, and $N(x)$ is the set of labels in conflict with $x$. The *union condition* says that $|N(x)\cup N(y)|\le r$ for all $x,y$ in conflict. $V$ is the set of all labels, and $w(A)=\sum_{v\in A}w(v)$.

**Theorem.** Assume the union condition. For every function $w$ on the labels there is an independent transversal $M$ with $w(M)\ge w(V)/r$. Equivalently, some random independent transversal contains every label with probability exactly $1/r$.

The two forms are equivalent by linear programming duality: if the vector with all entries $1/r$ were not a convex combination of independent transversals, some $w$ would separate it from them.

**The change.** The earlier proofs lower the weight of $v$ by the number of its conflicts with the centers and with the labels of $X$ in $B$. Under the union condition this would count common neighbours twice. The function $c$ below avoids it.

## Proof

By scaling and continuity we may assume that $w$ has integer values. Let $t_i$ be the largest value of $w$ in row $i$. We use induction on the integer $\Phi(w)=r\sum_i t_i-w(V)\ge0$.

Let $W$ be the set of labels at which $w$ takes the largest value of their row. Run the vacant search of Section 4 inside $W$, with all labels of $W$ marked and all rows as roots. If it fills every row, we have an independent transversal $M$ with $w(M)=\sum_i t_i\ge w(V)/r$.

Otherwise it stops with a nonempty set $R$ of roots. It has centers $a_1,\dots,a_h$ and disjoint nonempty sets $B_1,\dots,B_h$ of rows. Let $B$ be the union of the $B_i$, let $S=R\cup B$, let $T_i$ be the set of labels of $X$ in the rows of $B_i$, and let $Y$ be the union of the $T_i$. Then $|Y|=|B|\le|S|-1$. No two labels of $Y$ are in conflict or in the same row. Every label of $W$ in the rows of $S$ is in conflict with a center or with a label of $Y$. A label of $T_i$ is in conflict with $a_i$, but with no other center. For $v\in V$ define

$$c(v)=\sum_i\max\bigl([a_i\in N(v)],\ |N(v)\cap T_i|\bigr),$$

where the bracket is 1 if the statement in it is true, and 0 otherwise.

1. The $i$-th term is at most the number of $t\in T_i$ with $v\in N(a_i)\cup N(t)$. So the union condition gives $c(V)\le r|Y|$. It is used only here.
2. $c\ge1$ on the labels of $W$ in the rows of $S$, and $c=1$ on $Y$.

Let $w'=w-c$. In the rows of $S$ the largest value drops by at least 1, and in no row does it rise. So $\Phi(w')\le\Phi(w)-r|S|+r|Y|<\Phi(w)$. By induction there is an independent transversal $M$ with $w'(M)\ge w'(V)/r$.

*Exchange.* Suppose that some $y\in Y\setminus M$ is in conflict with no label of $M$. Replace the label $x$ of $M$ in the row of $y$ by $y$. If this is row $i$, then $w'(y)=t_i-1$. Also $w'(x)\le t_i-1$, because either $x\in W$ and $c(x)\ge1$, or $w(x)\le t_i-1$. So $w'(M)$ does not decrease. Since $x\notin Y$, the number $|M\cap Y|$ grows, and the exchanges come to an end.

Now $c(M)\ge|Y|$. Indeed, each $y\in M\cap Y$ has $c(y)=1$. Each $y\in Y\setminus M$ is in conflict with some $u\in M$. This $u$ is not in $Y$, and $c(u)\ge|N(u)\cap Y|$. Therefore

$$w(M)=w'(M)+c(M)\ \ge\ \frac{w(V)-r|Y|}{r}+|Y|=\frac{w(V)}{r}.\qquad\blacksquare$$
