# Each type 0 row can send at most one donor

Sinity

Use the setting of [the two type 2 reduction](README.md), together with the [restrictions on receiving rows](../../nine/more/README.md). Write $q_i$ for a row receiving $i$ donors. There is at most one $q_3$ row and all its neighbors are in $q_0$ rows.

**Proposition.** A $q_0$ row sends at most one donor in total. Thus if $a,b,c$ count the ordinary $q_2$ rows outside nine-cycle blocks, the $q_3$ rows, and the separate nine-cycle blocks respectively, there are at least $2a+3b+2c$ rows of type $q_0$.

The remaining case is a $q_0$ row B sending donors to both a $q_2$ row A and a $q_3$ row D. These two rows are nonadjacent. The links from B to A and D each have just the donor's two edges, by the [sparse-link reduction](../../pivots/README.md). Name A's slots as before and use the following list for D:
$$
 A=((0,1),(0,2),(1,3),(4,5)),\qquad
 D=((6,7),(6,8),(7,8),(9,10)).
$$
Slots 0 and 6 are in B. Slots 1, 7 and 8 are the other donors. Slots 4 and 5 concern A's spare, slots 9 and 10 concern D's spare. All missing edges take never-selected dummy slots.

Delete A and D. For active slots T let $F(T)$ be the original extension count minus four times the survival probability after adding a random move, exactly as in [the two type 2 reduction](README.md). The degree and coincidence checks work as before. In particular no move joins one of $2,3,4,5$ with one of $9,10$, so each added edge has distinct endpoints even if an outside label appears in both sets.

Given an assignment of the other rows except B, its contribution summed over choices for B is
$$
 G(S,u)=F(S\cup\{0\})+F(S\cup\{6\})+uF(S)
$$
where S contains all active slots outside B and $u$ is the number of available further choices in B. We show this contribution is nonnegative in suitable groups. The resulting sum proves the proposition by minimality as before.

## Grouping two outside rows

Suppose a second $q_0$ row R holds a donor $z$ among the slots. Assume R has either no further slots or one further slot $x$ on a different label. Fix the outside choices except B and R. Write S for the slots they activate and $u$ for the number of choices in B besides its donors when R takes $z$. This choice is always possible as $z$ only meets deleted labels.

For each of the other three labels of R, put $v=-1$ when it is unavailable before choosing in B. Otherwise it leaves $v=u$ or $v=u-1\ge0$ choices besides the donors in B, because B receives no donor. At most two labels reduce $u$, since B and R have at most two edges between them. With $E_i$ the singleton containing $x$ for its label, and empty otherwise, it suffices to check
$$
 G(S\cup\{z\},u)+\sum_{i:v_i\ge0}G(S\cup E_i,v_i)\ge0.
$$

Let C be the row of slot 1, the other donor to A. If C is a $q_0$ row, take R to be C. There is no further contact with A. In D the only possible further contact is a single edge to the spare, or one donor, since two singleton hits on D's spare would send a donor to C. Relabel so that the extra slot is 9 or 7 respectively. These give the first three cases of the verifier, with $z=1$ and the extra slot absent, 9 or 7.

## A within a nine-cycle

If C receives a donor, its link with A is the three-edge link in [the nine-cycle analysis](../../nine/README.md). This is the separate case because B has type 0. Use physical labels $A_0,\ldots,A_3$, $C_4,\ldots,C_7$ with cycle
$$
 A_0-C_4-A_1-\alpha-A_2-\beta-C_6-\gamma-C_5-A_0 .
$$
Thus $\alpha$ is B's donor to A. In the slot convention above $\alpha,C_4,\beta,C_5$ have slots $0,1,2,3$ in that order. Row B has no contacts with C. Row C has no contacts with D.

The other two donors to D come from distinct $q_0$ rows. Take one such row L different from the row of $\beta$, and name its donor slot 7. Its only possible further contact with either deleted row is a single edge to A's spare, as all the other contacts in A are accounted for, and A's spare cannot send L a donor. If present, name that slot 4 and apply the preceding two-row grouping to B and L, with $z=7$ and $x=4$. This is the fourth case.

In the remaining case L has no other contacts with the deleted rows. Fix all choices outside the deleted rows except B, C and L, and denote the slots so activated by S. First take L's donor 7. Among choices in C, label $C_4$ is always possible. Let $e,t$ be the availability bits of $C_5,C_7$ respectively. Label $C_5$ is blocked exactly by $\gamma$, so the availability of $C_6$ is $e\,1_{2\notin S}$ by the cycle. These tests are independent of B's choices. Thus with $u$ as before, summing over B and C gives $H(S\cup\{7\},u,e,t)$ where
$$
 H(T,u,e,t)=G(T\cup\{1\},u)+eG(T\cup\{3\},u)+(e\,1_{2\notin T}+t)G(T,u).
$$

For any other available choice in L the corresponding sum is $H(S,v,f,h)$ with $\max(0,u-1)\le v\le u$, $0\le f\le e$, $0\le h\le t$. Indeed changing from the donor can only remove options in B and C. Row B receives no donor, and L is not the row of $\beta$. The relation between the availability of $C_5,C_6$ therefore continues to hold, including when L contains $\gamma$.

The fifth case checks $H(S\cup\{7\},u,e,t)\ge0$ and
$$
 H(S\cup\{7\},u,e,t)+3H(S,v,f,h)\ge0
$$
for all the stated parameters. This suffices because there are at most three other choices in L. Sum the latter inequalities with weight $1/3$ for those choices and use the former for the remaining weight.

## Verification

Run `python3 mixed.py` with Python 3.10 or later. The [verifier](mixed.py) contains weighted seed lists for the five cases. Average the seeds over independent swaps of 4 with 5, 7 with 8 and 9 with 10 fixing any designated extra slot and, when L is used, fixing slot 7. The code checks all edge charges and all 42,048 group inequalities exactly after clearing denominators. Additional restrictions arising from coincidences, dummies and contacts outside the two deleted rows can only remove states from those checked.
