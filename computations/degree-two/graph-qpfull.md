# Independent transversals in degree two through ten rows

Sinity

**Theorem.** In a graph of maximum degree at most two on $1\le n\le10$ rows of four labels, the number $N$ of independent transversals is at least $2^{n+1}$.

Discard conflicts within rows. For $n=1,2,3$ the bounds are $4,8,16$ respectively, by subtracting at most $4n\,4^{n-2}$ bad tuples for $n\ge2$. Suppose there is a counterexample with as few rows as possible. Use the [pivot reductions](pivots/README.md) and [nine-cycle analysis](nine/README.md), whose deletion arguments only use the result for smaller orders. We establish the following stronger bounds **under the resulting restrictions**.

| $n$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $N$ at least | 76 | 124 | 271 | 573 | 1,136 | 1,948 | 2,197 |

## Rows and blocks

For row $i$ give each distinct outside label meeting $i$ a slot listing its neighbors in $i$. Pad unused degrees with dummy singleton slots, never active. The one-row reduction leaves three lists up to renaming.

| Type | Slots indexed from zero |
|---|---|
| 0 | $0,0,1,1,2,2,3,3$ |
| 2 | $01,02,1,2,3,3$ |
| 3 | $01,02,12,3,3$ |

A slot is active if its outside label is selected. Write $S$ for the bit mask of active slots. In a vacant row the free labels are those outside the union of the active slots. Let $f$ count them. In a partial transversal of size $k$ the mask has at most $k$ ones.

A link of three edges must be $04,05,14$ between $A=0123$, $B=4567$, on the cycle
$$
 0-4-1-a-2-b-6-c-5-0 .
$$
If $a,b,c$ lie in three different rows, group $A,B$ into a block and call both rows type 4. If they lie in the same row $C$, group all three rows and call them type 5. These are the only cases. In the first case the rows of $a,b,c$ have no further contact with $A,B$. Only one label remains outside the cycle in each of $A,B$, so neither can have another three-edge link. In the second case all three internal links have three edges, again leaving no further three-edge link. Thus the blocks are disjoint. Give each remaining row its own block.

Types 4 and 5 use the list of type 2. The physical orders $(0,1,2,3),(4,5,6,7),(a,b,c,\text{spare})$ correspond to local order $(1,0,2,3)$ in that list. External slots point outside the block. Their indices are $1,3,4,5$ for type 4 and $4,5$ for type 5. Slots $0,2$ cannot both be active in either type since they point into a single row. The same holds for $1,3$ in type 5. In a one-row block all slots are external.

## Scores between blocks

The certificate gives integers $v,w$ and a rate for each external slot, indexed by the size $k$ of the partial transversal and the type and mask of a vacant row $i$. Give each row $j$ outside its block a directed score from $i$, consisting of a base $v+\delta_k$ if $j$ is vacant or $w$ otherwise, plus the rates of all slots of $i$ belonging to $j$. We specify $\delta_k$ below. Add dummy rates once, separately. They are nonnegative by the checks on inactive singleton slots. Denote the total score from $i$, including dummies, by $H_i$.

We claim $\sum H_i\ge0$ summed over all partial transversals and their vacant rows. For an unordered pair $i,j$ in different blocks fix a partial transversal of size $k$ avoiding both. Take both directed scores when both rows are vacant, then the remaining directed score for each legal way to occupy exactly one of the two. These groups partition all directed scores, since forgetting the choice in the second row recovers the fixed assignment.

To test a group, start with inactive slots on its link. The possible links are empty, a single edge, two independent edges or two edges sharing a label. Thus the checker takes no slots, one singleton, two singletons on distinct labels, or one double slot opposite two singletons on the same label. In the last case the side sending the double hit receives none by the pivot reductions, so has type 0. Two independent edges are impossible at type 4 since its external singleton on the cycle points to $b$, whose row has no other contact with $A,B$. Type 5 has only one label with external contacts.

Each side reports to the other the number of slots on this link, the total number of free labels, and the availability bits of those labels represented by slots at the opposite side. The orders are aligned along the link. The checker allows both orders for pairs, and tests both sides' bit lengths against the opposite slot counts. To sum the contributions directed from $i$, take its score with both vacant, then add its score at level $k+1$ once per free choice in $j$. A choice represented by a slot in $i$ activates precisely that slot, and all other choices leave the mask unchanged. Thus the opposite report suffices, even for a slot hitting two labels.

First omit $\delta_k$. Minimize the directed sum for each pair of reports over all states on its own side, and add the reverse minimum. Let $h$ be the least such sum at level $k$. Set $\delta_k=\max(0,\lceil-h/2\rceil)$ since each group uses the vacant base twice. Set $\delta_{n-1}=0$. This proves the claim.

## A telescoping bound by blocks

Write $P_j$ for the number of legal partial transversals on $j$ rows, including the choice of rows. Seek integers $A_n=D>0,A_{n-1},\ldots,A_0$ such that
$$
 \frac{f A_{j+1}}{j+1}-\frac{A_j}{n-j}-H_i
$$
is nonnegative **in sum** over all partial transversals of all sizes $j<n$ and all vacant rows $i$. At level $j$ the sum of $f$ is $(j+1)P_{j+1}$ by counting extensions and the sum of one is $(n-j)P_j$. Thus the desired inequality gives $DN-A_0\ge\sum H_i\ge0$.

Fix a block of size $t$ and an outside partial transversal of size $k$. Sum the expression over all legal ways to fill any subset of the block, including none, and over its remaining vacant rows. If $j-k$ rows are filled, each such row has
$$
 H_i=(n-t-k)(v+\delta_j)+kw+\sum_{\text{external slots}}\text{rate}
$$
using its state at level $j$. Only the empty filling involves $A_k$, with total coefficient $-t/(n-k)$. Thus in descending order of $k$ choose $A_k$ to be the floor of the least upper bound imposed by these groups, that is, the minimum over the groups of $(n-k)/t$ times the sum with the $A_k$ term omitted. This makes each group nonnegative. The checker uses the common scale $\operatorname{lcm}(1,\ldots,n)$ for exact divisions.

For a singleton block take every mask with at most $k$ ones. For a type 4 block take all three selection bits of $a,b,c$ and the counts $x,y\in\{0,1,2\}$ of active slots at the two spares. Require $k$ at least the sum of the bits plus $\max(x,y)$, since the three cycle labels have no spare contacts. For a type 5 block two spares have identical outside neighbors, and the remaining spare shares none with them by the nine-cycle analysis. Take every choice of the remaining spare, with respective activation counts $x,x,y$ and $k\ge x+y$. The two slots at each spare are interchangeable. For either block the checker enumerates each row vacant or taking one of its four labels, using the cycle to activate internal slots and discarding conflicts.

## Verification

Run `python3 check.py` in [qpfull](qpfull/), with Python 3.10 or newer. The [checker](qpfull/check.py) uses only the standard library. Each score file starts with $D$, followed by records $k,\text{type},S,v,w$ and the external rates in slot order. The checker expands entries by slot permutations and checks the expanded table. Linear programming was used to find the scores. The group inequalities and the resulting integer lower bounds $\lceil A_0/D\rceil$ are checked without an optimizer.

## A restriction at eleven rows

If a counterexample has eleven rows, at least two of its rows must receive double hits. Indeed the result through ten allows the same structural reductions. Suppose there are at least ten rows of type 0. For the eleven-row certificate only, modify the last step of the recurrence at $k=0$. Each type 0 row is a singleton block. Use its empty-mask bound on ten designated rows, and the minimum over all types on the remaining row. More precisely, if the first bound is $U$ and the minimum is $V$, each expressed as an upper bound on $A_0$ by the previous rule, choose $\lfloor(10U+V)/11\rfloor$. This is sufficient because the empty outside assignment is unique and the coefficient of $A_0$ is $-1/11$ per row. The calculation gives $N\ge8,416$, contradicting $N<4,096$.

