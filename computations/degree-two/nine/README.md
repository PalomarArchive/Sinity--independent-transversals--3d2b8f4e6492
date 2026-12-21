# The nine-cycle exception in degree two

Sinity

Let $G$ be a counterexample to $N(G)\ge 2^{n+1}$ with as few rows as possible. Here $n\ge1$ rows have four labels each, conflicts are edges of a simple graph of maximum degree two between rows, and $N$ counts independent transversals. Use the following consequences of [the sparse-link reduction](../pivots/README.md).

* A label outside a row that meets two of its labels gives a **double hit**. The pairs hit in a row are either none, two distinct pairs sharing a label, or the three pairs of a triangle.
* If a label in $X$ gives a double hit in $Y$ and there are no other edges between $X,Y$, then $X$ receives no double hit.
* Every link between two rows has at most two edges unless it consists of the three edges of a path with the following nine-cycle continuation. Write the rows as $A=0123$, $B=4567$ and the edges as $04,05,14$. There are distinct outside labels $a,b,c$ on the cycle
$$
0-4-1-a-2-b-6-c-5-0.
$$

Write $R_v$ for the row containing $v$. Call a row full if every label there has degree two.

## Proposition

In the nine-cycle case, one of the following descriptions holds.

1. **All together.** $R_a=R_b=R_c=C$. Each of $A,B,C$ receives exactly two double hits. Their three labels off the cycle are pairwise nonadjacent. Two of these labels have the same two neighbors, in distinct outside rows. The third label has no neighbor in common with them.
2. **All separate.** $R_a,R_b,R_c$ are pairwise distinct, full, receive no double hits and have no further contact with $A,B$. The labels $3,7$ have $x\in\{0,1,2\}$ common neighbors. Each such neighbor $z$ lies in a separate row $R_z$ outside $A,B,R_a,R_b,R_c$. Each $R_z$ receives no double hit and has no other contact with $A,B$. When $x=1$, $R_z$ is full and has no edges to $R_a,R_b,R_c$.

In the separate case, the six neighbors of the three labels of $R_b$ other than $b$ are all distinct and none meets $A$ or $B$. The analogous six neighbors for $R_a$ are distinct and at most one meets $A$ or $B$, in which event it meets $7$. Reflecting the cycle gives the corresponding statement for $R_c$ with $3$ in place of $7$.

The proposition does not determine $x$ in the separate case. The last section describes an obstruction to doing so by a particular deletion argument.

## Deletion certificates

For $n\le3$ the bound follows directly. There are four choices for one row. For $n=2,3$ subtract at most $4n\,4^{n-2}$ bad tuples from $4^n$. Thus a smallest counterexample has at least one row left after deleting $k=2$ or $3$ rows.

Let $E$ consist of the edges inside the deleted rows. Index outside labels meeting the deleted rows by $i$ and let $D_i$ be the set of neighbors there. Fill unused degree on the deleted side with distinct dummy outside labels that are never selected. In particular **each of $3,7$ starts with two incidences** before any further contacts are specified.

For an outside transversal let $S$ be the set of selected boundary indices. Write $C(S)$ for the number of completions on the deleted rows, avoiding $E$ and all labels in $\bigcup_{i\in S}D_i$. A move is a graph $M$ on the outside indices of degree at most $|D_i|$ at $i$. Add its edges to the remaining graph, dropping dummy edges, edges within a row and duplicates. This preserves the degree bound. An independent outside transversal survives exactly when $S$ contains no edge of $M$. It suffices to find a distribution satisfying
$$
2^k \Pr(S\text{ contains no edge of }M) \le C(S) \tag{1}
$$
for every possible $S$. Summation gives $N(G)\ge 2^k\mathbb E N(G')\ge 2^{n+1}$ by minimality applied to the resulting graphs $G'$, a contradiction.

We impose (1) on every subset except those containing a specified forbidden pair, such as two labels in a single outside row. A pair with equal indices excludes a known dummy. Constraints with $C(S)\ge 2^k$ hold automatically.

## Exhausting the boundary cases

The reflection swaps $0,4$ and $1,5$ and $2,6$ and $3,7$, interchanging $a,c$. If $a,b$ share a row, the path $1-a-2-b$ is a three-edge link. Its required continuation from $b$ begins $b-6-c$, since both $b$ and $6$ already have degree two. Hence $c$ is in that same row. Reflection handles $b,c$. We may therefore treat the all-together case first, and otherwise assume $R_b$ is distinct from $R_a,R_c$.

For each deletion of $A,B$ and a third row numbered $8,9,10,11$, the edges $04,05,14$ are fixed. The cycle labels among $a,b,c$ in the third row are numbered from $8$ in that order. Each of $a,b,c$ specifies its two neighbors $12,26,56$, respectively, as internal edges if deleted and as an outside set otherwise. The only remaining slots of $A,B$ are at $3,7$. These are the cases in [cases.py](cases.py).

* **abc.** The three links already have three edges apiece, so the remaining labels $3,7,11$ are pairwise nonadjacent. The two hits on each row are $01,12$ on $A$, $45,56$ on $B$ and $ab,bc$ on the third row. There can be no further hits since only one label per row has unused degree. The surviving boundaries have two copies of one pair among $3,7,11$ and two singletons at the remaining label. The two outside labels giving that pair lie in different rows, since otherwise the pair they form would be hit twice in their own row.
* **ac.** With $a,c$ together but $b$ elsewhere, $3$ cannot meet the third row. The link would contain the path $1-a-2$ and a disjoint edge. Likewise $7$ cannot meet it. All boundaries are excluded.
* **b.** With $a,b,c$ separate, delete $R_b$ as the third row. Each of $3,7$ can have at most one edge to its three free labels, since two would give a two-edge path and a disjoint edge. Allow neither extra edge, one at either end, or both to the same or different free labels. Only the boundaries with no extra edge, $x$ copies of the pair $37$ and all remaining sets beyond the fixed cycle sets singletons survive. In particular no double hit is received in $R_b$.
* **a.** Delete $R_a$ instead. As in case ac, $3$ cannot meet $R_a$. Label $7$ can have at most one edge there, since otherwise $B$ would give a double hit with no further contact, yet $B$ receives a double hit from $0$. Thus also $R_a$ receives no double hits, by its two-edge link with $A$. Again all additional internal edges are excluded. The only surviving pair sets beyond the fixed cycle sets are copies of $37$, possibly accompanied by one pair joining $7$ and a free third-row label. This proves the stated neighbor restrictions. Reflect for $R_c$.
* **z.** Now each common neighbor $z$ of $3,7$ lies outside $A,B,R_a,R_b,R_c$. If there are two, their rows differ by the prohibition on a repeated double hit. With $8=z$, neither $3$ nor $7$ has another edge to $R_z$, since the sender would then give a double hit with no further contact while receiving double hits itself. The only surviving boundaries have at most one further pair $37$ and otherwise singletons beyond the fixed cycle sets. Hence $R_z$ receives no double hits.
* **two.** As a separate check, when $x=1$ the two-row deletion of $A,B$ alone rules out $z$ in any of $R_a,R_b,R_c$. Its boundary is $12,26,56,37,3,7$ with one prohibition between $37$ and one of the first three sets.

For each choice of internal edges, partition the available slots into singletons and pairs of slots at distinct labels. This is exhaustive since outside degree is at most two. The function `allowed` tests the one-row double-hit condition on pairs among the free labels of the third row. No hit there can involve an occupied label, except for the two already prescribed hits in case abc, which has only one free label. Indeed the occupied labels have both incident edges prescribed and none of their neighbors can also meet a free label. In case z this last assertion uses the restriction on additional contacts just proved. Quotient by permutations of the free labels, and in cases b, ac, z by the reflection above. In ac the reflection also exchanges $8,9$, which have no remaining slots.

**Further exclusions.** In each surviving b or a boundary, forbid the singleton corresponding to one missing edge at a free third-row label. All such tests succeed. For b there is one test per boundary. For a there is one per boundary unless a free label shares a neighbor with $7$, in which case test that label and an unshared one separately. The reflection covers c. For z with $x=1$ there is one analogous test. Thus all the asserted rows are full.

Finally, in the surviving b boundary with $x=1$, forbid the simultaneous selection of $z$ and one neighbor of a free third-row label. This excludes an edge between $R_z$ and $R_b$, since such a neighbor in $R_z$ could not be selected with $z$. In the surviving z boundary with $x=1$, forbid $a$ and one neighbor of a free third-row label. This excludes an edge to $R_a$, and by reflection to $R_c$. The free labels and their singleton slots are interchangeable for each of these tests.

## Exact verification

Run `python3 check.py` with Python 3.10 or newer. The [checker](check.py) uses only the standard library and integers. For each boundary to exclude, [moves.json](moves.json) lists positive integer weights followed by a colon and a sequence of hexadecimal index pairs encoding the edges of a move. Normalize by the total weight, and independently exchange each pair of interchangeable outside indices with probability one half. These are indices with equal singleton sets, excepting indices fixed by a prohibition. The checker averages the survival count over the corresponding images of $S$. Swaps fixing $S$ may be omitted since the pairs of indices are disjoint. It checks the degree bounds, counts completions directly and tests (1) by cross multiplication. No search or numerical solver is needed to verify the certificates.

| Case | Excluded | Set aside | Subset tests |
|---|---:|---:|---:|
| two | 3 | 0 | 99 |
| ac | 15 | 0 | 1,495 |
| abc | 8 | 3 | 100 |
| b | 69 | 3 | 19,910 |
| a | 61 | 5 | 22,721 |
| z | 9 | 2 | 3,127 |
| Further exclusions | 13 | 0 | 11,907 |
| Total | 178 | 13 | 59,359 |

There are 191 cases including the 13 set aside.

## Why the unrestricted b test leaves every value of $x$

Consider the surviving b boundaries, with no additional prohibitions on subsets. These have $a,c$ as fixed outside labels, $x$ common neighbors of $3,7$, the remaining singleton slots of $3,7$, and six singleton slots grouped into three pairs by the free labels $9,10,11$ they meet. No distribution of moves satisfies (1) on every subset of such a boundary.

**At least one common neighbor.** Pick one, $z$. The sets $\{z,a\}$ and $\{z,c\}$ have three completions each, so the edges $za,zc$ must each occur with probability at least $5/8$. Write $h$ for their number in a move, so $\mathbb E h\ge 5/4$.

Now select $z$ and one singleton from each of the three pairs at $9,10,11$. Each of the eight resulting subsets has one completion, hence the expected number surviving a move is at most one. But the move edges on those six singletons form a matching. Together with the three pairing edges they form a bipartite graph, being the union of two matchings. The two color classes are disjoint selections avoiding the matching. Adding $z$ spoils at most $2-h$ of these, so at least $h$ selections survive, a contradiction.

**No common neighbor.** There are five pairs of singleton slots now, at $3,7,9,10,11$. Each of the $32$ selections of one from each pair has exactly one completion, and adjoining either $a$ or $c$ leaves none. Hence the mean number of surviving selections is at most four. In every positive-probability move, each surviving selection must contain a neighbor of $a$ and a neighbor of $c$.

Discard move edges within a pair, which cannot affect these selections. Contract each of the five pairs to a vertex in the move graph on the ten singletons. Components are paths, including isolated vertices, and cycles, including possible two-edge cycles. A cycle has two surviving choices. A path on $\ell$ vertices has $\ell+1$ choices, since at each position one may choose the left or right slot and a right choice followed by a left choice is forbidden. The two extreme choices on a path each use only one of its two unlinked end slots. Only end slots can be joined to $a$ or $c$, since the singletons have degree allowance one.

Unless some path has both end slots joined to $a$, one can choose an extreme on every path avoiding all neighbors of $a$. Thus one path has both ends joined to $a$ and another has both joined to $c$. With at least three components there are at least eight choices. With exactly two, both are paths and the minimum is $2\cdot5=10$. This contradicts the mean bound of four. This obstruction concerns only the requirement on all subsets for this deletion, without extra information about the outside graph.

