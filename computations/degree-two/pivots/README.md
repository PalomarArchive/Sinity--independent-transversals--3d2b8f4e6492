# Sparse links in a smallest degree-two counterexample

**Proposition.** Let $G$ have $n\ge1$ rows of four labels, maximum degree at most two and no conflicts inside a row. Suppose $G$ is a counterexample to $N(G)\ge 2^{n+1}$ with as few rows as possible, where $N$ counts independent transversals. Then every pair of rows either spans at most two conflicts or belongs to the following nine-cycle configuration. In that configuration the pair has exactly three conflicts $04,05,14$ between rows $0123$ and $4567$ and three distinct outside labels $a,b,c$ give a cycle
$$
0-4-1-a-2-b-6-c-5-0.
$$
In particular an alternating path on five distinct labels in two rows is impossible, since it would use four conflicts. The argument leaves the nine-cycle exception open.

The finite part uses [check.py](check.py). Run `python3 check.py` with Python 3.10 or newer. It uses just the standard library and integer arithmetic.

## Deleting rows

For $n=1,2,3$ there are at least $4,8,16$ transversals respectively. For two or three rows subtract at most $4n\cdot4^{n-2}$ bad tuples from $4^n$, counting each conflict separately. Thus deleting $k\le3$ rows always leaves at least one row in a smallest counterexample.

Let $E$ be the conflicts within the deleted rows. Record each outside label adjacent to them by its set $D_i$ of neighbors there. Each set has size one or two and different outside labels may have the same set. Fill unused degree at deleted labels by fresh dummy outside labels, never selected. Each deleted label now occurs twice among the edges of $E$ and the sets $D_i$ together.

For a transversal of the remaining rows, let $S$ be the indices of the selected outside labels in this list. Write $C(S)$ for the number of choices on the deleted rows avoiding $E$ and the labels in $\bigcup_{i\in S}D_i$. A move adds edges on the outside indices with degree at most $|D_i|$ at $i$. Discard edges meeting dummies, edges inside a row and redundant copies. This respects the degree bound. The outside transversal survives exactly when no move edge lies in $S$.

It suffices to find a law of moves such that
$$
 2^k\Pr(\text{no move edge lies in }S)\le C(S).
$$
Indeed, summing over legal outside transversals gives $N(G)\ge 2^k\mathbb E N(G')\ge 2^{n+1}$ by minimality, a contradiction.

The checker forms every boundary by taking the first remaining slot of a deleted label and either making it a singleton or grouping it with a slot of another deleted label. It counts $C(S)$ among the $4^k$ choices. It searches for uniform mixtures by pairing the outside slots, dropping loops and duplicate edges. It then checks degrees and the displayed inequality on every subset with $C(S)<2^k$, except where a stated same-row pair is forbidden.

The search normally uses at most four equiprobable moves, with repetitions allowed. To try width $w$ maintain for each subset a demand of $\lceil w(2^k-C(S))/2^k\rceil$ hits when positive. The bit sets in `cover` encode which demands exceed each integer threshold. A move must hit every subset still needing all remaining moves. Decrease by one each demand it hits, then recurse. The direct check of the chosen moves is independent of this search shortcut.

## One and two rows

Call an outside label meeting two labels of a fixed row a double hit. The one-row check eliminates every pattern except no double hits, two distinct pairs sharing one label, or the three pairs of a triangle. In particular a complete $2$-by-$2$ conflict graph is impossible since it repeats a pair. The checker applies this test to each row under consideration, including hits from the other deleted rows.

Number two rows $0,1,2,3$ and $4,5,6,7$. The checker takes all subsets of the sixteen possible edges of sizes three through eight, filters by degree and removes equivalent copies by permutations within rows and exchange of rows. There are 28 representatives. It sets aside the stated nine-cycle case, allowing interchange of $2,3$ and of $6,7$. Two-row deletion works on all other boundaries passing the one-row test apart from the following cases.

**Six-cycle.** The edges $04,05,14,16,25,26$ form a six-cycle, possibly accompanied by $37$. The labels $3,7$ share an outside neighbor $8$. Delete its row $8,9,10,11$ too. If $37$ is present, choosing $8$ gives three completions and each available other choice gives nine. Otherwise the additional internal edges are, up to symmetry, none, $39$, $39$ and $79$, or $39$ and $(7,10)$. This exhausts the possibilities since $3,7$ have only one spare slot apiece. The checker treats all five cases directly.

**Path and disjoint edge.** The internal edges are $04,05,14,26$ and the outside labels $a,b,c,d$ meet respectively $13,26,37,57$. If $b$ shares a row with any of $a,c,d$, omit subsets containing that pair. Each of the three resulting two-row tests succeeds.

Otherwise delete the row of $b=8$ too. The only additional internal edges are $28,68$. The other labels $9,10,11$ have six outside slots, separate from $a,c,d$ because the latter have degree two already. Use each of the following rules with probability one half.

* Assign $a,c,d$ by a uniform bijection to $9,10,11$. Join each assigned outside label to the outside neighbors of its assigned deleted label.
* Add the triangle on $a,c,d$. Pair the six remaining slots using a uniform mixture hitting with probability at least $3/4$ whenever all three of $9,10,11$ are blocked.

For the second rule the checker finds the small mixture on those six slots. It checks the combined law directly on every subset for all five boundaries remaining after the one-row test. This completes the proposition.

The one-row, two-row and two groups of three-row checks have sizes 39, 1,125, 56 and 5 respectively, counting the three same-row tests separately. The 12 boundaries set aside arise from choosing the cycle's two extra row labels in $2\cdot2$ ways and allowing zero, one or two common outside neighbors of the two unused labels.


## Where the double hits originate

Suppose a label 4 in row B meets two labels 0,1 of A, with no third edge between these rows. Then **no label has a double hit on B**. Thus the only way two rows which both receive double hits can send one to each other is the nine-cycle exception.

To see this, suppose B receives one. The one-row restriction implies that A receives the pairs 01,02 and possibly 12, after exchanging 0 with 1 and 2 with 3 as needed. Label 4 already used both slots, so the incoming pairs in B must be 56,57 and possibly 67 up to relabeling. All labels representing the remaining pairs have both slots used. The single slots left in A are at 3 twice, plus 1 and 2 if the pair 12 is absent. Those left in B are at 6 and 7 if 67 is absent. Any sharing of outside labels must pair one of these slots from A with one from B. The function `nonmutual` checks all such partial pairings. In each of the twenty cases it finds and verifies a uniform mixture of four moves for deleting A and B. This contradicts minimality.
