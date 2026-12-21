# A row cannot donate to two rows of type 2

Sinity

Consider a smallest counterexample by row count to the following bound. A graph has n rows of four labels each, all edges go between rows and each label has degree at most two. There should be at least $2^{n+1}$ independent transversals. A donor to a row has both neighbors in that row. A row of type 2 receives two donors, hitting two different pairs with one label in common. A type 0 row receives none.

**Proposition.** Each type 0 row sends donors to at most one type 2 row.

In particular, if there are $a$ type 2 rows outside nine-cycle blocks and $b$ separate nine-cycle blocks, at least $2a+2b$ rows have type 0. The other, folded, nine-cycle blocks use only their own rows as donors. This follows from [the sparse-link reduction](../../pivots/README.md) and [the nine-cycle cases](../../nine/README.md).

## Proof

Suppose a type 0 row B sends different labels to two type 2 rows A and D. By the sparse-link reduction both links to B consist just of that donor's two edges. The link between A and D must be a matching of at most two edges. Indeed, if either sends a donor to the other then the two-edge case would force its sender to have type 0. In the exceptional three-edge case the remaining two donors lie either in distinct outside rows or together in a type 2 row, by the nine-cycle result. Neither fits B. No additional restrictions on the A–D link or the external contacts of the two rows are needed.

Encode A's four labels by the pairs of slots
$$
 (0,1), (0,2), (1,3), (4,5)
$$
and D's by the same list plus six. Each pair lists the two possible blocking contacts. Slots 0 and 6 denote B's two donors. Slots 1 and 7 are the other donors. A matching edge between A and D consumes one singleton slot on each side. Use slot 5 or 11 for the respective spare label if matched. Other singleton slots are individual external contacts, with a fresh never-selected dummy for each missing edge. Two singleton slots across the two sides may represent the same outside label.

Delete A and D. A move adds edges between remaining external slots, charging no more than the number of freed incidences to each slot. We forbid pairing a singleton slot of A to a singleton of D so an edge never has identical endpoints. A donor has no additional contacts, and two singleton slots on the same side cannot coincide since the graph is simple and all donors are already recorded. Ignore edges meeting dummies or within a row and discard duplicate edges. These changes preserve the survival test for each legal outside assignment. The resulting graph has maximum degree at most two.

Fix a legal choice on all rows except A,D,B. Write S for the selected slots other than 0 and 6. B can choose either donor or any one of $u\in\{0,1,2\}$ available other labels. Each other label leaves S unchanged because the only contacts from B into A and D are its donors. For a set of active slots T write $C(T)$ for the number of legal pairs in A and D avoiding those slots and the internal matching. Let $P(T)$ be the probability a random move has no edge with both endpoints in T. Set $F(T)=C(T)-4P(T)$.

The certificate in [check.py](check.py) gives a fixed distribution for each matching satisfying
$$
 F(S\cup\{0\})+F(S\cup\{6\})+uF(S)\ge0.
$$
This is a grouped bound. Individual assignments of B need not satisfy the analogous inequality. Summing over the fixed outside choices gives the original count at least four times the expected count after the move. There is at least one row left, so minimality gives the desired contradiction.

## Checking

Run `python3 check.py` with Python 3.10 or later. The checker enumerates every matching with at most two edges up to interchange of A and D and the spare-slot convention. Each certificate lists moves with integer multiplicities. For each move also apply every combination of swapping 4 and 5, swapping 10 and 11, and interchanging the two sides that preserves the matching. Use the resulting list uniformly with repetitions. The program checks degree charges and all 9,984 grouped inequalities across 19 cases by integer arithmetic. It allows every subset of the other exterior slots, so additional coincidences, row restrictions, external conflicts and dummies are harmless. No optimizer is required.
