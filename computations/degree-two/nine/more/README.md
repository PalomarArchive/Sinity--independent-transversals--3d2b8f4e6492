# Restrictions on rows receiving double hits

Sinity

Let $G$ be a counterexample to $N(G)\ge2^{n+1}$ with the fewest possible rows, in the degree-two setting with $n\ge1$ rows of four labels and no conflicts within rows. Use the [sparse-link reduction](../../pivots/README.md) and the [nine-cycle analysis](../README.md).

An outside label hitting two labels in a row is a **donor** to that row. Each row has type $q_0,q_2$ or $q_3$ according to the number of donors it receives. Write a receiving row as $0123$, with the donor pairs $01,02$ in type $q_2$ and $01,02,12$ in type $q_3$. In either type, $3$ is the spare. For type $q_2$, call $1,2$ the peripherals.

## Proposition

* **At most one row has type $q_3$.** Its neighbors are all in rows of type $q_0$.
* Two $q_2$ rows, unless joined by the three-edge link in a nine-cycle, have at most one edge between them. Such an edge must meet at least one spare. If present, the rows have no common outside neighbor except possibly one completing a triangle on the two spares.
* No triangle has all three labels in receiving rows.

There are further restrictions on **nonadjacent** receiving rows. A common neighbor is an outside label meeting both rows. Record its two endpoints as a pair.

1. Two $q_2$ rows have at most two common neighbors. The endpoint pairs cannot both join peripherals, both join spares, or be two spare-peripheral pairs with a spare in each row.
2. Between $q_3$ and $q_2$, if there are two common neighbors, the endpoints in the $q_2$ row must be a peripheral and the spare.

These claims concern the specified pairs of rows even when one belongs to a nine-cycle with some other row.

## Proof by deletion

Consider two receiving rows $0123$ and $4567$. A link of three edges would belong to a nine-cycle, so both rows would have type $q_2$. Set aside such links. All remaining links between receiving rows are matchings of size zero, one or two. Indeed a link consisting of a double hit forces its sender to have type $q_0$. Hence **every donor of the two rows is outside the pair** and its degree is exhausted.

The remaining incidence slots are $1,2,3,3$ for a $q_2$ row or $3,3$ for a $q_3$ row, with indices shifted by four in the second row. Each edge of the matching $E$ uses one slot in each row. An outside label meeting both rows uses another slot in each. Thus the common neighbors correspond to a multiset $P$ of endpoint pairs with multiplicity allowed up to the remaining slot counts. All unused slots are singleton sets of neighbors of separate outside labels, including distinct dummies for missing incidences. In particular the construction covers unsaturated graphs. No singleton slots from the same row can belong to a common outside label, since that would be an additional donor.

The [checker](check.py) enumerates the matching and this multiset for types $33,32,22$, with the first row always having at most as many slots as the second. It selects the cases prohibited in the proposition and the two further restrictions. It identifies equivalent cases by exchanging peripherals in either row and exchanging rows of equal type. These permutations preserve donor pairs as a family. The checker permits all selections of outside labels, even if some selections are impossible due to row or edge constraints.

To finish the triangle claim, observe that the three labels of a triangle are in distinct rows. A nonspare label of a receiving row has a donor neighbor. It cannot belong to a triangle, since its two neighbors would then include the donor and the donor's other neighbor in the receiving row. Thus a triangle of receiving rows must use three spares, and by the pair result each row has type $q_2$. No pair among them can have a three-edge link, since the nine-cycle uses only nonspares on that link. Each pair has exactly the spare-spare edge and has the third spare as its only common neighbor. On deleting all three rows the outside sets are therefore the two donor pairs and the two singleton peripheral slots for each row, all represented by distinct labels. This gives one last case.

For completeness, let $D_i$ be the neighbors in the $k$ deleted rows of outside label $i$, and $S$ the selected outside indices. A move adds a graph $M$ on the outside indices with degree at most $|D_i|$ at each $i$. Drop edges incident to dummies, within a row, and redundant copies. The resulting smaller graph still has maximum degree two. An independent outside transversal survives the move exactly when $S$ contains no move edge.

The checker counts completions $C(S)$ by enumerating the $4^k$ choices on the deleted rows avoiding $E$ and $\bigcup_{i\in S}D_i$. It verifies the degree allowances of each move and the inequality
$$
  2^k\Pr(S\text{ contains no move edge})\le C(S) \tag{1}
$$
for every subset with $C(S)<2^k$. It holds automatically on the others. Summing over outside transversals gives $N(G)\ge 2^k\mathbb E N(G')\ge2^{n+1}$ by minimality, where $G'$ denotes the smaller graph after the move. At least one row remains because the elementary bounds for $n\le3$ precede the sparse-link reduction. This proves each exclusion.

### Verification

Run `python3 check.py` with Python 3.10 or newer. The checker uses only integer arithmetic and the standard library. The [certificate file](moves.json) lists moves for each case. Every entry consists of a positive integer weight followed by a colon and a sequence of edges, each encoded by two hexadecimal boundary indices. Normalize the weights by their sum. No symmetry averaging of the moves is needed.

| Types | Certificates | Nontrivial subset checks |
|---|---:|---:|
| $33$ | 5 | 2,001 |
| $32$ | 8 | 2,773 |
| $22$ | 60 | 16,981 |
| Triangle | 1 | 3,835 |
| Total | 74 | 25,590 |

### The $q_3$ restriction by hand

For two $q_3$ rows, independently select one distinguished donor uniformly in each row. Join it to both outside neighbors of its spare, using only the remaining outside neighbor if the spares are adjacent. In the latter case join the distinguished donors to each other as well. In each row join the two remaining donors, then cross-match these two pairs of donors uniformly. This respects the degree allowances, including when the spares share an outside neighbor.

In a row let $a$ count active donors and $s$ indicate that no active outside label blocks the spare. With the spare-spare edge ignored there are $F=\binom{3-a}{2}+s$ possible choices for that row. First check all move edges confined to this side. Among the three ways to choose the distinguished donor let $u,v$ count the surviving choices with respectively zero or one active donor among the other two. Their local edge prevents both being active. The values of $(u,v)$ for $a=0,1,2,3$ are
$$
 (3,0),\quad (s,2),\quad (0,2s),\quad (0,0).
$$
Use $b,t,F',u',v'$ on the other side. Let $e$ indicate a spare-spare edge and $J=\mathbf1_{a,b\le2}(1-\mathbf1_{a=b=2}/2)$. Nine times the survival probability is
$$
 (u+v)(u'+v')-\tfrac12 vv'-e\,st\,abJ .
$$
The cross-matching costs one half if both remaining pairs have an active member. The last term removes the cases with both distinguished donors active when they are joined. Substitution of the four displayed pairs for each row gives
$$
 4\big((u+v)(u'+v')-\tfrac12vv'-e\,st\,abJ\big)
 \le 9(FF'-e\,st),
$$
as required. The checker tests this scalar inequality for all $a,b,s,t,e$ and independently certifies the five possible boundary patterns for this pair of types.

The [companion calculation](obstruction.md) shows why the same unrestricted deletion test fails for any number of separated $q_2$ rows, even with one $q_3$ row added.

