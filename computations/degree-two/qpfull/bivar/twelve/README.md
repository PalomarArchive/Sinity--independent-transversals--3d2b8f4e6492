# The twelve-row case in degree two

Sinity

**Claim.** Every graph of maximum degree two with twelve rows of four labels has at least $8192$ independent transversals.

Suppose otherwise. By the [eleven-row result](../README.md) and its predecessors, we have a counterexample with the minimum number of rows. Keep the masks, blocks and telescoping argument of the [proof through ten rows](../../../graph-qpfull.md). Types 4 and 5 are rows in separate and folded nine-cycle blocks respectively. Other rows have types 0, 2 or 3.

Apply the [restrictions on receiving rows](../../../nine/more/README.md). A link between two receiving rows in distinct blocks can only be empty or a single edge incident to a spare, and type 3 can meet only type 0. The [two-receiver reduction](../../../dtc/linked/README.md) and [mixed reduction](../../../dtc/linked/mixed.md) show that each type 0 row sends at most one donor in total. Recall that a donor is a label with both neighbors in the same row. Types $0,2,3,4,5$ therefore send at most $1,0,0,1,2$ donors respectively. Indeed only type 0 can send one outside its block, and each internal three-edge link accounts for one in each direction.

## Scores and pair groups

Write $X$ for a legal partial assignment of size $j$ and $A$ for a vacant row. For any row $B$ let $h_B$ count incident edges from selected labels, and $b_B$ its number of free labels, ignoring its own choice. The number of singly blocked labels is $2(4-b_B)-h_B$ by the degree bound.

As before, the score of $A$ has a base payment per outside row (a row outside its block), plus rates for external slots, including nonnegative dummy rates. Use the [one-row deletion terms](../README.md) with $n=12$ and the eleven-row bound $2^{12}$. The other basic terms have the following directed payments.

* Add $e(2j-h_A)$ to the score, paying $e h_B$ to each outside row $B$. This is covered since $\sum_B h_B\le2j$ over all rows.
* Add $s$ to the score of a type 0 row, paying $s$ on each outside link on which it sends a donor. There is at most one such link.

The coefficients $e,s$ are nonnegative. We use no global type-count terms. The remaining terms are described below. In each case we prove that the total score covers all its directed payments **in sum** over assignments and vacant rows. The payments themselves have nonnegative sum by the same pair grouping and vacant-base correction as before. The two directions for a vacant pair are grouped together with all ways of filling exactly one row. The report of each side now includes its type, whether a single edge uses its spare, and its hit count. Both hit and free counts in the opposite row stay unchanged if we occupy it.

## Fixing a mask

Only levels $j=10,11$ use further terms. Fix the occupied rows, the vacant row $A$ and its active-slot mask. Let $U$ be the outside rows whose chosen labels hit $A$, one for each active external slot. Call the other occupied outside rows $V$. Fix all selected labels in $U$ and inside the block. Let $d$ be the number fixed inside the block. The fixed labels have at most
$$
 R=2(d+|U|)-h_A
$$
incidences left outside $A$. In a row $B\in V$ the number $F_B$ of possible choices keeping the mask and all other choices fixed is $b_B$ minus the number of its free labels adjacent to $A$. This is at least one.

Each new term below gives $A$ a score $\lambda R$ and pays **minus** a specified credit to each occupied outside row. We prove that $\lambda R$ plus all credits is nonnegative in sum over the fixed class. We may multiply by any nonnegative integer depending on the level, type and mask of $A$.

## Three credits from changing one choice

Call a row $B\in U$ exposed if its selected label is the sole blocker of some label in $A$. In each exposed row take the three unselected labels as targets. If two labels of $B$ meet the same label of $A$, exclude the unselected one of this pair. These sets are fixed throughout the class. The excluded label has a neighbor in vacant $A$, so if blocked it is singly blocked. Hence the pair report determines the numbers $a_B,l_B$ of free and singly blocked targets. More explicitly, start with $b_B-1,\,2(4-b_B)-h_B$. If a label is excluded, subtract $r-1,\,2-r$ respectively, where $r$ is the number of free labels of the pair in $B$.

Let $z_B$ be the bound on donors sent by $B$ from the first section, reset to zero if the selected label hits $A$ twice. In that case $B$ is type 0 and its only possible donor has been used. Thus at most $z_B$ targets in $B$ can be donors.

Write $[x]_+=\max(x,0)$ and $\delta_C=1$ if $C$ has nonzero type, zero otherwise. For each $\lambda=1,2,3$ use each of the following three choices of credits. Unlisted rows receive zero credit.

| Terms | Exposed $B\in U$ | $C\in V$ |
|---|---|---|
| I | $2a_B-\lambda l_B$ | $2[\lambda-[F_C-1-\delta_C]_+]_+$ |
| II | $2a_B-\lambda l_B+z_B$ | $2[\lambda-(F_C-1)]_+$ |
| III | $2a_B-\lambda l_B$ only when $z_B=0$ | $2[\lambda-(F_C-1)]_+$ |

To verify I, count changes that free one specified singly blocked target. At most $R$ such targets have a fixed blocker. For each of the others, if the blocker lies in $C\in V$, at least $[F_C-1-\delta_C]_+$ changes in $C$ release it. Indeed at most one alternative can still block the target, and this requires a donor to $C$. There are at most two targets per selected blocker. Thus the number of changes, counting the target, is at least $\lambda\sum_B l_B-\lambda R$ minus the credits of $V$. Conversely each free target has at most two neighbors to select in a reverse change. Summing over the class bounds the same number above by the sum of $2\sum_B a_B$. This proves the required inequality.

For II start with $F_C-1$ changes and lose at most one for each donor target, at most $\sum_B z_B$ in total per assignment. For III keep only the target sets with $z_B=0$, where there is no loss. The same double count applies.

## A fourth credit from available incidences

For $\lambda=1,2,3$ put $p=\lambda+1$. For every $B\in U$ let $c_B$ count the edges from its three unselected labels into $A$. This equals the link size minus the size of the activated slot. Give $B$ credit $6-c_B-p h_B$ and give $C\in V$ credit $2[p-F_C]_+$.

Here take **all** unselected labels in $U$ as targets. They receive $\sum_{B\in U}h_B$ hits because none hits a selected label. At most $R$ hits come from fixed labels. Write $m_C$ for the number from the choice in $C\in V$. Pointwise,
$$
 p\sum_{B\in U}h_B
 \le (p-1)R + \#\{\text{fixed hits on targets}\}
       +\sum_{C\in V}\big(F_C m_C+2[p-F_C]_+\big).
$$
In sum over the class, $F_C m_C$ can be replaced by the number of edges to targets from **all** possible choices in $C$. To see this, group by the choices outside $C$ and sum over its $F_C$ alternatives. The fixed hits and these possible edges together use at most $\sum_{B\in U}(6-c_B)$ target incidences outside $A$. Since $p-1=\lambda$, this proves the fourth inequality.

## Verification

Run `python3 check.py` in this directory with Python 3.10 or newer. The [checker](check.py) uses the standard library, [certificate.txt](certificate.txt), and the mask and block definitions from [the earlier checker](../../check.py). The first integer is $D$. Lines starting with $-1$ have the deletion format of the eleven-row calculation. Other lines list level, type, mask, vacant and occupied bases, $e,s$, then at levels 10 and 11 the four triples of coefficients in the order above, followed at every level by the external slot rates.

For the directed payments an occupied opposite row belongs to $U$ precisely when its choice activates a slot in $A$. The availability bits in the pair report count the free labels adjacent to $A$. Thus every credit is computable from a single pair. For the block recurrence, if $k$ rows are occupied outside the block, $d=j-k$ and the mask supplies the rest of $R$. Apply the same integer recurrence with all these score additions and no restriction on the numbers of blocks. The checker gives $\lceil A_0/D\rceil=9275>8192$, contradicting the counterexample.
