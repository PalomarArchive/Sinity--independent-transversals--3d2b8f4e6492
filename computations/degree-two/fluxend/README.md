# The entropy bound for thirteen or more rows


Sinity

Let $N$ count the ways to choose one label in each of $n$ rows of four labels, avoiding conflicts. Each label has at most two conflicts. Discard all conflicts within rows.

**Proposition.** A smallest counterexample to $N\ge2^{n+1}$ cannot have $n\ge13$.

The argument uses minimality for the structural reductions and for the deletion inequalities. The [twelve-row argument](../qpfull/bivar/twelve/README.md) and its predecessors cover all smaller orders.

The [checker](check.py) and [price tables](prices.py) require Python 3.10 or later with assertions enabled and no third-party packages. No optimization or floating point comparisons enter the verification.

## 1. Local structure

Suppose $G$ is a smallest counterexample. We may assume $n\ge 13$ for the proof by contradiction. Call an outside label with two contacts in $A$ a donor to $A$. We use the [pivot reductions](../pivots/README.md) and the [nine-cycle analysis](../nine/README.md).

* The pairs receiving donor contacts in a row are either none, $01,02$, or $01,02,12$, in suitable local numbering. Call these types 0, 2, 3. All donors to a given row are in different rows. In types 2 and 3 call 3 the spare. In type 2 call 0 the center, and 1 and 2 the wings.
* A pair of rows has at most two edges except for the links of three edges described below. A donor on a two-edge link belongs to a type 0 row.
* Give rows $A,B$ physical numbers $0123,4567$ in a three-edge link. The link lies on the cycle
$$
0-4-1-a-2-b-6-c-5-0 .
$$
Here $A$ has center 1 and $B$ has center 5. Either $a,b,c$ are in three distinct type 0 rows with no further contact to $A,B$, or all three are in one row $C$. In the second case all three links among $A,B,C$ have three edges, and their spares are pairwise nonadjacent. Call the two cases separate and folded.

Use a role $h$ for each nonzero type. In type 2 this is the number of its three-edge links, respectively 0, 1 or 2. In type 3 put $h=3$. A donor on a three-edge link is a wing in its own row. Call that wing mutual. The only nonmutual wing in the separate case is the one touching $b$.

## 2. Entropy with a local weight

By [Haxell's independent transversal theorem](https://arxiv.org/pdf/2611.21966#page=3) $N>0$. Let $X$ be a uniform legal assignment. Reveal the rows in order of independent continuous uniform priorities, also independent of $X$. For a row $A$ let $P$ contain all priorities, including padding below, and all earlier choices. Write $p_v=\Pr(X_A=v\mid P)$.

For each root label $v$ of $A$ designate a set of at most four rows containing $A$ and every neighbor of $v$. We call this set its star and specify it in Section 6. The union of the four stars for $A$ has at most twelve other rows. Pad the other rows to twelve with independent dummy priorities. The number $r$ of these twelve earlier than $A$ is uniform from 0 to 12. Given $r$, the earlier positions are a uniform $r$-subset. In particular for a star of size $s$ the joint probability of rank $r$ and any specified earlier set of $t$ of its $s-1$ other rows is
$$
\frac{\binom{13-s}{r-t}}{13\binom{12}{r}}. \tag{1}
$$

Call a label free if it can replace the selected label while the other rows remain fixed. Write $m$ for the number free in $A$ and $u$ for the number of its donors selected. Index the full state by $i$ according to the following table. The past index $j$ uses the same rule with only past choices imposing conflicts or contributing donors.

| Row | Selected donors | Index |
|---|---|---|
| Type 0 | none | $m$ |
| Type 2 or 3 | 0 | $4+m$ |
| Type 2 or 3 | 1 | $8+m$ |
| Type 2 or 3 | 2 or 3 | $11$ |

In the last case $m=1$, and with one donor $m\le2$. Let $g=g(r,i)>0$ and $c=c(r,j)>0$ be the tables WEIGHT and PAST, with the common scale UNIT removed. In particular $c$ is known from $P$.

Further condition on all choices outside the star of $v$, writing $Z_v$ for these choices together with $P$. On assignments selecting $v$ put
$$
\rho_v=\frac{\mathbb E[g\mid Z_v]}{\Pr(X_A=v\mid Z_v)} .
$$
Conditioning first on $Z_v$ gives $\mathbb E[{\bf1}_{X_A=v}\rho_v\mid P]\le \mathbb E[g\mid P]$, allowing zero conditional probability. This is preserved by redistributing the weights at fixed $P$ and fixed selected label, since consistent assignments are conditionally uniform. Call the resulting positive weights $\rho'_v$.

Use $-\log p_v\ge \log(c\rho'_v)+1-p_v c\rho'_v$ on the event $X_A=v$. Sum over the selected events and take expectations. Conditional on $P$, the expected subtracted term is at most $c\mathbb E[g\mid P]\sum_v p_v$. Thus
$$
\mathbb E[-\log p_{X_A}]
 \ge \mathbb E[\log \rho'_{X_A} +1-g+\log c-g(c-1)]. \tag{2}
$$
By the chain rule the left sides sum to $\log N$.

## 3. Redistributing weight

Fix $X$ with $m=1$ in $A$. In a later row $J$ with $b>1$ free choices, change its choice to any other free label, obtaining $Y$. If this opens at least one new label in $A$, transfer from $Y$ to $X$ the amount $\delta_{ij}(r)/(b-1)$, with $i$ the full index at $X$ and $j$ now the full index at $Y$. The past and selected label of $A$ stay fixed. TRANSFERS gives triples $(\delta,\alpha,\beta)$ by ordered index pair. A unit of volume for a type of transfer means a unit of its coefficient of $\delta$.

The total volume received is at most $12-r$ and at most 3. Each contributing row has to contain a selected blocker solely responsible for at least one of the three blocked labels. With one active donor there are at most two such rows, and with at least two donors another label is blocked twice, again leaving at most two such rows.

The total volume given is at most $12-r$ since at fixed other choices in $J$ only $b-1$ different preceding choices can contribute. With two free labels in $A$ it is also at most two, since in reverse a neighbor of the other free label must be selected. With three free labels the same neighbor must cover both others, so it is the unique donor of that pair and the bound is one. No other assignment can give. These are the caps MAX_GET and MAX_GIVE. No assignment both gives and receives.

The original weight is at least $\min_i m_i g(r,i)$, where $m_i$ is the free count in state $i$. Group the completions given $Z_v$ by all choices except in $A$. Each group contributes $m_i g(r,i)$ to the numerator sum and at most one to the denominator count. The code checks that this lower bound exceeds every possible single-type gift at the applicable cap. This proves positivity over the whole simplex of volumes.

For the selected root we bound
$$
 \log(\rho'_v/2) -\sum_{ij}\alpha_{ij} I_{ij}+\sum_{ij}\beta_{ij} O_{ij},
$$
where $I,O$ denote amounts received and given in units of volume. The first step is to compute exactly all transfers by switches *within* the star, with the exterior fixed. The verifier computes the possible switches before checking priorities, then retains the actual transfers on later rows. It represents their volumes in sixths since $b-1$ divides six.

The second step is to bound the number $u_*$ of distinct exterior rows possibly involved in a transfer. At a fixed full assignment we may use the following upper bounds.

* For $m=1$ any exterior switch must release a label blocked by the exterior. Each such label has only one possible releasing row. In addition, from the global row cap of two or three subtract the number of interior rows with at least one possible switch, regardless of their priorities. Take the smaller bound.
* For $m=2$ let $w$ be the free alternative to the selected label. At most two minus the degree of $w$ in the residual star can be exterior rows containing a neighbor of $w$.
* For $m=3$ only state 7 can give. An exterior switch is impossible if an interior switch is possible, by uniqueness of the donor. It is also impossible if either alternative has two neighbors in the residual star. Otherwise use one as an upper bound.
* All remaining bounds are zero.

Each potential row belongs to one of the four stars of the root row, since it touches a previously or subsequently free label there. At fixed $X$ pad these exterior positions to the computed upper bound $u_*$ using any of the twelve positions outside the star, independently of priorities. For each earlier pattern in the star and $0\le l\le u_*$, suppose exactly $l$ of the padded exterior positions are later. Replace the weight in (1) by
$$
 \frac{\binom{u_*}{l}\binom{13-s-u_*}{r-t-u_*+l}}{13\binom{12}{r}} .
$$
This conditions only on positions, without revealing the associated choices to the local computation.

With the interior volumes fixed, the remaining possible volumes lie in a simplex with total at most $l$. Concavity gives a lower bound by the minimum at the vertices, zero and each individual type at volume $l$. The function atom computes this minimum, adds $1-g$ and uses the weights above. It obtains $\rho_v$ by summing $g$ over all legal completions in the same conditioning cell and dividing by the number selecting $v$.

To restore the subtracted linear terms, each switch of unit volume contributes, after averaging over priorities,
$$
 T_{ij}=\sum_{r=0}^{12} \frac{12-r}{156}(\alpha_{ij}(r)-\beta_{ij}(r)).
$$
Indeed $J$ is in a star of a newly free label, so it is among the twelve priorities. At fixed rank its chance of being later is $(12-r)/12$. Divide $T_{ij}/(b-1)$ equally among all newly free labels in $A$. Each of these roots sees $J$, the full free sets of $A,J$, the switch and the new free set of $A$ in its own star with the exterior fixed. Thus this part is computed at the blocked roots, even if $J$ is outside the star of the selected label. The function move looks up every switch type encountered, with no fallback for missing entries.

## 4. Balancing charges

For each group of roots in a common star, form the total from atom and move at the roots as above, summed over its $M$ legal completions. Subtract the following charges, in the units of prices.py. The sign convention is that a positive charge is subtracted. The status of a label is 0 if blocked, 1 if free but unselected, 2 if selected. Labels deleted by the exterior have status 0.

**Charges within a row.** The entries f and b at $m$ multiply, respectively,
$$
{\bf1}_{\text{status }1}-(m-1){\bf1}_{\text{status }2}
\quad\text{and}\quad
{\bf1}_{\text{status }0}-(4-m){\bf1}_{\text{status }2}.
$$
These sum to zero. Charge tot at $m$ once at the selected root. For type 0 charge don by $m$ and status at all four roots. At the center group of the other types replace the single tot charge by row at $(m+4,u)$. At each twice-blocked root charge twice with index $m$ for type 0 and $m+4$ otherwise.

The net of these charges accounts for the last two terms $\log c-g(c-1)$ in (2). More precisely, at every fixed assignment, their sum plus the priority average of those terms is at least $-10^{-8}$ per row. The function rows verifies this directly. Express the contact sets using bit masks of the four labels. In the three types the slot lists are respectively
$$
(1,1,2,2,4,4,8,8),\qquad (3,5,2,4,8,8),\qquad (3,5,6,8,8).
$$
Pad unused incidences by inactive singleton slots. Enumerate every subset of active slots leaving a free label. The sum of active slot sizes minus $4-m$ counts twice-blocked labels. All active slots come from different rows since they correspond to different selected labels. Enumerate their earlier subsets using (1) with $s-1$ equal to their number.

**Charges cancelling across groups.**

* For each type 2 or 3 row the spare gets extra at $(h,m,\text{spare status},\min(2,u))$. Subtract the same charge at the center group.
* Each nonmutual wing gets wing, indexed by $h,m$, its status, the center's status, the donor row's free count, its donor's status and whether the other donor is selected. Subtract this at the center group.
* For each mutual pair charge mut at the donor and negate it at the corresponding wing, indexed by role, free count and status in the label's own row. The label playing the donor in one group is exactly the wing in the opposite group.
* In the separate nine-cycle use both orientations. Charge cyc at the bridge $b$ in each orientation. Subtract the same charge on the center group of the first row of that orientation. The index is the five-bit mask of whether $a,b,c$ are selected and whether each of the two spares is blocked. The center group sees $a$ directly and knows the status of $b,c$ from the exterior deletions. The bridge sees $b$ directly and knows the status of $a,c$ in the same way. All spare contacts here are exterior to each of those stars.
* By the [unique donor result](../dtc/linked/mixed.md) a type 0 row contains at most one donor $w$. In such a row with a donor, charge only at $(m,\text{status of }w)$ at each of its three other labels, and subtract three times the same charge at $w$. Among the three other labels, if $d$ is the donor status, the status multiplicities are $(4-m,m-1,1)$ minus one at entry $d$. For each status $t$ charge each of these three labels the price self at $(m,d,t)$ times three times its status-$t$ indicator minus the corresponding multiplicity. These charges sum to zero.
* For an actual conflict triangle all three roots use the same star of three rows. A label in such a triangle cannot be a donor or touch a donor, because the other neighbor of that donor would be in the label's row. Thus only ordinary roots and spares occur. Report each row's surviving size and sorted list of residual degrees. Charge three times the price tri of the root row's report with the sorted triple of reports, minus the sum of these prices for all three rows. This cancels on the triangle.

**Charges cancelling on edges.** Omit all edges between the three nonspare labels of a type 3 row and their donors in both directions. For every other edge directed from $v$ in $A$ to $w$ in $B$ calculate for the first endpoint the code
$$
10(3m+\text{status})+2l+t.
$$
Here $l$ counts labels of $A$ surviving when the choices of $A,B$ are both dropped, all others fixed, and $t$ indicates whether $v$ is among them. Form the other code similarly for $w$. The antisymmetric difference of table entries on the two codes is charged, with a separate table for edges in a triangle. If both $t$ bits are zero the charge is zero. Computing from either end gives the same data, even for an endpoint absent in a residual star. All labels of a triangle have both conflicts used, so an incident triangle is visible from either end in the designated stars. Thus actual edges cancel. For a missing contact use a fictitious absent endpoint in another row, giving status and $t$ zero on that side. The code checks nonnegativity of such charges by the parity of the codes and antisymmetry. Such dummy edges have no triangle.

## 5. Contributions from deleting rows

For type 2 or 3 delete $A$ and pair the eight outside incidence ends in any way, adding those edges to the remaining graph. Drop loops, pairs involving dummies, repetitions and within-row edges. This respects the degree bound. For an assignment to the remaining rows let $S$ denote the active slots at $A$. Survival means no two distinct paired slots both belong to $S$. Retain only pairings for which no mask leaving $m=0$ survives. Average over the indicated exchanges of the two wings and their donors or over permutations of the three core labels and their donors, and over the spare contacts. Write $p(S)$ for the survival probability.

For a uniform full assignment,
$$
 \mathbb E\left[\frac{2p(S)}m-1\right]
 =\frac{2\mathbb E N(G')}{N(G)}-1 >0 .
$$
Indeed every surviving outside assignment has $m>0$ and hence is counted $m$ times before division. The inequality is minimality for the rewired graph $G'$ on $n-1$ rows. It still holds if both spare contacts are active and we record only one, since this only increases survival and leaves $m$ unchanged. Permutation averaging removes the choice of the representative spare slot and, for type 3, the identities of active donors.

For each retained pairing charge $12$ times the number of permutations times the expression in brackets, multiplied by the nonnegative coefficient rem for its role. Identical charge vectors are used just once. The functions deletion and fee compute these integers, since $m$ divides 12. These are charges of nonnegative expectation.

**Deleting both rows in the separate nine-cycle.** Use the five-bit mask from Section 4. The outside labels $a,b,c$ meet respectively the pairs $12,26,56$ in the physical numbering. The two spares each have two additional outside contacts. The number $F$ of admissible choices for $A,B$ is computed by cycle_size from these five bits and the three edges $04,05,14$.

Treat the contacts to the two spares as four slots. An outside label may represent one slot at each spare. Pair the ten incidence ends, disallowing pairs from a slot to itself and pairs between slots of opposite spares. Dropping within-row, dummy and duplicate edges again respects the degrees, even for a shared label. Average over reflection of the cycle and over the two permutations at each spare. Treat a blocked spare as if only one contact were active. This can only increase survival, and $F$ remains unchanged. The eight transformations give the average for either choice of active representative at each spare.

Retain only laws with zero such survival when $F=0$. Under a uniform full assignment the average of $4p/F-1$ is nonnegative by the same argument as for one row, using minimality on the $n-2$ remaining rows and the upper bound $p$ on survival. In cycle_vectors all charge vectors are scaled by twice the least common multiple of positive $F$ values. Charge a nonnegative multiple for each vector at the bridge in each orientation, rounding the resulting charge up. The verifier finds 14 distinct vectors.

## 6. Finite verification

Fix all exterior choices of a star. Delete labels blocked by the exterior and keep the induced conflicts among the survivors. Every designated root in the group survives. All $M$ legal fillings are equiprobable. The verifier enumerates their choices, free sets, and conditioning cells for (1). The groups below partition the original labels. Each sees the full state index of each of its roots and of those roots after the switches it counts.

**Centers of type 2.** Group the center with the two donors, and include their three rows. Use local order $0123$ with donors $4,8$ hitting $01,02$ respectively. For role 0 the remaining contacts between the donor rows can only form a matching of size at most two. Order the two donor rows by surviving size, exchanging the wings with them. Allow all surviving subsets of the wings and spare.

For role 1 put the mutual donor first. In this numbering the cycle is
$$
 1-4-0-8-2-b-6-c-5-1 .
$$
The other donor into the row of 4 is $c$. It is selected exactly when label 5 is absent. Label 2 survives exactly when $b$ is unselected, and 6 survives precisely when 2 and 5 both survive. The row of 8 has no further contacts with the first two. The spare of either of the first two rows may or may not survive. For role 2 put $8=a,9=b,10=c$ in the cycle just displayed. The other donors to the rows of 4 and 8 are 10 and 6 respectively. Only the three spares have uncertain survival. This explains both the masks and the parameters mates in check_centers.

**Bridge.** In the separate case take $b$ in its own group, together with rows $A,B$ in physical order from Section 1. The other surviving labels in its row have no contacts with $A,B$. Labels 1 and 2 survive together if $a$ is unselected, and 5 and 6 together if $c$ is unselected. Both spares can have either survival bit.

**Type 3 core.** Group the three nonspare labels and the three donors to the row in a star of four rows. The six roots use all their contacts. The spare has no contact to a donor row. On the remaining labels of the three donor rows allow every matching on each pair of rows, with total degree at most two. We can sort their sizes, permuting the core accordingly. Only the spare has uncertain survival in the first row.

**Remaining stars.** For every remaining label use its own row and its two distinct neighbor rows. Fill missing contacts with distinct rows with no contacts to the root row, possible since the row has at most eight incident edges and $n\ge13$. Take every nonempty residual size from one through four, and every survivor of the first row as the root. All conflicts have degree at most two. The generator triples constructs all colored paths up to reversal and all colored cycles up to rotation and reversal, with the row as color. Taking multisets gives all graphs up to relabeling within rows. The function allowed discards impossible donor patterns and links using Section 1. It is harmless to retain additional configurations.

* Ordinary roots in type 0 now have at most one contact to either other row and there is no visible donor into the first row.
* For a spare no donor row is in the star. Write $a$ for the number of surviving labels in its row before conditioning on the two neighbors. With no active donor the center survives along with the spare, and each other surviving wing can have at most one contact into the two neighboring rows. The contact count of surviving nonspares is therefore at most $a-2$. With one active donor $a$ is 1 or 2, and with at least two it is 1. For type 3 the pairs $(a,\min(2,u))$ are $(4,0),(2,1),(1,2)$. In type 2 each mutual wing has all contacts in a donor row, so the total visible nonspare contact count is at most $2-h$. These are the tests in spare.
* A remaining wing is nonmutual. Its donor is visible since both donor edges go to the first row. That donor's row has type 0 with no other contacts to the first row. The other donor is outside the star, and is selected exactly when the center was deleted. In that event at most two labels of the first row survive. In role 1 the other neighbor row contains the bridge, has type 0, and has no further contacts with the first row. The test permits the edge from the visible donor to the center whenever the center survives.

For an ordinary or bridge root of type 0 the checker considers the case of no donor in its row. If there is a donor, its recipient has no further contact with this row and is outside the star. Thus the donor was either deleted by the exterior, possible only when fewer than four labels survive, or is a surviving isolated vertex distinct from the root. Any two such vertices are interchangeable. This exhausts the cases for donor_charges.

The directed edge calculation takes two contacts in the same row if the root is a donor, as required. At a root with a missing neighbor it treats a deleted opposite endpoint as absent. The full free counts and both survivor counts for dropping the two rows still follow from the residual problem.

## 7. Result and arithmetic

For a group with $d$ roots the function accept checks
$$
 \text{sum of atom and switch terms minus charges}
 \ \ge\ M d\cdot 0.053350/4 .
$$
Divide by $M$, average over the exterior and sum over groups. The charges of Sections 4 and 5 cancel, are nonnegative in expectation, or combine with the past term at a loss of at most $10^{-8}$ per row. By (2),
$$
 \log N \ge n(\log 2+0.053340).
$$
Since $13\cdot0.053340>\log 2$, this contradicts minimality together with the counterexample inequality.

The common probability multiplier is $R=12\operatorname{lcm}_{0\le r\le 12}(13\binom{12}{r})$. The logarithm routine removes powers of two, then bounds $\log((1+t)/(1-t))$ for $0\le t\le1/3$. It sums twice the odd powers divided by their exponents through 37, rounding down in units of $10^{-20}$. Error per stored power is below $9/8$ units by geometric summation. The 19 summands lose less than $2\cdot19(1+9/8)$ units and the tail is at most $2/(39\cdot3^{39}(1-1/9))$, less than two such units. Thus adding 100 units gives a valid upper bound whenever the exponent multiplying $\log 2$ is negative. All final rounding for lower bounds is downwards.

Running `python3 check.py` checks 45,837 group inequalities. The counts are 141, 58 and 8 center groups, 146 bridge groups, 900 type 3 groups, 27,298 ordinary roots, 13,358 spares and 2,833 and 1,095 nonmutual wings in the two possible roles. The least row contribution including its net charges is at least $-2\cdot 10^{-12}$.
