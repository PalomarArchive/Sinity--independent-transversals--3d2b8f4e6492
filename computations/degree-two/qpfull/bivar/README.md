# The eleven-row case in degree two

Sinity

**Claim.** For eleven rows of four labels and maximum conflict degree two, there are at least $4096$ independent transversals.

Use the [proof through ten rows](../../graph-qpfull.md), including its notation, masks and blocks. If the claim fails, a counterexample has the minimum possible number of rows. Apply the same structural reductions and two additional results.

* By the [restrictions on receiving rows](../../nine/more/README.md), at most one row has type 3, and only type 0 rows can meet it. Between two receiving rows in different blocks there is at most one edge, which must meet at least one spare.
* Write $n_q$ for the number of rows of type $q$, counting the rows of two-row and three-row blocks as types 4 and 5 respectively. By the [donor restriction](../../dtc/linked/README.md), $n_0-2n_2-n_4\ge0$. Indeed every type 2 row needs two outside donors from distinct type 0 rows and every type 4 row needs one. Their donor rows are all distinct. Type 5 needs none.

We give three additions to the scores $H_i$ from the proof through ten rows. Each preserves nonnegativity of the total over all legal partial assignments and all their vacant rows. Put $n=11$ and let $j$ denote the size of the current assignment.

## Counting hits

For a vacant row $i$ let $h_i$ be its number of hits, counting each active slot with its size. Add $e_i(2j-h_i)$ to $H_i$, with $e_i\ge0$ depending on $j$, type and mask. To verify the modified score in the directed pair calculation, add $e_i(4-b)$ to the payment from $i$ to each row outside its block. Here $b$ is the number of free labels of that outside row, ignoring its own choice. This number is unchanged when it is filled, so the existing report supplies it in both cases. Use $e_i$ at the actual size and mask of each term.

The $j$ chosen labels send at most $2j$ hits in all. Each of the $4-b$ blocked labels in the opposite row receives at least one hit. Thus these extra payments from $i$ sum to at most the addition to $H_i$. Pair sums still use a correction $\delta_j$ on each vacant base, chosen as in the earlier proof. In matching reports the checker records whether each side belongs to a receiving row and, for single edges, whether it uses a spare. It omits only the combinations excluded by the first structural result.

## Counting row types

Set $a(0)=1$, $a(2)=-2$, $a(4)=-1$, $a(3)=a(5)=0$, and $b(q)=1-n\,\mathbf 1_{q=3}$. For nonnegative integers $u_j,v_j$ set $L_j(q)=u_j a(q)+v_j b(q)$. Add
$$
 L_j(q)+f_i L_{j+1}(q)
$$
to the score of a vacant row $i$ of type $q$, where $f_i$ is its free count. The first terms charge vacant rows. By extending each assignment at $i$ in all legal ways, the second terms charge occupied rows, once each. At any assignment the total charge over all rows is nonnegative by the two structural counts.

## Deleting a row

For a row of a given type pair its eight external incidences into four pairs of distinct slots, using each slot as many times as its size. Here all slots of the row are included, even those pointing into the same block. Delete the row and join the outside labels of each pair. Drop dummy edges, edges within a row and duplicate edges. This preserves the maximum degree bound. An outside transversal survives exactly when no pair has both slots active. The ten-row result gives at least $2^n$ surviving transversals for every pairing.

For each listed pairing average the survival indicator over the slot permutations of the row's underlying type (type 2 for both block types). Each image is a valid pairing because permutations preserve slot sizes. Write $p(S)$ for the average at mask $S$. With a nonnegative integer coefficient $c$, add $-2^n c$ at the empty assignment, and $\lceil c p(S)\rceil$ at size $n-1$, to the row's score. The total is nonnegative by the deletion bound.

## Exact calculation

Run `python3 check.py` in this directory. The [checker](check.py) uses the standard library and the definitions and block enumeration in [the earlier checker](../check.py). In [certificate.txt](certificate.txt) the first integer is $D$, followed by $n+1$ pairs $u_j,v_j$. Lines beginning with $-1$ list the type, coefficient and four slot pairs for deletion. Remaining lines give $j$, type, mask, vacant and occupied bases, $e_i$, and rates in external slot order.

Apply the earlier descending block recurrence with the new scores and no restriction on the number of type 0 rows beyond the two count inequalities. All rounding is integral. The checker obtains $\lceil A_0/D\rceil=4214$. Hence every graph obeying these reductions has at least $4214$ transversals, contradicting the assumed counterexample.
