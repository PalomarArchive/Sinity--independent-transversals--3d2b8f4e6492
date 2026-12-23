# Three rows, in Lean

Lean 4 proof of the case *n* = 3 of Theorem 1.2 in the paper *Independent transversals under a union condition* ([PDF](../paper/union-transversals.pdf)). This is a Lake project of its own, separate from the project in the main folder. It uses Lean and Mathlib 4.37.1.

There are three rows of labels and conflicts between labels of different rows. The *union condition* says that for every two labels *x*, *y* in conflict, the labels in conflict with *x* or with *y* have total weight at most 1 (or that there are at most *r* of them, if every row has *r* labels).

## Statements

[`Check.lean`](Check.lean) contains the statements, written with Mathlib definitions only, and prints the axioms they use.

| Lean name | In the paper |
|---|---|
| `three_rows` | Theorem 1.2 for *n* = 3: at least 2*r*³/9 independent transversals. |
| `three_weighted_rows` | The weighted form, proved in Section 3.1: independent choices have no conflict with probability at least 2/9. Labels of weight 0 are allowed. |
| `three_weighted_rows_equality` | "Equality" in Section 3.1: if the probability is 2/9, every label of positive weight has conflicts of weight 1/3 in each other row, and conflict is transitive between labels of positive weight in different rows. |

The third theorem does not mention the three classes of Theorem 1.2. They follow in one step, which is written here and not in Lean. Leave out the labels of weight 0. Let *u* and *u′* be labels of one row, both in conflict with *v*, and let R be the third row. By transitivity, N(*u*) ∩ R and N(*u′*) ∩ R lie in N(*v*) ∩ R. All three sets have weight 1/3, so they are equal. The same holds with R and the row of *v* exchanged. So two labels of a row with one common conflict have the same conflicts, and the labels fall into three classes of weight 1/3 in every row. With weights 1/*r* this gives the case of equality for *r* labels in each row.

The proof follows Section 3.1: `sum_no_conflict` is the counting of pairs and triples in Step 1, `bracket` and `label_bound` are Step 2, and `sq_sub_le` is Step 3.

## Checking it

    lake exe cache get
    lake build

The build ends with the axiom report of `Check.lean`. Each of the three theorems uses only `propext`, `Classical.choice` and `Quot.sound`. Warnings that the files import Mathlib without the module system have no effect on the proof.

The proof is checked by Lean's own kernel. Independent checkers have not been run on it. It was written by an AI agent, and no person has reviewed it.
