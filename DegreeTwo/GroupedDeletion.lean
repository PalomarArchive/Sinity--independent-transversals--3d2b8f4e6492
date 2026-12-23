module

public import DegreeTwo.GroupedDeletion.Count

@[expose] public section

/-!
# Donors from rows of type 0: the grouped reductions of `dtc/linked`

* `DegreeTwo.GroupedDeletion.deletion_grouped`: the deletion inequality from its sums over
  groups of outside choices.
* `DegreeTwo.GroupedDeletion.gsound`, `bound_of_group`: soundness of the grouped checker.
* `DegreeTwo.two_type2`: a row of type 0 does not send donors to two rows of type 2
  (`dtc/linked/README.md`), given the clause `NineTogetherHyp` of the nine-cycle proposition.
* `DegreeTwo.q0_one_donor`, `q0_rows`: a row of type 0 sends at most one donor, and the count
  of rows of type 0 (`dtc/linked/mixed.md`), given `NineTogetherHyp`, `NineSeparateHyp`, `OneQ3`,
  `Q3Nbrs`.
-/
