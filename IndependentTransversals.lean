module

public import Catalogue
public import Transversals
public import Transversals.Corollaries
public import Transversals.Elimination
public import Transversals.LoadMoment
public import Transversals.Switch
public import DegreeTwo
public import PinExample
public import RingExamples

@[expose] public section

/-!
# Independent transversals at twice the maximum degree

Root of the development and axiom report. The statements are restated, with
their definitions, in `Challenge.lean`.

* `Transversals`: the uniform count `(d/20)^n`, in total and in every
  component under single-row changes; the sharp count under a small local
  degree; independent halves; the coin inequality and binary elimination; the
  conditional moment bounds of the batch argument; simultaneous switches.
* `DegreeTwo`: at maximum degree two, at least `2 ^ (n + 1)` independent transversals for every
  `n ≥ 1`, with equality for `n ≥ 3` exactly for the rings. Finite checks run in the kernel.
* `RingExamples`: the ring for every `d`, rows of other sizes, and further examples.
* `PinExample`: three rows with no prescribed label extendable in `2^(n-1)`
  ways.
-/

-- Uniform and sharp counts in the catalogue's terms
#print axioms Transversals.uniform_count
#print axioms Transversals.component_count
#print axioms Transversals.full_exists
#print axioms Transversals.sparse_count
#print axioms Transversals.independent_half_count
#print axioms Transversals.Half.with_correction
-- Coins, elimination, batch estimates, switches
#print axioms Transversals.coins
#print axioms Transversals.Elimination.eliminate
#print axioms Transversals.Batch.control
#print axioms Transversals.Batch.avoidance_bound
#print axioms Transversals.Batch.exists_load_rate
#print axioms Transversals.Switch.product_bound
#print axioms Transversals.Switch.product_bound_half
#print axioms Transversals.Switch.exists_product_bound
-- Maximum degree two
#print axioms DegreeTwo.mainBound
#print axioms DegreeTwo.bound
#print axioms DegreeTwo.sharp_iff_ring
#print axioms DegreeTwo.catalogue
#print axioms DegreeTwo.degreeTwoBound
#print axioms DegreeTwo.listColouring_lower
#print axioms DegreeTwo.listColouring_gt
#print axioms DegreeTwo.ring_sharp
#print axioms DegreeTwo.Entropy.finiteChecks
#print axioms DegreeTwo.boundAt_small
#print axioms DegreeTwo.sharp_iff_ring_small
#print axioms DegreeTwo.Delete.deletion
#print axioms DegreeTwo.GroupedDeletion.deletion_grouped
#print axioms DegreeTwo.Cert.sound
#print axioms DegreeTwo.one_row_restriction
#print axioms DegreeTwo.link_cases
#print axioms DegreeTwo.donor_two_link
#print axioms DegreeTwo.nine_cycle_cases
#print axioms DegreeTwo.Entropy.chain_subsets
#print axioms DegreeTwo.Entropy.Scheme.bound
#print axioms DegreeTwo.Equality.ring_of_delete
#print axioms DegreeTwo.Equality.not_tight
#print axioms DegreeTwo.catalogue_of_mainBound
-- A prescribed label need not extend
#print axioms PinExample.counterexample
