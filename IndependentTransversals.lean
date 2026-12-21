module

public import Catalogue
public import Transversals
public import Transversals.Corollaries
public import Transversals.Elimination
public import Transversals.LoadMoment
public import Transversals.Switch
public import DegreeTwo
public import DegreeTwo.Cert.All
public import PinExample

@[expose] public section

/-!
# Independent transversals at twice the maximum degree

Root of the development and axiom report. The statements are restated, with
their definitions, in `Challenge.lean`.

* `Transversals`: the uniform count `(d/20)^n`, in total and in every
  component under single-row changes; the sharp count under a small local
  degree; independent halves; the coin inequality and binary elimination; the
  conditional moment bounds of the batch argument; simultaneous switches.
* `DegreeTwo`: the parts of the computer-assisted degree-two theorem that are
  kernel-checked. The full degree-two theorem is **not** proved here.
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
-- Degree two: verified components only
#print axioms DegreeTwo.bound_small
#print axioms DegreeTwo.ring_sharp
#print axioms DegreeTwo.Delete.deletion
#print axioms DegreeTwo.Cert.sound
#print axioms DegreeTwo.Cert.bound_of_cert
#print axioms DegreeTwo.Cert.listed_ok
#print axioms DegreeTwo.Cert.listed_length
#print axioms DegreeTwo.Cert.listed_reduction
#print axioms DegreeTwo.OneRow.all_pairings
#print axioms DegreeTwo.one_row_restriction
#print axioms DegreeTwo.minimal_counterexample
#print axioms DegreeTwo.mainBound_of_restricted
#print axioms DegreeTwo.catalogue_of_mainBound
-- A prescribed label need not extend
#print axioms PinExample.counterexample
