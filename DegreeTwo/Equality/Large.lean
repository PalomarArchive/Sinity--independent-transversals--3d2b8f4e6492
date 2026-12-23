module

public import DegreeTwo.Equality.Main
public import DegreeTwo.Entropy.Statement

@[expose] public section

/-!
# Equality only for rings, for every number of rows

`sharp_iff_ring_of_large`: given `Entropy.LargeStrict`, the minimum `2 ^ (n + 1)` is attained
exactly by the rings, for every `n ≥ 3`. (The bound itself is
`Entropy.mainBound_of_largeStrict`.) -/

noncomputable section
open Classical
namespace DegreeTwo
open Equality

variable {R : Type} [Fintype R]

theorem strictAt_of_large (H : Entropy.LargeStrict) (n : ℕ) (hn : 13 ≤ n) : StrictAt n := by
  intro R _ G hcard hb hr
  subst hcard
  exact H R G hn hb hr

/-- **Equality for every `n ≥ 3`, given `Entropy.LargeStrict`.** -/
theorem sharp_iff_ring_of_large (H : Entropy.LargeStrict) (G : Graph R) (h3 : 3 ≤ Fintype.card R) :
    Sharp G ↔ Ring G :=
  ⟨fun hs => ((all_of_strict (N := Fintype.card R) (fun m h1 _ => strictAt_of_large H m h1) _
    (by omega) le_rfl).2 R G rfl hs).2 h3, ring_sharp h3⟩

end DegreeTwo
