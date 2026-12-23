module

public import DegreeTwo.Count12.CheckPair
public import DegreeTwo.Count12.CheckBlock

@[expose] public section

/-!
# Soundness of the kernel checks of order twelve

`Cert12.good`: the Boolean checks of a packed certificate give `Good12`.
-/

namespace DegreeTwo.Count12
open DegreeTwo.Cover (force forceL force_eq forceL_eq)
open DegreeTwo.Count

/-- **Soundness of the checks of order twelve.** `oppOK` is the check of the numbering of the
reports (`Consts.lean`). -/
theorem Cert12.good (c : Cert12) (hopp : oppOK = true) (hh : c.headOK = true)
    (hp : ∀ k, k + 2 ≤ c.base.n → c.pairLevel k = true)
    (hb : ∀ k, k < c.base.n → c.blockLevel k = true) : Good12 c.sc c.prm := by
  have hh' := hh
  simp only [Cert12.headOK, Bool.and_eq_true, decide_eq_true_eq] at hh'
  obtain ⟨⟨h2, hbase⟩, -⟩ := hh'
  simp only [Cert.headOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hbase
  obtain ⟨⟨-, hL⟩, hrel⟩ := hbase
  refine ⟨h2, hL, ?_, ?_, c.blockOK12 hb, c.dummyOK hb, c.signOK hb, c.delOK hh⟩
  · intro j hj
    have hj' : j + 1 < c.base.n := hj
    exact hrel j (by omega)
  · intro k hk
    exact c.pairOK12 hopp k hk (hp k hk)

end DegreeTwo.Count12
