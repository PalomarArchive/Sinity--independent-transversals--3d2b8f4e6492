module

public import DegreeTwo.Nine.Together
public import DegreeTwo.Nine.Mid
public import DegreeTwo.Nine.Side
public import DegreeTwo.Nine.ZRow

@[expose] public section

/-!
# The nine-cycle exception in degree two

The Proposition of `nine/README.md` for a smallest counterexample, with its case coverage:
`nine_cycle_cases`. The predicates are in `DegreeTwo.Nine.Statement`; the five kernel searches
(`extABC`, `extAC`, `extB`, `extA`, `extZ`) and the thirteen certificates with forbidden pairs are
in `DegreeTwo.Nine.Tables`.
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover DegreeTwo.Nine

variable {R : Type} [Fintype R]

/-- The Proposition with canonical labels. -/
theorem nine_canon {G : Graph R} (hmin : Crit G) {r s : R} {u v w : Vertex R}
    (h : NineAt G r s 0 1 2 0 1 2 u v w) :
    NineTogether G r s 3 3 u v w ∨ NineSeparate G r s 3 3 u v w := by
  by_cases huv : u.1 = v.1
  · exact Or.inl (together hmin h huv (c_with_ab hmin h huv).symm)
  have hvw : v.1 ≠ w.1 := fun e => huv (a_with_bc hmin h e)
  by_cases huw : u.1 = w.1
  · exact (ac_contra hmin h huw huv).elim
  have hA := sideRow hmin h huv huw
  have hB := midRow hmin h huv hvw
  have hC := SideRow.comm (sideRow hmin (canon_swap h) (Ne.symm hvw) (Ne.symm huw))
  refine Or.inr ⟨⟨huv, hvw, huw⟩, hA, hB, hC, ?_, ?_⟩
  · intro z hz3 hz7
    obtain ⟨hout, hdon, honly, hsingle⟩ := zRow hmin h hA.only hB.only hC.only hz3 hz7
    refine ⟨hout, hdon, honly, fun huniq => ?_⟩
    obtain ⟨hfull, hzu, hzw⟩ := hsingle huniq
    exact ⟨hfull, hzu, mid_single hmin h huv hvw hz3 hz7 huniq, hzw⟩
  · intro z z' h1 h2 h3 h4 hne
    exact common_apart hmin h h1 h2 h3 h4 hne

/-- **The nine-cycle exception** (Proposition of `nine/README.md`). Let `G` be a smallest
counterexample and let the rows `r`, `s` carry the nine-cycle configuration
`NineAt G r s a0 a1 a2 b0 b1 b2 u v w`; let `a3`, `b3` be the labels of `r`, `s` off the cycle
(`3` and `7` in the note; `u, v, w` are `a, b, c`). Then one of the two descriptions holds:
all together (`NineTogether`) or all separate (`NineSeparate`). -/
theorem nine_cycle_cases {G : Graph R} (hmin : Crit G) {r s : R}
    {a0 a1 a2 a3 b0 b1 b2 b3 : Label} {u v w : Vertex R}
    (h : NineAt G r s a0 a1 a2 b0 b1 b2 u v w)
    (ha3 : a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) (hb3 : b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2) :
    NineTogether G r s a3 b3 u v w ∨ NineSeparate G r s a3 b3 u v w :=
  nine_of_canon (fun _ _ _ _ _ _ hm hc => nine_canon hm hc) hmin h ha3 hb3

end DegreeTwo
