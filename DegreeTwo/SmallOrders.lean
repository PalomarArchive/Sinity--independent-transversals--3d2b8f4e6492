module

public import DegreeTwo.Count.Tables
public import DegreeTwo.ElevenRows
public import DegreeTwo.TwelveRows

@[expose] public section

/-!
# The bound for 4 to 12 rows

`count_small`: a graph with `4 ≤ n ≤ 10` rows satisfying the structural restrictions
(`Count.Restricted`: sparse links and the nine-cycle analysis) has at least `smallBound n`
independent transversals. With `count_eleven` and
`count_twelve` this gives the bound for all `n ≤ 12` (`boundAt_small`) and reduces `MainBound` to
graphs with at least thirteen rows (`mainBound_of_large`).
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Count Count11

variable {R : Type} [Fintype R] {G : Graph R}

/-- The lower bounds after the reductions (table of Section 2). -/
def smallBound : ℕ → ℕ
  | 4 => 76
  | 5 => 124
  | 6 => 271
  | 7 => 573
  | 8 => 1136
  | 9 => 1948
  | 10 => 2197
  | 11 => 4214
  | 12 => 9275
  | _ => 0

/-- The bound of a checked certificate. -/
theorem count_ge_of_cert (c : Cert) (hh : c.headOK = true) (hl : ∀ k, k < c.n → c.levelOK k = true)
    (B : ℕ) (hpos : 0 < c.be.getD (c.n - 1) 0)
    (hb : ((B : ℤ) - 1) * c.be.getD (c.n - 1) 0 < c.al.getD 0 0)
    (h : Restricted G) (hcard : Fintype.card R = c.n) : B ≤ count G := by
  obtain ⟨lay⟩ := h.layout
  have hg := c.good hh hl
  have key := count_of_good lay hg hcard
  have key' : c.al.getD 0 0 ≤ c.be.getD (c.n - 1) 0 * (count G : ℤ) := key
  have h1 : ((B : ℤ) - 1) * c.be.getD (c.n - 1) 0 < c.be.getD (c.n - 1) 0 * (count G : ℤ) :=
    lt_of_lt_of_le hb key'
  have h2 : (B : ℤ) - 1 < (count G : ℤ) := by
    by_contra hc
    have hc' : (count G : ℤ) ≤ (B : ℤ) - 1 := not_lt.mp hc
    have := mul_le_mul_of_nonneg_left hc' (le_of_lt hpos)
    linarith [mul_comm ((B : ℤ) - 1) (c.be.getD (c.n - 1) 0)]
  omega

/-- **Section 2, orders 4 to 10.** A graph with `4 ≤ n ≤ 10` rows satisfying the structural
restrictions has at least `smallBound n` independent transversals. -/
theorem count_small (h : Restricted G) (h4 : 4 ≤ Fintype.card R) (h10 : Fintype.card R ≤ 10) :
    smallBound (Fintype.card R) ≤ count G := by
  have hc : Fintype.card R = 4 ∨ Fintype.card R = 5 ∨ Fintype.card R = 6 ∨ Fintype.card R = 7 ∨
      Fintype.card R = 8 ∨ Fintype.card R = 9 ∨ Fintype.card R = 10 := by omega
  rcases hc with e | e | e | e | e | e | e <;> rw [e]
  · exact count_ge_of_cert Data.c4 Data.c4_head Data.c4_levels 76 Data.c4_bpos Data.c4_bound h e
  · exact count_ge_of_cert Data.c5 Data.c5_head Data.c5_levels 124 Data.c5_bpos Data.c5_bound h e
  · exact count_ge_of_cert Data.c6 Data.c6_head Data.c6_levels 271 Data.c6_bpos Data.c6_bound h e
  · exact count_ge_of_cert Data.c7 Data.c7_head Data.c7_levels 573 Data.c7_bpos Data.c7_bound h e
  · exact count_ge_of_cert Data.c8 Data.c8_head Data.c8_levels 1136 Data.c8_bpos Data.c8_bound h e
  · exact count_ge_of_cert Data.c9 Data.c9_head Data.c9_levels 1948 Data.c9_bpos Data.c9_bound h e
  · exact count_ge_of_cert Data.c10 Data.c10_head Data.c10_levels 2197 Data.c10_bpos
      Data.c10_bound h e

/-! ## Consequences -/

/-- The bounds of the table are strictly larger than the proposed minimum `2 ^ (n + 1)`. -/
theorem smallBound_gt {n : ℕ} (h4 : 4 ≤ n) (h12 : n ≤ 12) : 2 ^ (n + 1) < smallBound n := by
  interval_cases n <;> decide

/-- **The table of Section 2**: a graph with `4 ≤ n ≤ 12` rows
satisfying the reductions of Section 1 has at least `smallBound n` independent transversals,
provided the bound `2 ^ (m + 1)` holds for all smaller orders `m` (only `m = 10` at eleven rows and
`m = 11` at twelve rows are used). -/
theorem count_table (h : Reduced G) (h12 : Fintype.card R ≤ 12)
    (hb : ∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) : smallBound (Fintype.card R) ≤ count G := by
  have h4 := h.sparse.rows_ge
  by_cases h10 : Fintype.card R ≤ 10
  · exact count_small h.restricted h4 h10
  · have hc : Fintype.card R = 11 ∨ Fintype.card R = 12 := by omega
    rcases hc with e | e
    · rw [e]
      exact count_eleven h.restricted11 e (hb 10 (by omega) (by omega))
    · rw [e]
      exact count_twelve h.restricted12 e (hb 11 (by omega) (by omega))

theorem bound_of_table (h : Reduced G) (h12 : Fintype.card R ≤ 12)
    (hb : ∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) : Bound G := by
  have h4 := h.sparse.rows_ge
  have h1 := count_table h h12 hb
  have h2 := smallBound_gt h4 h12
  unfold Bound
  omega

/-- A smallest counterexample with at least one row has at least thirteen rows. -/
theorem MinCex.thirteen (h : MinCex G) (r0 : R) : 13 ≤ Fintype.card R := by
  by_contra hc
  exact h.1 (bound_of_table (h.reduced r0) (by omega) h.2)

/-- The bound `2 ^ (n + 1)` for `1 ≤ n ≤ 12` rows. -/
theorem boundAt_small : ∀ n, 1 ≤ n → n ≤ 12 → BoundAt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 h12 R _ G hcard
    by_contra hG
    have hm : MinCex G := ⟨hG, fun m hm1 hlt => ih m (by omega) hm1 (by omega)⟩
    have hR : Nonempty R := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨r0⟩ := hR
    have := hm.thirteen r0
    omega

/-- `MainBound` follows once the bound is proved for graphs with at least thirteen rows that
satisfy the reductions of Section 1, assuming the bound for fewer rows. -/
theorem mainBound_of_large
    (h : ∀ (R : Type) [Fintype R] (G : Graph R),
      (∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) → Reduced G → 13 ≤ Fintype.card R → Bound G) :
    MainBound := by
  apply mainBound_of_reduced
  intro R _ G hmin hred
  by_cases h13 : 13 ≤ Fintype.card R
  · exact h R G hmin hred h13
  · exact bound_of_table hred (by omega) hmin

end DegreeTwo
