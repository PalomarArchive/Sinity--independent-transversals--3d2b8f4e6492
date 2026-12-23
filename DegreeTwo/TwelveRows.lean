module

public import DegreeTwo.Count.Assemble
public import DegreeTwo.Count12.Main
public import DegreeTwo.Count12.CheckSound
public import DegreeTwo.Count12.Tables

@[expose] public section

/-!
# The bound for twelve rows

`count_twelve`: a graph with twelve rows satisfying the structural restrictions `Restricted12`
(sparse links, the nine-cycle analysis, the restrictions on receiving rows, and "a row of type 0
sends at most one donor") has at least `9275` independent transversals, provided the sharp bound
holds for eleven rows (used by the one-row deletion terms). This is
`qpfull/bivar/twelve/README.md`. -/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Count Count12

variable {R : Type} [Fintype R] {G : Graph R}

/-- The structural restrictions that the counting argument for twelve rows uses. -/
structure Restricted12 (G : Graph R) : Prop where
  /-- sparse links -/
  sparse : Sparse G
  /-- the nine-cycle exception, all together or all separate -/
  nine : ∀ {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label} {u v w : Vertex R},
    NineAt G r s a0 a1 a2 b0 b1 b2 u v w →
    (a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) → (b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2) →
    NineTogether G r s a3 b3 u v w ∨ NineSeparate G r s a3 b3 u v w
  /-- the restrictions on receiving rows -/
  receiving : Receiving G
  /-- a row of type 0 sends at most one donor -/
  one_donor : ∀ {b r s : R} {x y : Vertex R}, qtype G b = 0 → x ∈ donors G r →
    y ∈ donors G s → x.1 = b → y.1 = b → x = y

theorem Reduced.restricted12 (h : Reduced G) : Restricted12 G :=
  ⟨h.sparse, h.nine, h.receiving, h.one_donor⟩

theorem Restricted12.restricted (h : Restricted12 G) : Restricted G := ⟨h.sparse, h.nine⟩

/-- **Section 2, order 12.** -/
theorem count_twelve (h : Restricted12 G) (hcard : Fintype.card R = 12) (hb : BoundAt 11) :
    9275 ≤ count G := by
  obtain ⟨lay⟩ := h.restricted.layout
  have hg := Data.c12.good Data.c12_opp Data.c12_head Data.c12_pairs Data.c12_blocks
  have key :
      Data.c12.base.al.getD 0 0 ≤ Data.c12.base.be.getD (Data.c12.base.n - 1) 0 * (count G : ℤ) :=
    count_of_good12 lay h.receiving (fun hb hx hy hxb hyb => h.one_donor hb hx hy hxb hyb) hg
      hcard hb
  have hpos := Data.c12_bpos
  have hbd := Data.c12_bound
  have h1 : (((9275 : ℕ) : ℤ) - 1) * Data.c12.base.be.getD (Data.c12.base.n - 1) 0 <
      Data.c12.base.be.getD (Data.c12.base.n - 1) 0 * (count G : ℤ) := lt_of_lt_of_le hbd key
  have h2 : ((9275 : ℕ) : ℤ) - 1 < (count G : ℤ) := by
    by_contra hc
    have hc' : (count G : ℤ) ≤ ((9275 : ℕ) : ℤ) - 1 := not_lt.mp hc
    have := mul_le_mul_of_nonneg_left hc' (le_of_lt hpos)
    linarith [mul_comm (((9275 : ℕ) : ℤ) - 1) (Data.c12.base.be.getD (Data.c12.base.n - 1) 0)]
  omega

end DegreeTwo
