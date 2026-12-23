module

public import DegreeTwo.Count11.Main
public import DegreeTwo.Count11.Struct
public import DegreeTwo.Count11.CheckSound
public import DegreeTwo.Count11.Tables

@[expose] public section

/-!
# The bound for eleven rows

`count_eleven`: a graph with eleven rows satisfying the structural restrictions `Restricted11`
(sparse links, the nine-cycle analysis, the restrictions on receiving rows and the count of rows
of type 0) has at least `4214` independent transversals, provided the bound `2 ^ (n + 1)` holds
for all graphs with ten rows (`qpfull/bivar/README.md`; the hypothesis `BoundAt 10` is used by
the one-row deletion terms only).
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Count Count11

variable {R : Type} [Fintype R] {G : Graph R}

/-- **Section 2, order 11.** -/
theorem count_eleven (h : Restricted11 G) (hcard : Fintype.card R = 11) (hb : BoundAt 10) :
    4214 ≤ count G := by
  obtain ⟨lay⟩ := h.restricted.layout
  have hg := Data.c11.good Data.c11_head Data.c11_levels
  obtain ⟨h0, h3⟩ := type_counts11 lay h
  have key : Data.c11.c.al.getD 0 0 ≤ Data.c11.c.be.getD (Data.c11.c.n - 1) 0 * (count G : ℤ) :=
    count_of_good11 lay h.receiving hg hcard hb h0 h3
  have hpos := Data.c11_bpos
  have hbd := Data.c11_bound
  have h1 : (((4214 : ℕ) : ℤ) - 1) * Data.c11.c.be.getD (Data.c11.c.n - 1) 0 <
      Data.c11.c.be.getD (Data.c11.c.n - 1) 0 * (count G : ℤ) := lt_of_lt_of_le hbd key
  have h2 : ((4214 : ℕ) : ℤ) - 1 < (count G : ℤ) := by
    by_contra hc
    have hc' : (count G : ℤ) ≤ ((4214 : ℕ) : ℤ) - 1 := not_lt.mp hc
    have := mul_le_mul_of_nonneg_left hc' (le_of_lt hpos)
    linarith [mul_comm (((4214 : ℕ) : ℤ) - 1) (Data.c11.c.be.getD (Data.c11.c.n - 1) 0)]
  omega

end DegreeTwo
