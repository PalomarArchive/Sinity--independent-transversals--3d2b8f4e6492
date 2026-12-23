module

public import DegreeTwo.Entropy.CoverBits
public import DegreeTwo.Entropy.AtomsCell
public import DegreeTwo.Entropy.Restore

@[expose] public section

/-!
# The residual star of a graph at a fixed outside choice

`Realizes G D x S row lab`: at the outside choice `x : Choice ↥(Dᶜ)`, the star `S` is the graph `G`
on the rows `D`, in the coordinates `row`, `lab`.

* `sum_legal_le_of_fiber`: the inequalities of `Layout.Finite` follow from those on each nonempty
  fiber over an outside choice.
* `Realizes.of_sameBy`: a realization passes to a star relabelled by `relabSwap`.
* `Realizes.fills_spec`, `sum_fiber_eq_sumF`: the legal completions on `D` are the fillings
  `S.fills`.
* For each filling, `st`, `idx`, `survive`, `ecode`, `options`, `switch` and `freeAfter` have the
  values that the graph gives.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete
open DegreeTwo.Cover (force force_eq)

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## Fiber reduction -/

/-- The legal completions on `D` for a fixed outside choice `x`. -/
def fiber (G : Graph R) (D : Finset R) (x : Choice ↥(Dᶜ)) : Finset (Choice ↥D) :=
  univ.filter fun y => Legal G (glue D x y)

theorem mem_fiber {D : Finset R} {x : Choice ↥(Dᶜ)} {y : Choice ↥D} :
    y ∈ fiber G D x ↔ Legal G (glue D x y) := by simp [fiber]

theorem outLegal_of_mem_fiber {D : Finset R} {x : Choice ↥(Dᶜ)} {y : Choice ↥D}
    (hy : y ∈ fiber G D x) : OutLegal G D x := by
  intro i j e
  have hl := (mem_fiber.mp hy) i.1 j.1
  have hi : i.1 ∉ D := mem_compl.mp i.2
  have hj : j.1 ∉ D := mem_compl.mp j.2
  rw [glue, dite_eq_right hi, glue, dite_eq_right hj] at hl
  exact hl e

theorem card_legal_eq_sum_fiber (G : Graph R) (D : Finset R) :
    ((legal G).card : ℤ) = ∑ x : Choice ↥(Dᶜ), ((fiber G D x).card : ℤ) := by
  have h := sum_legal_eq (G := G) D (fun _ => (1 : ℤ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact h

theorem sum_legal_le_of_fiber {D : Finset R} {d : ℕ} {f : Choice R → ℤ}
    (h : ∀ x : Choice ↥(Dᶜ), (fiber G D x).Nonempty →
      GROUP * RR * ((d * (fiber G D x).card : ℕ) : ℤ) ≤ 4 * ∑ y ∈ fiber G D x, f (glue D x y)) :
    GROUP * RR * ((d * (legal G).card : ℕ) : ℤ) ≤ 4 * ∑ x ∈ legal G, f x := by
  rw [sum_legal_eq (G := G) D f, mul_sum]
  have hc : ((d * (legal G).card : ℕ) : ℤ) = ∑ x : Choice ↥(Dᶜ),
      ((d * (fiber G D x).card : ℕ) : ℤ) := by
    push_cast
    rw [card_legal_eq_sum_fiber G D, mul_sum]
  rw [hc, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hne : (fiber G D x).Nonempty
  · exact h x hne
  · rw [not_nonempty_iff_eq_empty] at hne
    change _ ≤ 4 * ∑ y ∈ fiber G D x, f (glue D x y)
    simp [hne]

/-! ## Residual star realization -/

/-- With `x` fixed outside `D`, `S` is the residual star of `G` in coordinates `(row, lab)`. -/
structure Realizes (G : Graph R) (D : Finset R) (x : Choice ↥(Dᶜ)) (S : Star)
    (row : ℕ → R) (lab : ℕ → Equiv.Perm Label) : Prop where
  n_le : S.n ≤ 4
  P_lt : S.P < 2 ^ 16
  G_wf : ∀ u < 16, ∀ w < 16, tb (S.nb u) w = true → tb S.P u = true ∧
    tb S.P w = true ∧ u / 4 ≠ w / 4
  row_inj : ∀ i < S.n, ∀ j < S.n, row i = row j → i = j
  row_mem : ∀ i < S.n, row i ∈ D
  card_D : D.card = S.n
  P_hi : ∀ i, S.n ≤ i → i < 4 → nib S.P i = 0
  alive : ∀ i < S.n, ∀ a : Label,
    tb S.P (4 * i + a.val) = true ↔ ∀ r : ↥(Dᶜ), ¬ G.adj (row i, lab i a) (r.1, x r)
  adj : ∀ i < S.n, ∀ j < S.n, ∀ a b : Label,
    tb S.P (4 * i + a.val) = true → tb S.P (4 * j + b.val) = true →
    (tb (S.nb (4 * i + a.val)) (4 * j + b.val) = true ↔ G.adj (row i, lab i a) (row j, lab j b))

namespace Realizes

variable {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R} {lab : ℕ → Equiv.Perm Label}

theorem tb_P_hi (h : Realizes G D x S row lab) {u : ℕ} (hu : u < 16) (hge : S.n ≤ u / 4) :
    tb S.P u = false := by
  have h1 := h.P_hi (u / 4) hge (by omega)
  have h2 := tb_nib (m := S.P) (i := u / 4) (a := u % 4) (by omega)
  rw [h1, tb_zero, show 4 * (u / 4) + u % 4 = u by omega] at h2
  exact h2.symm

theorem tb_P_div_lt (h : Realizes G D x S row lab) {u : ℕ} (hu : tb S.P u = true) :
    u / 4 < S.n := by
  have h16 := tb_lt_pow h.P_lt hu
  by_contra hc
  have := h.tb_P_hi h16 (Nat.le_of_not_lt hc)
  rw [hu] at this
  exact Bool.noConfusion this

theorem nb_symm (h : Realizes G D x S row lab) {u w : ℕ} (hu : u < 16) (hw : w < 16) :
    tb (S.nb u) w = tb (S.nb w) u := by
  have dir : ∀ u w, u < 16 → w < 16 → tb (S.nb u) w = true → tb (S.nb w) u = true := by
    intro u w hu hw h1
    obtain ⟨hPu, hPw, _⟩ := h.G_wf u hu w hw h1
    have hui := h.tb_P_div_lt hPu
    have hwi := h.tb_P_div_lt hPw
    have eu : 4 * (u / 4) + u % 4 = u := by omega
    have ew : 4 * (w / 4) + w % 4 = w := by omega
    rw [← eu] at h1 hPu ⊢
    rw [← ew] at h1 hPw ⊢
    exact (h.adj (w / 4) hwi (u / 4) hui ⟨w % 4, by omega⟩ ⟨u % 4, by omega⟩ hPw hPu).mpr
      (G.symm ((h.adj (u / 4) hui (w / 4) hwi ⟨u % 4, by omega⟩ ⟨w % 4, by omega⟩ hPu hPw).mp h1))
  cases h1 : tb (S.nb u) w
  · cases h2 : tb (S.nb w) u
    · rfl
    · exact absurd (dir w u hw hu h2) (by simp [h1])
  · exact (dir u w hu hw h1).symm

theorem image_row (h : Realizes G D x S row lab) : (Finset.range S.n).image row = D := by
  apply eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact h.row_mem i (mem_range.mp hi)
  · rw [card_image_of_injOn (fun i hi j hj e =>
      h.row_inj i (mem_range.mp hi) j (mem_range.mp hj) e),
      card_range, h.card_D]

theorem row_surj (h : Realizes G D x S row lab) {r : R} (hr : r ∈ D) : ∃ i < S.n, row i = r := by
  rw [← h.image_row] at hr
  obtain ⟨i, hi, e⟩ := mem_image.mp hr
  exact ⟨i, mem_range.mp hi, e⟩

theorem alive_iff_freeOn (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) (a : Label)
    (y : Choice ↥D) :
    tb S.P (4 * i + a.val) = true ↔ lab i a ∈ freeOn G Dᶜ (glue D x y) (row i) := by
  rw [h.alive i hi a, mem_freeOn]
  constructor
  · intro h1 r hr
    have hnr : r ∉ D := mem_compl.mp hr
    rw [glue, dite_eq_right hnr]
    exact h1 ⟨r, hr⟩
  · intro h1 ⟨r, hr⟩
    have h2 := h1 r hr
    rw [glue, dite_eq_right (mem_compl.mp hr)] at h2
    exact h2

/-! ## Relabelling a 3-row realization along `sameBy (relabSwap sw p q r)` -/

theorem of_sameBy (h : Realizes G D x S row lab) (hn : S.n = 3)
    {T : Star} (hTn : T.n = 3) (hTP : T.P < 2 ^ 16)
    (hTG : ∀ u < 16, ∀ w < 16, tb (T.nb u) w = true → tb T.P u = true ∧ tb T.P w = true ∧
      u / 4 ≠ w / 4)
    (hThi : nib T.P 3 = 0)
    {sw : Bool} {p q r : ℕ} (hp : p < 24) (hq : q < 24) (hr : r < 24)
    (hsame : sameBy (relabSwap sw p q r) S T = true) :
    let row' : ℕ → R := fun i =>
      if i = 0 then row 0 else if i = 1 then (if sw then row 2 else row 1)
          else (if sw then row 1 else row 2)
    let lab' : ℕ → Equiv.Perm Label := fun i =>
      if i = 0 then (permEquiv p hp).symm.trans (lab 0)
      else if i =
        1 then (if sw then (permEquiv r hr).symm.trans (lab 2)
        else (permEquiv q hq).symm.trans (lab 1))
      else (if sw then (permEquiv q hq).symm.trans (lab 1) else (permEquiv r hr).symm.trans (lab 2))
    Realizes G D x T row' lab' ∧
    ∀ u < 12,
      (row' (relabSwap sw p q r u / 4),
        lab' (relabSwap sw p q r u / 4) ⟨relabSwap sw p q r u % 4, by omega⟩) =
        (row (u / 4), lab (u / 4) ⟨u % 4, by omega⟩) := by
  intro row' lab'
  set f := relabSwap sw p q r with hf
  have hmap : ∀ u < 12,
      (row' (f u / 4), lab' (f u / 4) ⟨f u % 4, by omega⟩) =
        (row (u / 4), lab (u / 4) ⟨u % 4, by omega⟩) := by
    intro u hu
    have hdiv : u / 4 = 0 ∨ u / 4 = 1 ∨ u / 4 = 2 := by omega
    rcases hdiv with hd | hd | hd
    · have hfu : f u = perm4 p u := by simp [f, relabSwap, hd]
      have hlt : perm4 p u < 4 := perm4_lt hp (by omega)
      have hd' : f u / 4 = 0 := by omega
      have hm' : f u % 4 = perm4 p u := by omega
      rw [hd', hd]
      refine Prod.ext (by simp [row']) ?_
      simp only [lab', ↓reduceIte, Equiv.trans_apply]
      congr 1
      apply (permEquiv p hp).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [permEquiv_val, hm']
      congr 1; omega
    · have hfu : f u = (cond sw 8 4) + perm4 q (u - 4) := by simp [f, relabSwap, hd]
      have hlt : perm4 q (u - 4) < 4 := perm4_lt hq (by omega)
      cases sw
      · simp only [Bool.cond_false] at hfu
        have hd' : f u / 4 = 1 := by omega
        have hm' : f u % 4 = perm4 q (u - 4) := by omega
        rw [hd', hd]
        refine Prod.ext (by simp [row']) ?_
        simp only [lab', one_ne_zero, ↓reduceIte, Bool.false_eq_true, Equiv.trans_apply]
        congr 1
        apply (permEquiv q hq).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [permEquiv_val, hm']
        congr 1; omega
      · simp only [Bool.cond_true] at hfu
        have hd' : f u / 4 = 2 := by omega
        have hm' : f u % 4 = perm4 q (u - 4) := by omega
        rw [hd', hd]
        refine Prod.ext (by simp [row']) ?_
        simp only [lab', OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Equiv.trans_apply]
        congr 1
        apply (permEquiv q hq).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [permEquiv_val, hm']
        congr 1; omega
    · have hfu : f u = (cond sw 4 8) + perm4 r (u - 8) := by simp [f, relabSwap, hd]
      have hlt : perm4 r (u - 8) < 4 := perm4_lt hr (by omega)
      cases sw
      · simp only [Bool.cond_false] at hfu
        have hd' : f u / 4 = 2 := by omega
        have hm' : f u % 4 = perm4 r (u - 8) := by omega
        rw [hd', hd]
        refine Prod.ext (by simp [row']) ?_
        simp only [lab', OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Bool.false_eq_true,
          Equiv.trans_apply]
        congr 1
        apply (permEquiv r hr).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [permEquiv_val, hm']
        congr 1; omega
      · simp only [Bool.cond_true] at hfu
        have hd' : f u / 4 = 1 := by omega
        have hm' : f u % 4 = perm4 r (u - 8) := by omega
        rw [hd', hd]
        refine Prod.ext (by simp [row']) ?_
        simp only [lab', one_ne_zero, ↓reduceIte, Equiv.trans_apply]
        congr 1
        apply (permEquiv r hr).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [permEquiv_val, hm']
        congr 1; omega
  -- `f` is bijective on `{0..11}`
  have hsurj : ∀ v < 12, ∃ u < 12, f u = v := by
    intro v hv
    have hdiv : v / 4 = 0 ∨ v / 4 = 1 ∨ v / 4 = 2 := by omega
    rcases hdiv with hd | hd | hd
    · let a := (permEquiv p hp).symm ⟨v % 4, by omega⟩
      refine ⟨a.val, by omega, ?_⟩
      have ha4 : a.val / 4 = 0 := by omega
      simp only [f, relabSwap, ha4]
      have := congrArg Fin.val ((permEquiv p hp).apply_symm_apply ⟨v % 4, by omega⟩)
      simp only [permEquiv_val] at this
      rw [this]; omega
    · cases sw
      · let a := (permEquiv q hq).symm ⟨v % 4, by omega⟩
        refine ⟨4 + a.val, by omega, ?_⟩
        have ha4 : (4 + a.val) / 4 = 1 := by omega
        simp only [f, relabSwap, ha4, Bool.cond_false, Nat.add_sub_cancel_left]
        have := congrArg Fin.val ((permEquiv q hq).apply_symm_apply ⟨v % 4, by omega⟩)
        simp only [permEquiv_val] at this
        rw [this]; omega
      · let a := (permEquiv r hr).symm ⟨v % 4, by omega⟩
        refine ⟨8 + a.val, by omega, ?_⟩
        have ha4 : (8 + a.val) / 4 = 2 := by omega
        simp only [f, relabSwap, ha4, Bool.cond_true, Nat.add_sub_cancel_left]
        have := congrArg Fin.val ((permEquiv r hr).apply_symm_apply ⟨v % 4, by omega⟩)
        simp only [permEquiv_val] at this
        rw [this]; omega
    · cases sw
      · let a := (permEquiv r hr).symm ⟨v % 4, by omega⟩
        refine ⟨8 + a.val, by omega, ?_⟩
        have ha4 : (8 + a.val) / 4 = 2 := by omega
        simp only [f, relabSwap, ha4, Bool.cond_false, Nat.add_sub_cancel_left]
        have := congrArg Fin.val ((permEquiv r hr).apply_symm_apply ⟨v % 4, by omega⟩)
        simp only [permEquiv_val] at this
        rw [this]; omega
      · let a := (permEquiv q hq).symm ⟨v % 4, by omega⟩
        refine ⟨4 + a.val, by omega, ?_⟩
        have ha4 : (4 + a.val) / 4 = 1 := by omega
        simp only [f, relabSwap, ha4, Bool.cond_true, Nat.add_sub_cancel_left]
        have := congrArg Fin.val ((permEquiv q hq).apply_symm_apply ⟨v % 4, by omega⟩)
        simp only [permEquiv_val] at this
        rw [this]; omega
  -- Extract `sameBy` properties
  unfold sameBy at hsame
  rw [all12_iff] at hsame
  have hP_eq : ∀ u < 12, tb S.P u = tb T.P (f u) := by
    intro u hu
    have h1 := hsame u hu
    simp only [force_eq, Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1
  have hnb_eq : ∀ u < 12, ∀ w < 12, tb (S.nb u) w = tb (T.nb (f u)) (f w) := by
    intro u hu w hw
    have h1 := hsame u hu
    simp only [force_eq, Bool.and_eq_true, beq_iff_eq] at h1
    have h2 := h1.2
    cases h0 : (Nat.beq (S.nb u) 0 && Nat.beq (T.nb (f u)) 0)
    · simp only [h0, Bool.cond_false, all12_iff, beq_iff_eq] at h2
      exact h2 w hw
    · rw [Bool.and_eq_true, beq_eq_op, beq_eq_op, beq_iff_eq, beq_iff_eq] at h0
      rw [h0.1, h0.2, tb_zero, tb_zero]
  refine ⟨?_, hmap⟩
  refine
    { n_le := by omega
      P_lt := hTP
      G_wf := hTG
      row_inj := ?_
      row_mem := ?_
      card_D := by rw [h.card_D, hn, hTn]
      P_hi := fun i hi1 hi2 => by
        have : i = 3 := by omega
        subst this
        exact hThi
      alive := ?_
      adj := ?_ }
  · intro i hi j hj e
    have h1 := h.row_inj 0 (by omega) 1 (by omega)
    have h2 := h.row_inj 0 (by omega) 2 (by omega)
    have h3 := h.row_inj 1 (by omega) 2 (by omega)
    rw [hTn] at hi hj
    interval_cases i <;> interval_cases j <;> cases sw <;> simp_all [row']
  · intro i hi
    rw [hTn] at hi
    interval_cases i <;> cases sw <;> simp [row', h.row_mem 0 (by omega), h.row_mem 1 (by omega),
      h.row_mem 2 (by omega)]
  · intro i hi a
    have hv : 4 * i + a.val < 12 := by omega
    obtain ⟨u, hu, hfu⟩ := hsurj (4 * i + a.val) hv
    have hm := hmap u hu
    simp only [hfu] at hm
    have hd : (4 * i + a.val) / 4 = i := by omega
    have hmd : (4 * i + a.val) % 4 = a.val := by omega
    simp only [hd] at hm
    have hae : (⟨(4 * i + a.val) % 4, by omega⟩ : Label) = a := Fin.ext hmd
    rw [hae] at hm
    rw [← hfu, ← hP_eq u hu]
    have eu : u = 4 * (u / 4) + u % 4 := by omega
    conv_lhs => rw [eu]
    rw [h.alive (u / 4) (by omega) ⟨u % 4, by omega⟩, ← hm]
  · intro i hi j hj a b hPa hPb
    obtain ⟨u, hu, hfu⟩ := hsurj (4 * i + a.val) (by omega)
    obtain ⟨w, hw, hfw⟩ := hsurj (4 * j + b.val) (by omega)
    have hmu := hmap u hu
    have hmw := hmap w hw
    simp only [hfu] at hmu; simp only [hfw] at hmw
    have hdu : (4 * i + a.val) / 4 = i := by omega
    have hdw : (4 * j + b.val) / 4 = j := by omega
    have hau : (⟨(4 * i + a.val) % 4, by omega⟩ : Label) = a :=
      Fin.ext (by show (4 * i + a.val) % 4 = a.val; omega)
    have haw : (⟨(4 * j + b.val) % 4, by omega⟩ : Label) = b :=
      Fin.ext (by show (4 * j + b.val) % 4 = b.val; omega)
    simp only [hdu, hau] at hmu; simp only [hdw, haw] at hmw
    rw [← hfu, ← hfw, ← hnb_eq u hu w hw]
    rw [← hfu, ← hP_eq u hu] at hPa
    rw [← hfw, ← hP_eq w hw] at hPb
    have eu : u = 4 * (u / 4) + u % 4 := by omega
    have ew : w = 4 * (w / 4) + w % 4 := by omega
    rw [eu] at hPa; rw [ew] at hPb
    conv_lhs => rw [eu, ew]
    rw [h.adj (u / 4) (by omega) (w / 4) (by omega) ⟨u % 4, by omega⟩ ⟨w % 4, by omega⟩ hPa
      hPb, ← hmu, ← hmw]

/-! ## Bijection between `fiber G D x` and `S.fills` -/

/-- The encoded bitmask of a completion `y : Choice ↥D`. -/
def enc (h : Realizes G D x S row lab) (y : Choice ↥D) : ℕ :=
  ∑ i : Fin S.n,
    Nat.shiftLeft 1 (4 * i.val + ((lab i.val).symm (y ⟨row i.val, h.row_mem i.val i.isLt⟩)).val)

theorem sum_pow_lt_and_tb :
    ∀ {k : ℕ} (_ : k ≤ 4) (f : Fin k → Label),
      (∑ i : Fin k, Nat.shiftLeft 1 (4 * i.val + (f i).val)) < 2 ^ 16 ∧
      ∀ u < 16, tb (∑ i : Fin k, Nat.shiftLeft 1 (4 * i.val + (f i).val)) u = true ↔
        ∃ i : Fin k, u = 4 * i.val + (f i).val
  | 0, _, _ => by
    refine ⟨by norm_num, fun u _ => ?_⟩
    simp [tb_zero]
  | k + 1, hk, f => by
    have ih := sum_pow_lt_and_tb (k := k) (by omega) (fun i => f i.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last]
    set s := ∑ i : Fin k, Nat.shiftLeft 1 (4 * i.val + (f i.castSucc).val)
    set t := Nat.shiftLeft 1 (4 * k + (f (Fin.last k)).val)
    have ht_lt : t < 2 ^ 16 := by
      unfold t; rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by have := (f (Fin.last k)).isLt; omega)
    have hdisj : ∀ u, ¬ (tb s u = true ∧ tb t u = true) := by
      intro u ⟨h1, h2⟩
      have hu16 := tb_lt_pow ih.1 h1
      obtain ⟨i, hi⟩ := (ih.2 u hu16).mp h1
      rw [tb_shiftLeft_one, decide_eq_true_eq] at h2
      have := i.isLt; have := (f i.castSucc).isLt; have := (f (Fin.last k)).isLt
      omega
    have hadd : s + t = Nat.lor s t := add_eq_lor_of_disjoint s t hdisj
    change s + t < 2 ^ 16 ∧ ∀ u < 16, tb (s + t) u = true ↔ _
    refine ⟨by rw [hadd, lor_eq]; exact Nat.or_lt_two_pow ih.1 ht_lt, fun u hu => ?_⟩
    rw [hadd, tb_lor, Bool.or_eq_true, ih.2 u hu, tb_shiftLeft_one, decide_eq_true_eq]
    constructor
    · rintro (⟨i, rfl⟩ | h)
      · exact ⟨i.castSucc, rfl⟩
      · exact ⟨Fin.last k, h.symm⟩
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · exact .inr rfl
      · intro j; exact .inl ⟨j, rfl⟩

theorem enc_lt (h : Realizes G D x S row lab) (y : Choice ↥D) : h.enc y < 2 ^ 16 :=
  (sum_pow_lt_and_tb h.n_le _).1

theorem tb_enc (h : Realizes G D x S row lab) (y : Choice ↥D) {u : ℕ} (hu : u < 16) :
    tb (h.enc y) u = true ↔
      ∃ i : Fin S.n,
        u = 4 * i.val + ((lab i.val).symm (y ⟨row i.val, h.row_mem i.val i.isLt⟩)).val :=
  (sum_pow_lt_and_tb h.n_le _).2 u hu

theorem tb_enc_iff (h : Realizes G D x S row lab) (y : Choice ↥D) {i : ℕ}
    (hi : i < S.n) (a : Label) :
    tb (h.enc y) (4 * i + a.val) = true ↔ Sel (glue D x y) (row i, lab i a) := by
  have h16 : 4 * i + a.val < 16 := by have := h.n_le; have := a.isLt; omega
  rw [h.tb_enc y h16]
  unfold Sel
  rw [glue, dite_eq_left (h.row_mem i hi)]
  constructor
  · rintro ⟨⟨jv, hjv⟩, hj⟩
    simp only at hj
    have hij : jv = i := by
      have := a.isLt
      have := ((lab jv).symm (y ⟨row jv, h.row_mem jv hjv⟩)).isLt
      omega
    subst hij
    have ha : a = (lab jv).symm (y ⟨row jv, h.row_mem jv hjv⟩) := Fin.ext (by omega)
    rw [ha, Equiv.apply_symm_apply]
  · intro he
    refine ⟨⟨i, hi⟩, ?_⟩
    congr 1
    exact congrArg Fin.val ((lab i).symm_apply_eq.mpr he).symm

theorem sel_enc (h : Realizes G D x S row lab) (y : Choice ↥D) {i : ℕ} (hi : i < S.n) :
    sel (h.enc y) i = 4 * i + ((lab i).symm (y ⟨row i, h.row_mem i hi⟩)).val := by
  have h4 := h.n_le
  apply sel_eq (h.enc_lt y) (by omega)
  · rw [h.tb_enc_iff y hi]; unfold Sel; rw [glue, dite_eq_left (h.row_mem i hi),
      Equiv.apply_symm_apply]
  · intro b hb
    cases htb : tb (h.enc y) (4 * i + b.val)
    · rfl
    · rw [h.tb_enc_iff y hi] at htb
      unfold Sel at htb; rw [glue, dite_eq_left (h.row_mem i hi)] at htb
      exact absurd ((lab i).symm_apply_eq.mpr htb).symm hb

theorem enc_inj (h : Realizes G D x S row lab) : Function.Injective h.enc := by
  intro y1 y2 he
  funext ⟨r, hr⟩
  obtain ⟨i, hi, rfl⟩ := h.row_surj hr
  have hs := congrArg (fun m => sel m i) he
  rw [h.sel_enc y1 hi, h.sel_enc y2 hi] at hs
  have hval : ((lab i).symm (y1 ⟨row i, hr⟩)).val = ((lab i).symm (y2 ⟨row i, hr⟩)).val := by omega
  exact (lab i).symm.injective (Fin.ext hval)

theorem tb_lostBut {S : Star} {xm i j : ℕ} :
    ∀ k, ∀ u < 16, tb (lostBut S xm i j k) u = true ↔
      ∃ r < k, r ≠ i ∧ r ≠ j ∧ tb (S.nb (sel xm r)) u = true
  | 0, u, _ => by simp [lostBut, tb_zero]
  | k + 1, u, hu => by
    unfold lostBut
    by_cases hkj : k = i ∨ k = j
    · have hb : (Nat.beq k i || Nat.beq k j) = true := by
        rw [beq_eq_op, beq_eq_op]; rcases hkj with rfl | rfl <;> simp
      rw [hb, Bool.cond_true, tb_lostBut k u hu]
      constructor
      · rintro ⟨r, hr, h1, h2, h3⟩; exact ⟨r, by omega, h1, h2, h3⟩
      · rintro ⟨r, hr, h1, h2, h3⟩
        have : r < k := by rcases hkj with rfl | rfl <;> omega
        exact ⟨r, this, h1, h2, h3⟩
    · push Not at hkj
      have hb : (Nat.beq k i || Nat.beq k j) = false := by
        rw [beq_eq_op, beq_eq_op]; simp [hkj.1, hkj.2]
      rw [hb, Bool.cond_false, tb_lor, Bool.or_eq_true, tb_lostBut k u hu]
      constructor
      · rintro (h1 | ⟨r, hr, h1, h2, h3⟩)
        · exact ⟨k, by omega, hkj.1, hkj.2, h1⟩
        · exact ⟨r, by omega, h1, h2, h3⟩
      · rintro ⟨r, hr, h1, h2, h3⟩
        by_cases hrk : r = k
        · subst hrk; exact .inl h3
        · exact .inr ⟨r, by omega, h1, h2, h3⟩

/-- The encoded free mask of a completion `y : Choice ↥D`. -/
def freeMask (h : Realizes G D x S row lab) (y : Choice ↥D) : ℕ :=
  diff S.P (lostBut S (h.enc y) 16 16 S.n)

theorem freeMask_lt (h : Realizes G D x S row lab) (y : Choice ↥D) : h.freeMask y < 2 ^ 16 :=
  diff_lt _ _ h.P_lt

theorem tb_freeMask_iff (h : Realizes G D x S row lab) {y : Choice ↥D} (hy : y ∈ fiber G D x)
    {i : ℕ} (hi : i < S.n) (a : Label) :
    tb (h.freeMask y) (4 * i + a.val) = true ↔ lab i a ∈ free G (glue D x y) (row i) := by
  have hl : Legal G (glue D x y) := mem_fiber.mp hy
  have h16 : 4 * i + a.val < 16 := by have := h.n_le; have := a.isLt; omega
  unfold freeMask
  rw [tb_diff h16, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    tb_lostBut S.n _ h16]
  rw [h.alive_iff_freeOn hi a y, mem_freeOn, Layout.mem_free]
  have hy_alive : ∀ r < S.n, tb S.P (sel (h.enc y) r) = true := by
    intro r hr
    rw [h.sel_enc y hr, h.alive r hr]
    intro q
    have hq := hl (row r) q.1
    rw [glue, dite_eq_left (h.row_mem r hr), glue, dite_eq_right (mem_compl.mp q.2)] at hq
    rw [Equiv.apply_symm_apply]
    exact hq
  constructor
  · intro ⟨hout, hin⟩ j
    by_cases hj : j ∈ D
    · obtain ⟨r, hr, rfl⟩ := h.row_surj hj
      intro e
      apply hin
      refine ⟨r, hr, by have := h.n_le; omega, by have := h.n_le; omega, ?_⟩
      rw [h.sel_enc y hr]
      have hPi : tb S.P (4 * i + a.val) = true :=
        (h.alive_iff_freeOn hi a y).mpr (mem_freeOn.mpr hout)
      have hPr : tb S.P (4 * r + ((lab r).symm (y ⟨row r, h.row_mem r hr⟩)).val) = true := by
        simpa [h.sel_enc y hr] using hy_alive r hr
      rw [h.adj r hr i hi _ a hPr hPi, Equiv.apply_symm_apply]
      rw [glue, dite_eq_left (h.row_mem r hr)] at e
      exact G.symm e
    · exact hout j (mem_compl.mpr hj)
  · intro hall
    refine ⟨fun j _ => hall j, ?_⟩
    rintro ⟨r, hr, _, _, he⟩
    rw [h.sel_enc y hr] at he
    have hPi : tb S.P (4 * i + a.val) = true :=
      (h.alive_iff_freeOn hi a y).mpr (mem_freeOn.mpr fun j _ => hall j)
    have hPr : tb S.P (4 * r + ((lab r).symm (y ⟨row r, h.row_mem r hr⟩)).val) = true := by
      simpa [h.sel_enc y hr] using hy_alive r hr
    rw [h.adj r hr i hi _ a hPr hPi, Equiv.apply_symm_apply] at he
    have := hall (row r)
    rw [glue, dite_eq_left (h.row_mem r hr)] at this
    exact this (G.symm he)

theorem tb_enc_imp_freeMask (h : Realizes G D x S row lab) {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    ∀ u, tb (h.enc y) u = true → tb (h.freeMask y) u = true := by
  intro u hu
  have h16 := tb_lt_pow (h.enc_lt y) hu
  obtain ⟨i, rfl⟩ := (h.tb_enc y h16).mp hu
  rw [h.tb_freeMask_iff hy i.isLt, Equiv.apply_symm_apply]
  have := self_free (mem_fiber.mp hy) (row i.val)
  rwa [glue, dite_eq_left (h.row_mem i.val i.isLt)] at this

theorem pop4_freeMask (h : Realizes G D x S row lab) {y : Choice ↥D} (hy : y ∈ fiber G D x) {i : ℕ}
    (hi : i < S.n) :
    pop4 (nib (h.freeMask y) i) = (free G (glue D x y) (row i)).card := by
  rw [pop4_nib_eq]
  refine Finset.card_bij (fun a _ => lab i a) ?_ ?_ ?_
  · intro a ha; exact (h.tb_freeMask_iff hy hi a).mp (mem_filter.mp ha).2
  · intro a _ b _ e; exact (lab i).injective e
  · intro b hb
    refine ⟨(lab i).symm b, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
    rw [h.tb_freeMask_iff hy hi, Equiv.apply_symm_apply]
    exact hb

theorem st_eq_stat (h : Realizes G D x S row lab) {y : Choice ↥D} (hy : y ∈ fiber G D x)
    {i : ℕ} (hi : i < S.n) (a : Label) :
    st (h.enc y) (h.freeMask y) (4 * i + a.val) = stat G (glue D x y) (row i, lab i a) := by
  unfold st stat
  by_cases hsel : Sel (glue D x y) (row i, lab i a)
  · rw [ite_eq_left hsel, (h.tb_enc_iff y hi a).mpr hsel, Bool.cond_true]
  · rw [ite_eq_right hsel, Bool.eq_false_iff.mpr (fun e => hsel ((h.tb_enc_iff y hi a).mp e)),
      Bool.cond_false, bn_eq]
    by_cases hf : lab i a ∈ free G (glue D x y) (row i)
    · rw [ite_eq_left hf, ite_eq_left ((h.tb_freeMask_iff hy hi a).mpr hf)]
    · rw [ite_eq_right hf, ite_eq_right (fun e => hf ((h.tb_freeMask_iff hy hi a).mp e))]

theorem st_16 (h : Realizes G D x S row lab) (y : Choice ↥D) :
    st (h.enc y) (h.freeMask y) 16 = 0 := by
  unfold st
  rw [tb_of_ge (h.enc_lt y) le_rfl, tb_of_ge (h.freeMask_lt y) le_rfl]
  rfl

/-! ## `fillGo` exact characterization -/

/-- Accumulated blocked labels from rows `i .. i + k - 1` of `xm`. -/
def lostRange (S : Star) (xm : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k + 1 => Nat.lor (S.nb (sel xm i)) (lostRange S xm (i + 1) k)

theorem tb_lostRange {S : Star} {xm : ℕ} :
    ∀ k i, ∀ u < 16, tb (lostRange S xm i k) u = true ↔
      ∃ r, i ≤ r ∧ r < i + k ∧ tb (S.nb (sel xm r)) u = true
  | 0, i, u, _ => by simp [lostRange, tb_zero]; omega
  | k + 1, i, u, hu => by
    unfold lostRange
    rw [tb_lor, Bool.or_eq_true, tb_lostRange k (i + 1) u hu]
    constructor
    · rintro (h1 | ⟨r, h1, h2, h3⟩)
      · exact ⟨i, le_rfl, by omega, h1⟩
      · exact ⟨r, by omega, by omega, h3⟩
    · rintro ⟨r, h1, h2, h3⟩
      by_cases hri : r = i
      · subst hri; exact .inl h3
      · exact .inr ⟨r, by omega, by omega, h3⟩

/-- Specification of valid partial completions from row `i` for `k` rows. -/
def ValidFill (S : Star) (k i x0 L0 xm : ℕ) : Prop :=
  xm < 2 ^ 16 ∧
  (∀ u < 16, u / 4 < i → tb xm u = tb x0 u) ∧
  (∀ u < 16, i + k ≤ u / 4 → tb xm u = false) ∧
  (∀ j, i ≤ j → j < i + k → ∃ a : Label, tb xm (4 * j + a.val) = true ∧
    ∀ b : Label, b ≠ a → tb xm (4 * j + b.val) = false) ∧
  (∀ j, i ≤ j → j < i + k → tb S.P (sel xm j) = true ∧ tb L0 (sel xm j) = false) ∧
  (∀ j1 j2, i ≤ j1 → j1 < j2 → j2 < i + k → tb (S.nb (sel xm j1)) (sel xm j2) = false)

theorem fillGo_spec {S : Star} (hP : S.P < 2 ^ 16) :
    ∀ k i x0 L0, i + k ≤ 4 → x0 < 2 ^ 16 → L0 < 2 ^ 16 →
      (∀ u < 16, i ≤ u / 4 → tb x0 u = false) →
      (fillGo S k i x0 L0).Nodup ∧
      ∀ xm Fm, (xm, Fm) ∈ fillGo S k i x0 L0 ↔
        ValidFill S k i x0 L0 xm ∧ Fm = diff S.P (Nat.lor L0 (lostRange S xm i k))
  | 0, i, x0, L0, _, hx0, _, hx0hi => by
    simp only [fillGo, List.nodup_singleton, List.mem_singleton, Prod.mk.injEq, lostRange, lor_eq,
      Nat.or_zero, true_and]
    intro xm Fm
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hx0, fun _ _ _ => rfl, fun u hu hge => hx0hi u hu (by omega),
        fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, fun _ _ h1 h2 h3 => by omega⟩, rfl⟩
    · rintro ⟨⟨hxm, hlo, hhi, -, -, -⟩, rfl⟩
      refine ⟨?_, rfl⟩
      apply tb_ext hxm hx0
      intro u hu
      by_cases h : u / 4 < i
      · exact hlo u hu h
      · rw [hhi u hu (by omega), hx0hi u hu (by omega)]
  | k + 1, i, x0, L0, hik, hx0, hL0, hx0hi => by
    -- Helper for a single choice `v = 4 * i + a`
    let go (a : Label) : List (ℕ × ℕ) :=
      cond (tb S.P (4 * i + a.val) && !tb L0 (4 * i + a.val))
        (fillGo S k (i + 1) (Nat.lor x0 (Nat.shiftLeft 1 (4 * i + a.val)))
          (Nat.lor L0 (S.nb (4 * i + a.val)))) []
    have hfg : fillGo S (k + 1) i x0 L0 = go 0 ++ (go 1 ++ (go 2 ++ go 3)) := by
      simp only [fillGo, force_eq, go, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
      rfl
    have hgo_spec : ∀ a : Label, (go a).Nodup ∧
        ∀ xm Fm, (xm, Fm) ∈ go a ↔
          tb S.P (4 * i + a.val) = true ∧ tb L0 (4 * i + a.val) = false ∧
          ValidFill S k (i + 1) (Nat.lor x0 (Nat.shiftLeft 1 (4 * i + a.val)))
            (Nat.lor L0 (S.nb (4 * i + a.val))) xm ∧
          Fm = diff S.P
            (Nat.lor (Nat.lor L0 (S.nb (4 * i + a.val))) (lostRange S xm (i + 1) k)) := by
      intro a
      unfold go
      cases hcond : (tb S.P (4 * i + a.val) && !tb L0 (4 * i + a.val))
      · simp only [Bool.cond_false, List.nodup_nil, List.not_mem_nil, false_iff, true_and]
        intro xm Fm ⟨h1, h2, _, _⟩
        rw [h1, h2] at hcond
        simp at hcond
      · simp only [Bool.cond_true]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        have hx1 : Nat.lor x0 (Nat.shiftLeft 1 (4 * i + a.val)) < 2 ^ 16 := by
          rw [lor_eq]; refine Nat.or_lt_two_pow hx0 ?_
          rw [shiftLeft_eq_op, Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num)
            (by have := a.isLt; omega)
        have hL1 : Nat.lor L0 (S.nb (4 * i + a.val)) < 2 ^ 16 := by
          rw [lor_eq]; exact Nat.or_lt_two_pow hL0 (nb_lt S _)
        have hx1hi : ∀ u < 16, i + 1 ≤ u / 4 →
            tb (Nat.lor x0 (Nat.shiftLeft 1 (4 * i + a.val))) u = false := by
          intro u hu hge
          rw [tb_lor, hx0hi u hu (by omega), tb_shiftLeft_one,
            decide_eq_false (by have := a.isLt; omega)]
          rfl
        have ih := fillGo_spec hP k (i + 1) _ _ (by omega) hx1 hL1 hx1hi
        exact ⟨ih.1, fun xm Fm =>
          (ih.2 xm Fm).trans ⟨fun h => ⟨hcond.1, hcond.2, h⟩, fun h => h.2.2⟩⟩
    have hgo_sel : ∀ a : Label, ∀ xm Fm, (xm, Fm) ∈ go a →
        tb xm (4 * i + a.val) = true ∧ ∀ b : Label, b ≠ a → tb xm (4 * i + b.val) = false := by
      intro a xm Fm hm
      obtain ⟨_, _, hv, _⟩ := ((hgo_spec a).2 xm Fm).mp hm
      have hlo := hv.2.1
      constructor
      · have h1 := hlo (4 * i + a.val) (by have := a.isLt; omega) (by have := a.isLt; omega)
        rw [h1, tb_lor, tb_shiftLeft_one, decide_eq_true rfl, Bool.or_true]
      · intro b hb
        have h1 := hlo (4 * i + b.val) (by have := b.isLt; omega) (by have := b.isLt; omega)
        rw [h1, tb_lor, hx0hi _ (by have := b.isLt; omega) (by have := b.isLt; omega),
          tb_shiftLeft_one, decide_eq_false (by intro e; apply hb; exact Fin.ext (by omega))]
        rfl
    have hdisj : ∀ a b : Label, a ≠ b → ∀ p, p ∈ go a → p ∉ go b := by
      intro a b hab ⟨xm, Fm⟩ ha hb
      have h1 := (hgo_sel a xm Fm ha).1
      have h2 := (hgo_sel b xm Fm hb).2 a hab
      rw [h1] at h2
      exact Bool.noConfusion h2
    rw [hfg]
    constructor
    · simp only [List.nodup_append]
      refine ⟨(hgo_spec 0).1, ⟨(hgo_spec 1).1, ⟨(hgo_spec 2).1, (hgo_spec 3).1,
        fun p hp2 q hp3 e => hdisj 2 3 (by decide) p hp2 (e ▸ hp3)⟩,
        fun p hp1 q hp23 e => by
          subst e
          rcases List.mem_append.mp hp23 with hp2 | hp3
          · exact hdisj 1 2 (by decide) p hp1 hp2
          · exact hdisj 1 3 (by decide) p hp1 hp3⟩,
        fun p hp0 q hp123 e => by
          subst e
          rcases List.mem_append.mp hp123 with hp1 | hp23
          · exact hdisj 0 1 (by decide) p hp0 hp1
          · rcases List.mem_append.mp hp23 with hp2 | hp3
            · exact hdisj 0 2 (by decide) p hp0 hp2
            · exact hdisj 0 3 (by decide) p hp0 hp3⟩
    · intro xm Fm
      have hmem4 : (xm, Fm) ∈ go 0 ++ (go 1 ++ (go 2 ++ go 3)) ↔ ∃ a : Label, (xm, Fm) ∈ go a := by
        simp only [List.mem_append]
        constructor
        · rintro (h | h | h | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
        · rintro ⟨a, ha⟩
          fin_cases a
          · exact .inl ha
          · exact .inr (.inl ha)
          · exact .inr (.inr (.inl ha))
          · exact .inr (.inr (.inr ha))
      rw [hmem4]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨hPa, hL0a, ⟨hxm, hlo, hhi, hrow, hPL, hnb⟩, hFm⟩ := ((hgo_spec a).2 xm Fm).mp ha
        obtain ⟨hsa, hsb⟩ := hgo_sel a xm Fm ha
        have hsel_i : sel xm i = 4 * i + a.val := sel_eq hxm (by omega) hsa hsb
        refine ⟨⟨hxm, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro u hu hlt
          have h1 := hlo u hu (by omega)
          rw [h1, tb_lor, tb_shiftLeft_one, decide_eq_false (by have := a.isLt; omega),
            Bool.or_false]
        · intro u hu hge; exact hhi u hu (by omega)
        · intro j hj1 hj2
          by_cases hji : j = i
          · subst hji; exact ⟨a, hsa, hsb⟩
          · exact hrow j (by omega) (by omega)
        · intro j hj1 hj2
          by_cases hji : j = i
          · subst hji; rw [hsel_i]; exact ⟨hPa, hL0a⟩
          · obtain ⟨h1, h2⟩ := hPL j (by omega) (by omega)
            rw [tb_lor, Bool.or_eq_false_iff] at h2
            exact ⟨h1, h2.1⟩
        · intro j1 j2 h1 h2 h3
          by_cases hj1i : j1 = i
          · subst hj1i
            obtain ⟨_, hL⟩ := hPL j2 (by omega) (by omega)
            rw [tb_lor, Bool.or_eq_false_iff] at hL
            rw [hsel_i]
            exact hL.2
          · exact hnb j1 j2 (by omega) h2 (by omega)
        · rw [hFm, show lostRange S xm i (k + 1) =
            Nat.lor (S.nb (sel xm i)) (lostRange S xm (i + 1) k) from rfl, hsel_i];
            simp only [lor_eq, Nat.or_assoc]
      · rintro ⟨⟨hxm, hlo, hhi, hrow, hPL, hnb⟩, hFm⟩
        obtain ⟨a, hsa, hsb⟩ := hrow i le_rfl (by omega)
        have hsel_i : sel xm i = 4 * i + a.val := sel_eq hxm (by omega) hsa hsb
        refine ⟨a, ((hgo_spec a).2 xm Fm).mpr ?_⟩
        obtain ⟨hPa, hL0a⟩ := hPL i le_rfl (by omega)
        rw [hsel_i] at hPa hL0a
        refine ⟨hPa, hL0a, ⟨hxm, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro u hu hlt
          by_cases hui : u / 4 < i
          · rw [hlo u hu hui, tb_lor, tb_shiftLeft_one, decide_eq_false (by have := a.isLt; omega),
              Bool.or_false]
          · have hdiv : u / 4 = i := by omega
            have hu_eq : u = 4 * i + u % 4 := by omega
            let b : Label := ⟨u % 4, by omega⟩
            rw [tb_lor, hx0hi u hu (by omega), Bool.false_or, tb_shiftLeft_one]
            by_cases hba : b = a
            · have : 4 * i + a.val = u := by
                have := congrArg Fin.val hba; simp only [b] at this; omega
              rw [this, decide_eq_true rfl, ← this, hsa]
            · have : 4 * i + a.val ≠ u := by
                intro e; apply hba; exact Fin.ext (by simp only [b]; omega)
              rw [decide_eq_false this]
              have := hsb b hba
              simpa only [b, ← hu_eq] using this
        · intro u hu hge; exact hhi u hu (by omega)
        · intro j hj1 hj2; exact hrow j (by omega) (by omega)
        · intro j hj1 hj2
          obtain ⟨h1, h2⟩ := hPL j (by omega) (by omega)
          refine ⟨h1, ?_⟩
          rw [tb_lor, h2, Bool.false_or, ← hsel_i]
          exact hnb i j le_rfl (by omega) (by omega)
        · intro j1 j2 h1 h2 h3; exact hnb j1 j2 (by omega) h2 (by omega)
        · rw [hFm, show lostRange S xm i (k + 1) =
            Nat.lor (S.nb (sel xm i)) (lostRange S xm (i + 1) k) from rfl, hsel_i];
            simp only [lor_eq, Nat.or_assoc]

theorem lostRange_eq_lostBut (h : Realizes G D x S row lab) (xm : ℕ) :
    lostRange S xm 0 S.n = lostBut S xm 16 16 S.n := by
  have hlt1 : lostRange S xm 0 S.n < 2 ^ 16 := by
    have : ∀ k i, lostRange S xm i k < 2 ^ 16 := by
      intro k
      induction k with
      | zero => intro i; simp [lostRange]
      | succ k ih =>
        intro i; unfold lostRange; rw [lor_eq]; exact Nat.or_lt_two_pow (nb_lt S _) (ih _)
    exact this S.n 0
  have hlt2 : lostBut S xm 16 16 S.n < 2 ^ 16 := by
    have : ∀ k, lostBut S xm 16 16 k < 2 ^ 16 := by
      intro k
      induction k with
      | zero => simp [lostBut]
      | succ k ih =>
        unfold lostBut; cases Nat.beq k 16 || Nat.beq k 16
        · rw [Bool.cond_false, lor_eq]; exact Nat.or_lt_two_pow (nb_lt S _) ih
        · exact ih
    exact this S.n
  apply tb_ext hlt1 hlt2
  intro u hu
  rw [Bool.eq_iff_iff, tb_lostRange S.n 0 u hu, tb_lostBut S.n u hu]
  have hn := h.n_le
  constructor
  · rintro ⟨r, _, hr, hnb⟩; exact ⟨r, by omega, by omega, by omega, hnb⟩
  · rintro ⟨r, hr, _, _, hnb⟩; exact ⟨r, Nat.zero_le _, by omega, hnb⟩

theorem fills_nodup (h : Realizes G D x S row lab) : S.fills.Nodup :=
  (fillGo_spec h.P_lt S.n 0 0 0 (by have := h.n_le; omega) (by norm_num) (by norm_num)
    (fun _ _ _ => tb_zero _)).1

theorem mem_fills_iff (h : Realizes G D x S row lab) (hx : OutLegal G D x) (xm Fm : ℕ) :
    (xm, Fm) ∈ S.fills ↔ ∃ y ∈ fiber G D x, xm = h.enc y ∧ Fm = h.freeMask y := by
  have hsp := (fillGo_spec h.P_lt S.n 0 0 0 (by have := h.n_le; omega) (by norm_num) (by norm_num)
    (fun _ _ _ => tb_zero _)).2 xm Fm
  unfold Star.fills
  rw [hsp, lor_eq, Nat.zero_or, h.lostRange_eq_lostBut]
  constructor
  · rintro ⟨⟨hxm, _, hhi, hrow, hPL, hnb⟩, rfl⟩
    -- Build `y : Choice ↥D` from `xm`
    have hidx : ∀ r : ↥D, ∃ i < S.n, row i = r.1 := fun r => h.row_surj r.2
    let y : Choice ↥D := fun r =>
      let i := (hidx r).choose
      lab i ⟨sel xm i % 4, by omega⟩
    have hy_at : ∀ i (hi : i < S.n),
        y ⟨row i, h.row_mem i hi⟩ = lab i ⟨sel xm i % 4, by omega⟩ := by
      intro i hi
      dsimp only [y]
      have hspec := (hidx ⟨row i, h.row_mem i hi⟩).choose_spec
      have heq : (hidx ⟨row i, h.row_mem i hi⟩).choose = i := h.row_inj _ hspec.1 i hi hspec.2
      simp only [heq]
    have hsel_eq : ∀ i (hi : i < S.n), sel xm i = 4 * i + (sel xm i % 4) := by
      intro i hi
      obtain ⟨a, ha, hb⟩ := hrow i (Nat.zero_le _) (by omega)
      have := sel_eq hxm (by have := h.n_le; omega) ha hb
      rw [this]; have := a.isLt; omega
    have henc : xm = h.enc y := by
      apply tb_ext hxm (h.enc_lt y)
      intro u hu
      rw [Bool.eq_iff_iff, h.tb_enc y hu]
      by_cases hlt : u / 4 < S.n
      · obtain ⟨a, ha, hb⟩ := hrow (u / 4) (Nat.zero_le _) (by omega)
        have hs := sel_eq hxm (by have := h.n_le; omega) ha hb
        have hya := hy_at (u / 4) hlt
        constructor
        · intro htu
          refine ⟨⟨u / 4, hlt⟩, ?_⟩
          rw [hya, Equiv.symm_apply_apply]
          have hmod : sel xm (u / 4) % 4 = a.val := by rw [hs]; have := a.isLt; omega
          have hub : (⟨u % 4, by omega⟩ : Label) = a := by
            by_contra hne
            have := hb ⟨u % 4, by omega⟩ hne
            have eu : 4 * (u / 4) + u % 4 = u := by omega
            rw [eu, htu] at this
            exact Bool.noConfusion this
          have := congrArg Fin.val hub
          simp only at this
          show u = 4 * (u / 4) + sel xm (u / 4) % 4
          omega
        · rintro ⟨j, rfl⟩
          rw [hy_at j.val j.isLt, Equiv.symm_apply_apply]
          obtain ⟨aj, haj, hbj⟩ := hrow j.val (Nat.zero_le _) (by omega)
          have hsj := sel_eq hxm (by have := h.n_le; omega) haj hbj
          have hmod : sel xm j.val % 4 = aj.val := by rw [hsj]; have := aj.isLt; omega
          simpa [hmod] using haj
      · rw [hhi u hu (by omega)]
        simp only [Bool.false_eq_true, false_iff, not_exists]
        intro j e
        have := j.isLt; have := ((lab j.val).symm (y ⟨row j.val, h.row_mem j.val j.isLt⟩)).isLt
        omega
    have hy_leg : Legal G (glue D x y) := by
      intro r1 r2 e
      by_cases h1 : r1 ∈ D <;> by_cases h2 : r2 ∈ D
      · obtain ⟨i1, hi1, rfl⟩ := h.row_surj h1
        obtain ⟨i2, hi2, rfl⟩ := h.row_surj h2
        have hne : i1 ≠ i2 := fun c => G.cross e (c ▸ rfl)
        rw [glue, dite_eq_left h1, glue, dite_eq_left h2, hy_at i1 hi1, hy_at i2 hi2] at e
        have hP1 := (hPL i1 (Nat.zero_le _) (by omega)).1
        have hP2 := (hPL i2 (Nat.zero_le _) (by omega)).1
        rw [hsel_eq i1 hi1] at hP1; rw [hsel_eq i2 hi2] at hP2
        have hadj := (h.adj i1 hi1 i2 hi2 _ _ hP1 hP2).mpr e
        rw [← hsel_eq i1 hi1, ← hsel_eq i2 hi2] at hadj
        by_cases hlt : i1 < i2
        · have :=
            hnb i1 i2 (Nat.zero_le _) hlt (by omega); rw [hadj] at this; exact Bool.noConfusion this
        · have hlt' : i2 < i1 := by omega
          have := hnb i2 i1 (Nat.zero_le _) hlt' (by omega)
          have hs1 : sel xm i1 < 16 := by rw [hsel_eq i1 hi1]; have := h.n_le; omega
          have hs2 : sel xm i2 < 16 := by rw [hsel_eq i2 hi2]; have := h.n_le; omega
          rw [h.nb_symm hs2 hs1, hadj] at this
          exact Bool.noConfusion this
      · obtain ⟨i1, hi1, rfl⟩ := h.row_surj h1
        rw [glue, dite_eq_left h1, glue, dite_eq_right h2, hy_at i1 hi1] at e
        have hP1 : tb S.P (4 * i1 + (⟨sel xm i1 % 4, by omega⟩ : Label).val) = true := by
          have := (hPL i1 (Nat.zero_le _) (by omega)).1
          rwa [hsel_eq i1 hi1] at this
        rw [h.alive i1 hi1] at hP1
        exact hP1 ⟨r2, mem_compl.mpr h2⟩ e
      · obtain ⟨i2, hi2, rfl⟩ := h.row_surj h2
        rw [glue, dite_eq_right h1, glue, dite_eq_left h2, hy_at i2 hi2] at e
        have hP2 : tb S.P (4 * i2 + (⟨sel xm i2 % 4, by omega⟩ : Label).val) = true := by
          have := (hPL i2 (Nat.zero_le _) (by omega)).1
          rwa [hsel_eq i2 hi2] at this
        rw [h.alive i2 hi2] at hP2
        exact hP2 ⟨r1, mem_compl.mpr h1⟩ (G.symm e)
      · rw [glue, dite_eq_right h1, glue, dite_eq_right h2] at e
        exact hx ⟨r1, mem_compl.mpr h1⟩ ⟨r2, mem_compl.mpr h2⟩ e
    exact ⟨y, mem_fiber.mpr hy_leg, henc, by unfold freeMask; rw [← henc]⟩
  · rintro ⟨y, hy, rfl, rfl⟩
    have hl := mem_fiber.mp hy
    refine ⟨⟨h.enc_lt y, fun _ _ h => by omega, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro u hu hge
      cases htb : tb (h.enc y) u
      · rfl
      · obtain ⟨i, rfl⟩ := (h.tb_enc y hu).mp htb
        have := i.isLt; have := ((lab i.val).symm (y ⟨row i.val, h.row_mem i.val i.isLt⟩)).isLt
        omega
    · intro j _ hj
      let a := (lab j).symm (y ⟨row j, h.row_mem j (by omega)⟩)
      refine ⟨a, ?_, ?_⟩
      · rw [h.tb_enc_iff y (by omega)]; unfold Sel; rw [glue, dite_eq_left (h.row_mem j (by omega)),
          Equiv.apply_symm_apply]
      · intro b hb
        cases htb : tb (h.enc y) (4 * j + b.val)
        · rfl
        · rw [h.tb_enc_iff y (by omega)] at htb
          unfold Sel at htb; rw [glue, dite_eq_left (h.row_mem j (by omega))] at htb
          exact absurd ((lab j).symm_apply_eq.mpr htb).symm hb
    · intro j _ hj
      rw [h.sel_enc y (by omega), tb_zero, h.alive j (by omega), Equiv.apply_symm_apply]
      refine ⟨fun r => ?_, rfl⟩
      have := hl (row j) r.1
      rwa [glue, dite_eq_left (h.row_mem j (by omega)), glue,
        dite_eq_right (mem_compl.mp r.2)] at this
    · intro j1 j2 _ h12 h2
      have hj1 : j1 < S.n := by omega
      have hj2 : j2 < S.n := by omega
      rw [h.sel_enc y hj1, h.sel_enc y hj2]
      have hP1 : tb S.P (4 * j1 + ((lab j1).symm (y ⟨row j1, h.row_mem j1 hj1⟩)).val) = true := by
        rw [h.alive j1 hj1, Equiv.apply_symm_apply]; intro r
        have := hl (row j1) r.1; rwa [glue, dite_eq_left (h.row_mem j1 hj1), glue,
            dite_eq_right (mem_compl.mp r.2)] at this
      have hP2 : tb S.P (4 * j2 + ((lab j2).symm (y ⟨row j2, h.row_mem j2 hj2⟩)).val) = true := by
        rw [h.alive j2 hj2, Equiv.apply_symm_apply]; intro r
        have := hl (row j2) r.1; rwa [glue, dite_eq_left (h.row_mem j2 hj2), glue,
            dite_eq_right (mem_compl.mp r.2)] at this
      cases htb : tb (S.nb _) _
      · rfl
      · rw [h.adj j1 hj1 j2 hj2 _ _ hP1 hP2, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at htb
        have := hl (row j1) (row j2)
        rw [glue, dite_eq_left (h.row_mem j1 hj1), glue, dite_eq_left (h.row_mem j2 hj2)] at this
        exact absurd htb this

theorem sumF_eq_sum_toFinset (g : ℕ → ℕ → ℤ) :
    ∀ {l : List (ℕ × ℕ)}, l.Nodup → sumF g l = ∑ p ∈ l.toFinset, g p.1 p.2
  | [], _ => rfl
  | (a, b) :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [sumF, List.toFinset_cons, sum_insert (by simpa using hnd.1), sumF_eq_sum_toFinset g hnd.2]

theorem card_fiber_eq_length (h : Realizes G D x S row lab) (hx : OutLegal G D x) :
    (fiber G D x).card = S.fills.length := by
  rw [← List.toFinset_card_of_nodup h.fills_nodup]
  refine Finset.card_bij (fun y _ => (h.enc y, h.freeMask y)) ?_ ?_ ?_
  · intro y hy
    rw [List.mem_toFinset]
    exact (h.mem_fills_iff hx _ _).mpr ⟨y, hy, rfl, rfl⟩
  · intro y1 _ y2 _ e
    exact h.enc_inj (congrArg Prod.fst e)
  · intro ⟨xm, Fm⟩ hp
    rw [List.mem_toFinset] at hp
    obtain ⟨y, hy, rfl, rfl⟩ := (h.mem_fills_iff hx xm Fm).mp hp
    exact ⟨y, hy, rfl⟩

theorem sum_fiber_eq_sumF (h : Realizes G D x S row lab) (hx : OutLegal G D x)
    (f : Choice R → ℤ) (g : ℕ → ℕ → ℤ)
    (hfg : ∀ y ∈ fiber G D x, f (glue D x y) = g (h.enc y) (h.freeMask y)) :
    ∑ y ∈ fiber G D x, f (glue D x y) = sumF g S.fills := by
  rw [sumF_eq_sum_toFinset g h.fills_nodup]
  refine Finset.sum_bij (fun y _ => (h.enc y, h.freeMask y)) ?_ ?_ ?_ ?_
  · intro y hy
    rw [List.mem_toFinset]
    exact (h.mem_fills_iff hx _ _).mpr ⟨y, hy, rfl, rfl⟩
  · intro y1 _ y2 _ e
    exact h.enc_inj (congrArg Prod.fst e)
  · intro ⟨xm, Fm⟩ hp
    rw [List.mem_toFinset] at hp
    obtain ⟨y, hy, rfl, rfl⟩ := (h.mem_fills_iff hx xm Fm).mp hp
    exact ⟨y, hy, rfl⟩
  · intro y hy
    exact hfg y hy

/-! ## `survive`, `ecode`, `options`, `switch`, `freeAfter`, `HitsMatch` -/

theorem tb_survive (h : Realizes G D x S row lab) {y : Choice ↥D} (hy : y ∈ fiber G D x)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) (a : Label) :
    tb (survive S (h.enc y) i j) (4 * i + a.val) = true ↔
      lab i a ∈ freeOn G ({row i, row j} : Finset R)ᶜ (glue D x y) (row i) := by
  have hl := mem_fiber.mp hy
  have h16 : 4 * i + a.val < 16 := by have := h.n_le; have := a.isLt; omega
  unfold survive
  rw [tb_diff h16, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    tb_lostBut S.n _ h16]
  rw [h.alive_iff_freeOn hi a y, mem_freeOn, mem_freeOn]
  have hy_alive : ∀ r < S.n, tb S.P (sel (h.enc y) r) = true := by
    intro r hr; rw [h.sel_enc y hr, h.alive r hr]; intro q
    have := hl (row r) q.1; rw [Equiv.apply_symm_apply]; rwa [glue, dite_eq_left (h.row_mem r hr),
        glue, dite_eq_right (mem_compl.mp q.2)] at this
  constructor
  · intro ⟨hout, hin⟩ k hk
    by_cases hkD : k ∈ D
    · obtain ⟨r, hr, rfl⟩ := h.row_surj hkD
      have hri : r ≠ i := fun c => (mem_compl.mp hk) (by rw [c]; simp)
      have hrj : r ≠ j := fun c => (mem_compl.mp hk) (by rw [c]; simp)
      intro e
      apply hin
      refine ⟨r, hr, hri, hrj, ?_⟩
      rw [h.sel_enc y hr]
      have hPi : tb S.P (4 * i + a.val) = true :=
        (h.alive_iff_freeOn hi a y).mpr (mem_freeOn.mpr hout)
      have hPr : tb S.P (4 * r + ((lab r).symm (y ⟨row r, h.row_mem r hr⟩)).val) = true := by
        simpa [h.sel_enc y hr] using hy_alive r hr
      rw [h.adj r hr i hi _ a hPr hPi, Equiv.apply_symm_apply]
      rw [glue, dite_eq_left (h.row_mem r hr)] at e
      exact G.symm e
    · exact hout k (mem_compl.mpr hkD)
  · intro hall
    have hout : ∀ k ∈ Dᶜ, ¬ G.adj (row i, lab i a) (k, glue D x y k) := fun k hk =>
      hall k (mem_compl.mpr fun hm => by
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact (mem_compl.mp hk) (h.row_mem i hi)
        · exact (mem_compl.mp hk) (h.row_mem j hj))
    refine ⟨hout, ?_⟩
    rintro ⟨r, hr, hri, hrj, he⟩
    rw [h.sel_enc y hr] at he
    have hPi : tb S.P (4 * i + a.val) = true :=
      (h.alive_iff_freeOn hi a y).mpr (mem_freeOn.mpr hout)
    have hPr : tb S.P (4 * r + ((lab r).symm (y ⟨row r, h.row_mem r hr⟩)).val) = true := by
      simpa [h.sel_enc y hr] using hy_alive r hr
    rw [h.adj r hr i hi _ a hPr hPi, Equiv.apply_symm_apply] at he
    have hrc : row r ∈ ({row i, row j} : Finset R)ᶜ := by
      rw [mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨fun c => hri (h.row_inj r hr i hi c), fun c => hrj (h.row_inj r hr j hj c)⟩
    have := hall (row r) hrc
    rw [glue, dite_eq_left (h.row_mem r hr)] at this
    exact this (G.symm he)

theorem pop4_survive (h : Realizes G D x S row lab) {y : Choice ↥D} (hy : y ∈ fiber G D x)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) :
    pop4 (nib (survive S (h.enc y) i j) i) =
      (freeOn G ({row i, row j} : Finset R)ᶜ (glue D x y) (row i)).card := by
  rw [pop4_nib_eq]
  refine Finset.card_bij (fun a _ => lab i a) ?_ ?_ ?_
  · intro a ha; exact (h.tb_survive hy hi hj a).mp (mem_filter.mp ha).2
  · intro a _ b _ e; exact (lab i).injective e
  · intro b hb
    refine ⟨(lab i).symm b, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
    rw [h.tb_survive hy hi hj, Equiv.apply_symm_apply]
    exact hb

theorem ecode_eq_code (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D}
    (hy : y ∈ fiber G D x)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) (a : Label) :
    ecode S (h.enc y) (h.freeMask y) i j (4 * i + a.val) =
      L.code (glue D x y) (row i) (row j) (some (lab i a)) := by
  unfold ecode Layout.code
  rw [force_eq, h.pop4_freeMask hy hi, h.st_eq_stat hy hi a, h.pop4_survive hy hi hj, bn_eq]
  simp only [Option.elim]
  congr 1
  by_cases hs : lab i a ∈ freeOn G ({row i, row j} : Finset R)ᶜ (glue D x y) (row i)
  · rw [ite_eq_left hs, ite_eq_left ((h.tb_survive hy hi hj a).mpr hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun e => hs ((h.tb_survive hy hi hj a).mp e))]

theorem ecode_16_eq_code_none (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D}
    (hy : y ∈ fiber G D x)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) :
    ecode S (h.enc y) (h.freeMask y) i j 16 = L.code (glue D x y) (row i) (row j) none := by
  unfold ecode Layout.code
  rw [force_eq, h.pop4_freeMask hy hi, h.st_16 y, h.pop4_survive hy hi hj,
    show tb (survive S (h.enc y) i j) 16 = false from tb_of_ge (diff_lt _ _ h.P_lt) le_rfl]
  simp [bn]

theorem ecode_16_eq_code_dead (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D}
    (hy : y ∈ fiber G D x)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) {a : Label}
      (hdead : tb S.P (4 * i + a.val) = false) :
    ecode S (h.enc y) (h.freeMask y) i j 16 = L.code (glue D x y) (row i) (row j)
      (some (lab i a)) := by
  have hns : lab i a ∉ freeOn G ({row i, row j} : Finset R)ᶜ (glue D x y) (row i) := by
    intro hs
    have htb := (h.tb_survive hy hi hj a).mpr hs
    unfold survive at htb
    rw [tb_diff (by have := h.n_le; have := a.isLt; omega), hdead, Bool.false_and] at htb
    exact Bool.noConfusion htb
  have hnf : lab i a ∉ free G (glue D x y) (row i) := by
    intro hf
    have htb := (h.tb_freeMask_iff hy hi a).mpr hf
    unfold freeMask at htb
    rw [tb_diff (by have := h.n_le; have := a.isLt; omega), hdead, Bool.false_and] at htb
    exact Bool.noConfusion htb
  have hnsel : ¬ Sel (glue D x y) (row i, lab i a) := fun hsel => by
    have := self_free (mem_fiber.mp hy) (row i)
    rw [show glue D x y (row i) = lab i a from hsel] at this
    exact hnf this
  have hst0 : stat G (glue D x y) (row i, lab i a) = 0 := by
    unfold stat; rw [ite_eq_right hnsel, ite_eq_right hnf]
  rw [h.ecode_16_eq_code_none L hy hi hj]
  unfold Layout.code
  simp only [Option.elim, hst0, ite_eq_right hns]

theorem tb_options_iff (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D}
    (hy : y ∈ fiber G D x)
    {j : ℕ} (hj : j < S.n) (b : Label) :
    tb (options (h.enc y) (h.freeMask y) j) (4 * j + b.val) = true ↔
      lab j b ∈ L.alts (glue D x y) (row j) := by
  rw [tb_options (h.tb_enc_imp_freeMask hy), Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq,
      decide_eq_true (show (4 * j + b.val) / 4 = j by have := b.isLt; omega),
    eq_self_iff_true, true_and, h.tb_freeMask_iff hy hj b, h.tb_enc_iff y hj b, Layout.mem_alts]
  unfold Sel
  exact ⟨fun ⟨hf, hne⟩ => ⟨Ne.symm hne, hf⟩, fun ⟨hne, hf⟩ => ⟨hf, Ne.symm hne⟩⟩

theorem pop_options_eq (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D}
    (hy : y ∈ fiber G D x)
    {j : ℕ} (hj : j < S.n) :
    pop (options (h.enc y) (h.freeMask y) j) = (L.alts (glue D x y) (row j)).card := by
  rw [pop_eq_card]
  refine Finset.card_bij (fun u _ => lab j ⟨u % 4, by omega⟩) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu16, htb⟩ := mem_filter.mp hu
    have hdiv : u / 4 = j := by
      rw [tb_options (h.tb_enc_imp_freeMask hy)] at htb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
      exact htb.1.1
    have eu : 4 * j + u % 4 = u := by omega
    rw [← eu] at htb
    exact (h.tb_options_iff L hy hj ⟨u % 4, by omega⟩).mp htb
  · intro u1 hu1 u2 hu2 e
    have hd1 : u1 / 4 = j := by
      have htb := (mem_filter.mp hu1).2
      rw [tb_options (h.tb_enc_imp_freeMask hy)] at htb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htb; exact htb.1.1
    have hd2 : u2 / 4 = j := by
      have htb := (mem_filter.mp hu2).2
      rw [tb_options (h.tb_enc_imp_freeMask hy)] at htb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htb; exact htb.1.1
    have hm := congrArg Fin.val ((lab j).injective e)
    simp only at hm
    omega
  · intro w hw
    let b := (lab j).symm w
    refine ⟨4 * j + b.val,
      mem_filter.mpr ⟨mem_range.mpr (by have := h.n_le; have := b.isLt; omega), ?_⟩, ?_⟩
    · rw [h.tb_options_iff L hy hj b, Equiv.apply_symm_apply]; exact hw
    · have : (⟨(4 * j + b.val) % 4, by omega⟩ : Label) = b :=
        Fin.ext (by simp only; have := b.isLt; omega)
      rw [this, Equiv.apply_symm_apply]

theorem sw_enc (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D} (hy : y ∈ fiber G D x)
    {j : ℕ} (hj : j < S.n) (b : Label) (hb : lab j b ∈ L.alts (glue D x y) (row j)) :
    let y' : Choice ↥D := Function.update y ⟨row j, h.row_mem j hj⟩ (lab j b)
    y' ∈ fiber G D x ∧
    glue D x y' = L.sw (glue D x y) (row j) (lab j b) ∧
    h.enc y' = switch (h.enc y) j (4 * j + b.val) := by
  intro y'
  have hgl : glue D x y' = L.sw (glue D x y) (row j) (lab j b) := by
    funext r
    by_cases hrj : r = row j
    · subst hrj
      rw [glue, dite_eq_left (h.row_mem j hj), Layout.sw_self]
      exact Function.update_self ..
    · rw [Layout.sw_ne _ _ hrj]
      by_cases hrD : r ∈ D
      · rw [glue, dite_eq_left hrD, glue, dite_eq_left hrD]
        exact Function.update_of_ne (fun e => hrj (congrArg Subtype.val e)) ..
      · rw [glue, dite_eq_right hrD, glue, dite_eq_right hrD]
  have hy' : y' ∈ fiber G D x := by
    rw [mem_fiber, hgl]
    exact Layout.sw_legal (mem_fiber.mp hy) (Layout.mem_alts.mp hb).2
  have henc' : h.enc y' = switch (h.enc y) j (4 * j + b.val) := by
    have h4 := h.n_le
    apply tb_ext (h.enc_lt y') (switch_lt (h.enc_lt y) (by have := b.isLt; omega))
    intro u hu
    rw [tb_switch (show (4 * j + b.val) / 4 = j by have := b.isLt; omega)]
    by_cases hud : u / 4 = j
    · rw [ite_eq_left hud]
      have eu : u = 4 * j + u % 4 := by omega
      rw [Bool.eq_iff_iff, eu, h.tb_enc_iff y' hj ⟨u % 4, by omega⟩, hgl]
      unfold Sel; rw [Layout.sw_self, decide_eq_true_eq]
      constructor
      · intro e
        have := congrArg Fin.val ((lab j).injective e)
        simp only at this; omega
      · intro e
        congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [ite_eq_right hud, Bool.eq_iff_iff, h.tb_enc y' hu, h.tb_enc y hu]
      refine exists_congr fun k => ?_
      by_cases hkj : k.val = j
      · have h1 : ∀ c : Label, u ≠ 4 * k.val + c.val := fun c e => by have := c.isLt; omega
        exact iff_of_false (h1 _) (h1 _)
      · have hne : (⟨row k.val, h.row_mem k.val k.isLt⟩ : ↥D) ≠ ⟨row j, h.row_mem j hj⟩ :=
          fun e => hkj (h.row_inj k.val k.isLt j hj (congrArg Subtype.val e))
        simp [y', Function.update_of_ne hne]
  exact ⟨hy', hgl, henc'⟩

theorem tb_freeAfter_iff (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D}
    (hy : y ∈ fiber G D x)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) {b : Label}
    (hb : lab j b ∈ L.alts (glue D x y) (row j)) (a : Label) :
    tb (freeAfter S (h.enc y) i j (4 * j + b.val)) (4 * i + a.val) = true ↔
      lab i a ∈ free G (L.sw (glue D x y) (row j) (lab j b)) (row i) := by
  have h16 : 4 * i + a.val < 16 := by have := h.n_le; have := a.isLt; omega
  have h16b : 4 * j + b.val < 16 := by have := h.n_le; have := b.isLt; omega
  unfold freeAfter
  rw [tb_land, tb_diff h16, tb_rowM,
    decide_eq_true (show (4 * i + a.val) / 4 = i by have := a.isLt; omega),
    Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      h.tb_survive hy hi hj a]
  rw [mem_freeOn, Layout.mem_free]
  have hPb : tb S.P (4 * j + b.val) = true := by
    have htb := (h.tb_freeMask_iff hy hj b).mpr (Layout.mem_alts.mp hb).2
    unfold freeMask at htb; rw [tb_diff h16b, Bool.and_eq_true] at htb; exact htb.1
  constructor
  · intro ⟨hsurv, hnb⟩ r
    by_cases hrj : r = row j
    · subst hrj
      rw [Layout.sw_self]
      intro e
      apply hnb
      have hPa : tb S.P (4 * i + a.val) = true :=
        (h.alive_iff_freeOn hi a y).mpr (mem_freeOn.mpr fun k hk =>
          hsurv k (mem_compl.mpr fun hm => by
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact (mem_compl.mp hk) (h.row_mem i hi)
          · exact (mem_compl.mp hk) (h.row_mem j hj)))
      exact (h.adj j hj i hi b a hPb hPa).mpr (G.symm e)
    · rw [Layout.sw_ne _ _ hrj]
      by_cases hri : r = row i
      · subst hri; intro e; exact G.cross e rfl
      · exact hsurv r (mem_compl.mpr (by simp [hri, hrj]))
  · intro hall
    have hsurv : ∀ r ∈ ({row i, row j} : Finset R)ᶜ,
        ¬ G.adj (row i, lab i a) (r, glue D x y r) := by
      intro r hr
      have hrj : r ≠ row j := fun c => (mem_compl.mp hr) (by rw [c]; simp)
      have := hall r
      rwa [Layout.sw_ne _ _ hrj] at this
    refine ⟨hsurv, fun hnb => ?_⟩
    have hPa : tb S.P (4 * i + a.val) = true :=
      (h.alive_iff_freeOn hi a y).mpr (mem_freeOn.mpr fun k hk =>
        hsurv k (mem_compl.mpr fun hm => by
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact (mem_compl.mp hk) (h.row_mem i hi)
        · exact (mem_compl.mp hk) (h.row_mem j hj)))
    have e := (h.adj j hj i hi b a hPb hPa).mp hnb
    have := hall (row j)
    rw [Layout.sw_self] at this
    exact this (G.symm e)

theorem pop4_freeAfter (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D}
    (hy : y ∈ fiber G D x)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) {b : Label}
    (hb : lab j b ∈ L.alts (glue D x y) (row j)) :
    pop4 (nib (freeAfter S (h.enc y) i j (4 * j + b.val)) i) =
      (free G (L.sw (glue D x y) (row j) (lab j b)) (row i)).card := by
  rw [pop4_nib_eq]
  refine Finset.card_bij (fun a _ => lab i a) ?_ ?_ ?_
  · intro a ha; exact (h.tb_freeAfter_iff L hy hi hj hb a).mp (mem_filter.mp ha).2
  · intro a _ c _ e; exact (lab i).injective e
  · intro w hw
    refine ⟨(lab i).symm w, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
    rw [h.tb_freeAfter_iff L hy hi hj hb, Equiv.apply_symm_apply]
    exact hw

theorem pop_diff_freeAfter (L : Layout G) (h : Realizes G D x S row lab) {y : Choice ↥D}
    (hy : y ∈ fiber G D x)
    {i j : ℕ} (hi : i < S.n) (hj : j < S.n) {b : Label}
    (hb : lab j b ∈ L.alts (glue D x y) (row j)) :
    pop (diff (freeAfter S (h.enc y) i j (4 * j + b.val)) (h.freeMask y)) =
      (free G (L.sw (glue D x y) (row j) (lab j b)) (row i) \ free G (glue D x y)
        (row i)).card := by
  rw [pop_eq_card]
  refine Finset.card_bij (fun u _ => lab i ⟨u % 4, by omega⟩) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu16, htb⟩ := mem_filter.mp hu
    have h16 := mem_range.mp hu16
    rw [tb_diff h16, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at htb
    have hdiv : u / 4 = i := by
      have h1 :=
        htb.1; unfold freeAfter at h1; rw [tb_land, tb_rowM, Bool.and_eq_true,
        decide_eq_true_eq] at h1
      exact h1.2
    have eu : 4 * i + u % 4 = u := by omega
    rw [← eu] at htb
    exact mem_sdiff.mpr ⟨(h.tb_freeAfter_iff L hy hi hj hb _).mp htb.1,
      fun hf => htb.2 ((h.tb_freeMask_iff hy hi _).mpr hf)⟩
  · intro u1 hu1 u2 hu2 e
    have hdiv : ∀ u,
        u ∈ (Finset.range 16).filter
        (fun u => tb (diff (freeAfter S (h.enc y) i j (4 * j + b.val)) (h.freeMask y)) u = true) →
        u / 4 = i := by
      intro u hu
      have h16 := mem_range.mp (mem_filter.mp hu).1
      have h1 := (mem_filter.mp hu).2
      rw [tb_diff h16, Bool.and_eq_true] at h1
      have h2 :=
        h1.1; unfold freeAfter at h2; rw [tb_land, tb_rowM, Bool.and_eq_true,
        decide_eq_true_eq] at h2
      exact h2.2
    have d1 := hdiv u1 hu1; have d2 := hdiv u2 hu2
    have hm := congrArg Fin.val ((lab i).injective e)
    simp only at hm; omega
  · intro w hw
    obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
    let a := (lab i).symm w
    refine ⟨4 * i + a.val,
      mem_filter.mpr ⟨mem_range.mpr (by have := h.n_le; have := a.isLt; omega), ?_⟩, ?_⟩
    · rw [tb_diff (by have := h.n_le; have := a.isLt; omega), Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq]
      refine ⟨(h.tb_freeAfter_iff L hy hi hj hb a).mpr (by simpa [a] using hw1),
        fun htb => hw2 ?_⟩
      have := (h.tb_freeMask_iff hy hi a).mp htb
      simpa [a] using this
    · have : (⟨(4 * i + a.val) % 4, by omega⟩ : Label) = a :=
        Fin.ext (by simp only; have := a.isLt; omega)
      rw [this, Equiv.apply_symm_apply]

/-- Matching condition between `Hits` and the donor count of row `row i`. -/
def HitsMatch (h : Realizes G D x S row lab) (i : ℕ) (hh : Hits) : Prop :=
  match hh with
  | none => qtype G (row i) = 0
  | some (c, Dm) =>
    qtype G (row i) ≠ 0 ∧
    ∀ y ∈ fiber G D x, min 2 (hitsOn G univ (glue D x y) (row i)) =
      min 2 (c + pop (Nat.land (h.enc y) Dm))

theorem idx_eq_state (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) {hh : Hits}
    (hH : h.HitsMatch i hh) {y : Choice ↥D} (hy : y ∈ fiber G D x) :
    idx hh (h.enc y) (pop4 (nib (h.freeMask y) i)) = state G (glue D x y) (row i) := by
  rw [h.pop4_freeMask hy hi]
  unfold state stateOn stateOf idx
  cases hh with
  | none =>
    simp only [HitsMatch] at hH
    dsimp only
    rw [ite_eq_left hH]; rfl
  | some p =>
    rcases p with ⟨c, Dm⟩
    obtain ⟨hq, hm⟩ := hH
    have hmy := hm y hy
    dsimp only
    rw [ite_eq_right hq]
    set u1 := hitsOn G univ (glue D x y) (row i)
    set u2 := c + pop (Nat.land (h.enc y) Dm)
    have hcases : (u1 = 0 ∧ u2 = 0) ∨ (u1 = 1 ∧ u2 = 1) ∨ (2 ≤ u1 ∧ 2 ≤ u2) := by omega
    rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; rfl
    · rw [e1, e2]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      cases h2 : u2 with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m => rfl

end Realizes
end DegreeTwo.Entropy
