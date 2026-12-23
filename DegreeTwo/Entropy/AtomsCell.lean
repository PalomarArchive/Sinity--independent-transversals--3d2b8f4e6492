module

public import DegreeTwo.Entropy.AtomsMove
public import DegreeTwo.Entropy.AtomsTab

@[expose] public section

/-!
# The atoms: the packed cell and the packed transfers

The digits of `cellOf` and `massOf` do not overflow, and give the weight `rho0` and the volumes of
the transfers.
-/

noncomputable section
open Classical Finset DegreeTwo.Cover
namespace DegreeTwo.Entropy.Layout
variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G}

/-! ## The size of a star -/

theorem Good.root_row (h : L.Good) {v : Vertex R} {B : R} (hB : L.hub v = some B) :
    v.1 ∈ insert B ((L.dix B).image fun j => (L.d B j).1) := by
  have hv := (h.hub_iff v B).mp hB
  rw [roots, mem_union] at hv
  rcases hv with hv | hv
  · refine mem_insert.mpr (.inl ?_)
    split_ifs at hv
    · simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> rfl
    · rw [mem_singleton] at hv; rw [hv]; rfl
    · simp at hv
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact mem_insert_of_mem (mem_image.mpr ⟨j, hj, rfl⟩)

theorem dix_card (A : R) : (L.dix A).card ≤ 3 ∧ (qtype G A ≠ 3 → (L.dix A).card ≤ 2) := by
  unfold dix
  split_ifs with h1 h2 <;> simp [h1]

theorem Good.star_le (h : L.Good) (v : Vertex R) : (L.star v).card ≤ 3 ∧
    (3 ≤ (L.star v).card → ∃ B, qtype G B = 3 ∧
      insert v.1 (L.star v) = insert B ((L.dix B).image fun j => (L.d B j).1)) := by
  cases hB : L.hub v with
  | none =>
    have := h.star_card v hB
    exact ⟨by omega, fun _ => by omega⟩
  | some B =>
    have hr := h.root_row hB
    have e : L.star v = (insert B ((L.dix B).image fun j => (L.d B j).1)).erase v.1 := by
      unfold star; rw [hB]
    have hc : (insert B ((L.dix B).image fun j => (L.d B j).1)).card ≤ (L.dix B).card + 1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
    obtain ⟨d1, d2⟩ := dix_card (L := L) B
    rw [e, card_erase_of_mem hr]
    refine ⟨by omega, fun h3 => ⟨B, ?_, insert_erase hr⟩⟩
    by_contra hq
    have := d2 hq
    omega

/-- Fewer than 256 fillings of a star. -/
theorem Good.fill_lt (h : L.Good) (v : Vertex R) (P : Finset R) (x : Choice R) :
    (L.fill v P x).card < 256 := by
  set S := insert v.1 (L.star v) with hS
  let ρ : Choice R → (S → Label) := fun y r => y r
  have hinj : Set.InjOn ρ (L.fill v P x) := by
    intro y hy z hz e
    funext r
    by_cases hr : r ∈ S
    · exact congrFun e ⟨r, hr⟩
    · have m : r ∈ Sᶜ ∪ P := mem_union_left _ (mem_compl.mpr hr)
      rw [(mem_cell.mp (mem_coe.mp hy)).2 r m, (mem_cell.mp (mem_coe.mp hz)).2 r m]
  rw [← card_image_of_injOn hinj]
  have hu : Fintype.card (S → Label) = 4 ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨h1, h2⟩ := h.star_le v
  have hSc : S.card ≤ (L.star v).card + 1 := card_insert_le _ _
  by_cases h3 : 3 ≤ (L.star v).card
  · obtain ⟨B, hB, e⟩ := h2 h3
    have m1 : 1 ∈ L.dix B := mem_dix.mpr (.inl ⟨hB, by simp⟩)
    have hadj : G.adj (L.d B 1) (L.lab B 1) := (h.d_three B hB 1 m1 1).mpr (by decide)
    have r1 : B ∈ S := by rw [hS, e]; exact mem_insert_self _ _
    have r2 : (L.d B 1).1 ∈ S := by rw [hS, e]; exact mem_insert_of_mem (mem_image.mpr ⟨1, m1, rfl⟩)
    have hne : (L.d B 1).1 ≠ B := G.cross hadj
    let z : S → Label := fun r => if r.1 = B then L.σ B 1 else (L.d B 1).2
    have hz : z ∉ (L.fill v P x).image ρ := by
      intro hz
      obtain ⟨y, hy, ey⟩ := mem_image.mp hz
      have e1 : y B = L.σ B 1 := by have := congrFun ey ⟨B, r1⟩; simpa [ρ, z] using this
      have e2 : y (L.d B 1).1 = (L.d B 1).2 := by
        have := congrFun ey ⟨_, r2⟩; simpa [ρ, z, hne] using this
      have := (mem_cell.mp hy).1 (L.d B 1).1 B
      rw [e1, e2] at this
      exact this hadj
    refine lt_of_lt_of_le (card_lt_univ_of_notMem hz) ?_
    rw [hu]
    calc 4 ^ S.card ≤ 4 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num
  · refine lt_of_le_of_lt (card_le_univ _) ?_
    rw [hu]
    calc 4 ^ S.card ≤ 4 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < 256 := by norm_num

/-! ## The cell -/

theorem sum_fibre {α : Type} (K : Finset α) (g : α → ℕ) {N : ℕ}
    (hg : ∀ y ∈ K, g y < N) (f : ℕ → ℕ) :
    ∑ y ∈ K, f (g y) = ∑ i ∈ range N, (K.filter fun y => g y = i).card * f i := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := range N) fun y hy => mem_range.mpr (hg y hy)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2], sum_const, smul_eq_mul]

/-- The packed cell: the number of fillings with the selected label, and the total weight. -/
theorem Good.cell_val (h : L.Good) (x : Choice R) (A : R) (P : Finset R) {r : ℕ} (hr : r < 13) :
    L.cellOf (A, x A) P x / Nat.pow 256 11 =
      ((L.fill (A, x A) P x).filter fun y => y A = x A).card ∧
    dot (WEIGHT.getD r []) (L.cellOf (A, x A) P x % Nat.pow 256 11) = ∑ y ∈ L.fill (A, x A) P x,
      wt r (state G y A) := by
  set K := L.fill (A, x A) P x with hK
  have hl : ∀ y ∈ K, Legal G y := fun y hy => (mem_cell.mp hy).1
  have hg : ∀ y ∈ K, state G y A - 1 < 11 := fun y hy => by
    have := state_range (hl y hy) univ A
    change 0 < state G y A ∧ state G y A < 12 at this
    omega
  let n : ℕ → ℕ := fun i => (K.filter fun y => state G y A - 1 = i).card
  have hn : ∀ i, n i < 256 := fun i => lt_of_le_of_lt (card_filter_le _ _) (h.fill_lt _ _ _)
  have e : L.cellOf (A, x A) P x = ∑ i ∈ range 11,
      n i * 256 ^ i + 256 ^ 11 * (K.filter fun y => y A = x A).card := by
    unfold cellOf
    rw [sum_add_distrib]
    congr 1
    · exact sum_fibre K (fun y => state G y A - 1) hg fun i => 256 ^ i
    · rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
      exact congrArg (fun z => 256 ^ 11 * z) (congrArg card (filter_congr fun y _ => Iff.rfl))
  have hlt := digits_lt (b := 256) (by norm_num) 11 n hn
  have hp : 0 < 256 ^ 11 := by norm_num
  change _ / 256 ^ 11 = _ ∧ dot _ (_ % 256 ^ 11) = _
  rw [e]
  refine ⟨by rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, zero_add], ?_⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hlen := weight_len r hr
  have hd := dot_eq (WEIGHT.getD r []) n hn
  rw [hlen] at hd
  rw [hd]
  exact (sum_fibre K (fun y => state G y A - 1) hg fun i => (WEIGHT.getD r []).getD i 0).symm

/-! ## The volumes -/

/-- The volume of the transfers through row `j` whose other state is `s`, in sixths. -/
def nv (L : Layout G) (x : Choice R) (A j : R) (s : ℕ) : ℕ :=
  ∑ w ∈ L.alts x j, if ¬ ((free G x A).card = 1 ↔ (free G (L.sw x j w) A).card = 1) ∧
    state G (L.sw x j w) A = s then
    6 / (L.alts x j).card else 0

theorem state_sw {x : Choice R} (hx : Legal G x) {j : R} {w : Label} (hw : w ∈ L.alts x j) (A : R) :
    state G (L.sw x j w) A < 12 :=
  (state_range (legal_upd hx (mem_erase.mp hw).2) univ A).2

theorem massOf_eq {x : Choice R} (hx : Legal G x) (A j : R) : L.massOf x A j = ∑ s ∈ range 12,
    L.nv x A j s * 64 ^ s := by
  unfold massOf nv
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hs := mem_range.mpr (state_sw hx hw A)
  by_cases hc : (free G x A).card = 1 ↔ (free G (L.sw x j w) A).card = 1
  · rw [ite_eq_left hc]
    exact (sum_eq_zero fun s _ => by rw [ite_eq_right fun e => e.1 hc, zero_mul]).symm
  · rw [ite_eq_right hc, sum_eq_single_of_mem _ hs fun s _ hne => by
      rw [ite_eq_right fun e => hne e.2.symm, zero_mul], ite_eq_left ⟨hc, rfl⟩]

/-- The volume through one row is at most one, and none without a change. -/
theorem nv_sum {x : Choice R} (_hx : Legal G x) (A j : R) :
    ∑ s ∈ range 12, L.nv x A j s ≤ if L.Mov x A j then 6 else 0 := by
  unfold nv
  rw [sum_comm]
  by_cases hM : L.Mov x A j
  · rw [ite_eq_left hM]
    calc _ ≤ ∑ _w ∈ L.alts x j, 6 / (L.alts x j).card := sum_le_sum fun w _ => by
          by_cases hc : ¬ ((free G x A).card = 1 ↔ (free G (L.sw x j w) A).card = 1)
          · simp only [hc, not_false_eq_true, true_and]
            rw [sum_ite_eq]
            split_ifs
            · exact le_refl _
            · exact Nat.zero_le _
          · simp only [hc, false_and, ite_false, sum_const_zero]; exact Nat.zero_le _
      _ = (L.alts x j).card * (6 / (L.alts x j).card) := by rw [sum_const, smul_eq_mul]
      _ ≤ 6 := Nat.mul_div_le _ _
  · rw [ite_eq_right hM]
    refine le_of_eq (sum_eq_zero fun w hw => sum_eq_zero fun s _ => ?_)
    rw [ite_eq_right fun e => hM ⟨w, hw, e.1⟩]

theorem nv_le {x : Choice R} (hx : Legal G x) (A j : R) {s : ℕ} (hs : s < 12) :
    L.nv x A j s ≤ 6 := by
  have h1 := single_le_sum (f := L.nv x A j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hs)
  have h2 := nv_sum (L := L) hx A j
  split_ifs at h2 <;> omega

theorem six_div {n : ℕ} (h : n ≤ 3) (h0 : 0 < n) : ((6 / n : ℕ) : ℝ) = 6 / n := by
  interval_cases n <;> norm_num

/-- The flux through a row as a sum over the other states. -/
theorem flux_eq {x : Choice R} (hx : Legal G x) (A j : R) (f k : ℕ → ℕ → ℝ) : L.flux x A j f k =
    ∑ s ∈ range 12,
      (L.nv x A j s : ℝ) / 6 *
      (if (free G x A).card = 1 then f (state G x A) s else k s (state G x A)) := by
  have hn : (L.alts x j).card ≤ 3 := by
    unfold alts
    rw [card_erase_of_mem (self_free hx j)]
    have := free_card_le (G := G) x j
    omega
  unfold flux nv
  simp only [Nat.cast_sum, sum_div, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hs := mem_range.mpr (state_sw hx hw A)
  have h6 := six_div hn (card_pos.mpr ⟨w, hw⟩)
  by_cases hc : (free G x A).card = 1 ↔ (free G (L.sw x j w) A).card = 1
  · rw [sum_eq_zero fun s _ => by rw [ite_eq_right fun e => e.1 hc]; simp]
    by_cases h1 : (free G x A).card = 1
    · rw [ite_eq_right fun e => e.2 (hc.mp h1), ite_eq_right fun e => e.1 h1, zero_div]
    · rw [ite_eq_right fun e => h1 e.1, ite_eq_right fun e => h1 (hc.mpr e.2), zero_div]
  · rw [sum_eq_single_of_mem _ hs fun s _ hne => by rw [ite_eq_right fun e => hne e.2.symm]; simp]
    have e6 : (if ¬ ((free G x A).card = 1 ↔ (free G (L.sw x j w) A).card = 1) ∧
        state G (L.sw x j w) A = state G (L.sw x j w) A then
      6 / (L.alts x j).card else 0) = 6 / (L.alts x j).card := ite_eq_left ⟨hc, rfl⟩
    rw [e6, h6]
    by_cases h1 : (free G x A).card = 1
    · have h2 : (free G (L.sw x j w) A).card ≠ 1 := fun e => hc ⟨fun _ => e, fun _ => h1⟩
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]; ring
    · have h2 : (free G (L.sw x j w) A).card = 1 := by
        by_contra e; exact hc ⟨fun e' => absurd e' h1, fun e' => absurd e' e⟩
      rw [ite_eq_right fun e => h1 e.1, ite_eq_left ⟨h1, h2⟩, ite_eq_right h1]; ring

end DegreeTwo.Entropy.Layout
