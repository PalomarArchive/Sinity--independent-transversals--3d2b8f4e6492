module

public import Transversals.SparseAPI

@[expose] public section

/-! Schedule the largest remaining color class and count disjoint completions. -/
namespace Transversals.Sparse
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {G : SimpleGraph (V n d)} {c : Fin n → Fin K}

theorem slots_lower (d : ℕ) {j : ℕ} (hj : j ≤ K) :
    98 * (d:ℝ)/100 ≤ slots d j := by
  have hp : 0 ≤ loss d := by unfold loss K; positivity
  have ha : ((j * ⌊loss d⌋₊ : ℕ) : ℝ) ≤ (K:ℝ) * loss d := by
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hj) (Nat.floor_le hp) (by positivity) (by positivity)
  have hb : 2*d ≤ 2*d - j*⌊loss d⌋₊ + j*⌊loss d⌋₊ := by omega
  have hc : ((2*d : ℕ):ℝ) ≤ (slots d j : ℝ) + ↑(j*⌊loss d⌋₊ : ℕ) := by
    unfold slots
    exact_mod_cast hb
  unfold loss K at ha hc
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hc ha
  linarith

def pending (c : Fin n → Fin K) (R : Finset (Fin K)) :=
  univ.filter fun i => c i ∈ R

private lemma card_pending (c : Fin n → Fin K) (R : Finset (Fin K)) :
    (pending c R).card = ∑ k ∈ R, (block c k).card := by
  have hu : pending c R = R.biUnion (block c) := by
    ext i
    simp [pending, block]
  rw [hu, card_biUnion]
  intro k hk l hl hkl
  refine disjoint_left.mpr ?_
  intro i hik hil
  exact hkl ((mem_filter.mp hik).2.symm.trans (mem_filter.mp hil).2)

private lemma card_pending_erase (c : Fin n → Fin K) (R : Finset (Fin K)) {k} (hk : k ∈ R) :
    (pending c (R.erase k)).card + (block c k).card = (pending c R).card := by
  rw [card_pending, card_pending, sum_erase_add _ _ hk]

private lemma largest (c : Fin n → Fin K) (R : Finset (Fin K)) (hr : R.Nonempty) :
    ∃ k ∈ R, (pending c R).card ≤ R.card * (block c k).card := by
  obtain ⟨k,hk,hm⟩ := R.exists_max_image (fun k => (block c k).card) hr
  refine ⟨k,hk,?_⟩
  rw [card_pending]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hm

/-- Abstract the two finite inequalities from the scheduling induction. -/
def Growth (G : SimpleGraph (V n d)) (c : Fin n → Fin K) : Prop :=
  ∀ {j : ℕ} {X : State n d} {R : Finset (Fin K)} {k : Fin K} {B : ℝ},
  X ∈ allStates G → (∀ i, i ∈ rows X ↔ c i ∉ R) →
  (∀ i, c i ∈ R → slots d j ≤ (palettes G X i).card) →
  k ∈ R → Step G (block c k) (slots d j) → 0 ≤ B →
  (∀ Y : State n d, Y ∈ allStates G → (∀ i, i ∈ rows Y ↔ c i ∉ R.erase k) →
    (∀ i, c i ∈ R.erase k → slots d (j+1) ≤ (palettes G Y i).card) →
    B ≤ (completions G Y).card) →
  factor d j ^ (block c k).card * B ≤ (completions G X).card

def Payoff (d : ℕ) : Prop :=
  ∀ {j m b : ℕ}, j < K → b ≤ m → m ≤ (K-j)*b →
  Real.exp (spread d j * m) ≤ factor d j ^ b * Real.exp (spread d (j+1) * ((m-b:ℕ):ℝ))

theorem schedule (step : ∀ j, j < K → ∀ k, Step G (block c k) (slots d j))
    (grow : Growth G c) (rate : Payoff d)
    (R : Finset (Fin K)) (j : ℕ) (hj : j + R.card = K)
    (X : State n d) (hx : X ∈ allStates G)
    (hr : ∀ i, i ∈ rows X ↔ c i ∉ R)
    (hp : ∀ i, c i ∈ R → slots d j ≤ (palettes G X i).card) :
    Real.exp (spread d j * (pending c R).card) ≤ (completions G X).card := by
  induction R using Finset.strongInductionOn generalizing j X with
  | _ R ih =>
    by_cases hR : R.Nonempty
    · obtain ⟨k,hk,hm⟩ := largest c R hR
      have hjl : j < K := by have := card_pos.mpr hR; omega
      have he := card_pending_erase c R hk
      have h1 : (block c k).card ≤ (pending c R).card := by omega
      have h2 : (pending c R).card ≤ (K-j) * (block c k).card := by
        rw [show K-j = R.card by omega]
        exact hm
      refine (rate hjl h1 h2).trans ?_
      rw [show (pending c R).card - (block c k).card = (pending c (R.erase k)).card by omega]
      refine grow hx hr hp hk (step j hjl k) (Real.exp_pos _).le ?_
      intro Y hy hry hpy
      exact ih (R.erase k) (erase_ssubset hk) (j+1)
        (by rw [card_erase_of_mem hk]; omega) Y hy hry hpy
    · have h0 := not_nonempty_iff_eq_empty.mp hR
      subst R
      have hrows : rows X = univ := by ext i; simp [hr i]
      have hc : X.card = n := by
        have hh := congrArg Finset.card hrows
        rwa [rows,card_image_of_injOn ((allStates_closed G).inj X hx), card_univ,
          Fintype.card_fin] at hh
      have hX : X ∈ completions G X := mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hc⟩,Subset.rfl⟩
      have hC : 1 ≤ (completions G X).card := card_pos.mpr ⟨X,hX⟩
      simp only [card_pending,sum_empty,Nat.cast_zero,mul_zero,Real.exp_zero]
      exact_mod_cast hC

theorem count_of_schedule (step : ∀ j, j < K → ∀ k, Step G (block c k) (slots d j))
    (grow : Growth G c) (rate : Payoff d) :
    Real.exp (spread d 0 * n) ≤ (full (allStates G)).card := by
  have hh := schedule step grow rate univ 0 (by simp) ∅
    (by simp [allStates]) (by simp [rows]) (by simp [slots,palettes,Free])
  simpa [pending,completions] using hh
end
end Transversals.Sparse
