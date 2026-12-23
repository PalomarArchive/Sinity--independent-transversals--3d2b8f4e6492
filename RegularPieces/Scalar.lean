module

public import RegularPieces.Poly

@[expose] public section

/-!
# The scalar inequality

`Qz`, `Qm`, `Qo` are concave polynomials (`Poly.lean`) below the vertex functions at loop-free
probability `q = 0, 13/18, 1`; between these values the vertex function is linear in `q`. The
coefficients come from a linear program; everything about them is checked here in rational
arithmetic. `scalar` is the inequality for one row.
-/

noncomputable section
open Polynomial Finset
namespace RegularPieces

/-- A polynomial of degree five without constant term. -/
def quint (a b c d e : ℝ) : ℝ[X] := C a * X + C b * X ^ 2 + C c * X ^ 3 + C d * X ^ 4 + C e * X ^ 5

theorem quint_eval (a b c d e x : ℝ) :
    (quint a b c d e).eval x = a * x + b * x ^ 2 + c * x ^ 3 + d * x ^ 4 + e * x ^ 5 := by
  simp [quint]

theorem quint_fall (a b c d e : ℝ) (k : ℕ) : fall (quint a b c d e) k =
    a * k + b * (k * (k - 1)) + c * (k * (k - 1) * (k - 2)) +
      d * (k * (k - 1) * (k - 2) * (k - 3)) +
      e * (k * (k - 1) * (k - 2) * (k - 3) * (k - 4)) := by
  have h1 : (X : ℝ[X]) = monomial 1 1 := rfl
  have h2 : ∀ n, (X : ℝ[X]) ^ n = monomial n 1 := fun n => X_pow_eq_monomial n
  simp only [quint, fall_add, fall_C_mul, h2, fall_monomial]
  rw [h1, fall_monomial]
  simp only [desc_succ, Nat.descFactorial_zero]
  push_cast
  ring

/-- The polynomial at `q = 0`. -/
def Qz : ℝ[X] := quint (40517 / 100000) (-29371 / 500000) (5309 / 625000) (-44407 / 50000000)
    (-13491 / 1000000000)

theorem Qz_conc : Conc Qz := by
  refine conc_of fun k => ?_
  simp only [Qz, quint_fall]
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k <;> norm_num
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 : (0 : ℝ) ≤ (229987 / 2500000) + (2881713 / 50000000) * t +
        (86847 / 6250000) * (t : ℝ) ^ 2 + (13491 / 50000000) * (t : ℝ) ^ 3 := by positivity
    push_cast
    linear_combination h0

/-- The polynomial at `q = 13/18`. -/
def Qm : ℝ[X] := quint (36263 / 100000) (-1699 / 1000000) (-7559 / 625000) (307267 / 100000000)
    (-333037 / 1000000000)

theorem Qm_conc : Conc Qm := by
  refine conc_of fun k => ?_
  simp only [Qm, quint_fall]
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k <;> norm_num
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 : (0 : ℝ) ≤ (17771 / 625000) + (2688641 / 50000000) * t +
        (1076421 / 25000000) * (t : ℝ) ^ 2 + (333037 / 50000000) * (t : ℝ) ^ 3 := by positivity
    push_cast
    linear_combination h0

/-- The polynomial at `q = 1`. -/
def Qo : ℝ[X] := quint (34627 / 100000) (-1 / 50000) (-34313 / 5000000) (28371 / 25000000)
    (-17509 / 200000000)

theorem Qo_conc : Conc Qo := by
  refine conc_of fun k => ?_
  simp only [Qo, quint_fall]
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k <;> norm_num
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 : (0 : ℝ) ≤ (48263 / 1250000) + (45259 / 50000000) * t +
        (92409 / 12500000) * (t : ℝ) ^ 2 + (17509 / 10000000) * (t : ℝ) ^ 3 := by positivity
    push_cast
    linear_combination h0

/-- `ψ (1 - p)`, rounded up. -/
def U (p : ℝ) : ℝ := 3863 / 10000 * p - 794 / 10000 * p ^ 2

/-- `log (1 + 3 p / 10)`, rounded down. -/
def lg (p : ℝ) : ℝ :=
  3 / 10 * p - (3 / 10 * p) ^ 2 / 2 + (3 / 10 * p) ^ 3 / 3 - (3 / 10 * p) ^ 4 / 4

/-- What a row must supply, times `1 + 3 p / 10`. -/
def need (p v w : ℝ) : ℝ :=
  (1403 / 5000) * (w * (1 + 3 / 10 * p) - 13 / 10 * p) +
    (631 / 10000) * ((v - p) * (1 + 3 / 10 * p)) +
    (U p - lg p) * (1 + 3 / 10 * p) + 13 / 10 * p * (26237 / 100000)

theorem need_zero {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : need t 0 0 ≤ 0 := by
  have key : ∀ s : ℝ, 0 ≤ s → 0 ≤ (499 / 1000000) * (t ^ 1 * s ^ 5) +
    (5987 / 200000) * (t ^ 2 * s ^ 4) +
    (13407 / 100000) * (t ^ 3 * s ^ 3) +
    (45653 / 200000) * (t ^ 4 * s ^ 2) +
    (68383 / 400000) * (t ^ 5 * s ^ 1) +
    (94653 / 2000000) * (t ^ 6 * s ^ 0) := fun s hs => by
    positivity
  unfold need U lg
  linear_combination key (1 - t) (by linarith)

theorem vertex01 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    need (2 / 3 * t) (1 + (2 / 3 * t)) (1 + (2 / 3 * t)) ≤
      (1 + 3 / 10 * (2 / 3 * t) - 9 / 5 * (2 / 3 * t)) * Qz.eval (1 + (2 / 3 * t)) +
        9 / 5 * (2 / 3 * t) * Qm.eval (1 + (2 / 3 * t)) := by
  have key : ∀ s : ℝ, 0 ≤ s → 0 ≤ (10320769 / 1000000000) * (t ^ 0 * s ^ 6) +
    (579311719 / 15000000000) * (t ^ 1 * s ^ 5) +
    (35958413 / 750000000) * (t ^ 2 * s ^ 4) +
    (21729317 / 900000000) * (t ^ 3 * s ^ 3) +
    (43953793 / 3240000000) * (t ^ 4 * s ^ 2) +
    (10199801 / 648000000) * (t ^ 5 * s ^ 1) +
    (2145769 / 324000000) * (t ^ 6 * s ^ 0) := fun s hs => by
    positivity
  simp only [need, U, lg, Qz, Qm, quint_eval]
  linear_combination key (1 - t) (by linarith)

theorem vertex02 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    need (2 / 3 * t) (1 + (2 / 3 * t)) (13 / 10 * (1 + (2 / 3 * t))) ≤
      (1 + 3 / 10 * (2 / 3 * t) - 9 / 5 * (2 / 3 * t)) * Qz.eval (13 / 10 * (1 + (2 / 3 * t))) +
        9 / 5 * (2 / 3 * t) * Qm.eval (13 / 10 * (1 + (2 / 3 * t))) := by
  have key : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1564250900737 / 100000000000000) * (t ^ 0 * s ^ 6) +
    (102644610899587 / 1500000000000000) * (t ^ 1 * s ^ 5) +
    (893710111441 / 7500000000000) * (t ^ 2 * s ^ 4) +
    (2105376894197 / 18000000000000) * (t ^ 3 * s ^ 3) +
    (5276850474341 / 64800000000000) * (t ^ 4 * s ^ 2) +
    (107308686533 / 2592000000000) * (t ^ 5 * s ^ 1) +
    (67194599579 / 6480000000000) * (t ^ 6 * s ^ 0) := fun s hs => by
    positivity
  simp only [need, U, lg, Qz, Qm, quint_eval]
  linear_combination key (1 - t) (by linarith)

theorem vertex11 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    need (2 / 3 + t / 3) (1 + (2 / 3 + t / 3)) (1 + (2 / 3 + t / 3)) ≤
      18 / 5 * (1 - (2 / 3 + t / 3)) * Qm.eval (1 + (2 / 3 + t / 3)) +
      (18 / 5 * (13 / 10 * (2 / 3 + t / 3)) - 13 / 5 * (1 + 3 / 10 * (2 / 3 + t / 3))) * Qo.eval
        (1 + (2 / 3 + t / 3)) := by
  have key : ∀ s : ℝ, 0 ≤ s → 0 ≤ (2145769 / 324000000) * (t ^ 0 * s ^ 6) +
    (113378999 / 3888000000) * (t ^ 1 * s ^ 5) +
    (167260327 / 3240000000) * (t ^ 2 * s ^ 4) +
    (10954099 / 225000000) * (t ^ 3 * s ^ 3) +
    (4011689 / 140625000) * (t ^ 4 * s ^ 2) +
    (42835507 / 3750000000) * (t ^ 5 * s ^ 1) +
    (124813 / 50000000) * (t ^ 6 * s ^ 0) := fun s hs => by
    positivity
  simp only [need, U, lg, Qm, Qo, quint_eval]
  linear_combination key (1 - t) (by linarith)

theorem vertex12 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    need (2 / 3 + t / 3) (1 + (2 / 3 + t / 3)) (13 / 10 * (1 + (2 / 3 + t / 3))) ≤
      18 / 5 * (1 - (2 / 3 + t / 3)) * Qm.eval (13 / 10 * (1 + (2 / 3 + t / 3))) +
      (18 / 5 * (13 / 10 * (2 / 3 + t / 3)) - 13 / 5 * (1 + 3 / 10 * (2 / 3 + t / 3))) * Qo.eval
        (13 / 10 * (1 + (2 / 3 + t / 3))) := by
  have key : ∀ s : ℝ, 0 ≤ s → 0 ≤ (67194599579 / 6480000000000) * (t ^ 0 * s ^ 6) +
    (724356477563 / 15552000000000) * (t ^ 1 * s ^ 5) +
    (5394318699059 / 64800000000000) * (t ^ 2 * s ^ 4) +
    (685328652293 / 9000000000000) * (t ^ 3 * s ^ 3) +
    (880599864803 / 22500000000000) * (t ^ 4 * s ^ 2) +
    (2282438553623 / 187500000000000) * (t ^ 5 * s ^ 1) +
    (13427831339 / 6250000000000) * (t ^ 6 * s ^ 0) := fun s hs => by
    positivity
  simp only [need, U, lg, Qm, Qo, quint_eval]
  linear_combination key (1 - t) (by linarith)

theorem quint_zero (a b c d e : ℝ) : (quint a b c d e).eval 0 = 0 := by simp [quint_eval]

/-- From the corners to all `v ≤ w ≤ 13 v / 10`, `v ≤ 1 + p`. -/
theorem corners {p v w x y : ℝ} {q r : ℝ[X]} (hq : Conc q) (hr : Conc r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (h0 : need p 0 0 ≤ x * q.eval 0 + y * r.eval 0)
    (h1 : need p (1 + p) (1 + p) ≤ x * q.eval (1 + p) + y * r.eval (1 + p))
    (h2 : need p (1 + p) (13 / 10 * (1 + p)) ≤
      x * q.eval (13 / 10 * (1 + p)) + y * r.eval (13 / 10 * (1 + p)))
    (hv : 0 ≤ v) (hv1 : v ≤ 1 + p) (hvw : v ≤ w) (hw : w ≤ 13 / 10 * v) :
    need p v w ≤ x * q.eval w + y * r.eval w := by
  -- two points and a convex combination
  have mix : ∀ (a b v0 v1 w0 w1 : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → 0 ≤ w0 → 0 ≤ w1 →
      need p v0 w0 ≤ x * q.eval w0 + y * r.eval w0 → need p v1 w1 ≤ x * q.eval w1 + y * r.eval w1 →
      need p (a * v0 + b * v1) (a * w0 + b * w1) ≤
        x * q.eval (a * w0 + b * w1) + y * r.eval (a * w0 + b * w1) := by
    intro a b v0 v1 w0 w1 ha hb hab hw0 hw1 e0 e1
    have c1 := hq.concaveOn.2 (x := w0) (y := w1) hw0 hw1 ha hb hab
    have c2 := hr.concaveOn.2 (x := w0) (y := w1) hw0 hw1 ha hb hab
    simp only [smul_eq_mul] at c1 c2
    have d1 := mul_le_mul_of_nonneg_left c1 hx
    have d2 := mul_le_mul_of_nonneg_left c2 hy
    have e0' := mul_le_mul_of_nonneg_left e0 ha
    have e1' := mul_le_mul_of_nonneg_left e1 hb
    have e : need p (a * v0 + b * v1) (a * w0 + b * w1) = a * need p v0 w0 + b * need p v1 w1 := by
      obtain rfl : a = 1 - b := by linarith
      unfold need
      ring
    rw [e]
    linarith
  have mono : ∀ v', v ≤ v' → need p v w ≤ need p v' w := by
    intro v' h
    have h3 : (v - p) * (1 + 3 / 10 * p) ≤ (v' - p) * (1 + 3 / 10 * p) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    unfold need
    linarith
  have hV : 0 < 1 + p := by linarith
  rcases le_total w (1 + p) with h | h
  · refine (mono w hvw).trans ?_
    have := mix (1 - w / (1 + p)) (w / (1 + p)) 0 (1 + p) 0 (1 + p)
      (by rw [sub_nonneg, div_le_one hV]; exact h) (div_nonneg (hv.trans hvw) hV.le) (by ring)
      le_rfl hV.le h0 h1
    rwa [mul_zero, zero_add, div_mul_cancel₀ _ hV.ne'] at this
  · refine (mono (1 + p) hv1).trans ?_
    have hz : 0 ≤ (w - (1 + p)) / (3 / 10 * (1 + p)) := div_nonneg (by linarith) (by linarith)
    have := mix (1 - (w - (1 + p)) / (3 / 10 * (1 + p))) ((w - (1 + p)) / (3 / 10 * (1 + p)))
      (1 + p) (1 + p) (1 + p) (13 / 10 * (1 + p))
      (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) hz (by ring) hV.le
        (by linarith) h1 h2
    have e1 : (1 - (w - (1 + p)) / (3 / 10 * (1 + p))) * (1 + p) +
        (w - (1 + p)) / (3 / 10 * (1 + p)) * (1 + p) = 1 + p := by ring
    have e2 : (1 - (w - (1 + p)) / (3 / 10 * (1 + p))) * (1 + p) +
        (w - (1 + p)) / (3 / 10 * (1 + p)) * (13 / 10 * (1 + p)) = w := by
      field_simp
      ring
    rwa [e1, e2] at this

/-- **The scalar inequality.** Here `e0` and `e1` stand for the means of the two vertex
functions. -/
theorem scalar {p v w e0 e1 : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1 + p)
    (hvw : v ≤ w) (hw : w ≤ 13 / 10 * v) (h0 : Qz.eval w ≤ e0)
    (hm : Qm.eval w ≤ 5 / 18 * e0 + 13 / 18 * e1) (h1 : Qo.eval w ≤ e1) :
    need p v w ≤ (1 - p) * e0 + 13 / 10 * p * e1 := by
  have z : ∀ x y : ℝ, need p 0 0 ≤ x * Qm.eval 0 + y * Qo.eval 0 ∧
      need p 0 0 ≤ x * Qz.eval 0 + y * Qm.eval 0 := by
    intro x y
    simp only [Qz, Qm, Qo, quint_zero, mul_zero, add_zero, and_self]
    exact need_zero hp hp1
  rcases le_total p (2 / 3) with h | h
  · have hx : 0 ≤ 1 + 3 / 10 * p - 9 / 5 * p := by linarith
    have hy : 0 ≤ 9 / 5 * p := by linarith
    have a1 := vertex01 (t := 3 / 2 * p) (by linarith) (by linarith)
    have a2 := vertex02 (t := 3 / 2 * p) (by linarith) (by linarith)
    rw [show 2 / 3 * (3 / 2 * p) = p by ring] at a1 a2
    refine (corners Qz_conc Qm_conc hx hy hp (z _ _).2 a1 a2 hv hv1 hvw hw).trans ?_
    linarith [mul_le_mul_of_nonneg_left h0 hx, mul_le_mul_of_nonneg_left hm hy]
  · have hx : 0 ≤ 18 / 5 * (1 - p) := by linarith
    have hy : 0 ≤ 18 / 5 * (13 / 10 * p) - 13 / 5 * (1 + 3 / 10 * p) := by linarith
    have a1 := vertex11 (t := 3 * p - 2) (by linarith) (by linarith)
    have a2 := vertex12 (t := 3 * p - 2) (by linarith) (by linarith)
    rw [show 2 / 3 + (3 * p - 2) / 3 = p by ring] at a1 a2
    refine (corners Qm_conc Qo_conc hx hy hp (z _ _).1 a1 a2 hv hv1 hvw hw).trans ?_
    linarith [mul_le_mul_of_nonneg_left hm hx, mul_le_mul_of_nonneg_left h1 hy]

end RegularPieces
