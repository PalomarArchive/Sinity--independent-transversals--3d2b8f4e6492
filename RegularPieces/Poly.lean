module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

@[expose] public section

/-!
# Concave polynomials of a sum of independent indicators

For a polynomial `q = ∑ c m X ^ m` let `fall q k = ∑ c m k (k-1) ... (k-m+1)`. If `fall q` is
concave on the natural numbers, then replacing one indicator at a time bounds its mean at a sum of
independent indicators from below by the value of `q` at the mean of the sum (`step` is one
replacement).
-/

noncomputable section
open Polynomial Finset
namespace RegularPieces

/-- `q` with powers replaced by falling factorials. -/
def fall (q : ℝ[X]) (k : ℕ) : ℝ := q.sum fun m c => c * (k.descFactorial m : ℝ)

theorem fall_add (q r : ℝ[X]) (k : ℕ) : fall (q + r) k = fall q k + fall r k :=
  sum_add_index _ _ _ (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem fall_monomial (m : ℕ) (c : ℝ) (k : ℕ) :
    fall (monomial m c) k = c * (k.descFactorial m : ℝ) := sum_monomial_index _ _ (zero_mul _)

theorem fall_C_mul (c : ℝ) (q : ℝ[X]) (k : ℕ) : fall (C c * q) k = c * fall q k := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, fall_add, fall_add, hp, hq, mul_add]
  | monomial m a => rw [C_mul_monomial, fall_monomial, fall_monomial, mul_assoc]

theorem desc_succ (k m : ℕ) :
    (k.descFactorial (m + 1) : ℝ) = ((k : ℝ) - m) * (k.descFactorial m : ℝ) := by
  rw [Nat.descFactorial_succ]
  rcases le_or_gt m k with h | h
  · push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.descFactorial_of_lt h]
    simp

theorem fall_succ (q : ℝ[X]) (k : ℕ) : fall q (k + 1) = fall q k + fall (derivative q) k := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, fall_add, fall_add, fall_add, hp, hq]; ring
  | monomial m a =>
    rw [derivative_monomial, fall_monomial, fall_monomial, fall_monomial]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_descFactorial_succ, desc_succ, Nat.add_sub_cancel]
      push_cast
      ring

theorem fall_zero (q : ℝ[X]) : fall q 0 = q.eval 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [fall_add, eval_add, hp, hq]
  | monomial m a =>
    rw [fall_monomial, eval_monomial]
    cases m <;> simp

theorem hasSum_desc (w : ℝ) (m : ℕ) :
    HasSum (fun k : ℕ => (k.descFactorial m : ℝ) * (w ^ k / k.factorial)) (w ^ m * Real.exp w) := by
  have h : HasSum (fun k : ℕ => w ^ k / (k.factorial : ℝ)) (Real.exp w) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  rw [← hasSum_nat_add_iff' m]
  have h0 : ∑ i ∈ range m, ((i.descFactorial m : ℝ) * (w ^ i / i.factorial)) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.descFactorial_of_lt (mem_range.mp hi)]; simp
  rw [h0, sub_zero]
  refine (h.mul_left (w ^ m)).congr_fun fun k => ?_
  have h1 : ((k + m).factorial : ℝ) = k.factorial * ((k + m).descFactorial m : ℝ) := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_left m k)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this.symm
  have h2 : ((k + m).descFactorial m : ℝ) ≠ 0 := by
    have : 0 < (k + m).descFactorial m := Nat.descFactorial_pos.mpr (Nat.le_add_left m k)
    exact_mod_cast this.ne'
  have h3 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [h1, pow_add]
  field_simp

theorem hasSum_fall (q : ℝ[X]) (w : ℝ) :
    HasSum (fun k : ℕ => fall q k * (w ^ k / k.factorial)) (q.eval w * Real.exp w) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [fall_add, eval_add, add_mul]
    exact hp.add hq
  | monomial m a =>
    simp only [fall_monomial, eval_monomial, mul_assoc]
    exact (hasSum_desc w m).mul_left a

theorem eval_nonpos {q : ℝ[X]} (h : ∀ k, fall q k ≤ 0) {w : ℝ} (hw : 0 ≤ w) : q.eval w ≤ 0 := by
  have := (hasSum_fall q w).nonpos fun k => mul_nonpos_of_nonpos_of_nonneg (h k) (by positivity)
  exact nonpos_of_mul_nonpos_left this (Real.exp_pos w)

/-- `fall q` is concave on the natural numbers. -/
def Conc (q : ℝ[X]) : Prop := ∀ k, fall (derivative (derivative q)) k ≤ 0

theorem Conc.antitone {q : ℝ[X]} (h : Conc q) :
    AntitoneOn (fun x => (derivative q).eval x) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (Polynomial.continuous (derivative q)).continuousOn
    (Polynomial.differentiable (derivative q)).differentiableOn fun x hx => ?_
  rw [Polynomial.deriv]
  rw [interior_Ici] at hx
  exact eval_nonpos h (le_of_lt hx)

theorem Conc.concaveOn {q : ℝ[X]} (h : Conc q) : ConcaveOn ℝ (Set.Ici 0) fun x => q.eval x := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (Polynomial.continuous q).continuousOn
    (Polynomial.differentiable q).differentiableOn ?_
  have : deriv (fun x => q.eval x) = fun x => (derivative q).eval x :=
    funext fun x => Polynomial.deriv q
  rw [this]
  exact h.antitone.mono interior_subset

theorem Conc.tangent {q : ℝ[X]} (h : Conc q) {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) :
    q.eval (w + r) ≤ q.eval w + r * (derivative q).eval w := by
  have := (convex_Icc w (w + r)).image_sub_le_mul_sub_of_deriv_le (f := fun x => q.eval x)
    (Polynomial.continuous q).continuousOn (Polynomial.differentiable q).differentiableOn
    (C := (derivative q).eval w)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [Polynomial.deriv]
      exact h.antitone hw (hw.trans hx.1.le) hx.1.le)
    w ⟨le_rfl, by linarith⟩ (w + r) ⟨by linarith, le_rfl⟩ (by linarith)
  linarith

/-- The polynomial after averaging over one indicator of mean `r`. -/
def shift (r : ℝ) (q : ℝ[X]) : ℝ[X] := q + C r * derivative q

theorem fall_shift (r : ℝ) (q : ℝ[X]) (k : ℕ) :
    fall (shift r q) k = (1 - r) * fall q k + r * fall q (k + 1) := by
  rw [shift, fall_add, fall_C_mul, fall_succ]
  ring

theorem Conc.shift {q : ℝ[X]} (h : Conc q) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Conc (shift r q) := by
  intro k
  have e : derivative (derivative (RegularPieces.shift r q)) =
      RegularPieces.shift r (derivative (derivative q)) := by
    simp only [RegularPieces.shift, derivative_add, derivative_C_mul]
  rw [e, fall_shift]
  nlinarith [h k, h (k + 1)]

theorem Conc.step {q : ℝ[X]} (h : Conc q) {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) :
    q.eval (w + r) ≤ (RegularPieces.shift r q).eval w := by
  simpa [RegularPieces.shift] using h.tangent hw hr

/-- Concavity from second differences. -/
theorem conc_of {q : ℝ[X]} (h : ∀ k, fall q (k + 2) - 2 * fall q (k + 1) + fall q k ≤ 0) :
    Conc q := by
  intro k
  have h1 := fall_succ q k
  have h2 := fall_succ q (k + 1)
  have h3 := fall_succ (derivative q) k
  have := h k
  rw [show k + 2 = k + 1 + 1 from rfl] at this
  linarith

/-- A concave sequence keeps falling. -/
theorem Conc.le_of_ge {q : ℝ[X]} (h : Conc q) {n : ℕ} (hn : fall q (n + 1) ≤ fall q n) :
    ∀ k, n ≤ k → fall q k ≤ fall q n := by
  have hd : ∀ k, n ≤ k → fall (derivative q) k ≤ 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => have := fall_succ q n; linarith
    | succ k _ ih => have := fall_succ (derivative q) k; have := h k; linarith
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => have := fall_succ q k; have := hd k hk; linarith

end RegularPieces
