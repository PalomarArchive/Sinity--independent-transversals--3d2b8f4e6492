module

public import Transversals.Sample
public import Transversals.Spread

@[expose] public section

/-! Choice of the sampling scale and the cost of testing one probe. -/
namespace Transversals.Sparse.Sample
open Real
noncomputable section

/-- Taking D = L² makes the tail exponent linear in L. Sixteen applications
of the elementary exponential bound suffice at this scale. -/
theorem exists_size : ∃ (D : ℕ) (L : ℝ), Size D L ∧ (D:ℝ) ≤ L^2 := by
  refine ⟨10^64,10^32,⟨⟨by norm_num,by norm_num,?_⟩,by norm_num,by norm_num⟩,by norm_num⟩
  have he : (10:ℝ)^16 ≤ exp (10^16) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hp := pow_le_pow_left₀ (by positivity) he 16
  rw [← exp_natCast_mul] at hp
  rw [neg_mul,neg_div,exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by positivity)]
  refine le_trans (b := ((10:ℝ)^16)^16) (by norm_num) (hp.trans ?_)
  rw [exp_le_exp]
  norm_num [gap,tilt,K]

theorem initial_rate {n d D : ℕ} (hd : 1 ≤ d) (hD : 4096 ≤ D) (hn : 2 ≤ n) :
    2 * (d:ℝ)^n * ((D:ℝ)/d)^n ≤
      exp (spread D 0 * n) * exp (-(toll D * Fintype.card (V n D))) := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hDp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hc : toll D * Fintype.card (V n D) = (n:ℝ)/1000 := by
    simp only [toll,V,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : log 2 / 2 ≤ spread D 0 - 1/1000 - log (D:ℝ) := by
    norm_num [spread,h]
    linarith only [log_two_gt_d9]
  have he : log 2 ≤ (spread D 0 - 1/1000 - log (D:ℝ))*n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hn'
      (le_trans (by linarith only [log_two_gt_d9] : 0 ≤ log 2/2) hh))
    linarith
  rw [hc,mul_assoc,← mul_pow,mul_div_cancel₀ _ hdp.ne',← exp_add,
    ← log_le_iff_le_exp (by positivity : (0:ℝ) < 2 * (D:ℝ)^n),log_mul (by norm_num)
      (pow_pos hDp n).ne',log_pow]
  linarith only [he]

private theorem toll_small {D : ℕ} (hd : 4096 ≤ D) :
    exp (toll D) ≤ 10001/10000 ∧ exp (-(toll D)) ≤ 1 - toll D / 2 := by
  have hd' : (4096:ℝ) ≤ D := by exact_mod_cast hd
  have hdpos : (0:ℝ) < D := by linarith
  have ht : 0 ≤ toll D := by unfold toll; positivity
  have hu : toll D ≤ 1/100000 := by
    rw [toll,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsq := mul_le_mul_of_nonneg_right hu ht
  have he := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
    (show |toll D| ≤ 1 by rw [abs_of_nonneg ht]; linarith))
  have he' := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
    (show |-(toll D)| ≤ 1 by rw [abs_neg,abs_of_nonneg ht]; linarith))
  constructor <;> linarith

theorem toll_fits {D : ℕ} {L : ℝ} (sz : Size D L) :
    exp (-(toll D)) + 4 * (1/(D:ℝ)^4) * exp (toll D) * D ≤ 1 := by
  have hd : (4096:ℝ) ≤ D := by exact_mod_cast sz.large
  have hp : (0:ℝ) < D := by linarith
  obtain ⟨hu,hv⟩ := toll_small sz.large
  have hcost : 4 * (1/(D:ℝ)^4) * exp (toll D) * D ≤ toll D / 2 := by
    unfold toll
    field_simp
    rw [toll,mul_comm (2000:ℝ)] at hu
    nlinarith only [hu,hd,sq_nonneg ((D:ℝ)-4096)]
  linarith only [hv,hcost]

private theorem probe_coefficient {D : ℕ} (hd : 4096 ≤ D) :
    0 ≤ exp (toll D) * (exp tilt - 1) ∧
    exp (toll D) * (exp tilt - 1) ≤ 10002/10000 * tilt := by
  have ht : 0 ≤ exp tilt - 1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (by norm_num [tilt,gap,K]))
  refine ⟨mul_nonneg (exp_pos _).le ht,?_⟩
  have h := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
    (show |tilt| ≤ 1 by norm_num [tilt,gap,K]))
  apply (mul_le_mul_of_nonneg_right (toll_small hd).1 ht).trans
  norm_num [tilt,gap,K] at h ⊢
  linarith only [h]

theorem probe_rate {n D : ℕ} {L μ : ℝ} (sz : Size D L) (hDL : (D:ℝ) ≤ L^2)
    (r : Option (Fin n))
    (hm : μ ≤ (match r with | none => (D:ℝ) | some _ => L/2)) :
    exp (exp (toll D) * (exp (tilt * 1) - 1) * μ / 1 - tilt * (bound D L r - 1)) ≤
      1/(D:ℝ)^4 := by
  apply le_trans _ sz.tail
  rw [exp_le_exp,mul_one,div_one,mul_div_assoc]
  obtain ⟨hc,hu⟩ := probe_coefficient sz.large
  have hs := mul_le_mul_of_nonneg_left hm hc
  have hd : (4096:ℝ) ≤ D := by exact_mod_cast sz.large
  have hl := sz.min
  cases r with
  | none =>
    have hr : (D:ℝ)/L ≤ D := div_le_self (Nat.cast_nonneg _) (by linarith)
    have ht := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg D : (0:ℝ) ≤ D)
    simp only [bound] at hs ⊢
    apply le_trans (sub_le_sub (hs.trans ht) (le_refl _))
    norm_num [gap,tilt,K]
    linarith only [hd,hr]
  | some j =>
    have hr : (D:ℝ)/L ≤ L := (div_le_iff₀ sz.pos).mpr (by rwa [← sq])
    have ht := mul_le_mul_of_nonneg_right hu (half_pos sz.pos).le
    simp only [bound] at hs ⊢
    apply le_trans (sub_le_sub (hs.trans ht) (le_refl _))
    norm_num [gap,tilt,K]
    linarith only [hl,hr]

end
end Transversals.Sparse.Sample
