module

public import Mathlib.Tactic
public import DegreeTwo.Count12.Defs

@[expose] public section

/-!
# Fields of packed tables

`stAt`, `residK` and `chkSignK` first extract the fields of one key and then read single fields;
this is the same as reading the field of the whole table.
-/

namespace DegreeTwo.Count12
open DegreeTwo.Count

theorem slice (x a b c : ℕ) (h : b + c ≤ a) : (x % 2 ^ a) >>> b % 2 ^ c = x >>> b % 2 ^ c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < c
  · have hlt : b + i < a := by omega
    simp [hi, hlt]
  · simp [hi]

theorem fld_slice (T n bi f : ℕ) (hf : f < n) :
    fld (T >>> (80 * n * bi) % 2 ^ (80 * n)) f = fld T (bi * n + f) := by
  unfold fld
  have h80 : (1208925819614629174706176 : ℕ) = 2 ^ 80 := by norm_num
  have e : 80 * n * bi + 80 * f = 80 * (bi * n + f) := by ring
  rw [h80, slice _ _ _ _ (show 80 * f + 80 ≤ 80 * n by omega), ← Nat.shiftRight_add, e]

set_option exponentiation.threshold 1280 in
/-- The eight fields of a key in a table of scores. -/
theorem fld8 (T bi f : ℕ) (hf : f < 8) : fld (T >>> (640 * bi) % 2 ^ 640) f = fld T (bi * 8 + f) :=
  fld_slice T 8 bi f hf

set_option exponentiation.threshold 1280 in
/-- The sixteen fields of a key in a table of coefficients. -/
theorem fld16 (X bi f : ℕ) (hf : f < 16) :
    fld (X >>> (1280 * bi) % 2 ^ 1280) f = fld X (bi * 16 + f) :=
  fld_slice X 16 bi f hf

end DegreeTwo.Count12
