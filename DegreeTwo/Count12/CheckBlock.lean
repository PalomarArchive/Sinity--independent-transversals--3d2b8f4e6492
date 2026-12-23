module

public import DegreeTwo.Count.CheckSound
public import DegreeTwo.Count12.Bits

@[expose] public section

/-!
# Soundness of the block, dummy, sign and deletion checks of order twelve

`residK_eq`: the kernel form `residK` of the telescoping term (fields of the key extracted once)
is `resid12` of the packed scores. `Cert12.blockOK12`, `Cert12.dummyOK`, `Cert12.signOK`,
`Cert12.delOK`: the Boolean checks give the corresponding parts of `Good12`.
-/

namespace DegreeTwo.Count12
open DegreeTwo.Cover (force forceL force_eq forceL_eq)
open DegreeTwo.Count

/-! ## Small facts -/

private theorem clsOf_lt {q mask s : ℕ} (hq : typeOK q = true) (hs : s ∈ extSlots q) :
    clsOf q mask s < 6 := by
  unfold clsOf
  split
  · have := Nat.mod_lt (CLS0 >>> (2 * (8 * mask + s))) (show 4 > 0 by norm_num)
    omega
  · have := typeOK_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      first
      | (simp at *; done)
      | (simp [extSlots, nslots] at hs; omega)

private theorem lamSum_eq (f : ℕ → ℤ) : lamSum f =
    f 0 + 2 * f 1 + 3 * f 2 + f 3 + 2 * f 4 + 3 * f 5 + f 6 + 2 * f 7 + 3 * f 8 + f 9 +
      2 * f 10 + 3 * f 11 := by
  simp [lamSum, List.range_succ]
  ring

set_option exponentiation.threshold 1280 in
/-- `residK` with the tables of size `j` is `resid12` of the packed scores. -/
theorem residK_eq (c : Cert12) (t k j q mask : ℕ) (hq : typeOK q = true) :
    residK c (c.base.tab.getD j 0) (c.xt.getD j 0) t k j q mask =
      resid12 c.sc c.prm t k j q mask := by
  have h8 : ∀ f, f < 8 → fld (c.base.tab.getD j 0 >>> (640 * bIdx q (keyOf q mask)) % 2 ^ 640) f =
      fld (c.base.tab.getD j 0) (tabIdx q (keyOf q mask) f) := fun f hf => fld8 _ _ f hf
  have h16 : ∀ f, f < 16 → fld (c.xt.getD j 0 >>> (1280 * bIdx q (keyOf q mask)) % 2 ^ 1280) f =
      fld (c.xt.getD j 0) (xIdx q (keyOf q mask) f) := fun f hf => fld16 _ _ f hf
  have hm : ((extSlots q).map fun s =>
        fld (c.base.tab.getD j 0 >>> (640 * bIdx q (keyOf q mask)) % 2 ^ 640) (2 + clsOf q mask s))
          =
      (extSlots q).map fun s =>
        fld (c.base.tab.getD j 0) (tabIdx q (keyOf q mask) (2 + clsOf q mask s)) := by
    apply List.map_congr_left
    intro s hs
    exact h8 _ (by have := clsOf_lt (mask := mask) hq hs; omega)
  simp only [residK, force_eq]
  rw [hm, h8 0 (by norm_num), h8 1 (by norm_num), h16 0 (by norm_num), h16 1 (by norm_num),
    h16 2 (by norm_num), h16 3 (by norm_num), h16 4 (by norm_num), h16 5 (by norm_num),
    h16 6 (by norm_num), h16 7 (by norm_num), h16 8 (by norm_num), h16 9 (by norm_num),
    h16 10 (by norm_num), h16 11 (by norm_num), h16 12 (by norm_num), h16 13 (by norm_num)]
  simp only [resid12, Hsc12, Hsc, sumRt, Cert12.sc, Cert12.prm, Cert.prm, Cert.scores, vAt, wAt,
    rtAt, lamSum_eq]

/-! ## Blocks -/

private theorem length_of_mem_sels : ∀ (t : ℕ) (sel : List ℕ), sel ∈ sels t → sel.length = t
  | 0, sel, h => by simp [sels] at h; simp [h]
  | t + 1, sel, h => by
    simp only [sels, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨l, hl, x, -, rfl⟩ := h
    simp [length_of_mem_sels t l hl]

private theorem filled_lt {sel : List ℕ} (h : sel.contains 0 = true) : filled sel < sel.length := by
  unfold filled
  have h1 := List.countP_le_length (p := fun x => x != 0) (l := sel)
  have h2 : List.countP (fun x => x != 0) sel ≠ sel.length := by
    intro he
    rw [List.countP_eq_length] at he
    have := he 0 (List.contains_iff_mem.mp h)
    simp at this
  omega

/-- `blockSum` only reads its function at fillings `dd < d.t`. -/
theorem blockSum_congr (ρ ρ' : ℕ → ℕ → ℕ → ℤ) (d : BDesc) (ext : ℕ)
    (h : ∀ i dd m, dd < d.t → ρ i dd m = ρ' i dd m) : blockSum ρ d ext = blockSum ρ' d ext := by
  rw [blockSum_eq, blockSum_eq]
  congr 1
  apply List.map_congr_left
  intro sel hsel
  simp only [List.mem_filter, Bool.and_eq_true] at hsel
  have hlt : filled sel < d.t := by
    have := filled_lt hsel.2.1
    rw [length_of_mem_sels d.t sel hsel.1] at this
    exact this
  congr 1
  apply List.map_congr_left
  intro i _
  exact h _ _ _ hlt

private theorem descs_facts : ∀ d ∈ descs, typeOK d.ty = true ∧ 1 ≤ d.t ∧ d.t ≤ 3 := by
  decide +kernel

private theorem blockPart_of {c : Cert12} {k i : ℕ} (h : c.blockLevel k = true) (hi : i < 7) :
    c.blockPart k i = true := by
  simp only [Cert12.blockLevel, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩ := h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem Cert12.blockOK12 (c : Cert12) (hb : ∀ k, k < c.base.n → c.blockLevel k = true) :
    ∀ d, d ∈ descs → BlockOK12 c.sc c.prm d := by
  intro d hd k ext hk he
  obtain ⟨hty, ht1, ht3⟩ := descs_facts d hd
  have hk' : k + d.t ≤ c.base.n := hk
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hd
  have hlen : descs.length = 7 := rfl
  have hgetD : descs.getD i (descSing 0) = d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
  have hp := blockPart_of (hb k (by omega)) (show i < 7 by omega)
  simp only [Cert12.blockPart, force_eq, hgetD,
    decide_eq_false (show ¬ c.base.n < k + d.t by omega),
    Bool.false_or, Cert12.chkBlockK, forceL_eq] at hp
  have he' := he
  simp only [extOK, Bool.and_eq_true, decide_eq_true_eq] at he'
  have h1 := List.all_eq_true.mp hp ext (List.mem_range.mpr he'.1)
  simp only [he, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  rw [blockSum_congr _ _ d ext (fun i dd m hdd => ?_)] at h1
  · exact h1
  · have hdd3 : dd < 3 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdd3,
      Option.map_some, Option.getD_some]
    exact residK_eq c d.t k (k + dd) d.ty m hty

/-! ## Dummies, signs, deletion -/

theorem Cert12.dummyOK (c : Cert12) (hb : ∀ k, k < c.base.n → c.blockLevel k = true) :
    DummyOK c.sc.base c.prm := by
  intro j q mask s hj hq hm hv hp hs h1 hbit
  have h := hb j hj
  simp only [Cert12.blockLevel, Bool.and_eq_true] at h
  exact chkDummy_spec h.1.2 hq hm hv hp hs h1 hbit

set_option exponentiation.threshold 1280 in
theorem Cert12.signOK (c : Cert12) (hb : ∀ k, k < c.base.n → c.blockLevel k = true) :
    SignOK c.sc c.prm := by
  intro j q mask hj hq hm hv hp
  have h := hb j hj
  simp only [Cert12.blockLevel, Bool.and_eq_true] at h
  have h2 := h.2
  simp only [Cert12.chkSignK, force_eq] at h2
  have h3 := List.all_eq_true.mp h2 q (typeOK_mem hq)
  have h4 := List.all_eq_true.mp h3 mask (List.mem_range.mpr hm)
  simp only [hv, decide_eq_true hp, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h4
  obtain ⟨⟨⟨he, hs⟩, hs0⟩, hf⟩ := h4
  have h16 : ∀ f, f < 16 → fld (c.xt.getD j 0 >>> (1280 * bIdx q (keyOf q mask)) % 2 ^ 1280) f =
      fld (c.xt.getD j 0) (xIdx q (keyOf q mask) f) := fun f hf => fld16 _ _ f hf
  rw [h16 0 (by norm_num)] at he
  rw [h16 1 (by norm_num)] at hs hs0
  refine ⟨he, hs, ?_, ?_⟩
  · intro hq0
    rcases hs0 with h0 | h0
    · exact absurd h0 hq0
    · exact h0
  · intro i hi
    have := hf i hi
    rw [h16 (2 + i) (by omega)] at this
    exact this

theorem Cert12.delOK (c : Cert12) (hh : c.headOK = true) : DelOK c.sc := by
  simp only [Cert12.headOK, Bool.and_eq_true] at hh
  intro q hq m hm
  have h1 := List.all_eq_true.mp hh.2 q (typeOK_mem hq)
  have h2 := List.all_eq_true.mp h1 m hm
  simp only [Bool.and_eq_true, List.all_eq_true] at h2
  refine ⟨?_, h2.2⟩
  intro hnil
  have := h2.1
  rw [hnil] at this
  simp at this

end DegreeTwo.Count12
