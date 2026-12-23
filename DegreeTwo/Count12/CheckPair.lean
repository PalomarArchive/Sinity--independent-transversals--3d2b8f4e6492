module

public import DegreeTwo.Count.CheckSound
public import DegreeTwo.Count12.Bits

@[expose] public section

/-!
# Soundness of the pair check of order twelve

`Cert12.pairOK12`: the parts of `Cert12.pairLevel` (item checks `chkSig12` against the listed lower
bounds, and the sums `chk2_12` of the lower bounds of compatible reports) give
`PairOK12`. -/

namespace DegreeTwo.Count12
open DegreeTwo.Cover (force forceL force_eq forceL_eq)
open DegreeTwo.Count

/-! ## Finite facts about type `0` -/

set_option maxRecDepth 100000 in
private theorem fin_hits : ((List.range 256).all fun m => popc 8 m == hitsM 0 m) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fin_slot : ((List.range 8).all fun s => slotSize 0 s == 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fin_expo : ((List.range 256).all fun m => (List.range 8).all fun s =>
    exposedM 0 (m ||| 1 <<< s) s == (clsOf 0 (m ||| 1 <<< s) s == 2)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem links_slots : ([0, 2, 3, 4, 5].all fun q => (allLinks q).all fun lk =>
    lk.1.all fun x => decide (x < 8) && (q == 0 || decide (x < 6))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem canon0_split : canon0 = (canon0.drop 0).take 64 ++ (canon0.drop 64).take 64 := by
  decide +kernel

private theorem hits0 {m : ℕ} (hm : m < 256) : popc 8 m = hitsM 0 m :=
  beq_iff_eq.mp (List.all_eq_true.mp fin_hits m (List.mem_range.mpr hm))

private theorem slot0 {s : ℕ} (hs : s < 8) : slotSize 0 s = 1 :=
  beq_iff_eq.mp (List.all_eq_true.mp fin_slot s (List.mem_range.mpr hs))

private theorem expo0 {m s : ℕ} (hm : m < 256) (hs : s < 8) :
    exposedM 0 (m ||| 1 <<< s) s = (clsOf 0 (m ||| 1 <<< s) s == 2) := by
  have h := List.all_eq_true.mp fin_expo m (List.mem_range.mpr hm)
  exact beq_iff_eq.mp (List.all_eq_true.mp h s (List.mem_range.mpr hs))

/-! ## Small facts -/

private theorem popc_le' : ∀ n x : ℕ, popc n x ≤ n
  | 0, _ => by simp [popc]
  | n + 1, x => by
    have := popc_le' n (x / 2)
    simp only [popc]
    omega

private theorem hitsAux_le : ∀ (l : List ℕ) (m : ℕ), hitsAux l m ≤ (l.map (popc 4)).sum
  | [], _ => by simp [hitsAux]
  | a :: l, m => by
    have := hitsAux_le l (m / 2)
    simp only [hitsAux, List.map_cons, List.sum_cons]
    split <;> omega

private theorem hits_le {q m : ℕ} (hq : typeOK q = true) : hitsM q m ≤ 8 := by
  have h1 := hitsAux_le (lmasks q) m
  have h2 : ∀ q ∈ [0, 2, 3, 4, 5], ((lmasks q).map (popc 4)).sum = 8 := by decide
  rw [h2 q (typeOK_mem hq)] at h1
  exact h1

private theorem hitsK_le {q : ℕ} (hq : typeOK q = true) (m : ℕ) : hitsK q m ≤ 8 := by
  unfold hitsK
  split
  · exact popc_le' 8 m
  · exact hits_le hq

private theorem hitsK_eq {q m : ℕ} (hq0 : q = 0 → m < 256) : hitsK q m = hitsM q m := by
  unfold hitsK
  by_cases h : q = 0
  · subst h
    rw [ite_eq_left (show ((0 : ℕ) == 0) = true from rfl)]
    exact hits0 (hq0 rfl)
  · simp [h]

private theorem link_of {k q mask : ℕ} {sl labs : List ℕ} (hi : itemOK k q mask sl labs = true) :
    linkOK q sl labs = true := by
  simp only [itemOK, Bool.and_eq_true] at hi
  exact hi.1.2

private theorem mask_lt0 {k q mask : ℕ} {sl labs : List ℕ} (hi : itemOK k q mask sl labs = true) :
    q = 0 → mask < 256 := by
  intro h
  subst h
  simp only [itemOK, Bool.and_eq_true, decide_eq_true_eq] at hi
  have := hi.1.1.1.1
  simpa [nslots] using this

private theorem slots_ok {q : ℕ} {sl labs : List ℕ} (hq : typeOK q = true)
    (h : linkOK q sl labs = true) : ∀ x ∈ sl, x < 8 ∧ (q = 0 ∨ x < 6) := by
  have hmem := linkOK_mem hq h
  have h1 := List.all_eq_true.mp links_slots q (typeOK_mem hq)
  have h2 := List.all_eq_true.mp h1 _ hmem
  intro x hx
  have h3 := List.all_eq_true.mp h2 x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h3
  exact h3

private theorem cls_lt {q m x : ℕ} (hx : q = 0 ∨ x < 6) : clsOf q m x < 6 := by
  unfold clsOf
  split
  · exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)
  · rename_i h
    rcases hx with rfl | hx
    · simp at h
    · exact hx

private theorem getD_mem' {α : Type _} {l : List α} {i : ℕ} {d x : α} (h : l.getD i d = x)
    (hne : x ≠ d) : x ∈ l := by
  by_cases hi : i < l.length
  · rw [← h]
    exact getD_mem hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at h
    exact absurd h.symm hne

private theorem compat_symm {q q' h g : ℕ} {sp sp' : Bool} (hhg : h = 0 ↔ g = 0)
    (hc : compat q sp h g q' sp' = true) : compat q' sp' g h q sp = true := by
  unfold compat at hc ⊢
  by_cases h0 : h = 0
  · have g0 : g = 0 := hhg.mp h0
    subst g0
    simp
  · have g0 : g ≠ 0 := fun e => h0 (hhg.mpr e)
    have e1 : (h == 0) = false := by simpa using h0
    have e2 : (g == 0) = false := by simpa using g0
    rw [Nat.add_comm g h, e2]
    rw [e1] at hc
    revert hc
    generalize (q == 0) = a
    generalize (q' == 0) = b
    generalize (q != 3) = c
    generalize (q' != 3) = d
    generalize (h + g == 2) = e
    revert a b c d e sp sp'
    decide

/-! ## Packed fields -/

set_option exponentiation.threshold 1280 in
private theorem stAt_eq (T X : ℕ) (fon : Bool) (bi : ℕ) (cls : List ℕ) (occ cp : Bool) (ch so : ℕ)
    (hc : ∀ x ∈ cls, x < 6) :
    stAt T X fon bi cls occ cp ch so =
      (fld T (bi * 8 + (if occ then 1 else 0)) + (cls.map fun x => fld T (bi * 8 + (2 + x))).sum +
          (if cp then fld X (bi * 16 + 1) else 0)) ::
        fld X (bi * 16 + 0) ::
        (if fon then
          [(ch : ℤ), (so : ℤ), fld X (bi * 16 + 2), fld X (bi * 16 + 3), fld X (bi * 16 + 4),
            fld X (bi * 16 + 5), fld X (bi * 16 + 6), fld X (bi * 16 + 7), fld X (bi * 16 + 8),
            fld X (bi * 16 + 9), fld X (bi * 16 + 10), fld X (bi * 16 + 11), fld X (bi * 16 + 12),
            fld X (bi * 16 + 13)]
        else []) := by
  have hT : ∀ f, f < 8 → fld (T >>> (640 * bi) % 2 ^ 640) f = fld T (bi * 8 + f) :=
    fun f hf => fld8 T bi f hf
  have hX : ∀ f, f < 16 → fld (X >>> (1280 * bi) % 2 ^ 1280) f = fld X (bi * 16 + f) :=
    fun f hf => fld16 X bi f hf
  unfold stAt
  rw [force_eq]
  rw [force_eq]
  rw [hT (if occ then 1 else 0) (by split <;> omega),
    List.map_congr_left (fun x hx => hT (2 + x) (by have := hc x hx; omega)),
    hX 0 (by norm_num), hX 1 (by norm_num), hX 2 (by norm_num), hX 3 (by norm_num),
    hX 4 (by norm_num), hX 5 (by norm_num), hX 6 (by norm_num), hX 7 (by norm_num),
    hX 8 (by norm_num), hX 9 (by norm_num), hX 10 (by norm_num), hX 11 (by norm_num),
    hX 12 (by norm_num), hX 13 (by norm_num)]

private theorem cst_eq (c : Cert12) (j q m : ℕ) (sl : List ℕ) (occ cp : Bool) (opp : ℕ) :
    cst c.sc j q m sl occ cp opp =
      fld (c.base.tab.getD j 0) (bIdx q (keyOf q m) * 8 + (if occ then 1 else 0)) +
        ((sl.map (clsOf q m)).map fun x =>
          fld (c.base.tab.getD j 0) (bIdx q (keyOf q m) * 8 + (2 + x))).sum +
        fld (c.xt.getD j 0) (bIdx q (keyOf q m) * 16 + 0) * (opp : ℤ) +
        (if cp then fld (c.xt.getD j 0) (bIdx q (keyOf q m) * 16 + 1) else 0) := by
  rw [List.map_map]
  cases occ <;> rfl

/-! ## The fee part -/

private theorem rebate_eq (f : ℕ → ℤ) (ch : ℕ) (so cp : Bool) (ct b av dq opp : ℕ) :
    rebate f ch so cp ct b av dq opp =
      rebK (ch : ℤ) ((if so then 1 else 0 : ℕ) : ℤ) (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
        (f 7) (f 8) (f 9) (f 10) (f 11) cp ct b av dq opp := by
  have hr : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
  have e00 : ((0 : ℤ) == 0) = true := by decide
  have e10 : ((1 : ℤ) == 0) = false := by decide
  rw [rebate, hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold rebK
  simp only [forceI_eq]
  by_cases hch : ch = 0
  · subst hch
    simp +decide only [credit, creditV, ↓reduceIte]
    ring_nf
  · have hc0 : (((ch : ℕ) : ℤ) == 0) = false := by simp [hch]
    have hn0 : (ch == 0) = false := by simp [hch]
    have hz : (if ((ch : ℕ) : ℤ) == 2 then (0 : ℤ) else if dq == 0 || dq == 4 then 1
        else if dq == 5 then 2 else 0) = zOf dq ch := by
      unfold zOf
      by_cases h2 : ch = 2
      · subst h2
        rfl
      · have e : (((ch : ℕ) : ℤ) == 2) = false := by
          rw [beq_eq_false_iff_ne]
          exact_mod_cast h2
        have e' : (ch == 2) = false := by simpa using h2
        rw [e, e']
    rw [hz]
    simp +decide only [credit, creditU, hn0, hc0, Bool.false_eq_true, ↓reduceIte, decide_true,
      decide_false, Bool.true_or, Bool.false_or, Bool.and_true]
    generalize zOf dq ch = z
    by_cases hz0 : z = 0
    · subst hz0
      cases so <;>
        simp +decide only [↓reduceIte] <;> ring
    · have hz1 : (z == 0) = false := by simpa using hz0
      cases so <;>
        simp +decide only [hz1, Bool.true_and, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte] <;> ring

/-- The payment to an occupied row, read off a forced state. -/
private theorem occ_eq (c : Cert12) {j q m : ℕ} {sl : List ℕ} (hc6 : ∀ x ∈ sl, clsOf q m x < 6)
    {fon : Bool} {bi : ℕ} {cls : List ℕ} {ch so ch' : ℕ} {so' : Bool}
    (hfon : fon = !decide (j < c.f0)) (hbi : bi = bIdx q (keyOf q m))
    (hcls : cls = sl.map (clsOf q m)) (hch : ch = ch') (hso : so = if so' then 1 else 0)
    {cp : Bool} {ct b av dq opp : ℕ} :
    occK (stAt (c.base.tab.getD j 0) (c.xt.getD j 0) fon bi cls true cp ch so) cp ct b av dq opp =
      occPay c.sc j q m sl ch' so' cp ct b av dq opp := by
  subst hfon hbi hcls hch hso
  have hc' : ∀ x ∈ sl.map (clsOf q m), x < 6 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hc6 y hy
  have hf0 : c.sc.f0 = c.f0 := rfl
  have hfee : ∀ i, c.sc.fee j q m i =
      fld (c.xt.getD j 0) (bIdx q (keyOf q m) * 16 + (2 + i)) := fun i => rfl
  rw [stAt_eq _ _ _ _ _ _ _ _ _ hc', occPay, cst_eq]
  by_cases hf : j < c.f0
  · simp only [hf, hf0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, occK]
    ring
  · simp only [hf, hf0, decide_false, Bool.not_false, ↓reduceIte, occK, rebate_eq, hfee]
    ring

/-! ## The slots of the link -/

private theorem szOf_eq {q : ℕ} {l : List ℕ} {i m s : ℕ} (hl : l.getD (i + 1) 0 = clsOf q m s)
    (hs : s < 8) : szOf q l i = slotSize q s := by
  unfold szOf
  by_cases hq0 : q = 0
  · subst hq0
    rw [ite_eq_left (show ((0 : ℕ) == 0) = true from rfl)]
    exact (slot0 hs).symm
  · rw [hl]
    simp [hq0, clsOf]

private theorem soOf_eq {q : ℕ} {l : List ℕ} {i mask s : ℕ}
    (hk : l.headD 0 = keyOf q (mask ||| 1 <<< s))
      (hl : l.getD (i + 1) 0 = clsOf q (mask ||| 1 <<< s) s)
    (hm : q = 0 → mask < 256) (hs : s < 8) :
    soOf q l i = if exposedM q (mask ||| 1 <<< s) s then 1 else 0 := by
  unfold soOf
  rw [hk, hl]
  by_cases hq0 : q = 0
  · subst hq0
    rw [expo0 (hm rfl) hs, ite_eq_left (show ((0 : ℕ) == 0) = true from rfl)]
  · simp [hq0, keyOf, clsOf]

private theorem ct_eq (q mask : ℕ) (sl : List ℕ) (hlen : sl.length ≤ 2) (hs : ∀ x ∈ sl, x < 8) :
    ctAt q (sl.map fun s => keyOf q (mask ||| 1 <<< s) :: sl.map (clsOf q (mask ||| 1 <<< s))) 0 =
      (sl.map (slotSize q)).sum := by
  rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩
  · rfl
  · simp only [List.map_cons, List.map_nil, ctAt, List.sum_cons, List.sum_nil, add_zero]
    exact szOf_eq (m := mask ||| 1 <<< s) (by rfl) (hs s (by simp))
  · simp only [List.map_cons, List.map_nil, ctAt, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    · exact szOf_eq (m := mask ||| 1 <<< s) (by rfl) (hs s (by simp))
    · exact szOf_eq (m := mask ||| 1 <<< t) (by rfl) (hs t (by simp))
  · simp at hlen

private theorem pickK_pick {cp : Bool} {ct b av dq opp : ℕ} {sts : List (List ℤ)} {ds : List ℤ}
    (h : List.Forall₂ (fun st d => occK st cp ct b av dq opp = d) sts ds) (fv : ℕ) :
    pickK cp ct b av dq opp sts fv = pick ds fv := by
  induction h generalizing fv with
  | nil => simp only [pickK, pick]
  | cons hr _ ih =>
    beta_reduce at hr
    simp only [pickK, pick]
    rw [hr, ih]

private theorem pk_eq (c : Cert12) {k q mask : ℕ} {sl : List ℕ} (hm0 : q = 0 → mask < 256)
    (hlen : sl.length ≤ 2) (hS : ∀ x ∈ sl, x < 8) (hA : ∀ m, ∀ x ∈ sl, clsOf q m x < 6)
    {cp : Bool} {ct b av dq opp fv : ℕ} :
    pickK cp ct b av dq opp (ssAt (c.base.tab.getD (k + 1) 0) (c.xt.getD (k + 1) 0)
        (!decide (k + 1 < c.f0)) q cp
        (sl.map fun s => keyOf q (mask ||| 1 <<< s) :: sl.map (clsOf q (mask ||| 1 <<< s))) 0) fv =
      pick (sl.map fun s => occPay c.sc (k + 1) q (mask ||| 1 <<< s) sl (slotSize q s)
        (exposedM q (mask ||| 1 <<< s) s) cp ct b av dq opp) fv := by
  rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩
  · rfl
  · apply pickK_pick
    simp only [List.map_cons, List.map_nil, ssAt]
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    refine occ_eq c (hA _) ?_ ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · exact szOf_eq (m := mask ||| 1 <<< s) (by rfl) (hS s (by simp))
    · exact soOf_eq (by rfl) (by rfl) hm0 (hS s (by simp))
  · apply pickK_pick
    simp only [List.map_cons, List.map_nil, ssAt]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · refine occ_eq c (hA _) ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · exact szOf_eq (m := mask ||| 1 <<< s) (by rfl) (hS s (by simp))
      · exact soOf_eq (by rfl) (by rfl) hm0 (hS s (by simp))
    · refine occ_eq c (hA _) ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · exact szOf_eq (m := mask ||| 1 <<< t) (by rfl) (hS t (by simp))
      · exact soOf_eq (by rfl) (by rfl) hm0 (hS t (by simp))
  · simp at hlen

/-- **The directed sum of the forced states is `dir12`.** -/
private theorem dirK_eq (c : Cert12) {k q mask : ℕ} {sl labs : List ℕ} (hq : typeOK q = true)
    (hi : itemOK k q mask sl labs = true) (b fv dq opp : ℕ) :
    dirK
      ((stAt (c.base.tab.getD k 0) (c.xt.getD k 0) false (bIdx q (keyOf q mask))
          (sl.map (clsOf q mask)) false (sl.length == 2 && labs.length == 1) 0 0).headD 0 +
        c.base.de.getD k 0)
      ((stAt (c.base.tab.getD k 0) (c.xt.getD k 0) false (bIdx q (keyOf q mask))
          (sl.map (clsOf q mask)) false (sl.length == 2 && labs.length == 1) 0 0).getD 1 0)
      (stAt (c.base.tab.getD (k + 1) 0) (c.xt.getD (k + 1) 0) (!decide (k + 1 < c.f0))
        (bIdx q (keyOf q mask)) (sl.map (clsOf q mask)) true (sl.length == 2 && labs.length == 1)
        0 0)
      (ssAt (c.base.tab.getD (k + 1) 0) (c.xt.getD (k + 1) 0) (!decide (k + 1 < c.f0)) q
        (sl.length == 2 && labs.length == 1)
        (sl.map fun s => keyOf q (mask ||| 1 <<< s) :: sl.map (clsOf q (mask ||| 1 <<< s))) 0)
      sl.length (sl.length == 2 && labs.length == 1)
      (ctAt q (sl.map fun s => keyOf q (mask ||| 1 <<< s) :: sl.map (clsOf q (mask ||| 1 <<< s))) 0)
      b fv dq opp =
    dir12 c.sc c.prm k q mask sl labs b fv dq opp := by
  have hl := link_of hi
  have hS := slots_ok hq hl
  have hA : ∀ m, ∀ x ∈ sl, clsOf q m x < 6 := fun m x hx => cls_lt (hS x hx).2
  have hA' : ∀ x ∈ sl.map (clsOf q mask), x < 6 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hA mask y hy
  have hm0 := mask_lt0 hi
  have hlen : sl.length ≤ 2 := by
    have := linkOK_len hl
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  have hg1 : ∀ (a b : ℤ) (l : List ℤ), (a :: b :: l).getD 1 0 = b := fun _ _ _ => rfl
  have hde : c.prm.de k = c.base.de.getD k 0 := rfl
  rw [ct_eq q mask sl hlen (fun x hx => (hS x hx).1)]
  unfold dirK dir12
  rw [force_eq]
  rw [pk_eq c hm0 hlen (fun x hx => (hS x hx).1) hA]
  rw [occ_eq c (hA mask) (ch := 0) (so := 0) (ch' := 0) (so' := false) rfl rfl rfl rfl rfl]
  rw [stAt_eq _ _ _ _ _ _ _ _ _ hA', cst_eq, hde]
  simp only [List.headD_cons, hg1]
  ring

/-! ## The item check -/

private def codeOf (q mask : ℕ) (sl labs : List ℕ) : ℕ :=
  repCode12 sl.length labs.length (bitsVal q mask labs) q (if spareOf q sl then 1 else 0)
    (freeCnt q mask) (hitsK q mask)

private def liOf (q mask : ℕ) (sl labs : List ℕ) : ℕ := RIDX >>> (9 * codeOf q mask sl labs) % 512

/-- **Meaning of the item check.** -/
private theorem item_spec (c : Cert12) {k q mask : ℕ} {sl labs : List ℕ} (hq : typeOK q = true)
    (hi : itemOK k q mask sl labs = true)
    (h : chk1Item12 (c.base.tab.getD k 0) (c.base.tab.getD (k + 1) 0) (c.xt.getD k 0)
      (c.xt.getD (k + 1) 0) (!decide (k + 1 < c.f0)) (packRows (c.low.getD k []))
      (c.base.de.getD k 0) q mask sl labs = true) :
    liOf q mask sl labs < NR ∧
    REPC >>> (15 * liOf q mask sl labs) % 32768 = codeOf q mask sl labs ∧
    ∀ t ∈ OPP.getD (sl.length * 3 + labs.length) [],
      compat q (spareOf q sl) sl.length labs.length t.2.2.2.2.1 (t.2.2.2.2.2.1 == 1) = true →
      lowF (rowAt (packRows (c.low.getD k [])) (liOf q mask sl labs)) t.2.1 ≤
        dir12 c.sc c.prm k q mask sl labs t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2 := by
  unfold chk1Item12 chkSig12 at h
  simp only [force_eq, forceI_eq, forceIL_eq, forceILL_eq, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hli, hrc⟩, hall⟩ := h
  refine ⟨hli, hrc, fun t ht hct => ?_⟩
  have h1 := hall t ht
  have hsp : ((if spareOf q sl then 1 else 0) == 1) = spareOf q sl := by
    cases spareOf q sl <;> rfl
  rw [hsp, hct] at h1
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  exact h1.trans_eq (dirK_eq c hq hi _ _ _ _)

private theorem flatten_inj12 {m : ℕ} : ∀ {B B' : List (List ℕ)}, B.length = B'.length →
    (∀ l ∈ B, l.length = m) → (∀ l ∈ B', l.length = m) → B.flatten = B'.flatten → B = B'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hn, _, _, _ => by simp at hn
  | _ :: _, [], hn, _, _, _ => by simp at hn
  | b :: B, b' :: B', hn, hB, hB', h => by
    simp only [List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hB b (by simp), hB' b' (by simp)])
    rw [h1, flatten_inj12 (by simpa using hn) (fun l hl => hB l (by simp [hl]))
      (fun l hl => hB' l (by simp [hl])) h2]

private theorem chk1Item12_eq0 (T0 T1 X0 X1 : ℕ) (fon : Bool) (rows : ℕ) (de : ℤ) (mask : ℕ)
    (sl labs : List ℕ) :
    chk1Item12 T0 T1 X0 X1 fon rows de 0 mask sl labs =
      chkSig12 T0 T1 X0 X1 fon rows de 0 sl.length labs.length (keyOf 0 mask) (freeCnt 0 mask)
        (bitsVal 0 mask labs) (popc (nslots 0) mask) 0 (sl.map (clsOf 0 mask))
        (sl.map fun s => keyOf 0 (mask ||| 1 <<< s) :: sl.map (clsOf 0 (mask ||| 1 <<< s))) :=
  rfl

/-- For type `0`, the item check only depends on the read signature. -/
private theorem chk1Item12_sig0 (T0 T1 X0 X1 : ℕ) (fon : Bool) (rows : ℕ) (de : ℤ)
    {mask mask' : ℕ} {sl labs sl' labs' : List ℕ}
    (h : sigOf 0 mask sl labs = sigOf 0 mask' sl' labs') :
    chk1Item12 T0 T1 X0 X1 fon rows de 0 mask sl labs =
      chk1Item12 T0 T1 X0 X1 fon rows de 0 mask' sl' labs' := by
  have hsig := h
  simp only [sigOf, List.cons_append, List.nil_append, List.cons.injEq, List.flatMap_def] at hsig
  obtain ⟨hn, hm, hk, hf, hb, hp, hAB⟩ := hsig
  obtain ⟨hA, hBf⟩ := List.append_inj hAB (by simp [hn])
  have hB := flatten_inj12 (m := sl.length + 1) (by simp [hn]) (by simp) (by simp [hn]) hBf
  rw [chk1Item12_eq0, chk1Item12_eq0, hn, hm, hk, hf, hb, hp, hA, hB]

private theorem partC_spec {c : Cert12} {k lo n : ℕ} (h : c.partC k lo n = true)
    {x : ℕ × List ℕ × List ℕ} (hx : x ∈ (canon0.drop lo).take n) (hp : popc 8 x.1 ≤ k) :
    chk1Item12 (c.base.tab.getD k 0) (c.base.tab.getD (k + 1) 0) (c.xt.getD k 0)
      (c.xt.getD (k + 1) 0) (!decide (k + 1 < c.f0)) (packRows (c.low.getD k []))
      (c.base.de.getD k 0) 0 x.1 x.2.1 x.2.2 = true := by
  simp only [Cert12.partC, Cert12.withTabs, force_eq, forceI_eq, chkC, List.all_eq_true] at h
  have h1 := h x hx
  simp only [decide_eq_true hp, Bool.not_true, Bool.false_or] at h1
  exact h1

private theorem partQ_spec {c : Cert12} {k q lo n mask : ℕ} {sl labs : List ℕ}
    (h : c.partQ k q lo n = true) (h1 : lo ≤ mask) (h2 : mask < lo + n)
    (hv : validM q mask = true) (hp : popc (nslots q) mask ≤ k) (hmem : (sl, labs) ∈ allLinks q)
    (hs : (sl.all fun s => !mask.testBit s) = true) :
    chk1Item12 (c.base.tab.getD k 0) (c.base.tab.getD (k + 1) 0) (c.xt.getD k 0)
      (c.xt.getD (k + 1) 0) (!decide (k + 1 < c.f0)) (packRows (c.low.getD k []))
      (c.base.de.getD k 0) q mask sl labs = true := by
  simp only [Cert12.partQ, Cert12.withTabs, force_eq, forceI_eq, chkQ, List.all_eq_true,
    List.mem_range] at h
  have h3 := h (mask - lo) (by omega)
  rw [show lo + (mask - lo) = mask by omega] at h3
  simp only [hv, decide_eq_true hp, Bool.and_self, Bool.not_true, Bool.false_or,
    List.all_eq_true] at h3
  have h4 := h3 (sl, labs) hmem
  simp only [hs, Bool.not_true, Bool.false_or] at h4
  exact h4

/-- Every valid item passes the item check. -/
private theorem item_chk12 {c : Cert12} {k : ℕ} (hC1 : c.partC k 0 64 = true)
    (hC2 : c.partC k 64 64 = true) (hQ1 : c.partQ k 2 0 16 = true)
    (hQ2 : c.partQ k 2 16 16 = true) (hQ3 : c.partQ k 2 32 16 = true)
    (hQ4 : c.partQ k 2 48 16 = true) (hQ5 : c.partQ k 3 0 32 = true)
    (hQ6 : c.partQ k 4 0 32 = true) (hQ7 : c.partQ k 4 32 32 = true)
    (hQ8 : c.partQ k 5 0 64 = true) {q mask : ℕ} {sl labs : List ℕ} (hq : typeOK q = true)
    (hi : itemOK k q mask sl labs = true) :
    chk1Item12 (c.base.tab.getD k 0) (c.base.tab.getD (k + 1) 0) (c.xt.getD k 0)
      (c.xt.getD (k + 1) 0) (!decide (k + 1 < c.f0)) (packRows (c.low.getD k []))
      (c.base.de.getD k 0) q mask sl labs = true := by
  have hi' := hi
  simp only [itemOK, Bool.and_eq_true, decide_eq_true_eq] at hi'
  obtain ⟨⟨⟨⟨hm, hv⟩, hp⟩, hl⟩, hs⟩ := hi'
  have hmem := linkOK_mem hq hl
  by_cases hq0 : q = 0
  · subst hq0
    have hm' : mask < 256 := by simpa [nslots] using hm
    have hmem0 : (sl, labs) ∈ links0 := hmem
    have hlen : links0.length = 65 := by decide
    obtain ⟨li, hli, hget⟩ := List.mem_iff_getElem.mp hmem0
    have hgetD : links0.getD li ([], []) = (sl, labs) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some, hget]
    have hcv := List.all_eq_true.mp cov0_ok mask (List.mem_range.mpr hm')
    have hcv := List.all_eq_true.mp hcv li (List.mem_range.mpr (by omega))
    simp only [force_eq, hgetD, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hcv
    obtain ⟨hh, hsig⟩ := hcv
    have hex : ∃ x ∈ canon0, sigOf 0 mask sl labs = sigOf 0 x.1 x.2.1 x.2.2 :=
      ⟨_, getD_mem hh, hsig⟩
    obtain ⟨x, hxmem, hsig⟩ := hex
    have hsig' := hsig
    simp only [sigOf, List.cons_append, List.cons.injEq] at hsig'
    obtain ⟨-, -, -, -, -, hpc, -⟩ := hsig'
    have h8 : nslots 0 = 8 := rfl
    rw [h8] at hpc hp
    have hpk : popc 8 x.1 ≤ k := by omega
    rw [chk1Item12_sig0 _ _ _ _ _ _ _ hsig]
    rw [canon0_split, List.mem_append] at hxmem
    rcases hxmem with hxm | hxm
    · exact partC_spec hC1 hxm hpk
    · exact partC_spec hC2 hxm hpk
  · have hq' := typeOK_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hq0
    · have hm' : mask < 64 := by simpa [nslots] using hm
      by_cases a1 : mask < 16
      · exact partQ_spec hQ1 (by omega) (by omega) hv hp hmem hs
      by_cases a2 : mask < 32
      · exact partQ_spec hQ2 (by omega) (by omega) hv hp hmem hs
      by_cases a3 : mask < 48
      · exact partQ_spec hQ3 (by omega) (by omega) hv hp hmem hs
      exact partQ_spec hQ4 (by omega) (by omega) hv hp hmem hs
    · have hm' : mask < 32 := by simpa [nslots] using hm
      exact partQ_spec hQ5 (by omega) (by omega) hv hp hmem hs
    · have hm' : mask < 64 := by simpa [nslots] using hm
      by_cases a1 : mask < 32
      · exact partQ_spec hQ6 (by omega) (by omega) hv hp hmem hs
      exact partQ_spec hQ7 (by omega) (by omega) hv hp hmem hs
    · have hm' : mask < 64 := by simpa [nslots] using hm
      exact partQ_spec hQ8 (by omega) (by omega) hv hp hmem hs

/-! ## Reports -/

private theorem opp_mem (hopp : oppOK = true) {li h g bits q sp f hits : ℕ} (hli : li < NR)
    (hrc : REPC >>> (15 * li) % 32768 = repCode12 h g bits q sp f hits)
    (_hh : h < 3) (hg : g < 3) (hb : bits < 4) (hq : q < 6) (hs : sp < 2) (hf : f < 5)
    (hi : hits < 9) :
    ∃ pos, (li, pos, f, bits, q, sp, hits) ∈ OPP.getD (g * 3 + h) [] := by
  unfold oppOK at hopp
  have h1 := List.all_eq_true.mp hopp li (List.mem_range.mpr hli)
  simp only [force_eq, hrc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  obtain ⟨h2, -⟩ := h1
  have d1 : repCode12 h g bits q sp f hits / 2160 % 3 = g := by unfold repCode12; omega
  have d2 : repCode12 h g bits q sp f hits / 2160 / 3 = h := by unfold repCode12; omega
  have d3 : repCode12 h g bits q sp f hits / 9 % 5 = f := by unfold repCode12; omega
  have d4 : repCode12 h g bits q sp f hits / 540 % 4 = bits := by unfold repCode12; omega
  have d5 : repCode12 h g bits q sp f hits / 90 % 6 = q := by unfold repCode12; omega
  have d6 : repCode12 h g bits q sp f hits / 45 % 2 = sp := by unfold repCode12; omega
  have d7 : repCode12 h g bits q sp f hits % 9 = hits := by unfold repCode12; omega
  rw [d1, d2, d3, d4, d5, d6, d7] at h2
  refine ⟨_, getD_mem' h2 ?_⟩
  intro he
  have : li = NR := congrArg Prod.fst he
  omega

/-- The report of a valid item is listed. -/
private theorem item_mem (hopp : oppOK = true) {k q mask : ℕ} {sl labs : List ℕ}
    (hq : typeOK q = true) (hi : itemOK k q mask sl labs = true) (hli : liOf q mask sl labs < NR)
    (hrc : REPC >>> (15 * liOf q mask sl labs) % 32768 = codeOf q mask sl labs) :
    ∃ pos, (liOf q mask sl labs, pos, freeCnt q mask, bitsVal q mask labs, q,
      (if spareOf q sl then 1 else 0), hitsK q mask) ∈ OPP.getD
        (labs.length * 3 + sl.length) [] := by
  have hsh := linkOK_len (link_of hi)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hsh
  have hg2 : labs.length ≤ 2 := by omega
  have hb4 : bitsVal q mask labs < 4 :=
    lt_of_lt_of_le (bitsVal_lt q mask labs)
      (le_trans (Nat.pow_le_pow_right (by norm_num) hg2) (by norm_num))
  have hq6 : q < 6 := by
    have := typeOK_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have hsp : (if spareOf q sl then 1 else 0) < 2 := by split <;> omega
  have hhits : hitsK q mask < 9 := by have := hitsK_le hq mask; omega
  exact opp_mem hopp hli hrc (by omega) (by omega) hb4 hq6 hsp (freeCnt_lt q mask) hhits

/-! ## The sums of compatible reports -/

private theorem chk2Inner_spec {rows q : ℕ} {sp : Bool} {h g rowA posA : ℕ}
    (b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (hcp : compat q sp h g b.2.2.2.2.1 (b.2.2.2.2.2.1 == 1) = true) :
    ∀ (bs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      chk2Inner q sp h g rowA posA bs (bs.map fun b => rowAt rows b.1) = true → b ∈ bs →
      0 ≤ lowF rowA b.2.1 + lowF (rowAt rows b.1) posA := by
  intro bs
  induction bs with
  | nil => intro _ hb; simp at hb
  | cons x bs ih =>
    intro hc hb
    simp only [List.map_cons, chk2Inner, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp only [hcp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
      exact h1
    · exact ih h2 hb'

private theorem chk2_spec {rows : ℕ} (h : chk2_12 rows = true) {H G : ℕ}
    (hHG : (H, G) ∈ [(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)])
    {a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (ha : a ∈ OPP.getD (G * 3 + H) [])
    (hb : b ∈ OPP.getD (H * 3 + G) [])
    (hc : compat a.2.2.2.2.1 (a.2.2.2.2.2.1 == 1) H G b.2.2.2.2.1 (b.2.2.2.2.2.1 == 1) = true) :
    0 ≤ lowF (rowAt rows a.1) b.2.1 + lowF (rowAt rows b.1) a.2.1 := by
  have h1 := List.all_eq_true.mp h _ hHG
  simp only [forceL_eq, force_eq, List.all_eq_true] at h1
  exact chk2Inner_spec b hc _ (h1 a ha) hb

/-! ## The pair check -/

/-- **The pair check of size `k` gives `PairOK12`.** `oppOK` is the check of the numbering of the
reports (`Consts.lean`). -/
theorem Cert12.pairOK12 (c : Cert12) (hopp : oppOK = true) (k : ℕ) (hk : k + 2 ≤ c.base.n)
    (h : c.pairLevel k = true) : PairOK12 c.sc c.prm k := by
  have hn : ¬ c.base.n < k + 2 := by omega
  simp only [Cert12.pairLevel, decide_eq_false hn, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC1, hC2⟩, hQ1⟩, hQ2⟩, hQ3⟩, hQ4⟩, hQ5⟩, hQ6⟩, hQ7⟩, hQ8⟩, h2⟩ := h
  simp only [Cert12.part2, force_eq] at h2
  intro q mask sl labs q' mask' sl' labs' hq hq' hi hi' hl1 hl2 hcp
  have c1 := item_chk12 hC1 hC2 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ8 hq hi
  have c2 := item_chk12 hC1 hC2 hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ8 hq' hi'
  obtain ⟨hli1, hrc1, hall1⟩ := item_spec c hq hi c1
  obtain ⟨hli2, hrc2, hall2⟩ := item_spec c hq' hi' c2
  obtain ⟨posA, hA⟩ := item_mem hopp hq hi hli1 hrc1
  obtain ⟨posB, hB⟩ := item_mem hopp hq' hi' hli2 hrc2
  rw [← hl1, hl2] at hB
  have hA' := hA
  rw [← hl2, hl1] at hA'
  have hsh := linkOK_len (link_of hi)
  have hz : sl.length = 0 ↔ labs.length = 0 := by
    have := hsh
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    constructor <;> intro _ <;> omega
  have hsp : ∀ b : Bool, ((if b then 1 else 0) == 1) = b := by intro b; cases b <;> rfl
  have hcp' : compat q (spareOf q sl) sl.length labs.length q' (spareOf q' sl') = true := by
    rw [← hl2]; exact hcp
  have hc1 : compat q (spareOf q sl) sl.length labs.length q'
      ((if spareOf q' sl' then 1 else 0) == 1) = true := by
    rw [hsp]; exact hcp'
  have hc2 : compat q' (spareOf q' sl') sl'.length labs'.length q
      ((if spareOf q sl then 1 else 0) == 1) = true := by
    rw [hsp, hl2, ← hl1]; exact compat_symm hz hcp'
  have hc3 : compat q ((if spareOf q sl then 1 else 0) == 1) sl.length labs.length q'
      ((if spareOf q' sl' then 1 else 0) == 1) = true := by
    rw [hsp, hsp]; exact hcp'
  have e1 : lowF (rowAt (packRows (c.low.getD k [])) (liOf q mask sl labs)) posB ≤
      dir12 c.sc c.prm k q mask sl labs (freeCnt q' mask') (bitsVal q' mask' labs') q'
        (hitsK q' mask') := by
    have := hall1 _ hB hc1
    exact this
  have e2 : lowF (rowAt (packRows (c.low.getD k [])) (liOf q' mask' sl' labs')) posA ≤
      dir12 c.sc c.prm k q' mask' sl' labs' (freeCnt q mask) (bitsVal q mask labs) q
        (hitsK q mask) := by
    have := hall2 _ hA' hc2
    exact this
  have e3 : 0 ≤ lowF (rowAt (packRows (c.low.getD k [])) (liOf q mask sl labs)) posB +
      lowF (rowAt (packRows (c.low.getD k [])) (liOf q' mask' sl' labs')) posA :=
    by
    have := chk2_spec h2 hsh hA hB hc3
    exact this
  rw [hitsK_eq (mask_lt0 hi')] at e1
  rw [hitsK_eq (mask_lt0 hi)] at e2
  exact e3.trans (add_le_add e1 e2)

end DegreeTwo.Count12
