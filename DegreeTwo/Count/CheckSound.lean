module

public import Mathlib.Tactic
public import DegreeTwo.Count.Defs

@[expose] public section

/-!
# Soundness of the kernel checks

`Cert.good`: if the head check and all level checks of a packed certificate evaluate to `true`,
its scores satisfy `Good`. No graphs here.
-/

namespace DegreeTwo.Count
open DegreeTwo.Cover (force forceL force_eq forceL_eq)

set_option maxRecDepth 100000 in
/-- Every type `0` item has the read signature of a listed one. -/
theorem cov0_ok : cov0 = true := by decide +kernel

/-! ## Small facts -/

theorem typeOK_mem {q : ℕ} (hq : typeOK q = true) : q ∈ [0, 2, 3, 4, 5] := by
  simp only [typeOK, Bool.or_eq_true, beq_iff_eq] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem extSlots_lt {q s : ℕ} (hq : typeOK q = true) (hs : (extSlots q).contains s = true) :
    s < 8 := by
  rw [List.contains_iff_mem] at hs
  have := typeOK_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [extSlots, nslots] at hs <;> omega

theorem freeCnt_lt (q m : ℕ) : freeCnt q m < 5 := by
  unfold freeCnt; omega

theorem bitsVal_lt (q m : ℕ) : ∀ labs : List ℕ, bitsVal q m labs < 2 ^ labs.length
  | [] => by simp [bitsVal]
  | a :: as => by
    have := bitsVal_lt q m as
    simp only [bitsVal, List.length_cons, pow_succ]
    split <;> omega

theorem getD_mem {α : Type _} {l : List α} {i : ℕ} {d : α} (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-! ## Links -/

private def memB (q : ℕ) (x : List ℕ × List ℕ) : Bool := !linkOK q x.1 x.2 ||
    (allLinks q).contains x

set_option maxRecDepth 100000 in
private theorem links_all : ([0, 2, 3, 4, 5].all fun q => (List.range 8).all fun s =>
    (List.range 8).all fun t => (List.range 4).all fun a => (List.range 4).all fun b =>
      memB q ([], []) && memB q ([s], [a]) && memB q ([s], [a, b]) && memB q ([s, t], [a]) &&
        memB q ([s, t], [a, b])) = true := by
  decide +kernel

private theorem memB_spec {q : ℕ} {x : List ℕ × List ℕ} (hm : memB q x = true)
    (h : linkOK q x.1 x.2 = true) : x ∈ allLinks q := by
  simp only [memB, h, Bool.not_true, Bool.false_or] at hm
  exact List.contains_iff_mem.mp hm

/-- The generated lists contain every link. -/
theorem linkOK_mem {q : ℕ} {sl labs : List ℕ} (hq : typeOK q = true) (h : linkOK q sl labs = true) :
    (sl, labs) ∈ allLinks q := by
  have hA := links_all
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hA
  have hq' := typeOK_mem hq
  rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩ <;> rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩
  all_goals try (simp [linkOK] at h; done)
  · exact memB_spec (hA q hq' 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega)).1.1.1.1 h
  · have h' := h
    simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨hs, ha⟩, -⟩ := h'
    exact memB_spec (hA q hq' s (extSlots_lt hq hs) 0 (by omega) a ha 0 (by omega)).1.1.1.2 h
  · have h' := h
    simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨hs, ha⟩, hb⟩, -⟩, -⟩ := h'
    exact memB_spec (hA q hq' s (extSlots_lt hq hs) 0 (by omega) a ha b hb).1.1.2 h
  · have h' := h
    simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨⟨⟨hs, ht⟩, -⟩, -⟩, ha⟩, -⟩, -⟩ := h'
    exact memB_spec (hA q hq' s (extSlots_lt hq hs) t (extSlots_lt hq ht) a ha 0 (by omega)).1.2 h
  · have h' := h
    simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, -⟩, -⟩, ha⟩, hb⟩, -⟩, -⟩, -⟩ := h'
    exact memB_spec (hA q hq' s (extSlots_lt hq hs) t (extSlots_lt hq ht) a ha b hb).2 h

/-- The shapes of a link. -/
theorem linkOK_len {q : ℕ} {sl labs : List ℕ} (h : linkOK q sl labs = true) :
    (sl.length, labs.length) ∈ [(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)] := by
  rcases sl with _ | ⟨s, _ | ⟨t, _ | ⟨u, sl⟩⟩⟩ <;> rcases labs with _ | ⟨a, _ | ⟨b, _ | ⟨c, labs⟩⟩⟩
  all_goals first
    | (simp [linkOK] at h; done)
    | simp

/-- Plain form of `blockSum`. -/
theorem blockSum_eq (ρ : ℕ → ℕ → ℕ → ℤ) (d : BDesc) (ext : ℕ) :
    blockSum ρ d ext =
      (((sels d.t).filter fun sel => sel.contains 0 && selOK d sel ext).map fun sel =>
        (((List.range d.t).filter fun i => sel.getD i 0 == 0).map fun i =>
          ρ i (filled sel) (maskOf d sel ext i)).sum).sum := by
  simp only [blockSum, force_eq]

/-- Plain form of `selOK`. -/
theorem selOK_eq (d : BDesc) (sel : List ℕ) (ext : ℕ) :
    selOK d sel ext = (List.range d.t).all fun i =>
      sel.getD i 0 == 0 || isFree d.ty (maskOf d sel ext i) (sel.getD i 0 - 1) := by
  simp only [selOK, force_eq]

/-! ## The item check -/

/-- Meaning of `chk1Item`: all directed sums of the item are at least the listed bounds. -/
theorem chk1Item_spec (c : Cert) (k q mask : ℕ) (sl labs : List ℕ)
    (h : chk1Item (c.tab.getD k 0) (c.tab.getD (k + 1) 0) (c.low.getD k 0) (c.de.getD k 0) q mask
      sl labs = true)
    (b fv : ℕ) (hb : b < 5) (hfv : fv < 2 ^ sl.length) :
    lowAt (c.low.getD k 0) (repCode q mask sl labs) b fv ≤
      dirv c.scores c.prm k q mask sl b fv := by
  simp only [chk1Item, forceI_eq, forceIL_eq, force_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact h b hb fv hfv

/-- `chk1Item` as a function of the entries of the read signature. -/
private def chkSig (T0 T1 LT : ℕ) (de : ℤ) (q n m key f bv : ℕ) (A : List ℕ) (B : List (List ℕ)) :
    Bool :=
  (List.range 5).all fun b => (List.range (2 ^ n)).all fun fv =>
    decide (lowAt LT (((n * 3 + m) * 5 + f) * 4 + bv) b fv ≤
      fld T0 (tabIdx q key 0) + (A.map fun c => fld T0 (tabIdx q key (2 + c))).sum + de +
      ((b - popc n fv : ℕ) : ℤ) *
        (fld T1 (tabIdx q key 1) + (A.map fun c => fld T1 (tabIdx q key (2 + c))).sum) +
      pick (B.map fun l => fld T1 (tabIdx q (l.headD 0) 1) +
        (l.tail.map fun c => fld T1 (tabIdx q (l.headD 0) (2 + c))).sum) fv)

private theorem chk1Item_eq (T0 T1 LT : ℕ) (de : ℤ) (q mask : ℕ) (sl labs : List ℕ) :
    chk1Item T0 T1 LT de q mask sl labs =
      chkSig T0 T1 LT de q sl.length labs.length (keyOf q mask) (freeCnt q mask)
        (bitsVal q mask labs) (sl.map (clsOf q mask))
        (sl.map fun s => keyOf q (mask ||| 1 <<< s) :: sl.map (clsOf q (mask ||| 1 <<< s))) := by
  simp only [chk1Item, forceI_eq, forceIL_eq, force_eq, chkSig, List.map_map, Function.comp_def,
    List.headD_cons, List.tail_cons]
  rfl

private theorem flatten_inj {m : ℕ} : ∀ {B B' : List (List ℕ)}, B.length = B'.length →
    (∀ l ∈ B, l.length = m) → (∀ l ∈ B', l.length = m) → B.flatten = B'.flatten → B = B'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hn, _, _, _ => by simp at hn
  | _ :: _, [], hn, _, _, _ => by simp at hn
  | b :: B, b' :: B', hn, hB, hB', h => by
    simp only [List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hB b (by simp), hB' b' (by simp)])
    rw [h1, flatten_inj (by simpa using hn) (fun l hl => hB l (by simp [hl]))
      (fun l hl => hB' l (by simp [hl])) h2]

/-- For the packed scores, `chk1Item` only depends on the read signature. -/
theorem chk1Item_sig (T0 T1 LT : ℕ) (de : ℤ) {q mask mask' : ℕ} {sl labs sl' labs' : List ℕ}
    (h : sigOf q mask sl labs = sigOf q mask' sl' labs') :
    chk1Item T0 T1 LT de q mask sl labs = chk1Item T0 T1 LT de q mask' sl' labs' := by
  have hsig := h
  simp only [sigOf, List.cons_append, List.nil_append, List.cons.injEq, List.flatMap_def] at hsig
  obtain ⟨hn, hm, hk, hf, hb, -, hAB⟩ := hsig
  obtain ⟨hA, hBf⟩ := List.append_inj hAB (by simp [hn])
  have hB := flatten_inj (m := sl.length + 1) (by simp [hn]) (by simp) (by simp [hn]) hBf
  rw [chk1Item_eq, chk1Item_eq]
  congr 1

/-! ## The pair check -/

theorem item_chk {T0 T1 LT : ℕ} {de : ℤ} {k : ℕ} (h1 : chk1 T0 T1 LT de k = true)
    (hcov : cov0 = true) {q mask : ℕ} {sl labs : List ℕ} (hq : typeOK q = true)
    (hi : itemOK k q mask sl labs = true) : chk1Item T0 T1 LT de q mask sl labs = true := by
  have hi' := hi
  simp only [itemOK, Bool.and_eq_true, decide_eq_true_eq] at hi'
  obtain ⟨⟨⟨⟨hm, hv⟩, hp⟩, hl⟩, hs⟩ := hi'
  have hmem := linkOK_mem hq hl
  simp only [chk1, Bool.and_eq_true] at h1
  obtain ⟨hc, hr⟩ := h1
  have hq' := typeOK_mem hq
  by_cases hq0 : q = 0
  · subst hq0
    have hm' : mask < 256 := by simpa [nslots] using hm
    have hmem0 : (sl, labs) ∈ links0 := hmem
    have hlen : links0.length = 65 := by decide
    obtain ⟨li, hli, hget⟩ := List.mem_iff_getElem.mp hmem0
    have hgetD : links0.getD li ([], []) = (sl, labs) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some, hget]
    have hcv := List.all_eq_true.mp hcov mask (List.mem_range.mpr hm')
    have hcv := List.all_eq_true.mp hcv li (List.mem_range.mpr (by omega))
    simp only [force_eq, hgetD, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hcv
    obtain ⟨hh, hsig⟩ := hcv
    have hex : ∃ c ∈ canon0, sigOf 0 mask sl labs = sigOf 0 c.1 c.2.1 c.2.2 :=
      ⟨_, getD_mem hh, hsig⟩
    obtain ⟨c, hcmem, hsig⟩ := hex
    have hsig' := hsig
    simp only [sigOf, List.cons_append, List.cons.injEq] at hsig'
    obtain ⟨-, -, -, -, -, hpc, -⟩ := hsig'
    have h8 : nslots 0 = 8 := rfl
    rw [h8] at hpc hp
    have hpk : popc 8 c.1 ≤ k := by omega
    have hcc := List.all_eq_true.mp hc c hcmem
    simp only [decide_eq_true hpk, Bool.not_true, Bool.false_or] at hcc
    rw [chk1Item_sig T0 T1 LT de hsig]
    exact hcc
  · have hq4 : q ∈ [2, 3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq' ⊢
      omega
    have h2 := List.all_eq_true.mp hr q hq4
    have h3 := List.all_eq_true.mp h2 mask (List.mem_range.mpr hm)
    simp only [hv, decide_eq_true hp, Bool.and_true, Bool.not_true,
      Bool.false_or] at h3
    have h4 := List.all_eq_true.mp h3 (sl, labs) hmem
    simp only [hs, Bool.not_true, Bool.false_or] at h4
    exact h4

/-- The pair check of size `k` gives `PairOK`. -/
theorem Cert.pairOK (c : Cert) (hcov : cov0 = true) (k : ℕ) (h : c.chkPair k = true) :
    PairOK c.scores c.prm k := by
  simp only [Cert.chkPair, force_eq, forceI_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  intro q mask sl labs q' mask' sl' labs' hq hq' hi hi' hl1 hl2
  have c1 := item_chk h1 hcov hq hi
  have c2 := item_chk h1 hcov hq' hi'
  have hb1 : bitsVal q' mask' labs' < 2 ^ sl.length := by rw [hl1]; exact bitsVal_lt q' mask' labs'
  have hb2 : bitsVal q mask labs < 2 ^ sl'.length := by rw [hl2]; exact bitsVal_lt q mask labs
  have e1 := chk1Item_spec c k q mask sl labs c1 _ _ (freeCnt_lt q' mask') hb1
  have e2 := chk1Item_spec c k q' mask' sl' labs' c2 _ _ (freeCnt_lt q mask) hb2
  have hlk : linkOK q sl labs = true := by
    simp only [itemOK, Bool.and_eq_true] at hi
    exact hi.1.2
  have e3 := List.all_eq_true.mp h2 _ (linkOK_len hlk)
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at e3
  have e4 := e3 (freeCnt q mask) (freeCnt_lt q mask) (bitsVal q mask labs) (bitsVal_lt q mask labs)
    (freeCnt q' mask') (freeCnt_lt q' mask') (bitsVal q' mask' labs') hb1
  have hr1 : repCode q mask sl labs =
      ((sl.length * 3 + labs.length) * 5 + freeCnt q mask) * 4 + bitsVal q mask labs := rfl
  have hr2 : repCode q' mask' sl' labs' =
      ((labs.length * 3 + sl.length) * 5 + freeCnt q' mask') * 4 + bitsVal q' mask' labs' := by
    unfold repCode
    rw [hl2, ← hl1]
  rw [← hr1, ← hr2] at e4
  linarith

/-! ## Blocks and dummies -/

theorem chkBlock_spec {S : Scores} {P : Prm} {d : BDesc} {k : ℕ} (h : chkBlock S P d k = true)
    {ext : ℕ} (he : extOK d ext k = true) :
    0 ≤ blockSum (fun _ dd mask => resid S P d.t k (k + dd) d.ty mask) d ext := by
  have he' := he
  simp only [extOK, Bool.and_eq_true, decide_eq_true_eq] at he'
  have h1 := List.all_eq_true.mp h ext (List.mem_range.mpr he'.1)
  simp only [he, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

theorem chkDummy_spec {S : Scores} {j : ℕ} (h : chkDummy S j = true) {q mask s : ℕ}
    (hq : typeOK q = true) (hm : mask < 2 ^ nslots q) (hv : validM q mask = true)
    (hp : popc (nslots q) mask ≤ j) (hs : s ∈ extSlots q) (h1 : isSingle (lmask q s) = true)
    (hb : mask.testBit s = false) : 0 ≤ S.rt j q mask s := by
  have h2 := List.all_eq_true.mp h q (typeOK_mem hq)
  have h3 := List.all_eq_true.mp h2 mask (List.mem_range.mpr hm)
  simp only [hv, decide_eq_true hp, Bool.and_true, Bool.not_true,
    Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 s hs
  simp only [h1, hb, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at h4
  exact h4

/-- **Soundness of the checks of one order.** -/
theorem Cert.good (c : Cert) (hh : c.headOK = true) (hl : ∀ k, k < c.n → c.levelOK k = true) :
    Good c.scores c.prm := by
  simp only [Cert.headOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hh
  obtain ⟨⟨hn, hL⟩, hrel⟩ := hh
  have hlev : ∀ k, k < c.n → ((decide (c.n < k + 2) || c.chkPair k) = true ∧
      (descs.all fun d => decide (c.n < k + d.t) || chkBlock c.scores c.prm d k) = true) ∧
      chkDummy c.scores k = true := by
    intro k hk
    have := hl k hk
    simp only [Cert.levelOK, Bool.and_eq_true] at this
    exact this
  have ht : ∀ d ∈ descs, 1 ≤ d.t := by decide
  refine ⟨hn, hL, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j + 1 < c.n := hj
    exact hrel j (by omega)
  · intro k hk
    have hk' : k + 2 ≤ c.n := hk
    have h1 := (hlev k (by omega)).1.1
    simp only [decide_eq_false (show ¬ c.n < k + 2 by omega), Bool.false_or] at h1
    exact Cert.pairOK c cov0_ok k h1
  · intro d hd k ext hk he
    have hk' : k + d.t ≤ c.n := hk
    have h1 := ht d hd
    have h2 := List.all_eq_true.mp (hlev k (by omega)).1.2 d hd
    simp only [decide_eq_false (show ¬ c.n < k + d.t by omega), Bool.false_or] at h2
    exact chkBlock_spec h2 he
  · intro j q mask s hj hq hm hv hp hs h1 hb
    exact chkDummy_spec (hlev j hj).2 hq hm hv hp hs h1 hb

end DegreeTwo.Count
