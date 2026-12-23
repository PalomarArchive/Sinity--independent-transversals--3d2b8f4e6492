module

public import DegreeTwo.Count.CheckSound
public import DegreeTwo.Count11.Defs

@[expose] public section

/-!
# The kernel checks of order eleven establish `Good11`

`Cert11.good`: if the head check and all level checks of a certificate evaluate to `true`, its
scores, additions and parameters satisfy `Good11`. The analogue of `Cert.good`
(`Count/CheckSound.lean`) for the checks of `Count11/Defs.lean`.
-/

namespace DegreeTwo.Count11
open DegreeTwo.Count
open DegreeTwo.Cover (force forceL force_eq forceL_eq)

/-! ## The item check -/

/-- `pick` of a map is additive. -/
private theorem pick_map3 (f g r : ℕ → ℤ) (c : ℤ) : ∀ (l : List ℕ) (fv : ℕ),
    pick (l.map fun s => f s + g s * c + r s) fv =
      pick (l.map fun s => f s + r s) fv + pick (l.map g) fv * c
  | [], _ => by simp [pick]
  | a :: l, fv => by
    simp only [List.map_cons, pick, pick_map3 f g r c l (fv / 2)]
    split_ifs <;> ring

/-- Meaning of `chk1Item11`: all directed sums (with the hit payments) are at least the bound. -/
theorem chk1Item11_spec (C : Cert11) (k q mask : ℕ) (sl labs : List ℕ)
    (h : chk1Item11 (C.c.tab.getD k 0) (C.c.tab.getD (k + 1) 0) (C.xt.getD k 0)
      (C.xt.getD (k + 1) 0) (C.low.getD k []) (C.c.de.getD k 0) q mask sl labs = true)
    (b fv : ℕ) (hb : b < 5) (hfv : fv < 2 ^ sl.length) :
    lowAt ((C.low.getD k []).getD (caseIdx sl.length labs.length (role q sl labs)) 0)
        (repIdx q mask labs) b fv ≤
      dirv (shiftS C.c.scores C.extra.e b) C.c.prm k q mask sl b fv := by
  simp only [chk1Item11, forceI_eq, forceIL_eq, force_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have h1 := h b hb fv hfv
  have hp := pick_map3 (fun s => wAt (C.c.tab.getD (k + 1) 0) q (mask ||| 1 <<< s))
    (fun s => eAt (C.xt.getD (k + 1) 0) q (mask ||| 1 <<< s))
    (fun s => sumRtAt (C.c.tab.getD (k + 1) 0) q (mask ||| 1 <<< s) sl) ((4 : ℤ) - (b : ℤ)) sl fv
  have e : dirv (shiftS C.c.scores C.extra.e b) C.c.prm k q mask sl b fv =
      (vAt (C.c.tab.getD k 0) q mask + eAt (C.xt.getD k 0) q mask * ((4 : ℤ) - (b : ℤ)) +
        sumRtAt (C.c.tab.getD k 0) q mask sl) + C.c.de.getD k 0 +
      ((b - popc sl.length fv : ℕ) : ℤ) * (wAt (C.c.tab.getD (k + 1) 0) q mask +
        eAt (C.xt.getD (k + 1) 0) q mask * ((4 : ℤ) - (b : ℤ)) +
        sumRtAt (C.c.tab.getD (k + 1) 0) q mask sl) +
      pick (sl.map fun s => wAt (C.c.tab.getD (k + 1) 0) q (mask ||| 1 <<< s) +
        eAt (C.xt.getD (k + 1) 0) q (mask ||| 1 <<< s) * ((4 : ℤ) - (b : ℤ)) +
        sumRtAt (C.c.tab.getD (k + 1) 0) q (mask ||| 1 <<< s) sl) fv := rfl
  rw [e, hp]
  linarith

/-- `chk1Item11` as a function of the entries of the read signature and the role. -/
private def chkSig11 (T0 T1 X0 X1 : ℕ) (LT : List ℕ) (de : ℤ) (q n m x key f bv : ℕ) (A : List ℕ)
    (B : List (List ℕ)) : Bool :=
  (List.range 5).all fun b => (List.range (2 ^ n)).all fun fv =>
    decide (lowAt (LT.getD (caseIdx n m x) 0) (f * 4 + bv) b fv ≤
      fld T0 (tabIdx q key 0) + (A.map fun c => fld T0 (tabIdx q key (2 + c))).sum + de +
        fld X0 (xIdx q key 0) * (4 - (b : ℤ)) +
      ((b - popc n fv : ℕ) : ℤ) *
        (fld T1 (tabIdx q key 1) + (A.map fun c => fld T1 (tabIdx q key (2 + c))).sum +
          fld X1 (xIdx q key 0) * (4 - (b : ℤ))) +
      pick (B.map fun l => fld T1 (tabIdx q (l.headD 0) 1) +
        (l.tail.map fun c => fld T1 (tabIdx q (l.headD 0) (2 + c))).sum) fv +
      pick (B.map fun l => fld X1 (xIdx q (l.headD 0) 0)) fv * (4 - (b : ℤ)))

private theorem chk1Item11_eq (T0 T1 X0 X1 : ℕ) (LT : List ℕ) (de : ℤ) (q mask : ℕ)
    (sl labs : List ℕ) :
    chk1Item11 T0 T1 X0 X1 LT de q mask sl labs =
      chkSig11 T0 T1 X0 X1 LT de q sl.length labs.length (role q sl labs) (keyOf q mask)
        (freeCnt q mask) (bitsVal q mask labs) (sl.map (clsOf q mask))
        (sl.map fun s => keyOf q (mask ||| 1 <<< s) :: sl.map (clsOf q (mask ||| 1 <<< s))) := by
  simp only [chk1Item11, forceI_eq, forceIL_eq, force_eq, chkSig11, List.map_map,
    Function.comp_def, List.headD_cons, List.tail_cons]
  rfl

private theorem flatten_inj11 {m : ℕ} : ∀ {B B' : List (List ℕ)}, B.length = B'.length →
    (∀ l ∈ B, l.length = m) → (∀ l ∈ B', l.length = m) → B.flatten = B'.flatten → B = B'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hn, _, _, _ => by simp at hn
  | _ :: _, [], hn, _, _, _ => by simp at hn
  | b :: B, b' :: B', hn, hB, hB', h => by
    simp only [List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hB b (by simp), hB' b' (by simp)])
    rw [h1, flatten_inj11 (by simpa using hn) (fun l hl => hB l (by simp [hl]))
      (fun l hl => hB' l (by simp [hl])) h2]

private theorem role_zero (sl labs : List ℕ) : role 0 sl labs = 0 := by
  simp [role]

private theorem role_eq0 {q : ℕ} {sl labs : List ℕ}
    (h : sl.length ≠ labs.length ∨ sl.length = 0) : role q sl labs = 0 := by
  unfold role
  have hc : (q == 0 || sl.length != labs.length || sl.length == 0) = true := by
    rcases h with h | h <;> simp [h]
  rw [ite_eq_left hc]

private theorem role_lt (q : ℕ) (sl labs : List ℕ) : role q sl labs < 4 := by
  unfold role
  split_ifs <;> omega

/-- For type `0`, `chk1Item11` only depends on the read signature. -/
private theorem chk1Item11_sig (T0 T1 X0 X1 : ℕ) (LT : List ℕ) (de : ℤ) {mask mask' : ℕ}
    {sl labs sl' labs' : List ℕ} (h : sigOf 0 mask sl labs = sigOf 0 mask' sl' labs') :
    chk1Item11 T0 T1 X0 X1 LT de 0 mask sl labs =
      chk1Item11 T0 T1 X0 X1 LT de 0 mask' sl' labs' := by
  have hsig := h
  simp only [sigOf, List.cons_append, List.nil_append, List.cons.injEq, List.flatMap_def] at hsig
  obtain ⟨hn, hm, hk, hf, hb, -, hAB⟩ := hsig
  obtain ⟨hA, hBf⟩ := List.append_inj hAB (by simp [hn])
  have hB := flatten_inj11 (m := sl.length + 1) (by simp [hn]) (by simp) (by simp [hn]) hBf
  rw [chk1Item11_eq, chk1Item11_eq, role_zero, role_zero]
  congr 1

theorem item_chk11 {T0 T1 X0 X1 : ℕ} {LT : List ℕ} {de : ℤ} {k : ℕ}
    (h1 : chk1_11 T0 T1 X0 X1 LT de k = true)
    (hcov : cov0 = true) {q mask : ℕ} {sl labs : List ℕ} (hq : typeOK q = true)
    (hi : itemOK k q mask sl labs = true) : chk1Item11 T0 T1 X0 X1 LT de q mask sl labs = true := by
  have hi' := hi
  simp only [itemOK, Bool.and_eq_true, decide_eq_true_eq] at hi'
  obtain ⟨⟨⟨⟨hm, hv⟩, hp⟩, hl⟩, hs⟩ := hi'
  have hmem := linkOK_mem hq hl
  simp only [chk1_11, Bool.and_eq_true] at h1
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
    rw [chk1Item11_sig T0 T1 X0 X1 LT de hsig]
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

/-! ## The pair check -/

private theorem chk2x_use {LT : List ℕ} {h g : ℕ} {roles : List ℕ} (hc : chk2x LT h g roles = true)
    {x y : ℕ} (hx : x ∈ roles) (hy : y ∈ roles) (he : excl x y h = false) {f bits b fl : ℕ}
    (hf : f < 5) (hbits : bits < 2 ^ g) (hb : b < 5) (hfl : fl < 2 ^ h) :
    0 ≤ lowAt (LT.getD (caseIdx h g x) 0) (f * 4 + bits) b fl +
      lowAt (LT.getD (caseIdx g h y) 0) (b * 4 + fl) f bits := by
  simp only [chk2x, force_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true] at hc
  rcases hc x hx y hy with h' | h'
  · rw [he] at h'
    exact absurd h' (by decide)
  · exact h' f hf bits hbits b hb fl hfl

private theorem mem4 {x : ℕ} (h : x < 4) : x ∈ [0, 1, 2, 3] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The pair check of size `k` gives `PairOK11`. -/
theorem Cert11.pairOK (C : Cert11) (k : ℕ) (h : C.chkPair k = true) :
    PairOK11 C.c.scores C.extra C.c.prm k := by
  simp only [Cert11.chkPair, force_eq, forceL_eq, forceI_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  intro q mask sl labs q' mask' sl' labs' hq hq' hi hi' hl1 hl2 hex
  have c1 := item_chk11 h1 cov0_ok hq hi
  have c2 := item_chk11 h1 cov0_ok hq' hi'
  have hb1 : bitsVal q' mask' labs' < 2 ^ sl.length := by rw [hl1]; exact bitsVal_lt q' mask' labs'
  have hb2 : bitsVal q mask labs < 2 ^ sl'.length := by rw [hl2]; exact bitsVal_lt q mask labs
  have e1 := chk1Item11_spec C k q mask sl labs c1 _ _ (freeCnt_lt q' mask') hb1
  have e2 := chk1Item11_spec C k q' mask' sl' labs' c2 _ _ (freeCnt_lt q mask) hb2
  rw [hl2, ← hl1] at e2
  have hlk : linkOK q sl labs = true := by
    simp only [itemOK, Bool.and_eq_true] at hi
    exact hi.1.2
  have hcase := linkOK_len hlk
  simp only [chk2_11, Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨c00, c12⟩, c21⟩, c11⟩, c22⟩ := h2
  have hR : ∃ roles, chk2x (C.low.getD k []) sl.length labs.length roles = true ∧
      role q sl labs ∈ roles ∧ role q' sl' labs' ∈ roles := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hcase
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨[0], by rw [ha, hb]; exact c00, ?_, ?_⟩
      · rw [role_eq0 (Or.inr ha)]; simp
      · rw [role_eq0 (Or.inr (by omega))]; simp
    · exact ⟨_, by rw [ha, hb]; exact c11, mem4 (role_lt _ _ _), mem4 (role_lt _ _ _)⟩
    · refine ⟨[0], by rw [ha, hb]; exact c12, ?_, ?_⟩
      · rw [role_eq0 (Or.inl (by omega))]; simp
      · rw [role_eq0 (Or.inl (by omega))]; simp
    · refine ⟨[0], by rw [ha, hb]; exact c21, ?_, ?_⟩
      · rw [role_eq0 (Or.inl (by omega))]; simp
      · rw [role_eq0 (Or.inl (by omega))]; simp
    · exact ⟨_, by rw [ha, hb]; exact c22, mem4 (role_lt _ _ _), mem4 (role_lt _ _ _)⟩
  obtain ⟨roles, hc, hx, hy⟩ := hR
  have e4 := chk2x_use hc hx hy hex (freeCnt_lt q mask) (bitsVal_lt q mask labs)
    (freeCnt_lt q' mask') hb1
  have hr1 : repIdx q mask labs = freeCnt q mask * 4 + bitsVal q mask labs := rfl
  have hr2 : repIdx q' mask' labs' = freeCnt q' mask' * 4 + bitsVal q' mask' labs' := rfl
  rw [← hr1, ← hr2] at e4
  linarith

/-! ## Blocks -/

theorem chkBlock11_spec {S : Scores} {E : Extra} {P : Prm} {d : BDesc} {k : ℕ}
    (h : chkBlock11 S E P d k = true) {ext : ℕ} (he : extOK d ext k = true) :
    0 ≤ blockSum (fun _ dd mask =>
      resid S P d.t k (k + dd) d.ty mask - P.L * E.x (k + dd) d.ty mask) d ext := by
  have he' := he
  simp only [extOK, Bool.and_eq_true, decide_eq_true_eq] at he'
  have h1 := List.all_eq_true.mp h ext (List.mem_range.mpr he'.1)
  simp only [he, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

/-! ## Soundness -/

/-- **Soundness of the checks of order eleven.** -/
theorem Cert11.good (C : Cert11) (hh : C.headOK = true)
    (hl : ∀ k, k < C.c.n → C.levelOK k = true) : Good11 C.c.scores C.extra C.c.prm := by
  simp only [Cert11.headOK, Bool.and_eq_true] at hh
  obtain ⟨⟨⟨hc, h2⟩, hu⟩, hq⟩ := hh
  simp only [Cert.headOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hc
  obtain ⟨⟨hn, hL⟩, hrel⟩ := hc
  have h2' : 2 ≤ C.c.n := of_decide_eq_true h2
  have hlev : ∀ k, k < C.c.n → (((decide (C.c.n < k + 2) || C.chkPair k) = true ∧
      (descs.all fun d => decide (C.c.n < k + d.t) ||
        chkBlock11 C.c.scores C.extra C.c.prm d k) = true) ∧
      chkDummy C.c.scores k = true) ∧ C.chkX k = true := by
    intro k hk
    have := hl k hk
    simp only [Cert11.levelOK, Bool.and_eq_true] at this
    exact this
  have hQ : ∀ q, typeOK q = true →
      mvOK q (C.mv.getD (qIdx q) []) = true ∧
      C.c0.getD (qIdx q) 0 = c0Def C.c.n (C.mv.getD (qIdx q) []) ∧
      ∀ mask, mask < 2 ^ nslots q → dlAt C.dlt q mask = dlDef (C.mv.getD (qIdx q) []) mask := by
    intro q hq0
    have h1 := List.all_eq_true.mp hq q (typeOK_mem hq0)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨hmv, hc0⟩, hdl⟩ := h1
    refine ⟨hmv, hc0, fun mask hm => ?_⟩
    have := List.all_eq_true.mp hdl mask (List.mem_range.mpr hm)
    simpa only [beq_iff_eq] using this
  have hX : ∀ j q mask, j < C.c.n → typeOK q = true → mask < 2 ^ nslots q →
      validM q mask = true → popc (nslots q) mask ≤ j →
      0 ≤ eAt (C.xt.getD j 0) q mask ∧
      xAt (C.xt.getD j 0) q mask = eAt (C.xt.getD j 0) q mask *
        (2 * (j : ℤ) - (hitsM q mask : ℤ)) + C.adjK j q mask := by
    intro j q mask hj hq0 hm hv hp
    have h1 := (hlev j hj).2
    simp only [Cert11.chkX, force_eq] at h1
    have h3 := List.all_eq_true.mp h1 q (typeOK_mem hq0)
    have h4 := List.all_eq_true.mp h3 mask (List.mem_range.mpr hm)
    simp only [hv, decide_eq_true hp, Bool.and_true, Bool.not_true, Bool.false_or, forceI_eq,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
    exact h4
  have ht : ∀ d ∈ descs, 1 ≤ d.t := by decide
  refine ⟨h2', hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j + 1 < C.c.n := hj
    exact hrel j (by omega)
  · intro k hk
    have hk' : k + 2 ≤ C.c.n := hk
    have h1 := (hlev k (by omega)).1.1.1
    simp only [decide_eq_false (show ¬ C.c.n < k + 2 by omega), Bool.false_or] at h1
    exact Cert11.pairOK C k h1
  · intro d hd k ext hk he
    have hk' : k + d.t ≤ C.c.n := hk
    have h1 := ht d hd
    have h2 := List.all_eq_true.mp (hlev k (by omega)).1.1.2 d hd
    simp only [decide_eq_false (show ¬ C.c.n < k + d.t by omega), Bool.false_or] at h2
    exact chkBlock11_spec h2 he
  · intro j q mask s hj hq0 hm hv hp hs h1 hb
    exact chkDummy_spec (hlev j hj).1.2 hq0 hm hv hp hs h1 hb
  · intro j q mask hj hq0 hm hv hp
    exact (hX j q mask hj hq0 hm hv hp).1
  · intro j q mask hj hq0 hm hv hp
    have hx := (hX j q mask hj hq0 hm hv hp).2
    obtain ⟨-, hc0, hdl⟩ := hQ q hq0
    have hadj : C.adjK j q mask = adjv C.extra C.c.n j q mask := by
      unfold Cert11.adjK adjv
      rw [hc0, hdl mask hm]
      rfl
    have hx' : C.extra.x j q mask = C.extra.e j q mask * (2 * (j : ℤ) - (hitsM q mask : ℤ)) +
        adjv C.extra C.c.n j q mask := by
      rw [← hadj]
      exact hx
    exact hx'
  · intro j hj
    have hj' : j ≤ C.c.n := hj
    have h1 := List.all_eq_true.mp hu j (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1
  · intro q hq0 m hm
    have h1 := List.all_eq_true.mp (hQ q hq0).1 m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨h0, hne⟩, hpi⟩ := h1
    refine ⟨h0, ?_, fun π hπ => List.all_eq_true.mp hpi π hπ⟩
    intro hnil
    rw [hnil] at hne
    simp at hne

end DegreeTwo.Count11
