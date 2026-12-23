module

public import DegreeTwo.GroupedDeletion.Mixed
public import DegreeTwo.GroupedDeletion.Rows

@[expose] public section

/-!
# `mixed`: grouping over `B`, the nine-cycle row `C` and a row `L`

The section "A within a nine-cycle" of `dtc/linked/mixed.md`, last case. `C` is the row of
`c1`, whose labels are `c1.2` (the note's `C_4`), `c5`, `c6`, `c7`; `β`, `γ` are the outside
labels of the nine-cycle; `L` is the row of `d1`.

Plan: index facts for the frame (`c1` at `1`, `d1` at `3`, `(C, c5)` at `9`, `β` at `7`, the
other labels of `C` and `L` at no index); the sum over the labels of `C` is `H` (`sumC`); the
sum over the labels of `L` is nonnegative by `threeRowAt_spec` with the weights `1/3`
(`sumL`). -/

noncomputable section
open Classical
namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R} {r s b : R} {αl δl : Label} {c1 d1 d2 : Vertex R}
  {c5 c6 c7 : Label} {β γ : Vertex R}

/-- The hypotheses of `mixed_three_rows` besides `MixedPos`. -/
private structure TR (G : Graph R) (r s b : R) (c1 d1 d2 : Vertex R) (c5 c6 c7 : Label)
    (β γ : Vertex R) : Prop where
  hC : c1.2 ≠ c5 ∧ c1.2 ≠ c6 ∧ c1.2 ≠ c7 ∧ c5 ≠ c6 ∧ c5 ≠ c7 ∧ c6 ≠ c7
  hc5 : ∀ v, G.adj (c1.1, c5) v ↔ v = (r, 2) ∨ v = γ
  hc6 : ∀ v, G.adj (c1.1, c6) v ↔ v = β ∨ v = γ
  hβ : G.adj β (r, 1)
  hβrow : β.1 ≠ r ∧ β.1 ≠ s ∧ β.1 ≠ b ∧ β.1 ≠ c1.1 ∧ β.1 ≠ d1.1
  hγrow : γ.1 ≠ r ∧ γ.1 ≠ s ∧ γ.1 ≠ b ∧ γ.1 ≠ c1.1
  hc7 : ∀ v, G.adj (c1.1, c7) v → v.1 ≠ r ∧ v.1 ≠ s
  hbC : ∀ l m, ¬ G.adj (b, l) (c1.1, m)
  hCb : c1.1 ≠ b
  hLb : d1.1 ≠ b
  hLC : d1.1 ≠ c1.1
  hLr : ∀ l a, ¬ G.adj (d1.1, l) (r, a)
  hLs : ∀ l a, G.adj (d1.1, l) (s, a) → l = d1.2

set_option hygiene false in
local notation "fF" => mixedF G r s b αl δl c1 d1 d2
set_option hygiene false in
local notation "DD" => Dset 2 (rows2 r s)
set_option hygiene false in
local notation "bR" => oRow r s b h.hbr h.hbs
set_option hygiene false in
local notation "cR" => oRow r s c1.1 h.c1r h.c1s
set_option hygiene false in
local notation "lR" => oRow r s d1.1 h.d1r h.d1s
set_option hygiene false in
local notation "βR" => oRow r s β.1 T.hβrow.1 T.hβrow.2.1
set_option hygiene false in
local notation "Q2" => insert (oRow r s c1.1 h.c1r h.c1s) ({oRow r s b h.hbr h.hbs} : Finset _)
set_option hygiene false in
local notation "Q3" => insert (oRow r s d1.1 h.d1r h.d1s)
  (insert (oRow r s c1.1 h.c1r h.c1s) ({oRow r s b h.hbr h.hbs} : Finset _))

/-! ## Generalities -/

private lemma notD (j : ↥((Dset 2 (rows2 r s))ᶜ)) : j.val ≠ r ∧ j.val ≠ s := by
  have h0 := Finset.mem_compl.mp j.2
  have this : j.val ∉ ({r, s} : Finset R) := by rw [← Dset_rows2]; exact h0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
  exact this

omit [Fintype R] in
private lemma lab_row (r s : R) (a : ℕ) :
    (lab (rows2 r s) a).1 = r ∨ (lab (rows2 r s) a).1 = s := by
  show (if a / 4 = 0 then r else s) = r ∨ (if a / 4 = 0 then r else s) = s
  by_cases ha : a / 4 = 0
  · left; rw [ite_eq_left ha]
  · right; rw [ite_eq_right ha]

private lemma sum4 (g : Label → ℤ) {a b c d : Label} (hC : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
    b ≠ d ∧ c ≠ d) :
    ∑ m, g m = g a + g b + g c + g d := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hC
  have hu : (Finset.univ : Finset Label) = {a, b, c, d} := by
    revert a b c d; decide
  rw [hu, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  ring

/-- An index carries a neighbour of some deleted label. -/
private lemma idx_adj (h : MixedPos G r s b αl δl c1 d1 d2) {i : ℕ}
    {u : Vertex ↥((Dset 2 (rows2 r s))ᶜ)} (hu : fF i = some u) :
    ∃ a, G.adj (includeV u) (lab (rows2 r s) a) := by
  have hR := mixed_realizes h
  have hi := hR.f_lt i u hu
  have hlen : mixedB.D.length = 21 := by decide
  rw [hlen] at hi
  have hmem : (mixedB.D.getD i []).headD 0 ∈ mixedB.D.getD i [] := by
    interval_cases i <;> decide
  exact ⟨_, hR.f_adj i u hu _ hmem⟩

/-- A label without neighbours in `r`, `s` sits at no index. -/
private lemma no_idx (h : MixedPos G r s b αl δl c1 d1 d2) {v : Vertex ↥((Dset 2 (rows2 r s))ᶜ)}
    (hv : ∀ w, G.adj (includeV v) w → w.1 ≠ r ∧ w.1 ≠ s) : ∀ j, fF j ≠ some v := by
  intro j hj
  obtain ⟨a, ha⟩ := idx_adj h hj
  rcases lab_row r s a with e | e
  · exact (hv _ ha).1 e
  · exact (hv _ ha).2 e

/-- The row of the label at a named index. -/
private lemma row_at (h : MixedPos G r s b αl δl c1 d1 d2) {i : ℕ} (hi : i < 5)
    {u : Vertex ↥((Dset 2 (rows2 r s))ᶜ)} (hu : fF i = some u) :
    includeV u = mixedNm b αl δl c1 d1 d2 i := by
  obtain ⟨u', hu', hinc⟩ := mixed_at h hi
  rw [hu'] at hu
  obtain rfl := Option.some.inj hu
  exact hinc

omit [Fintype R] in
private lemma not_named {v : Vertex R} (h0 : v.1 ≠ b) (h1 : v ≠ c1) (h3 : v ≠ d1) (h4 : v ≠ d2) :
    ∀ j < 5, mixedNm b αl δl c1 d1 d2 j ≠ v := by
  intro j hj
  interval_cases j
  · exact fun e => h0 (congrArg Prod.fst e).symm
  · exact fun e => h1 e.symm
  · exact fun e => h0 (congrArg Prod.fst e).symm
  · exact fun e => h3 e.symm
  · exact fun e => h4 e.symm

/-- If the second index of a deleted label carries a label, so does the first, another one. -/
private lemma snd_idx {a : ℕ} (ha : a < 8) {u : Vertex ↥((Dset 2 (rows2 r s))ᶜ)}
    (hu : fF (5 + 2 * a + 1) = some u) : ∃ w, fF (5 + 2 * a) = some w ∧ w ≠ u := by
  change frameF G 2 (rows2 r s) (mixedNm b αl δl c1 d1 d2) 5 (5 + 2 * a + 1) = some u at hu
  change ∃ w, frameF G 2 (rows2 r s) (mixedNm b αl δl c1 d1 d2) 5 (5 + 2 * a) = some w ∧ w ≠ u
  unfold frameF at hu ⊢
  rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hu
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [show (5 + 2 * a + 1 - 5) / 2 = a by omega, show (5 + 2 * a + 1 - 5) % 2 = 1 by omega] at hu
  rw [show (5 + 2 * a - 5) / 2 = a by omega, show (5 + 2 * a - 5) % 2 = 0 by omega]
  have hnd : (rest G 2 (rows2 r s) (mixedNm b αl δl c1 d1 d2) 5 a).Nodup := Finset.nodup_toList _
  generalize rest G 2 (rows2 r s) (mixedNm b αl δl c1 d1 d2) 5 a = l at hu hnd ⊢
  rcases l with _ | ⟨w, _ | ⟨u', t⟩⟩
  · simp at hu
  · simp at hu
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hu
    subst hu
    refine ⟨w, rfl, fun e => ?_⟩
    subst e
    simp at hnd

/-- A not named outside neighbour of the deleted label `a`, which has a named neighbour, sits
at the first index of `a`. -/
private lemma at_first (h : MixedPos G r s b αl δl c1 d1 d2) {a : ℕ} (ha : a < 8)
    {v : Vertex ↥((Dset 2 (rows2 r s))ᶜ)} {j0 : ℕ} (hj0 : j0 < 5)
    (hy : G.adj (mixedNm b αl δl c1 d1 d2 j0) (lab (rows2 r s) a))
    (hyv : mixedNm b αl δl c1 d1 d2 j0 ≠ includeV v)
    (hv : G.adj (includeV v) (lab (rows2 r s) a))
    (hvn : ∀ j < 5, mixedNm b αl δl c1 d1 d2 j ≠ includeV v) : fF (5 + 2 * a) = some v := by
  rcases frameF_cover (rowsInj2 h.hrs) (mixed_named h) (show a < 4 * 2 by omega) hv hvn with
    h1 | h1
  · exact h1
  · obtain ⟨w, hw, hwv⟩ := snd_idx ha h1
    obtain ⟨-, hwa, hwn⟩ := frameF_single hw (show 5 ≤ 5 + 2 * a by omega)
    rw [show (5 + 2 * a - 5) / 2 = a by omega] at hwa
    rcases nbr_cases G (G.symm hy) (G.symm hv) hyv (G.symm hwa) with e | e
    · exact absurd e.symm (hwn j0 hj0)
    · exact absurd (OneRow.includeV_inj e) hwv

/-! ## Index facts -/

private lemma F1 (h : MixedPos G r s b αl δl c1 d1 d2) : fF 1 = some (cR, c1.2) := by
  obtain ⟨u, hu, hinc⟩ := mixed_at h (i := 1) (by norm_num)
  rw [hu, OneRow.includeV_inj (hinc.trans rfl : includeV u = includeV ((cR, c1.2) :
    Vertex ↥((Dset 2 (rows2 r s))ᶜ)))]

private lemma F3 (h : MixedPos G r s b αl δl c1 d1 d2) : fF 3 = some (lR, d1.2) := by
  obtain ⟨u, hu, hinc⟩ := mixed_at h (i := 3) (by norm_num)
  rw [hu, OneRow.includeV_inj (hinc.trans rfl : includeV u = includeV ((lR, d1.2) :
    Vertex ↥((Dset 2 (rows2 r s))ᶜ)))]

private lemma uniq_named (h : MixedPos G r s b αl δl c1 d1 d2) {i : ℕ}
    (hi : mixedB.D.getD i [] = [0, 2] ∨ mixedB.D.getD i [] = [4, 6])
    {v : Vertex ↥((Dset 2 (rows2 r s))ᶜ)} (hv : fF i = some v) :
    ∀ j, fF j = some v → j = i := by
  intro j hj
  rcases (mixed_realizes h).f_co i j v hv hj with e | e
  · exact e.symm
  · obtain ⟨a, a', h1, -, -⟩ := coB_spec e
    rcases hi with hi | hi <;> rw [hi] at h1 <;> simp at h1

private lemma U1 (h : MixedPos G r s b αl δl c1 d1 d2) :
    ∀ j, fF j = some (cR, c1.2) → j = 1 :=
  uniq_named h (Or.inl (by decide)) (F1 h)

private lemma U3 (h : MixedPos G r s b αl δl c1 d1 d2) :
    ∀ j, fF j = some (lR, d1.2) → j = 3 :=
  uniq_named h (Or.inr (by decide)) (F3 h)

private lemma F9 (h : MixedPos G r s b αl δl c1 d1 d2) (T : TR G r s b c1 d1 d2 c5 c6 c7 β γ) :
    fF 9 = some (cR, c5) := by
  have hl2 : lab (rows2 r s) 2 = (r, 2) := rfl
  have hd2 : (c1.1, c5) ≠ d2 := by
    intro e
    have : G.adj (c1.1, c5) (s, 1) := by rw [e]; exact (h.d2_adj _).2 (Or.inl rfl)
    rcases (T.hc5 _).1 this with e' | e'
    · exact h.hrs (congrArg Prod.fst e').symm
    · exact T.hγrow.2.1 (congrArg Prod.fst e').symm
  exact at_first h (a := 2) (by norm_num) (j0 := 1) (by norm_num)
    (by rw [hl2]; exact (h.c1_adj _).2 (Or.inr rfl))
    (fun e => T.hC.1 (congrArg Prod.snd e))
    (by rw [hl2]; exact (T.hc5 _).2 (Or.inl rfl))
    (not_named T.hCb (fun e => T.hC.1 (congrArg Prod.snd e).symm)
      (fun e => T.hLC (congrArg Prod.fst e).symm) hd2)

private lemma U9 (h : MixedPos G r s b αl δl c1 d1 d2) (T : TR G r s b c1 d1 d2 c5 c6 c7 β γ) :
    ∀ j, fF j = some (cR, c5) → j = 9 := by
  intro j hj
  have hR := mixed_realizes h
  rcases hR.f_co 9 j _ (F9 h T) hj with e | e
  · exact e.symm
  · obtain ⟨a, a', h1, h2, hne⟩ := coB_spec e
    have h9 : mixedB.D.getD 9 [] = [2] := by decide
    rw [h9] at h1
    simp only [List.cons.injEq, and_true] at h1
    subst h1
    have hadj := hR.f_adj j _ hj a' (by rw [h2]; exact List.mem_singleton_self _)
    have hrow : (lab (rows2 r s) a').1 = s := by
      show (if a' / 4 = 0 then r else s) = s
      rw [ite_eq_right (by omega)]
    rcases (T.hc5 _).1 hadj with e' | e'
    · have := congrArg Prod.fst e'
      rw [hrow] at this
      exact absurd this.symm h.hrs
    · have := congrArg Prod.fst e'
      rw [hrow] at this
      exact absurd this.symm T.hγrow.2.1

private lemma F7 (h : MixedPos G r s b αl δl c1 d1 d2) (T : TR G r s b c1 d1 d2 c5 c6 c7 β γ) :
    fF 7 = some (βR, β.2) := by
  have hl1 : lab (rows2 r s) 1 = (r, 1) := rfl
  have hd2 : β ≠ d2 := by
    intro e
    have : G.adj d2 (r, 1) := by rw [← e]; exact T.hβ
    rcases (h.d2_adj _).1 this with e' | e' <;> exact h.hrs (congrArg Prod.fst e')
  exact at_first h (a := 1) (by norm_num) (j0 := 0) (by norm_num)
    (by rw [hl1]; exact (h.α_adj _).2 (Or.inr rfl))
    (fun e => T.hβrow.2.2.1 (congrArg Prod.fst e).symm)
    (by rw [hl1]; exact T.hβ)
    (not_named T.hβrow.2.2.1 (fun e => T.hβrow.2.2.2.1 (congrArg Prod.fst e))
      (fun e => T.hβrow.2.2.2.2 (congrArg Prod.fst e)) hd2)

private lemma tb7 (h : MixedPos G r s b αl δl c1 d1 d2) (T : TR G r s b c1 d1 d2 c5 c6 c7 β γ)
    {Q : Finset ↥((Dset 2 (rows2 r s))ᶜ)} (hQ : βR ∉ Q) (z : Choice ↥((Dset 2 (rows2 r s))ᶜ)) :
    (selMask (SelOff fF Q z) 21).testBit 7 = true ↔ z βR = β.2 := by
  rw [testBit_selMask]
  constructor
  · rintro ⟨-, u, hu, -, hz⟩
    rw [F7 h T] at hu
    obtain rfl := Option.some.inj hu
    exact hz
  · intro hz
    exact ⟨by norm_num, _, F7 h T, hQ, hz⟩

/-! ## Availability -/

private lemma free_c1 (h : MixedPos G r s b αl δl c1 d1 d2) (Q : Finset ↥((Dset 2 (rows2 r s))ᶜ))
    (y : Choice ↥((Dset 2 (rows2 r s))ᶜ)) : FreeAt G DD Q y (cR, c1.2) := by
  intro j _ hadj
  rcases (h.c1_adj _).1 hadj with e | e <;> exact (notD j).1 (congrArg Prod.fst e)

private lemma free_d1 (h : MixedPos G r s b αl δl c1 d1 d2) (Q : Finset ↥((Dset 2 (rows2 r s))ᶜ))
    (y : Choice ↥((Dset 2 (rows2 r s))ᶜ)) : FreeAt G DD Q y (lR, d1.2) := by
  intro j _ hadj
  rcases (h.d1_adj _).1 hadj with e | e <;> exact (notD j).2 (congrArg Prod.fst e)

private lemma free_c6 (h : MixedPos G r s b αl δl c1 d1 d2) (T : TR G r s b c1 d1 d2 c5 c6 c7 β γ)
    {Q : Finset ↥((Dset 2 (rows2 r s))ᶜ)} (hQ : βR ∉ Q) (y : Choice ↥((Dset 2 (rows2 r s))ᶜ)) :
    FreeAt G DD Q y (cR, c6) ↔ FreeAt G DD Q y (cR, c5) ∧ ¬ y βR = β.2 := by
  constructor
  · intro hf
    refine ⟨fun j hj hadj => ?_, fun hy => ?_⟩
    · rcases (T.hc5 _).1 hadj with e | e
      · exact (notD j).1 (congrArg Prod.fst e)
      · exact hf j hj ((T.hc6 _).2 (Or.inr e))
    · exact hf _ hQ ((T.hc6 _).2 (Or.inl (Prod.ext rfl hy)))
  · rintro ⟨hf, hy⟩ j hj hadj
    rcases (T.hc6 _).1 hadj with e | e
    · have hj' : j = βR := Subtype.ext (congrArg Prod.fst e)
      exact hy (by rw [← hj']; exact congrArg Prod.snd e)
    · exact hf j hj ((T.hc5 _).2 (Or.inr e))

private lemma uFree_upd {Q : Finset ↥((Dset 2 (rows2 r s))ᶜ)} {ρ : ↥((Dset 2 (rows2 r s))ᶜ)}
    (hρ : ρ ∉ Q) (y : Choice ↥((Dset 2 (rows2 r s))ᶜ)) (m : Label) (bo : ↥((Dset 2 (rows2 r s))ᶜ)) :
    uFree G DD Q (Function.update y ρ m) bo αl δl =
      (Finset.univ.filter fun l : Label => l ≠ αl ∧ l ≠ δl ∧ FreeAt G DD (insert ρ Q) y (bo, l) ∧
        ¬ G.adj (includeV (bo, l)) (includeV (ρ, m))).card := by
  unfold uFree
  congr 1
  apply Finset.filter_congr
  intro l _
  rw [freeAt_update hρ]

private lemma uFree_eq {Q : Finset ↥((Dset 2 (rows2 r s))ᶜ)} {ρ : ↥((Dset 2 (rows2 r s))ᶜ)}
    (hρ : ρ ∉ Q) (y : Choice ↥((Dset 2 (rows2 r s))ᶜ)) (m : Label) (bo : ↥((Dset 2 (rows2 r s))ᶜ))
    (hno : ∀ l, ¬ G.adj (includeV (bo, l)) (includeV (ρ, m))) :
    uFree G DD Q (Function.update y ρ m) bo αl δl = uFree G DD (insert ρ Q) y bo αl δl := by
  rw [uFree_upd hρ]
  unfold uFree
  congr 1
  apply Finset.filter_congr
  intro l _
  exact ⟨fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c, hno l⟩⟩

/-! ## The sum over `C` -/

private lemma sumC (h : MixedPos G r s b αl δl c1 d1 d2) (T : TR G r s b c1 d1 d2 c5 c6 c7 β γ)
    (c : MCase) (y : Choice ↥((Dset 2 (rows2 r s))ᶜ)) :
    ∑ m, updSum bR (am G DD fF 21 2 c.W c.opts c.mm) (Function.update y cR m) =
      if LegalOff G DD Q2 y then
        hz 2 c.W c.opts c.mm 0 2 1 9
          (if (selMask (SelOff fF Q2 y) 21).testBit 7 then 0 else 1)
          (selMask (SelOff fF Q2 y) 21) (uFree G DD Q2 y bR αl δl)
          (if FreeAt G DD Q2 y (cR, c5) then 1 else 0) (if FreeAt G DD Q2 y (cR, c7) then 1 else 0)
      else 0 := by
  have hCb : cR ∉ ({bR} : Finset ↥((Dset 2 (rows2 r s))ᶜ)) := by
    rw [Finset.mem_singleton]
    intro e
    exact T.hCb (congrArg Subtype.val e)
  have hβQ : βR ∉ Q2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => T.hβrow.2.2.2.1 (congrArg Subtype.val e),
      fun e => T.hβrow.2.2.1 (congrArg Subtype.val e)⟩
  have key : ∀ m, updSum bR (am G DD fF 21 2 c.W c.opts c.mm) (Function.update y cR m) =
      if LegalOff G DD Q2 y ∧ FreeAt G DD Q2 y (cR, m) then
        gz 2 c.W c.opts c.mm 0 2
          (selMask (SelOff fF Q2 y) 21 + selMask (fun i => fF i = some (cR, m)) 21)
          (uFree G DD Q2 y bR αl δl)
      else 0 := by
    intro m
    rw [mixed_updSum_b h c, uFree_eq hCb y m bR (fun l => T.hbC l m)]
    simp only [legalOff_update hCb, selMask_update hCb]
  by_cases hL : LegalOff G DD Q2 y
  · rw [ite_eq_left hL]
    simp only [key, hL, true_and]
    rw [sum4 _ T.hC, ite_eq_left (free_c1 h _ y),
      selMask_single (by norm_num) (F1 h) (U1 h),
      selMask_single (by norm_num) (F9 h T) (U9 h T),
      selMask_none (no_idx h ?h6), selMask_none (no_idx h ?h7), add_zero, free_c6 h T hβQ y]
    case h6 =>
      intro w hw
      rcases (T.hc6 _).1 hw with e | e <;> rw [e]
      · exact ⟨T.hβrow.1, T.hβrow.2.1⟩
      · exact ⟨T.hγrow.1, T.hγrow.2.1⟩
    case h7 => exact T.hc7
    have htb := tb7 h T hβQ y
    unfold hz
    by_cases he : FreeAt G DD Q2 y (cR, c5) <;>
    by_cases hb : (selMask (SelOff fF Q2 y) 21).testBit 7 = true <;>
    by_cases ht : FreeAt G DD Q2 y (cR, c7) <;>
    simp [he, hb, ht, ← htb]; ring
  · rw [ite_eq_right hL]
    apply Finset.sum_eq_zero
    intro m _
    rw [key, ite_eq_right (fun h' => hL h'.1)]

/-! ## The sum over `L` -/

private lemma sumL (h : MixedPos G r s b αl δl c1 d1 d2) (T : TR G r s b c1 d1 d2 c5 c6 c7 β γ)
    (c : MCase) (x : Choice ↥((Dset 2 (rows2 r s))ᶜ))
    (hall : threeRowAt 2 c.W c.opts c.mm 0 2 3 1 9 7 (selMask (SelOff fF Q3 x) 21) = true) :
    0 ≤ ∑ l, ∑ m, updSum bR (am G DD fF 21 2 c.W c.opts c.mm)
      (Function.update (Function.update x lR l) cR m) := by
  have hLQ : lR ∉ Q2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => T.hLC (congrArg Subtype.val e), fun e => T.hLb (congrArg Subtype.val e)⟩
  have hβQ2 : βR ∉ Q2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => T.hβrow.2.2.2.1 (congrArg Subtype.val e),
      fun e => T.hβrow.2.2.1 (congrArg Subtype.val e)⟩
  have hβQ3 : βR ∉ Q3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => T.hβrow.2.2.2.2 (congrArg Subtype.val e),
      fun e => T.hβrow.2.2.2.1 (congrArg Subtype.val e),
      fun e => T.hβrow.2.2.1 (congrArg Subtype.val e)⟩
  simp only [sumC h T c]
  by_cases hL : LegalOff G DD Q3 x
  swap
  · apply le_of_eq
    symm
    apply Finset.sum_eq_zero
    intro l _
    rw [ite_eq_right]
    rw [legalOff_update hLQ]
    exact fun h' => hL h'.1
  -- the quantities of `x`
  have hnb : ∀ l, (selMask (SelOff fF Q2 (Function.update x lR l)) 21).testBit 7 =
      (selMask (SelOff fF Q3 x) 21).testBit 7 := by
    intro l
    rw [Bool.eq_iff_iff, tb7 h T hβQ2, tb7 h T hβQ3, Function.update_of_ne]
    exact fun e => T.hβrow.2.2.2.2 (congrArg Subtype.val e)
  have hspec :=
    threeRowAt_spec hall (uFree_le (G := G) (D := DD) (Q := Q3) (x := x) (b := bR) h.hαδ)
    (e := if FreeAt G DD Q3 x (cR, c5) then 1 else 0)
    (t := if FreeAt G DD Q3 x (cR, c7) then 1 else 0)
    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  -- the term of `d1`
  have h0 : (if LegalOff G DD Q2 (Function.update x lR d1.2) then
        hz 2 c.W c.opts c.mm 0 2 1 9
          (if (selMask (SelOff fF Q2 (Function.update x lR d1.2)) 21).testBit 7 then 0 else 1)
          (selMask (SelOff fF Q2 (Function.update x lR d1.2)) 21)
          (uFree G DD Q2 (Function.update x lR d1.2) bR αl δl)
          (if FreeAt G DD Q2 (Function.update x lR d1.2) (cR, c5) then 1 else 0)
          (if FreeAt G DD Q2 (Function.update x lR d1.2) (cR, c7) then 1 else 0)
      else 0) =
      hz 2 c.W c.opts c.mm 0 2 1 9 (if (selMask (SelOff fF Q3 x) 21).testBit 7 then 0 else 1)
        (selMask (SelOff fF Q3 x) 21 + 2 ^ 3) (uFree G DD Q3 x bR αl δl)
        (if FreeAt G DD Q3 x (cR, c5) then 1 else 0)
        (if FreeAt G DD Q3 x (cR, c7) then 1 else 0) := by
    have hnoC : ∀ m, ¬ G.adj (includeV ((cR, m) : Vertex ↥((Dset 2 (rows2 r s))ᶜ)))
        (includeV ((lR, d1.2) : Vertex ↥((Dset 2 (rows2 r s))ᶜ))) := by
      intro m hadj
      rcases (h.d1_adj _).1 (G.symm hadj) with e | e <;> exact h.c1s (congrArg Prod.fst e)
    have hnoB : ∀ l, ¬ G.adj (includeV ((bR, l) : Vertex ↥((Dset 2 (rows2 r s))ᶜ)))
        (includeV ((lR, d1.2) : Vertex ↥((Dset 2 (rows2 r s))ᶜ))) := by
      intro l hadj
      rcases (h.d1_adj _).1 (G.symm hadj) with e | e <;> exact h.hbs (congrArg Prod.fst e)
    rw [ite_eq_left ((legalOff_update hLQ x d1.2).2 ⟨hL, free_d1 h _ x⟩), hnb,
      selMask_update hLQ, selMask_single (by norm_num) (F3 h) (U3 h),
      uFree_eq hLQ x d1.2 bR hnoB]
    simp only [freeAt_update hLQ, hnoC, not_false_eq_true, and_true]
  -- the other terms
  have h1 : ∀ l, l ≠ d1.2 →
      0 ≤ hz 2 c.W c.opts c.mm 0 2 1 9 (if (selMask (SelOff fF Q3 x) 21).testBit 7 then 0 else 1)
        (selMask (SelOff fF Q3 x) 21 + 2 ^ 3) (uFree G DD Q3 x bR αl δl)
        (if FreeAt G DD Q3 x (cR, c5) then 1 else 0)
        (if FreeAt G DD Q3 x (cR, c7) then 1 else 0) +
      3 * (if LegalOff G DD Q2 (Function.update x lR l) then
        hz 2 c.W c.opts c.mm 0 2 1 9
          (if (selMask (SelOff fF Q2 (Function.update x lR l)) 21).testBit 7 then 0 else 1)
          (selMask (SelOff fF Q2 (Function.update x lR l)) 21)
          (uFree G DD Q2 (Function.update x lR l) bR αl δl)
          (if FreeAt G DD Q2 (Function.update x lR l) (cR, c5) then 1 else 0)
          (if FreeAt G DD Q2 (Function.update x lR l) (cR, c7) then 1 else 0)
      else 0) := by
    intro l hl
    by_cases hF : FreeAt G DD Q3 x (lR, l)
    swap
    · rw [ite_eq_right (fun h' => hF ((legalOff_update hLQ x l).1 h').2), mul_zero, add_zero]
      exact hspec.1
    rw [ite_eq_left ((legalOff_update hLQ x l).2 ⟨hL, hF⟩), hnb, selMask_update hLQ,
      selMask_none (no_idx h ?hL), add_zero]
    case hL =>
      intro w hw
      constructor
      · intro e
        have : G.adj (d1.1, l) (r, w.2) := by rw [← e]; exact hw
        exact T.hLr l w.2 this
      · intro e
        have : G.adj (d1.1, l) (s, w.2) := by rw [← e]; exact hw
        exact hl (T.hLs l w.2 this)
    have hfe : ∀ cc : Label, (if FreeAt G DD Q2 (Function.update x lR l) (cR, cc) then 1 else 0) ≤
        (if FreeAt G DD Q3 x (cR, cc) then 1 else 0) := by
      intro cc
      by_cases h2 : FreeAt G DD Q2 (Function.update x lR l) (cR, cc)
      · rw [ite_eq_left h2, ite_eq_left ((freeAt_update hLQ x l _).1 h2).1]
      · rw [ite_eq_right h2]; exact Nat.zero_le _
    refine hspec.2 _ _ _ ?_ ?_ (hfe c5) (hfe c7)
    · rw [uFree_upd hLQ]
      unfold uFree
      apply Finset.card_le_card
      intro l' hl'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl' ⊢
      exact ⟨hl'.1, hl'.2.1, hl'.2.2.1⟩
    · rw [uFree_upd hLQ]
      unfold uFree
      have hK : (Finset.univ.filter fun l' : Label =>
          G.adj (includeV ((bR, l') : Vertex ↥((Dset 2 (rows2 r s))ᶜ)))
            (includeV ((lR, l) : Vertex ↥((Dset 2 (rows2 r s))ᶜ)))).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro l1 hl1 l2 hl2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
        by_contra hne
        have := (donor_of_adj (r := b) (u := (d1.1, l)) hne (G.symm hl1) (G.symm hl2)).1
        rw [h.b0] at this
        exact Finset.notMem_empty _ this
      refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_left hK _))
      intro l' hl'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hl' ⊢
      by_cases hk : G.adj (includeV ((bR, l') : Vertex ↥((Dset 2 (rows2 r s))ᶜ)))
          (includeV ((lR, l) : Vertex ↥((Dset 2 (rows2 r s))ᶜ)))
      · exact Or.inr hk
      · exact Or.inl ⟨hl'.1, hl'.2.1, hl'.2.2, hk⟩
  -- assembly with the weights `1/3`
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d1.2), h0]
  have hs :=
    Finset.sum_nonneg (s := Finset.univ.erase d1.2) (fun l hl => h1 l (Finset.ne_of_mem_erase hl))
  have hcard : (Finset.univ.erase d1.2 : Finset Label).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, hcard, ← Finset.mul_sum, nsmul_eq_mul] at hs
  simp only [Nat.cast_ofNat] at hs
  have hA := hspec.1
  linarith

/-- **The three-row grouping.** The label `c5` of the row `C` of `c1` meets `(r, 2)` and `γ`;
`c6` meets `β` and `γ`; `β` meets `(r, 1)`; `c7` has no neighbour in `r`, `s`; row `b` has no
conflict with `C`; the row `L` of `d1` meets `r`, `s` only in `d1`, and `β` is not in `L`. This
contradicts minimality. -/
theorem mixed_three_rows (hmin : BigCrit G) (h : MixedPos G r s b αl δl c1 d1 d2)
    {c5 c6 c7 : Label} {β γ : Vertex R}
    (hC : c1.2 ≠ c5 ∧ c1.2 ≠ c6 ∧ c1.2 ≠ c7 ∧ c5 ≠ c6 ∧ c5 ≠ c7 ∧ c6 ≠ c7)
    (hc5 : ∀ v, G.adj (c1.1, c5) v ↔ v = (r, 2) ∨ v = γ)
    (hc6 : ∀ v, G.adj (c1.1, c6) v ↔ v = β ∨ v = γ)
    (hβ : G.adj β (r, 1))
    (hβrow : β.1 ≠ r ∧ β.1 ≠ s ∧ β.1 ≠ b ∧ β.1 ≠ c1.1 ∧ β.1 ≠ d1.1)
    (hγrow : γ.1 ≠ r ∧ γ.1 ≠ s ∧ γ.1 ≠ b ∧ γ.1 ≠ c1.1)
    (hc7 : ∀ v, G.adj (c1.1, c7) v → v.1 ≠ r ∧ v.1 ≠ s)
    (hbC : ∀ l m, ¬ G.adj (b, l) (c1.1, m))
    (hCb : c1.1 ≠ b) (hLb : d1.1 ≠ b) (hLC : d1.1 ≠ c1.1)
    (hLr : ∀ l a, ¬ G.adj (d1.1, l) (r, a))
    (hLs : ∀ l a, G.adj (d1.1, l) (s, a) → l = d1.2) : False := by
  have T : TR G r s b c1 d1 d2 c5 c6 c7 β γ :=
    ⟨hC, hc5, hc6, hβ, hβrow, hγrow, hc7, hbC, hCb, hLb, hLC, hLr, hLs⟩
  apply mixed_bound hmin h (c := mixed_three_case) mixed_three.pre
  have hfree : ∀ x : Choice ↥((Dset 2 (rows2 r s))ᶜ), ∀ i < 21, SelOff fF Q3 x i →
      i ∈ mixedFree [0, 2, 3, 1, 9] := by
    rintro x i - ⟨u, hu, huQ, -⟩
    have hrow : ∀ i0 < 5, i = i0 → (u.1.val = (mixedNm b αl δl c1 d1 d2 i0).1) := by
      intro i0 hi0 e
      subst e
      exact congrArg Prod.fst (row_at h hi0 hu)
    have hb : u.1.val ≠ b := fun e => huQ (by
      rw [show u.1 = bR from Subtype.ext e]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hc : u.1.val ≠ c1.1 := fun e => huQ (by
      rw [show u.1 = cR from Subtype.ext e]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hl : u.1.val ≠ d1.1 := fun e => huQ (by
      rw [show u.1 = lR from Subtype.ext e]
      exact Finset.mem_insert_self _ _)
    have i0 : i ≠ 0 := fun e => hb (hrow 0 (by norm_num) e)
    have i1 : i ≠ 1 := fun e => hc (hrow 1 (by norm_num) e)
    have i2 : i ≠ 2 := fun e => hb (hrow 2 (by norm_num) e)
    have i3 : i ≠ 3 := fun e => hl (hrow 3 (by norm_num) e)
    have i9 : i ≠ 9 := by
      intro e
      subst e
      rw [F9 h T] at hu
      obtain rfl := Option.some.inj hu
      exact hc rfl
    unfold mixedFree
    rw [List.mem_filter]
    refine ⟨mixed_free h hu, ?_⟩
    simp [i0, i1, i2, i3, i9]
  have hall : ∀ x : Choice ↥((Dset 2 (rows2 r s))ᶜ),
      threeRowAt 2 mixed_three_case.W mixed_three_case.opts mixed_three_case.mm 0 2 3 1 9 7
        (selMask (SelOff fF Q3 x) 21) = true :=
    fun x => allSub_selMask mixed_three.all (by decide) (SelOff fF Q3 x) 21 (hfree x)
  have e1 := sum_updSum bR (am G DD fF 21 2 mixed_three_case.W mixed_three_case.opts
    mixed_three_case.mm)
  have e2 := sum_updSum cR (updSum bR (am G DD fF 21 2 mixed_three_case.W mixed_three_case.opts
    mixed_three_case.mm))
  have hn := sum_nonneg_of_updSum lR (updSum cR (updSum bR (am G DD fF 21 2 mixed_three_case.W
    mixed_three_case.opts mixed_three_case.mm))) (fun x => sumL h T mixed_three_case x (hall x))
  linarith

end DegreeTwo.GroupedDeletion
