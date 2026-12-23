module

public import DegreeTwo.ReceivingRows.Core

@[expose] public section

/-!
# Two receiving rows in normal form: the restrictions

The conclusions of the Proposition of `nine/more` for a pair of rows, as predicates of the graph
(`Concl32`, `Concl22`), and their proofs for rows in normal form from `core2`.
-/

noncomputable section
open Classical
namespace DegreeTwo.ReceivingRows
open Cover Cert

variable {R : Type} [Fintype R] {G : Graph R} {r s : R}

/-- A row `r` of type `q_3` and a row `s` of type `q_2`: no conflict between them, and of two
common outside neighbours one ends at the spare of `s` and the other at a peripheral of `s`. -/
def Concl32 (G : Graph R) (r s : R) : Prop :=
  link G r s = ∅ ∧
  ∀ (u u' : Vertex R) (a b a' b' : Label), u ≠ u' → Common G r s u a b → Common G r s u' a' b' →
    (IsSpare G s b ∧ IsPeripheral G s b') ∨ (IsPeripheral G s b ∧ IsSpare G s b')

/-- Two rows of type `q_2` whose link is not that of a nine-cycle.

* At most one conflict between them; it meets a spare; and if there is one, every common
  outside neighbour is adjacent to its two ends, which are both spares.
* If there is no conflict: among three common outside neighbours two coincide, and the endpoint
  pairs of two different ones do not both avoid the spares, are not both the pair of spares, and
  are not a (spare, non-spare) pair together with a (non-spare, spare) pair. -/
def Concl22 (G : Graph R) (r s : R) : Prop :=
  (link G r s).card ≤ 1 ∧
  (∀ a b, G.adj (r, a) (s, b) → IsSpare G r a ∨ IsSpare G s b) ∧
  (∀ a b, G.adj (r, a) (s, b) → ∀ (u : Vertex R) (a' b' : Label), Common G r s u a' b' →
    a' = a ∧ b' = b ∧ IsSpare G r a ∧ IsSpare G s b) ∧
  (link G r s = ∅ →
    (∀ (u1 u2 u3 : Vertex R) (a1 b1 a2 b2 a3 b3 : Label), Common G r s u1 a1 b1 →
      Common G r s u2 a2 b2 → Common G r s u3 a3 b3 → u1 = u2 ∨ u1 = u3 ∨ u2 = u3) ∧
    (∀ (u u' : Vertex R) (a b a' b' : Label), u ≠ u' → Common G r s u a b →
      Common G r s u' a' b' →
      ¬ (¬ IsSpare G r a ∧ ¬ IsSpare G s b ∧ ¬ IsSpare G r a' ∧ ¬ IsSpare G s b') ∧
      ¬ (IsSpare G r a ∧ IsSpare G s b ∧ IsSpare G r a' ∧ IsSpare G s b') ∧
      ¬ (IsSpare G r a ∧ ¬ IsSpare G s b ∧ ¬ IsSpare G r a' ∧ IsSpare G s b')))

/-! ## Plain forms of `spOf` -/

private lemma interp_lab3 : ∀ a : Label, a.val = 3 ↔ a = 3 := by decide

private lemma interp_spOf32_E {E : List (ℕ × ℕ)} {P : List (List ℕ)} (h : spOf 3 2 E P = true) :
    E = [] := by
  rcases E with _ | ⟨e, E⟩
  · rfl
  · have h' : false = true := h
    cases h'

private lemma interp_spOf32_P {E : List (ℕ × ℕ)} {P : List (List ℕ)} (h : spOf 3 2 E P = true) :
    P.length ≤ 2 ∧
      ∀ p p', P = [p, p'] → ((p.getD 1 0 == 7) != (p'.getD 1 0 == 7)) = true := by
  have hE := interp_spOf32_E h
  subst hE
  rcases P with _ | ⟨p, _ | ⟨p', _ | ⟨p'', P⟩⟩⟩
  · exact ⟨by simp, fun _ _ hq => by simp at hq⟩
  · exact ⟨by simp, fun _ _ hq => by simp at hq⟩
  · refine ⟨by simp, ?_⟩
    intro q q' hq
    simp only [List.cons.injEq, and_true] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact h
  · have h' : false = true := h
    cases h'

private lemma interp_spOf22_len {E : List (ℕ × ℕ)} {P : List (List ℕ)}
    (h : spOf 2 2 E P = true) : E.length ≤ 1 := by
  rcases E with _ | ⟨e, _ | ⟨e', E⟩⟩
  · simp
  · simp
  · have h' : false = true := h
    cases h'

private lemma interp_spOf22_one {x y : ℕ} {P : List (List ℕ)} (h : spOf 2 2 [(x, y)] P = true) :
    (x = 3 ∨ y = 7) ∧ (P = [] ∨ (x = 3 ∧ y = 7 ∧ P = [[3, 7]])) := by
  have h' : ((x == 3 || y == 7) && (P.isEmpty || (x == 3 && y == 7 && P == [[3, 7]]))) = true := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h'
  obtain ⟨h1, h2 | ⟨⟨h3, h4⟩, h5⟩⟩ := h'
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr ⟨h3, h4, h5⟩⟩

private lemma interp_spOf22_nil {P : List (List ℕ)} (h : spOf 2 2 [] P = true) :
    P.length ≤ 2 ∧ ∀ p p', P = [p, p'] →
      bad22 (p.getD 0 0) (p.getD 1 0) (p'.getD 0 0) (p'.getD 1 0) = false := by
  rcases P with _ | ⟨p, _ | ⟨p', _ | ⟨p'', P⟩⟩⟩
  · exact ⟨by simp, fun _ _ hq => by simp at hq⟩
  · exact ⟨by simp, fun _ _ hq => by simp at hq⟩
  · refine ⟨by simp, ?_⟩
    intro q q' hq
    simp only [List.cons.injEq, and_true] at hq
    obtain ⟨rfl, rfl⟩ := hq
    have h' : (!bad22 (p.getD 0 0) (p.getD 1 0) (p'.getD 0 0) (p'.getD 1 0)) = true := h
    simpa using h'
  · have h' : false = true := h
    cases h'

private lemma interp_xor7 : ∀ b b' : Label,
    (((b.val + 4 == 7) != (b'.val + 4 == 7)) = true ∨
      ((b'.val + 4 == 7) != (b.val + 4 == 7)) = true) →
    (b = 3 ∧ ¬ b' = 3) ∨ (¬ b = 3 ∧ b' = 3) := by decide

private lemma interp_bad22 : ∀ a b a' b' : Label,
    (bad22 a.val (b.val + 4) a'.val (b'.val + 4) = false ∨
      bad22 a'.val (b'.val + 4) a.val (b.val + 4) = false) →
    ¬ (¬ a = 3 ∧ ¬ b = 3 ∧ ¬ a' = 3 ∧ ¬ b' = 3) ∧ ¬ (a = 3 ∧ b = 3 ∧ a' = 3 ∧ b' = 3) ∧
      ¬ (a = 3 ∧ ¬ b = 3 ∧ ¬ a' = 3 ∧ b' = 3) := by decide

/-- Two different common outside neighbours fill the whole list `crossList` when it has at most
two entries. -/
private lemma interp_two {u u' : Vertex R} {a b a' b' : Label} (hrs : r ≠ s) (hne : u ≠ u')
    (hu : Common G r s u a b) (hu' : Common G r s u' a' b') (hlen : (crossList G r s).length ≤ 2) :
    crossList G r s = [[a.val, b.val + 4], [a'.val, b'.val + 4]] ∨
      crossList G r s = [[a'.val, b'.val + 4], [a.val, b.val + 4]] := by
  rcases two_common hrs hne hu hu' with hsub | hsub
  · have h2 := hsub.length_le
    simp only [List.length_cons, List.length_nil] at h2
    exact Or.inl (hsub.eq_of_length (by simp only [List.length_cons, List.length_nil]; omega)).symm
  · have h2 := hsub.length_le
    simp only [List.length_cons, List.length_nil] at h2
    exact Or.inr (hsub.eq_of_length (by simp only [List.length_cons, List.length_nil]; omega)).symm

/-- Two rows of type `q_3` in normal form cannot occur. -/
theorem normal33 (hmin : BigCrit G) (hrs : r ≠ s) (hl : (link G r s).card ≤ 2)
    (hn : FNormal G 2 (rows2 r s) [3, 3]) : False := by
  have h := core2 ext33 hmin hrs hl hn
  have h' : false = true := h
  cases h'

theorem normal32 (hmin : BigCrit G) (hrs : r ≠ s) (hl : (link G r s).card ≤ 2)
    (hn : FNormal G 2 (rows2 r s) [3, 2]) : Concl32 G r s := by
  have h := core2 ext32 hmin hrs hl hn
  have hns : Normal G s 2 := hn.normal 1 (by norm_num)
  obtain ⟨hPlen, hP⟩ := interp_spOf32_P h
  refine ⟨?_, ?_⟩
  · have h0 := actualE2_length (G := G) hrs
    rw [interp_spOf32_E h] at h0
    exact Finset.card_eq_zero.1 h0.symm
  · intro u u' a b a' b' hne hu hu'
    have hb0 : ∀ {v : Vertex R} {x y : Label}, Common G r s v x y → ¬ y = 0 := by
      intro v x y hv hy
      have hx := hns.common_not_exh (Ne.symm hrs) (Common.symm hv)
      subst hy
      exact absurd hx (by decide)
    have key : ((b.val + 4 == 7) != (b'.val + 4 == 7)) = true ∨
        ((b'.val + 4 == 7) != (b.val + 4 == 7)) = true := by
      rcases interp_two hrs hne hu hu' hPlen with hc | hc
      · exact Or.inl (hP _ _ hc)
      · exact Or.inr (hP _ _ hc)
    have hper : ∀ {y : Label}, ¬ y = 3 → ¬ y = 0 → IsPeripheral G s y := by
      intro y h3 h0
      unfold IsPeripheral
      rw [hns.hitCount_eq]
      simp [h3, h0]
    rcases interp_xor7 b b' key with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
    · exact Or.inl ⟨(hns.isSpare_iff b).2 hb, hper hb' (hb0 hu')⟩
    · exact Or.inr ⟨hper hb (hb0 hu), (hns.isSpare_iff b').2 hb'⟩

theorem normal22 (hmin : BigCrit G) (hrs : r ≠ s) (hl : (link G r s).card ≤ 2)
    (hn : FNormal G 2 (rows2 r s) [2, 2]) : Concl22 G r s := by
  have h := core2 ext22 hmin hrs hl hn
  have hnr : Normal G r 2 := hn.normal 0 (by norm_num)
  have hns : Normal G s 2 := hn.normal 1 (by norm_num)
  have hlen : (actualE G 2 (rows2 r s)).length ≤ 1 := interp_spOf22_len h
  have hedge : ∀ a b : Label, G.adj (r, a) (s, b) →
      actualE G 2 (rows2 r s) = [(a.val, b.val + 4)] := by
    intro a b hab
    have hm : (a.val, b.val + 4) ∈ actualE G 2 (rows2 r s) := (mem_actualE2 hrs).2 ⟨a, b, rfl, hab⟩
    revert hm hlen
    rcases actualE G 2 (rows2 r s) with _ | ⟨e, _ | ⟨e', E'⟩⟩
    · intro _ hm; simp at hm
    · intro _ hm
      rw [List.mem_singleton] at hm
      rw [hm]
    · intro hlen _; simp at hlen
  have hone : ∀ a b : Label, G.adj (r, a) (s, b) →
      (a.val = 3 ∨ b.val + 4 = 7) ∧
        (crossList G r s = [] ∨ (a.val = 3 ∧ b.val + 4 = 7 ∧ crossList G r s = [[3, 7]])) := by
    intro a b hab
    have h' := h
    rw [hedge a b hab] at h'
    exact interp_spOf22_one h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← actualE2_length hrs]; exact hlen
  · intro a b hab
    rcases (hone a b hab).1 with ha | hb
    · exact Or.inl ((hnr.isSpare_iff a).2 ((interp_lab3 a).1 ha))
    · exact Or.inr ((hns.isSpare_iff b).2 ((interp_lab3 b).1 (by omega)))
  · intro a b hab u a' b' hu
    have hm := common_mem hrs hu
    rcases (hone a b hab).2 with hP | ⟨ha, hb, hP⟩
    · rw [hP] at hm; simp at hm
    · rw [hP, List.mem_singleton] at hm
      injection hm with h1 h2
      injection h2 with h2 _
      have ha3 : a = 3 := (interp_lab3 a).1 ha
      have hb3 : b = 3 := (interp_lab3 b).1 (by omega)
      have ha'3 : a' = 3 := (interp_lab3 a').1 h1
      have hb'3 : b' = 3 := (interp_lab3 b').1 (by omega)
      exact ⟨ha'3.trans ha3.symm, hb'3.trans hb3.symm, (hnr.isSpare_iff a).2 ha3,
        (hns.isSpare_iff b).2 hb3⟩
  · intro hempty
    have hE0 : actualE G 2 (rows2 r s) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [actualE2_length hrs, hempty]
      rfl
    rw [hE0] at h
    obtain ⟨hPlen, hP⟩ := interp_spOf22_nil h
    refine ⟨?_, ?_⟩
    · intro u1 u2 u3 a1 b1 a2 b2 a3 b3 hu1 hu2 hu3
      by_contra hc
      push Not at hc
      have h3 := three_common hrs hc.1 hc.2.1 hc.2.2 hu1 hu2 hu3
      omega
    · intro u u' a b a' b' hne hu hu'
      simp only [hnr.isSpare_iff, hns.isSpare_iff]
      apply interp_bad22
      rcases interp_two hrs hne hu hu' hPlen with hc | hc
      · exact Or.inl (hP _ _ hc)
      · exact Or.inr (hP _ _ hc)

end DegreeTwo.ReceivingRows
