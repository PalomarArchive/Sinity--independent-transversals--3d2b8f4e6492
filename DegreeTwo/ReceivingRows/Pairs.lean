module

public import DegreeTwo.ReceivingRows.Interp

@[expose] public section

/-!
# Two receiving rows: the restrictions for every smallest counterexample

The normal form is reached by a relabeling (`fnormal_pair`), and the conclusions are invariant
(`concl32_relabel`, `concl22_relabel`).
-/

noncomputable section
open Classical
namespace DegreeTwo.ReceivingRows
open Cover Cert

variable {R : Type} [Fintype R] {G : Graph R} {r s : R}

omit [Fintype R] in
private theorem pairs_psi_inj (π : R → Equiv.Perm Label) {u u' : Vertex R}
    (h : ((u.1, (π u.1).symm u.2) : Vertex R) = (u'.1, (π u'.1).symm u'.2)) : u = u' := by
  rcases u with ⟨u1, u2⟩
  rcases u' with ⟨v1, v2⟩
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨rfl, h2⟩ := h
  exact ⟨rfl, (π u1).symm.injective h2⟩

omit [Fintype R] in
private theorem pairs_common_back (π : R → Equiv.Perm Label) {u : Vertex R} {a b : Label}
    (hc : Common G r s u a b) :
    Common (G.relabel π) r s (u.1, (π u.1).symm u.2) ((π r).symm a) ((π s).symm b) := by
  rw [common_relabel]
  simp only [Equiv.apply_symm_apply]
  exact hc

private theorem pairs_spare_back (π : R → Equiv.Perm Label) {t : R} {a : Label} :
    IsSpare (G.relabel π) t ((π t).symm a) ↔ IsSpare G t a := by
  rw [isSpare_relabel, Equiv.apply_symm_apply]

private theorem pairs_periph_back (π : R → Equiv.Perm Label) {t : R} {a : Label} :
    IsPeripheral (G.relabel π) t ((π t).symm a) ↔ IsPeripheral G t a := by
  rw [isPeripheral_relabel, Equiv.apply_symm_apply]

omit [Fintype R] in
private theorem pairs_adj_back (π : R → Equiv.Perm Label) {a b : Label} :
    (G.relabel π).adj (r, (π r).symm a) (s, (π s).symm b) ↔ G.adj (r, a) (s, b) := by
  show G.adj (r, π r ((π r).symm a)) (s, π s ((π s).symm b)) ↔ _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem concl32_relabel (π : R → Equiv.Perm Label) (h : Concl32 (G.relabel π) r s) :
    Concl32 G r s := by
  refine ⟨(link_relabel_empty G π r s).mp h.1, ?_⟩
  intro u u' a b a' b' hne hc hc'
  have := h.2 _ _ _ _ _ _ (fun e => hne (pairs_psi_inj π e)) (pairs_common_back π hc)
    (pairs_common_back π hc')
  simp only [pairs_spare_back, pairs_periph_back] at this
  exact this

theorem concl22_relabel (π : R → Equiv.Perm Label) (h : Concl22 (G.relabel π) r s) :
    Concl22 G r s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← link_relabel_card G π]; exact h1
  · intro a b hab
    have := h2 _ _ ((pairs_adj_back π).mpr hab)
    simp only [pairs_spare_back] at this
    exact this
  · intro a b hab u a' b' hc
    obtain ⟨e1, e2, e3, e4⟩ := h3 _ _ ((pairs_adj_back π).mpr hab) _ _ _ (pairs_common_back π hc)
    exact ⟨(π r).symm.injective e1, (π s).symm.injective e2, pairs_spare_back π |>.mp e3,
      pairs_spare_back π |>.mp e4⟩
  · intro hl0
    obtain ⟨h4a, h4b⟩ := h4 ((link_relabel_empty G π r s).mpr hl0)
    refine ⟨?_, ?_⟩
    · intro u1 u2 u3 a1 b1 a2 b2 a3 b3 c1 c2 c3
      rcases h4a _ _ _ _ _ _ _ _ _ (pairs_common_back π c1) (pairs_common_back π c2)
          (pairs_common_back π c3) with e | e | e
      · exact Or.inl (pairs_psi_inj π e)
      · exact Or.inr (Or.inl (pairs_psi_inj π e))
      · exact Or.inr (Or.inr (pairs_psi_inj π e))
    · intro u u' a b a' b' hne hc hc'
      have := h4b _ _ _ _ _ _ (fun e => hne (pairs_psi_inj π e)) (pairs_common_back π hc)
        (pairs_common_back π hc')
      simp only [pairs_spare_back] at this
      exact this

/-- Two receiving rows whose link has at most two conflicts can be brought to normal form. -/
theorem fnormal_pair (h : BigCrit G) (hrs : r ≠ s) (hl : (link G r s).card ≤ 2)
    (hr : qtype G r ≠ 0) (hs : qtype G s ≠ 0) :
    ∃ π : R → Equiv.Perm Label, FNormal (G.relabel π) 2 (rows2 r s) [qtype G r, qtype G s] := by
  have e0 : rows2 r s 0 = r := by simp [rows2]
  have e1 : rows2 r s 1 = s := by simp [rows2]
  refine exists_fnormal (rowsInj2 hrs) (fun i _ => h.allowed _) ?_ [qtype G r, qtype G s] ?_ ?_
  · intro i hi u hu
    rw [Dset_rows2, Finset.mem_insert, Finset.mem_singleton, not_or]
    interval_cases i
    · rw [e0] at hu
      exact donor_outside h hrs hl hs hu
    · rw [e1] at hu
      have := donor_outside h (Ne.symm hrs) (by rw [link_swap_card]; exact hl) hr hu
      exact ⟨this.2, this.1⟩
  · intro i hi
    interval_cases i
    · rw [e0]; rfl
    · rw [e1]; rfl
  · intro i hi
    interval_cases i
    · rw [e0]; exact hr
    · rw [e1]; exact hs

/-- **At most one row has type `q_3`.** -/
theorem pair33 (h : BigCrit G) (hr : qtype G r = 3) (hs : qtype G s = 3) : r = s := by
  by_contra hrs
  have hl := link_le_two_of_q3 h hrs (Or.inl hr)
  obtain ⟨π, hn⟩ := fnormal_pair h hrs hl (by omega) (by omega)
  rw [hr, hs] at hn
  exact normal33 (h.relabel π) hrs (by rw [link_relabel_card]; exact hl) hn

/-- **A row of type `q_3` and a row of type `q_2`.** -/
theorem pair32 (h : BigCrit G) (hr : qtype G r = 3) (hs : qtype G s = 2) : Concl32 G r s := by
  have hrs : r ≠ s := by
    rintro rfl
    omega
  have hl := link_le_two_of_q3 h hrs (Or.inl hr)
  obtain ⟨π, hn⟩ := fnormal_pair h hrs hl (by omega) (by omega)
  rw [hr, hs] at hn
  exact concl32_relabel π (normal32 (h.relabel π) hrs (by rw [link_relabel_card]; exact hl) hn)

/-- **Two rows of type `q_2`** that are not joined by the link of a nine-cycle. -/
theorem pair22 (h : BigCrit G) (hrs : r ≠ s) (hr : qtype G r = 2) (hs : qtype G s = 2)
    (hn : ¬ NineCycle G r s) : Concl22 G r s := by
  have hl : (link G r s).card ≤ 2 := by
    rcases link_cases h.toCrit hrs with hl | hl
    · exact hl
    · exact absurd hl hn
  obtain ⟨π, hn⟩ := fnormal_pair h hrs hl (by omega) (by omega)
  rw [hr, hs] at hn
  exact concl22_relabel π (normal22 (h.relabel π) hrs (by rw [link_relabel_card]; exact hl) hn)

/-- **The neighbours of a row of type `q_3` lie in rows of type `q_0`.** -/
theorem q3_neighbours (h : BigCrit G) (hr : qtype G r = 3) {a : Label} {v : Vertex R}
    (hv : G.adj (r, a) v) : qtype G v.1 = 0 := by
  have hrt : r ≠ v.1 := G.cross hv
  have hmem : (a, v.2) ∈ link G r v.1 := mem_link.mpr hv
  by_contra hq0
  rcases qtype_cases (h.allowed v.1) with h0 | h2 | h3
  · exact hq0 h0
  · rw [(pair32 h hr h2).1] at hmem
    exact Finset.notMem_empty _ hmem
  · exact hrt (pair33 h hr h3)

/-- A common outside neighbour of a receiving row and another row ends at the spare, or at a
peripheral of a row of type `q_2`. -/
theorem common_endpoint (h : BigCrit G) (hrs : r ≠ s) (hq : qtype G r ≠ 0) {u : Vertex R}
    {a b : Label} (hu : Common G r s u a b) :
    IsSpare G r a ∨ (qtype G r = 2 ∧ IsPeripheral G r a) := by
  obtain ⟨σ, hσ⟩ := exists_normal (h.allowed r) hq
  have hN := hσ (relabelRow r σ) (relabelRow_self r σ)
  have hex := hN.common_not_exh hrs (pairs_common_back (relabelRow r σ) hu)
  have hcount := hN.hitCount_eq ((relabelRow r σ r).symm a)
  rw [hitCount_relabel, Equiv.apply_symm_apply] at hcount
  generalize (relabelRow r σ r).symm a = c at hex hcount
  show hitCount G r a = 0 ∨ (qtype G r = 2 ∧ hitCount G r a = 1)
  rw [hcount]
  by_cases hc3 : c = 3
  · left
    rw [ite_eq_left hc3]
  · right
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp [exh] at hex
    have hq3 : qtype G r ≠ 3 := by
      intro e
      rw [e] at hex
      have : c.val ≠ 3 := fun h' => hc3 (Fin.ext h')
      simp [exh, this] at hex
    refine ⟨?_, ?_⟩
    · rcases qtype_cases (h.allowed r) with e | e | e <;> omega
    · rw [ite_eq_right hc3, ite_eq_right (not_or.mpr ⟨hq3, hc0⟩)]

end DegreeTwo.ReceivingRows
