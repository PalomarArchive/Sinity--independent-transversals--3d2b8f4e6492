module

public import DegreeTwo.Nine.Canon

@[expose] public section

/-!
# The nine-cycle exception: all together (family `abc`)

`a, b, c` lie in one row `C`. Delete `A`, `B`, `C` with `a, b, c = 8, 9, 10`. The kernel search
`extABC` leaves the three boundaries of `leftABC`: two copies of one pair among `3, 7, 11` and
two singletons at the third label.
-/

noncomputable section
open Classical
namespace DegreeTwo.Nine
open DegreeTwo.Delete DegreeTwo.Cert DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R} {r s : R}

/-- The result of the search: no conflicts inside the three rows besides the cycle, and the
boundary is one of `leftABC`. -/
theorem abc_core (hmin : Crit G) {t : R} (h : NineAt G r s 0 1 2 0 1 2 (t, 0) (t, 1) (t, 2)) :
    actualE G 3 (rows3 r s t) = mustABC ∧
      normD 3 (intTab 3 mustABC) (cfg G 3 (rows3 r s t)) ∈ leftABC := by
  have hrs := canon_rs h
  obtain ⟨-, -, -, -, -, -, -, hu1, hu2, -⟩ := id h
  have hrt : r ≠ t := fun e => hu1 e.symm
  have hst : s ≠ t := fun e => hu2 e.symm
  have hinj := rowsInj3 hrs hrt hst
  -- The labels with both neighbours known.
  have hfx : ∀ x c d : ℕ, c < 12 → d < 12 →
      (∀ y, G.adj (lab (rows3 r s t) x) y ↔ y = lab (rows3 r s t) c ∨ y = lab (rows3 r s t) d) →
      inE mustABC x c = true → inE mustABC x d = true →
      ∀ y, y < 4 * 3 → G.adj (lab (rows3 r s t) x) (lab (rows3 r s t) y) →
        inE mustABC x y = true := by
    intro x c d hc hd hnb h1 h2 y hy hadj
    rcases (hnb _).mp hadj with e | e
    · obtain rfl := lab_inj hinj hy (by omega) e
      exact h1
    · obtain rfl := lab_inj hinj hy (by omega) e
      exact h2
  have hfull : ∀ x ∈ fullABC, ∀ y, y < 4 * 3 →
      G.adj (lab (rows3 r s t) x) (lab (rows3 r s t) y) → inE mustABC x y = true := by
    intro x hx
    simp only [fullABC, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfx 0 4 5 (by norm_num) (by norm_num) (nb_r0 h) (by decide) (by decide)
    · exact hfx 1 4 8 (by norm_num) (by norm_num) (nb_r1 h) (by decide) (by decide)
    · exact hfx 2 8 9 (by norm_num) (by norm_num) (nb_r2 h) (by decide) (by decide)
    · exact hfx 4 0 1 (by norm_num) (by norm_num) (nb_s0 h) (by decide) (by decide)
    · exact hfx 5 0 10 (by norm_num) (by norm_num) (nb_s1 h) (by decide) (by decide)
    · exact hfx 6 9 10 (by norm_num) (by norm_num) (nb_s2 h) (by decide) (by decide)
    · exact hfx 8 1 2 (by norm_num) (by norm_num) (nb_u h) (by decide) (by decide)
    · exact hfx 9 2 6 (by norm_num) (by norm_num) (nb_v h) (by decide) (by decide)
    · exact hfx 10 6 5 (by norm_num) (by norm_num) (nb_w h) (by decide) (by decide)
  have hsp : spABC (actualE G 3 (rows3 r s t))
      (normD 3 (intTab 3 (actualE G 3 (rows3 r s t))) (cfg G 3 (rows3 r s t))) = true := by
    refine gext_core extABC hmin (Or.inl jobsABC_tight) (rows3 r s t) hinj (by norm_num)
      (by have := hmin.four r; omega) ?_ ?_ ?_ ?_
    · intro e _ he
      have he' : stFam mustABC fullABC e = 1 := he
      have hm := must_of_st he'
      simp only [mustABC, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (nb_r0 h _).mpr (Or.inl rfl)
      · exact (nb_r0 h _).mpr (Or.inr rfl)
      · exact (nb_r1 h _).mpr (Or.inl rfl)
      · exact (nb_r1 h _).mpr (Or.inr rfl)
      · exact (nb_r2 h _).mpr (Or.inl rfl)
      · exact (nb_r2 h _).mpr (Or.inr rfl)
      · exact (nb_s1 h _).mpr (Or.inr rfl)
      · exact (nb_s2 h _).mpr (Or.inl rfl)
      · exact (nb_s2 h _).mpr (Or.inr rfl)
    · intro e he h0
      exact forb_of_st (must := mustABC) (full := fullABC) (by decide)
        (canon_low h t (by decide)) hfull e he h0
    · exact linkFilter_actual hmin hinj
    · intro q _
      exact alFam_of (tab := tabABC) (free := false)
        (fun a l hl => by simp [tabABC] at hl) (fun hf => absurd hf (by decide)) q
  have hsp' : spFam mustABC leftABC (actualE G 3 (rows3 r s t))
      (normD 3 (intTab 3 (actualE G 3 (rows3 r s t))) (cfg G 3 (rows3 r s t))) = true := hsp
  obtain ⟨hE, hT⟩ := spFam_iff.mp hsp'
  rw [hE] at hT
  exact ⟨hE, hT⟩

omit [Fintype R] in
/-- A label without conflicts inside the three rows has all its neighbours outside them. -/
private theorem outside_of_iso {t : R} (hE : Describes G 3 (rows3 r s t) mustABC) {o : ℕ}
    (ho : o < 12) (hiso : ∀ b < 12, inE mustABC o b = false) {z : Vertex R}
    (hz : G.adj (lab (rows3 r s t) o) z) : z.1 ∉ Dset 3 (rows3 r s t) := by
  intro hz1
  rw [mem_Dset3] at hz1
  obtain ⟨b, hb, rfl⟩ : ∃ b, b < 12 ∧ lab (rows3 r s t) b = z := by
    obtain ⟨h1, h2, h3⟩ := exists_lab3 r s t z
    rcases hz1 with e | e | e
    · obtain ⟨b, hb, hl⟩ := h1 e
      exact ⟨b, by omega, hl⟩
    · obtain ⟨b, -, hb, hl⟩ := h2 e
      exact ⟨b, by omega, hl⟩
    · obtain ⟨b, -, hb, hl⟩ := h3 e
      exact ⟨b, hb, hl⟩
  have := (hE o b (by omega) (by omega)).mpr hz
  rw [hiso b hb] at this
  exact Bool.false_ne_true this

/-- Reading a boundary with two copies `i`, `j` of the pair `[x, y]` and a label `o` without
internal conflicts whose entries contain neither `x` nor `y`. -/
private theorem shared_core (hmin : Crit G) {t : R} (hinj : RowsInj 3 (rows3 r s t))
    (hE : Describes G 3 (rows3 r s t) mustABC) {T : List (List ℕ)}
    (hT : normD 3 (intTab 3 mustABC) (cfg G 3 (rows3 r s t)) = T)
    {x y o i j : ℕ} (hx : x < 12) (hy : y < 12) (ho : o < 12) (hxy : x ≠ y) (hij : i ≠ j)
    (hiso : ∀ b < 12, inE mustABC o b = false)
    (hi : T.getD i [] = [x, y]) (hj : T.getD j [] = [x, y])
    (hTo : ∀ n < T.length, o ∈ T.getD n [] → x ∉ T.getD n [] ∧ y ∉ T.getD n []) :
    SharedPair G r s t (lab (rows3 r s t) x) (lab (rows3 r s t) y) (lab (rows3 r s t) o) := by
  obtain ⟨z1, z2, hz, o1, o2, a1, a2⟩ :=
    two_of_pair (x := x) (y := y) hinj (by norm_num) hE hij (by rw [hT]; exact hi)
      (by rw [hT]; exact hj)
  have hx' : x < 4 * 3 := by omega
  have hy' : y < 4 * 3 := by omega
  have p1 : G.adj (lab (rows3 r s t) x) z1 := G.symm ((a1 x hx').mpr (Or.inl rfl))
  have p2 : G.adj (lab (rows3 r s t) x) z2 := G.symm ((a2 x hx').mpr (Or.inl rfl))
  have q1 : G.adj (lab (rows3 r s t) y) z1 := G.symm ((a1 y hy').mpr (Or.inr rfl))
  have q2 : G.adj (lab (rows3 r s t) y) z2 := G.symm ((a2 y hy').mpr (Or.inr rfl))
  have hpq : lab (rows3 r s t) x ≠ lab (rows3 r s t) y := fun e => hxy (lab_inj hinj hx' hy' e)
  have hne := rows_ne_of_shared hmin hpq hz p1 p2 q1 q2
  have d1 : z1.1 ≠ r ∧ z1.1 ≠ s ∧ z1.1 ≠ t :=
    ⟨fun e => o1 (mem_Dset3.mpr (Or.inl e)), fun e => o1 (mem_Dset3.mpr (Or.inr (Or.inl e))),
      fun e => o1 (mem_Dset3.mpr (Or.inr (Or.inr e)))⟩
  have d2 : z2.1 ≠ r ∧ z2.1 ≠ s ∧ z2.1 ≠ t :=
    ⟨fun e => o2 (mem_Dset3.mpr (Or.inl e)), fun e => o2 (mem_Dset3.mpr (Or.inr (Or.inl e))),
      fun e => o2 (mem_Dset3.mpr (Or.inr (Or.inr e)))⟩
  refine ⟨⟨z1, z2, hne, d1.1, d1.2.1, d1.2.2, d2.1, d2.2.1, d2.2.2, p1, p2, q1, q2⟩, ?_⟩
  intro z hoz
  have hout := outside_of_iso hE ho hiso hoz
  obtain ⟨n, z', -, -, hn, hb⟩ :=
    index_of_adj hinj (by norm_num) hE hout (a := o) (by omega) (G.symm hoz)
  rw [hT] at hn hb
  have hon : o ∈ T.getD n [] := (hb o (by omega)).mpr (G.symm hoz)
  obtain ⟨hxn, hyn⟩ := hTo n hn hon
  exact ⟨fun e => hxn ((hb x hx').mpr (G.symm e)), fun e => hyn ((hb y hy').mpr (G.symm e))⟩

theorem together_canon (hmin : Crit G) {t : R}
    (h : NineAt G r s 0 1 2 0 1 2 (t, 0) (t, 1) (t, 2)) :
    NineTogether G r s 3 3 (t, 0) (t, 1) (t, 2) := by
  have hrs := canon_rs h
  obtain ⟨-, -, -, -, -, -, -, hu1, hu2, -⟩ := id h
  have hrt : r ≠ t := fun e => hu1 e.symm
  have hst : s ≠ t := fun e => hu2 e.symm
  have hinj := rowsInj3 hrs hrt hst
  obtain ⟨hA, hT⟩ := abc_core hmin h
  have hE : Describes G 3 (rows3 r s t) mustABC := by
    rw [← hA]
    exact describes_actualE hinj
  have nadj : ∀ a b, a < 12 → b < 12 → inE mustABC a b = false →
      ¬ G.adj (lab (rows3 r s t) a) (lab (rows3 r s t) b) := by
    intro a b ha hb hab hadj
    have := (hE a b (by omega) (by omega)).mpr hadj
    rw [hab] at this
    exact Bool.false_ne_true this
  refine ⟨⟨rfl, rfl⟩, donorsA_card h, donorsB_card h, donorsC_card h rfl rfl, ?_⟩
  intro c3 h1 h2 h3
  have key : ∀ c : Label, c ≠ 0 → c ≠ 1 → c ≠ 2 → c = 3 := by decide
  obtain rfl := key c3 (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
    (fun e => h3 (by rw [e]))
  refine ⟨nadj 3 7 (by norm_num) (by norm_num) (by decide),
    nadj 3 11 (by norm_num) (by norm_num) (by decide),
    nadj 7 11 (by norm_num) (by norm_num) (by decide), ?_⟩
  simp only [leftABC, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with hT | hT | hT
  · exact Or.inr (Or.inr (shared_core hmin hinj hE hT (x := 7) (y := 11) (o := 3) (i := 2)
      (j := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      rfl rfl (by decide)))
  · exact Or.inl (shared_core hmin hinj hE hT (x := 3) (y := 7) (o := 11) (i := 0)
      (j := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      rfl rfl (by decide))
  · exact Or.inr (Or.inl (shared_core hmin hinj hE hT (x := 3) (y := 11) (o := 7) (i := 0)
      (j := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
      rfl rfl (by decide)))

/-- **All together**, with canonical labels in the rows `r`, `s`. -/
theorem together (hmin : Crit G) {u v w : Vertex R} (h : NineAt G r s 0 1 2 0 1 2 u v w)
    (huv : u.1 = v.1) (hvw : v.1 = w.1) : NineTogether G r s 3 3 u v w := by
  obtain ⟨-, -, -, -, -, -, -, hu1, hu2, -, -, -, -, hne_uv, hne_vw, hne_uw, -⟩ := id h
  have l01 : u.2 ≠ v.2 := fun e => hne_uv (Prod.ext huv e)
  have l02 : u.2 ≠ w.2 := fun e => hne_uw (Prod.ext (huv.trans hvw) e)
  have l12 : v.2 ≠ w.2 := fun e => hne_vw (Prod.ext hvw e)
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three l01 l02 l12
  have hπr : relabelRow u.1 σ r = 1 := relabelRow_of_ne σ (fun e => hu1 e.symm)
  have hπs : relabelRow u.1 σ s = 1 := relabelRow_of_ne σ (fun e => hu2 e.symm)
  have hfu : relV (relabelRow u.1 σ) (u.1, 0) = u := by
    rw [relV_relabelRow_self, hσ0]
  have hfv : relV (relabelRow u.1 σ) (u.1, 1) = v := by
    rw [relV_relabelRow_self, hσ1]
    exact Prod.ext huv rfl
  have hfw : relV (relabelRow u.1 σ) (u.1, 2) = w := by
    rw [relV_relabelRow_self, hσ2]
    exact Prod.ext (huv.trans hvw) rfl
  have hN : NineAt G r s (relabelRow u.1 σ r 0) (relabelRow u.1 σ r 1) (relabelRow u.1 σ r 2)
      (relabelRow u.1 σ s 0) (relabelRow u.1 σ s 1) (relabelRow u.1 σ s 2)
      (relV (relabelRow u.1 σ) (u.1, 0)) (relV (relabelRow u.1 σ) (u.1, 1))
      (relV (relabelRow u.1 σ) (u.1, 2)) := by
    rw [hπr, hπs, hfu, hfv, hfw]
    simp only [Equiv.Perm.one_apply]
    exact h
  have hc := together_canon (hmin.relabel (relabelRow u.1 σ))
    (NineAt.to_relabel (relabelRow u.1 σ) hN)
  have := NineTogether.of_relabel (relabelRow u.1 σ) hc
  rw [hfu, hfv, hfw, hπr, hπs] at this
  simp only [Equiv.Perm.one_apply] at this
  exact this

end DegreeTwo.Nine
