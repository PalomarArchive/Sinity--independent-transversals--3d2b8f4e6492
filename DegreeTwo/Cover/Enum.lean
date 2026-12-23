module

public import DegreeTwo.Cover.Sym
public import DegreeTwo.Cover.Frame

@[expose] public section

/-!
# The searches visit the actual configuration

`enum_visit` and `extEnum_visit` say that the kernel-evaluated searches of
`DegreeTwo.Cover.Defs` reach the configuration (resp. the set of internal
conflicts) of any graph. `Job.core` combines this with the soundness of the
certificates: in a smallest counterexample, the configuration of the deleted
rows of a passed job is one of those the job sets aside.
-/

noncomputable section
open Classical
namespace DegreeTwo.Cover
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-! ## Pure facts about the searches -/

/-- The row pairing of row `i` only reads the slots of rows `0, …, i`. -/
theorem rowPairing_prefix (k : ℕ) (I : List ℕ) (P : ℕ → ℕ) {i m n : ℕ} (hm : 8 * (i + 1) ≤ m)
    (hn : 8 * (i + 1) ≤ n) :
    rowPairing k I ((List.range m).map P) i = rowPairing k I ((List.range n).map P) i := by
  have hc : ∀ t < 8, content k I ((List.range m).map P) (8 * i + t) =
      content k I ((List.range n).map P) (8 * i + t) := by
    intro t ht
    have h1 : partner ((List.range m).map P) (8 * i + t) = P (8 * i + t) := by
      simp [partner, List.getD_eq_getElem?_getD, show 8 * i + t < m by omega]
    have h2 : partner ((List.range n).map P) (8 * i + t) = P (8 * i + t) := by
      simp [partner, List.getD_eq_getElem?_getD, show 8 * i + t < n by omega]
    rw [content_eq, content_eq, h1, h2]
  rw [rowPairing_eq, rowPairing_eq]
  apply List.map_congr_left
  intro s hs
  rw [hc s (List.mem_range.mp hs)]
  refine congrArg (fun o : Option Nat => o.getD s) ?_
  apply find?_congr'
  intro t ht
  rw [hc t (List.mem_range.mp ht)]

/-- The search reaches any pairing `P` that is an involution on the slots,
pairs only free slots of different labels, and satisfies the branch conditions. -/
theorem enum_visit {k : ℕ} {I : List ℕ} {allow : List ℕ → Bool} {leaf : List ℕ → Bool}
    (P : ℕ → ℕ) {m : ℕ} (hm : m ≤ 8 * k)
    (hlt : ∀ t < 8 * k, P t < 8 * k) (hinv : ∀ t < 8 * k, P (P t) = t)
    (hfree : ∀ t < 8 * k, P t = t ∨ (P t / 2 ≠ t / 2 ∧ I.getD t 0 = 0 ∧ I.getD (P t) 0 = 0))
    (hrow : ∀ t < m, rowCheck k I ((List.range (t + 1)).map P) = true)
    (hallow : ∀ t < m, allow ((List.range (t + 1)).map P) = true) :
    ∀ n s, s + n = m → enum k I (fwdTab k I) allow leaf n ((List.range s).map P) = true →
      leaf ((List.range m).map P) = true := by
  intro n
  induction n with
  | zero =>
    intro s hs he
    rw [show s = m by omega] at he
    exact he
  | succ n ih =>
    intro s hs he
    have hsm : s < m := by omega
    have hs8 : s < 8 * k := by omega
    have hlen : ((List.range s).map P).length = s := by simp
    have hext : (List.range s).map P ++ [P s] = (List.range (s + 1)).map P := by
      simp [List.range_succ]
    have hcont :
        (!(rowCheck k I ((List.range (s + 1)).map P) && allow ((List.range (s + 1)).map P)) ||
        enum k I (fwdTab k I) allow leaf n ((List.range (s + 1)).map P)) = true →
        leaf ((List.range m).map P) = true := by
      intro h
      rw [hrow s hsm, hallow s hsm] at h
      simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h
      exact ih (s + 1) (by omega) h
    have hmem : ∀ x, x ∈ (List.range s).map P ↔ ∃ j < s, P j = x := by
      intro x
      simp only [List.mem_map, List.mem_range]
    rw [enum_succ, hlen] at he
    by_cases hb : ((List.range s).map P).idxOf s < s
    · rw [ite_eq_left hb] at he
      have hget :=
        List.getElem_idxOf (show ((List.range s).map P).idxOf s < ((List.range s).map P).length
        by rw [hlen]; exact hb)
      simp only [List.getElem_map, List.getElem_range] at hget
      have hbs : ((List.range s).map P).idxOf s = P s := by
        have := hinv _ (show ((List.range s).map P).idxOf s < 8 * k by omega)
        rw [hget] at this
        exact this.symm
      rw [hbs, hext] at he
      exact hcont he
    · rw [ite_eq_right hb] at he
      have hns : s ∉ (List.range s).map P := by
        intro h
        have h' := List.idxOf_lt_length_iff.mpr h
        rw [hlen] at h'
        exact hb h'
      have hge : s ≤ P s := by
        by_contra hlt
        exact hns ((hmem s).mpr ⟨P s, by omega, hinv s hs8⟩)
      have hnp : P s ∉ (List.range s).map P := by
        intro h
        obtain ⟨j, hj, hjs⟩ := (hmem _).mp h
        have := hinv j (by omega)
        rw [hjs, hinv s hs8] at this
        omega
      have hF : P s ∈ (fwdTab k I).getD s [] := by
        have e : (fwdTab k I).getD s [] = if I.getD s 0 != 0 then [s]
            else s :: ((List.range (8 * k)).filter fun a =>
              decide (s < a) && a / 2 != s / 2 && I.getD a 0 == 0) := by
          simp [fwdTab, List.getD_eq_getElem?_getD, hs8]
        rw [e]
        rcases hfree s hs8 with h | ⟨h1, h2, h3⟩
        · rw [h]; split <;> simp
        · have hne : P s ≠ s := fun h => h1 (by rw [h])
          have hc : ¬ ((I.getD s 0 != 0) = true) := by rw [h2]; decide
          rw [ite_eq_right hc]
          refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr (hlt s hs8), ?_⟩)
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq]
          exact ⟨⟨by omega, h1⟩, h3⟩
      have h1 := List.all_eq_true.mp he (P s) hF
      have htaken : (((List.range s).map P).filter fun x => decide (s < x)).contains
          (P s) = false := by
        rw [Bool.eq_false_iff]
        intro h
        exact hnp (List.mem_filter.mp (List.contains_iff_mem.mp h)).1
      rw [htaken, Bool.false_or, hext] at h1
      exact hcont h1

/-- The search over internal conflicts reaches the set of pairs satisfying `A`. -/
theorem extEnum_visit {leafE : List (ℕ × ℕ) → Bool} {st : ℕ × ℕ → ℕ} (A : ℕ × ℕ → Prop)
    (ps : List (ℕ × ℕ)) (h : extEnum leafE st ps [] = true)
    (hmust : ∀ e ∈ ps, st e = 1 → A e) (hforb : ∀ e ∈ ps, st e = 0 → ¬ A e)
    (hdeg : ∀ a, (ps.filter fun e => decide (A e)).countP (touch a) ≤ 2) :
    leafE (ps.filter fun e => decide (A e)) = true := by
  have key : ∀ (rest acc : List (ℕ × ℕ)), extEnum leafE st rest acc = true →
      (∀ e ∈ rest, st e = 1 → A e) → (∀ e ∈ rest, st e = 0 → ¬ A e) →
      (∀ a, (acc ++ rest.filter fun e => decide (A e)).countP (touch a) ≤ 2) →
      leafE (acc ++ rest.filter fun e => decide (A e)) = true := by
    intro rest
    induction rest with
    | nil =>
      intro acc h _ _ _
      simpa [extEnum] using h
    | cons e rest ih =>
      intro acc h hm hf hd
      simp only [extEnum, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      have hm' : ∀ e' ∈ rest, st e' = 1 → A e' := fun e' he' => hm e' (List.mem_cons_of_mem _ he')
      have hf' : ∀ e' ∈ rest, st e' = 0 → ¬ A e' := fun e' he' => hf e' (List.mem_cons_of_mem _ he')
      by_cases hA : A e
      · have hfil : (e :: rest).filter (fun e => decide (A e)) = e :: rest.filter fun e =>
          decide (A e) :=
          List.filter_cons_of_pos (by simpa using hA)
        have eacc : acc ++ (e :: rest).filter (fun e => decide (A e)) =
            (acc ++ [e]) ++ rest.filter fun e => decide (A e) := by
          rw [hfil]; simp
        rw [eacc] at hd ⊢
        have hst : st e ≠ 0 := fun h0 => hf e (List.mem_cons_self ..) h0 hA
        have hc : ∀ x, touch x e = true → acc.countP (touch x) < 2 := by
          intro x hx
          have := hd x
          simp [List.countP_append, hx] at this
          omega
        have h1' : touch e.1 e = true := by simp [touch]
        have h2' : touch e.2 e = true := by simp [touch]
        have hrest : extEnum leafE st rest (acc ++ [e]) = true := by
          rcases h2 with ((h | h) | h) | h
          · exact absurd h hst
          · exact absurd (hc _ h1') (by omega)
          · exact absurd (hc _ h2') (by omega)
          · exact h
        exact ih _ hrest hm' hf' hd
      · have hfil : (e :: rest).filter (fun e => decide (A e)) = rest.filter fun e =>
          decide (A e) :=
          List.filter_cons_of_neg (by simpa using hA)
        rw [hfil] at hd ⊢
        have hst : st e ≠ 1 := fun h1 => hA (hm e (List.mem_cons_self ..) h1)
        have hrest : extEnum leafE st rest acc = true := by
          rcases h1 with h | h
          · exact absurd h hst
          · exact h
        exact ih _ hrest hm' hf' hd
  have := key ps [] h hmust hforb (fun a => by rw [List.nil_append]; exact hdeg a)
  rw [List.nil_append] at this
  exact this

theorem lookup_zip_mem : ∀ {keys : List ℕ} {ents : List Entry} {x : ℕ} {c : Entry},
    (keys.zip ents).lookup x = some c → c ∈ ents
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, e :: es, x, c, h => by
    rw [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_zip_mem h)

/-- A certified boundary: the entry found by `certAt` is listed and has that boundary. -/
theorem certAt_spec {k : ℕ} {E : List (ℕ × ℕ)} {keys : List ℕ} {ents : List Entry}
    {D : List (List ℕ)} (h : certAt k E (keys.zip ents) D = true) :
    ∃ c ∈ ents, c.B = ⟨k, E, D, []⟩ := by
  rw [certAt, force_eq] at h
  cases hl : (keys.zip ents).lookup (dcode D) with
  | none => rw [hl] at h; simp at h
  | some c =>
    rw [hl] at h
    refine ⟨c, lookup_zip_mem hl, ?_⟩
    have h' : eqB c.B k E D = true := h
    simp only [eqB, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    rw [← h1, ← h2, ← h3, ← h4]

/-! ## Jobs -/

/-- **Coverage by a job.** Let `G` be a smallest counterexample and `rows` number
`j.k` distinct rows whose internal conflicts are `j.E`. If the configuration
satisfies the job's branch condition, it is one of those the job sets aside. -/
theorem Job.core (j : Job) (hj : j.OK) (ht : ∀ c ∈ j.ents, Equality.Tightened c) {G : Graph R}
    (hmin : Crit G) (rows : ℕ → R)
    (hinj : RowsInj j.k rows) (hk1 : 1 ≤ j.k) (hk : j.k < Fintype.card R)
    (hE : Describes G j.k rows j.E)
    (hallow : ∀ t < 8 * j.k, allowOf j.alw j.k j.I
      ((List.range (t + 1)).map (pairK G j.k rows)) = true) :
    specialOf j.spec (normD j.k j.I (cfg G j.k rows)) = true := by
  have hpre := hj.pre
  simp only [Job.pre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨hI, hF⟩, hd⟩, hk4⟩ := hpre
  have hlt : ∀ t < 8 * j.k, pairK G j.k rows t < 8 * j.k := fun t ht => pairK_lt ht
  have hinv : ∀ t < 8 * j.k, pairK G j.k rows (pairK G j.k rows t) = t := fun t _ =>
    pairK_invol hinj t
  have hfree : ∀ t < 8 * j.k, pairK G j.k rows t = t ∨ (pairK G j.k rows t / 2 ≠ t / 2 ∧
      j.I.getD t 0 = 0 ∧ j.I.getD (pairK G j.k rows t) 0 = 0) := by
    intro t ht
    rw [hI]
    exact pairK_free hinj hE ht
  have hrow : ∀ t < 8 * j.k,
      rowCheck j.k j.I ((List.range (t + 1)).map (pairK G j.k rows)) = true := by
    intro t ht
    rw [rowCheck_eq, List.length_map, List.length_range]
    by_cases h8 : (t + 1) % 8 = 0
    · have hi : (t + 1) / 8 - 1 < j.k := by omega
      rw [rowPairing_prefix j.k j.I (pairK G j.k rows)
        (show 8 * ((t + 1) / 8 - 1 + 1) ≤ t + 1 by omega)
        (show 8 * ((t + 1) / 8 - 1 + 1) ≤ 8 * j.k by omega)]
      have e2 : (List.range (8 * j.k)).map (pairK G j.k rows) = cfg G j.k rows := rfl
      rw [e2, hI, rowPairing_cfg hinj hE hi, Crit.one_row hmin]
      simp
    · simp [h8]
  have htop := hj.top
  rw [Job.top, hF] at htop
  have hp : j.pres.contains ((List.range j.d).map (pairK G j.k rows)) = true :=
    enum_visit (leaf := fun pre => j.pres.contains pre) (pairK G j.k rows) hd hlt hinv hfree
    (fun t ht => hrow t (by omega)) (fun t ht => hallow t (by omega)) j.d 0 (by omega)
    (by rw [List.range_zero, List.map_nil]; exact htop)
  have hsub := Job.AllSub.mem hj.sub (List.contains_iff_mem.mp hp)
  rw [Job.sub, hF] at hsub
  have hleaf := enum_visit (leaf := j.leaf) (pairK G j.k rows) le_rfl hlt hinv hfree hrow hallow
    (8 * j.k - j.d) j.d (by omega) hsub
  have e2 : (List.range (8 * j.k)).map (pairK G j.k rows) = cfg G j.k rows := rfl
  rw [e2, Job.leaf_eq, Bool.or_eq_true] at hleaf
  rcases hleaf with h | h
  · exact h
  · exfalso
    obtain ⟨c, hc, hB⟩ := certAt_spec h
    have hok : c.ok = true := AllOK.mem hj.ents hc
    rw [Entry.ok, hB] at hok
    have hcard := card_Dset hinj
    have hreal := realizes_norm (G := G) hinj hk4 hE
    rw [normB, ← hI] at hreal
    exact hmin.cert hreal hok hk1 hk (by rw [← hB]; exact ht c hc)

/-- **Coverage by a family of jobs.** If the known conflicts and non-conflicts
inside `k` rows of a smallest counterexample match the status function, and
the configuration satisfies the branch condition, we have a contradiction. -/
theorem ext_core {st : ℕ × ℕ → ℕ} {k alw : ℕ} {jobs : List Job} (h : ExtOK st k alw jobs)
    (ht : ∀ j ∈ jobs, ∀ c ∈ j.ents, Equality.Tightened c)
    {G : Graph R} (hmin : Crit G) (rows : ℕ → R) (hinj : RowsInj k rows) (hk1 : 1 ≤ k)
    (hk4 : k ≤ 4) (hk : k < Fintype.card R)
    (hmust : ∀ e ∈ allPairs k, st e = 1 → G.adj (lab rows e.1) (lab rows e.2))
    (hforb : ∀ e ∈ allPairs k, st e = 0 → ¬ G.adj (lab rows e.1) (lab rows e.2))
    (hallow : ∀ t < 8 * k, allowOf alw k (intTab k (actualE G k rows))
      ((List.range (t + 1)).map (pairK G k rows)) = true) : False := by
  have hx : jobs.any (fun j => j.E == actualE G k rows) = true :=
    extEnum_visit (fun e => G.adj (lab rows e.1) (lab rows e.2)) (allPairs k) h.ext hmust hforb
    (fun a => actualE_deg hinj a)
  obtain ⟨j, hjm, hjE⟩ := List.any_eq_true.mp hx
  obtain ⟨hok, hj⟩ := AllJobs.mem h.jobs hjm
  simp only [Bool.and_eq_true, beq_iff_eq] at hj hjE
  obtain ⟨⟨hk', halw⟩, hspec⟩ := hj
  have hEj : j.E = actualE G k rows := hjE
  subst hk' halw
  have hpre := hok.pre
  simp only [Job.pre, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  have hIj : j.I = intTab j.k j.E := hpre.1.1.1
  have hc :=
    Job.core j hok (ht j hjm) hmin rows hinj hk1 hk (by rw [hEj]; exact describes_actualE hinj)
    (by intro t ht; rw [hIj, hEj]; exact hallow t ht)
  rw [hspec] at hc
  simp [specialOf] at hc

end DegreeTwo.Cover
