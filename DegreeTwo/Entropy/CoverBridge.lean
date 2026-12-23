module

public import DegreeTwo.Entropy.CoverSingle
public import DegreeTwo.Entropy.FeesCyc

@[expose] public section

/-!
# The finite inequality for the bridge of a separate nine-cycle

The star of the bridge consists of its own row and the two rows of the nine-cycle. Its contacts are
known (`Layout.Sep`, `Layout.Good.apart`), so the residual star at every outside choice is a
`bridgeStar`: rows 1 and 2 are the rows `A`, `B` with the centre and the first wing exchanged, and
the first labels of row 0 survive, with the bridge as label 0.
-/

namespace DegreeTwo.Entropy

/-! ## The bits of `bridgeStar` -/

/-- The possible contacts of a `bridgeStar`. -/
def bridgeAdj (u w : ℕ) : Bool :=
  [(4, 8), (4, 9), (5, 8), (0, 10), (0, 6), (8, 4), (9, 4), (8, 5), (10, 0), (6, 0)].contains (u, w)

/-- The surviving labels of a `bridgeStar`. -/
def bridgeAlive (n a c e f u : ℕ) : Bool :=
  [Nat.blt 0 n, Nat.blt 1 n, Nat.blt 2 n, Nat.blt 3 n, true, Nat.beq a 1, Nat.beq a 1, Nat.beq e 1,
    true, Nat.beq c 1,
    Nat.beq c 1, Nat.beq f 1].getD u false

/-- The masks of a `bridgeStar` are those of `bridgeAlive` and `bridgeAdj`. -/
def BridgeBits (S : Star) (n a c e f : ℕ) : Prop :=
  S.P < 2 ^ 16 ∧ nib S.P 3 = 0 ∧ (∀ u < 12, tb S.P u = bridgeAlive n a c e f u) ∧
    ∀ u < 16, ∀ w < 16, tb (S.nb u) w = (bridgeAdj u w && (tb S.P u && tb S.P w))

instance (S : Star) (n a c e f : ℕ) : Decidable (BridgeBits S n a c e f) := by
  unfold BridgeBits; infer_instance

theorem bridgeStar_bits : ∀ n < 4, ∀ a < 2, ∀ c < 2, ∀ e < 2, ∀ f < 2,
    BridgeBits (bridgeStar (n + 1) a c e f) (n + 1) a c e f := by
  decide +kernel

theorem bridgeAdj_row : ∀ u < 16, ∀ w < 16, bridgeAdj u w = true → u / 4 ≠ w / 4 := by decide

/-- The contacts between two different rows, in the coordinates of the star. -/
theorem bridgeAdj_01 : ∀ a b : Label, bridgeAdj (4 * 0 + a.val) (4 * 1 + b.val) = true ↔ a = 0 ∧
    b = 2 := by decide
theorem bridgeAdj_02 : ∀ a b : Label, bridgeAdj (4 * 0 + a.val) (4 * 2 + b.val) = true ↔ a = 0 ∧
    b = 2 := by decide
theorem bridgeAdj_12 : ∀ a b : Label, bridgeAdj (4 * 1 + a.val) (4 * 2 + b.val) = true ↔
    linkB (Equiv.swap (0 : Label) 1 a) (Equiv.swap (0 : Label) 1 b) = true := by decide
theorem bridgeAdj_symm : ∀ u < 12, ∀ w < 12, bridgeAdj u w = bridgeAdj w u := by decide

theorem swap_two : ∀ b : Label, Equiv.swap (0 : Label) 1 b = 2 ↔ b = 2 := by decide

end DegreeTwo.Entropy

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete

variable {R : Type} [Fintype R] {G : Graph R} {L : Layout G} {reps rootReps : ℕ → ℕ → ℕ → List ℕ}

/-! ## The residual star -/

/-- The facts about the bridge `v` and the rows `A`, `B` of its nine-cycle. -/
structure AtBridge (L : Layout G) (v : Vertex R) (A B : R) : Prop where
  sep : L.Sep A B
  dA : (L.d A 1).1 = B
  br : L.br A = v
  va : v.1 ≠ A
  vb : v.1 ≠ B
  only : ∀ a w, w.1 = A ∨ w.1 = B → G.adj (v.1, a) w → a = v.2
  star : insert v.1 (L.star v) = {v.1, A, B}

theorem Layout.Good.atBridge (hL : L.Good) {A : R} (h2 : qtype G A = 2) (h1 : role G A = 1) :
    AtBridge L (L.br A) A (L.d A 1).1 := by
  have S := hL.sep h2 h1
  obtain ⟨-, b2, -, b4, -⟩ := hL.bridge A h2 h1
  have e1 : G.adj (L.br A) (L.lab A 2) := (S.br _).mpr (.inl rfl)
  have e2 : G.adj (L.br A) (L.lab (L.d A 1).1 2) := (S.br _).mpr (.inr rfl)
  refine ⟨S, rfl, rfl, G.cross e1, fun c => G.cross e2 c, fun a w hw e =>
    congrArg Prod.snd ((hL.apart A h2 h1 a).1 w hw e), ?_⟩
  congr 1
  refine (eq_of_subset_of_card_le (fun r hr => ?_) ?_).symm
  · rcases mem_insert.mp hr with rfl | hr
    · exact hL.adj_star e1
    · rw [mem_singleton.mp hr]; exact (hL.adj_star e2 : (L.lab (L.d A 1).1 2).1 ∈ _)
  · rw [hL.star_card _ b4, card_pair S.ne]

/-- The numbering of the rows of a nine-cycle in a `bridgeStar`. -/
def bridgeLab (L : Layout G) (A : R) : Equiv.Perm Label := (Equiv.swap 0 1).trans (L.σ A)

theorem AtBridge.adj_iff {v : Vertex R} {A B : R} (H : AtBridge L v A B) {row : ℕ → R}
    {lab : ℕ → Equiv.Perm Label}
    (r0 : row 0 = v.1) (r1 : row 1 = A) (r2 : row 2 = B) (l0 : lab 0 0 = v.2)
      (l1 : lab 1 = bridgeLab L A)
    (l2 : lab 2 = bridgeLab L B) : ∀ i < 3, ∀ j < 3, ∀ a b : Label,
      G.adj (row i, lab i a) (row j, lab j b) ↔
        bridgeAdj (4 * i + a.val) (4 * j + b.val) = true := by
  have key0 : ∀ (C : R) (hC : C = A ∨ C = B) (a b : Label),
      G.adj (row 0, lab 0 a) (C, bridgeLab L C b) ↔ a = 0 ∧ b = 2 := by
    intro C hC a b
    have hv : (v.1, v.2) = L.br A := H.br.symm
    have e0 : (C, bridgeLab L C b) = L.lab C (Equiv.swap 0 1 b) := rfl
    rw [r0, e0, ← swap_two b]
    constructor
    · intro e
      have ha := H.only _ _ hC e
      refine ⟨(lab 0).injective (ha.trans l0.symm), ?_⟩
      rw [ha, hv, H.sep.br] at e
      rcases hC with rfl | rfl
      · rcases e with e | e
        · exact L.lab_cancel e
        · exact absurd (congrArg Prod.fst e) H.sep.ne
      · rcases e with e | e
        · exact absurd (congrArg Prod.fst e).symm H.sep.ne
        · exact L.lab_cancel e
    · rintro ⟨rfl, e⟩
      rw [l0, hv, H.sep.br, e]
      rcases hC with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  have k01 : ∀ a b, G.adj (row 0, lab 0 a) (row 1, lab 1 b) ↔
      bridgeAdj (4 * 0 + a.val) (4 * 1 + b.val) = true := fun a b => by
    rw [bridgeAdj_01, r1, l1]; exact key0 A (.inl rfl) a b
  have k02 : ∀ a b, G.adj (row 0, lab 0 a) (row 2, lab 2 b) ↔
      bridgeAdj (4 * 0 + a.val) (4 * 2 + b.val) = true := fun a b => by
    rw [bridgeAdj_02, r2, l2]; exact key0 B (.inr rfl) a b
  have k12 : ∀ a b, G.adj (row 1, lab 1 a) (row 2, lab 2 b) ↔
      bridgeAdj (4 * 1 + a.val) (4 * 2 + b.val) = true := fun a b => by
    rw [bridgeAdj_12, r1, r2, l1, l2]; exact H.sep.link _ _
  have same : ∀ i < 3, ∀ a b : Label, G.adj (row i, lab i a) (row i, lab i b) ↔
      bridgeAdj (4 * i + a.val) (4 * i + b.val) = true :=
    fun i hi a b =>
      ⟨fun e => (G.cross e rfl).elim, fun e =>
      absurd (by omega) (bridgeAdj_row _ (by omega) _ (by omega) e)⟩
  have flip : ∀ i < 3, ∀ j < 3,
      (∀ a b, G.adj (row i, lab i a) (row j, lab j b) ↔
      bridgeAdj (4 * i + a.val) (4 * j + b.val) = true) →
      ∀ a b, G.adj (row j, lab j a) (row i, lab i b) ↔ bridgeAdj (4 * j + a.val) (4 * i + b.val) =
        true := fun i hi j hj h a b => by
    rw [bridgeAdj_symm _ (by omega) _ (by omega), ← h b a]; exact ⟨G.symm, G.symm⟩
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · exact same 0 hi
  · exact k01
  · exact k02
  · exact flip 0 (by norm_num) 1 hi k01
  · exact same 1 hi
  · exact k12
  · exact flip 0 (by norm_num) 2 hi k02
  · exact flip 1 (by norm_num) 2 hi k12
  · exact same 2 hi

/-- The residual star of a bridge is a `bridgeStar`. -/
theorem AtBridge.exists_star {v : Vertex R} {A B : R} (H : AtBridge L v A B) {D : Finset R}
    (hD : D = {v.1, A, B})
    (x : Choice ↥(Dᶜ)) : ∃ (n a c e f : ℕ) (row : ℕ → R) (lab : ℕ → Equiv.Perm Label),
      (1 ≤ n ∧ n < 5 ∧ a < 2 ∧ c < 2 ∧ e < 2 ∧ f < 2) ∧
        Realizes G D x (bridgeStar n a c e f) row lab ∧ row 0 = v.1 ∧ row 1 = A ∧ row 2 = B ∧
        lab 0 0 = v.2 ∧ lab 1 = bridgeLab L A ∧ lab 2 = bridgeLab L B := by
  have mA : A ∈ D := by rw [hD]; simp
  have mB : B ∈ D := by rw [hD]; simp
  have mv : v.1 ∈ D := by rw [hD]; simp
  have nbv : ∀ w, G.adj v w → w.1 ∈ D := fun w e => by
    rw [← H.br, H.sep.br] at e
    rcases e with rfl | rfl
    · exact mA
    · exact mB
  have hv : v.2 ∈ aliveSet G D x v.1 :=
    mem_filter.mpr ⟨mem_univ _, fun q e => mem_compl.mp q.2 (nbv _ e)⟩
  obtain ⟨π, hπ, hπv⟩ := exists_perm_alive_last _ hv
  have hpos : 0 < (aliveSet G D x v.1).card := card_pos.mpr ⟨_, hv⟩
  have hle := aliveSet_le G D x v.1
  obtain ⟨last, hl, hπl⟩ : ∃ l : Label, l.val = (aliveSet G D x v.1).card - 1 ∧
    π l = v.2 := ⟨_, rfl, hπv⟩
  clear hπv
  generalize (aliveSet G D x v.1).card = n at *
  let π0 : Equiv.Perm Label := (Equiv.swap 0 last).trans π
  have h00 : π0 0 = v.2 := by simp only [π0, Equiv.trans_apply, Equiv.swap_apply_left]; exact hπl
  have h0 : ∀ a : Label, π0 a ∈ aliveSet G D x v.1 ↔ a.val < n := by
    intro a
    simp only [π0, Equiv.trans_apply, hπ]
    by_cases c0 : a = 0
    · subst c0; rw [Equiv.swap_apply_left]; simp only [Fin.val_zero]; omega
    · by_cases c1 : a = last
      · rw [c1, Equiv.swap_apply_right]; simp only [Fin.val_zero]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne c0 c1]
  let al : R → Label → ℕ := fun C l => bn (decide (L.σ C l ∈ aliveSet G D x C))
  have bn2 : ∀ b, bn b < 2 := by decide
  have al2 : ∀ C l, al C l < 2 := fun C l => bn2 _
  have al1 : ∀ C l, al C l = 1 ↔ L.σ C l ∈ aliveSet G D x C := fun C l => by
    have : ∀ b, bn b = 1 ↔ b = true := by decide
    rw [this, decide_eq_true_eq]
  let row : ℕ → R := fun i => if i = 0 then v.1 else if i = 1 then A else B
  let lab : ℕ → Equiv.Perm Label := fun i =>
    if i = 0 then π0 else if i = 1 then bridgeLab L A else bridgeLab L B
  have hadj := H.adj_iff (row := row) (lab := lab) rfl rfl rfl h00 rfl rfl
  have bits := bridgeStar_bits (n - 1) (by omega) _ (al2 A 2) _ (al2 B 2) _ (al2 A 3) _ (al2 B 3)
  rw [Nat.sub_add_cancel hpos] at bits
  obtain ⟨b1, b2, b3, b4⟩ := bits
  -- the first wing survives, and the centre with the second wing
  have row_al : ∀ C C' : R, C ∈ D → C' ∈ D →
      (∀ a b, G.adj (L.lab C a) (L.lab C' b) ↔ linkB a b = true) →
      (∀ a, G.adj (L.d C 2) (L.lab C a) ↔ a = 0 ∨ a.val = 2) → (L.d C 2).1 ≠ C' →
        G.adj (L.lab C 2) v →
      L.σ C 1 ∈ aliveSet G D x C ∧ (L.σ C 0 ∈ aliveSet G D x C ↔ L.σ C 2 ∈ aliveSet G D x C) := by
    intro C C' mC mC' hl h2 hne e2
    have d0 : G.adj (L.lab C 0) (L.d C 2) := G.symm ((h2 0).mpr (.inl rfl))
    have d2 : G.adj (L.lab C 2) (L.d C 2) := G.symm ((h2 2).mpr (.inr rfl))
    have out : ∀ (q : ↥(Dᶜ)) (w : Vertex R), w.1 ∈ D → (q.1, x q) ≠ w := fun q w hw e =>
      mem_compl.mp q.2 (by rw [← e] at hw; exact hw)
    have iff : ∀ (l : Label) (w : Vertex R), w.1 ∈ D → w ≠ L.d C 2 → G.adj (L.lab C l) w →
        G.adj (L.lab C l) (L.d C 2) →
        (L.σ C l ∈ aliveSet G D x C ↔ ∀ q : ↥(Dᶜ), (q.1, x q) ≠ L.d C 2) := by
      intro l w hw hw2 e e'
      simp only [aliveSet, mem_filter, mem_univ, true_and]
      constructor
      · intro h q hq
        exact h q (by rw [hq]; exact e')
      · intro h q hq
        rcases nbr_cases G e e' hw2 hq with c | c
        · exact out q w hw c
        · exact h q c
    constructor
    · refine mem_filter.mpr ⟨mem_univ _, fun q e => ?_⟩
      rcases nbr_cases G ((hl 1 1).mpr (by decide)) ((hl 1 0).mpr (by decide))
        (fun c => absurd (L.lab_cancel c) (by decide)) e with c | c
      · exact out q _ mC' c
      · exact out q _ mC' c
    · rw [iff 0 (L.lab C' 1) mC' (fun c => hne (congrArg Prod.fst c).symm)
        ((hl 0 1).mpr (by decide)) d0,
        iff 2 v mv (fun c => ?_) e2 d2]
      have hbr := (H.sep.br (L.lab C 0)).mp (by rw [H.br, c]; exact G.symm d0)
      rcases hbr with e | e
      · have e1 := congrArg Prod.fst e; simp only [Layout.lab] at e1; subst e1; exact absurd
          (L.lab_cancel e) (by decide)
      · have e1 := congrArg Prod.fst e; simp only [Layout.lab] at e1; subst e1; exact absurd
          (L.lab_cancel e) (by decide)
  have rA :=
    row_al A B mA mB H.sep.link H.sep.a2 H.sep.aB
    (by rw [← H.br]; exact G.symm ((H.sep.br _).mpr (.inl rfl)))
  have rB := row_al B A mB mA (fun a b => by
    rw [show G.adj (L.lab B a) (L.lab A b) ↔
      G.adj (L.lab A b) (L.lab B a) from ⟨G.symm, G.symm⟩, H.sep.link]
    revert a b; decide) H.sep.c2 H.sep.cA
      (by rw [← H.br]; exact G.symm ((H.sep.br _).mpr (.inr rfl)))
  have halive : ∀ i < 3, ∀ a : Label,
      bridgeAlive n (al A 2) (al B 2) (al A 3) (al B 3) (4 * i + a.val) = true ↔
      lab i a ∈ aliveSet G D x (row i) := by
    intro i hi a
    interval_cases i
    · rw [show lab 0 = π0 from rfl, show row 0 = v.1 from rfl, h0]
      fin_cases a <;> simp [bridgeAlive]
    · rw [show lab 1 = bridgeLab L A from rfl, show row 1 = A from rfl]
      fin_cases a
      · simpa [bridgeAlive, bridgeLab] using rA.1
      · simpa [bridgeAlive, bridgeLab, al1] using rA.2.symm
      · simp [bridgeAlive, bridgeLab, al1, Equiv.swap_apply_of_ne_of_ne]
      · simp [bridgeAlive, bridgeLab, al1, Equiv.swap_apply_of_ne_of_ne]
    · rw [show lab 2 = bridgeLab L B from rfl, show row 2 = B from rfl]
      fin_cases a
      · simpa [bridgeAlive, bridgeLab] using rB.1
      · simpa [bridgeAlive, bridgeLab, al1] using rB.2.symm
      · simp [bridgeAlive, bridgeLab, al1, Equiv.swap_apply_of_ne_of_ne]
      · simp [bridgeAlive, bridgeLab, al1, Equiv.swap_apply_of_ne_of_ne]
  refine ⟨n, al A 2, al B 2, al A 3, al B 3, row, lab,
    ⟨by omega, by omega, al2 _ _, al2 _ _, al2 _ _, al2 _ _⟩, ?_, rfl, rfl, rfl, h00, rfl, rfl⟩
  have n3 : (bridgeStar n (al A 2) (al B 2) (al A 3) (al B 3)).n = 3 := rfl
  constructor
  · rw [n3]; norm_num
  · exact b1
  · intro u hu w hw e
    rw [b4 u hu w hw, Bool.and_eq_true, Bool.and_eq_true] at e
    exact ⟨e.2.1, e.2.2, bridgeAdj_row u hu w hw e.1⟩
  · rw [n3]
    intro i hi j hj e
    interval_cases i <;> interval_cases j <;> try rfl
    · exact absurd e H.va
    · exact absurd e H.vb
    · exact absurd e.symm H.va
    · exact absurd e H.sep.ne
    · exact absurd e.symm H.vb
    · exact absurd e.symm H.sep.ne
  · rw [n3]
    intro i hi
    interval_cases i
    · exact mv
    · exact mA
    · exact mB
  · rw [n3, hD]; exact card_eq_three.mpr ⟨_, _, _, H.va, H.vb, H.sep.ne, rfl⟩
  · rw [n3]
    intro i h1 h2
    obtain rfl : i = 3 := by omega
    exact b2
  · rw [n3]
    intro i hi a
    rw [b3 _ (by omega), halive i hi a]
    simp [aliveSet]
  · rw [n3]
    intro i hi j hj a b p1 p2
    rw [b4 _ (by omega) _ (by omega), p1, p2, Bool.and_true, Bool.and_true, hadj i hi j hj]

/-! ## The charges -/

/-- A surviving label without neighbours in the star is not blocked. -/
theorem Realizes.stat_ne_zero {D : Finset R} {x : Choice ↥(Dᶜ)} {S : Star} {row : ℕ → R}
    {lab : ℕ → Equiv.Perm Label}
    (h : Realizes G D x S row lab) {i : ℕ} (hi : i < S.n) {a : Label}
      (hp : tb S.P (4 * i + a.val) = true)
    (hn : ∀ w, w.1 ∈ D → ¬ G.adj (row i, lab i a) w) (y : Choice ↥D) : stat G (glue D x y)
      (row i, lab i a) ≠ 0 := by
  have hf : lab i a ∈ free G (glue D x y) (row i) := by
    refine mem_filter.mpr ⟨mem_univ _, fun r _ e => ?_⟩
    by_cases hr : r ∈ D
    · exact hn _ hr e
    · rw [glue, dite_eq_right hr] at e
      exact (h.alive i hi a).mp hp ⟨r, mem_compl.mpr hr⟩ e
  unfold stat
  split_ifs <;> norm_num

/-- The score of a bridge. -/
theorem Layout.Good.score_bridge (hL : L.Good) {A : R} (h2 : qtype G A = 2) (h1 : role G A = 1)
    (z : Choice R) :
    L.score z (L.br A) =
    ((if Sel z (L.br A) then L.atomSum (L.br A) z else 0) + L.moveSum (L.br A) z -
      RR * (L.baseCh z (L.br A) + L.twiceCh z (L.br A) + L.edgeCh z (L.br A) +
        L.dummyCh z (L.br A) + L.triCh z (L.br A))) -
      RR * (pCycCost (L.cycMask z A) + pCycCost (L.cycMask z (L.d A 1).1)) -
        RR * L.ownCh z (L.br A) := by
  have S := hL.sep h2 h1
  obtain ⟨b1, b2, b3, -⟩ := hL.bridge A h2 h1
  obtain ⟨p, hp, hm, e1, e2, hr, -⟩ := hL.mate A (1, 1) (by simp [Layout.wings]) ⟨h2, h1.ge⟩
  have q2 : qtype G (L.d A 1).1 = 2 := hm.1
  have r2 : role G (L.d A 1).1 = 1 := hr.trans h1
  have e : (univ.filter fun C => qtype G C = 2 ∧ role G C = 1 ∧ L.br C = L.br A) =
      {A, (L.d A 1).1} := by
    ext C
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨q, r, hb⟩
      have := (S.br (L.lab C 2)).mp (by rw [← hb]; exact ((hL.sep q r).br _).mpr (.inl rfl))
      exact this.imp (congrArg Prod.fst) (congrArg Prod.fst)
    · rintro (rfl | rfl)
      · exact ⟨h2, h1, rfl⟩
      · exact ⟨q2, r2, b1⟩
  have e3 : L.linkCh z (L.br A) = pCyc (L.cycMask z A) + pCyc (L.cycMask z (L.d A 1).1) := by
    unfold Layout.linkCh
    rw [e, sum_pair S.ne, ite_eq_right (fun c => c.1 b3), sum_eq_zero fun p _ =>
      ite_eq_right (fun c => by rw [b3] at c; exact absurd c.1 (by norm_num))]
    ring
  unfold Layout.score Layout.rootCh
  rw [e, sum_pair S.ne, e3]
  unfold Layout.cycFee
  ring

/-- The inequality for the bridge of a separate nine-cycle. -/
theorem one_bridge (hC : KernelCerts reps rootReps) (hL : L.Good) {A : R} (h2 : qtype G A = 2)
    (h1 : role G A = 1) :
    GROUP * RR * ((legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.score x (L.br A) := by
  have H := hL.atBridge h2 h1
  obtain ⟨-, -, b3, hv, -⟩ := hL.bridge A h2 h1
  have main := sum_legal_le_of_fiber (G := G) (D := insert (L.br A).1 (L.star (L.br A))) (d := 1)
    (f := fun z => L.score z (L.br A)) fun x hne => by
    obtain ⟨y0, hy0⟩ := hne
    have hx := outLegal_of_mem_fiber hy0
    have hsc := hL.score_bridge h2 h1
    obtain ⟨n, a, c, e, f, row, lab, ⟨n1, n2, ha, hc, he, hf⟩, h, r0, r1, r2, l0, l1, l2⟩ :=
      H.exists_star H.star x
    have hck := checkBridgeStar_mono hC.atoms (hC.bridge_ok n n1 (by omega) a ha c hc e he f hf)
    have hadj := H.adj_iff r0 r1 r2 l0 l1 l2
    generalize hB : (L.d A 1).1 = B at *
    generalize bridgeStar n a c e f = S at *
    have ev : L.br A = (row 0, lab 0 0) := Prod.ext r0.symm l0.symm
    generalize hbr : L.br A = v at *
    subst ev
    have hn : S.n = 3 := by
      rw [← h.card_D, H.star]; exact card_eq_three.mpr ⟨_, _, _, H.va, H.vb, H.sep.ne, rfl⟩
    have h0 : 0 < S.n := by omega
    have i1 : 1 < S.n := by omega
    have i2 : 2 < S.n := by omega
    rw [checkBridgeStar_iff] at hck
    unfold bridgeOwnNet withOwn at hck
    have hnet :=
      h.rootNet_eq hL hx h0 0 rfl (hh := none) b3 (h.slotsMatch_one hL hn 0 rfl (not_quiet hv)
      fun j _ w1 w2 a1 a2 e1 e2 => hL.single_one hv a1 a2 (e1.trans e2.symm))
    simp only [mul_zero, zero_add, Fin.val_zero] at hnet
    have hAB : (L.d B 1).1 = A := by rw [H.sep.dB]; rfl
    have dn : ∀ u, dead S u = 1 ↔ tb S.P u = false := fun u => by
      unfold dead; cases tb S.P u <;> decide
    have bd : ∀ (P : Prop) [Decidable P] (u : ℕ), (P ↔ tb S.P u = false) →
        (if P then 1 else 0) = dead S u := by
      intro P _ u hP
      unfold dead
      split_ifs with c
      · rw [hP.mp c]; rfl
      · rw [Bool.not_eq_false _ |>.mp fun c' => c (hP.mpr c')]; rfl
    -- the donor `d C 2` is selected exactly if the centre of `C` is deleted
    have hdon : ∀ (C C' : R) (i : ℕ), i < S.n → row i = C → lab i = bridgeLab L C →
        C' ∈ insert (row 0) (L.star (row 0, lab 0 0)) →
        G.adj (L.lab C 0) (L.lab C' 1) → G.adj (L.d C 2) (L.lab C 0) →
          (L.d C 2).1 ∉ insert (row 0) (L.star (row 0, lab 0 0)) →
        ∀ y, Sel (glue _ x y) (L.d C 2) ↔ tb S.P (4 * i + 1) = false := by
      intro C C' i hi rC lC mC' g1 g2 hout y
      have hl : (row i, lab i 1) = L.lab C 0 := by rw [rC, lC]; simp [bridgeLab, Layout.lab]
      have := h.alive i hi 1
      rw [hl] at this
      constructor
      · intro s
        rw [← Bool.not_eq_true, show (4 * i + 1) = 4 * i + (1 : Label).val from rfl, this]
        intro c
        refine c ⟨_, mem_compl.mpr hout⟩ ?_
        unfold Sel at s
        rw [glue, dite_eq_right hout] at s
        rw [s]; exact G.symm g2
      · intro s
        by_contra hs
        rw [← Bool.not_eq_true, show (4 * i + 1) = 4 * i + (1 : Label).val from rfl, this] at s
        refine s fun r e => ?_
        rcases nbr_cases G g1 (G.symm g2) (fun c => hout (by rw [← c]; exact mC')) e with c | c
        · exact mem_compl.mp r.2
            (by have := congrArg Prod.fst c; simp only at this; rw [this]; exact mC')
        · apply hs
          unfold Sel
          rw [← c, glue, dite_eq_right (mem_compl.mp r.2)]
    have hsp : ∀ (C : R) (i : ℕ) (hi : i < S.n), i ≠ 0 → row i = C → lab i = bridgeLab L C →
        ∀ y ∈ fiber G _ x,
        (stat G (glue _ x y) (L.lab C 3) = 0 ↔ tb S.P (4 * i + 3) = false) := by
      intro C i hi hi0 rC lC y hy
      have hl : L.lab C 3 = (row i, lab i 3) := by
        rw [rC, lC]; simp [bridgeLab, Layout.lab, Equiv.swap_apply_of_ne_of_ne]
      rw [hl]
      constructor
      · intro s
        by_contra hp
        rw [Bool.not_eq_false] at hp
        refine h.stat_ne_zero hi (a := 3) hp (fun w hw e => ?_) y s
        obtain ⟨j, hj, ej⟩ := h.row_surj hw
        obtain ⟨b, hb⟩ := (lab j).surjective w.2
        rw [show w = (row j, lab j b) from Prod.ext ej.symm hb.symm,
          hadj i (by omega) j (by omega)] at e
        have : ∀ i < 3, i ≠ 0 → ∀ j < 3, ∀ b : Label,
            bridgeAdj (4 * i + (3 : Label).val) (4 * j + b.val) = false := by decide
        rw [this i (by omega) hi0 j (by omega) b] at e
        exact Bool.noConfusion e
      · exact fun s => h.stat_dead hi (a := 3) s hy
    have mA : A ∈ insert (row 0) (L.star (row 0, lab 0 0)) := by rw [H.star]; simp
    have mB : B ∈ insert (row 0) (L.star (row 0, lab 0 0)) := by rw [H.star]; simp
    have oA : (L.d A 2).1 ∉ insert (row 0) (L.star (row 0, lab 0 0)) := by
      rw [H.star]; simp only [mem_insert, mem_singleton, not_or]
      have t1 := H.sep.ab; rw [hbr] at t1
      exact ⟨t1.symm, fun c => G.cross ((H.sep.a2 0).mpr (.inl rfl)) c, H.sep.aB⟩
    have oB : (L.d B 2).1 ∉ insert (row 0) (L.star (row 0, lab 0 0)) := by
      rw [H.star]; simp only [mem_insert, mem_singleton, not_or]
      have t1 := H.sep.bc; rw [hbr] at t1
      exact ⟨t1.symm, H.sep.cA, fun c => G.cross ((H.sep.c2 0).mpr (.inl rfl)) c⟩
    have sA :=
      hdon A B 1 i1 r1 l1 mB ((H.sep.link 0 1).mpr (by decide)) ((H.sep.a2 0).mpr (.inl rfl)) oA
    have sB :=
      hdon B A 2 i2 r2 l2 mA (G.symm ((H.sep.link 1 0).mpr (by decide)))
      ((H.sep.c2 0).mpr (.inl rfl)) oB
    have pA := hsp A 1 i1 (by norm_num) r1 l1
    have pB := hsp B 2 i2 (by norm_num) r2 l2
    obtain ⟨-, -, hbrB⟩ : True ∧ True ∧ L.br B = (row 0, lab 0 0) := ⟨trivial, trivial, by
      have := (hL.bridge A h2 h1).1; rw [hB, hbr] at this; exact this⟩
    have hsel : ∀ y : Choice ↥(insert (row 0) (L.star (row 0, lab 0 0))),
        (if Sel (glue _ x y) (row 0, lab 0 0) then 1 else 0) = bn (tb (h.enc y) 0) := fun y => by
      have := h.tb_enc_iff y h0 0
      simp only [mul_zero, Fin.val_zero, add_zero] at this
      split_ifs with c
      · rw [this.mpr c]; rfl
      · rw [← this, Bool.not_eq_true] at c; rw [c]; rfl
    have hbrn : bridgeNet atomQ S S.fills =
        ∑ y ∈ fiber G (insert (row 0) (L.star (row 0, lab 0 0))) x,
        (L.score (glue _ x y) (row 0, lab 0 0) + RR * L.ownCh (glue _ x y) (row 0, lab 0 0)) := by
      unfold bridgeNet
      rw [hnet,
        ← h.sum_fiber_eq_sumF hx (fun z => pCycCost (L.cycMask z A) + pCycCost (L.cycMask z B)) _
        fun y hy => ?_]
      · rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by rw [hsc]; ring
      · unfold Layout.cycMask
        simp only [hB, hAB, hbr, hbrB, hsel y, bd _ _ (sA y), bd _ _ (sB y), bd _ _ (pA y hy),
          bd _ _ (pB y hy)]
    refine h.own_ok hL hx hn hv b3 hck.1 (fun w hw how => hck.2 w hw how) ?_
    rw [hbrn, sum_add_distrib, ← mul_sum]
    simp only [add_sub_cancel_right]
  simpa using main

end DegreeTwo.Entropy
