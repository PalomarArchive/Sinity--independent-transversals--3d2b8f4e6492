module

public import Mathlib.Tactic.IntervalCases
public import DegreeTwo.Small
public import DegreeTwo.Cert.Sound
public import DegreeTwo.Cert.OneRowCheck

@[expose] public section

/-!
# The one-row donor restriction

An outside label meeting two labels of a row is a *donor* to that row. If the
bound holds with one row fewer and fails for `G`, then the pairs hit by donors
in any row are: none; two distinct pairs sharing a label; or the three pairs
of a triangle. Here both the reduction and the case coverage are formal: the
kernel visits all 513 slot pairings of a row (`all_pairings`).
-/

noncomputable section
open Classical
namespace DegreeTwo
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-- Labels of row `r` adjacent to `u`. -/
def hits (G : Graph R) (r : R) (u : Vertex R) : Finset Label :=
  Finset.univ.filter fun a => G.adj u (r, a)

/-- Labels with two neighbours in row `r`. -/
def donors (G : Graph R) (r : R) : Finset (Vertex R) :=
  Finset.univ.filter fun u => (hits G r u).card = 2

/-- No donor; or two or three donors hitting distinct pairs that cover exactly
three labels (two pairs sharing a label, or the three pairs of a triangle). -/
def AllowedDonors (G : Graph R) (r : R) : Prop :=
  donors G r = ∅ ∨
  (((donors G r).card = 2 ∨ (donors G r).card = 3) ∧
    Set.InjOn (hits G r) (donors G r) ∧
    ((donors G r).biUnion (hits G r)).card = 3)

/-! ## The enumeration -/

namespace OneRow
open Cert.OneRow

lemma enum_succ (n : ℕ) (pre : List ℕ) :
    enum (n + 1) pre = (List.range 8).all fun a => !okNext pre a || enum n (pre ++ [a]) := rfl

/-- Every slot pairing of one row is allowed or has a valid deletion certificate. -/
theorem all_pairings : Cert.OneRow.enum 8 [] = true := by
  show enum (7 + 1) [] = true
  rw [enum_succ, List.all_eq_true]
  intro a ha
  rw [List.mem_range] at ha
  rw [Bool.or_eq_true]
  right
  show enum (6 + 1) _ = true
  rw [enum_succ, List.all_eq_true]
  intro b hb
  rw [List.mem_range] at hb
  interval_cases a <;> interval_cases b <;> first | (simp; done) | decide

/-- A pairing given as a function passes the search if all its prefixes are legitimate. -/
theorem enum_leaf (P : ℕ → ℕ) : ∀ n s, s + n = 8 → enum n ((List.range s).map P) = true →
    (∀ t, s ≤ t → t < 8 → okNext ((List.range t).map P) (P t) = true) →
    leaf ((List.range 8).map P) = true
  | 0, s, hs, he, _ => by
      rw [show s = 8 by omega] at he
      exact he
  | n+1, s, hs, he, hok => by
      have h0 := hok s le_rfl (by omega)
      have ha : P s < 8 := by
        simp only [okNext, Bool.and_eq_true, decide_eq_true_eq] at h0
        exact h0.1.1.1
      rw [enum_succ, List.all_eq_true] at he
      have h1 := he (P s) (List.mem_range.mpr ha)
      rw [h0, Bool.not_true, Bool.false_or] at h1
      have e : (List.range s).map P ++ [P s] = (List.range (s + 1)).map P := by
        simp [List.range_succ]
      rw [e] at h1
      exact enum_leaf P n (s + 1) (by omega) h1 fun t ht ht8 => hok t (by omega) ht8

end OneRow

/-! ## Slots of one row -/

namespace OneRow
open Cert.OneRow

omit [Fintype R] in
lemma includeV_inj {S : Finset R} {u v : Vertex ↥S} (h : includeV u = includeV v) : u = v := by
  obtain ⟨⟨a, ha⟩, x⟩ := u
  obtain ⟨⟨b, hb⟩, y⟩ := v
  simp only [includeV, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The label of slot `s`. -/
def slotLab (s : ℕ) : Label := ⟨s / 2 % 4, Nat.mod_lt _ (by decide)⟩

lemma card_adj_le (G : Graph R) (v : Vertex R) :
    (Finset.univ.filter fun y => G.adj v y).card ≤ 2 := by
  have h := G.cap v
  rw [ncard_eq_sum, ← Finset.card_filter] at h
  exact h

/-- Order a list of at most two elements by a key (longer lists are left alone). -/
def sort2 {α : Type} (κ : α → ℕ) : List α → List α
  | [x, y] => if κ y < κ x then [y, x] else [x, y]
  | l => l

@[simp] lemma mem_sort2 {α : Type} {κ : α → ℕ} {l : List α} {x : α} : x ∈ sort2 κ l ↔ x ∈ l := by
  unfold sort2
  split
  · split_ifs <;> simp [or_comm]
  · rfl

@[simp] lemma length_sort2 {α : Type} (κ : α → ℕ) (l : List α) : (sort2 κ l).length = l.length := by
  unfold sort2
  split
  · split_ifs <;> rfl
  · rfl

lemma nodup_sort2 {α : Type} (κ : α → ℕ) {l : List α} (h : l.Nodup) : (sort2 κ l).Nodup := by
  unfold sort2
  split
  · split_ifs
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true] at h ⊢
      exact fun e => h e.symm
    · exact h
  · exact h

lemma sort2_sorted {α : Type} (κ : α → ℕ) {l : List α} {x y : α} (hl : l.length ≤ 2)
    (h0 : (sort2 κ l)[0]? = some x) (h1 : (sort2 κ l)[1]? = some y) : κ x ≤ κ y := by
  match l, hl with
  | [], _ => simp [sort2] at h0
  | [_], _ => simp [sort2] at h1
  | [a, b], _ =>
    simp only [sort2] at h0 h1
    split_ifs at h0 h1 with hc
    · simp at h0 h1; subst h0 h1; omega
    · simp at h0 h1; subst h0 h1; omega
  | _ :: _ :: _ :: _, hl => simp at hl

variable (κ : Vertex R → ℕ) (G : Graph R) (r : R)

/-- Outside neighbours of label `a` of row `r`. -/
def nbrs (a : Label) : Finset (Vertex ↥(({r} : Finset R)ᶜ)) :=
  Finset.univ.filter fun u => G.adj (r, a) (includeV u)

lemma nbrs_card (a : Label) : (nbrs G r a).card ≤ 2 := by
  refine le_trans ?_ (card_adj_le G (r, a))
  apply Finset.card_le_card_of_injOn includeV
  · intro u hu
    rw [Finset.mem_coe, nbrs, Finset.mem_filter] at hu
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hu.2⟩
  · intro u _ v _ h
    exact includeV_inj h

/-- The outside label occupying slot `s` (slots `2a`, `2a+1` belong to label `a`); the two
neighbours of a label are ordered by the key `κ`. -/
def nb (s : ℕ) : Option (Vertex ↥(({r} : Finset R)ᶜ)) :=
  if s < 8 then (sort2 (fun u => κ (includeV u)) (nbrs G r (slotLab s)).toList)[s % 2]? else none

variable {κ G r}

lemma nb_spec {s : ℕ} {u} (h : nb κ G r s = some u) :
    s < 8 ∧ G.adj (r, slotLab s) (includeV u) := by
  unfold nb at h
  by_cases hs : s < 8
  · rw [ite_eq_left hs] at h
    have hm := List.mem_of_getElem? h
    rw [mem_sort2, Finset.mem_toList, nbrs, Finset.mem_filter] at hm
    exact ⟨hs, hm.2⟩
  · rw [ite_eq_right hs] at h
    cases h

lemma nb_of_adj {a : Label} {u} (h : G.adj (r, a) (includeV u)) :
    ∃ s, s < 8 ∧ slotLab s = a ∧ nb κ G r s = some u := by
  have hm : u ∈ sort2 (fun u => κ (includeV u)) (nbrs G r a).toList := by
    rw [mem_sort2, Finset.mem_toList, nbrs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h⟩
  obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp hm
  have hlen : (sort2 (fun u => κ (includeV u)) (nbrs G r a).toList).length ≤ 2 := by
    rw [length_sort2, Finset.length_toList]; exact nbrs_card G r a
  have ha := a.isLt
  have hsl : slotLab (2 * a.val + i) = a := by
    apply Fin.ext
    simp only [slotLab]
    omega
  refine ⟨2 * a.val + i, by omega, hsl, ?_⟩
  have h8 : 2 * a.val + i < 8 := by omega
  unfold nb
  rw [ite_eq_left h8, hsl, show (2 * a.val + i) % 2 = i by omega,
    List.getElem?_eq_getElem hi, hiu]

lemma nb_inj {s t : ℕ} {u} (hs : nb κ G r s = some u) (ht : nb κ G r t = some u)
    (hl : slotLab s = slotLab t) : s = t := by
  have hs8 := (nb_spec hs).1
  have ht8 := (nb_spec ht).1
  unfold nb at hs ht
  rw [ite_eq_left hs8] at hs
  rw [ite_eq_left ht8, ← hl] at ht
  have hnd := nodup_sort2 (fun u => κ (includeV u)) (Finset.nodup_toList (nbrs G r (slotLab s)))
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp ht
  have hmod := (hnd.getElem_inj_iff).mp (e1.trans e2.symm)
  have hv : s / 2 % 4 = t / 2 % 4 := congrArg Fin.val hl
  omega

/-- The two slots of a label are ordered by the key. -/
lemma nb_sorted {a : ℕ} {u v} (h0 : nb κ G r (2 * a) = some u)
    (h1 : nb κ G r (2 * a + 1) = some v) : κ (includeV u) ≤ κ (includeV v) := by
  have h8 := (nb_spec h1).1
  have hl : slotLab (2 * a + 1) = slotLab (2 * a) := by
    apply Fin.ext
    simp only [slotLab]
    omega
  unfold nb at h0 h1
  rw [ite_eq_left (by omega), show 2 * a % 2 = 0 by omega] at h0
  rw [ite_eq_left h8, hl, show (2 * a + 1) % 2 = 1 by omega] at h1
  exact sort2_sorted (fun u => κ (includeV u))
    (by rw [Finset.length_toList]; exact nbrs_card G r _) h0 h1

lemma nb_three {s t w : ℕ} {u} (hs : nb κ G r s = some u) (ht : nb κ G r t = some u)
    (hw : nb κ G r w = some u) (hst : s ≠ t) (hsw : s ≠ w) (htw : t ≠ w) : False := by
  have l1 : slotLab s ≠ slotLab t := fun h => hst (nb_inj hs ht h)
  have l2 : slotLab s ≠ slotLab w := fun h => hsw (nb_inj hs hw h)
  have l3 : slotLab t ≠ slotLab w := fun h => htw (nb_inj ht hw h)
  have hcard := card_adj_le G (includeV u)
  have hsub : ({(r, slotLab s), (r, slotLab t), (r, slotLab w)} : Finset (Vertex R)) ⊆
      Finset.univ.filter fun y => G.adj (includeV u) y := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact G.symm (nb_spec hs).2
    · exact G.symm (nb_spec ht).2
    · exact G.symm (nb_spec hw).2
  have h3 : ({(r, slotLab s), (r, slotLab t), (r, slotLab w)} : Finset (Vertex R)).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simpa using l1, by simpa using l2, by simpa using l3, rfl⟩
  have := Finset.card_le_card hsub
  omega

variable (κ G r)

/-- The other slot of the outside label at slot `s`, or `s` itself. -/
def pairOf (s : ℕ) : ℕ :=
  if h : ∃ t, t < 8 ∧ t ≠ s ∧ ∃ u, nb κ G r s = some u ∧ nb κ G r t = some u then h.choose else s

variable {κ G r}

lemma pairOf_uniq {s t : ℕ} {u} (hs : nb κ G r s = some u) (ht : nb κ G r t = some u)
    (hts : t ≠ s) : pairOf κ G r s = t := by
  have ex : ∃ t, t < 8 ∧ t ≠ s ∧ ∃ u, nb κ G r s = some u ∧ nb κ G r t = some u :=
    ⟨t, (nb_spec ht).1, hts, u, hs, ht⟩
  unfold pairOf
  rw [dite_eq_left ex]
  obtain ⟨_, hne, u', hs', ht'⟩ := ex.choose_spec
  rw [hs] at hs'
  obtain rfl := Option.some_inj.mp hs'
  by_contra hne'
  exact nb_three hs ht ht' (Ne.symm hts) (Ne.symm hne) (Ne.symm hne')

lemma pairOf_ne {s : ℕ} (h : pairOf κ G r s ≠ s) :
    pairOf κ G r s < 8 ∧ ∃ u, nb κ G r s = some u ∧ nb κ G r (pairOf κ G r s) = some u := by
  by_cases ex : ∃ t, t < 8 ∧ t ≠ s ∧ ∃ u, nb κ G r s = some u ∧ nb κ G r t = some u
  · have hc := ex.choose_spec
    unfold pairOf
    rw [dite_eq_left ex]
    exact ⟨hc.1, hc.2.2⟩
  · exfalso
    apply h
    unfold pairOf
    rw [dite_eq_right ex]

lemma pairOf_lt {s : ℕ} (hs : s < 8) : pairOf κ G r s < 8 := by
  by_cases h : pairOf κ G r s = s
  · rw [h]; exact hs
  · exact (pairOf_ne h).1

lemma pairOf_invol {s : ℕ} (_hs : s < 8) : pairOf κ G r (pairOf κ G r s) = s := by
  by_cases h : pairOf κ G r s = s
  · rw [h]; exact h
  · obtain ⟨_, u, h1, h2⟩ := pairOf_ne h
    exact pairOf_uniq h2 h1 (Ne.symm h)

lemma pairOf_lab {s : ℕ} : pairOf κ G r s = s ∨ pairOf κ G r s / 2 ≠ s / 2 := by
  by_cases h : pairOf κ G r s = s
  · exact Or.inl h
  · right
    obtain ⟨_, u, h1, h2⟩ := pairOf_ne h
    intro heq
    apply h
    exact nb_inj h2 h1 (Fin.ext (by simp only [slotLab]; rw [heq]))

lemma slot_cases {s t : ℕ} {u} (hs : nb κ G r s = some u) (ht : nb κ G r t = some u) :
    t = s ∨ t = pairOf κ G r s := by
  by_cases h : t = s
  · exact Or.inl h
  · exact Or.inr (pairOf_uniq hs ht h).symm

variable (κ G r)

/-- The slot pairing of row `r`. -/
def pairing : List ℕ := (List.range 8).map (pairOf κ G r)

/-- Each outside label at its smaller slot. -/
def slotF (s : ℕ) : Option (Vertex ↥(({r} : Finset R)ᶜ)) :=
  if s ≤ pairOf κ G r s then nb κ G r s else none

variable {κ G r}

lemma partner_pairing {s : ℕ} (hs : s < 8) : partner (pairing κ G r) s = pairOf κ G r s := by
  simp [partner, pairing, List.getD_eq_getElem?_getD, hs]

lemma toB_D_getD (p : List ℕ) {s : ℕ} (hs : s < 8) : (toB p).D.getD s [] = slotD p s := by
  simp [toB, List.getD_eq_getElem?_getD, hs]

lemma slotF_some {s : ℕ} {u} (h : slotF κ G r s = some u) :
    s ≤ pairOf κ G r s ∧ nb κ G r s = some u := by
  unfold slotF at h
  by_cases hc : s ≤ pairOf κ G r s
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; cases h

lemma okNext_pairing {t : ℕ} (ht : t < 8) :
    okNext ((List.range t).map (pairOf κ G r)) (pairOf κ G r t) = true := by
  have hget : ∀ j < t, ((List.range t).map (pairOf κ G r)).getD j 8 = pairOf κ G r j := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, hj]
  unfold okNext
  simp only [List.length_map, List.length_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨pairOf_lt ht, pairOf_lab⟩, ?_⟩, ?_⟩
  · by_cases hle : t ≤ pairOf κ G r t
    · exact Or.inl hle
    · right
      rw [hget _ (by omega), pairOf_invol ht]
  · intro j hj
    rw [hget j hj]
    by_cases hj' : pairOf κ G r j = t
    · right
      rw [← hj', pairOf_invol (by omega)]
    · left
      exact hj'

lemma leaf_pairing : leaf (pairing κ G r) = true :=
  enum_leaf (pairOf κ G r) 8 0 rfl (by simpa using all_pairings)
    fun _ _ ht => okNext_pairing ht

theorem realizes : Realizes G {r} (toB (pairing κ G r)) (fun _ => r) (slotF κ G r) where
  card := by simp [toB]
  rows_inj := by
    intro i hi j hj _
    simp only [toB] at hi hj
    omega
  rows_mem := by
    intro r'
    simp [toB, eq_comm]
  f_inj := by
    intro i j u hi hj
    obtain ⟨hle1, h1⟩ := slotF_some hi
    obtain ⟨hle2, h2⟩ := slotF_some hj
    by_contra hne
    have e1 := pairOf_uniq h1 h2 (Ne.symm hne)
    have e2 := pairOf_uniq h2 h1 hne
    omega
  f_lt := by
    intro i u hi
    have := (nb_spec (slotF_some hi).2).1
    simpa [toB] using this
  f_adj := by
    intro i u hi a ha
    obtain ⟨hle, hnb⟩ := slotF_some hi
    have hi8 := (nb_spec hnb).1
    simp only [toB] at ha
    rw [toB_D_getD _ hi8]
    unfold slotD
    rw [partner_pairing hi8]
    have back : ∀ s, nb κ G r s = some u → G.adj (includeV u) (lab (fun _ => r) (s / 2)) :=
      fun s hs => G.symm (nb_spec hs).2
    have fwd : G.adj (includeV u) (lab (fun _ => r) a) → ∃ s, nb κ G r s = some u ∧ s / 2 = a := by
      intro hadj
      obtain ⟨s, hs8, hsl, hs⟩ := nb_of_adj (G.symm hadj)
      refine ⟨s, hs, ?_⟩
      have := congrArg Fin.val hsl
      simp only [slotLab] at this
      omega
    by_cases hp : pairOf κ G r i = i
    · have c1 : (pairOf κ G r i == i) = true := by simp [hp]
      rw [ite_eq_left c1]
      constructor
      · intro hm
        rw [List.mem_singleton] at hm
        subst hm
        exact back i hnb
      · intro hadj
        obtain ⟨s, hs, hsa⟩ := fwd hadj
        rw [List.mem_singleton]
        rcases slot_cases hnb hs with rfl | h
        · exact hsa.symm
        · rw [hp] at h; subst h; exact hsa.symm
    · have hlt : i < pairOf κ G r i := by omega
      have c2 : ¬ (pairOf κ G r i == i) = true := by simp [hp]
      rw [ite_eq_right c2, ite_eq_left hlt]
      obtain ⟨_, u', h1', h2'⟩ := pairOf_ne hp
      rw [hnb] at h1'
      obtain rfl := Option.some_inj.mp h1'
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact back i hnb
        · exact back _ h2'
      · intro hadj
        obtain ⟨s, hs, hsa⟩ := fwd hadj
        rcases slot_cases hnb hs with rfl | rfl
        · exact Or.inl hsa.symm
        · exact Or.inr hsa.symm
  cover := by
    intro u a _ hadj
    obtain ⟨s, hs8, _, hs⟩ := nb_of_adj (G.symm hadj)
    by_cases hle : s ≤ pairOf κ G r s
    · refine ⟨s, ?_⟩
      unfold slotF
      rw [ite_eq_left hle]
      exact hs
    · have hne : pairOf κ G r s ≠ s := by omega
      obtain ⟨_, u', h1, h2⟩ := pairOf_ne hne
      rw [hs] at h1
      obtain rfl := Option.some_inj.mp h1
      refine ⟨pairOf κ G r s, ?_⟩
      unfold slotF
      have hle' : pairOf κ G r s ≤ s := by omega
      rw [pairOf_invol hs8, ite_eq_left hle']
      exact h2
  internal := by
    intro a _ a' _ hadj
    exact (G.cross hadj rfl).elim
  forb := by
    intro e he
    simp [toB] at he

/-! ## Donors -/

variable (κ G r)

/-- The outside label at slot `s`, as a vertex of `G`. -/
def dv (s : ℕ) : Vertex R := ((nb κ G r s).map includeV).getD (r, 0)

/-- The labels hit by the outside label at slot `s`. -/
def hitsA (s : ℕ) : Finset Label := {slotLab s, slotLab (pairOf κ G r s)}

/-- Smaller slots of the outside labels with two slots. -/
def donorSlots : Finset ℕ := (Finset.range 8).filter fun s => s < pairOf κ G r s

variable {κ G r}

lemma mem_donorSlots {s : ℕ} : s ∈ donorSlots κ G r ↔ s < 8 ∧ s < pairOf κ G r s := by
  simp [donorSlots]

lemma donor_some {s : ℕ} (hs : s ∈ donorSlots κ G r) :
    ∃ u, nb κ G r s = some u ∧ nb κ G r (pairOf κ G r s) = some u ∧ dv κ G r s = includeV u := by
  rw [mem_donorSlots] at hs
  obtain ⟨_, u, h1, h2⟩ := pairOf_ne (κ := κ) (G := G) (r := r) (s := s) (by omega)
  exact ⟨u, h1, h2, by simp [dv, h1]⟩

lemma hits_dv {s : ℕ} (hs : s ∈ donorSlots κ G r) : hits G r (dv κ G r s) = hitsA κ G r s := by
  obtain ⟨u, h1, h2, hd⟩ := donor_some hs
  rw [hd]
  ext a
  simp only [hits, hitsA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hadj
    obtain ⟨t, _, hta, ht⟩ := nb_of_adj (G.symm hadj)
    rcases slot_cases h1 ht with rfl | rfl
    · exact Or.inl hta.symm
    · exact Or.inr hta.symm
  · rintro (rfl | rfl)
    · exact G.symm (nb_spec h1).2
    · exact G.symm (nb_spec h2).2

lemma dv_injOn : Set.InjOn (dv κ G r) (donorSlots κ G r) := by
  intro s hs t ht h
  obtain ⟨u, h1, _, hd1⟩ := donor_some hs
  obtain ⟨v, h1', _, hd2⟩ := donor_some ht
  rw [hd1, hd2] at h
  obtain rfl := includeV_inj h
  rcases slot_cases h1 h1' with e | e
  · exact e.symm
  · exfalso
    have hs' := mem_donorSlots.mp hs
    have ht' := mem_donorSlots.mp ht
    subst e
    rw [pairOf_invol hs'.1] at ht'
    omega

lemma donors_eq : donors G r = (donorSlots κ G r).image (dv κ G r) := by
  ext v
  simp only [donors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hv
    obtain ⟨a, b, hab, hh⟩ := Finset.card_eq_two.mp hv
    have ha : a ∈ hits G r v := by rw [hh]; simp
    have hb : b ∈ hits G r v := by rw [hh]; simp
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hvr : v.1 ∈ ({r} : Finset R)ᶜ := by
      rw [Finset.mem_compl, Finset.mem_singleton]
      exact G.cross ha
    let u : Vertex ↥(({r} : Finset R)ᶜ) := (⟨v.1, hvr⟩, v.2)
    have hu : includeV u = v := rfl
    have ha' : G.adj (includeV u) (r, a) := ha
    have hb' : G.adj (includeV u) (r, b) := hb
    obtain ⟨s, hs8, hsa, hs⟩ := nb_of_adj (κ := κ) (G.symm ha')
    obtain ⟨t, ht8, htb, ht⟩ := nb_of_adj (κ := κ) (G.symm hb')
    have hst : t ≠ s := by
      intro e
      subst e
      exact hab (hsa.symm.trans htb)
    have hp := pairOf_uniq hs ht hst
    rcases Nat.lt_or_gt_of_ne hst with h | h
    · refine ⟨t, mem_donorSlots.mpr ⟨ht8, ?_⟩, ?_⟩
      · rw [pairOf_uniq ht hs (Ne.symm hst)]; exact h
      · simp [dv, ht, hu]
    · refine ⟨s, mem_donorSlots.mpr ⟨hs8, by rw [hp]; exact h⟩, ?_⟩
      simp [dv, hs, hu]
  · rintro ⟨s, hs, rfl⟩
    rw [hits_dv hs, hitsA]
    have hs' := mem_donorSlots.mp hs
    apply Finset.card_pair
    intro h
    obtain ⟨u, h1, h2, _⟩ := donor_some hs
    have := nb_inj h1 h2 h
    omega

lemma nodupB_spec : ∀ {l : List (ℕ × ℕ)}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | q :: qs, h => by
      simp only [nodupB, Bool.and_eq_true] at h
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, nodupB_spec h.2⟩
      have := List.contains_iff_mem.mpr hm
      simp_all

lemma pairsOf_pairing : pairsOf (pairing κ G r) =
    ((List.range 8).filter fun s => decide (s < pairOf κ G r s)).map
      fun s => (min (s / 2) (pairOf κ G r s / 2), max (s / 2) (pairOf κ G r s / 2)) := by
  unfold pairsOf
  have hf : (List.range 8).filter (fun s => decide (s < partner (pairing κ G r) s)) =
      (List.range 8).filter (fun s => decide (s < pairOf κ G r s)) := by
    apply List.filter_congr
    intro s hs
    rw [partner_pairing (List.mem_range.mp hs)]
  rw [hf]
  apply List.map_congr_left
  intro s hs
  rw [partner_pairing (List.mem_range.mp (List.mem_filter.mp hs).1)]

lemma allowed_of_abs (h : allowedAbs (pairing κ G r) = true) : AllowedDonors G r := by
  let Tl := (List.range 8).filter fun s => decide (s < pairOf κ G r s)
  let g : ℕ → ℕ × ℕ := fun s => (min (s / 2) (pairOf κ G r s / 2), max (s / 2) (pairOf κ G r s / 2))
  have hps : pairsOf (pairing κ G r) = Tl.map g := pairsOf_pairing
  have hTnd : Tl.Nodup := List.nodup_range.filter _
  have hT : Tl.toFinset = donorSlots κ G r := by
    ext s
    simp [Tl, donorSlots]
  have hcard : (donors G r).card = Tl.length := by
    rw [donors_eq (κ := κ), Finset.card_image_of_injOn dv_injOn, ← hT,
      List.toFinset_card_of_nodup hTnd]
  have hbu : (donors G r).biUnion (hits G r) = (donorSlots κ G r).biUnion (hitsA κ G r) := by
    rw [donors_eq (κ := κ), Finset.image_biUnion]
    exact Finset.biUnion_congr rfl fun s hs => hits_dv hs
  have hlabcard : ((donorSlots κ G r).biUnion (hitsA κ G r)).card = labelsHit (Tl.map g) := by
    unfold labelsHit
    let Q : ℕ → Bool := fun a => (Tl.map g).any fun q => q.1 == a || q.2 == a
    have hnd4 : ((List.range 4).filter Q).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd4, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext n
    simp only [Finset.mem_map, Finset.mem_biUnion, Fin.valEmbedding_apply, List.mem_toFinset,
      List.mem_filter, List.mem_range, Q, List.any_eq_true, List.mem_map, Bool.or_eq_true,
      beq_iff_eq, hitsA, Finset.mem_insert, Finset.mem_singleton, mem_donorSlots, Tl,
      decide_eq_true_eq, g]
    constructor
    · rintro ⟨a, ⟨s, ⟨hs8, hsp⟩, ha⟩, rfl⟩
      have hp8 := pairOf_lt (κ := κ) (G := G) (r := r) hs8
      refine ⟨a.isLt, _, ⟨s, ⟨hs8, hsp⟩, rfl⟩, ?_⟩
      rcases ha with rfl | rfl <;> simp only [slotLab] <;> omega
    · rintro ⟨hn4, q, ⟨s, ⟨hs8, hsp⟩, rfl⟩, hq⟩
      have hp8 := pairOf_lt (κ := κ) (G := G) (r := r) hs8
      by_cases hc : s / 2 = n
      · refine ⟨slotLab s, ⟨s, ⟨hs8, hsp⟩, Or.inl rfl⟩, ?_⟩
        simp only [slotLab]; omega
      · refine ⟨slotLab (pairOf κ G r s), ⟨s, ⟨hs8, hsp⟩, Or.inr rfl⟩, ?_⟩
        simp only [slotLab]; omega
  unfold allowedAbs at h
  rw [hps] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
    List.map_eq_nil_iff, List.length_map] at h
  unfold AllowedDonors
  rcases h with hnil | ⟨⟨hlen, hnd⟩, hlab⟩
  · left
    rw [donors_eq (κ := κ), ← hT, hnil]
    simp
  · right
    refine ⟨by rw [hcard]; exact hlen, ?_, by rw [hbu, hlabcard]; exact hlab⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, donors_eq (κ := κ), Finset.mem_image] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    rw [hits_dv hs, hits_dv ht] at hxy
    have hs' := mem_donorSlots.mp hs
    have ht' := mem_donorSlots.mp ht
    have hps8 := pairOf_lt (κ := κ) (G := G) (r := r) hs'.1
    have hpt8 := pairOf_lt (κ := κ) (G := G) (r := r) ht'.1
    have m1 : slotLab s ∈ hitsA κ G r t := by rw [← hxy]; simp [hitsA]
    have m2 : slotLab (pairOf κ G r s) ∈ hitsA κ G r t := by rw [← hxy]; simp [hitsA]
    have m3 : slotLab t ∈ hitsA κ G r s := by rw [hxy]; simp [hitsA]
    have m4 : slotLab (pairOf κ G r t) ∈ hitsA κ G r s := by rw [hxy]; simp [hitsA]
    simp only [hitsA, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, slotLab] at m1 m2 m3 m4
    have hg : g s = g t := by
      simp only [g, Prod.mk.injEq]
      constructor <;> omega
    have hsT : s ∈ Tl := by rw [← List.mem_toFinset, hT]; exact hs
    have htT : t ∈ Tl := by rw [← List.mem_toFinset, hT]; exact ht
    have hst : s = t := List.inj_on_of_nodup_map (nodupB_spec hnd) hsT htT hg
    rw [hst]

end OneRow

open OneRow in
/-- The one-row restriction in abstract form, for any slot order `κ`: the slot
pairing of every row passes `allowedAbs`. -/
theorem one_row_abs (κ : Vertex R → ℕ) (G : Graph R) (r : R)
    (hs : ∀ G' : Graph ↥(({r} : Finset R)ᶜ), Bound G') (hG : ¬ Bound G) :
    Cert.OneRow.allowedAbs (pairing κ G r) = true := by
  by_contra hA
  apply hG
  have hA' : Cert.OneRow.allowedAbs (pairing κ G r) = false := by simpa using hA
  have hleaf := leaf_pairing (κ := κ) (G := G) (r := r)
  simp only [Cert.OneRow.leaf, hA', Bool.false_or] at hleaf
  split at hleaf
  · exact bound_of_cert realizes hleaf hs
  · cases hleaf

open OneRow in
/-- **One-row donor restriction.** -/
theorem one_row_restriction (G : Graph R) (r : R)
    (hs : ∀ G' : Graph ↥(({r} : Finset R)ᶜ), Bound G') (hG : ¬ Bound G) :
    AllowedDonors G r :=
  allowed_of_abs (one_row_abs (fun _ => 0) G r hs hG)

/-- The sharp bound for every graph with exactly `n` rows. -/
def BoundAt (n : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (G : Graph R), Fintype.card R = n → Bound G

/-- **Shape of a smallest counterexample, as far as it is formalized.** If the
bound fails for some positive number of rows, a counterexample with the fewest
rows has at least four rows and every row satisfies the donor restriction. -/
theorem minimal_counterexample (h : ∃ n, 1 ≤ n ∧ ¬ BoundAt n) :
    ∃ (R : Type) (_ : Fintype R) (G : Graph R),
      4 ≤ Fintype.card R ∧ ¬ Bound G ∧
      (∀ m, 1 ≤ m → m < Fintype.card R → BoundAt m) ∧
      ∀ r, AllowedDonors G r := by
  have hspec := Nat.find_spec h
  have hmin : ∀ m, 1 ≤ m → m < Nat.find h → BoundAt m := fun m h1 hlt => by
    by_contra hb
    exact Nat.find_min h hlt ⟨h1, hb⟩
  generalize Nat.find h = n0 at hspec hmin
  obtain ⟨hn1, hn⟩ := hspec
  simp only [BoundAt, not_forall] at hn
  obtain ⟨R, inst, G, hcard, hG⟩ := hn
  refine ⟨R, inst, G, ?_, hG, ?_, ?_⟩
  · by_contra h4
    exact hG (bound_small G (by omega) (by omega))
  · intro m h1 hlt
    exact hmin m h1 (by omega)
  · intro r
    have h4 : 4 ≤ Fintype.card R := by
      by_contra h4
      exact hG (bound_small G (by omega) (by omega))
    refine one_row_restriction G r (fun G' => ?_) hG
    have hc : Fintype.card ↥(({r} : Finset R)ᶜ) = Fintype.card R - 1 := by
      rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton]
    exact hmin (Fintype.card R - 1) (by omega) (by omega) _ G' hc

end DegreeTwo
