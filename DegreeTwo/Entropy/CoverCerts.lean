module

public import DegreeTwo.Entropy.CoverInduct
public import DegreeTwo.Entropy.CleanDefs

@[expose] public section

/-!
# From the check modules to `KernelCerts`

The lists of stars are split into parts, with one check for each part. The predicates below say what
the checks give for a list; they pass to a concatenation of lists.
-/

namespace DegreeTwo.Entropy

theorem outerBits_spec : ∀ u < 12, ∀ w < 16, 12 ≤ w → tb outerBits (16 * u + w) = true := by decide

theorem clean_of {G : ℕ} (h : cleanOK G = true) : Clean G := by
  unfold cleanOK at h
  rw [Bool.and_eq_true] at h
  have h1 : G < 2 ^ 192 := lt_of_blt h.1
  have h2 := Nat.eq_of_beq_eq_true h.2
  intro u hu w hw huw
  rw [tb_nb hw]
  by_cases hu' : u < 12
  · have h3 : tb (Nat.land G outerBits) (16 * u + w) = false := by rw [h2, tb_zero]
    rw [tb_land, outerBits_spec u hu' w hw (by omega), Bool.and_true] at h3
    exact h3
  · exact tb_of_ge h1 (by omega)

theorem clean_all {l : List ℕ} (h : l.all cleanOK = true) : ∀ G ∈ l, Clean G := fun G hG =>
  clean_of (List.all_eq_true.mp h G hG)

/-- A property of all entries of a table of lists holds for the list looked up. -/
theorem lookup_all {p : ℕ → Prop} {k : ℕ} : ∀ {t : List (ℕ × List ℕ)}, (∀ q ∈ t, ∀ G ∈ q.2, p G) →
    ∀ G ∈ (t.lookup k).getD [], p G
  | [], _, _, hG => nomatch hG
  | (j, l) :: t, h, G, hG => by
    rw [List.lookup_cons] at hG
    cases hk : k == j with
    | true => rw [hk] at hG; exact h (j, l) (List.mem_cons_self ..) G hG
    | false => rw [hk] at hG; exact lookup_all (fun q hq => h q (List.mem_cons_of_mem _ hq)) G hG

/-- Every admissible extension of a star of `src` by the label `v` is listed in `tgt`. -/
def StepAll (tgt : List ℕ) (a b c v Q : ℕ) (src : List ℕ) : Prop :=
  ∀ G ∈ src, ∀ N ∈ nsets Q, admissible (mk3 a b c (join G v N)) = true →
    ∃ p q r, p < 24 ∧ q < 24 ∧ r < 24 ∧
      ∃ G' ∈ tgt, sameBy (relab p q r) (mk3 a b c (join G v N)) (mk3 a b c G') = true

/-- Every admissible extension of a star of `src` by a root `v` is listed in `tgt`. -/
def RootStepAll (tgt : List ℕ) (a b c v Q : ℕ) (src : List ℕ) : Prop :=
  ∀ G ∈ src, ∀ N ∈ nsets Q, oneEach N = true → admissible (mk3 a b c (join G v N)) = true →
    ∃ (sw : Bool) (p q r : ℕ), p < 24 ∧ q < 24 ∧ r < 24 ∧ perm4 p (a - 1) = a - 1 ∧
      ∃ G' ∈ tgt, sameBy (relabSwap sw p q r) (mk3 a b c (join G v N)) (mk3 a b c G') = true

theorem StepAll.append {tgt : List ℕ} {a b c v Q : ℕ} {l l' : List ℕ} (h : StepAll tgt a b c v Q l)
    (h' : StepAll tgt a b c v Q l') :
    StepAll tgt a b c v Q (l ++ l') := fun G hG => (List.mem_append.mp hG).elim (h G) (h' G)

theorem RootStepAll.append {tgt : List ℕ} {a b c v Q : ℕ} {l l' : List ℕ}
    (h : RootStepAll tgt a b c v Q l)
    (h' : RootStepAll tgt a b c v Q l') : RootStepAll tgt a b c v Q (l ++ l') := fun G hG =>
      (List.mem_append.mp hG).elim (h G) (h' G)

theorem all_append {p : ℕ → Bool} {l l' : List ℕ} (h : l.all p = true) (h' : l'.all p = true) :
    (l ++ l').all p = true := by
  rw [List.all_append, h, h']; rfl

/-- An entry of the atom table is zero or a lower bound. -/
def AtomFine (q : ℕ) (v : ℤ) : Prop := v = 0 ∨ atomOK q v = true

theorem AtomFine.cond {q : ℕ} {b : Bool} {v w : ℤ} (h : AtomFine q v) (h' : AtomFine q w) :
    AtomFine q (cond b v w) := by
  cases b
  · exact h'
  · exact h

end DegreeTwo.Entropy
