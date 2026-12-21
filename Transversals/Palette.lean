module

public import Transversals.Obstruction
public import Transversals.Geometry

@[expose] public section

/-!
# From a stuck palette to many unmarked vertices

The certificate has at most twice the number of rows it involves,
minus the number of misses. Counting neighbours therefore leaves
at least d vertices uncovered per miss.
-/

namespace Transversals
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

theorem uncovered_misses (hG : Bounded G) {S : Finset (Fin n)} {D : State n d}
    {m : ℕ} (h : D.card + m ≤ 2 * S.card) :
    m * d ≤ (uncovered G S D).card := by
  have h1 := uncovered_card hG S D
  have h2 := Nat.mul_le_mul_left d h
  nlinarith only [h1,h2]

/-- The all-marked case proves the existence theorem, starting even
from an empty partial transversal. -/
theorem full_exists (hd : 1 ≤ d) (hG : Bounded G) (hF : Closed G F)
    (h : F.Nonempty) : (full F).Nonempty := by
  obtain ⟨X,hx⟩ := h
  obtain ⟨Y,hy,_,S,U,T,_,_,small,empty⟩ := obstruction hF hx univ
  rw [inter_univ] at small
  have h0 : uncovered G S (U ∪ T) = ∅ := by
    ext v
    exact iff_of_false (fun hv => disjoint_left.mp empty (mem_univ v) hv) (notMem_empty v)
  have hle := uncovered_misses hG small
  rw [h0,card_empty] at hle
  have hcard := state_card hF hy
  have h1 := Nat.mul_le_mul_left (n-Y.card) hd
  exact ⟨Y,mem_filter.mpr ⟨hy,by omega⟩⟩

theorem bad_certificate (hG : Bounded G) (hF : Closed G F)
    (hfull : ∀ Y ∈ F, Y.card = n) {X : State n d} (hx : X ∈ F)
    (j : ℕ) (P : State n d) (hbad : ¬Good F X j P) :
    ∃ (S : Finset (Fin n)) (U T : State n d),
      U ⊆ X ∧ T ⊆ P ∧ T.card ≤ 2*n ∧
      delta j * n * d ≤ ((uncovered G S (U ∪ T)).card : ℝ) ∧
      Disjoint P (uncovered G S (U ∪ T)) := by
  obtain ⟨Y,hy,hr,S,U,T,hu,ht,small,empty⟩ := obstruction hF hx P
  have h1 : S.card ≤ n := by simpa using card_le_univ S
  have h2 : T.card ≤ (U ∪ T).card := card_le_card subset_union_right
  refine ⟨S,U,T,hu,ht,by omega,?_,empty⟩
  have hmiss : delta j * n < ((Y \ P).card : ℝ) := by
    apply lt_of_not_ge
    exact fun hh => hbad ⟨Y,hy,hr,hh⟩
  have diff : (Y \ P).card = n - (Y ∩ P).card := by
    have hs := card_inter_add_card_sdiff Y P
    rw [hfull Y hy] at hs
    omega
  apply (mul_le_mul_of_nonneg_right hmiss.le (by positivity : (0:ℝ) ≤ d)).trans
  rw [diff]
  exact_mod_cast uncovered_misses hG small

end
end Transversals
