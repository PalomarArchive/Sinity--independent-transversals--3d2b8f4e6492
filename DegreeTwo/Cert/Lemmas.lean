module

public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import DegreeTwo.Cert.Defs

@[expose] public section

/-! # Facts about the checker in `DegreeTwo.Cert.Defs` -/

namespace DegreeTwo.Cert

theorem allBelow_spec {P : Nat → Bool} :
    ∀ {d m : Nat}, allBelow P d m = true → ∀ s < 2 ^ d, P (m + s) = true
  | 0, m, h, s, hs => by
      have : s = 0 := by simpa using hs
      subst this
      simpa [allBelow] using h
  | d+1, m, h, s, hs => by
      simp only [allBelow, Bool.and_eq_true] at h
      by_cases hsd : s < 2 ^ d
      · exact allBelow_spec h.1 s hsd
      · have hs' : s - 2 ^ d < 2 ^ d := by rw [pow_succ] at hs; omega
        have := allBelow_spec h.2 (s - 2 ^ d) hs'
        rwa [show m + 2 ^ d + (s - 2 ^ d) = m + s by omega] at this

theorem check_spec {B : Boundary} {mv : List WMove} {opts : List Nat}
    {mm : List (Nat × List Nat)} {W : Nat} (hc : check B mv opts mm W = true) :
    opts = mkOpts B ∧ mm = mkMoves mv ∧ W = (mv.map Prod.fst).sum ∧ 0 < W ∧
      wf B = true ∧ budgetOK B mv = true ∧
      ∀ S < 2 ^ B.D.length, okAt B.k W B.forb opts mm S = true := by
  simp only [check, pre, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  exact ⟨h1.symm, h2.symm, h3, h4, h5, h6, fun S hS => by simpa using allBelow_spec h7 S hS⟩

theorem bits_of_edgeMask {e : Nat × Nat} {S : Nat} (h : edgeMask e &&& S = edgeMask e) :
    S.testBit e.1 = true ∧ S.testBit e.2 = true := by
  have h1 := congrArg (fun n => Nat.testBit n e.1) h
  have h2 := congrArg (fun n => Nat.testBit n e.2) h
  simp [edgeMask, Nat.testBit_two_pow] at h1 h2
  exact ⟨h1, h2⟩

theorem blockMask_succ (t : List Nat) :
    ∀ (ds : List (List Nat)) (i : Nat), blockMask t ds (i + 1) = 2 * blockMask t ds i
  | [], _ => rfl
  | d :: ds, i => by
      have ih := blockMask_succ t ds (i + 1)
      simp only [blockMask, ih]
      split_ifs <;> ring

theorem testBit_blockMask (t : List Nat) :
    ∀ (ds : List (List Nat)) (j : Nat),
      (blockMask t ds 0).testBit j = (ds.getD j []).any t.contains
  | [], j => by simp [blockMask]
  | d :: ds, j => by
      have e : blockMask t (d :: ds) 0 =
          (if d.any t.contains then 1 else 0) + 2 * blockMask t ds 0 := by
        show (if d.any t.contains then 2 ^ 0 else 0) + blockMask t ds (0 + 1) = _
        rw [blockMask_succ]
      rw [e]
      cases j with
      | zero =>
        rw [Nat.testBit_zero]
        cases hc : d.any t.contains <;> simp [hc]
      | succ j =>
        rw [Nat.testBit_succ, show ((if d.any t.contains then 1 else 0) +
            2 * blockMask t ds 0) / 2 = blockMask t ds 0 by split_ifs <;> omega,
          testBit_blockMask t ds j]
        simp

/-- An explicit completion: label `c j` in deleted row `j`. -/
def gen (c : Nat → Fin 4) : Nat → List Nat
  | 0 => []
  | k+1 => (4 * k + (c k : Nat)) :: gen c k

theorem gen_congr {c c' : Nat → Fin 4} :
    ∀ {k : Nat}, (∀ j < k, c j = c' j) → gen c k = gen c' k
  | 0, _ => rfl
  | k+1, h => by
      simp only [gen]
      rw [h k (Nat.lt_succ_self k), gen_congr fun j hj => h j (by omega)]

theorem mem_gen_of_lt (c : Nat → Fin 4) :
    ∀ {k j : Nat}, j < k → 4 * j + (c j : Nat) ∈ gen c k
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k+1, j, hj => by
      simp only [gen, List.mem_cons]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact Or.inr (mem_gen_of_lt c h)
      · subst h; exact Or.inl rfl

theorem mem_completions : ∀ {k : Nat} {t : List Nat}, t ∈ completions k →
    ∃ c : Nat → Fin 4, t = gen c k
  | 0, t, ht => ⟨fun _ => 0, by simpa [completions, gen] using ht⟩
  | k+1, t, ht => by
      simp only [completions, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      obtain ⟨t0, h0, ht⟩ := ht
      obtain ⟨c, rfl⟩ := mem_completions h0
      have key : ∀ d (hd : d < 4), ∃ c' : Nat → Fin 4, (4 * k + d) :: gen c k = gen c' (k+1) := by
        intro d hd
        refine ⟨fun j => if j = k then ⟨d, hd⟩ else c j, ?_⟩
        simp only [gen]
        congr 1
        exact gen_congr fun j hj => by simp [Nat.ne_of_lt hj]
      rcases ht with rfl | rfl | rfl | rfl
      · obtain ⟨c', h'⟩ := key 0 (by decide)
        exact ⟨c', by simpa using h'⟩
      · exact key 1 (by decide)
      · exact key 2 (by decide)
      · exact key 3 (by decide)

theorem nodup_completions : ∀ k, (completions k).Nodup
  | 0 => by simp [completions]
  | k+1 => by
      rw [completions, List.nodup_flatMap]
      refine ⟨fun t _ => ?_, (nodup_completions k).imp fun {a b} hab => ?_⟩
      · simp
      · intro x hx1 hx2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        apply hab
        rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h | h <;>
          exact congrArg List.tail h

theorem survW_mkMoves (S : Nat) : ∀ l : List WMove,
    survW (mkMoves l) S =
      (l.map fun m => if alive S (m.1, m.2.map edgeMask) then m.1 else 0).sum
  | [] => rfl
  | m :: l => by
      have ih := survW_mkMoves S l
      simp only [survW, mkMoves] at ih ⊢
      rw [List.map_cons, List.filter_cons]
      split <;> simp_all

theorem sum_get_fst (l : List WMove) :
    ∑ i : Fin l.length, (l.get i).1 = (l.map Prod.fst).sum := by
  simp

end DegreeTwo.Cert
