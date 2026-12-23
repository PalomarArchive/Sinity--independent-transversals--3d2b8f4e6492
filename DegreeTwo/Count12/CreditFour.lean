module

public import DegreeTwo.Count12.Class

@[expose] public section

/-!
# The fourth credit (`qpfull/bivar/twelve/README.md`, "A fourth credit from available incidences")

Pure graph theory. `Tg` is a set of targets in rows outside `V` and different from `A`; `X` runs
over a class. The hits on the targets come from the fixed labels (`fixedHits`, the same for all
members) and from the chosen labels of the rows of `V`. Summed over the class, the hits from the
chosen label of `C`, each counted with the number of possible choices of `C`, are the conflicts
between the targets and all possible choices of `C` (`class_swap`); these conflicts and the fixed
hits use different incidences of the targets outside `A`, of which there are at most
`cap`. -/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The hits on the targets split into the fixed hits and the hits from the chosen labels of the
rows of `V`. -/
theorem hitT_split {X0 X : PT R} {A : R} {V : Finset R} (_hV : VOK G X0 A V)
    (hX : X ∈ cls G X0 A V) (Tg : Finset (Vertex R)) :
    hitT G X Tg = fixedHits G X0 V Tg +
      ∑ C ∈ V, (Tg.filter fun t => G.adj t (C, cur X C)).card := by
  have hocc : ∀ C ∈ V, X C = some (cur X C) := by
    intro C hC
    obtain ⟨y, hy, -⟩ := (mem_cls.mp hX).2.2 C hC
    rw [cur_spec hy]
    exact hy
  have hin : ∀ t : Vertex R, ((hitters G X t.1 t.2).filter fun v => v.1 ∈ V) =
      (V.filter fun C => G.adj t (C, cur X C)).image (fun C => (C, cur X C)) := by
    intro t
    ext v
    constructor
    · intro hv
      rw [Finset.mem_filter] at hv
      have he := hitters_V hX t hv.1 hv.2
      have hadj : G.adj t v := by
        have h1 := hv.1
        simp only [hitters, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.eta] at h1
        exact h1.2
      rw [he] at hadj
      rw [Finset.mem_image]
      exact ⟨v.1, Finset.mem_filter.mpr ⟨hv.2, hadj⟩, he.symm⟩
    · intro hv
      rw [Finset.mem_image] at hv
      obtain ⟨C, hC, rfl⟩ := hv
      rw [Finset.mem_filter] at hC
      rw [Finset.mem_filter]
      refine ⟨?_, hC.1⟩
      simp only [hitters, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.eta]
      exact ⟨hocc C hC.1, hC.2⟩
  have hcard : ∀ t : Vertex R, (hitters G X t.1 t.2).card =
      ((hitters G X0 t.1 t.2).filter fun v => v.1 ∉ V).card +
        ∑ C ∈ V, if G.adj t (C, cur X C) then 1 else 0 := by
    intro t
    have h2 : ((hitters G X t.1 t.2).filter fun v => v.1 ∈ V).card =
        ∑ C ∈ V, if G.adj t (C, cur X C) then 1 else 0 := by
      rw [hin t, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_filter]
    rw [← hitters_fixed hX t, ← h2, add_comm]
    exact (Finset.card_filter_add_card_filter_not _).symm
  unfold hitT fixedHits
  rw [Finset.sum_congr rfl (fun t _ => hcard t), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  rw [Finset.card_filter]

/-- The fixed hits and the conflicts with the possible choices of the rows of `V` use different
incidences of the targets outside `A`. -/
theorem cap_bound {X0 X : PT R} {A : R} {V : Finset R} (hX0A : X0 A = none) (hV : VOK G X0 A V)
    (_hX : X ∈ cls G X0 A V) (Tg : Finset (Vertex R)) (_hT : ∀ t ∈ Tg, t.1 ∉ V) :
    fixedHits G X0 V Tg +
        ∑ C ∈ V, ∑ y ∈ alt G A X C, (Tg.filter fun t => G.adj t (C, y)).card ≤
      ∑ t ∈ Tg, (Finset.univ.filter fun v : Vertex R => G.adj t v ∧ v.1 ≠ A).card := by
  have hpt : ∀ t ∈ Tg, ((hitters G X0 t.1 t.2).filter fun v => v.1 ∉ V).card +
      ∑ C ∈ V, ((alt G A X C).filter fun y => G.adj t (C, y)).card ≤
      (Finset.univ.filter fun v : Vertex R => G.adj t v ∧ v.1 ≠ A).card := by
    intro t _
    have h2 : (V.biUnion fun C => ((alt G A X C).filter fun y => G.adj t (C, y)).image
        (fun y => (C, y))).card =
        ∑ C ∈ V, ((alt G A X C).filter fun y => G.adj t (C, y)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun C _ => ?_)
        exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
      · intro C _ D _ hCD
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv hv'
        rw [Finset.mem_image] at hv hv'
        obtain ⟨y, -, rfl⟩ := hv
        obtain ⟨y', -, h⟩ := hv'
        exact hCD (congrArg Prod.fst h).symm
    have hdisj : Disjoint ((hitters G X0 t.1 t.2).filter fun v => v.1 ∉ V)
        (V.biUnion fun C => ((alt G A X C).filter fun y => G.adj t (C, y)).image
          (fun y => (C, y))) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_biUnion] at hv2
      obtain ⟨C, hC, hv2⟩ := hv2
      rw [Finset.mem_image] at hv2
      obtain ⟨y, -, rfl⟩ := hv2
      exact (Finset.mem_filter.mp hv1).2 hC
    rw [← h2, ← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card (fun v hv => ?_)
    rw [Finset.mem_union] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with hv | hv
    · simp only [Finset.mem_filter, hitters, Finset.mem_univ, true_and, Prod.mk.eta] at hv
      obtain ⟨⟨hx, hadj⟩, -⟩ := hv
      refine ⟨hadj, fun hA => ?_⟩
      rw [hA, hX0A] at hx
      simp at hx
    · rw [Finset.mem_biUnion] at hv
      obtain ⟨C, hC, hv⟩ := hv
      rw [Finset.mem_image] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨(Finset.mem_filter.mp hy).2, (hV C hC).1⟩
  have hswap : ∑ C ∈ V, ∑ y ∈ alt G A X C, (Tg.filter fun t => G.adj t (C, y)).card =
      ∑ t ∈ Tg, ∑ C ∈ V, ((alt G A X C).filter fun y => G.adj t (C, y)).card := by
    calc ∑ C ∈ V, ∑ y ∈ alt G A X C, (Tg.filter fun t => G.adj t (C, y)).card
        = ∑ C ∈ V, ∑ t ∈ Tg, ((alt G A X C).filter fun y => G.adj t (C, y)).card := by
          refine Finset.sum_congr rfl (fun C _ => ?_)
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold fixedHits
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hpt

/-- **Family IV** in abstract form, with `p = λ + 1 ≥ 1`. -/
theorem credit_abs_four {X0 : PT R} {A : R} {V : Finset R} (_hX0 : PLegal G X0)
    (hX0A : X0 A = none) (hV : VOK G X0 A V) (Tg : Finset (Vertex R)) (hT : ∀ t ∈ Tg, t.1 ∉ V)
    (p : ℕ) (hp : 1 ≤ p) (Rb : ℤ) (hR : (fixedHits G X0 V Tg : ℤ) ≤ Rb) (cap : ℤ)
    (hcap : ((∑ t ∈ Tg, (Finset.univ.filter fun v : Vertex R => G.adj t v ∧ v.1 ≠ A).card : ℕ) : ℤ)
      ≤ cap) :
    0 ≤ ∑ X ∈ cls G X0 A V, (((p : ℤ) - 1) * Rb + cap - p * (hitT G X Tg : ℤ) +
      ∑ C ∈ V, 2 * pos ((p : ℤ) - ((alt G A X C).card : ℤ))) := by
  have hm2 : ∀ C y, (Tg.filter fun t => G.adj t (C, y)).card ≤ 2 := by
    intro C y
    refine le_trans (Finset.card_le_card ?_) (OneRow.card_adj_le G (C, y))
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact G.symm ht.2
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hpt : ∀ X ∈ cls G X0 A V,
      (cap - (fixedHits G X0 V Tg : ℤ) - ∑ C ∈ V, ((alt G A X C).card : ℤ) *
        ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ)) ≤
      ((p : ℤ) - 1) * Rb + cap - p * (hitT G X Tg : ℤ) +
        ∑ C ∈ V, 2 * pos ((p : ℤ) - ((alt G A X C).card : ℤ)) := by
    intro X hX
    rw [hitT_split hV hX Tg]
    push_cast
    have e1 : (p : ℤ) * ∑ C ∈ V, ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) =
        ∑ C ∈ V, ((p : ℤ) - (alt G A X C).card) *
          ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) +
        ∑ C ∈ V, ((alt G A X C).card : ℤ) *
          ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun C _ => by ring)
    have e2 : ∑ C ∈ V, ((p : ℤ) - (alt G A X C).card) *
          ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) ≤
        ∑ C ∈ V, 2 * pos ((p : ℤ) - ((alt G A X C).card : ℤ)) := by
      refine Finset.sum_le_sum (fun C _ => ?_)
      have h0 : (0 : ℤ) ≤ ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) := by
        positivity
      have h2 : ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) ≤ 2 := by
        exact_mod_cast hm2 C (cur X C)
      unfold pos
      split_ifs with h
      · nlinarith
      · push Not at h
        nlinarith
    have e3 : ((p : ℤ) - 1) * (fixedHits G X0 V Tg : ℤ) ≤ ((p : ℤ) - 1) * Rb :=
      mul_le_mul_of_nonneg_left hR (by linarith)
    linarith
  have hsw : ∀ C ∈ V, ∑ X ∈ cls G X0 A V, ((alt G A X C).card : ℤ) *
        ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) =
      ∑ X ∈ cls G X0 A V, ∑ y ∈ alt G A X C, ((Tg.filter fun t => G.adj t (C, y)).card : ℤ) := by
    intro C hC
    rw [class_swap hC (fun _ y => ((Tg.filter fun t => G.adj t (C, y)).card : ℤ))]
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hcb : ∀ X ∈ cls G X0 A V, (fixedHits G X0 V Tg : ℤ) +
      ∑ C ∈ V, ∑ y ∈ alt G A X C, ((Tg.filter fun t => G.adj t (C, y)).card : ℤ) ≤ cap := by
    intro X hX
    have h := cap_bound hX0A hV hX Tg hT
    have h' : (((fixedHits G X0 V Tg + ∑ C ∈ V, ∑ y ∈ alt G A X C,
        (Tg.filter fun t => G.adj t (C, y)).card : ℕ)) : ℤ) ≤
        ((∑ t ∈ Tg, (Finset.univ.filter fun v : Vertex R => G.adj t v ∧ v.1 ≠ A).card : ℕ) : ℤ) :=
      Nat.cast_le.mpr h
    push_cast at h' hcap
    linarith
  have hsum : ∑ X ∈ cls G X0 A V, ∑ C ∈ V, ((alt G A X C).card : ℤ) *
        ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) =
      ∑ X ∈ cls G X0 A V, ∑ C ∈ V, ∑ y ∈ alt G A X C,
        ((Tg.filter fun t => G.adj t (C, y)).card : ℤ) := by
    calc ∑ X ∈ cls G X0 A V, ∑ C ∈ V, ((alt G A X C).card : ℤ) *
          ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ)
        = ∑ C ∈ V, ∑ X ∈ cls G X0 A V, ((alt G A X C).card : ℤ) *
          ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ) := Finset.sum_comm
      _ = ∑ C ∈ V, ∑ X ∈ cls G X0 A V, ∑ y ∈ alt G A X C,
          ((Tg.filter fun t => G.adj t (C, y)).card : ℤ) := Finset.sum_congr rfl hsw
      _ = _ := Finset.sum_comm
  have hA : 0 ≤ ∑ X ∈ cls G X0 A V, (cap - ((fixedHits G X0 V Tg : ℤ) +
      ∑ C ∈ V, ∑ y ∈ alt G A X C, ((Tg.filter fun t => G.adj t (C, y)).card : ℤ))) :=
    Finset.sum_nonneg (fun X hX => by linarith [hcb X hX])
  have hB := Finset.sum_le_sum hpt
  have hC : ∑ X ∈ cls G X0 A V, (cap - (fixedHits G X0 V Tg : ℤ) - ∑ C ∈ V,
        ((alt G A X C).card : ℤ) * ((Tg.filter fun t => G.adj t (C, cur X C)).card : ℤ)) =
      ∑ X ∈ cls G X0 A V, (cap - ((fixedHits G X0 V Tg : ℤ) +
        ∑ C ∈ V, ∑ y ∈ alt G A X C, ((Tg.filter fun t => G.adj t (C, y)).card : ℤ))) := by
    rw [Finset.sum_sub_distrib, hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun X _ => by ring)
  linarith

end DegreeTwo.Count12
