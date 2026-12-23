module

public import DegreeTwo.Count12.Struct

@[expose] public section

/-!
# Classes of assignments (`qpfull/bivar/twelve/README.md`, "Fixing a mask")

A class is given by a legal partial transversal `X0`, a row `A` and a set `V` of occupied rows
whose chosen labels do not hit `A`: its members agree with `X0` outside `V` and choose in every
row of `V` a label that does not hit `A`. This file is pure graph theory (no layout).

* `mem_cls`, `self_mem_cls`, `cls_eq`: basic facts;
* `hitters_fixed`, `hitters_A`: what is constant on a class;
* `class_swap`: the double count "change the choice in one row of `V`";
* `class_sum`: a sum over all legal partial transversals vacant at `A`, with a nonnegative weight
  that is constant on classes, is nonnegative if every class sum is.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- The hypotheses on `V` under which `X0` lies in its own class. -/
def VOK (G : Graph R) (X0 : PT R) (A : R) (V : Finset R) : Prop :=
  ∀ C ∈ V, C ≠ A ∧ ∃ y, X0 C = some y ∧ ∀ a, ¬ G.adj (A, a) (C, y)

theorem mem_cls {X0 X : PT R} {A : R} {V : Finset R} :
    X ∈ cls G X0 A V ↔ PLegal G X ∧ (∀ r, r ∉ V → X r = X0 r) ∧
      ∀ r ∈ V, ∃ y, X r = some y ∧ ∀ a, ¬ G.adj (A, a) (r, y) := by
  rw [cls, Finset.mem_filter, mem_legalPT]

theorem self_mem_cls {X0 : PT R} {A : R} {V : Finset R} (hX0 : PLegal G X0)
    (hV : VOK G X0 A V) : X0 ∈ cls G X0 A V := by
  rw [mem_cls]
  refine ⟨hX0, fun r _ => rfl, fun r hr => ?_⟩
  obtain ⟨-, y, hy, hna⟩ := hV r hr
  exact ⟨y, hy, hna⟩

/-- A class is the class of each of its members. -/
theorem cls_eq {X0 X : PT R} {A : R} {V : Finset R} (hX : X ∈ cls G X0 A V) :
    cls G X A V = cls G X0 A V := by
  rw [mem_cls] at hX
  ext Y
  rw [mem_cls, mem_cls]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun r hr => (h2 r hr).trans (hX.2.1 r hr), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun r hr => (h2 r hr).trans (hX.2.1 r hr).symm, h3⟩

omit [Fintype R] in
/-- In an occupied row the chosen label is `cur`. -/
theorem cur_spec {X : PT R} {C : R} {y : Label} (h : X C = some y) : cur X C = y := by
  simp [cur, h]

/-- The chosen neighbours outside `V` of any vertex are the same for all members. -/
theorem hitters_fixed {X0 X : PT R} {A : R} {V : Finset R} (hX : X ∈ cls G X0 A V) (t : Vertex R) :
    (hitters G X t.1 t.2).filter (fun v => v.1 ∉ V) =
      (hitters G X0 t.1 t.2).filter (fun v => v.1 ∉ V) := by
  rw [mem_cls] at hX
  ext v
  simp only [hitters, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨(hX.2.1 _ h3) ▸ h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨(hX.2.1 _ h3).symm ▸ h1, h2⟩, h3⟩

/-- The chosen neighbours of the labels of `A` are the same for all members. -/
theorem hitters_A {X0 X : PT R} {A : R} {V : Finset R} (hV : VOK G X0 A V)
    (hX : X ∈ cls G X0 A V) (a : Label) :
    hitters G X A a = hitters G X0 A a := by
  rw [mem_cls] at hX
  ext v
  simp only [hitters, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v.1 ∈ V
  · obtain ⟨y, hy, hna⟩ := hX.2.2 _ hv
    obtain ⟨-, y0, hy0, hna0⟩ := hV _ hv
    constructor
    · rintro ⟨h1, h2⟩
      rw [hy, Option.some_inj] at h1
      exact absurd (h1 ▸ h2 : G.adj (A, a) (v.1, y)) (hna a)
    · rintro ⟨h1, h2⟩
      rw [hy0, Option.some_inj] at h1
      exact absurd (h1 ▸ h2 : G.adj (A, a) (v.1, y0)) (hna0 a)
  · rw [hX.2.1 _ hv]

/-- A chosen neighbour of `t` in a row of `V` is the chosen label of that row. -/
theorem hitters_V {X0 X : PT R} {A : R} {V : Finset R} (_hX : X ∈ cls G X0 A V) (t : Vertex R)
    {v : Vertex R} (hv : v ∈ hitters G X t.1 t.2) (_hvV : v.1 ∈ V) : v = (v.1, cur X v.1) := by
  rw [hitters, Finset.mem_filter] at hv
  rw [cur_spec hv.2.1]

/-- The chosen label of a row of `V` is one of its possible choices. -/
theorem cur_mem_alt {X0 X : PT R} {A : R} {V : Finset R} (hX : X ∈ cls G X0 A V) {C : R}
    (hC : C ∈ V) : cur X C ∈ alt G A X C := by
  rw [mem_cls] at hX
  obtain ⟨y, hy, hna⟩ := hX.2.2 C hC
  rw [cur_spec hy, alt, Finset.mem_filter, mem_freeAt]
  exact ⟨fun j b hj => hX.1 C j y b hy hj, hna⟩

/-- Changing the choice in a row of `V` to another possible choice stays in the class. -/
theorem ext_mem_cls {X0 X : PT R} {A : R} {V : Finset R} (hX : X ∈ cls G X0 A V) {C : R}
    (hC : C ∈ V) {y : Label} (hy : y ∈ alt G A X C) : ext X C y ∈ cls G X0 A V := by
  rw [mem_cls] at hX ⊢
  rw [alt, Finset.mem_filter, mem_freeAt] at hy
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_⟩
  · intro i j a b hi hj hadj
    by_cases hiC : i = C
    · subst hiC
      rw [ext_same, Option.some_inj] at hi
      subst hi
      have hjC : j ≠ i := fun e => G.cross hadj e.symm
      rw [ext_ne X _ hjC] at hj
      exact hy.1 j b hj hadj
    · rw [ext_ne X _ hiC] at hi
      by_cases hjC : j = C
      · subst hjC
        rw [ext_same, Option.some_inj] at hj
        subst hj
        exact hy.1 i a hi (G.symm hadj)
      · rw [ext_ne X _ hjC] at hj
        exact hX.1 i j a b hi hj hadj
  · have hrC : r ≠ C := fun e => hr (e ▸ hC)
    rw [ext_ne X y hrC]
    exact hX.2.1 r hr
  · by_cases hrC : r = C
    · subst hrC
      exact ⟨y, ext_same X r y, hy.2⟩
    · rw [ext_ne X y hrC]
      exact hX.2.2 r hr

/-- The possible choices in a row do not depend on its own choice. -/
theorem alt_ext_self (A : R) (X : PT R) (C : R) (y : Label) :
    alt G A (ext X C y) C = alt G A X C := by
  rw [alt, alt, freeAt_ext_self]

/-- **Changing one choice.** Summing over the members `X` of a class and the possible choices `y`
in a row `C` of `V` is the same as summing over the members `ext X C y` together with the old
choice `cur X C`: the map `(X, y) ↦ (ext X C y, cur X C)` is an involution. -/
theorem class_swap {X0 : PT R} {A : R} {V : Finset R} {C : R} (hC : C ∈ V) (Φ : PT R → Label → ℤ) :
    ∑ X ∈ cls G X0 A V, ∑ y ∈ alt G A X C, Φ X y =
      ∑ X ∈ cls G X0 A V, ∑ y ∈ alt G A X C, Φ (ext X C y) (cur X C) := by
  have hinv : ∀ X ∈ cls G X0 A V, ∀ y : Label,
      ext (ext X C y) C (cur X C) = X ∧ cur (ext X C y) C = y := by
    intro X hX y
    have hXC : X C = some (cur X C) := by
      rw [mem_cls] at hX
      obtain ⟨y', hy', -⟩ := hX.2.2 C hC
      rw [hy', cur_spec hy']
    refine ⟨?_, ?_⟩
    · funext r
      by_cases hr : r = C
      · subst hr
        rw [ext_same, hXC]
      · rw [ext_ne _ _ hr, ext_ne _ _ hr]
    · rw [cur, ext_same]
      rfl
  have hmem : ∀ p ∈ (cls G X0 A V).sigma (fun X => alt G A X C),
      (⟨ext p.1 C p.2, cur p.1 C⟩ : (_ : PT R) × Label) ∈
        (cls G X0 A V).sigma (fun X => alt G A X C) := by
    rintro ⟨X, y⟩ hp
    rw [Finset.mem_sigma] at hp ⊢
    exact ⟨ext_mem_cls hp.1 hC hp.2, by rw [alt_ext_self]; exact cur_mem_alt hp.1 hC⟩
  have hinv' : ∀ p ∈ (cls G X0 A V).sigma (fun X => alt G A X C),
      (⟨ext (ext p.1 C p.2) C (cur p.1 C), cur (ext p.1 C p.2) C⟩ : (_ : PT R) × Label) = p := by
    rintro ⟨X, y⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨h1, h2⟩ := hinv X hp.1 y
    simp only [h1, h2]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨ext p.1 C p.2, cur p.1 C⟩)
    (fun p => ⟨ext p.1 C p.2, cur p.1 C⟩)
    hmem hmem hinv' hinv' ?_
  intro p hp
  rw [Finset.mem_sigma] at hp
  obtain ⟨h1, h2⟩ := hinv p.1 hp.1 p.2
  dsimp only
  rw [h1, h2]

/-- **Summing by classes.** Let `V X` be a set of rows attached to every legal partial
transversal `X` vacant at `A`, constant on the class of `X`. If the weight `w` is nonnegative and
constant on classes and every class sum of `f` is nonnegative, then `∑ w · f ≥ 0`. -/
theorem class_sum (G : Graph R) (A : R) (V : PT R → Finset R)
    (hV : ∀ X, PLegal G X → X A = none → VOK G X A (V X))
    (hVc : ∀ X0 X, PLegal G X0 → X0 A = none → X ∈ cls G X0 A (V X0) → V X = V X0)
    (w f : PT R → ℤ) (hw0 : ∀ X, PLegal G X → X A = none → 0 ≤ w X)
    (hwc : ∀ X0 X, PLegal G X0 → X0 A = none → X ∈ cls G X0 A (V X0) → w X = w X0)
    (hf : ∀ X0, PLegal G X0 → X0 A = none → 0 ≤ ∑ X ∈ cls G X0 A (V X0), f X) :
    0 ≤ ∑ X ∈ (legalPT G).filter (fun X => X A = none), w X * f X := by
  set S := (legalPT G).filter (fun X => X A = none) with hS
  let κ : PT R → Finset (PT R) := fun X => cls G X A (V X)
  have hSmem : ∀ X, X ∈ S ↔ PLegal G X ∧ X A = none := by
    intro X
    rw [hS, Finset.mem_filter, mem_legalPT]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image κ) (g := κ)
    (fun X hX => Finset.mem_image_of_mem κ hX)]
  apply Finset.sum_nonneg
  intro j hj
  obtain ⟨X0, hX0, rfl⟩ := Finset.mem_image.mp hj
  rw [hSmem] at hX0
  have hfib : S.filter (fun X => κ X = κ X0) = κ X0 := by
    ext X
    rw [Finset.mem_filter, hSmem]
    constructor
    · rintro ⟨⟨hXl, hXA⟩, hκ⟩
      have : X ∈ κ X := self_mem_cls hXl (hV X hXl hXA)
      rw [hκ] at this
      exact this
    · intro hX
      have hX' := hX
      simp only [κ] at hX'
      have hm := mem_cls.mp hX'
      have hAV : A ∉ V X0 := fun h => (hV X0 hX0.1 hX0.2 A h).1 rfl
      refine ⟨⟨hm.1, by rw [hm.2.1 A hAV]; exact hX0.2⟩, ?_⟩
      simp only [κ]
      rw [hVc X0 X hX0.1 hX0.2 hX', cls_eq hX']
  rw [hfib]
  have : ∑ X ∈ κ X0, w X * f X = ∑ X ∈ κ X0, w X0 * f X := by
    apply Finset.sum_congr rfl
    intro X hX
    rw [hwc X0 X hX0.1 hX0.2 hX]
  rw [this, ← Finset.mul_sum]
  exact mul_nonneg (hw0 X0 hX0.1 hX0.2) (hf X0 hX0.1 hX0.2)

end DegreeTwo.Count12
