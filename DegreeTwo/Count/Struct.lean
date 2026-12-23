module

public import DegreeTwo.Reductions
public import DegreeTwo.Count.Defs

@[expose] public section

/-!
# Counting after the reductions: the objects (Section 2 of the paper, 4 to 12 rows)

Definitions only; see `graph-qpfull.md`.

* `PT R`: a partial transversal (the rows it chooses in are part of it), `PLegal`, `psize`,
  `freeAt` (the legal extensions at a row), `ext`.
* `RowFrame`: a numbering of the outside neighbours of a row by the slots of a type code.
* `BlockData`, `BlockData.OK`: a block of one, two or three rows realizing one of the block
  descriptions `descs` of `Defs.lean`.
* `Layout`: frames for all rows, the partition into blocks, and the shape of every link between
  rows of different blocks. Everything the counting argument uses about the graph is in a
  `Layout`; `Restricted.layout` (in `Assemble.lean`) builds one from the structural restrictions.
* `bmask`, `rmask`: the mask of a row under a partial transversal; `pay`, `Hrow`: the directed
  payments and the score of a vacant row.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count

variable {R : Type} [Fintype R]

/-! ## Partial transversals -/

/-- A partial transversal: a label in some of the rows. -/
abbrev PT (R : Type) := R → Option Label

/-- No two chosen labels are adjacent. -/
def PLegal (G : Graph R) (X : PT R) : Prop :=
  ∀ i j a b, X i = some a → X j = some b → ¬ G.adj (i, a) (j, b)

/-- The independent partial transversals. -/
def legalPT (G : Graph R) : Finset (PT R) := Finset.univ.filter (PLegal G)

/-- The number of rows with a chosen label. -/
def psize (X : PT R) : ℕ := (Finset.univ.filter fun i => X i ≠ none).card

/-- The vacant rows. -/
def vacant (X : PT R) : Finset R := Finset.univ.filter fun i => X i = none

/-- The labels of row `i` adjacent to no chosen label: the legal extensions at `i`. -/
def freeAt (G : Graph R) (X : PT R) (i : R) : Finset Label :=
  Finset.univ.filter fun a => ∀ j b, X j = some b → ¬ G.adj (i, a) (j, b)

/-- Choose `a` in row `i`. -/
def ext (X : PT R) (i : R) (a : Label) : PT R := Function.update X i (some a)

/-! ## Frames of rows and blocks -/

/-- The slots of row `r`, of type code `q`: local label `l < 4` is the label `loc l`, and slot
`s < nslots q` holds the outside label `occ s` (or nothing: a dummy slot). A label `y` is
adjacent to `(r, loc l)` exactly when it sits in a slot meeting `l`. -/
structure RowFrame (G : Graph R) (r : R) (q : ℕ) (loc : ℕ → Label) (occ : ℕ → Option (Vertex R)) :
    Prop where
  loc_inj : ∀ l l', l < 4 → l' < 4 → loc l = loc l' → l = l'
  adj_iff : ∀ l y, l < 4 →
    (G.adj (r, loc l) y ↔ ∃ s, s < nslots q ∧ slotHas q s l = true ∧ occ s = some y)
  occ_inj : ∀ s s' y, occ s = some y → occ s' = some y → s = s'
  occ_lt : ∀ s y, occ s = some y → s < nslots q

/-- A block: rows `rows 0, …, rows (d.t - 1)` with their frames, and the outside labels `ev e`
of the external variables of the description `d`. -/
structure BlockData (G : Graph R) where
  d : BDesc
  rows : ℕ → R
  loc : ℕ → ℕ → Label
  occ : ℕ → ℕ → Option (Vertex R)
  ev : ℕ → Option (Vertex R)

/-- The label a source of a block description stands for. -/
def BlockData.srcVal {G : Graph R} (B : BlockData G) (p : ℕ × ℕ) : Option (Vertex R) :=
  if p.1 = 0 then B.ev p.2 else some (B.rows (p.1 - 1), B.loc (p.1 - 1) p.2)

/-- The block realizes its description. -/
structure BlockData.OK {G : Graph R} (B : BlockData G) : Prop where
  d_mem : B.d ∈ descs
  rows_inj : ∀ i j, i < B.d.t → j < B.d.t → B.rows i = B.rows j → i = j
  frame : ∀ i, i < B.d.t → RowFrame G (B.rows i) B.d.ty (B.loc i) (B.occ i)
  /-- the slots hold what the description says -/
  src : ∀ i s, i < B.d.t → s < nslots B.d.ty →
    B.occ i s = B.srcVal ((B.d.src.getD i []).getD s (0, 0))
  /-- external labels lie outside the block -/
  ev_out : ∀ e u, B.ev e = some u → ∀ i, i < B.d.t → u.1 ≠ B.rows i
  /-- the variables of one group hold different labels -/
  ev_inj : ∀ g, g ∈ B.d.groups → ∀ e e' u, e ∈ g → e' ∈ g → B.ev e = some u → B.ev e' = some u →
    e = e'
  /-- an empty slot is external and meets one label -/
  dummy : ∀ i s, i < B.d.t → s < nslots B.d.ty → B.occ i s = none →
    s ∈ extSlots B.d.ty ∧ isSingle (lmask B.d.ty s) = true
  /-- in a two-row block, the label `b` of the cycle (slot `3`) and a neighbour of the spare
  (slots `4`, `5`) lie in different rows -/
  sep34 : B.d.ty = 4 → ∀ i y z, i < B.d.t → B.occ i 3 = some y →
    (B.occ i 4 = some z ∨ B.occ i 5 = some z) → y.1 ≠ z.1

/-- The link between the rows `r` and `r'` (of different blocks), seen from both sides: the
slots `sl` of `r` hold the labels `labs'` of `r'`, the slots `sl'` of `r'` hold the labels `labs`
of `r`, both in the order of the lists, and no other slot of one row holds a label of the other. -/
def LinkAt (q : R → ℕ) (loc : R → ℕ → Label) (occ : R → ℕ → Option (Vertex R)) (r r' : R) : Prop :=
  ∃ sl labs sl' labs' : List ℕ,
    linkOK (q r) sl labs = true ∧ linkOK (q r') sl' labs' = true ∧
    sl.length = labs'.length ∧ sl'.length = labs.length ∧
    (∀ i, i < sl.length → occ r (sl.getD i 0) = some (r', loc r' (labs'.getD i 0))) ∧
    (∀ i, i < sl'.length → occ r' (sl'.getD i 0) = some (r, loc r (labs.getD i 0))) ∧
    (∀ s y, occ r s = some y → y.1 = r' → s ∈ sl) ∧
    (∀ s y, occ r' s = some y → y.1 = r → s ∈ sl')

/-- **Everything the counting argument uses about the graph.** -/
structure Layout (G : Graph R) where
  /-- type code of a row: `0`, `2`, `3`, or `4`, `5` in a block of two or three rows -/
  q : R → ℕ
  loc : R → ℕ → Label
  occ : R → ℕ → Option (Vertex R)
  /-- the block of a row -/
  blk : R → Finset R
  /-- every row lies in a block realizing one of the descriptions, with these frames -/
  real : ∀ r, ∃ B : BlockData G, B.OK ∧ (∃ i, i < B.d.t ∧ B.rows i = r) ∧
    ∀ i, i < B.d.t → blk (B.rows i) = (Finset.range B.d.t).image B.rows ∧
      q (B.rows i) = B.d.ty ∧ loc (B.rows i) = B.loc i ∧ occ (B.rows i) = B.occ i
  /-- the links between rows of different blocks -/
  link : ∀ r r', r' ∉ blk r → LinkAt q loc occ r r'

/-! ## Masks -/

/-- The mask of a row with slots `occ` under `X`: slot `s` is active when its label is chosen. -/
def bmask (occ : ℕ → Option (Vertex R)) (q : ℕ) (X : PT R) : ℕ :=
  ∑ s ∈ Finset.range (nslots q), if (∃ y, occ s = some y ∧ X y.1 = some y.2) then 2 ^ s else 0

variable {G : Graph R}

/-- The mask of the row `r` under `X`. -/
def rmask (lay : Layout G) (X : PT R) (r : R) : ℕ := bmask (lay.occ r) (lay.q r) X

/-- The bit set of the external variables whose label is chosen. -/
def extOf (ev : ℕ → Option (Vertex R)) (nv : ℕ) (Y : PT R) : ℕ :=
  ∑ e ∈ Finset.range nv, if (∃ u, ev e = some u ∧ Y u.1 = some u.2) then 2 ^ e else 0

/-! ## Scores of a vacant row -/

/-- The number of rows chosen outside the block of `r`. -/
def kOut (lay : Layout G) (X : PT R) (r : R) : ℕ :=
  (Finset.univ.filter fun r' => r' ∉ lay.blk r ∧ X r' ≠ none).card

/-- The score `H` of the vacant row `r`. -/
def Hrow (lay : Layout G) (S : Scores) (P : Prm) (X : PT R) (r : R) : ℤ :=
  Hsc S P (lay.blk r).card (kOut lay X r) (psize X) (lay.q r) (rmask lay X r)

/-- The directed payment of the vacant row `r` to the row `r'` outside its block: a base
(`v + δ` if `r'` is vacant, `w` otherwise) and the rates of the slots of `r` holding labels of
`r'`. -/
def pay (lay : Layout G) (S : Scores) (P : Prm) (X : PT R) (r r' : R) : ℤ :=
  (if X r' = none then S.v (psize X) (lay.q r) (rmask lay X r) + P.de (psize X)
    else S.w (psize X) (lay.q r) (rmask lay X r)) +
  ∑ s ∈ (Finset.range (nslots (lay.q r))).filter (fun s => ∃ y, lay.occ r s = some y ∧ y.1 = r'),
    S.rt (psize X) (lay.q r) (rmask lay X r) s

/-! ## The restrictions used through ten rows -/

/-- The structural restrictions that the counting argument for 4 to 10 rows uses: the sparse
links of `pivots` and the nine-cycle analysis of `nine`. -/
structure Restricted (G : Graph R) : Prop where
  sparse : Sparse G
  nine : ∀ {r s : R} {a0 a1 a2 a3 b0 b1 b2 b3 : Label} {u v w : Vertex R},
    NineAt G r s a0 a1 a2 b0 b1 b2 u v w →
    (a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2) → (b3 ≠ b0 ∧ b3 ≠ b1 ∧ b3 ≠ b2) →
    NineTogether G r s a3 b3 u v w ∨ NineSeparate G r s a3 b3 u v w

theorem _root_.DegreeTwo.Reduced.restricted (h : Reduced G) : Restricted G :=
  ⟨h.sparse, h.nine⟩

end DegreeTwo.Count
