module

public import DegreeTwo.Count.Hits
public import DegreeTwo.Count.Types
public import DegreeTwo.Count.DeleteRow
public import DegreeTwo.Count.PairSound
public import DegreeTwo.Count12.Defs

@[expose] public section

/-!
# The counting bound for twelve rows: the objects on the graph side

Definitions only; see `qpfull/bivar/twelve/README.md`. `A` is a vacant row of a partial
transversal `X`, `B` another row.

* `meetCnt`, `soleAt`, `sendsTo`, `availCnt`: what a credit reads of the pair `A`, `B`;
  `credAt`: the credit of family `i`; `pay12`: the directed payment; `Hrow12`: the score.
* `Vset`, `Uset`, `cls`, `alt`: the class of assignments of the section "Fixing a mask": the
  rows of `V` change their choice (without hitting `A`), everything else is fixed.
* `fixedHits`, `freeT`, `singT`, `hitT`: counts on a set of targets.
-/

noncomputable section
open Classical
namespace DegreeTwo.Count12
open DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-! ## What a credit reads -/

/-- The number of labels of row `A` adjacent to the vertex `v`. -/
def meetCnt (G : Graph R) (A : R) (v : Vertex R) : ℕ :=
  (Finset.univ.filter fun a : Label => G.adj (A, a) v).card

/-- `v` is the only chosen neighbour of some label of `A`. -/
def soleAt (G : Graph R) (X : PT R) (A : R) (v : Vertex R) : Prop :=
  ∃ a, G.adj (A, a) v ∧ (hitters G X A a).card = 1

/-- Row `A` sends a donor to row `B`: some label of `A` has two neighbours in `B`. -/
def sendsTo (G : Graph R) (A B : R) : Prop := ∃ a, (A, a) ∈ donors G B

/-- The number of free labels of `B` adjacent to a label of `A`. -/
def availCnt (G : Graph R) (X : PT R) (A B : R) : ℕ :=
  ((freeAt G X B).filter fun y => ∃ a, G.adj (A, a) (B, y)).card

/-- **The credit of family `i`** from the vacant row `A` to the row `B` (zero if `B` is vacant). -/
def credAt (lay : Layout G) (i : ℕ) (X : PT R) (A B : R) : ℤ :=
  match X B with
  | none => 0
  | some y => credit i (meetCnt G A (B, y)) (decide (soleAt G X A (B, y))) (decide (sendsTo G A B))
      (DegreeTwo.link G A B).card (freeAt G X B).card (availCnt G X A B) (lay.q B) (hitsOn G X B)

/-- **The directed payment** of the vacant row `r` to the row `r'` outside its block: the payment
of orders 4 to 10, `e` times the hits on `r'`, `s` if `r` sends a donor to `r'`, minus the credits
weighted by the fees (at the sizes `≥ f0`). -/
def pay12 (lay : Layout G) (S : Sc12) (P : Prm) (X : PT R) (r r' : R) : ℤ :=
  pay lay S.base P X r r' + S.e (psize X) (lay.q r) (rmask lay X r) * (hitsOn G X r' : ℤ) +
    (if sendsTo G r r' then S.s (psize X) (lay.q r) (rmask lay X r) else 0) -
    (if psize X < S.f0 then 0 else
      ∑ i ∈ Finset.range 12, S.fee (psize X) (lay.q r) (rmask lay X r) i * credAt lay i X r r')

/-- The score of the vacant row `r`. -/
def Hrow12 (lay : Layout G) (S : Sc12) (P : Prm) (X : PT R) (r : R) : ℤ :=
  Hsc12 S P (lay.blk r).card (kOut lay X r) (psize X) (lay.q r) (rmask lay X r)

/-- `R` of the note for the vacant row `r`. -/
def roomAt (lay : Layout G) (X : PT R) (r : R) : ℤ :=
  room (lay.q r) (rmask lay X r) (psize X - kOut lay X r)

/-- `λ` of family `i`. -/
def lamOf (i : ℕ) : ℤ := ((i % 3 : ℕ) : ℤ) + 1

/-- A row of type `0` sends at most one donor (`dtc/linked`, `mixed`): this is
`Reduced.one_donor`. -/
def OneDonor (G : Graph R) : Prop :=
  ∀ {b r s : R} {x y : Vertex R}, qtype G b = 0 → x ∈ donors G r → y ∈ donors G s →
    x.1 = b → y.1 = b → x = y

/-! ## Classes -/

/-- `V`: the occupied rows outside the block of `A` whose chosen label does not hit `A`. -/
def Vset (lay : Layout G) (X : PT R) (A : R) : Finset R :=
  Finset.univ.filter fun C => C ∉ lay.blk A ∧ ∃ y, X C = some y ∧ ∀ a, ¬ G.adj (A, a) (C, y)

/-- `U`: the occupied rows outside the block of `A` whose chosen label hits `A`. -/
def Uset (lay : Layout G) (X : PT R) (A : R) : Finset R :=
  Finset.univ.filter fun B => B ∉ lay.blk A ∧ ∃ y, X B = some y ∧ ∃ a, G.adj (A, a) (B, y)

/-- The class of `X0`: the legal partial transversals that agree with `X0` outside `V` and
choose in every row of `V` a label that does not hit `A`. -/
def cls (G : Graph R) (X0 : PT R) (A : R) (V : Finset R) : Finset (PT R) :=
  (legalPT G).filter fun X =>
    (∀ r, r ∉ V → X r = X0 r) ∧ ∀ r ∈ V, ∃ y, X r = some y ∧ ∀ a, ¬ G.adj (A, a) (r, y)

/-- The possible choices in row `C` keeping everything else: free and not hitting `A`. -/
def alt (G : Graph R) (A : R) (X : PT R) (C : R) : Finset Label :=
  (freeAt G X C).filter fun y => ∀ a, ¬ G.adj (A, a) (C, y)

/-- The chosen label of an occupied row. -/
def cur (X : PT R) (C : R) : Label := (X C).getD 0

/-! ## Counts on targets -/

/-- The hits on the targets from the chosen labels outside `V`. -/
def fixedHits (G : Graph R) (X0 : PT R) (V : Finset R) (Tg : Finset (Vertex R)) : ℕ :=
  ∑ t ∈ Tg, ((hitters G X0 t.1 t.2).filter fun v => v.1 ∉ V).card

/-- The number of free targets. -/
def freeT (G : Graph R) (X : PT R) (Tg : Finset (Vertex R)) : ℕ :=
  (Tg.filter fun t => (hitters G X t.1 t.2).card = 0).card

/-- The number of singly blocked targets. -/
def singT (G : Graph R) (X : PT R) (Tg : Finset (Vertex R)) : ℕ :=
  (Tg.filter fun t => (hitters G X t.1 t.2).card = 1).card

/-- The number of hits on the targets. -/
def hitT (G : Graph R) (X : PT R) (Tg : Finset (Vertex R)) : ℕ :=
  ∑ t ∈ Tg, (hitters G X t.1 t.2).card

/-- The targets with two neighbours in one row of `V`. -/
def donorT (G : Graph R) (V : Finset R) (Tg : Finset (Vertex R)) : Finset (Vertex R) :=
  Tg.filter fun t => ∃ C ∈ V, ∃ y y', y ≠ y' ∧ G.adj t (C, y) ∧ G.adj t (C, y')

end DegreeTwo.Count12
