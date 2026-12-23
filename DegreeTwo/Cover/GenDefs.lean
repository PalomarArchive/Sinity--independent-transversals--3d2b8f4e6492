module

public import DegreeTwo.Cover.Defs

@[expose] public section

/-!
# Jobs with arbitrary set-aside and branch conditions, certified up to label symmetries

`Job` in `DegreeTwo.Cover.Defs` selects its set-aside configurations and branch
condition by a number. `GJob` takes them as functions, so later stages add
their own without touching `Defs.lean`. A leaf may also be certified through a
symmetry of the deleted labels: a list `π` of length `4k`, a permutation of the
deleted labels that maps rows to rows. The image boundary is put in the sorted
format of the exported certificates and looked up.
-/

namespace DegreeTwo.Cover
open DegreeTwo.Cert

/-- `π` permutes the deleted labels `0, …, 4k-1` and maps rows to rows. -/
def validSym (k : Nat) (π : List Nat) : Bool :=
  π.length == 4 * k &&
  ((List.range (4 * k)).all fun a => decide (π.getD a 0 < 4 * k)) &&
  ((List.range (4 * k)).all fun a => (List.range (4 * k)).all fun b =>
    a == b || π.getD a 0 != π.getD b 0) &&
  ((List.range (4 * k)).all fun a => π.getD a 0 / 4 == π.getD (4 * (a / 4)) 0 / 4)

/-- The identity permutation of `4k` labels. -/
def idSym (k : Nat) : List Nat := List.range (4 * k)

/-- A pair of labels as a number. -/
def ecodeP (e : Nat × Nat) : Nat := 64 * e.1 + e.2

/-- The image of a pair, smaller label first, as a code. -/
def mapPairCode (π : List Nat) (e : Nat × Nat) : Nat :=
  force (π.getD e.1 0) fun x => force (π.getD e.2 0) fun y => if x ≤ y then 64 * x + y else 64 * y +
    x

theorem mapPairCode_eq (π : List Nat) (e : Nat × Nat) :
    mapPairCode π e =
      if π.getD e.1 0 ≤ π.getD e.2 0 then 64 * π.getD e.1 0 + π.getD e.2 0
      else 64 * π.getD e.2 0 + π.getD e.1 0 := by
  simp only [mapPairCode, force_eq]

/-- Sorted codes of the image of the internal conflicts. -/
def symE (π : List Nat) (E : List (Nat × Nat)) : List Nat := isort (E.map (mapPairCode π))

/-- The image of a set of deleted neighbours, in increasing order. -/
def mapD (π : List Nat) (d : List Nat) : List Nat := isort (d.map fun a => π.getD a 0)

/-- The boundary indices of `T`, in the order of the image boundary (needs `T.length ≤ 32`). -/
def symOrder (π : List Nat) (T : List (List Nat)) : List Nat :=
  (isort ((List.range T.length).map fun i => 32 * dkey (mapD π (T.getD i [])) + i)).map (· % 32)

/-- The image boundary: index `j` is the old index `(symOrder π T)[j]`. -/
def symD (π : List Nat) (T : List (List Nat)) : List (List Nat) :=
  (symOrder π T).map fun i => mapD π (T.getD i [])

/-- A list of pair codes as one number. -/
def ecode (EC : List Nat) : Nat := EC.foldr (fun x c => x + 4096 * c) 0

/-- Lookup key of a boundary: internal conflicts (as sorted codes) and slot list. -/
def kcode (EC : List Nat) (D : List (List Nat)) : Nat := dcode D + 2 ^ 300 * ecode EC

/-- The entry `c` has the boundary with conflicts `EC`, slot list `D` and forbidden pairs `forb`. -/
def eqBS (B : Boundary) (k : Nat) (EC : List Nat) (D : List (List Nat)) (forb : List (Nat × Nat)) :
    Bool :=
  B.k == k && B.E.map ecodeP == EC && (B.E.all fun e => decide (e.2 < 64)) && B.D == D &&
    B.forb == forb

/-- The image of the boundary `(E, T)` under `π` is a listed entry without forbidden pairs. -/
def certSym (k : Nat) (E : List (Nat × Nat)) (tab : List (Nat × Entry)) (π : List Nat)
    (T : List (List Nat)) : Bool :=
  forceL (symE π E) fun EC => forceLL (symD π T) fun D' => force (kcode EC D') fun key =>
    match tab.lookup key with
    | some c => eqBS c.B k EC D' []
    | none => false

theorem certSym_eq (k : Nat) (E : List (Nat × Nat)) (tab : List (Nat × Entry)) (π : List Nat)
    (T : List (List Nat)) :
    certSym k E tab π T =
      match tab.lookup (kcode (symE π E) (symD π T)) with
      | some c => eqBS c.B k (symE π E) (symD π T) []
      | none => false := by
  simp only [certSym, force_eq, forceL_eq, forceLL_eq]

/-- One search, as `Job`, without the numbered conditions. -/
structure GJob where
  k : Nat
  E : List (Nat × Nat)
  I : List Nat
  F : List (List Nat)
  keys : List Nat
  ents : List Entry
  d : Nat
  pres : List (List Nat)

variable (sp : List (Nat × Nat) → List (List Nat) → Bool) (al : List Nat → Bool)
  (syms : List (List Nat))

/-- A configuration is set aside (`sp E T`), or certified through one of the symmetries. -/
def GJob.leaf (j : GJob) (p : List Nat) : Bool :=
  forceLL (normD j.k j.I p) fun T =>
    sp j.E T || syms.any fun π => certSym j.k j.E (j.keys.zip j.ents) π T

theorem GJob.leaf_eq (j : GJob) (p : List Nat) :
    j.leaf sp syms p = (sp j.E (normD j.k j.I p) ||
      syms.any fun π => certSym j.k j.E (j.keys.zip j.ents) π (normD j.k j.I p)) := by
  simp only [GJob.leaf, forceLL_eq]

/-- The derived tables of the job and its symmetries are right. -/
def GJob.pre (j : GJob) : Bool :=
  j.I == intTab j.k j.E && j.F == fwdTab j.k j.I && decide (j.d ≤ 8 * j.k) && decide (j.k ≤ 4) &&
    syms.all (validSym j.k)

/-- Every admissible prefix of length `d` is listed in `pres`. -/
def GJob.top (j : GJob) : Bool :=
  enum j.k j.I j.F al (fun pre => j.pres.contains pre) j.d []

/-- Every admissible configuration that extends `pre` passes. -/
def GJob.sub (j : GJob) (pre : List Nat) : Bool :=
  enum j.k j.I j.F al (j.leaf sp syms) (8 * j.k - j.d) pre

/-- All prefixes of the list pass. -/
def GJob.AllSub (j : GJob) : List (List Nat) → Prop
  | [] => True
  | p :: ps => j.sub sp al syms p = true ∧ GJob.AllSub j ps

/-- Everything the kernel checks about a job. -/
structure GJob.OK (j : GJob) : Prop where
  pre : j.pre syms = true
  top : j.top al = true
  sub : j.AllSub sp al syms j.pres
  ents : AllOK j.ents

theorem GJob.AllSub.mem {sp : List (Nat × Nat) → List (List Nat) → Bool} {al : List Nat → Bool}
    {syms : List (List Nat)} {j : GJob} :
    ∀ {l : List (List Nat)}, j.AllSub sp al syms l → ∀ {p}, p ∈ l → j.sub sp al syms p = true
  | [], _, _, hp => by cases hp
  | _ :: _, h, _, hp => by
    cases hp with
    | head => exact h.1
    | tail _ hm => exact GJob.AllSub.mem h.2 hm

/-- All jobs of a family pass and have `k` rows. -/
def AllG (k : Nat) : List GJob → Prop
  | [] => True
  | j :: js => (j.OK sp al syms ∧ (j.k == k) = true) ∧ AllG k js

theorem AllG.mem {sp : List (Nat × Nat) → List (List Nat) → Bool} {al : List Nat → Bool}
    {syms : List (List Nat)} {k : Nat} :
    ∀ {l : List GJob}, AllG sp al syms k l → ∀ {j}, j ∈ l → j.OK sp al syms ∧ (j.k == k) = true
  | [], _, _, hj => by cases hj
  | _ :: _, h, _, hj => by
    cases hj with
    | head => exact h.1
    | tail _ hm => exact AllG.mem h.2 hm

/-- Every set of internal conflicts on `k` rows that agrees with the status function `st`
and passes the filter `ok` has a job, and all jobs pass. -/
structure GExt (st : Nat × Nat → Nat) (ok : List (Nat × Nat) → Bool) (k : Nat)
    (jobs : List GJob) : Prop where
  ext : extEnum (fun E => !ok E || jobs.any fun j => j.E == E) st (allPairs k) [] = true
  jobs : AllG sp al syms k jobs

end DegreeTwo.Cover
