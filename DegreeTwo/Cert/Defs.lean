module

@[expose] public section
/-!
# Deletion certificates: the checker

Pure `Nat`/`List` code, evaluated by the kernel with `decide +kernel`.
Nothing here mentions graphs. `DegreeTwo.Cert.Sound` gives the meaning.

Delete `k` rows. Their labels are numbered `0, …, 4k-1`, label `a` lying in
deleted row `a / 4`. A boundary index stands for one outside label (or a dummy
filling an unused incidence); `D[i]` lists the deleted labels it meets.
-/

namespace DegreeTwo.Cert

structure Boundary where
  /-- number of deleted rows -/
  k : Nat
  /-- conflicts inside the deleted rows -/
  E : List (Nat × Nat)
  /-- neighbours, among deleted labels, of each boundary index -/
  D : List (List Nat)
  /-- index pairs never selected together; `(i,i)` says `i` is never selected -/
  forb : List (Nat × Nat)

/-- One label in each deleted row. -/
def completions : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (completions k).flatMap fun t =>
      [(4*k) :: t, (4*k+1) :: t, (4*k+2) :: t, (4*k+3) :: t]

/-- No conflict of `E` lies inside `t`. -/
def legal (E : List (Nat × Nat)) (t : List Nat) : Bool :=
  E.all fun e => !(t.contains e.1 && t.contains e.2)

/-- Bit `i0 + j` is set when `D[j]` meets the completion `t`. -/
def blockMask (t : List Nat) : List (List Nat) → Nat → Nat
  | [], _ => 0
  | d :: ds, i => (if d.any t.contains then 2^i else 0) + blockMask t ds (i+1)

/-- For each legal completion, the set of boundary indices that block it. -/
def mkOpts (B : Boundary) : List Nat :=
  ((completions B.k).filter (legal B.E)).map fun t => blockMask t B.D 0

/-- The bit mask of a pair of boundary indices. -/
def edgeMask (e : Nat × Nat) : Nat := 2^e.1 ||| 2^e.2

/-- A weighted move: edges between boundary indices. -/
abbrev WMove := Nat × List (Nat × Nat)

/-- The moves with their pairs as bit masks. -/
def mkMoves (mv : List WMove) : List (Nat × List Nat) :=
  mv.map fun m => (m.1, m.2.map edgeMask)

/-- Completions not blocked by the selection `S` (a bit set of indices). -/
def countC (opts : List Nat) (S : Nat) : Nat := opts.countP fun o => o &&& S == 0

/-- No edge of the move lies inside `S`. -/
def alive (S : Nat) (m : Nat × List Nat) : Bool := m.2.all fun e => e &&& S != e

/-- The total weight of the moves that survive the selection `S`. -/
def survW (mm : List (Nat × List Nat)) (S : Nat) : Nat :=
  ((mm.filter (alive S)).map Prod.fst).sum

/-- The selection `S` contains a forbidden pair. -/
def forbHit (forb : List (Nat × Nat)) (S : Nat) : Bool :=
  forb.any fun e => edgeMask e &&& S == edgeMask e

/-- The pointwise inequality `2^k · (surviving weight) ≤ C(S) · W` at `S`. -/
def okAt (k W : Nat) (forb : List (Nat × Nat)) (opts : List Nat)
    (mm : List (Nat × List Nat)) (S : Nat) : Bool :=
  forbHit forb S || Nat.ble (2^k * survW mm S) (countC opts S * W)

/-- `P` holds at `m + s` for all `s < 2^d`. -/
def allBelow (P : Nat → Bool) : Nat → Nat → Bool
  | 0, m => P m
  | d+1, m => allBelow P d m && allBelow P d (m + 2^d)

/-- Shape conditions on the boundary. -/
def wf (B : Boundary) : Bool :=
  B.D.all (fun d => d.all (fun a => decide (a < 4 * B.k)) &&
    d.all (fun a => d.countP (· == a) == 1))

/-- Each move uses an index at most as often as it has deleted neighbours. -/
def budgetOK (B : Boundary) (mv : List WMove) : Bool :=
  mv.all fun m =>
    m.2.all (fun e => decide (e.1 < e.2) && decide (e.2 < B.D.length)) &&
    (List.range B.D.length).all fun i =>
      Nat.ble (m.2.countP fun e => e.1 == i || e.2 == i) (B.D.getD i []).length

/-- The cheap part: `opts`, `mm`, `W` are recomputed once and compared, so that
the `2^b` evaluations of `okAt` work on literals; plus shape and budget. -/
def pre (B : Boundary) (mv : List WMove) (opts : List Nat)
    (mm : List (Nat × List Nat)) (W : Nat) : Bool :=
  (mkOpts B == opts) && (mkMoves mv == mm) && (W == (mv.map Prod.fst).sum) &&
  Nat.blt 0 W && wf B && budgetOK B mv

/-- The whole certificate. -/
def check (B : Boundary) (mv : List WMove) (opts : List Nat)
    (mm : List (Nat × List Nat)) (W : Nat) : Bool :=
  pre B mv opts mm W && allBelow (okAt B.k W B.forb opts mm) B.D.length 0

/-- Two halves of a range, checked separately (keeps kernel memory bounded). -/
theorem allBelow_join {P : Nat → Bool} {d m m' : Nat} (e : m + 2^d = m')
    (h1 : allBelow P d m = true) (h2 : allBelow P d m' = true) :
    allBelow P (d+1) m = true := by
  subst e
  simp [allBelow, h1, h2]

theorem check_intro {B : Boundary} {mv : List WMove} {opts : List Nat}
    {mm : List (Nat × List Nat)} {W : Nat} (h1 : pre B mv opts mm W = true)
    (h2 : allBelow (okAt B.k W B.forb opts mm) B.D.length 0 = true) :
    check B mv opts mm W = true := by
  simp [check, h1, h2]

/-- A boundary with a certificate and the literals `check` expects. -/
structure Entry where
  B : Boundary
  mv : List WMove
  opts : List Nat
  mm : List (Nat × List Nat)
  W : Nat

/-- The entry passes the checker. -/
def Entry.ok (c : Entry) : Bool := check c.B c.mv c.opts c.mm c.W

/-- Every entry of the list passes the checker. -/
def AllOK : List Entry → Prop
  | [] => True
  | c :: cs => c.ok = true ∧ AllOK cs

theorem AllOK.mem {l : List Entry} (h : AllOK l) {c : Entry} (hc : c ∈ l) : c.ok = true := by
  induction l with
  | nil => cases hc
  | cons a as ih =>
    cases hc with
    | head => exact h.1
    | tail _ hm => exact ih h.2 hm

theorem AllOK.append {l₁ l₂ : List Entry} (h₁ : AllOK l₁) (h₂ : AllOK l₂) : AllOK (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons a as ih => exact ⟨h₁.1, ih h₁.2⟩

end DegreeTwo.Cert
