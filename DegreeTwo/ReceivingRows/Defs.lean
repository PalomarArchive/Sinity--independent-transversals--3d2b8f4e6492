module

public import DegreeTwo.Cover.GenDefs

@[expose] public section

/-!
# Rows receiving double hits: computable definitions

Pure `Nat`/`List` code evaluated by the kernel for the deletions of `nine/more`.

A receiving row is brought to normal form: its donors hit the label pairs `01`, `02`
(type `q_2`) or `01`, `02`, `12` (type `q_3`), so label `3` is the spare and, in type `q_2`,
label `0` is the centre and `1`, `2` are the peripherals. In addition the donor in the first
slot of label `0` is the one on `01`. Deleted row `i` has the labels `4i, …, 4i+3` and the slots
`8i, …, 8i+7`.

* `alw qs x` is the branch condition for rows of types `qs`: every slot is used as the normal
  form prescribes, and outside labels meeting two deleted rows occur only if `x`.
* `st2`, `ok2` restrict the conflicts between two receiving rows to matchings of at most two
  pairs that avoid the labels whose two neighbours are donors.
* `sp2 qa qb` sets aside exactly the configurations of two rows of types `qa`, `qb` that the
  Proposition of `nine/more` allows.
* `syms2` lists the label symmetries used by the note: exchange of the peripherals `1`, `2` in
  either row, and exchange of two rows of equal type.
-/

namespace DegreeTwo.ReceivingRows
open DegreeTwo.Cert DegreeTwo.Cover

/-- Both neighbours of label `l` of a normalized row of type `q` are donors of that row. -/
def exh (q l : Nat) : Bool := l == 0 || (q == 3 && l != 3)

/-- The branch condition, as a test of the extended prefix `q`: `t` is the new slot and `a` its
partner. A slot that points back was tested at its partner. A slot of label `0` points to the
label `1` (first slot) or `2` (second slot) of its row. Another slot is single only if some
neighbour of its label is not a donor (`exh`); it points forward inside its row only from label
`1` to label `2` in type `q_3`; and it points to another row only if `x`, and then neither end
is a label whose two neighbours are donors. -/
def alw (qs : List Nat) (x : Bool) (q : List Nat) : Bool :=
  force (q.length - 1) fun t => force (q.getD t 0) fun a =>
    if a < t then true
    else force (t % 8 / 2) fun l => force (a % 8 / 2) fun m =>
      if l == 0 then a / 8 == t / 8 && m == 1 + t % 2
      else if a == t then !exh (qs.getD (t / 8) 0) l
      else if a / 8 == t / 8 then qs.getD (t / 8) 0 == 3 && l == 1 && m == 2
      else x && !exh (qs.getD (t / 8) 0) l && !exh (qs.getD (a / 8) 0) m

/-- The branch condition in plain form. -/
theorem alw_eq (qs : List Nat) (x : Bool) (q : List Nat) :
    alw qs x q =
      if q.getD (q.length - 1) 0 < q.length - 1 then true
      else if (q.length - 1) % 8 / 2 == 0 then
        q.getD (q.length - 1) 0 / 8 == (q.length - 1) / 8 &&
          q.getD (q.length - 1) 0 % 8 / 2 == 1 + (q.length - 1) % 2
      else if q.getD (q.length - 1) 0 == q.length - 1 then
        !exh (qs.getD ((q.length - 1) / 8) 0) ((q.length - 1) % 8 / 2)
      else if q.getD (q.length - 1) 0 / 8 == (q.length - 1) / 8 then
        qs.getD ((q.length - 1) / 8) 0 == 3 && (q.length - 1) % 8 / 2 == 1 &&
          q.getD (q.length - 1) 0 % 8 / 2 == 2
      else
        x && !exh (qs.getD ((q.length - 1) / 8) 0) ((q.length - 1) % 8 / 2) &&
          !exh (qs.getD (q.getD (q.length - 1) 0 / 8) 0) (q.getD (q.length - 1) 0 % 8 / 2) := by
  simp only [alw, force_eq]

/-! ## Two receiving rows -/

/-- Status of a pair of labels of two rows of types `qa`, `qb`: no conflict at a label whose
two neighbours are donors, otherwise open. -/
def st2 (qa qb : Nat) (e : Nat × Nat) : Nat := if exh qa e.1 || exh qb (e.2 - 4) then 0 else 2

/-- At most two conflicts, no two at one label. -/
def ok2 (E : List (Nat × Nat)) : Bool :=
  decide (E.length ≤ 2) && E.all fun e => E.all fun f => e == f || (e.1 != f.1 && e.2 != f.2)

/-- A boundary index met by both rows: an outside label with the endpoints `x < 4 ≤ y`. -/
def crossQ : List Nat → Bool
  | [x, y] => decide (x < 4) && decide (4 ≤ y)
  | _ => false

/-- The pairs of endpoint pairs `xy`, `x'y'` that restriction 1 forbids for two nonadjacent
rows of type `q_2`: both join peripherals, both join the spares `3`, `7`, or they are two
spare-peripheral pairs with a spare in each row. -/
def bad22 (x y x' y' : Nat) : Bool :=
  (x != 3 && y != 7 && x' != 3 && y' != 7) || (x == 3 && y == 7 && x' == 3 && y' == 7) ||
  (x == 3 && y != 7 && x' != 3 && y' == 7) || (x != 3 && y == 7 && x' == 3 && y' != 7)

/-- What the Proposition allows for the conflicts `E` and the list `P` of the endpoint pairs of
the common outside neighbours. -/
def spOf (qa qb : Nat) (E : List (Nat × Nat)) (P : List (List Nat)) : Bool :=
  if qa == 3 && qb == 3 then false
  else if qa == 3 then
    E.isEmpty &&
      match P with
      | [] => true
      | [_] => true
      | [p, p'] => (p.getD 1 0 == 7) != (p'.getD 1 0 == 7)
      | _ => false
  else
    match E with
    | [] =>
      (match P with
      | [] => true
      | [_] => true
      | [p, p'] => !bad22 (p.getD 0 0) (p.getD 1 0) (p'.getD 0 0) (p'.getD 1 0)
      | _ => false)
    | [e] => (e.1 == 3 || e.2 == 7) && (P.isEmpty || (e.1 == 3 && e.2 == 7 && P == [[3, 7]]))
    | _ => false

/-- The configurations of two rows of types `qa`, `qb` that are set aside. -/
def sp2 (qa qb : Nat) (E : List (Nat × Nat)) (T : List (List Nat)) : Bool :=
  forceLL (T.filter crossQ) fun P => spOf qa qb E P

theorem sp2_eq (qa qb : Nat) (E : List (Nat × Nat)) (T : List (List Nat)) :
    sp2 qa qb E T = spOf qa qb E (T.filter crossQ) := by
  simp only [sp2, forceLL_eq]

/-- Exchange of the peripherals in either row. -/
def symsP : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 6, 5, 7],
   [0, 2, 1, 3, 4, 6, 5, 7]]

/-- The same, followed by the exchange of the rows. -/
def symsX : List (List Nat) :=
  [[4, 5, 6, 7, 0, 1, 2, 3], [4, 6, 5, 7, 0, 1, 2, 3], [4, 5, 6, 7, 0, 2, 1, 3],
   [4, 6, 5, 7, 0, 2, 1, 3]]

def syms2 (qa qb : Nat) : List (List Nat) := if qa == qb then symsP ++ symsX else symsP

/-! ## The triangle on three spares -/

def triE : List (Nat × Nat) := [(3, 7), (3, 11), (7, 11)]

/-- Nothing is set aside. -/
def sp3 (_ : List (Nat × Nat)) (_ : List (List Nat)) : Bool := false

end DegreeTwo.ReceivingRows
