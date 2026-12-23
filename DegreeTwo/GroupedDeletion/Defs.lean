module

public import DegreeTwo.Cover.GenDefs

@[expose] public section

/-!
# Grouped deletion certificates: the checker

Pure `Nat`/`List` code evaluated by the kernel. `DegreeTwo.GroupedDeletion.Sound` gives the meaning.

In a grouped certificate the deletion inequality `2^k · (surviving weight) ≤ W · C(S)` is not
required for every selection `S` of boundary indices, but in sum over groups of selections: the
selections produced by all choices in one, two or three outside rows, the other rows being fixed.
With `F(T) = W · C(T) − 2^k · (weight surviving T)` the sums of `dtc/linked` are

* `G(S, u) = F(S ∪ {i0}) + F(S ∪ {i6}) + u · F(S)` (`linkedAt`): the row `B` holds the donors at
  the indices `i0`, `i6` and `u ≤ 2` further available labels, which meet no deleted label;
* `G(S ∪ {z}, u) + Σ G(S ∪ E_i, v_i)` (`twoRowAt`): a second row holds a donor at index `z` and
  three further labels, one of which may sit at an extra index;
* the sums `H` over three rows (`threeRowAt`).

Differences from `DegreeTwo.Cert`: an outside label may occupy two boundary indices when both
have a single deleted neighbour and these lie in different deleted rows (`coB`); a move must not
join such indices (`coOK`). Boundaries are *frames* (`frameB`): first the named outside labels
with their deleted neighbours, then two indices `m + 2a`, `m + 2a + 1` for every deleted label
`a`, standing for its further outside neighbours.
-/

namespace DegreeTwo.GroupedDeletion
open DegreeTwo.Cert DegreeTwo.Cover

/-- The indices `i`, `j` may carry the same outside label: each has one deleted neighbour, and
these lie in different deleted rows. -/
def coB (D : List (List Nat)) (i j : Nat) : Bool :=
  match D.getD i [], D.getD j [] with
  | [a], [b] => a / 4 != b / 4
  | _, _ => false

/-- No move joins two indices that may carry the same label. -/
def coOK (B : Boundary) (mv : List WMove) : Bool :=
  mv.all fun m => m.2.all fun e => !coB B.D e.1 e.2

/-- The cheap part of a grouped certificate: the literals, shape and budget of `Cert.pre`, and
`coOK`. -/
def gpre (B : Boundary) (mv : List WMove) (opts : List Nat) (mm : List (Nat × List Nat)) (W : Nat) :
    Bool :=
  pre B mv opts mm W && coOK B mv

/-- `P` holds at `S` plus every sum of distinct powers `2^i`, `i` in the list. -/
def allSub (P : Nat → Bool) : List Nat → Nat → Bool
  | [], S => P S
  | i :: is, S => allSub P is S && allSub P is (S + 2^i)

theorem allSub_join {P : Nat → Bool} {i : Nat} {is : List Nat} {S S' : Nat} (e : S + 2^i = S')
    (h1 : allSub P is S = true) (h2 : allSub P is S' = true) : allSub P (i :: is) S = true := by
  subst e
  simp [allSub, h1, h2]

/-! ## Frames -/

/-- Deleted neighbours of the indices of a frame. -/
def frameD (k : Nat) (named : List (List Nat)) : List (List Nat) :=
  named ++ (List.range (8 * k)).map fun S => [S / 2]

/-- The boundary of a frame: the named outside labels, then one index for every slot. -/
def frameB (k : Nat) (E : List (Nat × Nat)) (named : List (List Nat)) : Boundary :=
  ⟨k, E, frameD k named, []⟩

/-- Number of named labels and of conflicts inside the deleted rows at the deleted label `a`. -/
def usedAt (E : List (Nat × Nat)) (named : List (List Nat)) (a : Nat) : Nat :=
  named.countP (fun d => d.contains a) + E.countP (touch a)

/-- The indices that can carry a label: the named ones, and `m + 2a + j` when the deleted label
`a` has more than `j` incidences left. -/
def freeIdx (k : Nat) (E : List (Nat × Nat)) (named : List (List Nat)) : List Nat :=
  List.range named.length ++
    ((List.range (8 * k)).filter fun S => decide (S % 2 + usedAt E named (S / 2) < 2)).map
      fun S => S + named.length

/-! ## Group sums -/

/-- `2^k · srv ≤ W · cnt`. -/
def le2 (k W srv cnt : Nat) : Bool := Nat.ble (2^k * srv) (W * cnt)

/-- The values at `T`: completions and surviving weight of `T ∪ {i0}` plus `T ∪ {i6}`, and of
`T`. -/
def gval (opts : List Nat) (mm : List (Nat × List Nat)) (i0 i6 T : Nat)
    (f : Nat → Nat → Nat → Nat → Bool) : Bool :=
  force (countC opts (T + 2^i0) + countC opts (T + 2^i6)) fun kc =>
  force (survW mm (T + 2^i0) + survW mm (T + 2^i6)) fun ks =>
  force (countC opts T) fun c => force (survW mm T) fun s => f kc ks c s

theorem gval_eq (opts : List Nat) (mm : List (Nat × List Nat)) (i0 i6 T : Nat)
    (f : Nat → Nat → Nat → Nat → Bool) :
    gval opts mm i0 i6 T f =
      f (countC opts (T + 2^i0) + countC opts (T + 2^i6))
        (survW mm (T + 2^i0) + survW mm (T + 2^i6)) (countC opts T) (survW mm T) := by
  simp only [gval, force_eq]

/-- `G(S, u) ≥ 0` for `u = 0, 1, 2`. -/
def linkedAt (k W : Nat) (opts : List Nat) (mm : List (Nat × List Nat)) (i0 i6 : Nat) (S : Nat) :
    Bool :=
  force S fun S => gval opts mm i0 i6 S fun kc ks c s =>
    (List.range 3).all fun u => le2 k W (ks + u * s) (kc + u * c)

theorem linkedAt_eq (k W : Nat) (opts : List Nat) (mm : List (Nat × List Nat)) (i0 i6 S : Nat) :
    linkedAt k W opts mm i0 i6 S =
      (List.range 3).all fun u =>
        le2 k W (survW mm (S + 2^i0) + survW mm (S + 2^i6) + u * survW mm S)
          (countC opts (S + 2^i0) + countC opts (S + 2^i6) + u * countC opts S) := by
  simp only [linkedAt, force_eq, gval_eq]

/-- A further label of the second row: status `0` unavailable, `1` available and leaving `u`
choices in the first row, `2` available and leaving `u - 1`. `k0`, `f0` are the two values at
its selection. -/
def stTerm (st u k0 f0 : Nat) : Nat :=
  if st == 0 then 0 else if st == 1 then k0 + u * f0 else k0 + (u - 1) * f0

/-- Status `2` needs `u ≥ 1`, and at most two labels have status `2`. -/
def stOK (u a b c : Nat) : Bool :=
  !((a == 2 || b == 2 || c == 2) && u == 0) && !(a == 2 && b == 2 && c == 2)

/-- `G(S ∪ {z}, u) + G(S ∪ X, v₁) + G(S, v₂) + G(S, v₃) ≥ 0` for all admissible statuses;
`xm` is the bit set of the extra indices `X`. -/
def twoRowAt (k W : Nat) (opts : List Nat) (mm : List (Nat × List Nat)) (i0 i6 z xm : Nat)
    (S : Nat) : Bool :=
  force S fun S =>
  gval opts mm i0 i6 (S + 2^z) fun kc1 ks1 c1 s1 =>
  gval opts mm i0 i6 (S + xm) fun kc2 ks2 c2 s2 =>
  gval opts mm i0 i6 S fun kc3 ks3 c3 s3 =>
    (List.range 3).all fun u => (List.range 3).all fun a => (List.range 3).all fun b =>
      (List.range 3).all fun c =>
        !stOK u a b c ||
        le2 k W (ks1 + u * s1 + stTerm a u ks2 s2 + stTerm b u ks3 s3 + stTerm c u ks3 s3)
          (kc1 + u * c1 + stTerm a u kc2 c2 + stTerm b u kc3 c3 + stTerm c u kc3 c3)

theorem twoRowAt_eq (k W : Nat) (opts : List Nat) (mm : List (Nat × List Nat)) (i0 i6 z xm S : Nat)
    :
    twoRowAt k W opts mm i0 i6 z xm S =
      (List.range 3).all fun u => (List.range 3).all fun a => (List.range 3).all fun b =>
        (List.range 3).all fun c =>
          !stOK u a b c ||
          le2 k W
            (survW mm (S + 2^z + 2^i0) + survW mm (S + 2^z + 2^i6) + u * survW mm (S + 2^z) +
              stTerm a u (survW mm (S + xm + 2^i0) + survW mm (S + xm + 2^i6)) (survW mm (S + xm)) +
              stTerm b u (survW mm (S + 2^i0) + survW mm (S + 2^i6)) (survW mm S) +
              stTerm c u (survW mm (S + 2^i0) + survW mm (S + 2^i6)) (survW mm S))
            (countC opts (S + 2^z + 2^i0) + countC opts (S + 2^z + 2^i6) + u *
              countC opts (S + 2^z) +
              stTerm a u (countC opts (S + xm + 2^i0) + countC opts (S + xm + 2^i6))
                (countC opts (S + xm)) +
              stTerm b u (countC opts (S + 2^i0) + countC opts (S + 2^i6)) (countC opts S) +
              stTerm c u (countC opts (S + 2^i0) + countC opts (S + 2^i6)) (countC opts S)) := by
  simp only [twoRowAt, force_eq, gval_eq]

/-- `H(T, u, e, t) = G(T ∪ {c4}, u) + e · G(T ∪ {c5}, u) + (e · nb + t) · G(T, u)`, where `nb`
says that the index of `β` is not in `T`; `ka fa`, `kb fb`, `kc fc` are the values at
`T ∪ {c4}`, `T ∪ {c5}`, `T`. -/
def hTerm (u e t nb ka fa kb fb kc fc : Nat) : Nat :=
  (ka + u * fa) + e * (kb + u * fb) + (e * nb + t) * (kc + u * fc)

/-- `H(S ∪ {zi}, u, e, t) ≥ 0` and `H(S ∪ {zi}, u, e, t) + 3 H(S, v, f, h) ≥ 0` for
`u ≤ 2`, `e, t ≤ 1`, `u - 1 ≤ v ≤ u`, `f ≤ e`, `h ≤ t`. -/
def threeRowAt (k W : Nat) (opts : List Nat) (mm : List (Nat × List Nat))
    (i0 i6 zi c4 c5 bi : Nat) (S : Nat) : Bool :=
  force S fun S => force (if S.testBit bi then 0 else 1) fun nb =>
  gval opts mm i0 i6 (S + 2^zi + 2^c4) fun ka1 sa1 ca1 ta1 =>
  gval opts mm i0 i6 (S + 2^zi + 2^c5) fun kb1 sb1 cb1 tb1 =>
  gval opts mm i0 i6 (S + 2^zi) fun kc1 sc1 cc1 tc1 =>
  gval opts mm i0 i6 (S + 2^c4) fun ka2 sa2 ca2 ta2 =>
  gval opts mm i0 i6 (S + 2^c5) fun kb2 sb2 cb2 tb2 =>
  gval opts mm i0 i6 S fun kc2 sc2 cc2 tc2 =>
    (List.range 3).all fun u => (List.range 2).all fun e => (List.range 2).all fun t =>
      force (hTerm u e t nb sa1 ta1 sb1 tb1 sc1 tc1) fun bs =>
      force (hTerm u e t nb ka1 ca1 kb1 cb1 kc1 cc1) fun bc =>
        le2 k W bs bc &&
        (List.range 3).all fun v => (List.range 2).all fun f => (List.range 2).all fun h =>
          !(decide (v ≤ u) && decide (u ≤ v + 1) && decide (f ≤ e) && decide (h ≤ t)) ||
          le2 k W (bs + 3 * hTerm v f h nb sa2 ta2 sb2 tb2 sc2 tc2)
            (bc + 3 * hTerm v f h nb ka2 ca2 kb2 cb2 kc2 cc2)

/-! ## The cases of `dtc/linked` -/

/-- A grouped certificate for one link between the two receiving rows. -/
structure LCase where
  E : List (Nat × Nat)
  mv : List WMove
  opts : List Nat
  mm : List (Nat × List Nat)
  W : Nat

/-- Two rows of type 2. Named labels: `B`'s donor to the first row (hitting the labels 0, 1), the
other donor of the first row (0, 2), `B`'s donor to the second row (4, 5), the other donor of
the second row (4, 6). -/
def linkedNamed : List (List Nat) := [[0, 1], [0, 2], [4, 5], [4, 6]]

/-- The boundary of two rows of type 2 with the conflicts `E` between them. -/
def linkedB (E : List (Nat × Nat)) : Boundary := frameB 2 E linkedNamed

/-- The indices over which the selections range: all free ones except `B`'s donors `0` and `2`. -/
def linkedFree (E : List (Nat × Nat)) : List Nat :=
  (freeIdx 2 E linkedNamed).filter fun i => i != 0 && i != 2

/-- The cheap part of the certificate passes. -/
def LCase.pre (c : LCase) : Bool := gpre (linkedB c.E) c.mv c.opts c.mm c.W

/-- The grouped inequality at a selection. -/
def LCase.P (c : LCase) : Nat → Bool := linkedAt 2 c.W c.opts c.mm 0 2

/-- Everything the kernel checks about a case. -/
structure LCase.OK (c : LCase) : Prop where
  pre : c.pre = true
  all : allSub c.P (linkedFree c.E) 0 = true

theorem LCase.OK.intro {c : LCase} {fr : List Nat} (h1 : c.pre = true) (h2 : linkedFree c.E = fr)
    (h3 : allSub c.P fr 0 = true) : c.OK :=
  ⟨h1, by rw [h2]; exact h3⟩

/-- All cases of the list pass. -/
def AllL : List LCase → Prop
  | [] => True
  | c :: cs => c.OK ∧ AllL cs

theorem AllL.mem : ∀ {l : List LCase}, AllL l → ∀ {c}, c ∈ l → c.OK
  | [], _, _, hc => by cases hc
  | _ :: _, h, _, hc => by
    cases hc with
    | head => exact h.1
    | tail _ hm => exact AllL.mem h.2 hm

/-- A link between the two rows that is a matching of at most two conflicts. -/
def okE (E : List (Nat × Nat)) : Bool :=
  decide (E.length ≤ 2) && (List.range 8).all fun a => decide (E.countP (touch a) ≤ 1)

/-- The labels `0` and `4` have their two incidences at donors. -/
def stLinked (e : Nat × Nat) : Nat := if e.1 == 0 || e.2 == 4 then 0 else 2

/-- Every matching of at most two conflicts avoiding the labels 0 and 4 is listed, and every
listed case passes. -/
structure LinkedOK (cases : List LCase) : Prop where
  ext : extEnum (fun E => !okE E || cases.any fun c => c.E == E) stLinked (allPairs 2) [] = true
  all : AllL cases

/-! ## The cases of `mixed` -/

/-- A row of type 2 and a row of type 3 without conflicts between them. Named labels: `B`'s donor
to the first row (0, 1), the other donor of the first row (0, 2), `B`'s donor to the second row
(4, 5), and the other donors of the second row (4, 6), (5, 6). -/
def mixedNamed : List (List Nat) := [[0, 1], [0, 2], [4, 5], [4, 6], [5, 6]]

/-- The boundary of a row of type 2 and a row of type 3. -/
def mixedB : Boundary := frameB 2 [] mixedNamed

/-- The free indices outside `excl`. -/
def mixedFree (excl : List Nat) : List Nat :=
  (freeIdx 2 [] mixedNamed).filter fun i => !excl.contains i

/-- A grouped certificate for a row of type 2 and a row of type 3. -/
structure MCase where
  mv : List WMove
  opts : List Nat
  mm : List (Nat × List Nat)
  W : Nat

/-- Grouping over `B` and a second row with its donor at index `z` and extra indices `X`. -/
structure MCase.OK2 (c : MCase) (z : Nat) (X : List Nat) : Prop where
  pre : gpre mixedB c.mv c.opts c.mm c.W = true
  all : allSub (twoRowAt 2 c.W c.opts c.mm 0 2 z (X.map fun x => 2^x).sum)
    (mixedFree ([0, 2, z] ++ X)) 0 = true

/-- Grouping over `B`, the nine-cycle row `C` (indices 1 and 9, `β` at index 7) and `L` (index
3). -/
structure MCase.OK3 (c : MCase) : Prop where
  pre : gpre mixedB c.mv c.opts c.mm c.W = true
  all : allSub (threeRowAt 2 c.W c.opts c.mm 0 2 3 1 9 7) (mixedFree [0, 2, 3, 1, 9]) 0 = true

theorem MCase.OK2.intro {c : MCase} {z : Nat} {X fr : List Nat}
    (h1 : gpre mixedB c.mv c.opts c.mm c.W = true) (h2 : mixedFree ([0, 2, z] ++ X) = fr)
    (h3 : allSub (twoRowAt 2 c.W c.opts c.mm 0 2 z (X.map fun x => 2^x).sum) fr 0 = true) :
    c.OK2 z X :=
  ⟨h1, by rw [h2]; exact h3⟩

theorem MCase.OK3.intro {c : MCase} {fr : List Nat}
    (h1 : gpre mixedB c.mv c.opts c.mm c.W = true) (h2 : mixedFree [0, 2, 3, 1, 9] = fr)
    (h3 : allSub (threeRowAt 2 c.W c.opts c.mm 0 2 3 1 9 7) fr 0 = true) : c.OK3 :=
  ⟨h1, by rw [h2]; exact h3⟩

end DegreeTwo.GroupedDeletion
