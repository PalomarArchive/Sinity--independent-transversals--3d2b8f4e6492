module

public import DegreeTwo.OneRow
public import DegreeTwo.Cover.Defs

@[expose] public section

/-!
# Slot configurations of `k` deleted rows

Fix `k` distinct rows `rows 0, …, rows (k-1)` of a graph. Each deleted label has
two slots holding its neighbours, deleted neighbours first and in increasing
order (`N`). `cfg` is the pairing of the free slots by outside labels, and
`realizes_norm` says that the rows realize the boundary `normB` computed from it.
The one-row slot pairing of each deleted row is recovered by `rowPairing`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Cover
open DegreeTwo.Delete DegreeTwo.Cert

variable {R : Type} [Fintype R]

/-- `rows` numbers `k` distinct rows. -/
def RowsInj (k : ℕ) (rows : ℕ → R) : Prop := ∀ i < k, ∀ j < k, rows i = rows j → i = j

/-- The deleted rows. -/
def Dset (k : ℕ) (rows : ℕ → R) : Finset R := (Finset.range k).image rows

/-- The number of a deleted label; `4k` for every other label. -/
def kap (k : ℕ) (rows : ℕ → R) (v : Vertex R) : ℕ :=
  if h : ∃ a, a < 4 * k ∧ lab rows a = v then Nat.find h else 4 * k

variable (G : Graph R) (k : ℕ) (rows : ℕ → R)

/-- The neighbour at slot `S` of the deleted label `S / 2`. -/
def N (S : ℕ) : Option (Vertex R) :=
  if S < 8 * k then (OneRow.nb (kap k rows) G (rows (S / 8)) (S % 8)).map includeV else none

/-- The other slot of the outside label at slot `S`, or `S` itself. -/
def pairK (S : ℕ) : ℕ :=
  if h : ∃ T, T < 8 * k ∧ T ≠ S ∧ ∃ v : Vertex R, v.1 ∉ Dset k rows ∧
      N G k rows S = some v ∧ N G k rows T = some v then h.choose else S

/-- The slot configuration of the deleted rows. -/
def cfg : List ℕ := (List.range (8 * k)).map (pairK G k rows)

/-- `E` lists exactly the conflicts inside the deleted rows. -/
def Describes (E : List (ℕ × ℕ)) : Prop :=
  ∀ a b, a < 4 * k → b < 4 * k → (inE E a b = true ↔ G.adj (lab rows a) (lab rows b))

/-- The conflicts inside the deleted rows, in the order of `allPairs`. -/
def actualE : List (ℕ × ℕ) :=
  (allPairs k).filter fun e => decide (G.adj (lab rows e.1) (lab rows e.2))

/-- A label outside the deleted rows, as a vertex of the remaining graph. -/
def outV (D : Finset R) (v : Vertex R) : Option (Vertex ↥(Dᶜ)) :=
  if h : v.1 ∈ D then none else some (⟨v.1, Finset.mem_compl.mpr h⟩, v.2)

/-- The outside label at boundary index `j` of `normB`. -/
def normF (E : List (ℕ × ℕ)) (j : ℕ) : Option (Vertex ↥((Dset k rows)ᶜ)) :=
  if j < (normSlots k (intTab k E) (cfg G k rows)).length then
    (N G k rows ((normSlots k (intTab k E) (cfg G k rows)).getD j 0)).bind (outV (Dset k rows))
  else none

variable {G k rows}

/-! ## Deleted labels -/

omit [Fintype R] in
theorem card_Dset (hinj : RowsInj k rows) : (Dset k rows).card = k := by
  unfold Dset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact hinj i hi j hj h

omit [Fintype R] in
theorem lab_inj (hinj : RowsInj k rows) {a b : ℕ} (ha : a < 4 * k) (hb : b < 4 * k)
    (h : lab rows a = lab rows b) : a = b := by
  simp only [lab, Prod.mk.injEq, Fin.mk.injEq] at h
  have := hinj (a / 4) (by omega) (b / 4) (by omega) h.1
  omega

omit [Fintype R] in
theorem mem_Dset_iff {v : Vertex R} : v.1 ∈ Dset k rows ↔ ∃ a, a < 4 * k ∧ lab rows a = v := by
  unfold Dset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [Finset.mem_range] at hi
    have h4 := v.2.isLt
    refine ⟨4 * i + v.2.val, by omega, ?_⟩
    apply Prod.ext
    · show rows ((4 * i + v.2.val) / 4) = v.1
      rw [show (4 * i + v.2.val) / 4 = i by omega, he]
    · apply Fin.ext
      show (4 * i + v.2.val) % 4 = v.2.val
      omega
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a / 4, Finset.mem_range.mpr (by omega), rfl⟩

/-! ## The key `kap` -/

omit [Fintype R] in
lemma kap_lab (hinj : RowsInj k rows) {b : ℕ} (hb : b < 4 * k) : kap k rows (lab rows b) = b := by
  have h : ∃ a, a < 4 * k ∧ lab rows a = lab rows b := ⟨b, hb, rfl⟩
  unfold kap
  rw [dite_eq_left h]
  have hs := Nat.find_spec h
  exact lab_inj hinj hs.1 hb hs.2

omit [Fintype R] in
lemma kap_out {v : Vertex R} (hv : v.1 ∉ Dset k rows) : kap k rows v = 4 * k := by
  unfold kap
  rw [dite_eq_right]
  intro hc
  exact hv (mem_Dset_iff.mpr hc)

omit [Fintype R] in
lemma kap_lt_of_mem {v : Vertex R} (hv : v.1 ∈ Dset k rows) : kap k rows v < 4 * k := by
  have hc := mem_Dset_iff.mp hv
  unfold kap
  rw [dite_eq_left hc]
  exact (Nat.find_spec hc).1

/-! ## Slots -/

omit [Fintype R] in
lemma lab_half (S : ℕ) : lab rows (S / 2) = (rows (S / 8), OneRow.slotLab (S % 8)) := by
  apply Prod.ext
  · show rows (S / 2 / 4) = rows (S / 8)
    rw [show S / 2 / 4 = S / 8 by omega]
  · apply Fin.ext
    show S / 2 % 4 = S % 8 / 2 % 4
    omega

lemma N_of_lt {S : ℕ} (hS : S < 8 * k) {r : R} (hr : rows (S / 8) = r) :
    N G k rows S = (OneRow.nb (kap k rows) G r (S % 8)).map includeV := by
  subst hr
  unfold N
  rw [ite_eq_left hS]

lemma N_lt {S : ℕ} {v : Vertex R} (h : N G k rows S = some v) : S < 8 * k := by
  unfold N at h
  by_contra hS
  rw [ite_eq_right hS] at h
  cases h

lemma N_some {S : ℕ} {v : Vertex R} (h : N G k rows S = some v) :
    ∃ u, OneRow.nb (kap k rows) G (rows (S / 8)) (S % 8) = some u ∧ includeV u = v := by
  rw [N_of_lt (N_lt h) rfl] at h
  exact Option.map_eq_some_iff.mp h

lemma N_row {i s : ℕ} (hi : i < k) (hs : s < 8) :
    N G k rows (8 * i + s) = (OneRow.nb (kap k rows) G (rows i) s).map includeV := by
  rw [N_of_lt (by omega) (show rows ((8 * i + s) / 8) = rows i by
    rw [show (8 * i + s) / 8 = i by omega]), show (8 * i + s) % 8 = s by omega]

theorem N_adj {S : ℕ} {v : Vertex R} (h : N G k rows S = some v) :
    S < 8 * k ∧ G.adj (lab rows (S / 2)) v := by
  refine ⟨N_lt h, ?_⟩
  obtain ⟨u, hu, rfl⟩ := N_some h
  rw [lab_half]
  exact (OneRow.nb_spec hu).2

theorem exists_slot {a : ℕ} {v : Vertex R} (ha : a < 4 * k) (h : G.adj (lab rows a) v) :
    ∃ S, S / 2 = a ∧ N G k rows S = some v := by
  have hv : v.1 ∈ (({rows (a / 4)} : Finset R)ᶜ) := by
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact fun e => G.cross h e.symm
  let u : Vertex ↥(({rows (a / 4)} : Finset R)ᶜ) := (⟨v.1, hv⟩, v.2)
  have hadj : G.adj (rows (a / 4), (⟨a % 4, Nat.mod_lt _ (by decide)⟩ : Label)) (includeV u) := h
  obtain ⟨s, hs8, hsl, hs⟩ := OneRow.nb_of_adj (κ := kap k rows) hadj
  have hsv : s / 2 % 4 = a % 4 := congrArg Fin.val hsl
  refine ⟨8 * (a / 4) + s, by omega, ?_⟩
  rw [N_row (by omega) hs8, hs]
  rfl

theorem N_inj {S T : ℕ} {v : Vertex R} (hS : N G k rows S = some v) (hT : N G k rows T = some v)
    (h : S / 2 = T / 2) : S = T := by
  have hS8 := N_lt hS
  have hT8 := N_lt hT
  rw [N_of_lt hS8 rfl] at hS
  rw [N_of_lt hT8 (show rows (T / 8) = rows (S / 8) by rw [show T / 8 = S / 8 by omega])] at hT
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hS
  obtain ⟨u', hu', he⟩ := Option.map_eq_some_iff.mp hT
  obtain rfl := OneRow.includeV_inj he
  have := OneRow.nb_inj hu hu' (Fin.ext (by
    show S % 8 / 2 % 4 = T % 8 / 2 % 4
    omega))
  omega

lemma nb_first {κ : Vertex R → ℕ} {r : R} {c : ℕ} {u} (h : OneRow.nb κ G r (2 * c + 1) = some u) :
    ∃ w, OneRow.nb κ G r (2 * c) = some w := by
  have h8 := (OneRow.nb_spec h).1
  have hl : OneRow.slotLab (2 * c + 1) = OneRow.slotLab (2 * c) := by
    apply Fin.ext
    show (2 * c + 1) / 2 % 4 = 2 * c / 2 % 4
    omega
  unfold OneRow.nb at h ⊢
  rw [ite_eq_left h8, hl, show (2 * c + 1) % 2 = 1 by omega] at h
  rw [ite_eq_left (by omega), show 2 * c % 2 = 0 by omega]
  obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- The two slots of a label are ordered by `kap`. -/
lemma N_pair {a : ℕ} {w v : Vertex R} (h0 : N G k rows (2 * a) = some w)
    (h1 : N G k rows (2 * a + 1) = some v) : kap k rows w ≤ kap k rows v := by
  have h8 := N_lt h1
  rw [N_of_lt (by omega) rfl, show 2 * a % 8 = 2 * (a % 4) by omega] at h0
  rw [N_of_lt h8 (show rows ((2 * a + 1) / 8) = rows (2 * a / 8) by
      rw [show (2 * a + 1) / 8 = 2 * a / 8 by omega]),
    show (2 * a + 1) % 8 = 2 * (a % 4) + 1 by omega] at h1
  obtain ⟨u0, hu0, rfl⟩ := Option.map_eq_some_iff.mp h0
  obtain ⟨u1, hu1, rfl⟩ := Option.map_eq_some_iff.mp h1
  exact OneRow.nb_sorted hu0 hu1

/-- Deleted neighbours come first: if the second slot of a label holds a deleted label,
so does the first. -/
theorem N_first (_hinj : RowsInj k rows) {a : ℕ} {v : Vertex R}
    (h : N G k rows (2 * a + 1) = some v) (hv : v.1 ∈ Dset k rows) :
    ∃ w, N G k rows (2 * a) = some w ∧ w.1 ∈ Dset k rows := by
  have h8 := N_lt h
  have h' := h
  rw [N_of_lt h8 (show rows ((2 * a + 1) / 8) = rows (2 * a / 8) by
      rw [show (2 * a + 1) / 8 = 2 * a / 8 by omega]),
    show (2 * a + 1) % 8 = 2 * (a % 4) + 1 by omega] at h'
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h'
  obtain ⟨w, hw⟩ := nb_first hu
  have hN0 : N G k rows (2 * a) = some (includeV w) := by
    rw [N_of_lt (by omega) rfl, show 2 * a % 8 = 2 * (a % 4) by omega, hw]
    rfl
  refine ⟨includeV w, hN0, ?_⟩
  have hs := N_pair hN0 h
  have hlt := kap_lt_of_mem hv
  by_contra hw'
  rw [kap_out hw'] at hs
  omega

/-! ## The table of deleted neighbours -/

omit [Fintype R] in
lemma mem_intNbrs {E : List (ℕ × ℕ)} (hE : Describes G k rows E) {a b : ℕ} (ha : a < 4 * k) :
    b ∈ intNbrs k E a ↔ b < 4 * k ∧ G.adj (lab rows a) (lab rows b) := by
  unfold intNbrs
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, (hE a b ha hb).mp h⟩
  · rintro ⟨hb, h⟩
    exact ⟨hb, (hE a b ha hb).mpr h⟩

lemma intNbrs_sorted (k : ℕ) (E : List (ℕ × ℕ)) (a : ℕ) : (intNbrs k E a).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

lemma intNbrs_lt {E : List (ℕ × ℕ)} {a b : ℕ} (h : b ∈ intNbrs k E a) : b < 4 * k := by
  unfold intNbrs at h
  rw [List.mem_filter, List.mem_range] at h
  exact h.1

lemma intTab_getD {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) :
    (intTab k E).getD S 0 = ((intNbrs k E (S / 2))[S % 2]?.map (· + 1)).getD 0 := by
  unfold intTab
  rw [getD_map_range _ hS]
  cases (intNbrs k E (S / 2))[S % 2]? <;> rfl

lemma intTab_eq_succ {E : List (ℕ × ℕ)} {S b : ℕ} (hS : S < 8 * k) :
    (intTab k E).getD S 0 = b + 1 ↔ (intNbrs k E (S / 2))[S % 2]? = some b := by
  rw [intTab_getD hS]
  cases (intNbrs k E (S / 2))[S % 2]? <;> simp

lemma intTab_eq_zero {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) :
    (intTab k E).getD S 0 = 0 ↔ (intNbrs k E (S / 2))[S % 2]? = none := by
  rw [intTab_getD hS]
  cases (intNbrs k E (S / 2))[S % 2]? <;> simp

lemma head_of_min {L : List ℕ} (hL : L.Pairwise (· < ·)) {b : ℕ} (hb : b ∈ L)
    (hmin : ∀ c ∈ L, b ≤ c) : L[0]? = some b := by
  match L, hL, hb with
  | [], _, hb => simp at hb
  | x :: xs, hL, hb =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have h1 := hL.1 b hb'
      have h2 := hmin x (List.mem_cons_self ..)
      omega

lemma pair_of_two {L : List ℕ} (hL : L.Pairwise (· < ·)) {b0 b : ℕ} (hlt : b0 < b)
    (h0 : b0 ∈ L) (h1 : b ∈ L) (hall : ∀ c ∈ L, c = b0 ∨ c = b) : L = [b0, b] := by
  match L, hL, h0, h1, hall with
  | [], _, h0, _, _ => simp at h0
  | [x], _, h0, h1, _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
    omega
  | [x, y], hL, h0, h1, _ =>
    have hxy : x < y := (List.pairwise_cons.mp hL).1 y (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
    have e1 : x = b0 := by omega
    have e2 : y = b := by omega
    rw [e1, e2]
  | x :: y :: z :: zs, hL, _, _, hall =>
    have hx := hall x (by simp)
    have hy := hall y (by simp)
    have hz := hall z (by simp)
    have hxy : x < y := (List.pairwise_cons.mp hL).1 y (by simp)
    have hyz : y < z := (List.pairwise_cons.mp (List.pairwise_cons.mp hL).2).1 z (by simp)
    omega

lemma N_int_fwd (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    {S b : ℕ} (hb : b < 4 * k) (h : N G k rows S = some (lab rows b)) :
    (intNbrs k E (S / 2))[S % 2]? = some b := by
  have hS := N_lt h
  have ha : S / 2 < 4 * k := by omega
  have hsorted := intNbrs_sorted k E (S / 2)
  have hmem : ∀ T c, c < 4 * k → T / 2 = S / 2 → N G k rows T = some (lab rows c) →
      c ∈ intNbrs k E (S / 2) := by
    intro T c hc hT hN
    rw [mem_intNbrs hE ha]
    have := (N_adj hN).2
    rw [hT] at this
    exact ⟨hc, this⟩
  have hslot : ∀ c ∈ intNbrs k E (S / 2), c < 4 * k ∧
      ∃ T, T / 2 = S / 2 ∧ N G k rows T = some (lab rows c) := by
    intro c hc
    rw [mem_intNbrs hE ha] at hc
    exact ⟨hc.1, exists_slot ha hc.2⟩
  have horder : ∀ c0 c1, c0 < 4 * k → c1 < 4 * k →
      N G k rows (2 * (S / 2)) = some (lab rows c0) →
      N G k rows (2 * (S / 2) + 1) = some (lab rows c1) → c0 < c1 := by
    intro c0 c1 hc0 hc1 h0 h1
    have hk := N_pair h0 h1
    rw [kap_lab hinj hc0, kap_lab hinj hc1] at hk
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · exact hlt
    · subst heq
      have := N_inj h0 h1 (by omega)
      omega
  have hbm := hmem S b hb rfl h
  rcases Nat.mod_two_eq_zero_or_one S with hj | hj
  · rw [hj]
    have hS2 : S = 2 * (S / 2) := by omega
    refine head_of_min hsorted hbm fun c hc => ?_
    by_contra hcb
    obtain ⟨hc4, T, hT, hN⟩ := hslot c hc
    by_cases hTS : T = S
    · subst hTS
      rw [h] at hN
      have := lab_inj hinj hb hc4 (Option.some_inj.mp hN)
      omega
    · have hT1 : T = 2 * (S / 2) + 1 := by omega
      rw [hT1] at hN
      rw [hS2] at h
      have := horder b c hb hc4 h hN
      omega
  · rw [hj]
    have hS2 : S = 2 * (S / 2) + 1 := by omega
    rw [hS2] at h
    obtain ⟨w, hw, hwD⟩ := N_first hinj h (mem_Dset_iff.mpr ⟨b, hb, rfl⟩)
    obtain ⟨b0, hb0, rfl⟩ := mem_Dset_iff.mp hwD
    have hlt := horder b0 b hb0 hb hw h
    have hb0m := hmem _ b0 hb0 (by omega) hw
    have hL : intNbrs k E (S / 2) = [b0, b] := by
      refine pair_of_two hsorted hlt hb0m hbm fun c hc => ?_
      obtain ⟨hc4, T, hT, hN⟩ := hslot c hc
      rcases Nat.mod_two_eq_zero_or_one T with hT2 | hT2
      · have : T = 2 * (S / 2) := by omega
        rw [this, hw] at hN
        exact Or.inl (lab_inj hinj hc4 hb0 (Option.some_inj.mp hN).symm)
      · have : T = 2 * (S / 2) + 1 := by omega
        rw [this, h] at hN
        exact Or.inr (lab_inj hinj hc4 hb (Option.some_inj.mp hN).symm)
    rw [hL]
    rfl

/-- Slot `S` holds the deleted label `b` exactly when the table says so. -/
theorem N_int (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    {S b : ℕ} (hS : S < 8 * k) (hb : b < 4 * k) :
    N G k rows S = some (lab rows b) ↔ (intTab k E).getD S 0 = b + 1 := by
  rw [intTab_eq_succ hS]
  constructor
  · exact N_int_fwd hinj hE hb
  · intro h
    have hmem := List.mem_of_getElem? h
    rw [mem_intNbrs hE (by omega)] at hmem
    obtain ⟨T, hT, hN⟩ := exists_slot (k := k) (a := S / 2) (by omega) hmem.2
    have h' := N_int_fwd hinj hE hb hN
    rw [hT] at h'
    have hnd : (intNbrs k E (S / 2)).Nodup := (intNbrs_sorted k E (S / 2)).imp Nat.ne_of_lt
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp h'
    have hmod := (hnd.getElem_inj_iff).mp (e1.trans e2.symm)
    have : S = T := by omega
    rw [this]
    exact hN

/-- A slot is free exactly when it holds no deleted label. -/
theorem N_free (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    {S : ℕ} (hS : S < 8 * k) :
    (intTab k E).getD S 0 = 0 ↔ ∀ v, N G k rows S = some v → v.1 ∉ Dset k rows := by
  constructor
  · intro h0 v hv hvD
    obtain ⟨b, hb, rfl⟩ := mem_Dset_iff.mp hvD
    rw [(N_int hinj hE hS hb).mp hv] at h0
    omega
  · intro h
    rw [intTab_eq_zero hS]
    rcases hc : (intNbrs k E (S / 2))[S % 2]? with _ | c
    · rfl
    · exfalso
      have hc4 := intNbrs_lt (List.mem_of_getElem? hc)
      have := (N_int hinj hE hS hc4).mpr ((intTab_eq_succ hS).mpr hc)
      exact h _ this (mem_Dset_iff.mpr ⟨c, hc4, rfl⟩)

lemma entry_cases (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    {S : ℕ} (hS : S < 8 * k) :
    (intTab k E).getD S 0 = 0 ∨ ∃ b, b < 4 * k ∧ (intTab k E).getD S 0 = b + 1 ∧
      N G k rows S = some (lab rows b) := by
  rcases h : (intTab k E).getD S 0 with _ | b
  · exact Or.inl rfl
  · right
    have hb : b < 4 * k := intNbrs_lt (List.mem_of_getElem? ((intTab_eq_succ hS).mp h))
    exact ⟨b, hb, rfl, (N_int hinj hE hS hb).mpr h⟩

/-! ## The pairing by outside labels -/

lemma N_three (hinj : RowsInj k rows) {S T W : ℕ} {v : Vertex R} (hS : N G k rows S = some v)
    (hT : N G k rows T = some v) (hW : N G k rows W = some v) (hST : S ≠ T) (hSW : S ≠ W)
    (hTW : T ≠ W) : False := by
  have e1 : S / 2 ≠ T / 2 := fun h => hST (N_inj hS hT h)
  have e2 : S / 2 ≠ W / 2 := fun h => hSW (N_inj hS hW h)
  have e3 : T / 2 ≠ W / 2 := fun h => hTW (N_inj hT hW h)
  obtain ⟨hS8, aS⟩ := N_adj hS
  obtain ⟨hT8, aT⟩ := N_adj hT
  obtain ⟨hW8, aW⟩ := N_adj hW
  have l1 : lab rows (S / 2) ≠ lab rows (T / 2) := fun h =>
    e1 (lab_inj hinj (by omega) (by omega) h)
  have l2 : lab rows (S / 2) ≠ lab rows (W / 2) := fun h =>
    e2 (lab_inj hinj (by omega) (by omega) h)
  have l3 : lab rows (T / 2) ≠ lab rows (W / 2) := fun h =>
    e3 (lab_inj hinj (by omega) (by omega) h)
  have hcard := OneRow.card_adj_le G v
  have hsub : ({lab rows (S / 2), lab rows (T / 2), lab rows (W / 2)} : Finset (Vertex R)) ⊆
      Finset.univ.filter fun y => G.adj v y := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact G.symm aS
    · exact G.symm aT
    · exact G.symm aW
  have h3 :
      ({lab rows (S / 2), lab rows (T / 2), lab rows (W / 2)} : Finset (Vertex R)).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, l1, l2, l3, rfl⟩
  have := Finset.card_le_card hsub
  omega

theorem pairK_shared (hinj : RowsInj k rows) {S T : ℕ} {v : Vertex R} (hv : v.1 ∉ Dset k rows)
    (hS : N G k rows S = some v) (hT : N G k rows T = some v) (hTS : T ≠ S) :
    pairK G k rows S = T := by
  have ex : ∃ T, T < 8 * k ∧ T ≠ S ∧ ∃ v : Vertex R, v.1 ∉ Dset k rows ∧
      N G k rows S = some v ∧ N G k rows T = some v := ⟨T, N_lt hT, hTS, v, hv, hS, hT⟩
  unfold pairK
  rw [dite_eq_left ex]
  obtain ⟨_, hne, v', _, hS', hT'⟩ := ex.choose_spec
  rw [hS] at hS'
  obtain rfl := Option.some_inj.mp hS'
  by_contra hne'
  exact N_three hinj hS hT hT' (Ne.symm hTS) (Ne.symm hne) (Ne.symm hne')

theorem pairK_ne {S : ℕ} (h : pairK G k rows S ≠ S) :
    pairK G k rows S < 8 * k ∧ ∃ v : Vertex R, v.1 ∉ Dset k rows ∧
      N G k rows S = some v ∧ N G k rows (pairK G k rows S) = some v := by
  by_cases ex : ∃ T, T < 8 * k ∧ T ≠ S ∧ ∃ v : Vertex R, v.1 ∉ Dset k rows ∧
      N G k rows S = some v ∧ N G k rows T = some v
  · have hc := ex.choose_spec
    unfold pairK
    rw [dite_eq_left ex]
    exact ⟨hc.1, hc.2.2⟩
  · exfalso
    apply h
    unfold pairK
    rw [dite_eq_right ex]

theorem pairK_lt {S : ℕ} (hS : S < 8 * k) : pairK G k rows S < 8 * k := by
  by_cases h : pairK G k rows S = S
  · rw [h]; exact hS
  · exact (pairK_ne h).1

theorem pairK_invol (hinj : RowsInj k rows) (S : ℕ) : pairK G k rows (pairK G k rows S) = S := by
  by_cases h : pairK G k rows S = S
  · rw [h]; exact h
  · obtain ⟨_, v, hv, h1, h2⟩ := pairK_ne h
    exact pairK_shared hinj hv h2 h1 (Ne.symm h)

lemma entry_of_out (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    {S : ℕ} {v : Vertex R} (hv : v.1 ∉ Dset k rows) (h : N G k rows S = some v) :
    (intTab k E).getD S 0 = 0 := by
  rw [N_free hinj hE (N_lt h)]
  intro w hw
  rw [h] at hw
  obtain rfl := Option.some_inj.mp hw
  exact hv

theorem pairK_free (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    {S : ℕ} (_hS : S < 8 * k) :
    pairK G k rows S = S ∨ (pairK G k rows S / 2 ≠ S / 2 ∧ (intTab k E).getD S 0 = 0 ∧
      (intTab k E).getD (pairK G k rows S) 0 = 0) := by
  by_cases h : pairK G k rows S = S
  · exact Or.inl h
  · right
    obtain ⟨_, v, hv, h1, h2⟩ := pairK_ne h
    exact ⟨fun e => h (N_inj h2 h1 e), entry_of_out hinj hE hv h1, entry_of_out hinj hE hv h2⟩

/-! ## The one-row pairings -/

lemma partner_cfg {S : ℕ} (hS : S < 8 * k) : partner (cfg G k rows) S = pairK G k rows S := by
  simp [partner, cfg, List.getD_eq_getElem?_getD, hS]

lemma content_del {E : List (ℕ × ℕ)} {S b : ℕ} (h : (intTab k E).getD S 0 = b + 1) :
    content k (intTab k E) (cfg G k rows) S = b := by
  rw [content_eq, h]
  simp

lemma content_free {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) (h : (intTab k E).getD S 0 = 0) :
    content k (intTab k E) (cfg G k rows) S = 4 * k + 1 + min S (pairK G k rows S) := by
  rw [content_eq, h, partner_cfg hS]
  simp

lemma content_iff (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    {S T : ℕ} (hS : S < 8 * k) (hT : T < 8 * k) (hST : S ≠ T) :
    content k (intTab k E) (cfg G k rows) S = content k (intTab k E) (cfg G k rows) T ↔
      ∃ v, N G k rows S = some v ∧ N G k rows T = some v := by
  rcases entry_cases hinj hE hS with hS0 | ⟨b, hb, hSb, hNS⟩ <;>
    rcases entry_cases hinj hE hT with hT0 | ⟨c, hc, hTc, hNT⟩
  · rw [content_free hS hS0, content_free hT hT0]
    constructor
    · intro he
      by_cases h1 : S = pairK G k rows T
      · have hne : pairK G k rows T ≠ T := by rw [← h1]; exact hST
        obtain ⟨_, v, _, h2, h3⟩ := pairK_ne hne
        rw [← h1] at h3
        exact ⟨v, h3, h2⟩
      by_cases h2 : pairK G k rows S = T
      · have hne : pairK G k rows S ≠ S := by rw [h2]; exact Ne.symm hST
        obtain ⟨_, v, _, h3, h4⟩ := pairK_ne hne
        rw [h2] at h4
        exact ⟨v, h3, h4⟩
      have h3 : pairK G k rows S = pairK G k rows T := by omega
      have hneS : pairK G k rows S ≠ S := by omega
      have hneT : pairK G k rows T ≠ T := by omega
      obtain ⟨_, v, _, hv1, hv2⟩ := pairK_ne hneS
      obtain ⟨_, w, _, hw1, hw2⟩ := pairK_ne hneT
      rw [h3, hw2] at hv2
      obtain rfl := Option.some_inj.mp hv2
      exact ⟨w, hv1, hw1⟩
    · rintro ⟨v, h1, h2⟩
      have hv := (N_free hinj hE hS).mp hS0 v h1
      rw [pairK_shared hinj hv h1 h2 (Ne.symm hST), pairK_shared hinj hv h2 h1 hST]
      omega
  · rw [content_free hS hS0, content_del hTc]
    constructor
    · intro he
      omega
    · rintro ⟨v, h1, h2⟩
      rw [hNT] at h2
      obtain rfl := Option.some_inj.mp h2
      exact absurd (mem_Dset_iff.mpr ⟨c, hc, rfl⟩) ((N_free hinj hE hS).mp hS0 _ h1)
  · rw [content_del hSb, content_free hT hT0]
    constructor
    · intro he
      omega
    · rintro ⟨v, h1, h2⟩
      rw [hNS] at h1
      obtain rfl := Option.some_inj.mp h1
      exact absurd (mem_Dset_iff.mpr ⟨b, hb, rfl⟩) ((N_free hinj hE hT).mp hT0 _ h2)
  · rw [content_del hSb, content_del hTc]
    constructor
    · rintro rfl
      exact ⟨_, hNS, hNT⟩
    · rintro ⟨v, h1, h2⟩
      rw [hNS] at h1
      rw [hNT] at h2
      exact lab_inj hinj hb hc (Option.some_inj.mp (h1.trans h2.symm))

lemma N_row_shared {i s t : ℕ} (hi : i < k) (hs : s < 8) (ht : t < 8) :
    (∃ v, N G k rows (8 * i + s) = some v ∧ N G k rows (8 * i + t) = some v) ↔
      ∃ u, OneRow.nb (kap k rows) G (rows i) s = some u ∧
        OneRow.nb (kap k rows) G (rows i) t = some u := by
  rw [N_row hi hs, N_row hi ht]
  constructor
  · rintro ⟨v, h1, h2⟩
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨u', hu', he⟩ := Option.map_eq_some_iff.mp h2
    obtain rfl := OneRow.includeV_inj he
    exact ⟨_, hu, hu'⟩
  · rintro ⟨u, h1, h2⟩
    exact ⟨includeV u, by rw [h1]; rfl, by rw [h2]; rfl⟩

lemma find?_getD_eq {P : ℕ → Bool} {s q : ℕ} (hq : q < 8)
    (hP : ∀ t, t < 8 → (P t = true ↔ t = q ∧ q ≠ s)) : ((List.range 8).find? P).getD s = q := by
  rcases hf : (List.range 8).find? P with _ | t
  · rw [Option.getD_none]
    by_contra hne
    rw [List.find?_eq_none] at hf
    exact hf q (List.mem_range.mpr hq) ((hP q hq).mpr ⟨rfl, Ne.symm hne⟩)
  · rw [Option.getD_some]
    have ht := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    exact ((hP t ht).mp (List.find?_some hf)).1

/-! ## The one-row pairings and the boundary -/

/-- The row pairing computed from the configuration is the one-row slot pairing. -/
theorem rowPairing_cfg (hinj : RowsInj k rows) {E : List (ℕ × ℕ)} (hE : Describes G k rows E)
    {i : ℕ} (hi : i < k) :
    rowPairing k (intTab k E) (cfg G k rows) i = OneRow.pairing (kap k rows) G (rows i) := by
  rw [rowPairing_eq]
  unfold OneRow.pairing
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  refine find?_getD_eq (OneRow.pairOf_lt hs) fun t ht => ?_
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨hts, hc⟩
    have hsh := (content_iff hinj hE (S := 8 * i + s) (T := 8 * i + t) (by omega) (by omega)
      (by omega)).mp hc.symm
    obtain ⟨u, h1, h2⟩ := (N_row_shared hi hs ht).mp hsh
    have := OneRow.pairOf_uniq h1 h2 hts
    exact ⟨this.symm, by rw [this]; exact hts⟩
  · rintro ⟨rfl, hne⟩
    refine ⟨hne, ?_⟩
    obtain ⟨_, u, h1, h2⟩ := OneRow.pairOf_ne hne
    exact ((content_iff hinj hE (by omega) (by omega) (by omega)).mpr
      ((N_row_shared hi hs ht).mpr ⟨u, h1, h2⟩)).symm

/-! ## The boundary slots -/

lemma slotD_cfg {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) :
    slotD (intTab k E) (cfg G k rows) S =
      if (intTab k E).getD S 0 != 0 then [] else if pairK G k rows S == S then [S / 2]
      else if S < pairK G k rows S then [S / 2, pairK G k rows S / 2] else [] := by
  unfold slotD
  rw [partner_cfg hS]

lemma slotD_del {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) (h : (intTab k E).getD S 0 ≠ 0) :
    slotD (intTab k E) (cfg G k rows) S = [] := by
  rw [slotD_cfg hS, ite_eq_left (bne_iff_ne.mpr h)]

lemma slotD_single {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) (h0 : (intTab k E).getD S 0 = 0)
    (h1 : pairK G k rows S = S) : slotD (intTab k E) (cfg G k rows) S = [S / 2] := by
  rw [slotD_cfg hS, ite_eq_right (by rw [h0]; decide), ite_eq_left (beq_iff_eq.mpr h1)]

lemma slotD_pair {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) (h0 : (intTab k E).getD S 0 = 0)
    (h1 : S < pairK G k rows S) :
    slotD (intTab k E) (cfg G k rows) S = [S / 2, pairK G k rows S / 2] := by
  have h2 : pairK G k rows S ≠ S := by omega
  rw [slotD_cfg hS, ite_eq_right (by rw [h0]; decide), ite_eq_right (by rw [beq_iff_eq]; exact h2),
    ite_eq_left h1]

lemma slotD_back {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) (h0 : (intTab k E).getD S 0 = 0)
    (h1 : pairK G k rows S < S) : slotD (intTab k E) (cfg G k rows) S = [] := by
  have h2 : pairK G k rows S ≠ S := by omega
  have h3 : ¬ S < pairK G k rows S := by omega
  rw [slotD_cfg hS, ite_eq_right (by rw [h0]; decide), ite_eq_right (by rw [beq_iff_eq]; exact h2),
    ite_eq_right h3]

lemma slotD_ne_nil {E : List (ℕ × ℕ)} {S : ℕ} (hS : S < 8 * k) :
    slotD (intTab k E) (cfg G k rows) S ≠ [] ↔
      (intTab k E).getD S 0 = 0 ∧ S ≤ pairK G k rows S := by
  by_cases h0 : (intTab k E).getD S 0 = 0
  · rcases lt_trichotomy (pairK G k rows S) S with h | h | h
    · rw [slotD_back hS h0 h]
      exact ⟨fun hh => (hh rfl).elim, fun hh => absurd hh.2 (by omega)⟩
    · rw [slotD_single hS h0 h]
      exact ⟨fun _ => ⟨h0, by omega⟩, fun _ => List.cons_ne_nil _ _⟩
    · rw [slotD_pair hS h0 h]
      exact ⟨fun _ => ⟨h0, by omega⟩, fun _ => List.cons_ne_nil _ _⟩
  · rw [slotD_del hS h0]
    exact ⟨fun hh => (hh rfl).elim, fun hh => (h0 hh.1).elim⟩

lemma dkey_slotD (I p : List ℕ) (S : ℕ) : dkey (slotD I p S) = 0 ↔ slotD I p S = [] := by
  unfold slotD
  split_ifs <;> simp [dkey]

lemma perm_ins (x : ℕ) : ∀ l : List ℕ, (ins x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((perm_ins x ys).cons y).trans (List.Perm.swap x y ys)

lemma perm_isort : ∀ l : List ℕ, (isort l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (perm_ins x (isort xs)).trans ((perm_isort xs).cons x)

lemma filterMap_mod (c : ℕ → Bool) (d : ℕ → ℕ) : ∀ l : List ℕ, (∀ S ∈ l, S < 32) →
    (l.filterMap fun S => if c S then none else some (32 * d S + S)).map (· % 32) =
      l.filter fun S => !c S
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := filterMap_mod c d xs fun S hS => h S (List.mem_cons_of_mem _ hS)
    by_cases hc : c x
    · simp [hc, ih]
    · simp [hc, ih, Nat.mod_eq_of_lt hx]

lemma normSlots_perm (hk4 : k ≤ 4) (I p : List ℕ) :
    (normSlots k I p).Perm ((List.range (8 * k)).filter fun S => !(dkey (slotD I p S) == 0)) := by
  have h : (keyed k I p).map (· % 32) =
      (List.range (8 * k)).filter fun S => !(dkey (slotD I p S) == 0) := by
    rw [keyed_eq]
    exact filterMap_mod _ _ _ (fun S hS => by rw [List.mem_range] at hS; omega)
  unfold normSlots
  rw [← h]
  exact (perm_isort _).map _

lemma mem_normSlots (hk4 : k ≤ 4) {I p : List ℕ} {S : ℕ} :
    S ∈ normSlots k I p ↔ S < 8 * k ∧ slotD I p S ≠ [] := by
  rw [(normSlots_perm hk4 I p).mem_iff, List.mem_filter, List.mem_range]
  have hd := dkey_slotD I p S
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h3 => ?_⟩
    rw [hd.mpr h3] at h2
    simp at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : dkey (slotD I p S) ≠ 0 := fun h => h2 (hd.mp h)
    simpa using h3

lemma nodup_normSlots (hk4 : k ≤ 4) (I p : List ℕ) : (normSlots k I p).Nodup :=
  (normSlots_perm hk4 I p).nodup_iff.mpr (List.nodup_range.filter _)

lemma normD_getD {I p : List ℕ} {j : ℕ} (hj : j < (normSlots k I p).length) :
    (normD k I p).getD j [] = slotD I p (normSlots k I p)[j] := by
  simp [normD, List.getD_eq_getElem?_getD, hj]

lemma outV_some {D : Finset R} {v : Vertex R} {u : Vertex ↥(Dᶜ)} (h : outV D v = some u) :
    includeV u = v := by
  unfold outV at h
  by_cases hv : v.1 ∈ D
  · rw [dite_eq_left hv] at h
    cases h
  · rw [dite_eq_right hv] at h
    cases h
    rfl

lemma outV_includeV {D : Finset R} (u : Vertex ↥(Dᶜ)) : outV D (includeV u) = some u := by
  have hv : (includeV u).1 ∉ D := Finset.mem_compl.mp u.1.2
  unfold outV
  rw [dite_eq_right hv]
  rfl

lemma normF_eq {E : List (ℕ × ℕ)} {j : ℕ}
    (hj : j < (normSlots k (intTab k E) (cfg G k rows)).length) :
    normF G k rows E j =
      (N G k rows (normSlots k (intTab k E) (cfg G k rows))[j]).bind (outV (Dset k rows)) := by
  unfold normF
  rw [ite_eq_left hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

lemma normF_spec {E : List (ℕ × ℕ)} {j : ℕ} {u : Vertex ↥((Dset k rows)ᶜ)}
    (h : normF G k rows E j = some u) :
    ∃ hj : j < (normSlots k (intTab k E) (cfg G k rows)).length,
      N G k rows (normSlots k (intTab k E) (cfg G k rows))[j] = some (includeV u) := by
  by_cases hj : j < (normSlots k (intTab k E) (cfg G k rows)).length
  · refine ⟨hj, ?_⟩
    rw [normF_eq hj] at h
    obtain ⟨v, hv, hu⟩ := Option.bind_eq_some_iff.mp h
    rw [hv, outV_some hu]
  · unfold normF at h
    rw [ite_eq_right hj] at h
    cases h

/-- **The deleted rows realize the boundary of their configuration.** -/
theorem realizes_norm (hinj : RowsInj k rows) (hk4 : k ≤ 4) {E : List (ℕ × ℕ)}
    (hE : Describes G k rows E) :
    Realizes G (Dset k rows) (normB k E (intTab k E) (cfg G k rows)) rows (normF G k rows E) where
  card := card_Dset hinj
  rows_inj := hinj
  rows_mem := by
    intro r
    show r ∈ Dset k rows ↔ ∃ i < k, rows i = r
    unfold Dset
    simp
  f_inj := by
    intro i j u hi hj
    obtain ⟨hi', hNi⟩ := normF_spec hi
    obtain ⟨hj', hNj⟩ := normF_spec hj
    have hout : (includeV u).1 ∉ Dset k rows := Finset.mem_compl.mp u.1.2
    have mi := (mem_normSlots hk4).mp (List.getElem_mem hi')
    have mj := (mem_normSlots hk4).mp (List.getElem_mem hj')
    have li := ((slotD_ne_nil mi.1).mp mi.2).2
    have lj := ((slotD_ne_nil mj.1).mp mj.2).2
    have heq : (normSlots k (intTab k E) (cfg G k rows))[i] =
        (normSlots k (intTab k E) (cfg G k rows))[j] := by
      by_contra hne
      have e1 := pairK_shared hinj hout hNi hNj (Ne.symm hne)
      have e2 := pairK_shared hinj hout hNj hNi hne
      omega
    exact ((nodup_normSlots hk4 _ _).getElem_inj_iff).mp heq
  f_lt := by
    intro i u hi
    obtain ⟨hi', _⟩ := normF_spec hi
    show i < (normD k (intTab k E) (cfg G k rows)).length
    simpa [normD] using hi'
  f_adj := by
    intro j u hu a ha
    replace ha : a < 4 * k := ha
    obtain ⟨hj, hN⟩ := normF_spec hu
    show a ∈ (normD k (intTab k E) (cfg G k rows)).getD j [] ↔ _
    rw [normD_getD hj]
    have hSm := List.getElem_mem hj
    generalize (normSlots k (intTab k E) (cfg G k rows))[j] = S at hSm hN ⊢
    obtain ⟨hS8, hne⟩ := (mem_normSlots hk4).mp hSm
    obtain ⟨h0, hle⟩ := (slotD_ne_nil hS8).mp hne
    have hout : (includeV u).1 ∉ Dset k rows := Finset.mem_compl.mp u.1.2
    have back : ∀ T, N G k rows T = some (includeV u) → G.adj (includeV u) (lab rows (T / 2)) :=
      fun T hT => G.symm (N_adj hT).2
    have fwd :
        G.adj (includeV u) (lab rows a) → ∃ T, T / 2 = a ∧ N G k rows T = some (includeV u) :=
      fun h => exists_slot ha (G.symm h)
    have cases : ∀ T, N G k rows T = some (includeV u) → T = S ∨ T = pairK G k rows S := by
      intro T hT
      by_cases hTS : T = S
      · exact Or.inl hTS
      · exact Or.inr (pairK_shared hinj hout hN hT hTS).symm
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [slotD_pair hS8 h0 hlt]
      obtain ⟨_, v, _, h1, h2⟩ := pairK_ne (Nat.ne_of_gt hlt)
      rw [hN] at h1
      obtain rfl := Option.some_inj.mp h1
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact back S hN
        · exact back _ h2
      · intro hadj
        obtain ⟨T, hTa, hT⟩ := fwd hadj
        rcases cases T hT with rfl | rfl
        · exact Or.inl hTa.symm
        · exact Or.inr hTa.symm
    · rw [slotD_single hS8 h0 heq.symm, List.mem_singleton]
      constructor
      · rintro rfl
        exact back S hN
      · intro hadj
        obtain ⟨T, hTa, hT⟩ := fwd hadj
        rcases cases T hT with rfl | h
        · exact hTa.symm
        · rw [← heq] at h
          subst h
          exact hTa.symm
  cover := by
    intro u a ha hadj
    replace ha : a < 4 * k := ha
    have hout : (includeV u).1 ∉ Dset k rows := Finset.mem_compl.mp u.1.2
    obtain ⟨T, _, hT⟩ := exists_slot ha (G.symm hadj)
    have hT8 := N_lt hT
    have hT0 := entry_of_out hinj hE hout hT
    have ex :
        ∃ S, S ∈ normSlots k (intTab k E) (cfg G k rows) ∧ N G k rows S = some (includeV u) := by
      by_cases hle : T ≤ pairK G k rows T
      · exact ⟨T, (mem_normSlots hk4).mpr ⟨hT8, (slotD_ne_nil hT8).mpr ⟨hT0, hle⟩⟩, hT⟩
      · have hne : pairK G k rows T ≠ T := by omega
        obtain ⟨hP8, v, _, h1, h2⟩ := pairK_ne hne
        rw [hT] at h1
        obtain rfl := Option.some_inj.mp h1
        have hP0 := entry_of_out hinj hE hout h2
        refine ⟨pairK G k rows T,
          (mem_normSlots hk4).mpr ⟨hP8, (slotD_ne_nil hP8).mpr ⟨hP0, ?_⟩⟩, h2⟩
        rw [pairK_invol hinj]
        omega
    obtain ⟨S, hS, hN⟩ := ex
    obtain ⟨j, hj, hjS⟩ := List.getElem_of_mem hS
    refine ⟨j, ?_⟩
    rw [normF_eq hj, hjS, hN]
    exact outV_includeV u
  internal := by
    intro a ha a' ha' hadj
    have h := (hE a a' ha ha').mpr hadj
    unfold inE at h
    rw [List.any_eq_true] at h
    obtain ⟨⟨x, y⟩, he, hc⟩ := h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl he
    · exact Or.inr he
  forb := by
    intro e he
    simp [normB] at he

/-- A boundary index with two deleted neighbours carries an outside label. -/
theorem normF_pair (_hinj : RowsInj k rows) (hk4 : k ≤ 4) {E : List (ℕ × ℕ)}
    (_hE : Describes G k rows E) {j : ℕ}
    (h : ((normD k (intTab k E) (cfg G k rows)).getD j []).length = 2) :
    ∃ u, normF G k rows E j = some u := by
  have hj : j < (normSlots k (intTab k E) (cfg G k rows)).length := by
    by_contra hj
    have hn : (normD k (intTab k E) (cfg G k rows)).getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · simp only [normD, List.length_map]
        omega
    rw [hn] at h
    simp at h
  rw [normD_getD hj] at h
  have hSm := List.getElem_mem hj
  rw [normF_eq hj]
  generalize (normSlots k (intTab k E) (cfg G k rows))[j] = S at h hSm ⊢
  obtain ⟨hS8, hne⟩ := (mem_normSlots hk4).mp hSm
  obtain ⟨h0, _⟩ := (slotD_ne_nil hS8).mp hne
  have hP : pairK G k rows S ≠ S := by
    intro hP
    rw [slotD_single hS8 h0 hP] at h
    simp at h
  obtain ⟨_, v, hv, h1, _⟩ := pairK_ne hP
  rw [h1]
  refine ⟨(⟨v.1, Finset.mem_compl.mpr hv⟩, v.2), ?_⟩
  show outV (Dset k rows) v = _
  unfold outV
  rw [dite_eq_right hv]

/-! ## The actual internal conflicts -/

lemma mem_allPairs {e : ℕ × ℕ} :
    e ∈ allPairs k ↔ e.1 < 4 * k ∧ e.2 < 4 * k ∧ e.1 < e.2 ∧ e.1 / 4 ≠ e.2 / 4 := by
  obtain ⟨x, y⟩ := e
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hq⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hq⟩
  · rintro ⟨hx, hy, hxy, hq⟩
    exact ⟨x, hx, y, ⟨hy, hxy, hq⟩, rfl, rfl⟩

lemma nodup_allPairs (k : ℕ) : (allPairs k).Nodup := by
  unfold allPairs
  rw [List.nodup_flatMap]
  constructor
  · intro a _
    exact (List.nodup_range.filter _).map fun b b' h => (Prod.mk.inj h).2
  · refine List.pairwise_lt_range.imp fun {a a'} hlt => ?_
    intro e h1 h2
    rw [List.mem_map] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, he⟩ := h2
    have := congrArg Prod.fst he
    simp only at this
    omega

omit [Fintype R] in
theorem describes_actualE (_hinj : RowsInj k rows) : Describes G k rows (actualE G k rows) := by
  intro a b ha hb
  unfold inE
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨x, y⟩, he, hc⟩
    unfold actualE at he
    rw [List.mem_filter, decide_eq_true_eq] at he
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he.2
    · exact G.symm he.2
  · intro hadj
    have hq : a / 4 ≠ b / 4 := fun h => G.cross hadj (by
      show rows (a / 4) = rows (b / 4)
      rw [h])
    rcases Nat.lt_or_gt_of_ne (show a ≠ b by omega) with hab | hab
    · refine ⟨(a, b), ?_, by simp⟩
      unfold actualE
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_allPairs.mpr ⟨ha, hb, hab, hq⟩, hadj⟩
    · refine ⟨(b, a), ?_, by simp⟩
      unfold actualE
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_allPairs.mpr ⟨hb, ha, hab, Ne.symm hq⟩, G.symm hadj⟩

theorem actualE_deg (hinj : RowsInj k rows) (a : ℕ) : (actualE G k rows).countP (touch a) ≤ 2 := by
  rw [List.countP_eq_length_filter]
  have hmemL : ∀ e ∈ (actualE G k rows).filter (touch a), e ∈ allPairs k ∧
      G.adj (lab rows e.1) (lab rows e.2) ∧ (e.1 = a ∨ e.2 = a) := by
    intro e he
    rw [List.mem_filter] at he
    obtain ⟨he, ht⟩ := he
    unfold actualE at he
    rw [List.mem_filter, decide_eq_true_eq] at he
    simp only [touch, Bool.or_eq_true, beq_iff_eq] at ht
    exact ⟨he.1, he.2, ht⟩
  have hnd : ((actualE G k rows).filter (touch a)).Nodup :=
    ((nodup_allPairs k).filter _).filter _
  let o : ℕ × ℕ → ℕ := fun e => if e.1 = a then e.2 else e.1
  have hinjo : ∀ x ∈ (actualE G k rows).filter (touch a),
      ∀ y ∈ (actualE G k rows).filter (touch a),
      lab rows (o x) = lab rows (o y) → x = y := by
    rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy he
    obtain ⟨hxA, -, hxa⟩ := hmemL _ hx
    obtain ⟨hyA, -, hya⟩ := hmemL _ hy
    rw [mem_allPairs] at hxA hyA
    simp only at hxA hyA hxa hya
    have hox : o (x1, x2) < 4 * k := by
      simp only [o]
      split_ifs <;> omega
    have hoy : o (y1, y2) < 4 * k := by
      simp only [o]
      split_ifs <;> omega
    have := lab_inj hinj hox hoy he
    simp only [o] at this
    rw [Prod.mk.injEq]
    split_ifs at this <;> omega
  have hnd2 := hnd.map_on hinjo
  have hsub : (((actualE G k rows).filter (touch a)).map fun e => lab rows (o e)).toFinset ⊆
      Finset.univ.filter fun y => G.adj (lab rows a) y := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨e, he, rfl⟩ := hw
    obtain ⟨_, hadj, hea⟩ := hmemL e he
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [o]
    split_ifs with h
    · rw [← h]
      exact hadj
    · have h2 : e.2 = a := by tauto
      rw [← h2]
      exact G.symm hadj
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd2, List.length_map] at h1
  have h2 := OneRow.card_adj_le G (lab rows a)
  omega

end DegreeTwo.Cover
