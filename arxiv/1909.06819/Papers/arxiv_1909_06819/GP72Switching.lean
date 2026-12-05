module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Bagheri, Alireza Moghadamfar,
   Farzaneh Ramezani, "Concerning Some Properties of Signed Graphs Associated With Specific
   Graphs", arXiv:1909.06819 (v1), https://arxiv.org/abs/1909.06819v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.SimpleSwitching
public import PaperLib.Combinatorics.SignedGraph.SwitchingAction
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Switching Classes and Dihedral Orbits on `GP(7, 2)`

This module establishes the complete switching-class gauge fixing and dihedral orbit
classification for signed graphs on `GP(7, 2)` from Y. Bagheri, A. R. Moghaddamfar, and
F. Ramezani, *Concerning Some Properties of Signed Graphs Associated With Specific Graphs*
(`arXiv:1909.06819v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Exact switching-class count `card_switchingClass_gp72 : Nat.card (SwitchingClass ...) = 256`.
2. Spanning-tree gauge fixing `gp72GaugeSwitch` and the canonical bijection
   `gp72EquivFin256 : (generalizedPetersenGraph 7 2).SwitchingClass ≃ Fin 256`.
3. Computable 8-bit dihedral actions `gp72RotMask` (`gpShift 7 2 1`) and `gp72ReflMask`
   (`gpReflect 7 2`) on `Fin 256`, agreeing with the action on `SwitchingClass`.
4. The explicit 36 representatives `gp72Reps` / `gp72RepMasks`, together with the explicit
   switching-isomorphism collapse of the literal drawing `(30)` (`gp72Fig3Literal30`) to
   `0`-indexed `gp72Reps 14` (Figure 3 subfigure `(15)`).
5. Complete dihedral orbit partition (`Nat.card = 36`) under
   `Subgroup.closure {gpShift 7 2 1, gpReflect 7 2}`, exact orbit sizes `[1, 7, 7, ...]`, and the
   orbit size `14` of `gp72Fig3Literal30`.

## Main declarations

* `Papers.arxiv_1909_06819.card_edgeFinset_gp72`,
  `Papers.arxiv_1909_06819.card_switchingClass_gp72`.
* `Papers.arxiv_1909_06819.gp72GaugeSwitch`,
  `Papers.arxiv_1909_06819.gp72IsTreeNormalized`,
  `Papers.arxiv_1909_06819.gp72EquivFin256`.
* `Papers.arxiv_1909_06819.gp72RotMask`, `Papers.arxiv_1909_06819.gp72ReflMask`,
  `Papers.arxiv_1909_06819.gp72EquivFin256_smul_gpShift_one`,
  `Papers.arxiv_1909_06819.gp72EquivFin256_smul_gpReflect`.
* `Papers.arxiv_1909_06819.gp72Reps`, `Papers.arxiv_1909_06819.gp72Fig3Literal30`,
  `Papers.arxiv_1909_06819.gp72Fig3Literal30_isSwitchingIso_rep14`.
* `Papers.arxiv_1909_06819.gp72DihedralSubgroup`,
  `Papers.arxiv_1909_06819.gp72DihedralQuotientEquivFin36`,
  `Papers.arxiv_1909_06819.card_gp72DihedralQuotient`,
  `Papers.arxiv_1909_06819.gp72OrbitSizes`,
  `Papers.arxiv_1909_06819.card_orbit_gp72Reps`,
  `Papers.arxiv_1909_06819.list_card_orbit_gp72Reps`,
  `Papers.arxiv_1909_06819.card_orbit_gp72Fig3Literal30`.

## Source correspondence

From `main.tex` (`arXiv:1909.06819v1`), Section 4:

* Lines 492–498 and Figure 3 (lines 500–1491): `card_edgeFinset_gp72`,
  `card_switchingClass_gp72`, `gp72EquivFin256`, `gp72Reps`, `gp72Fig3Literal30`,
  `gp72DihedralQuotientEquivFin36`, `card_gp72DihedralQuotient`, `card_orbit_gp72Reps`,
  `list_card_orbit_gp72Reps`, `card_orbit_gp72Fig3Literal30`.

## Formalization Notes

See `README.md#formalization-notes`. In Figure 3 (`main.tex:1301-1326`), literal drawing `(30)`
(`gp72Fig3Literal30`) is switching isomorphic to `0`-indexed `gp72Reps 14` (Figure 3 `(15)`) of
orbit size `14`, while the omitted orbit of size `7` is realized by `0`-indexed `gp72Reps 29`.
-/

public section

namespace Papers.arxiv_1909_06819

open SimpleGraph

private lemma units_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

/-! ### 1. Cardinality and Edge Decomposition of `GP(7, 2)` -/

private lemma gp72_isRegularOfDegree :
    (generalizedPetersenGraph 7 2).IsRegularOfDegree 3 :=
  isRegularOfDegree_generalizedPetersenGraph (by decide) (by decide) (by decide)

/-- The generalized Petersen graph `GP(7, 2)` has `21` edges. -/
theorem card_edgeFinset_gp72 : (generalizedPetersenGraph 7 2).edgeFinset.card = 21 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (generalizedPetersenGraph 7 2)
  have hdeg : ∑ v : ZMod 7 ⊕ ZMod 7, (generalizedPetersenGraph 7 2).degree v = 42 := by
    simp [gp72_isRegularOfDegree _]
  omega

/-- There are `256` switching equivalence classes of signed graphs on `GP(7, 2)`. -/
theorem card_switchingClass_gp72 :
    Nat.card (SwitchingClass (generalizedPetersenGraph 7 2)) = 256 := by
  rw [card_switchingClass_of_connected (connected_generalizedPetersenGraph (k := 2) (by decide)),
    card_edgeFinset_gp72]
  have hcard : Fintype.card (ZMod 7 ⊕ ZMod 7) = 14 := by decide
  rw [hcard]
  decide

/-- The eight non-tree edges of `GP(7, 2)` outside the spanning tree given by the outer path
`0 - 1 - ... - 6` and the seven spokes: index `0` is `s(.inl 6, .inl 0)`, and index `1 + j`
(`j : Fin 7`) is `s(.inr j, .inr (j + 2))`. -/
@[expose]
def gp72NonTreeEdge (i : Fin 8) : (generalizedPetersenGraph 7 2).edgeSet :=
  Fin.cases
    ⟨s(.inl 6, .inl 0), (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (by decide)⟩
    (fun j : Fin 7 ↦
      ⟨s(.inr (j.val : ZMod 7), .inr ((j.val : ZMod 7) + 2)),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr
          (generalizedPetersenGraph_adj_inner_add (n := 7) (k := 2) (by decide) (by decide) _)⟩)
    i

/-- Definitional characterization of `gp72NonTreeEdge` at index `0`. -/
@[simp]
theorem gp72NonTreeEdge_zero :
    (gp72NonTreeEdge 0).1 = s(.inl (6 : ZMod 7), .inl 0) :=
  rfl

/-- Definitional characterization of `gp72NonTreeEdge` at index `j.succ`. -/
@[simp]
theorem gp72NonTreeEdge_succ (j : Fin 7) :
    (gp72NonTreeEdge j.succ).1 = s(.inr (j.val : ZMod 7), .inr ((j.val : ZMod 7) + 2)) :=
  rfl

private lemma gp72NonTreeEdge_val_inj :
    Function.Injective (fun i : Fin 8 ↦ (gp72NonTreeEdge i).1) := by
  intro i j
  revert i j
  decide

/-! ### 2. Spanning-Tree Gauge Fixing and `SwitchingClass (GP(7, 2)) ≃ Fin 256` -/

/-- Test whether bit `k` of `m : ℕ` is `1`. -/
@[expose]
def gp72Bit (m k : ℕ) : Bool :=
  decide ((m / 2 ^ k) % 2 = 1)

/-- Definitional unfolding of `gp72Bit`. -/
theorem gp72Bit_def (m k : ℕ) : gp72Bit m k = decide ((m / 2 ^ k) % 2 = 1) := rfl

/-- Pack an `n`-bit boolean vector into a natural number `< 2 ^ n`. -/
@[expose]
def gp72BitsToNat : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * gp72BitsToNat (fun i ↦ f i.succ)

/-- Bound `gp72BitsToNat f < 2 ^ n`. -/
theorem gp72BitsToNat_lt : ∀ {n : ℕ} (f : Fin n → Bool), gp72BitsToNat f < 2 ^ n
  | 0, _ => by simp [gp72BitsToNat]
  | n + 1, f => by
    have ih := gp72BitsToNat_lt (fun i ↦ f i.succ)
    dsimp [gp72BitsToNat]
    split_ifs <;> omega

private lemma gp72BitsToNat_bit :
    ∀ {n : ℕ} (f : Fin n → Bool) (k : Fin n), gp72Bit (gp72BitsToNat f) k.val = f k
  | 0, _, k => Fin.elim0 k
  | _ + 1, f, ⟨0, _⟩ => by
    dsimp [gp72BitsToNat, gp72Bit]
    cases f 0 <;> simp
  | _ + 1, f, ⟨k + 1, hk⟩ => by
    have ih := gp72BitsToNat_bit (fun i ↦ f i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    dsimp [gp72BitsToNat, gp72Bit] at ih ⊢
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : ((if f 0 then 1 else 0) + 2 * gp72BitsToNat (fun i ↦ f i.succ)) / 2 =
        gp72BitsToNat (fun i ↦ f i.succ) := by
      cases f 0 <;> simp; omega
    rw [hdiv]
    exact ih

private lemma gp72BitsToNat_of_bit :
    ∀ {n : ℕ} (m : ℕ), gp72BitsToNat (fun i : Fin n ↦ gp72Bit m i.val) = m % 2 ^ n
  | 0, m => by simp [gp72BitsToNat, Nat.mod_one]
  | n + 1, m => by
    have ih := gp72BitsToNat_of_bit (n := n) (m / 2)
    have hsucc : (fun i : Fin n ↦ gp72Bit m (i.val + 1)) =
        (fun i : Fin n ↦ gp72Bit (m / 2) i.val) := by
      funext i
      simp only [gp72Bit, pow_succ', ← Nat.div_div_eq_div_mul]
    dsimp [gp72BitsToNat]
    change (if gp72Bit m 0 then 1 else 0) +
        2 * gp72BitsToNat (fun i : Fin n ↦ gp72Bit m (i.val + 1)) = m % 2 ^ (n + 1)
    rw [hsucc, ih]
    have h0 : (if gp72Bit m 0 then 1 else 0) = m % 2 := by
      dsimp [gp72Bit]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
    rw [h0]
    have hdiv : m / (2 * 2 ^ n) = (m / 2) / 2 ^ n := by rw [← Nat.div_div_eq_div_mul]
    have h1 : 2 * (2 ^ n * ((m / 2) / 2 ^ n)) + m % (2 * 2 ^ n) = m := by
      rw [← mul_assoc, ← hdiv]
      exact Nat.div_add_mod m (2 * 2 ^ n)
    have h2 := Nat.div_add_mod (m / 2) (2 ^ n)
    have h3 := Nat.div_add_mod m 2
    have h4 : m % 2 < 2 := Nat.mod_lt m (by decide)
    have h5 : (m / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (pow_pos (by decide) n)
    have h6 : m % (2 * 2 ^ n) < 2 * 2 ^ n := Nat.mod_lt _ (by positivity)
    rw [pow_succ']
    omega

/-- Outer-rim adjacency `(.inl m, .inl (m + 1))` in `GP(7, 2)`. -/
theorem gp72OuterAdj (m : ℕ) :
    (generalizedPetersenGraph 7 2).Adj (.inl (m : ZMod 7)) (.inl ((m : ZMod 7) + 1)) :=
  generalizedPetersenGraph_adj_outer_add (n := 7) (k := 2) (by decide) _

/-- Cumulative edge-sign product along the outer path from `.inl 0` to `.inl m`. -/
@[expose]
def gp72OuterPathProd (sg : (generalizedPetersenGraph 7 2).SignedOn) : ℕ → ℤˣ
  | 0 => 1
  | m + 1 =>
    gp72OuterPathProd sg m *
      sg.sign ⟨s(.inl (m : ZMod 7), .inl ((m : ZMod 7) + 1)),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (gp72OuterAdj m)⟩

/-- Explicit gauge-fixing switching function on `GP(7, 2)` given by the product of edge signs
along the unique path from `.inl 0` in the spanning tree (outer path `0 - 1 - ... - 6` plus the
seven spokes). -/
@[expose]
def gp72GaugeSwitch (sg : (generalizedPetersenGraph 7 2).SignedOn) :
    (ZMod 7 ⊕ ZMod 7) → ℤˣ
  | .inl i => gp72OuterPathProd sg i.val
  | .inr i =>
    gp72OuterPathProd sg i.val *
      sg.sign ⟨s(.inl i, .inr i),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (generalizedPetersenGraph_adj_spoke i)⟩

/-- Definitional unfolding of `gp72GaugeSwitch` on `.inl i`. -/
@[simp]
theorem gp72GaugeSwitch_inl (sg : (generalizedPetersenGraph 7 2).SignedOn) (i : ZMod 7) :
    gp72GaugeSwitch sg (.inl i) = gp72OuterPathProd sg i.val := rfl

/-- Definitional unfolding of `gp72GaugeSwitch` on `.inr i`. -/
@[simp]
theorem gp72GaugeSwitch_inr (sg : (generalizedPetersenGraph 7 2).SignedOn) (i : ZMod 7) :
    gp72GaugeSwitch sg (.inr i) =
      gp72OuterPathProd sg i.val *
        sg.sign ⟨s(.inl i, .inr i),
          (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (generalizedPetersenGraph_adj_spoke i)⟩ :=
  rfl

/-- At the root `.inl 0`, `gp72GaugeSwitch` evaluates to `1`. -/
theorem gp72GaugeSwitch_inl_zero (sg : (generalizedPetersenGraph 7 2).SignedOn) :
    gp72GaugeSwitch sg (.inl 0) = 1 := rfl

/-- Predicate expressing that `sg : (generalizedPetersenGraph 7 2).SignedOn` takes sign `1` on
every edge of the spanning tree (the `6` outer path edges `.inl j ~ .inl (j + 1)` for
`j : Fin 6` and the `7` spokes `.inl i ~ .inr i`). -/
@[expose]
def gp72IsTreeNormalized (sg : (generalizedPetersenGraph 7 2).SignedOn) : Prop :=
  (∀ j : Fin 6, sg.sign ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)),
    (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (gp72OuterAdj j.val)⟩ = 1) ∧
  (∀ i : ZMod 7, sg.sign ⟨s(.inl i, .inr i),
    (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (generalizedPetersenGraph_adj_spoke i)⟩ = 1)

/-- Definitional unfolding of `gp72IsTreeNormalized`. -/
theorem gp72IsTreeNormalized_def (sg : (generalizedPetersenGraph 7 2).SignedOn) :
    gp72IsTreeNormalized sg ↔
      (∀ j : Fin 6, sg.sign ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (gp72OuterAdj j.val)⟩ = 1) ∧
      (∀ i : ZMod 7, sg.sign ⟨s(.inl i, .inr i),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr
          (generalizedPetersenGraph_adj_spoke i)⟩ = 1) :=
  Iff.rfl

private lemma zmod7_val_natCast_add_one {j : Fin 6} :
    ((j.val : ZMod 7) + 1).val = j.val + 1 := by
  have hj : j.val < 6 := j.isLt
  have hcast : (j.val : ZMod 7) + 1 = ((j.val + 1 : ℕ) : ZMod 7) := by push_cast; rfl
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod7_val_natCast {j : Fin 6} :
    (j.val : ZMod 7).val = j.val :=
  ZMod.val_natCast_of_lt (by omega)

/-- Switching `sg` by `gp72GaugeSwitch sg` makes all `13` spanning-tree edges positive. -/
theorem gp72IsTreeNormalized_switch_gauge (sg : (generalizedPetersenGraph 7 2).SignedOn) :
    gp72IsTreeNormalized (sg.switch (gp72GaugeSwitch sg)) := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [SignedOn.switch_sign_mk sg (gp72GaugeSwitch sg) (gp72OuterAdj j.val)]
    simp only [gp72GaugeSwitch_inl]
    rw [zmod7_val_natCast, zmod7_val_natCast_add_one]
    dsimp [gp72OuterPathProd]
    calc gp72OuterPathProd sg j.val *
          sg.sign ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)), _⟩ *
          (gp72OuterPathProd sg j.val *
            sg.sign ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)), _⟩)
        = (gp72OuterPathProd sg j.val * gp72OuterPathProd sg j.val) *
            (sg.sign ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)), _⟩ *
              sg.sign ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)), _⟩) := by ac_rfl
      _ = 1 := by simp
  · rw [SignedOn.switch_sign_mk sg (gp72GaugeSwitch sg) (generalizedPetersenGraph_adj_spoke i)]
    simp only [gp72GaugeSwitch_inl, gp72GaugeSwitch_inr]
    calc gp72OuterPathProd sg i.val *
          sg.sign ⟨s(.inl i, .inr i), _⟩ *
          (gp72OuterPathProd sg i.val * sg.sign ⟨s(.inl i, .inr i), _⟩)
        = (gp72OuterPathProd sg i.val * gp72OuterPathProd sg i.val) *
            (sg.sign ⟨s(.inl i, .inr i), _⟩ * sg.sign ⟨s(.inl i, .inr i), _⟩) := by ac_rfl
      _ = 1 := by simp

private lemma gp72OuterPathProd_eq_one_of_isTreeNormalized
    {sg : (generalizedPetersenGraph 7 2).SignedOn} (h : gp72IsTreeNormalized sg) :
    ∀ m : ℕ, m ≤ 6 → gp72OuterPathProd sg m = 1
  | 0, _ => rfl
  | m + 1, hm => by
    have ihm := gp72OuterPathProd_eq_one_of_isTreeNormalized h m (by omega)
    have hstep := h.1 ⟨m, by omega⟩
    dsimp [gp72OuterPathProd]
    rw [ihm, hstep, one_mul]

/-- If `sg` is tree-normalized, then `gp72GaugeSwitch sg = 1`. -/
theorem gp72GaugeSwitch_eq_one_of_isTreeNormalized
    {sg : (generalizedPetersenGraph 7 2).SignedOn} (h : gp72IsTreeNormalized sg) :
    gp72GaugeSwitch sg = 1 := by
  funext v
  rcases v with i | i
  · have hi : i.val ≤ 6 := Nat.le_of_lt_succ i.isLt
    simp [gp72OuterPathProd_eq_one_of_isTreeNormalized h i.val hi]
  · have hi : i.val ≤ 6 := Nat.le_of_lt_succ i.isLt
    simp [gp72OuterPathProd_eq_one_of_isTreeNormalized h i.val hi, h.2 i]

/-- Two tree-normalized signed graphs on `GP(7, 2)` are switching-equivalent if and only if they
are equal. -/
theorem isSwitchingEquiv_iff_eq_of_isTreeNormalized
    {sg₁ sg₂ : (generalizedPetersenGraph 7 2).SignedOn}
    (h₁ : gp72IsTreeNormalized sg₁) (h₂ : gp72IsTreeNormalized sg₂) :
    SignedOn.IsSwitchingEquiv sg₁ sg₂ ↔ sg₁ = sg₂ := by
  refine ⟨?_, fun h ↦ h ▸ SignedOn.isSwitchingEquiv_refl sg₁⟩
  rintro ⟨θ, rfl⟩
  have hstep : ∀ j : Fin 6, θ (.inl ((j.val : ZMod 7) + 1)) = θ (.inl (j.val : ZMod 7)) := by
    intro j
    have hs := h₂.1 j
    rw [SignedOn.switch_sign_mk sg₁ θ (gp72OuterAdj j.val), h₁.1 j, mul_one] at hs
    calc θ (.inl ((j.val : ZMod 7) + 1))
        = (θ (.inl (j.val : ZMod 7)) * θ (.inl (j.val : ZMod 7))) *
            θ (.inl ((j.val : ZMod 7) + 1)) := by rw [units_mul_self, one_mul]
      _ = θ (.inl (j.val : ZMod 7)) *
            (θ (.inl (j.val : ZMod 7)) * θ (.inl ((j.val : ZMod 7) + 1))) := by ac_rfl
      _ = θ (.inl (j.val : ZMod 7)) := by rw [hs, mul_one]
  have hout : ∀ m : ℕ, m ≤ 6 → θ (.inl (m : ZMod 7)) = θ (.inl 0) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      have hj := hstep ⟨m, by omega⟩
      have hcast : ((m + 1 : ℕ) : ZMod 7) = (m : ZMod 7) + 1 := by push_cast; rfl
      rw [hcast, hj, ihm]
  have hinl : ∀ i : ZMod 7, θ (.inl i) = θ (.inl 0) := fun i ↦ by
    have hi : i.val ≤ 6 := Nat.le_of_lt_succ i.isLt
    have hval := hout i.val hi
    simpa [ZMod.natCast_zmod_val] using hval
  have hinr : ∀ i : ZMod 7, θ (.inr i) = θ (.inl 0) := fun i ↦ by
    have hs := h₂.2 i
    rw [SignedOn.switch_sign_mk sg₁ θ (generalizedPetersenGraph_adj_spoke i),
      h₁.2 i, mul_one, hinl i] at hs
    calc θ (.inr i)
        = (θ (.inl 0) * θ (.inl 0)) * θ (.inr i) := by rw [units_mul_self, one_mul]
      _ = θ (.inl 0) * (θ (.inl 0) * θ (.inr i)) := by ac_rfl
      _ = θ (.inl 0) := by rw [hs, mul_one]
  rcases Int.units_eq_one_or (θ (.inl 0)) with h0 | h0
  · have hθ : θ = 1 := funext fun v ↦ by
      rcases v with i | i <;> [exact (hinl i).trans h0; exact (hinr i).trans h0]
    rw [hθ, SignedOn.switch_one]
  · have hθ : θ = -1 := funext fun v ↦ by
      rcases v with i | i <;> [exact (hinl i).trans h0; exact (hinr i).trans h0]
    rw [hθ, SignedOn.switch_neg, SignedOn.switch_one]

/-- The finite set of negative non-tree edges of `GP(7, 2)` encoded by `m : Fin 256`. -/
@[expose]
def gp72MaskToFinset (m : Fin 256) : Finset (Sym2 (ZMod 7 ⊕ ZMod 7)) :=
  (Finset.univ.filter (fun i : Fin 8 ↦ gp72Bit m.val i.val)).image
    (fun i ↦ (gp72NonTreeEdge i).1)

/-- The canonical tree-normalized signed graph on `GP(7, 2)` encoded by `m : Fin 256`. -/
@[expose]
def gp72MaskToSigned (m : Fin 256) : (generalizedPetersenGraph 7 2).SignedOn :=
  SignedOn.ofNegFinset (generalizedPetersenGraph 7 2) (gp72MaskToFinset m)

/-- Definitional unfolding of `gp72MaskToSigned`. -/
theorem gp72MaskToSigned_def (m : Fin 256) :
    gp72MaskToSigned m =
      SignedOn.ofNegFinset (generalizedPetersenGraph 7 2) (gp72MaskToFinset m) :=
  rfl

private lemma mem_gp72MaskToFinset_nonTree (m : Fin 256) (i : Fin 8) :
    (gp72NonTreeEdge i).1 ∈ gp72MaskToFinset m ↔ gp72Bit m.val i.val = true := by
  simp only [gp72MaskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk, hkeq⟩ ↦ gp72NonTreeEdge_val_inj hkeq ▸ hk, fun hm ↦ ⟨i, hm, rfl⟩⟩

private lemma gp72NonTreeEdge_ne_outer_tree (k : Fin 8) (j : Fin 6) :
    (gp72NonTreeEdge k).1 ≠ s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)) := by
  revert k j
  decide

private lemma gp72NonTreeEdge_ne_spoke (k : Fin 8) (i : ZMod 7) :
    (gp72NonTreeEdge k).1 ≠ s(.inl i, .inr i) := by
  revert k i
  decide

/-- Every canonical representative `gp72MaskToSigned m` is tree-normalized. -/
theorem gp72IsTreeNormalized_maskToSigned (m : Fin 256) :
    gp72IsTreeNormalized (gp72MaskToSigned m) := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hnot : s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)) ∉ gp72MaskToFinset m := by
      simp only [gp72MaskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨k, _, hkeq⟩
      exact gp72NonTreeEdge_ne_outer_tree k j hkeq
    simp [gp72MaskToSigned_def, hnot]
  · have hnot : s(.inl i, .inr i) ∉ gp72MaskToFinset m := by
      simp only [gp72MaskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨k, _, hkeq⟩
      exact gp72NonTreeEdge_ne_spoke k i hkeq
    simp [gp72MaskToSigned_def, hnot]

/-- Sign of `gp72MaskToSigned m` on non-tree edge `gp72NonTreeEdge i`. -/
@[simp]
theorem gp72MaskToSigned_sign_nonTree (m : Fin 256) (i : Fin 8) :
    (gp72MaskToSigned m).sign (gp72NonTreeEdge i) =
      if gp72Bit m.val i.val then -1 else 1 := by
  simp [gp72MaskToSigned_def, mem_gp72MaskToFinset_nonTree]

/-- Extract the 8-bit gauge-fixed mask `Fin 256` from any
`sg : (generalizedPetersenGraph 7 2).SignedOn`. -/
@[expose]
def gp72SignedToMask (sg : (generalizedPetersenGraph 7 2).SignedOn) : Fin 256 :=
  ⟨gp72BitsToNat (fun i : Fin 8 ↦
      decide ((sg.switch (gp72GaugeSwitch sg)).sign (gp72NonTreeEdge i) = -1)),
    gp72BitsToNat_lt _⟩

/-- Definitional unfolding of `gp72SignedToMask`. -/
theorem gp72SignedToMask_def (sg : (generalizedPetersenGraph 7 2).SignedOn) :
    gp72SignedToMask sg =
      ⟨gp72BitsToNat (fun i : Fin 8 ↦
          decide ((sg.switch (gp72GaugeSwitch sg)).sign (gp72NonTreeEdge i) = -1)),
        gp72BitsToNat_lt _⟩ :=
  rfl

/-- Left inverse: `gp72SignedToMask (gp72MaskToSigned m) = m`. -/
@[simp]
theorem gp72SignedToMask_maskToSigned (m : Fin 256) :
    gp72SignedToMask (gp72MaskToSigned m) = m := by
  ext
  simp only [gp72SignedToMask_def]
  have hnorm := gp72IsTreeNormalized_maskToSigned m
  have hsw : (gp72MaskToSigned m).switch (gp72GaugeSwitch (gp72MaskToSigned m)) =
      gp72MaskToSigned m := by
    rw [gp72GaugeSwitch_eq_one_of_isTreeNormalized hnorm, SignedOn.switch_one]
  have hbits : (fun i : Fin 8 ↦
      decide (((gp72MaskToSigned m).switch (gp72GaugeSwitch (gp72MaskToSigned m))).sign
        (gp72NonTreeEdge i) = -1)) = (fun i : Fin 8 ↦ gp72Bit m.val i.val) := by
    funext i
    rw [hsw, gp72MaskToSigned_sign_nonTree]
    cases gp72Bit m.val i.val <;> decide
  have hlt : m.val < 2 ^ 8 := m.isLt
  rw [hbits, gp72BitsToNat_of_bit, Nat.mod_eq_of_lt hlt]

private lemma gp72_outer_edge_dichotomy (i j : ZMod 7)
    (hadj : (generalizedPetersenGraph 7 2).Adj (.inl i) (.inl j)) :
    (∃ t : Fin 6, s((Sum.inl i : ZMod 7 ⊕ ZMod 7), Sum.inl j) =
      s(Sum.inl (t.val : ZMod 7), Sum.inl ((t.val : ZMod 7) + 1))) ∨
    (∃ k : Fin 8,
      s((Sum.inl i : ZMod 7 ⊕ ZMod 7), Sum.inl j) = (gp72NonTreeEdge k).1) := by
  revert i j hadj
  decide

private lemma gp72_inner_edge_dichotomy (i j : ZMod 7)
    (hadj : (generalizedPetersenGraph 7 2).Adj (.inr i) (.inr j)) :
    ∃ k : Fin 8, s(Sum.inr i, Sum.inr j) = (gp72NonTreeEdge k).1 := by
  revert i j hadj
  decide

private lemma gp72_edge_eq_tree_or_nonTree (e : (generalizedPetersenGraph 7 2).edgeSet) :
    (∃ j : Fin 6, e.1 = s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1))) ∨
    (∃ i : ZMod 7, e.1 = s(.inl i, .inr i)) ∨
    (∃ k : Fin 8, e.1 = (gp72NonTreeEdge k).1) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : (generalizedPetersenGraph 7 2).Adj u v :=
      (generalizedPetersenGraph 7 2).mem_edgeSet.mp he
    rcases u with i | i <;> rcases v with j | j
    · rcases gp72_outer_edge_dichotomy i j hadj with ht | hk
      · exact Or.inl ht
      · exact Or.inr (Or.inr hk)
    · rw [generalizedPetersenGraph_adj_inl_inr] at hadj
      subst hadj
      exact Or.inr (Or.inl ⟨i, rfl⟩)
    · rw [generalizedPetersenGraph_adj_inr_inl] at hadj
      subst hadj
      exact Or.inr (Or.inl ⟨i, Sym2.eq_swap⟩)
    · exact Or.inr (Or.inr (gp72_inner_edge_dichotomy i j hadj))

private lemma eq_of_isTreeNormalized_and_nonTree_eq
    {sg₁ sg₂ : (generalizedPetersenGraph 7 2).SignedOn}
    (h₁ : gp72IsTreeNormalized sg₁) (h₂ : gp72IsTreeNormalized sg₂)
    (hnt : ∀ k : Fin 8, sg₁.sign (gp72NonTreeEdge k) = sg₂.sign (gp72NonTreeEdge k)) :
    sg₁ = sg₂ := by
  refine SignedOn.ext (funext fun e ↦ ?_)
  rcases gp72_edge_eq_tree_or_nonTree e with ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨k, hk⟩
  · have he₁ : e = ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (gp72OuterAdj j.val)⟩ := Subtype.ext hj
    rw [he₁, h₁.1 j, h₂.1 j]
  · have he₁ : e = ⟨s(.inl i, .inr i),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (generalizedPetersenGraph_adj_spoke i)⟩ :=
      Subtype.ext hi
    rw [he₁, h₁.2 i, h₂.2 i]
  · have he₁ : e = gp72NonTreeEdge k := Subtype.ext hk
    rw [he₁, hnt k]

/-- Every `sg : (generalizedPetersenGraph 7 2).SignedOn` is switching equivalent to
`gp72MaskToSigned (gp72SignedToMask sg)`. -/
theorem isSwitchingEquiv_maskToSigned_signedToMask
    (sg : (generalizedPetersenGraph 7 2).SignedOn) :
    SignedOn.IsSwitchingEquiv sg (gp72MaskToSigned (gp72SignedToMask sg)) := by
  have hfix : sg.switch (gp72GaugeSwitch sg) = gp72MaskToSigned (gp72SignedToMask sg) := by
    refine eq_of_isTreeNormalized_and_nonTree_eq (gp72IsTreeNormalized_switch_gauge sg)
      (gp72IsTreeNormalized_maskToSigned _) fun k ↦ ?_
    rw [gp72MaskToSigned_sign_nonTree, gp72SignedToMask_def]
    dsimp only
    rw [gp72BitsToNat_bit]
    rcases Int.units_eq_one_or ((sg.switch (gp72GaugeSwitch sg)).sign (gp72NonTreeEdge k)) with
      hs | hs <;> simp [hs]
  exact ⟨gp72GaugeSwitch sg, hfix.symm⟩

/-- Switching-equivalent signed graphs on `GP(7, 2)` have the same `gp72SignedToMask`. -/
theorem gp72SignedToMask_eq_of_isSwitchingEquiv
    {sg₁ sg₂ : (generalizedPetersenGraph 7 2).SignedOn} (h : SignedOn.IsSwitchingEquiv sg₁ sg₂) :
    gp72SignedToMask sg₁ = gp72SignedToMask sg₂ := by
  have heq : SignedOn.IsSwitchingEquiv (sg₁.switch (gp72GaugeSwitch sg₁))
      (sg₂.switch (gp72GaugeSwitch sg₂)) :=
    SignedOn.isSwitchingEquiv_trans (SignedOn.isSwitchingEquiv_symm ⟨gp72GaugeSwitch sg₁, rfl⟩)
      (SignedOn.isSwitchingEquiv_trans h ⟨gp72GaugeSwitch sg₂, rfl⟩)
  have hsame : sg₁.switch (gp72GaugeSwitch sg₁) = sg₂.switch (gp72GaugeSwitch sg₂) :=
    (isSwitchingEquiv_iff_eq_of_isTreeNormalized (gp72IsTreeNormalized_switch_gauge sg₁)
      (gp72IsTreeNormalized_switch_gauge sg₂)).mp heq
  ext
  simp only [gp72SignedToMask_def]
  rw [hsame]

/-- Canonical gauge-fixing equivalence between `SwitchingClass (generalizedPetersenGraph 7 2)` and
`Fin 256`. -/
@[expose]
def gp72EquivFin256 : (generalizedPetersenGraph 7 2).SwitchingClass ≃ Fin 256 where
  toFun := Quotient.lift gp72SignedToMask fun _ _ h ↦ gp72SignedToMask_eq_of_isSwitchingEquiv h
  invFun m := ⟦gp72MaskToSigned m⟧
  left_inv c := Quotient.inductionOn c fun sg ↦
    Quotient.sound
      (SignedOn.isSwitchingEquiv_symm (isSwitchingEquiv_maskToSigned_signedToMask sg))
  right_inv := gp72SignedToMask_maskToSigned

/-- Evaluation of `gp72EquivFin256` on a quotient class `⟦sg⟧`. -/
theorem gp72EquivFin256_mk (sg : (generalizedPetersenGraph 7 2).SignedOn) :
    gp72EquivFin256 ⟦sg⟧ = gp72SignedToMask sg := rfl

/-- Evaluation of `gp72EquivFin256.symm` on an 8-bit mask `m : Fin 256`. -/
@[simp]
theorem gp72EquivFin256_symm_apply (m : Fin 256) :
    gp72EquivFin256.symm m = ⟦gp72MaskToSigned m⟧ := rfl

/-! ### 3. Computable Dihedral Action on `Fin 256` -/

/-- Bitwise action of rotation `gpShift 7 2 1` on an 8-bit gauge-fixed mask. -/
@[expose]
def gp72RotBits (m : Fin 256) : Fin 8 → Bool
  | ⟨0, _⟩ => gp72Bit m.val 0
  | ⟨1, _⟩ => xor (gp72Bit m.val 7) (gp72Bit m.val 0)
  | ⟨2, _⟩ => gp72Bit m.val 1
  | ⟨3, _⟩ => gp72Bit m.val 2
  | ⟨4, _⟩ => gp72Bit m.val 3
  | ⟨5, _⟩ => gp72Bit m.val 4
  | ⟨6, _⟩ => xor (gp72Bit m.val 5) (gp72Bit m.val 0)
  | ⟨7, _⟩ => gp72Bit m.val 6

/-- The `Fin 256` gauge-fixed action induced by one-step rotation `gpShift 7 2 1`. -/
@[expose]
def gp72RotMask (m : Fin 256) : Fin 256 :=
  ⟨gp72BitsToNat (gp72RotBits m), gp72BitsToNat_lt _⟩

/-- Definitional unfolding of `gp72RotMask`. -/
theorem gp72RotMask_def (m : Fin 256) :
    gp72RotMask m = ⟨gp72BitsToNat (gp72RotBits m), gp72BitsToNat_lt _⟩ := rfl

private lemma gp72RotMask_bit (m : Fin 256) (k : Fin 8) :
    gp72Bit (gp72RotMask m).val k.val = gp72RotBits m k := by
  dsimp [gp72RotMask]
  exact gp72BitsToNat_bit (gp72RotBits m) k

/-- Bitwise action of reflection `gpReflect 7 2` on an 8-bit gauge-fixed mask. -/
@[expose]
def gp72ReflBits (m : Fin 256) : Fin 8 → Bool
  | ⟨0, _⟩ => gp72Bit m.val 0
  | ⟨1, _⟩ => xor (gp72Bit m.val 6) (gp72Bit m.val 0)
  | ⟨2, _⟩ => gp72Bit m.val 5
  | ⟨3, _⟩ => gp72Bit m.val 4
  | ⟨4, _⟩ => gp72Bit m.val 3
  | ⟨5, _⟩ => gp72Bit m.val 2
  | ⟨6, _⟩ => xor (gp72Bit m.val 1) (gp72Bit m.val 0)
  | ⟨7, _⟩ => gp72Bit m.val 7

/-- The `Fin 256` gauge-fixed action induced by dihedral reflection `gpReflect 7 2`. -/
@[expose]
def gp72ReflMask (m : Fin 256) : Fin 256 :=
  ⟨gp72BitsToNat (gp72ReflBits m), gp72BitsToNat_lt _⟩

/-- Definitional unfolding of `gp72ReflMask`. -/
theorem gp72ReflMask_def (m : Fin 256) :
    gp72ReflMask m = ⟨gp72BitsToNat (gp72ReflBits m), gp72BitsToNat_lt _⟩ := rfl

private lemma gp72ReflMask_bit (m : Fin 256) (k : Fin 8) :
    gp72Bit (gp72ReflMask m).val k.val = gp72ReflBits m k := by
  dsimp [gp72ReflMask]
  exact gp72BitsToNat_bit (gp72ReflBits m) k

private def gp72Bit0Switch (m : Fin 256) : (ZMod 7 ⊕ ZMod 7) → ℤˣ
  | .inl i => if i == 0 then 1 else if gp72Bit m.val 0 then -1 else 1
  | .inr i => if i == 0 then 1 else if gp72Bit m.val 0 then -1 else 1

private lemma gp72MaskToSigned_sign_eq_of_nonTree (m : Fin 256) (k : Fin 8)
    {e : (generalizedPetersenGraph 7 2).edgeSet} (he : e.1 = (gp72NonTreeEdge k).1) :
    (gp72MaskToSigned m).sign e = if gp72Bit m.val k.val then -1 else 1 := by
  have he' : e = gp72NonTreeEdge k := Subtype.ext he
  rw [he', gp72MaskToSigned_sign_nonTree]

private lemma gp72MaskToSigned_sign_nonTree_val (m : Fin 256) (k : Fin 8) (kv : ℕ)
    (hkv : k.val = kv) {e : (generalizedPetersenGraph 7 2).edgeSet}
    (he : e.1 = (gp72NonTreeEdge k).1) :
    (gp72MaskToSigned m).sign e = if gp72Bit m.val kv then -1 else 1 := by
  rw [gp72MaskToSigned_sign_eq_of_nonTree m k he, hkv]

private lemma gp72MaskToSigned_sign_outer_tree_of_eq (m : Fin 256)
    {e : (generalizedPetersenGraph 7 2).edgeSet}
    (he : ∃ j : Fin 6, e.1 = s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1))) :
    (gp72MaskToSigned m).sign e = 1 := by
  rcases he with ⟨j, hj⟩
  have he' : e = ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)),
      (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (gp72OuterAdj j.val)⟩ := Subtype.ext hj
  rw [he']
  exact (gp72IsTreeNormalized_maskToSigned m).1 j

private lemma gp72MaskToSigned_sign_spoke_of_eq (m : Fin 256)
    {e : (generalizedPetersenGraph 7 2).edgeSet}
    (he : ∃ i : ZMod 7, e.1 = s(.inl i, .inr i)) :
    (gp72MaskToSigned m).sign e = 1 := by
  rcases he with ⟨i, hi⟩
  have he' : e = ⟨s(.inl i, .inr i),
      (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (generalizedPetersenGraph_adj_spoke i)⟩ :=
    Subtype.ext hi
  rw [he']
  exact (gp72IsTreeNormalized_maskToSigned m).2 i

private lemma units_if_mul_self (b : Bool) :
    (if b then (-1 : ℤˣ) else 1) * (if b then -1 else 1) = 1 := by
  cases b <;> decide

private lemma units_if_mul_if (a b : Bool) :
    (if a then (-1 : ℤˣ) else 1) * (if b then -1 else 1) =
      if xor a b then -1 else 1 := by
  cases a <;> cases b <;> decide

private lemma switch_smul_sign_eq
    (φ : generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
    (sg : (generalizedPetersenGraph 7 2).SignedOn) (θ : ZMod 7 ⊕ ZMod 7 → ℤˣ)
    {u v : ZMod 7 ⊕ ZMod 7} (huv : (generalizedPetersenGraph 7 2).Adj u v)
    {e : (generalizedPetersenGraph 7 2).edgeSet} (he : e.1 = s(u, v)) :
    ((φ • sg).switch θ).sign e =
      θ u * sg.sign ⟨s(φ.symm u, φ.symm v),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (φ.symm.map_adj_iff.mpr huv)⟩ * θ v := by
  have he' : e = ⟨s(u, v), (generalizedPetersenGraph 7 2).mem_edgeSet.mpr huv⟩ := Subtype.ext he
  rw [he', SignedOn.switch_sign_mk _ _ huv, SignedOn.smul_sign_mk _ _ huv]

private lemma gp72_smul_shift_one_switch (m : Fin 256) :
    (gpShift 7 2 1 • gp72MaskToSigned m).switch (gp72Bit0Switch m) =
      gp72MaskToSigned (gp72RotMask m) := by
  refine SignedOn.ext (funext fun e ↦ ?_)
  rcases gp72_edge_eq_tree_or_nonTree e with ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨k, hk⟩
  · have he : e = ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (gp72OuterAdj j.val)⟩ := Subtype.ext hj
    rw [he, SignedOn.switch_sign_mk _ _ (gp72OuterAdj j.val),
      SignedOn.smul_sign_mk _ _ (gp72OuterAdj j.val),
      (gp72IsTreeNormalized_maskToSigned (gp72RotMask m)).1 j]
    simp only [gpShift_symm, gpShift_apply_inl]
    fin_cases j <;> dsimp only
    · rw [gp72MaskToSigned_sign_eq_of_nonTree m 0 (by decide)]
      simp only [gp72Bit0Switch, Fin.val_zero]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h | h <;> simp only [h] <;> decide
    all_goals
      rw [gp72MaskToSigned_sign_outer_tree_of_eq m (by decide)]
      simp only [gp72Bit0Switch]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h | h <;> simp only [h] <;> decide
  · have he : e = ⟨s(.inl i, .inr i),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (generalizedPetersenGraph_adj_spoke i)⟩ :=
      Subtype.ext hi
    rw [he, SignedOn.switch_sign_mk _ _ (generalizedPetersenGraph_adj_spoke i),
      SignedOn.smul_sign_mk _ _ (generalizedPetersenGraph_adj_spoke i),
      (gp72IsTreeNormalized_maskToSigned (gp72RotMask m)).2 i]
    simp only [gpShift_symm, gpShift_apply_inl, gpShift_apply_inr]
    fin_cases i <;> dsimp only <;>
      · rw [gp72MaskToSigned_sign_spoke_of_eq m (by decide)]
        simp only [gp72Bit0Switch]
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h | h <;>
          simp only [h] <;> decide
  · have he : e = gp72NonTreeEdge k := Subtype.ext hk
    rw [he, gp72MaskToSigned_sign_nonTree, gp72RotMask_bit]
    fin_cases k <;> dsimp only
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨0, by decide⟩).1 = s(.inl (6 : ZMod 7), .inl 0))]
      simp only [gpShift_symm, gpShift_apply_inl]
      rw [gp72MaskToSigned_sign_outer_tree_of_eq m (by decide)]
      simp only [gp72Bit0Switch, gp72RotBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h | h <;> simp only [h] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨1, by decide⟩).1 = s(.inr (0 : ZMod 7), .inr 2))]
      simp only [gpShift_symm, gpShift_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 7 7 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72RotBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 7) with h7 | h7 <;>
        simp only [h0, h7] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨2, by decide⟩).1 = s(.inr (1 : ZMod 7), .inr 3))]
      simp only [gpShift_symm, gpShift_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 1 1 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72RotBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 1) with h1 | h1 <;>
        simp only [h0, h1] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨3, by decide⟩).1 = s(.inr (2 : ZMod 7), .inr 4))]
      simp only [gpShift_symm, gpShift_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 2 2 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72RotBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 2) with h2 | h2 <;>
        simp only [h0, h2] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨4, by decide⟩).1 = s(.inr (3 : ZMod 7), .inr 5))]
      simp only [gpShift_symm, gpShift_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 3 3 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72RotBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 3) with h3 | h3 <;>
        simp only [h0, h3] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨5, by decide⟩).1 = s(.inr (4 : ZMod 7), .inr 6))]
      simp only [gpShift_symm, gpShift_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 4 4 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72RotBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 4) with h4 | h4 <;>
        simp only [h0, h4] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨6, by decide⟩).1 = s(.inr (5 : ZMod 7), .inr 0))]
      simp only [gpShift_symm, gpShift_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 5 5 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72RotBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 5) with h5 | h5 <;>
        simp only [h0, h5] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨7, by decide⟩).1 = s(.inr (6 : ZMod 7), .inr 1))]
      simp only [gpShift_symm, gpShift_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 6 6 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72RotBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 6) with h6 | h6 <;>
        simp only [h0, h6] <;> decide

private lemma gp72_smul_reflect_switch (m : Fin 256) :
    (gpReflect 7 2 • gp72MaskToSigned m).switch (gp72Bit0Switch m) =
      gp72MaskToSigned (gp72ReflMask m) := by
  refine SignedOn.ext (funext fun e ↦ ?_)
  rcases gp72_edge_eq_tree_or_nonTree e with ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨k, hk⟩
  · have he : e = ⟨s(.inl (j.val : ZMod 7), .inl ((j.val : ZMod 7) + 1)),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (gp72OuterAdj j.val)⟩ := Subtype.ext hj
    rw [he, SignedOn.switch_sign_mk _ _ (gp72OuterAdj j.val),
      SignedOn.smul_sign_mk _ _ (gp72OuterAdj j.val),
      (gp72IsTreeNormalized_maskToSigned (gp72ReflMask m)).1 j]
    simp only [gpReflect_symm, gpReflect_apply_inl]
    fin_cases j <;> dsimp only
    · rw [gp72MaskToSigned_sign_eq_of_nonTree m 0 (by decide)]
      simp only [gp72Bit0Switch, Fin.val_zero]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h | h <;> simp only [h] <;> decide
    all_goals
      rw [gp72MaskToSigned_sign_outer_tree_of_eq m (by decide)]
      simp only [gp72Bit0Switch]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h | h <;> simp only [h] <;> decide
  · have he : e = ⟨s(.inl i, .inr i),
        (generalizedPetersenGraph 7 2).mem_edgeSet.mpr (generalizedPetersenGraph_adj_spoke i)⟩ :=
      Subtype.ext hi
    rw [he, SignedOn.switch_sign_mk _ _ (generalizedPetersenGraph_adj_spoke i),
      SignedOn.smul_sign_mk _ _ (generalizedPetersenGraph_adj_spoke i),
      (gp72IsTreeNormalized_maskToSigned (gp72ReflMask m)).2 i]
    simp only [gpReflect_symm, gpReflect_apply_inl, gpReflect_apply_inr]
    fin_cases i <;> dsimp only <;>
      · rw [gp72MaskToSigned_sign_spoke_of_eq m (by decide)]
        simp only [gp72Bit0Switch]
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h | h <;>
          simp only [h] <;> decide
  · have he : e = gp72NonTreeEdge k := Subtype.ext hk
    rw [he, gp72MaskToSigned_sign_nonTree, gp72ReflMask_bit]
    fin_cases k <;> dsimp only
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨0, by decide⟩).1 = s(.inl (6 : ZMod 7), .inl 0))]
      simp only [gpReflect_symm, gpReflect_apply_inl]
      rw [gp72MaskToSigned_sign_outer_tree_of_eq m (by decide)]
      simp only [gp72Bit0Switch, gp72ReflBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h | h <;> simp only [h] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨1, by decide⟩).1 = s(.inr (0 : ZMod 7), .inr 2))]
      simp only [gpReflect_symm, gpReflect_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 6 6 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72ReflBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 6) with h6 | h6 <;>
        simp only [h0, h6] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨2, by decide⟩).1 = s(.inr (1 : ZMod 7), .inr 3))]
      simp only [gpReflect_symm, gpReflect_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 5 5 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72ReflBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 5) with h5 | h5 <;>
        simp only [h0, h5] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨3, by decide⟩).1 = s(.inr (2 : ZMod 7), .inr 4))]
      simp only [gpReflect_symm, gpReflect_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 4 4 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72ReflBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 4) with h4 | h4 <;>
        simp only [h0, h4] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨4, by decide⟩).1 = s(.inr (3 : ZMod 7), .inr 5))]
      simp only [gpReflect_symm, gpReflect_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 3 3 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72ReflBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 3) with h3 | h3 <;>
        simp only [h0, h3] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨5, by decide⟩).1 = s(.inr (4 : ZMod 7), .inr 6))]
      simp only [gpReflect_symm, gpReflect_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 2 2 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72ReflBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 2) with h2 | h2 <;>
        simp only [h0, h2] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨6, by decide⟩).1 = s(.inr (5 : ZMod 7), .inr 0))]
      simp only [gpReflect_symm, gpReflect_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 1 1 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72ReflBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 1) with h1 | h1 <;>
        simp only [h0, h1] <;> decide
    · rw [switch_smul_sign_eq _ _ _ (by decide)
        (by decide : (gp72NonTreeEdge ⟨7, by decide⟩).1 = s(.inr (6 : ZMod 7), .inr 1))]
      simp only [gpReflect_symm, gpReflect_apply_inr]
      rw [gp72MaskToSigned_sign_nonTree_val m 7 7 rfl (by decide)]
      simp only [gp72Bit0Switch, gp72ReflBits]
      rcases Bool.eq_false_or_eq_true (gp72Bit m.val 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (gp72Bit m.val 7) with h7 | h7 <;>
        simp only [h0, h7] <;> decide

/-- Compatibility of `gp72EquivFin256` with the rotation `gpShift 7 2 1`. -/
@[simp]
theorem gp72EquivFin256_smul_gpShift_one
    (c : (generalizedPetersenGraph 7 2).SwitchingClass) :
    gp72EquivFin256 (gpShift 7 2 1 • c) = gp72RotMask (gp72EquivFin256 c) := by
  have hc : c = ⟦gp72MaskToSigned (gp72EquivFin256 c)⟧ := by
    rw [← gp72EquivFin256_symm_apply (gp72EquivFin256 c)]
    exact (gp72EquivFin256.symm_apply_apply c).symm
  conv_lhs => rw [hc, smul_mk, gp72EquivFin256_mk]
  have heq :
      SignedOn.IsSwitchingEquiv (gpShift 7 2 1 • gp72MaskToSigned (gp72EquivFin256 c))
        (gp72MaskToSigned (gp72RotMask (gp72EquivFin256 c))) :=
    ⟨gp72Bit0Switch (gp72EquivFin256 c), (gp72_smul_shift_one_switch (gp72EquivFin256 c)).symm⟩
  rw [gp72SignedToMask_eq_of_isSwitchingEquiv heq, gp72SignedToMask_maskToSigned]

/-- Compatibility of `gp72EquivFin256` with the reflection `gpReflect 7 2`. -/
@[simp]
theorem gp72EquivFin256_smul_gpReflect
    (c : (generalizedPetersenGraph 7 2).SwitchingClass) :
    gp72EquivFin256 (gpReflect 7 2 • c) = gp72ReflMask (gp72EquivFin256 c) := by
  have hc : c = ⟦gp72MaskToSigned (gp72EquivFin256 c)⟧ := by
    rw [← gp72EquivFin256_symm_apply (gp72EquivFin256 c)]
    exact (gp72EquivFin256.symm_apply_apply c).symm
  conv_lhs => rw [hc, smul_mk, gp72EquivFin256_mk]
  have heq :
      SignedOn.IsSwitchingEquiv (gpReflect 7 2 • gp72MaskToSigned (gp72EquivFin256 c))
        (gp72MaskToSigned (gp72ReflMask (gp72EquivFin256 c))) :=
    ⟨gp72Bit0Switch (gp72EquivFin256 c), (gp72_smul_reflect_switch (gp72EquivFin256 c)).symm⟩
  rw [gp72SignedToMask_eq_of_isSwitchingEquiv heq, gp72SignedToMask_maskToSigned]

/-! ### 4. Explicit 36 Representatives and Drawing (30) Collapse -/

/-- List of negative edges defining each of the `36` explicit representatives on `GP(7, 2)`. -/
@[expose]
def gp72RepEdgeList (i : Fin 36) : List (Sym2 (ZMod 7 ⊕ ZMod 7)) :=
  match i.val with
  | 0 => []
  | 1 => [s(.inl 0, .inl 1)]
  | 2 => [s(.inl 0, .inr 0)]
  | 3 => [s(.inr 2, .inr 0)]
  | 4 => [s(.inl 1, .inl 2), s(.inl 3, .inl 4)]
  | 5 => [s(.inl 1, .inl 2), s(.inl 5, .inl 4)]
  | 6 => [s(.inl 1, .inr 1), s(.inl 3, .inr 3)]
  | 7 => [s(.inl 1, .inr 1), s(.inl 4, .inr 4)]
  | 8 => [s(.inr 3, .inr 1), s(.inr 4, .inr 2)]
  | 9 => [s(.inl 1, .inr 1), s(.inl 3, .inl 4)]
  | 10 => [s(.inl 1, .inr 1), s(.inl 2, .inl 3)]
  | 11 => [s(.inl 1, .inr 1), s(.inl 5, .inl 4)]
  | 12 => [s(.inl 1, .inr 1), s(.inr 6, .inr 4)]
  | 13 => [s(.inl 1, .inr 1), s(.inr 2, .inr 0)]
  | 14 => [s(.inl 1, .inr 1), s(.inr 4, .inr 2)]
  | 15 => [s(.inl 1, .inl 2), s(.inl 3, .inl 4), s(.inl 6, .inl 5)]
  | 16 => [s(.inl 0, .inr 0), s(.inl 1, .inl 2), s(.inl 3, .inl 4)]
  | 17 => [s(.inl 6, .inr 6), s(.inl 1, .inl 2), s(.inl 3, .inl 4)]
  | 18 => [s(.inl 1, .inl 2), s(.inl 3, .inl 4), s(.inr 0, .inr 5)]
  | 19 => [s(.inl 1, .inl 2), s(.inl 3, .inl 4), s(.inr 6, .inr 4)]
  | 20 => [s(.inr 5, .inr 3), s(.inr 1, .inr 6), s(.inr 4, .inr 2)]
  | 21 => [s(.inl 0, .inl 1), s(.inl 2, .inl 3), s(.inl 5, .inl 4), s(.inr 0, .inr 5)]
  | 22 => [s(.inl 0, .inr 0), s(.inl 5, .inr 5), s(.inl 1, .inl 2)]
  | 23 => [s(.inl 3, .inr 3), s(.inl 5, .inr 5), s(.inl 0, .inl 1)]
  | 24 => [s(.inl 1, .inr 1), s(.inl 3, .inl 4), s(.inr 2, .inr 0)]
  | 25 => [s(.inl 1, .inr 1), s(.inl 2, .inl 3), s(.inr 6, .inr 4)]
  | 26 => [s(.inl 1, .inr 1), s(.inl 3, .inl 4), s(.inr 6, .inr 4)]
  | 27 => [s(.inl 1, .inr 1), s(.inl 3, .inl 4), s(.inr 0, .inr 5)]
  | 28 => [s(.inl 5, .inr 5), s(.inl 0, .inl 1), s(.inl 2, .inl 3), s(.inr 6, .inr 4)]
  | 29 => [s(.inl 0, .inl 1), s(.inr 0, .inr 5)]
  | 30 => [s(.inl 6, .inl 0), s(.inr 4, .inr 2)]
  | 31 => [s(.inl 1, .inl 2), s(.inl 5, .inl 4), s(.inr 0, .inr 5)]
  | 32 => [s(.inl 1, .inl 2), s(.inr 0, .inr 5), s(.inr 6, .inr 4)]
  | 33 => [s(.inl 0, .inl 1), s(.inr 6, .inr 4)]
  | 34 => [s(.inl 1, .inl 2), s(.inr 3, .inr 1), s(.inr 2, .inr 0)]
  | _ => [s(.inl 0, .inr 0), s(.inl 1, .inl 2), s(.inr 3, .inr 1)]

/-- The `36` explicit signed graph representatives on `GP(7, 2)` (with index `29`, the 30th
representative, given by the corrected pair `{s(.inl 0, .inl 1), s(.inr 0, .inr 5)}`). -/
@[expose]
def gp72Reps (i : Fin 36) : (generalizedPetersenGraph 7 2).SignedOn :=
  SignedOn.ofNegFinset (generalizedPetersenGraph 7 2) (gp72RepEdgeList i).toFinset

/-- Definitional unfolding of `gp72Reps`. -/
theorem gp72Reps_def (i : Fin 36) :
    gp72Reps i =
      SignedOn.ofNegFinset (generalizedPetersenGraph 7 2) (gp72RepEdgeList i).toFinset :=
  rfl

/-- Explicit `Fin 256` masks for the `36` representatives. -/
@[expose]
def gp72RepMasks (i : Fin 36) : Fin 256 :=
  Fin.ofNat 256
    ([0, 67, 66, 2, 30, 54, 144, 172, 12, 93, 73, 117, 164, 134, 140, 191,
      92, 190, 94, 62, 152, 63, 213, 7, 95, 105, 125, 29, 254, 3, 9, 118,
      167, 99, 193, 129].getD i.val 0)

/-- Each representative `gp72Reps i` evaluates under `gp72EquivFin256` to `gp72RepMasks i`. -/
@[simp]
theorem gp72EquivFin256_rep (i : Fin 36) :
    gp72EquivFin256 ⟦gp72Reps i⟧ = gp72RepMasks i := by
  rw [gp72EquivFin256_mk]
  revert i
  decide

/-- The literal 30th signed graph drawn on `GP(7, 2)` in the source with negative edges
`[s(.inl 0, .inr 0), s(.inl 1, .inl 2), s(.inl 6, .inl 5), s(.inr 5, .inr 3)]`. -/
@[expose]
def gp72Fig3Literal30 : (generalizedPetersenGraph 7 2).SignedOn :=
  SignedOn.ofNegFinset (generalizedPetersenGraph 7 2)
    ({s(.inl 0, .inr 0), s(.inl 1, .inl 2), s(.inl 6, .inl 5), s(.inr 5, .inr 3)} :
      Finset (Sym2 (ZMod 7 ⊕ ZMod 7)))

/-- Definitional unfolding of `gp72Fig3Literal30`. -/
theorem gp72Fig3Literal30_def :
    gp72Fig3Literal30 =
      SignedOn.ofNegFinset (generalizedPetersenGraph 7 2)
        ({s(.inl 0, .inr 0), s(.inl 1, .inl 2), s(.inl 6, .inl 5), s(.inr 5, .inr 3)} :
          Finset (Sym2 (ZMod 7 ⊕ ZMod 7))) := rfl

/-- The literal 30th representative has gauge-fixed `Fin 256` mask `52`. -/
theorem gp72EquivFin256_fig3Literal30 :
    gp72EquivFin256 ⟦gp72Fig3Literal30⟧ = 52 := by
  rw [gp72EquivFin256_mk]
  decide

private def gp72Literal30CollapseSwitch : (ZMod 7 ⊕ ZMod 7) → ℤˣ := fun v ↦
  if v ∈ ({.inl 0, .inl 1, .inl 6, .inr 1, .inr 3, .inr 6} : Finset (ZMod 7 ⊕ ZMod 7))
  then -1 else 1

/-- The literal 30th drawing `gp72Fig3Literal30` is switching isomorphic to `0`-indexed
`gp72Reps 14` (Figure 3 subfigure `(15)`) via rotation `gpShift 7 2 2` and switching on
`{.inl 0, .inl 1, .inl 6, .inr 1, .inr 3, .inr 6}`. -/
theorem gp72Fig3Literal30_isSwitchingIso_rep14 :
    gp72Fig3Literal30.IsSwitchingIso (gp72Reps 14) := by
  refine SignedOn.isSwitchingIso_symm ?_
  refine ⟨gp72Fig3Literal30.switch gp72Literal30CollapseSwitch,
    ⟨gp72Literal30CollapseSwitch, rfl⟩, ?_⟩
  rw [SignedOn.isIso_iff_exists_smul]
  refine ⟨gpShift 7 2 2, SignedOn.ext_adj fun u v huv ↦ ?_⟩
  rw [SignedOn.smul_sign_mk _ _ huv, SignedOn.switch_sign_mk _ _ huv]
  rcases u with i | i <;> rcases v with j | j <;>
    fin_cases i <;> fin_cases j <;> revert huv <;> decide

/-! ### 5. Dihedral Orbit Partition and Orbit Sizes -/

/-- The dihedral subgroup of `Aut(GP(7, 2))` generated by `gpShift 7 2 1` and `gpReflect 7 2`. -/
@[expose]
def gp72DihedralSubgroup :
    Subgroup (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2) :=
  Subgroup.closure {gpShift 7 2 1, gpReflect 7 2}

/-- Definitional unfolding of `gp72DihedralSubgroup`. -/
theorem gp72DihedralSubgroup_def :
    gp72DihedralSubgroup = Subgroup.closure {gpShift 7 2 1, gpReflect 7 2} := rfl

/-- Computable action of `(k, b) : Fin 7 × Bool` on `Fin 256`, applying `b` reflections followed
by `k` rotations. -/
@[expose]
def gp72DihedralAct (k : Fin 7) (b : Bool) (m : Fin 256) : Fin 256 :=
  gp72RotMask^[k.val] (if b then gp72ReflMask m else m)

/-- Definitional unfolding of `gp72DihedralAct`. -/
theorem gp72DihedralAct_def (k : Fin 7) (b : Bool) (m : Fin 256) :
    gp72DihedralAct k b m = gp72RotMask^[k.val] (if b then gp72ReflMask m else m) := rfl

/-- Lookup table mapping each `Fin 256` mask to its dihedral orbit index in `Fin 36`. -/
@[expose]
def gp72OrbitTable : List (List ℕ) :=
  [[ 0,  1,  3, 29,  3, 33,  8, 23,  3, 30,  2,  9,  8, 32, 13, 24],
   [ 3, 33,  6,  9,  2, 11, 14, 26,  8, 32, 14, 27, 13, 27,  4, 15],
   [ 3, 29,  6, 23,  6,  9, 20, 24,  2,  9, 12, 26, 14, 27, 16, 15],
   [ 8, 23, 20, 24, 14, 26,  5, 15, 13, 24, 16, 15,  4, 15, 19, 21],
   [ 3, 35,  2,  1,  6, 22, 14, 29,  6, 10, 12, 33, 20, 33, 16, 23],
   [ 2, 10, 12, 30, 12, 25,  7,  9, 14, 30,  7, 32, 16,  9, 18, 24],
   [ 8, 22, 14, 33, 20, 25,  5,  9, 14, 25,  7, 11,  5, 11, 31, 26],
   [13, 33, 16, 32, 16, 11, 31, 27,  4,  9, 18, 27, 19, 26, 17, 15],
   [ 3, 35,  8, 22,  2, 10, 13, 33,  6, 10, 14, 25, 14, 30,  4,  9],
   [ 6, 22, 20, 25, 12, 25, 16, 11, 20, 33,  5, 11, 16,  9, 19, 26],
   [ 2,  1, 14, 33, 12, 30, 16, 32, 12, 33,  7, 11,  7, 32, 18, 27],
   [14, 29,  5,  9,  7,  9, 31, 27, 16, 23, 31, 26, 18, 24, 17, 15],
   [ 8, 34, 13, 35, 14, 35,  4,  1, 20, 35, 16, 22,  5,  1, 19, 29],
   [14, 35, 16, 10,  7, 22, 18, 33,  5,  1, 31, 33, 31, 29, 17, 23],
   [13, 35,  4, 10, 16, 10, 19, 30, 16, 22, 18, 25, 31, 33, 17,  9],
   [ 4,  1, 19, 30, 18, 33, 17, 32, 19, 29, 17,  9, 17, 23, 28, 24]]

/-- Map assigning each gauge-fixed switching class `m : Fin 256` to its dihedral orbit index
`Fin 36`. -/
@[expose]
def gp72OrbitId (m : Fin 256) : Fin 36 :=
  Fin.ofNat 36 ((gp72OrbitTable.getD (m.val / 16) []).getD (m.val % 16) 0)

/-- Definitional unfolding of `gp72OrbitId`. -/
theorem gp72OrbitId_def (m : Fin 256) :
    gp72OrbitId m =
      Fin.ofNat 36 ((gp72OrbitTable.getD (m.val / 16) []).getD (m.val % 16) 0) := rfl

private def gp72WitnessTable : List (List ℕ) :=
  [[ 0,  1,  0,  0,  2,  1,  9,  0,  4,  0,  4,  7,  0,  2,  2,  7],
   [ 6, 12,  3,  8,  6,  4,  9,  8,  2, 10,  2,  7,  4,  0,  0, 10],
   [ 8, 12,  2,  1,  5,  5, 10,  5,  8,  6,  6,  6, 11,  5, 12,  8],
   [ 1, 10,  2,  3,  4,  4,  0,  6,  6,  1,  1,  4,  2,  2,  0,  0],
   [ 1,  2,  0,  0,  4,  9, 12,  2,  7,  0,  2,  3, 12,  4, 11,  2],
   [10,  1, 12,  1,  8,  1,  9,  9, 13,  7,  2,  4,  0,  0,  0,  0],
   [ 3,  5,  3,  0,  4,  4,  7, 10,  6,  0,  3,  6,  1,  1,  1, 10],
   [ 8, 11,  4, 12,  3,  0,  0,  9,  1,  1,  1,  1,  1,  0,  2, 12],
   [ 3,  0,  7,  7,  2,  5,  0,  2,  1,  6,  7,  6,  0,  5,  9, 12],
   [ 0,  3,  8,  2,  4,  5, 10,  8,  0,  9, 11,  3, 13, 13, 11, 12],
   [12, 10, 10, 13,  0, 11,  9,  0, 10, 10,  7,  2,  0,  8,  9, 11],
   [ 1, 10,  5,  3,  1,  4,  6,  3,  2,  8,  5,  2,  2,  4,  0,  0],
   [ 5,  0,  3,  1,  5,  3,  7,  2,  6,  5,  8, 11,  9,  4,  9,  4],
   [ 8,  7,  7,  2,  5,  0,  7,  5,  3,  6,  4,  6,  3,  6,  9,  4],
   [ 1,  9,  5,  3,  6,  4,  7,  3,  5,  1,  5,  3,  2,  7,  7, 11],
   [ 3,  8,  5,  9,  3,  8,  5,  6,  3,  8,  3,  2,  1,  6,  0,  2]]

private def gp72WitnessShift (m : Fin 256) : Fin 7 :=
  Fin.ofNat 7 (((gp72WitnessTable.getD (m.val / 16) []).getD (m.val % 16) 0) / 2)

private def gp72WitnessRefl (m : Fin 256) : Bool :=
  ((gp72WitnessTable.getD (m.val / 16) []).getD (m.val % 16) 0) % 2 == 1

private lemma split_fin256_quarters (P : Fin 256 → Prop)
    (h0 : ∀ x : Fin 64, P ⟨x.val, by omega⟩)
    (h1 : ∀ x : Fin 64, P ⟨x.val + 64, by omega⟩)
    (h2 : ∀ x : Fin 64, P ⟨x.val + 128, by omega⟩)
    (h3 : ∀ x : Fin 64, P ⟨x.val + 192, by omega⟩) (m : Fin 256) : P m := by
  rcases m with ⟨m, hm⟩
  by_cases c0 : m < 64
  · exact h0 ⟨m, c0⟩
  · by_cases c1 : m < 128
    · have h' := h1 ⟨m - 64, by omega⟩
      have heq : (m - 64) + 64 = m := by omega
      simpa [heq] using h'
    · by_cases c2 : m < 192
      · have h' := h2 ⟨m - 128, by omega⟩
        have heq : (m - 128) + 128 = m := by omega
        simpa [heq] using h'
      · have h' := h3 ⟨m - 192, by omega⟩
        have heq : (m - 192) + 192 = m := by omega
        simpa [heq] using h'

private lemma gp72OrbitId_rot (m : Fin 256) :
    gp72OrbitId (gp72RotMask m) = gp72OrbitId m := by
  refine split_fin256_quarters
    (fun m ↦ gp72OrbitId (gp72RotMask m) = gp72OrbitId m) ?_ ?_ ?_ ?_ m <;> decide

private lemma gp72OrbitId_refl (m : Fin 256) :
    gp72OrbitId (gp72ReflMask m) = gp72OrbitId m := by
  refine split_fin256_quarters
    (fun m ↦ gp72OrbitId (gp72ReflMask m) = gp72OrbitId m) ?_ ?_ ?_ ?_ m <;> decide

/-- Every representative mask `gp72RepMasks i` maps to orbit index `i`. -/
@[simp]
theorem gp72OrbitId_rep (i : Fin 36) : gp72OrbitId (gp72RepMasks i) = i := by
  revert i
  decide

private lemma gp72DihedralAct_witness (m : Fin 256) :
    gp72DihedralAct (gp72WitnessShift m) (gp72WitnessRefl m)
      (gp72RepMasks (gp72OrbitId m)) = m := by
  refine split_fin256_quarters
    (fun m ↦ gp72DihedralAct (gp72WitnessShift m) (gp72WitnessRefl m)
      (gp72RepMasks (gp72OrbitId m)) = m) ?_ ?_ ?_ ?_ m <;> decide

private lemma gp72EquivFin256_dihedral_elem (k : Fin 7) (b : Bool)
    (c : (generalizedPetersenGraph 7 2).SwitchingClass) :
    gp72EquivFin256
        ((gpShift 7 2 1 ^ k.val * (if b then gpReflect 7 2 else 1)) • c) =
      gp72DihedralAct k b (gp72EquivFin256 c) := by
  rw [mul_smul, gp72DihedralAct_def]
  have hbase : gp72EquivFin256 ((if b then gpReflect 7 2 else 1) • c) =
      if b then gp72ReflMask (gp72EquivFin256 c) else gp72EquivFin256 c := by
    cases b <;> simp
  rw [← hbase]
  clear hbase
  generalize (if b then gpReflect 7 2 else 1) • c = c₀
  induction k.val with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, gp72EquivFin256_smul_gpShift_one, ih, Function.iterate_succ_apply']

private lemma dihedral_elem_mem_gp72DihedralSubgroup (k : Fin 7) (b : Bool) :
    gpShift 7 2 1 ^ k.val * (if b then gpReflect 7 2 else 1) ∈ gp72DihedralSubgroup := by
  refine Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _) ?_
  cases b
  · simp
  · exact Subgroup.subset_closure (by simp)

private lemma gp72OrbitId_smul_mem
    {g : generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2}
    (hg : g ∈ gp72DihedralSubgroup) :
    ∀ c : (generalizedPetersenGraph 7 2).SwitchingClass,
      gp72OrbitId (gp72EquivFin256 (g • c)) = gp72OrbitId (gp72EquivFin256 c) := by
  refine Subgroup.closure_induction (p := fun g _ ↦ ∀ c,
      gp72OrbitId (gp72EquivFin256 (g • c)) = gp72OrbitId (gp72EquivFin256 c))
    ?_ ?_ ?_ ?_ hg
  · rintro g (rfl | rfl) c
    · simp [gp72OrbitId_rot]
    · simp [gp72OrbitId_refl]
  · intro c
    simp
  · intro g₁ g₂ _ _ ih₁ ih₂ c
    rw [mul_smul, ih₁, ih₂]
  · intro g _ ih c
    have hinv := ih (g⁻¹ • c)
    rw [smul_inv_smul] at hinv
    exact hinv.symm

private lemma gp72_in_orbit_of_orbitId (c : (generalizedPetersenGraph 7 2).SwitchingClass) :
    ∃ g ∈ gp72DihedralSubgroup, g • ⟦gp72Reps (gp72OrbitId (gp72EquivFin256 c))⟧ = c := by
  let m := gp72EquivFin256 c
  let k := gp72WitnessShift m
  let b := gp72WitnessRefl m
  refine ⟨gpShift 7 2 1 ^ k.val * (if b then gpReflect 7 2 else 1),
    dihedral_elem_mem_gp72DihedralSubgroup k b, ?_⟩
  apply gp72EquivFin256.injective
  rw [gp72EquivFin256_dihedral_elem, gp72EquivFin256_rep]
  exact gp72DihedralAct_witness m

/-- Two switching classes on `GP(7, 2)` lie in the same `gp72DihedralSubgroup`-orbit if and only
if they have the same `gp72OrbitId`. -/
theorem gp72_orbitRel_iff (c₁ c₂ : (generalizedPetersenGraph 7 2).SwitchingClass) :
    MulAction.orbitRel gp72DihedralSubgroup (SwitchingClass (generalizedPetersenGraph 7 2))
        c₁ c₂ ↔
      gp72OrbitId (gp72EquivFin256 c₁) = gp72OrbitId (gp72EquivFin256 c₂) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, hgc⟩
    rw [← hgc]
    exact gp72OrbitId_smul_mem hg c₂
  · intro hid
    obtain ⟨g₁, hg₁, h₁⟩ := gp72_in_orbit_of_orbitId c₁
    obtain ⟨g₂, hg₂, h₂⟩ := gp72_in_orbit_of_orbitId c₂
    refine ⟨⟨g₁ * g₂⁻¹, gp72DihedralSubgroup.mul_mem hg₁ (gp72DihedralSubgroup.inv_mem hg₂)⟩, ?_⟩
    change (g₁ * g₂⁻¹) • c₂ = c₁
    rw [mul_smul, ← h₂, inv_smul_smul, ← hid, h₁]

/-- Bijection between the `gp72DihedralSubgroup`-orbit quotient of
`SwitchingClass (generalizedPetersenGraph 7 2)` and `Fin 36`. -/
def gp72DihedralQuotientEquivFin36 :
    Quotient (MulAction.orbitRel gp72DihedralSubgroup
      (SwitchingClass (generalizedPetersenGraph 7 2))) ≃ Fin 36 where
  toFun := Quotient.lift (fun c ↦ gp72OrbitId (gp72EquivFin256 c))
    fun _ _ h ↦ (gp72_orbitRel_iff _ _).mp h
  invFun i := Quotient.mk _ ⟦gp72Reps i⟧
  left_inv q := Quotient.inductionOn q fun c ↦ by
    apply Quotient.sound
    exact (gp72_orbitRel_iff _ _).mpr (by simp)
  right_inv i := by simp

/-- The quotient of `SwitchingClass (generalizedPetersenGraph 7 2)` by the action of
`Subgroup.closure {gpShift 7 2 1, gpReflect 7 2}` has cardinality `36`. -/
theorem card_gp72DihedralQuotient :
    Nat.card (Quotient (MulAction.orbitRel
      (Subgroup.closure ({gpShift 7 2 1, gpReflect 7 2} :
        Set (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)))
      (SwitchingClass (generalizedPetersenGraph 7 2)))) = 36 := by
  change Nat.card (Quotient (MulAction.orbitRel gp72DihedralSubgroup
    (SwitchingClass (generalizedPetersenGraph 7 2)))) = 36
  rw [Nat.card_congr gp72DihedralQuotientEquivFin36, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The expected dihedral orbit sizes of the `36` representatives. -/
@[expose]
def gp72OrbitSizes (i : Fin 36) : ℕ :=
  ([1, 7, 7, 7, 7, 7, 7, 7, 7, 14, 7, 7, 7, 7, 14, 7, 14, 7,
    7, 7, 7, 1, 7, 7, 7, 7, 7, 7, 1, 7, 7, 7, 7, 14, 1, 7].getD i.val 0)

private def gp72OrbitMaskFinset (m : Fin 256) : Finset (Fin 256) :=
  (Finset.univ : Finset (Fin 7 × Bool)).image (fun p ↦ gp72DihedralAct p.1 p.2 m)

private lemma gp72OrbitMaskFinset_rep_card (i : Fin 36) :
    (gp72OrbitMaskFinset (gp72RepMasks i)).card = gp72OrbitSizes i := by
  revert i
  decide

private def gp72_orbit_equiv_finset (i : Fin 36) :
    MulAction.orbit gp72DihedralSubgroup
        (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) ≃
      {m : Fin 256 // m ∈ gp72OrbitMaskFinset (gp72RepMasks i)} where
  toFun c := ⟨gp72EquivFin256 c.1, by
    rcases MulAction.mem_orbit_iff.mp c.2 with ⟨⟨g, hg⟩, hgc⟩
    have hid : gp72OrbitId (gp72EquivFin256 c.1) = i := by
      have hsmul : (⟨g, hg⟩ : gp72DihedralSubgroup) •
          (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) = g • ⟦gp72Reps i⟧ :=
        rfl
      rw [← hgc, hsmul, gp72OrbitId_smul_mem hg ⟦gp72Reps i⟧, gp72EquivFin256_rep,
        gp72OrbitId_rep]
    have hw := gp72DihedralAct_witness (gp72EquivFin256 c.1)
    rw [hid] at hw
    simp only [gp72OrbitMaskFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨(gp72WitnessShift (gp72EquivFin256 c.1), gp72WitnessRefl (gp72EquivFin256 c.1)), hw⟩⟩
  invFun m := ⟨gp72EquivFin256.symm m.1, by
    rcases Finset.mem_image.mp m.2 with ⟨⟨k, b⟩, _, hkb⟩
    rw [MulAction.mem_orbit_iff]
    refine ⟨⟨gpShift 7 2 1 ^ k.val * (if b then gpReflect 7 2 else 1),
      dihedral_elem_mem_gp72DihedralSubgroup k b⟩, ?_⟩
    have hsmul : (⟨gpShift 7 2 1 ^ k.val * (if b then gpReflect 7 2 else 1),
        dihedral_elem_mem_gp72DihedralSubgroup k b⟩ : gp72DihedralSubgroup) •
          (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) =
        (gpShift 7 2 1 ^ k.val * (if b then gpReflect 7 2 else 1)) • ⟦gp72Reps i⟧ := rfl
    rw [hsmul]
    apply gp72EquivFin256.injective
    rw [gp72EquivFin256_dihedral_elem, gp72EquivFin256_rep, gp72EquivFin256.apply_symm_apply, hkb]⟩
  left_inv c := Subtype.ext (gp72EquivFin256.symm_apply_apply c.1)
  right_inv m := Subtype.ext (gp72EquivFin256.apply_symm_apply m.1)

/-- The `gp72DihedralSubgroup`-orbit of `⟦gp72Reps i⟧` has size `gp72OrbitSizes i`. -/
theorem card_orbit_gp72Reps (i : Fin 36) :
    Nat.card (MulAction.orbit gp72DihedralSubgroup
      (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) = gp72OrbitSizes i := by
  rw [Nat.card_congr (gp72_orbit_equiv_finset i), Nat.card_eq_fintype_card, Fintype.card_coe,
    gp72OrbitMaskFinset_rep_card]

/-- Exact list of the `36` dihedral orbit sizes on `GP(7, 2)`. -/
theorem list_card_orbit_gp72Reps :
    List.ofFn (fun i : Fin 36 ↦
      Nat.card (MulAction.orbit gp72DihedralSubgroup
        (⟦gp72Reps i⟧ : (generalizedPetersenGraph 7 2).SwitchingClass))) =
      [1, 7, 7, 7, 7, 7, 7, 7, 7, 14, 7, 7, 7, 7, 14, 7, 14, 7,
       7, 7, 7, 1, 7, 7, 7, 7, 7, 7, 1, 7, 7, 7, 7, 14, 1, 7] := by
  simp only [card_orbit_gp72Reps]
  decide

/-- The literal 30th representative `gp72Fig3Literal30` has dihedral orbit size `14` (rather than
`7`). -/
theorem card_orbit_gp72Fig3Literal30 :
    Nat.card (MulAction.orbit gp72DihedralSubgroup
      (⟦gp72Fig3Literal30⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) = 14 := by
  have hmem : (⟦gp72Fig3Literal30⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) ∈
      MulAction.orbit gp72DihedralSubgroup
        (⟦gp72Reps 14⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) := by
    have hrel : MulAction.orbitRel gp72DihedralSubgroup
        (SwitchingClass (generalizedPetersenGraph 7 2)) ⟦gp72Fig3Literal30⟧ ⟦gp72Reps 14⟧ := by
      rw [gp72_orbitRel_iff, gp72EquivFin256_rep, gp72EquivFin256_fig3Literal30]
      decide
    exact MulAction.orbitRel_apply.mp hrel
  have horb : MulAction.orbit gp72DihedralSubgroup
        (⟦gp72Fig3Literal30⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) =
      MulAction.orbit gp72DihedralSubgroup
        (⟦gp72Reps 14⟧ : (generalizedPetersenGraph 7 2).SwitchingClass) :=
    MulAction.orbit_eq_iff.mpr hmem
  rw [horb, card_orbit_gp72Reps]
  decide

end Papers.arxiv_1909_06819
