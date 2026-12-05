module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin B Bhalekar, "Simple way to prove
   compactness of closed intervals in simply ordered set with order topology", arXiv:1903.12390,
   https://arxiv.org/abs/1903.12390. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_12390.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Compactness of Closed Intervals in Ordered Spaces with the LUB Property

Lean 4 formalization of Section 3 (Main Result) of Sachin B. Bhalekar,
*Simple way to prove compactness of closed intervals in simply ordered set with order topology*
(`arXiv:1903.12390`), together with intended-domain non-vacuity and sharpness witnesses and
compiling counterexamples for two proof-step discrepancies in Section 3.

## Main declarations

- `Papers.arxiv_1903_12390.isCompact_Icc_of_hasLUBProperty`: every closed interval
  `Set.Icc a b` in a linearly ordered topological space with the least upper bound property is
  compact (proved directly via the supremum of finitely coverable initial segments).
- `Papers.arxiv_1903_12390.compactIccSpace_of_hasLUBProperty`,
  `Papers.arxiv_1903_12390.compactSpace_Icc_of_hasLUBProperty`,
  `Papers.arxiv_1903_12390.isCompact_Icc_of_isSimplyOrdered_hasLUBProperty`:
  `CompactIccSpace`, subspace compactness, and unbundled `IsSimplyOrdered` variants, plus a
  bridge to `OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB`.
- `Papers.arxiv_1903_12390.exists_nontrivial_hasLUBProperty_compactIcc`,
  `Papers.arxiv_1903_12390.rat_not_hasLUBProperty`,
  `Papers.arxiv_1903_12390.rat_not_isCompact_Icc_zero_one`,
  `Papers.arxiv_1903_12390.int_hasLUBProperty_and_isCompact_Icc`: non-vacuity witnesses (`ℝ`
  and `TopologicalSpace.LexUnitSquare`) and sharpness witnesses (`ℚ` and `ℤ`).
- `Papers.arxiv_1903_12390.proof_omits_endpoint_basis_elements_counterexample`,
  `Papers.arxiv_1903_12390.proof_limit_subcover_counterexample`: compiling counterexamples on
  genuine carriers (`Set.Icc (0 : ℝ) 1` and `ℝ`) demonstrating two mathematical discrepancies
  in Section 3's proof (see `README.md#formalization-notes`).

## Source correspondence (`Compactness.tex`)

- Section 3, Theorem 3.1 (`Compactness.tex` lines 86–88):
  `isCompact_Icc_of_hasLUBProperty`, `compactIccSpace_of_hasLUBProperty`,
  `compactSpace_Icc_of_hasLUBProperty`, `isCompact_Icc_of_isSimplyOrdered_hasLUBProperty`,
  `isCompact_Icc_of_hasLUBProperty_via_linearContinuum`.

## Formalization Notes

Two proof steps in Section 3 (`Compactness.tex` lines 89–116) fail under the stated assumptions,
while the theorem statement itself holds:
1. Line 90 restricts basis elements to open intervals `(a_α, b_α)`, omitting the endpoint basis
   elements `[a₀, b)` and `(a, b₀]` of Definition 2.5 when `a` is minimal or `b` is maximal
   (`proof_omits_endpoint_basis_elements_counterexample`).
2. Lines 108–115 claim `[a, b] ⊆ (⋃_{j=1}^{2n₀+1} I_{α_j}) ∪ I_{α_*}` once `b_{α_{2j-1}}`
   enters `I_{α_*}` for `j > n₀`, which fails whenever `b_* = sup b_{α_{2j-1}}` lies strictly
   below `inf a_{α_{2j}}` (`proof_limit_subcover_counterexample`).
-/

@[expose] public section

open Filter Set TopologicalSpace Topology

namespace Papers.arxiv_1903_12390

/-! ### Theorem 3.1: Compactness of closed intervals under the LUB property -/

/-- Every closed interval `Set.Icc a b` in a linearly ordered topological space with the least upper
bound property (`HasLUBProperty X`) is compact in the order topology (`OrderTopology X`).

Proved directly by the supremum argument on ambient open covers: if `a ≤ b` and `𝒞` is an open
cover of `[a, b]`, then the set of `x ∈ [a, b]` for which `[a, x]` admits a finite subcover from
`𝒞` has a least upper bound `c ∈ [a, b]`, which must belong to the set and cannot be strictly
less than `b`. -/
theorem isCompact_Icc_of_hasLUBProperty {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (hLUB : HasLUBProperty X) (a b : X) : IsCompact (Set.Icc a b) := by
  rw [isCompact_iff_compactSpace, compactSpace_subtype_iff_open_cover]
  intro 𝒞 h𝒞 hcov
  rcases lt_or_ge b a with hba | hab
  · refine ⟨∅, empty_subset _, finite_empty, ?_⟩
    rw [Icc_eq_empty hba.not_ge]
    exact empty_subset _
  · let S : Set X := { x ∈ Set.Icc a b | ∃ ℱ ⊆ 𝒞, ℱ.Finite ∧ Set.Icc a x ⊆ ⋃₀ ℱ }
    have ha_cov : a ∈ ⋃₀ 𝒞 := hcov ⟨le_rfl, hab⟩
    obtain ⟨Ua, hUa𝒞, haUa⟩ := mem_sUnion.mp ha_cov
    have haS : a ∈ S := by
      refine ⟨⟨le_rfl, hab⟩, {Ua}, singleton_subset_iff.mpr hUa𝒞, finite_singleton Ua, ?_⟩
      intro y hy
      have hya : y = a := le_antisymm hy.2 hy.1
      rw [hya, sUnion_singleton]
      exact haUa
    have hSbdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
    obtain ⟨c, hc⟩ := hLUB ⟨a, haS⟩ hSbdd
    have hac : a ≤ c := hc.1 haS
    have hcb : c ≤ b := hc.2 (fun _ hx ↦ hx.1.2)
    have hc_cov : c ∈ ⋃₀ 𝒞 := hcov ⟨hac, hcb⟩
    obtain ⟨Uc, hUc𝒞, hcUc⟩ := mem_sUnion.mp hc_cov
    have hcS : c ∈ S := by
      rcases hac.eq_or_lt with rfl | hlt_ac
      · exact haS
      · obtain ⟨l, hlc, hlUc⟩ :=
          exists_Ioc_subset_of_mem_nhds ((h𝒞 Uc hUc𝒞).mem_nhds hcUc) ⟨a, hlt_ac⟩
        have hnot_ub : ¬ (l ∈ upperBounds S) := fun hl ↦ hlc.not_ge (hc.2 hl)
        simp only [mem_upperBounds, not_forall, not_le] at hnot_ub
        obtain ⟨x, hxS, hlx⟩ := hnot_ub
        obtain ⟨hxIcc, ℱ, hℱsub, hℱfin, hℱcov⟩ := hxS
        refine ⟨⟨hac, hcb⟩, insert Uc ℱ, insert_subset hUc𝒞 hℱsub, hℱfin.insert Uc, ?_⟩
        intro y hy
        rcases le_or_gt y x with hyx | hxy
        · obtain ⟨W, hWℱ, hyW⟩ := mem_sUnion.mp (hℱcov ⟨hy.1, hyx⟩)
          exact mem_sUnion_of_mem hyW (mem_insert_of_mem Uc hWℱ)
        · have hy_Ioc : y ∈ Set.Ioc l c := ⟨hlx.trans hxy, hy.2⟩
          exact mem_sUnion_of_mem (hlUc hy_Ioc) (mem_insert Uc ℱ)
    obtain ⟨_, ℱc, hℱc_sub, hℱc_fin, hℱc_cov⟩ := hcS
    have hcb_eq : c = b := by
      by_contra hne
      have hlt_cb : c < b := lt_of_le_of_ne hcb hne
      obtain ⟨u, hcu, huUc⟩ :=
        exists_Ico_subset_of_mem_nhds ((h𝒞 Uc hUc𝒞).mem_nhds hcUc) ⟨b, hlt_cb⟩
      rcases (Set.Ioo c u).eq_empty_or_nonempty with hIoo | ⟨y, hy⟩
      · have hub : u ≤ b := by
          by_contra hbu
          have hlt_bu : b < u := lt_of_not_ge hbu
          have hmem : b ∈ Set.Ioo c u := ⟨hlt_cb, hlt_bu⟩
          rw [hIoo] at hmem
          exact hmem
        have hu_cov : u ∈ ⋃₀ 𝒞 := hcov ⟨hac.trans hcu.le, hub⟩
        obtain ⟨Uu, hUu𝒞, huUu⟩ := mem_sUnion.mp hu_cov
        have huS : u ∈ S := by
          refine ⟨⟨hac.trans hcu.le, hub⟩, insert Uu ℱc, insert_subset hUu𝒞 hℱc_sub,
            hℱc_fin.insert Uu, ?_⟩
          intro z hz
          rcases le_or_gt z c with hzc | hcz
          · obtain ⟨W, hWℱ, hzW⟩ := mem_sUnion.mp (hℱc_cov ⟨hz.1, hzc⟩)
            exact mem_sUnion_of_mem hzW (mem_insert_of_mem Uu hWℱ)
          · have hzu_eq : z = u := by
              by_contra hz_ne
              have hz_lt : z < u := lt_of_le_of_ne hz.2 hz_ne
              have hmem : z ∈ Set.Ioo c u := ⟨hcz, hz_lt⟩
              rw [hIoo] at hmem
              exact hmem
            rw [hzu_eq]
            exact mem_sUnion_of_mem huUu (mem_insert Uu ℱc)
        exact hcu.not_ge (hc.1 huS)
      · let z := min y b
        have hcz : c < z := lt_min hy.1 hlt_cb
        have hzb : z ≤ b := min_le_right y b
        have hzu : z < u := lt_of_le_of_lt (min_le_left y b) hy.2
        have hzS : z ∈ S := by
          refine ⟨⟨hac.trans hcz.le, hzb⟩, insert Uc ℱc, insert_subset hUc𝒞 hℱc_sub,
            hℱc_fin.insert Uc, ?_⟩
          intro w hw
          rcases le_or_gt w c with hwc | hcw
          · obtain ⟨W, hWℱ, hwW⟩ := mem_sUnion.mp (hℱc_cov ⟨hw.1, hwc⟩)
            exact mem_sUnion_of_mem hwW (mem_insert_of_mem Uc hWℱ)
          · have hw_Ico : w ∈ Set.Ico c u := ⟨hcw.le, lt_of_le_of_lt hw.2 hzu⟩
            exact mem_sUnion_of_mem (huUc hw_Ico) (mem_insert Uc ℱc)
        exact hcz.not_ge (hc.1 hzS)
    rw [← hcb_eq]
    exact ⟨ℱc, hℱc_sub, hℱc_fin, hℱc_cov⟩

/-- Every linearly ordered topological space with `HasLUBProperty` is a `CompactIccSpace`. -/
theorem compactIccSpace_of_hasLUBProperty {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (hLUB : HasLUBProperty X) : CompactIccSpace X :=
  ⟨fun {a b} ↦ isCompact_Icc_of_hasLUBProperty hLUB a b⟩

/-- Alternative derivation of `CompactIccSpace X` from `HasLUBProperty X` via
`OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB` in
`PaperLib.Topology.Order.LinearContinuum`. -/
theorem isCompact_Icc_of_hasLUBProperty_via_linearContinuum {X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hLUB : HasLUBProperty X) (a b : X) :
    IsCompact (Set.Icc a b) :=
  @CompactIccSpace.isCompact_Icc X _ _
    (OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB hLUB) a b

/-- Subspace compactness of closed intervals: every closed interval `Set.Icc a b` in a linearly
ordered topological space with `HasLUBProperty` is compact as a topological subspace. -/
theorem compactSpace_Icc_of_hasLUBProperty {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (hLUB : HasLUBProperty X) (a b : X) :
    CompactSpace (Set.Icc a b) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc_of_hasLUBProperty hLUB a b)

/-- Unbundled form of closed-interval compactness starting directly from a strict total order
`IsSimplyOrdered X lt` equipped with its induced order topology `Preorder.topology X`. -/
theorem isCompact_Icc_of_isSimplyOrdered_hasLUBProperty {X : Type*} (lt : X → X → Prop)
    (hSO : IsSimplyOrdered X lt)
    (hLUB : @HasLUBProperty X (linearOrderOfIsSimplyOrdered X lt hSO).toPreorder) (a b : X) :
    @IsCompact X (@Preorder.topology X (linearOrderOfIsSimplyOrdered X lt hSO).toPreorder)
      (@Set.Icc X (linearOrderOfIsSimplyOrdered X lt hSO).toPreorder a b) := by
  let _ : LinearOrder X := linearOrderOfIsSimplyOrdered X lt hSO
  let _ : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  exact isCompact_Icc_of_hasLUBProperty hLUB a b

/-! ### Intended-domain non-vacuity and sharpness witnesses -/

/-- Intended-domain non-vacuity witness: both `ℝ` and the non-metrizable, non-separable linear
continuum `TopologicalSpace.LexUnitSquare` are nontrivial linearly ordered topological spaces
satisfying `HasLUBProperty` and `CompactIccSpace`. -/
theorem exists_nontrivial_hasLUBProperty_compactIcc :
    (Nontrivial ℝ ∧ OrderTopology ℝ ∧ HasLUBProperty ℝ ∧ CompactIccSpace ℝ) ∧
    (Nontrivial LexUnitSquare ∧ OrderTopology LexUnitSquare ∧
      HasLUBProperty LexUnitSquare ∧ CompactIccSpace LexUnitSquare) :=
  ⟨⟨inferInstance, inferInstance, hasLUBProperty_of_conditionallyCompleteLinearOrder ℝ,
    inferInstance⟩,
   ⟨inferInstance, inferInstance, hasLUBProperty_of_isLinearContinuum LexUnitSquare,
    inferInstance⟩⟩

/-- Sharpness witness: `ℚ` is a nontrivial simply ordered space with the order topology that
fails `HasLUBProperty` (e.g. `{ q : ℚ | q ^ 2 < 2 }` is nonempty and bounded above without a
rational supremum). -/
theorem rat_not_hasLUBProperty : ¬ HasLUBProperty ℚ := by
  intro hLUB
  have hIcc : CompactIccSpace ℚ := compactIccSpace_of_hasLUBProperty hLUB
  exact Rat.not_compactIccSpace hIcc

/-- In `ℚ`, the closed interval `Set.Icc (0 : ℚ) 1` fails to be compact. -/
theorem rat_not_isCompact_Icc_zero_one : ¬ IsCompact (Set.Icc (0 : ℚ) 1) :=
  Rat.not_isCompact_Icc_zero_one

/-- Discrete-order witness: `ℤ` satisfies `HasLUBProperty` and `CompactIccSpace` despite not
being densely ordered. -/
theorem int_hasLUBProperty_and_isCompact_Icc :
    HasLUBProperty ℤ ∧ ∀ a b : ℤ, IsCompact (Set.Icc a b) :=
  ⟨hasLUBProperty_of_conditionallyCompleteLinearOrder ℤ,
    fun a b ↦ isCompact_Icc_of_hasLUBProperty
      (hasLUBProperty_of_conditionallyCompleteLinearOrder ℤ) a b⟩

/-! ### Compiling counterexamples for Section 3 proof discrepancies -/

/-- Counterexample showing endpoint basis intervals cannot be omitted in a basis cover of a
bounded closed interval: on the nontrivial simply ordered space `X = Set.Icc (0 : ℝ) 1` (which
has `HasLUBProperty` and `OrderTopology`), the closed interval `[⊥, ⊤]` cannot be covered by open
intervals `(a_α, b_α)` alone; the half-open endpoint basis intervals `[a₀, b)` and `(a, b₀]` of
`orderBasis` are essential. -/
theorem proof_omits_endpoint_basis_elements_counterexample :
    let X := Set.Icc (0 : ℝ) 1
    Nontrivial X ∧ OrderTopology X ∧ HasLUBProperty X ∧
      ¬ ∃ (ι : Type) (a b : ι → X), Set.Icc (⊥ : X) ⊤ ⊆ ⋃ i, Set.Ioo (a i) (b i) := by
  refine ⟨⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩, inferInstance, ?_, ?_⟩
  · have hcc : CompactIccSpace (Set.Icc (0 : ℝ) 1) := inferInstance
    exact OrderTopology.compactIccSpace_iff_forall_bddAbove_exists_isLUB.mp hcc
  · rintro ⟨ι, a, b, hcov⟩
    have hmem : (⊥ : Set.Icc (0 : ℝ) 1) ∈ ⋃ i, Set.Ioo (a i) (b i) :=
      hcov ⟨le_rfl, bot_le⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact hi.1.not_ge bot_le

/-- Index type for the explicit open-interval cover of `[0, 1] ⊆ ℝ` used in the limit-subcover
counterexample (`proof_limit_subcover_counterexample`). -/
inductive CounterCoverIdx : Type
  | left (k : ℕ)
  | right (k : ℕ)
  | star
  | bridge
  deriving DecidableEq

/-- Left endpoints of the open intervals `(a_α, b_α)` in the limit-subcover counterexample. -/
noncomputable def counterLeftEnd : CounterCoverIdx → ℝ
  | .left 0 => -1
  | .left (_ + 1) => 0
  | .right k => 2 / 3 + 1 / (6 * (2 : ℝ) ^ k)
  | .star => 1 / 4
  | .bridge => 3 / 8

@[simp]
theorem counterLeftEnd_left_zero : counterLeftEnd (.left 0) = -1 :=
  rfl

@[simp]
theorem counterLeftEnd_left_succ (k : ℕ) : counterLeftEnd (.left (k + 1)) = 0 :=
  rfl

@[simp]
theorem counterLeftEnd_right (k : ℕ) :
    counterLeftEnd (.right k) = 2 / 3 + 1 / (6 * (2 : ℝ) ^ k) :=
  rfl

@[simp]
theorem counterLeftEnd_star : counterLeftEnd .star = 1 / 4 :=
  rfl

@[simp]
theorem counterLeftEnd_bridge : counterLeftEnd .bridge = 3 / 8 :=
  rfl

/-- Right endpoints of the open intervals `(a_α, b_α)` in the limit-subcover counterexample. -/
noncomputable def counterRightEnd : CounterCoverIdx → ℝ
  | .left k => 1 / 3 - 1 / (6 * (2 : ℝ) ^ k)
  | .right _ => 2
  | .star => 5 / 12
  | .bridge => 3 / 4

@[simp]
theorem counterRightEnd_left (k : ℕ) :
    counterRightEnd (.left k) = 1 / 3 - 1 / (6 * (2 : ℝ) ^ k) :=
  rfl

@[simp]
theorem counterRightEnd_right (k : ℕ) : counterRightEnd (.right k) = 2 :=
  rfl

@[simp]
theorem counterRightEnd_star : counterRightEnd .star = 5 / 12 :=
  rfl

@[simp]
theorem counterRightEnd_bridge : counterRightEnd .bridge = 3 / 4 :=
  rfl

/-- The open interval `Set.Ioo (counterLeftEnd α) (counterRightEnd α)` associated to `α`. -/
noncomputable def counterInterval (α : CounterCoverIdx) : Set ℝ :=
  Set.Ioo (counterLeftEnd α) (counterRightEnd α)

/-- Definitional equation for `counterInterval`. -/
theorem counterInterval_def (α : CounterCoverIdx) :
    counterInterval α = Set.Ioo (counterLeftEnd α) (counterRightEnd α) :=
  rfl

/-- Membership characterization for `counterInterval`. -/
@[simp, grind =]
theorem mem_counterInterval_iff {α : CounterCoverIdx} {x : ℝ} :
    x ∈ counterInterval α ↔ counterLeftEnd α < x ∧ x < counterRightEnd α :=
  Iff.rfl

/-- Sequence `j ↦ α_j` (`j ≥ 1`) generated by the alternating disjoint-pair selection:
odd indices `2k + 1` pick `.left k`, and even indices `2k + 2` pick `.right k`. -/
def counterAlphaSeq : ℕ → CounterCoverIdx
  | 0 => .left 0
  | n + 1 => if n % 2 = 0 then .left (n / 2) else .right (n / 2)

@[simp]
theorem counterAlphaSeq_zero : counterAlphaSeq 0 = .left 0 :=
  rfl

/-- For `k : ℕ`, `counterAlphaSeq (2 * k + 1) = .left k`. -/
@[simp]
theorem counterAlphaSeq_odd (k : ℕ) : counterAlphaSeq (2 * k + 1) = .left k := by
  simp [counterAlphaSeq]

/-- For `k : ℕ`, `counterAlphaSeq (2 * k + 2) = .right k`. -/
@[simp]
theorem counterAlphaSeq_even (k : ℕ) : counterAlphaSeq (2 * k + 2) = .right k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [counterAlphaSeq, h1, h2]

@[simp]
theorem counterAlphaSeq_one : counterAlphaSeq 1 = .left 0 :=
  rfl

@[simp]
theorem counterAlphaSeq_two : counterAlphaSeq 2 = .right 0 :=
  rfl

private lemma counter_left_bound (k : ℕ) :
    counterRightEnd (.left k) < 1 / 3 := by
  rw [counterRightEnd_left]
  have hpos : (0 : ℝ) < 1 / (6 * (2 : ℝ) ^ k) := by positivity
  linarith

private lemma counter_right_bound (k : ℕ) :
    2 / 3 < counterLeftEnd (.right k) := by
  rw [counterLeftEnd_right]
  have hpos : (0 : ℝ) < 1 / (6 * (2 : ℝ) ^ k) := by positivity
  linarith

private lemma counter_rightEnd_left_lt_succ (k : ℕ) :
    counterRightEnd (.left k) < counterRightEnd (.left (k + 1)) := by
  rw [counterRightEnd_left, counterRightEnd_left, pow_succ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : 1 / (6 * ((2 : ℝ) ^ k * 2)) < 1 / (6 * (2 : ℝ) ^ k) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  linarith

private lemma counter_leftEnd_right_succ_lt (k : ℕ) :
    counterLeftEnd (.right (k + 1)) < counterLeftEnd (.right k) := by
  rw [counterLeftEnd_right, counterLeftEnd_right, pow_succ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : 1 / (6 * ((2 : ℝ) ^ k * 2)) < 1 / (6 * (2 : ℝ) ^ k) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  linarith

private lemma counter_left_ge_one_sixth (k : ℕ) :
    (1 / 6 : ℝ) ≤ counterRightEnd (.left k) := by
  rw [counterRightEnd_left]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h1 : 1 / (6 * (2 : ℝ) ^ k) ≤ (1 / 6 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

private lemma counter_right_le_five_sixths (k : ℕ) :
    counterLeftEnd (.right k) ≤ (5 / 6 : ℝ) := by
  rw [counterLeftEnd_right]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h1 : 1 / (6 * (2 : ℝ) ^ k) ≤ (1 / 6 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- Limit-subcover counterexample in `ℝ` for `[0, 1]`: the collection `{counterInterval α}` is
an open-interval cover (`∀ α, counterInterval α ∈ orderBasis ℝ`), the sequence `counterAlphaSeq`
realizes every step of the alternating disjoint-pair selection with strictly increasing right
endpoints of the left intervals converging to `b_* = 1 / 3 < 1`, and
`1 / 3 ∈ counterInterval .star` captures all tail terms `bSeq k` for `n₀ < k`, yet
`1 / 2 ∈ [0, 1]` is omitted from
`(⋃ j ∈ Finset.Icc 1 (2 * n₀ + 1), counterInterval (counterAlphaSeq j)) ∪ counterInterval .star`
for every `n₀ : ℕ`. -/
theorem proof_limit_subcover_counterexample :
    let bSeq : ℕ → ℝ := fun k ↦ counterRightEnd (counterAlphaSeq (2 * k + 1))
    let bStar : ℝ := 1 / 3
    (∀ α, counterInterval α ∈ orderBasis ℝ) ∧
    Set.Icc (0 : ℝ) 1 ⊆ ⋃ α, counterInterval α ∧
    ((0 : ℝ) ∈ counterInterval (counterAlphaSeq 1) ∧
      (1 : ℝ) ∈ counterInterval (counterAlphaSeq 2)) ∧
    (∀ k : ℕ, Disjoint (counterInterval (counterAlphaSeq (2 * k + 1)))
      (counterInterval (counterAlphaSeq (2 * k + 2)))) ∧
    (∀ k : ℕ,
      counterRightEnd (counterAlphaSeq (2 * k + 1)) ∈
        counterInterval (counterAlphaSeq (2 * k + 3)) ∧
      counterLeftEnd (counterAlphaSeq (2 * k + 2)) ∈
        counterInterval (counterAlphaSeq (2 * k + 4))) ∧
    (StrictMono bSeq ∧ (∀ k, bSeq k ∈ Set.Icc (0 : ℝ) 1) ∧
      IsLUB (Set.range bSeq) bStar ∧ bStar < 1 ∧ SeqConvergesTo bSeq bStar) ∧
    (bStar ∈ Set.Icc (0 : ℝ) 1 ∧ bStar ∈ counterInterval .star ∧
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ k, n₀ < k → bSeq k ∈ counterInterval .star) ∧
    (∀ n₀ : ℕ, (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ∉
        (⋃ j ∈ Finset.Icc 1 (2 * n₀ + 1), counterInterval (counterAlphaSeq j)) ∪
          counterInterval .star) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    refine Or.inl ⟨counterLeftEnd α, counterRightEnd α, ?_, rfl⟩
    cases α with
    | left k =>
      cases k with
      | zero =>
        simp only [counterLeftEnd_left_zero, counterRightEnd_left]
        norm_num
      | succ k =>
        have h := counter_left_ge_one_sixth (k + 1)
        simp only [counterLeftEnd_left_succ]
        linarith
    | right k =>
      have h := counter_right_le_five_sixths k
      simp only [counterRightEnd_right]
      linarith
    | star =>
      simp only [counterLeftEnd_star, counterRightEnd_star]
      norm_num
    | bridge =>
      simp only [counterLeftEnd_bridge, counterRightEnd_bridge]
      norm_num
  · intro x hx
    rcases lt_or_ge x (1 / 3 : ℝ) with hx1 | hx1
    · by_cases hx0 : 0 < x
      · have hgap : 0 < 1 / 3 - x := sub_pos.mpr hx1
        obtain ⟨k, hk⟩ :=
          pow_unbounded_of_one_lt (1 / (6 * (1 / 3 - x))) (by norm_num : (1 : ℝ) < 2)
        have hk' : 1 / (6 * (2 : ℝ) ^ k) < 1 / 3 - x := by
          rw [div_lt_iff₀ (by positivity)] at hk
          rw [div_lt_iff₀ (by positivity)]
          linarith
        refine mem_iUnion.mpr ⟨.left k, ?_⟩
        cases k with
        | zero =>
          simp only [mem_counterInterval_iff, counterLeftEnd_left_zero,
            counterRightEnd_left, pow_zero, mul_one] at hk' ⊢
          exact ⟨by linarith, by linarith⟩
        | succ k =>
          simp only [mem_counterInterval_iff, counterLeftEnd_left_succ, counterRightEnd_left]
          exact ⟨hx0, by linarith⟩
      · have hx_eq : x = 0 := le_antisymm (not_lt.mp hx0) hx.1
        rw [hx_eq]
        refine mem_iUnion.mpr ⟨.left 0, ?_⟩
        simp only [mem_counterInterval_iff, counterLeftEnd_left_zero, counterRightEnd_left]
        norm_num
    · rcases lt_or_ge x (5 / 12 : ℝ) with hx2 | hx2
      · refine mem_iUnion.mpr ⟨.star, ?_⟩
        simp only [mem_counterInterval_iff, counterLeftEnd_star, counterRightEnd_star]
        exact ⟨by linarith, hx2⟩
      · rcases le_or_gt x (2 / 3 : ℝ) with hx3 | hx3
        · refine mem_iUnion.mpr ⟨.bridge, ?_⟩
          simp only [mem_counterInterval_iff, counterLeftEnd_bridge, counterRightEnd_bridge]
          exact ⟨by linarith, by linarith⟩
        · have hgap : 0 < x - 2 / 3 := sub_pos.mpr hx3
          obtain ⟨k, hk⟩ :=
            pow_unbounded_of_one_lt (1 / (6 * (x - 2 / 3))) (by norm_num : (1 : ℝ) < 2)
          have hk' : 1 / (6 * (2 : ℝ) ^ k) < x - 2 / 3 := by
            rw [div_lt_iff₀ (by positivity)] at hk
            rw [div_lt_iff₀ (by positivity)]
            linarith
          refine mem_iUnion.mpr ⟨.right k, ?_⟩
          simp only [mem_counterInterval_iff, counterLeftEnd_right, counterRightEnd_right]
          exact ⟨by linarith, by linarith [hx.2]⟩
  · constructor
    · simp only [counterAlphaSeq_one, mem_counterInterval_iff, counterLeftEnd_left_zero,
        counterRightEnd_left]
      norm_num
    · simp only [counterAlphaSeq_two, mem_counterInterval_iff, counterLeftEnd_right,
        counterRightEnd_right]
      norm_num
  · intro k
    simp only [counterAlphaSeq_odd, counterAlphaSeq_even, counterInterval_def]
    refine disjoint_left.mpr fun x hxL hxR ↦ ?_
    have h1 := counter_left_bound k
    have h2 := counter_right_bound k
    linarith [hxL.2, hxR.1]
  · intro k
    have hodd : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
    have heven : 2 * k + 4 = 2 * (k + 1) + 2 := by omega
    rw [hodd, heven]
    simp only [counterAlphaSeq_odd, counterAlphaSeq_even, mem_counterInterval_iff]
    refine ⟨⟨?_, counter_rightEnd_left_lt_succ k⟩, ⟨counter_leftEnd_right_succ_lt k, ?_⟩⟩
    · simp only [counterLeftEnd_left_succ]
      linarith [counter_left_ge_one_sixth k]
    · simp only [counterRightEnd_right]
      linarith [counter_right_le_five_sixths k]
  · refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
    · refine strictMono_nat_of_lt_succ fun k ↦ ?_
      simp only [counterAlphaSeq_odd]
      exact counter_rightEnd_left_lt_succ k
    · intro k
      simp only [counterAlphaSeq_odd]
      exact ⟨by linarith [counter_left_ge_one_sixth k],
        by linarith [counter_left_bound k]⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨k, rfl⟩
        simp only [counterAlphaSeq_odd]
        exact (counter_left_bound k).le
      · intro u hu
        by_contra hlt
        have hlt' : u < 1 / 3 := lt_of_not_ge hlt
        have hgap : 0 < 1 / 3 - u := sub_pos.mpr hlt'
        obtain ⟨k, hk⟩ :=
          pow_unbounded_of_one_lt (1 / (6 * (1 / 3 - u))) (by norm_num : (1 : ℝ) < 2)
        have hk' : 1 / (6 * (2 : ℝ) ^ k) < 1 / 3 - u := by
          rw [div_lt_iff₀ (by positivity)] at hk
          rw [div_lt_iff₀ (by positivity)]
          linarith
        have hub := hu ⟨k, rfl⟩
        simp only [counterAlphaSeq_odd, counterRightEnd_left] at hub
        linarith
    · rw [seqConvergesTo_iff_tendsto, tendsto_order]
      constructor
      · intro l hl
        obtain ⟨k, hk⟩ :=
          pow_unbounded_of_one_lt (1 / (6 * (1 / 3 - l))) (by norm_num : (1 : ℝ) < 2)
        have hk' : 1 / (6 * (2 : ℝ) ^ k) < 1 / 3 - l := by
          rw [div_lt_iff₀ (by positivity)] at hk
          rw [div_lt_iff₀ (by positivity)]
          linarith
        refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
        simp only [counterAlphaSeq_odd, counterRightEnd_left]
        have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
        have hle : 1 / (6 * (2 : ℝ) ^ n) ≤ 1 / (6 * (2 : ℝ) ^ k) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · intro u hu
        refine eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
        simp only [counterAlphaSeq_odd]
        exact (counter_left_bound n).trans hu
  · refine ⟨⟨by norm_num, by norm_num⟩, ?_, 2, by norm_num, fun k hk ↦ ?_⟩
    · simp only [mem_counterInterval_iff, counterLeftEnd_star, counterRightEnd_star]
      norm_num
    · simp only [counterAlphaSeq_odd, mem_counterInterval_iff, counterLeftEnd_star,
        counterRightEnd_star, counterRightEnd_left]
      have hpow : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have hle : 1 / (6 * (2 : ℝ) ^ k) ≤ 1 / (48 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hpos : (0 : ℝ) < 1 / (6 * (2 : ℝ) ^ k) := by positivity
      exact ⟨by linarith, by linarith⟩
  · intro n₀
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rintro (hmem | hstar)
    · obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hmem
      have hcases : (∃ k, j = 2 * k + 1) ∨ (∃ k, j = 2 * k + 2) ∨ j = 0 := by
        rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · cases k with
          | zero => exact Or.inr (Or.inr rfl)
          | succ k => exact Or.inr (Or.inl ⟨k, by omega⟩)
        · exact Or.inl ⟨k, by omega⟩
      rcases hcases with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
      · simp only [counterAlphaSeq_odd, mem_counterInterval_iff] at hj
        linarith [hj.2, counter_left_bound k]
      · simp only [counterAlphaSeq_even, mem_counterInterval_iff] at hj
        linarith [hj.1, counter_right_bound k]
      · simp only [counterAlphaSeq_zero, mem_counterInterval_iff, counterRightEnd_left] at hj
        norm_num at hj
    · simp only [mem_counterInterval_iff, counterRightEnd_star] at hstar
      norm_num at hstar

end Papers.arxiv_1903_12390
