module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Constructive proof of
   Herschfeld's Convergence Theorem", arXiv:1907.02700 (submitted 2019-07-05, revised
   2020-05-22), https://arxiv.org/abs/1907.02700. Original paper copyright (c) 2019 Ran Gutin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_1907_02700.KappaSufficiency

/-!
# Reformulations of Herschfeld's Theorem and Constructivity

Section 9 (lines 586–647) of Ran Gutin, *Constructive proof of Herschfeld's Convergence Theorem*
(`arXiv:1907.02700`, revised `2020-05-22`):

1. **Ordinary 1-indexed infinite radicals**: finite depth-`m` partial radicals
   `ordinaryRadicalApprox`, convergence predicate `OrdinaryRadicalConverges`, limit
   operator `ordinaryRadical`, and exact agreement with the transfinite radical operator
   `kap` along `ordinaryToKap`.
2. **Extended-real finite limit superior and Strong HCT reformulations**: junk-free real limit
   superior predicate `IsRealLimsup` (routed through `EReal` so unbounded sequences take
   `EReal` `limsup` equal to `⊤` rather than a totalized real default), equivalence between
   existence of a finite real `limsup` and `BddAbove` for nonnegative sequences
   (`exists_isRealLimsup_iff_bddAbove`), the classical formulations `StrongHCTa`,
   `StrongHCTb`, and `StrongHCT` with their classical proofs, and the Weak Limited
   Principle of Omniscience `WLPO`.
3. **Normalized binary transition sequence and implication to `WLPO`**: prefix-conjunction
   normalization `prefixAllOnes`, the repaired sequence `herschfeldBinarySeq` whose
   partial radicals converge to `Real.goldenRatio` at a uniform geometric rate independent of the
   input binary sequence, choice-free dichotomy lemmas for its dyadic-root limit superior, the
   computable witness eliminator `herschfeldWLPOEliminator`, and `strongHCTb_imp_wlpo`
   establishing that `StrongHCTb` implies `WLPO`.
4. **Discrepancy witnesses for the un-normalized transition formula**: `rawGutinBinarySeq`
   formalizing the literal piecewise formula printed in lines 629–633 together with
   `rawGutinBinarySeq_alternating_counterexample` and
   `rawGutinBinarySeq_singleOne_counterexample`.

## Main declarations

* `ordinaryRadicalApprox`, `ordinaryRadicalApprox_def`,
  `ordinaryRadicalApprox_zero`, `ordinaryRadicalApprox_eq_kapApprox`,
  `OrdinaryRadicalConverges`, `ordinaryRadicalConverges_iff`,
  `ordinaryRadicalConverges_iff_kapConverges`, `ordinaryRadical`,
  `ordinaryRadical_def`, `OrdinaryRadicalConverges.tendsto`,
  `tendsto_ordinaryRadicalApprox_iff`, `ordinaryRadical_eq_kap`
* `IsRealLimsup`, `isRealLimsup_def`, `IsRealLimsup.unique`,
  `isRealLimsup_of_tendsto`, `isRealLimsup_const`,
  `isRealLimsup_of_eventually_const`, `exists_isRealLimsup_iff_bddAbove`,
  `StrongHCTa`, `strongHCTa_def`, `StrongHCTb`, `strongHCTb_def`,
  `StrongHCT`, `strongHCT_def`, `strongHCT_iff_and`, `strongHCT_holds`,
  `strongHCTa_holds`, `strongHCTb_holds`, `WLPO`, `wlpo_def`
* `prefixAllOnes`, `prefixAllOnes_def`, `prefixAllOnes_zero`,
  `prefixAllOnes_succ`, `prefixAllOnes_eq_true_iff`, `prefixAllOnes_eq_false_of_le`,
  `herschfeldBinarySeq`, `herschfeldBinarySeq_def`, `herschfeldBinarySeq_nonneg`,
  `ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_true`,
  `ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_false`,
  `abs_ordinaryRadicalApprox_herschfeldBinarySeq_sub_le`,
  `tendsto_ordinaryRadicalApprox_herschfeldBinarySeq`,
  `ordinaryRadicalConverges_herschfeldBinarySeq`,
  `ordinaryRadical_herschfeldBinarySeq`,
  `isRealLimsup_herschfeldBinarySeq_of_forall_true`,
  `isRealLimsup_herschfeldBinarySeq_of_eq_false`,
  `not_forall_eq_true_of_isRealLimsup_lt_one`, `forall_eq_true_of_isRealLimsup_pos`,
  `herschfeldWLPOEliminator`, `herschfeldWLPOEliminator_def`,
  `herschfeldWLPOEliminator_inl`, `herschfeldWLPOEliminator_inr`,
  `strongHCTb_imp_wlpo`
* `rawGutinBinarySeq`, `rawGutinBinarySeq_def`, `rawGutinBinarySeq_nonneg`,
  `ordinaryRadicalConverges_rawGutinBinarySeq`,
  `rawGutinBinarySeq_alternating_counterexample`,
  `rawGutinBinarySeq_singleOne_counterexample`

## Source correspondence

Read against `constructive-herschfeld.tex` (`arXiv:1907.02700`, revised `2020-05-22`):

* Section 9 (lines 586–616):
  `ordinaryRadicalApprox`, `ordinaryRadicalApprox_def`,
  `ordinaryRadicalApprox_zero`, `ordinaryRadicalApprox_eq_kapApprox`,
  `OrdinaryRadicalConverges`, `ordinaryRadicalConverges_iff`,
  `ordinaryRadicalConverges_iff_kapConverges`, `ordinaryRadical`,
  `ordinaryRadical_def`, `OrdinaryRadicalConverges.tendsto`,
  `tendsto_ordinaryRadicalApprox_iff`, `ordinaryRadical_eq_kap`, `IsRealLimsup`,
  `isRealLimsup_def`, `IsRealLimsup.unique`, `isRealLimsup_of_tendsto`,
  `isRealLimsup_const`, `isRealLimsup_of_eventually_const`,
  `exists_isRealLimsup_iff_bddAbove`, `StrongHCTa`, `strongHCTa_def`,
  `StrongHCTb`, `strongHCTb_def`, `StrongHCT`, `strongHCT_def`,
  `strongHCT_iff_and`, `strongHCT_holds`, `strongHCTa_holds`,
  `strongHCTb_holds`, `WLPO`, `wlpo_def`.
* Theorem 3 (lines 618–645):
  `prefixAllOnes`, `prefixAllOnes_def`, `prefixAllOnes_zero`,
  `prefixAllOnes_succ`, `prefixAllOnes_eq_true_iff`, `prefixAllOnes_eq_false_of_le`,
  `herschfeldBinarySeq`, `herschfeldBinarySeq_def`, `herschfeldBinarySeq_nonneg`,
  `ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_true`,
  `ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_false`,
  `abs_ordinaryRadicalApprox_herschfeldBinarySeq_sub_le`,
  `tendsto_ordinaryRadicalApprox_herschfeldBinarySeq`,
  `ordinaryRadicalConverges_herschfeldBinarySeq`,
  `ordinaryRadical_herschfeldBinarySeq`,
  `isRealLimsup_herschfeldBinarySeq_of_forall_true`,
  `isRealLimsup_herschfeldBinarySeq_of_eq_false`,
  `not_forall_eq_true_of_isRealLimsup_lt_one`, `forall_eq_true_of_isRealLimsup_pos`,
  `herschfeldWLPOEliminator`, `herschfeldWLPOEliminator_def`,
  `herschfeldWLPOEliminator_inl`, `herschfeldWLPOEliminator_inr`,
  `strongHCTb_imp_wlpo`, `rawGutinBinarySeq`, `rawGutinBinarySeq_def`,
  `rawGutinBinarySeq_nonneg`, `ordinaryRadicalConverges_rawGutinBinarySeq`,
  `rawGutinBinarySeq_alternating_counterexample`,
  `rawGutinBinarySeq_singleOne_counterexample`.

## Formalization notes

In the proof of Theorem 3 (lines 629–641 of `constructive-herschfeld.tex`, `arXiv:1907.02700`),
the auxiliary sequence `c_n` defined from an arbitrary binary sequence `b_n` sets `c_n = 1` if
`b_n = 1`, `c_n = φ` if `b_{n-1} = 1` and `b_n = 0`, and `c_n = 0` otherwise (`rawGutinBinarySeq`).
Two formalization adjustments are needed for the stated properties on lines 635–641:

1. Without normalizing `b` to its running prefix conjunction (`prefixAllOnes`), a binary
   sequence with `0`s followed by infinitely many `1`s — such as `b_k = k mod 2` — satisfies
   `b_2 = 0` while `limsup_{k → ∞} c_k ^ (2 ^ (-k)) = 1 > 0` and its infinite radical exceeds `φ`
   (`rawGutinBinarySeq_alternating_counterexample`).
2. Even on a non-increasing binary sequence such as `b_0 = b_1 = 1, b_2 = b_3 = ... = 0`, placing
   `φ` rather than `φ ^ 2` at the first `0` index yields `√(1 + √φ) < φ` because `c_{n_0}` sits
   under its own inner square root (`rawGutinBinarySeq_singleOne_counterexample`).

Normalizing `b` via `prefixAllOnes` and placing `Real.goldenRatio ^ 2` at the unique first
`false` index (`herschfeldBinarySeq`) ensures exact collapse to `Real.goldenRatio` after the
transition (`ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_false`), uniform convergence to
`Real.goldenRatio` (`tendsto_ordinaryRadicalApprox_herschfeldBinarySeq`), and the Constructive
`WLPO` reduction (`strongHCTb_imp_wlpo`).
-/

public section

namespace Papers.arxiv_1907_02700

open Filter Set Topology Real


/-! ### 1. Ordinary 1-indexed infinite radicals -/

/-- Depth-`m` partial ordinary infinite radical `√(a 1 + √(a 2 + ... + √(a m)))` of a 1-indexed
sequence `a : ℕ+ → ℝ`. -/
noncomputable def ordinaryRadicalApprox (a : ℕ+ → ℝ) (m : ℕ) : ℝ :=
  nestedSqrt (fun k ↦ a ⟨k + 1, Nat.succ_pos k⟩) (fun _ ↦ 1) m 0

theorem ordinaryRadicalApprox_def (a : ℕ+ → ℝ) (m : ℕ) :
    ordinaryRadicalApprox a m =
      nestedSqrt (fun k ↦ a ⟨k + 1, Nat.succ_pos k⟩) (fun _ ↦ 1) m 0 := by rfl

@[simp, grind =] theorem ordinaryRadicalApprox_zero (a : ℕ+ → ℝ) :
    ordinaryRadicalApprox a 0 = 0 := by
  rw [ordinaryRadicalApprox_def, nestedSqrt_zero]

/-- For any nonnegative sequence `a : ℕ+ → ℝ`, the depth-`m` partial ordinary radical agrees with
the transfinite radical approximant `kapApprox (ordinaryToKap a) m`. -/
theorem ordinaryRadicalApprox_eq_kapApprox {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) (m : ℕ) :
    ordinaryRadicalApprox a m = kapApprox (ordinaryToKap a) m := by
  rw [ordinaryRadicalApprox_def, kapApprox_ordinaryToKap ha]

/-- Convergence predicate for the partial ordinary infinite radicals `ordinaryRadicalApprox a`.
-/
def OrdinaryRadicalConverges (a : ℕ+ → ℝ) : Prop :=
  ∃ L : ℝ, Tendsto (ordinaryRadicalApprox a) atTop (𝓝 L)

@[simp, grind =] theorem ordinaryRadicalConverges_iff (a : ℕ+ → ℝ) :
    OrdinaryRadicalConverges a ↔
      ∃ L : ℝ, Tendsto (ordinaryRadicalApprox a) atTop (𝓝 L) := by rfl

/-- For any nonnegative sequence `a : ℕ+ → ℝ`, `OrdinaryRadicalConverges a` is equivalent to
`KapConverges (ordinaryToKap a)`. -/
theorem ordinaryRadicalConverges_iff_kapConverges {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    OrdinaryRadicalConverges a ↔ KapConverges (ordinaryToKap a) := by
  rw [ordinaryRadicalConverges_iff, kapConverges_ordinaryToKap_iff ha]
  rfl

/-- Limit value `√(a 1 + √(a 2 + ...))` of the ordinary infinite radical associated with
`a : ℕ+ → ℝ`. -/
noncomputable def ordinaryRadical (a : ℕ+ → ℝ) : ℝ :=
  limUnder atTop (ordinaryRadicalApprox a)

theorem ordinaryRadical_def (a : ℕ+ → ℝ) :
    ordinaryRadical a = limUnder atTop (ordinaryRadicalApprox a) := by rfl

/-- When `OrdinaryRadicalConverges a` holds, `ordinaryRadicalApprox a` converges to
`ordinaryRadical a`. -/
theorem OrdinaryRadicalConverges.tendsto {a : ℕ+ → ℝ} (hc : OrdinaryRadicalConverges a) :
    Tendsto (ordinaryRadicalApprox a) atTop (𝓝 (ordinaryRadical a)) := by
  obtain ⟨_, hL⟩ := hc
  rwa [ordinaryRadical_def, hL.limUnder_eq]

/-- `ordinaryRadicalApprox a` converges to `L` if and only if
`OrdinaryRadicalConverges a` holds and `ordinaryRadical a = L`. -/
theorem tendsto_ordinaryRadicalApprox_iff {a : ℕ+ → ℝ} {L : ℝ} :
    Tendsto (ordinaryRadicalApprox a) atTop (𝓝 L) ↔
      OrdinaryRadicalConverges a ∧ ordinaryRadical a = L :=
  ⟨fun h ↦ ⟨⟨L, h⟩, by rw [ordinaryRadical_def, h.limUnder_eq]⟩,
    fun ⟨hc, hL⟩ ↦ hL ▸ hc.tendsto⟩

/-- For any nonnegative sequence `a : ℕ+ → ℝ`, `ordinaryRadical a` equals
`kap (ordinaryToKap a)`. -/
theorem ordinaryRadical_eq_kap {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ordinaryRadical a = kap (ordinaryToKap a) := by
  rw [ordinaryRadical_def, kap_def, funext (ordinaryRadicalApprox_eq_kapApprox ha)]

/-! ### 2. Extended-real finite limit superior and Strong HCT formulations -/

/-- Finite real limit superior predicate `limsup_{k → ∞} u k = M`, routed through `EReal` so that
unbounded-above sequences (whose `EReal` `limsup` is `⊤`) and sequences diverging to `-∞` (whose
`EReal` `limsup` is `⊥`) never match a finite real value `M : ℝ`. -/
def IsRealLimsup (u : ℕ+ → ℝ) (M : ℝ) : Prop :=
  Filter.limsup (fun k : ℕ+ ↦ (u k : EReal)) atTop = (M : EReal)

theorem isRealLimsup_def (u : ℕ+ → ℝ) (M : ℝ) :
    IsRealLimsup u M ↔
      Filter.limsup (fun k : ℕ+ ↦ (u k : EReal)) atTop = (M : EReal) := by rfl

/-- Uniqueness of the finite real limit superior of a sequence `u : ℕ+ → ℝ`. -/
theorem IsRealLimsup.unique {u : ℕ+ → ℝ} {M₁ M₂ : ℝ}
    (h₁ : IsRealLimsup u M₁) (h₂ : IsRealLimsup u M₂) : M₁ = M₂ :=
  EReal.coe_injective (h₁.symm.trans h₂)

/-- Every convergent real sequence `u : ℕ+ → ℝ` with limit `M` satisfies `IsRealLimsup u M`. -/
theorem isRealLimsup_of_tendsto {u : ℕ+ → ℝ} {M : ℝ} (h : Tendsto u atTop (𝓝 M)) :
    IsRealLimsup u M := by
  rw [isRealLimsup_def]
  let v : ℕ+ → EReal := fun k ↦ (u k : EReal)
  have hub : ∀ ε : ℝ, 0 < ε → Filter.limsup v atTop ≤ ((M + ε : ℝ) : EReal) := fun ε hε ↦ by
    have hev : ∀ᶠ k : ℕ+ in atTop, u k < M + ε := h.eventually (gt_mem_nhds (by linarith))
    exact Filter.limsup_le_of_le
      (h := hev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk.le)
  have hlb : ∀ ε : ℝ, 0 < ε → ((M - ε : ℝ) : EReal) ≤ Filter.limsup v atTop := fun ε hε ↦ by
    have hev : ∀ᶠ k : ℕ+ in atTop, M - ε < u k := h.eventually (lt_mem_nhds (by linarith))
    exact Filter.le_limsup_of_frequently_le
      ((hev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk.le).frequently)
  have h1 := hub 1 zero_lt_one
  have h2 := hlb 1 zero_lt_one
  generalize hL : Filter.limsup v atTop = L at h1 h2 hub hlb
  cases L using EReal.rec with
  | bot => exact absurd h2 (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
  | coe M' =>
    rw [EReal.coe_eq_coe_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hε : 0 < (M - M') / 2 := by linarith
      have hle : M - (M - M') / 2 ≤ M' := EReal.coe_le_coe_iff.mp (hlb _ hε)
      linarith
    · have hε : 0 < (M' - M) / 2 := by linarith
      have hle : M' ≤ M + (M' - M) / 2 := EReal.coe_le_coe_iff.mp (hub _ hε)
      linarith

/-- The constant sequence `fun _ ↦ c` has finite real limit superior `c`. -/
@[simp] theorem isRealLimsup_const (c : ℝ) : IsRealLimsup (fun _ ↦ c) c :=
  isRealLimsup_of_tendsto tendsto_const_nhds

/-- Any sequence `u : ℕ+ → ℝ` that is eventually equal to `c` has finite real limit superior `c`. -/
theorem isRealLimsup_of_eventually_const {u : ℕ+ → ℝ} {c : ℝ}
    (h : ∃ N : ℕ+, ∀ k ≥ N, u k = c) : IsRealLimsup u c := by
  obtain ⟨N, hN⟩ := h
  exact isRealLimsup_of_tendsto (tendsto_atTop_of_eventually_const hN)

/-- For a nonnegative sequence `u : ℕ+ → ℝ`, a finite real limit superior exists if and only if
`Set.range u` is bounded above. -/
theorem exists_isRealLimsup_iff_bddAbove {u : ℕ+ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    (∃ M : ℝ, IsRealLimsup u M) ↔ BddAbove (Set.range u) := by
  let v : ℕ+ → EReal := fun k ↦ (u k : EReal)
  constructor
  · rintro ⟨M, hM⟩
    rw [isRealLimsup_def] at hM
    have hlt_top : Filter.limsup v atTop < ((M + 1 : ℝ) : EReal) := by
      rw [hM]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_one M)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt_top)
    have hfin : {k : ℕ+ | k < N}.Finite :=
      Set.Finite.of_injOn (f := Subtype.val) (fun k hk ↦ show k.val ∈ Set.Iio N.val from hk)
        Subtype.val_injective.injOn (Set.finite_Iio N.val)
    obtain ⟨B₀, hB₀⟩ := (hfin.image u).bddAbove
    refine ⟨max B₀ (M + 1), ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k N with hlt | hge
    · exact (hB₀ ⟨k, hlt, rfl⟩).trans (le_max_left _ _)
    · exact (EReal.coe_lt_coe_iff.mp (hN k hge)).le.trans (le_max_right _ _)
  · rintro ⟨B, hB⟩
    have hub : Filter.limsup v atTop ≤ (B : EReal) :=
      Filter.limsup_le_of_le
        (h := Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hB ⟨k, rfl⟩))
    have hlb : ((0 : ℝ) : EReal) ≤ Filter.limsup v atTop :=
      Filter.le_limsup_of_frequently_le
        ((Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hu k)).frequently)
    generalize hL : Filter.limsup v atTop = L at hub hlb
    cases L using EReal.rec with
    | bot => exact absurd hlb (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact absurd hub (not_le_of_gt (EReal.coe_lt_top _))
    | coe M => exact ⟨M, hL⟩

/-- Sufficiency direction ("Strong HCT a") of Herschfeld's convergence theorem: for any nonnegative
sequence `a : ℕ+ → ℝ`, existence of a finite real limit superior of `k ↦ (a k) ^ (2 ^ (-k))`
implies convergence of the ordinary infinite radical. -/
def StrongHCTa : Prop :=
  ∀ a : ℕ+ → ℝ, (∀ k, 0 ≤ a k) →
    (∃ M : ℝ, IsRealLimsup (fun k ↦ (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M) →
    OrdinaryRadicalConverges a

theorem strongHCTa_def :
    StrongHCTa ↔ ∀ a : ℕ+ → ℝ, (∀ k, 0 ≤ a k) →
      (∃ M : ℝ, IsRealLimsup (fun k ↦ (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M) →
      OrdinaryRadicalConverges a := by rfl

/-- Necessity direction ("Strong HCT b") of Herschfeld's convergence theorem: for any nonnegative
sequence `a : ℕ+ → ℝ`, convergence of the ordinary infinite radical implies existence of a finite
real limit superior of `k ↦ (a k) ^ (2 ^ (-k))`. -/
def StrongHCTb : Prop :=
  ∀ a : ℕ+ → ℝ, (∀ k, 0 ≤ a k) →
    OrdinaryRadicalConverges a →
    ∃ M : ℝ, IsRealLimsup (fun k ↦ (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M

theorem strongHCTb_def :
    StrongHCTb ↔ ∀ a : ℕ+ → ℝ, (∀ k, 0 ≤ a k) →
      OrdinaryRadicalConverges a →
      ∃ M : ℝ, IsRealLimsup (fun k ↦ (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M := by rfl

/-- Full limit-superior formulation ("Strong HCT") of Herschfeld's convergence theorem: for any
nonnegative sequence `a : ℕ+ → ℝ`, the ordinary infinite radical converges if and only if
`k ↦ (a k) ^ (2 ^ (-k))` admits a finite real limit superior. -/
def StrongHCT : Prop :=
  ∀ a : ℕ+ → ℝ, (∀ k, 0 ≤ a k) →
    (OrdinaryRadicalConverges a ↔
      ∃ M : ℝ, IsRealLimsup (fun k ↦ (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M)

theorem strongHCT_def :
    StrongHCT ↔ ∀ a : ℕ+ → ℝ, (∀ k, 0 ≤ a k) →
      (OrdinaryRadicalConverges a ↔
        ∃ M : ℝ, IsRealLimsup (fun k ↦ (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M) := by rfl

/-- `StrongHCT` is equivalent to the conjunction `StrongHCTa ∧ StrongHCTb`. -/
theorem strongHCT_iff_and : StrongHCT ↔ StrongHCTa ∧ StrongHCTb := by
  rw [strongHCT_def, strongHCTa_def, strongHCTb_def]
  exact ⟨fun h ↦ ⟨fun a ha hM ↦ (h a ha).mpr hM, fun a ha hc ↦ (h a ha).mp hc⟩,
    fun ⟨ha_dir, hb_dir⟩ a ha ↦ ⟨hb_dir a ha, ha_dir a ha⟩⟩

/-- Classical validity of `StrongHCT` via Herschfeld's boundedness criterion and
`exists_isRealLimsup_iff_bddAbove`. -/
theorem strongHCT_holds : StrongHCT := by
  rw [strongHCT_def]
  intro a ha
  rw [ordinaryRadicalConverges_iff, funext (ordinaryRadicalApprox_def a),
    herschfeld_tendsto_nestedSqrt_iff (fun k ↦ ha ⟨k + 1, Nat.succ_pos k⟩),
    exists_isRealLimsup_iff_bddAbove (fun k ↦ Real.rpow_nonneg (ha k) _)]
  have hrange : Set.range (fun k : ℕ ↦
      (a ⟨k + 1, Nat.succ_pos k⟩) ^ ((2 : ℝ) ^ (-(k + 1 : ℤ)))) =
      Set.range (fun k : ℕ+ ↦ (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) := by
    ext x
    simp only [Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k + 1, Nat.succ_pos k⟩, by simp⟩
    · rintro ⟨p, rfl⟩
      refine ⟨p.val - 1, ?_⟩
      have hp : (⟨p.val - 1 + 1, Nat.succ_pos (p.val - 1)⟩ : ℕ+) = p :=
        Subtype.ext (Nat.sub_add_cancel p.2)
      rw [hp]
      congr 2
      have hp1 : p.val ≥ 1 := p.2
      omega
  rw [hrange]

/-- Classical validity of `StrongHCTa`. -/
theorem strongHCTa_holds : StrongHCTa := (strongHCT_iff_and.mp strongHCT_holds).1

/-- Classical validity of `StrongHCTb`. -/
theorem strongHCTb_holds : StrongHCTb := (strongHCT_iff_and.mp strongHCT_holds).2

/-- The Weak Limited Principle of Omniscience (`WLPO`): for every infinite binary sequence
`b : ℕ+ → Bool`, either all terms equal `true` or not all terms equal `true`. -/
def WLPO : Prop :=
  ∀ b : ℕ+ → Bool, (∀ n, b n = true) ∨ ¬ (∀ n, b n = true)

theorem wlpo_def :
    WLPO ↔ ∀ b : ℕ+ → Bool, (∀ n, b n = true) ∨ ¬ (∀ n, b n = true) := by rfl

/-! ### 3. Normalized binary transition sequence and implication to `WLPO` -/

/-- Prefix-conjunction normalization of a binary sequence `b : ℕ+ → Bool`: `prefixAllOnes b k` is
`true` if and only if `b j = true` for all `1 ≤ j ≤ k`. -/
def prefixAllOnes (b : ℕ+ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => prefixAllOnes b k && b ⟨k + 1, Nat.succ_pos k⟩

theorem prefixAllOnes_def (b : ℕ+ → Bool) (m : ℕ) :
    prefixAllOnes b m =
      match m with
      | 0 => true
      | k + 1 => prefixAllOnes b k && b ⟨k + 1, Nat.succ_pos k⟩ := by
  cases m <;> rfl

@[simp, grind =] theorem prefixAllOnes_zero (b : ℕ+ → Bool) : prefixAllOnes b 0 = true := by rfl

@[simp, grind =] theorem prefixAllOnes_succ (b : ℕ+ → Bool) (k : ℕ) :
    prefixAllOnes b (k + 1) = (prefixAllOnes b k && b ⟨k + 1, Nat.succ_pos k⟩) := by rfl

/-- `prefixAllOnes b k = true` holds if and only if `b j = true` for all `j : ℕ+` with
`j.val ≤ k`. -/
theorem prefixAllOnes_eq_true_iff (b : ℕ+ → Bool) (k : ℕ) :
    prefixAllOnes b k = true ↔ ∀ j : ℕ+, j.val ≤ k → b j = true := by
  induction k with
  | zero =>
    simp only [prefixAllOnes_zero, true_iff]
    intro j hj
    exact absurd hj (Nat.not_le_of_gt j.2)
  | succ k ih =>
    rw [prefixAllOnes_succ, Bool.and_eq_true, ih]
    refine ⟨fun ⟨hk, hsucc⟩ j hj ↦ ?_, fun h ↦
      ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h ⟨k + 1, Nat.succ_pos k⟩ le_rfl⟩⟩
    rcases Nat.of_le_succ hj with hle | heq
    · exact hk j hle
    · rw [show j = ⟨k + 1, Nat.succ_pos k⟩ from Subtype.ext heq]
      exact hsucc

/-- Antotonicity of `prefixAllOnes b`: once `prefixAllOnes b k = false`, it remains `false` at
every `m ≥ k`. -/
theorem prefixAllOnes_eq_false_of_le {b : ℕ+ → Bool} {k m : ℕ}
    (hk : prefixAllOnes b k = false) (hkm : k ≤ m) : prefixAllOnes b m = false := by
  induction m with
  | zero =>
    rw [Nat.le_zero.mp hkm] at hk
    exact hk
  | succ m ih =>
    rcases Nat.of_le_succ hkm with hle | rfl
    · rw [prefixAllOnes_succ, ih hle, Bool.false_and]
    · exact hk

private lemma prefixAllOnes_eq_true_of_le {b : ℕ+ → Bool} {k m : ℕ}
    (hm : prefixAllOnes b m = true) (hkm : k ≤ m) : prefixAllOnes b k = true := by
  cases hk : prefixAllOnes b k with
  | true => rfl
  | false =>
    rw [prefixAllOnes_eq_false_of_le hk hkm] at hm
    exact absurd hm Bool.false_ne_true

private lemma exists_transition_of_prefixAllOnes_eq_false {b : ℕ+ → Bool} {m : ℕ}
    (hm : prefixAllOnes b m = false) :
    ∃ d : ℕ, d < m ∧ prefixAllOnes b d = true ∧ prefixAllOnes b (d + 1) = false := by
  induction m with
  | zero => simp at hm
  | succ k ih =>
    cases hk : prefixAllOnes b k with
    | false =>
      obtain ⟨d, hd, htrue, hfalse⟩ := ih hk
      exact ⟨d, Nat.lt_succ_of_lt hd, htrue, hfalse⟩
    | true =>
      exact ⟨k, Nat.lt_succ_self k, hk, hm⟩

private lemma sqrt_iterate_zero (r : ℕ) : Real.sqrt^[r] 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, Real.sqrt_zero]

/-- Normalized Herschfeld binary transition sequence associated with `b : ℕ+ → Bool`: equals `1`
while all prefix bits through `n` are `true`, equals `Real.goldenRatio ^ 2` at the unique first
index where `b` turns `false`, and vanishes strictly thereafter. -/
noncomputable def herschfeldBinarySeq (b : ℕ+ → Bool) (n : ℕ+) : ℝ :=
  if prefixAllOnes b n.val then 1
  else if prefixAllOnes b (n.val - 1) then Real.goldenRatio ^ 2
  else 0

theorem herschfeldBinarySeq_def (b : ℕ+ → Bool) (n : ℕ+) :
    herschfeldBinarySeq b n =
      if prefixAllOnes b n.val then 1
      else if prefixAllOnes b (n.val - 1) then Real.goldenRatio ^ 2
      else 0 := by rfl

/-- Every term of `herschfeldBinarySeq b` is nonnegative. -/
theorem herschfeldBinarySeq_nonneg (b : ℕ+ → Bool) (n : ℕ+) :
    0 ≤ herschfeldBinarySeq b n := by
  rw [herschfeldBinarySeq_def]
  split_ifs
  · exact zero_le_one
  · exact sq_nonneg Real.goldenRatio
  · exact le_rfl

/-- When `prefixAllOnes b m = true`, the depth-`m` partial radical of
`herschfeldBinarySeq b` coincides with the depth-`m` constant-`1` nested radical. -/
theorem ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_true {b : ℕ+ → Bool} {m : ℕ}
    (hm : prefixAllOnes b m = true) :
    ordinaryRadicalApprox (herschfeldBinarySeq b) m =
      nestedSqrt (fun _ ↦ 1) (fun _ ↦ 1) m 0 := by
  rw [ordinaryRadicalApprox_def, ← continuedComp_sqrt_eq_nestedSqrt,
    ← continuedComp_sqrt_eq_nestedSqrt]
  refine continuedComp_congr fun k hk ↦ ?_
  have htrue : prefixAllOnes b (k + 1) = true := prefixAllOnes_eq_true_of_le hm hk
  rw [herschfeldBinarySeq_def b ⟨k + 1, Nat.succ_pos k⟩]
  simp only [PNat.mk_coe, htrue, ↓reduceIte]

/-- When `prefixAllOnes b m = false`, the depth-`m` partial radical of
`herschfeldBinarySeq b` evaluates to `Real.goldenRatio`. -/
theorem ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_false {b : ℕ+ → Bool} {m : ℕ}
    (hm : prefixAllOnes b m = false) :
    ordinaryRadicalApprox (herschfeldBinarySeq b) m = Real.goldenRatio := by
  obtain ⟨d, hdm, htrue, hfalse⟩ := exists_transition_of_prefixAllOnes_eq_false hm
  let r := m - (d + 1)
  have hmr : m = d + (r + 1) := by dsimp only [r]; omega
  let c : ℕ → ℝ := fun k ↦ herschfeldBinarySeq b ⟨k + 1, Nat.succ_pos k⟩
  rw [ordinaryRadicalApprox_def, ← continuedComp_sqrt_eq_nestedSqrt]
  change continuedComp Real.sqrt c m 0 = Real.goldenRatio
  rw [hmr, continuedComp_add, continuedComp_succ]
  have htail : continuedComp Real.sqrt (fun k ↦ c (d + (k + 1))) r 0 = 0 := by
    rw [continuedComp_congr (b := fun _ ↦ 0) fun k _ ↦ ?_, continuedComp_const_zero,
      sqrt_iterate_zero]
    dsimp only [c]
    rw [herschfeldBinarySeq_def b ⟨d + (k + 1) + 1, Nat.succ_pos _⟩]
    have hf1 : prefixAllOnes b (d + (k + 1) + 1) = false :=
      prefixAllOnes_eq_false_of_le hfalse (by omega)
    have hf2 : prefixAllOnes b (d + (k + 1) + 1 - 1) = false :=
      prefixAllOnes_eq_false_of_le hfalse (by omega)
    simp only [PNat.mk_coe, hf1, hf2, Bool.false_eq_true, ↓reduceIte]
  have hcd : c d = Real.goldenRatio ^ 2 := by
    dsimp only [c]
    rw [herschfeldBinarySeq_def b ⟨d + 1, Nat.succ_pos d⟩]
    have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    simp only [PNat.mk_coe, hfalse, hsub, htrue, Bool.false_eq_true, ↓reduceIte]
  rw [htail, add_zero, hcd, Real.sqrt_sq Real.goldenRatio_pos.le]
  rw [continuedComp_congr (b := fun _ ↦ 1) fun k hk ↦ ?_,
    continuedComp_sqrt_const_one_goldenRatio]
  dsimp only [c]
  rw [herschfeldBinarySeq_def b ⟨k + 1, Nat.succ_pos k⟩]
  simp only [PNat.mk_coe, prefixAllOnes_eq_true_of_le htrue hk, ↓reduceIte]

/-- Uniform geometric convergence rate of `ordinaryRadicalApprox (herschfeldBinarySeq b)`
to `Real.goldenRatio`, independent of the binary sequence `b : ℕ+ → Bool`. -/
theorem abs_ordinaryRadicalApprox_herschfeldBinarySeq_sub_le (b : ℕ+ → Bool) (m : ℕ) :
    |ordinaryRadicalApprox (herschfeldBinarySeq b) m - Real.goldenRatio| ≤
      (Real.goldenRatio⁻¹) ^ m * Real.goldenRatio := by
  cases hm : prefixAllOnes b m with
  | false =>
    rw [ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_false hm, sub_self, abs_zero]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) m)
      Real.goldenRatio_pos.le
  | true =>
    rw [ordinaryRadicalApprox_herschfeldBinarySeq_of_eq_true hm, ← continuedComp_sqrt_eq_nestedSqrt]
    have hle := abs_continuedComp_sqrt_const_one_sub_goldenRatio_le (le_rfl : (0 : ℝ) ≤ 0) m
    rwa [zero_sub, abs_neg, abs_of_pos Real.goldenRatio_pos] at hle

/-- For every binary sequence `b : ℕ+ → Bool`, the partial radicals
`ordinaryRadicalApprox (herschfeldBinarySeq b)` converge to `Real.goldenRatio`. -/
theorem tendsto_ordinaryRadicalApprox_herschfeldBinarySeq (b : ℕ+ → Bool) :
    Tendsto (ordinaryRadicalApprox (herschfeldBinarySeq b)) atTop (𝓝 Real.goldenRatio) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun m ↦ (Real.goldenRatio⁻¹) ^ m * Real.goldenRatio)
    (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_ordinaryRadicalApprox_herschfeldBinarySeq_sub_le b m
  · have hlt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    have hnn : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).mul_const Real.goldenRatio

/-- `herschfeldBinarySeq b` has a convergent ordinary infinite radical for every
`b : ℕ+ → Bool`. -/
theorem ordinaryRadicalConverges_herschfeldBinarySeq (b : ℕ+ → Bool) :
    OrdinaryRadicalConverges (herschfeldBinarySeq b) :=
  ⟨Real.goldenRatio, tendsto_ordinaryRadicalApprox_herschfeldBinarySeq b⟩

/-- Evaluation `ordinaryRadical (herschfeldBinarySeq b) = Real.goldenRatio` for every
`b : ℕ+ → Bool`. -/
@[simp, grind =] theorem ordinaryRadical_herschfeldBinarySeq (b : ℕ+ → Bool) :
    ordinaryRadical (herschfeldBinarySeq b) = Real.goldenRatio :=
  (tendsto_ordinaryRadicalApprox_iff.mp (tendsto_ordinaryRadicalApprox_herschfeldBinarySeq b)).2

/-- When `b n = true` for all `n : ℕ+`, the dyadic roots of `herschfeldBinarySeq b` are
identically `1`, so their real limit superior is `1`. -/
theorem isRealLimsup_herschfeldBinarySeq_of_forall_true {b : ℕ+ → Bool}
    (hb : ∀ n, b n = true) :
    IsRealLimsup (fun k ↦ (herschfeldBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) 1 := by
  refine isRealLimsup_of_eventually_const ⟨1, fun k _ ↦ ?_⟩
  have hpref : prefixAllOnes b k.val = true :=
    (prefixAllOnes_eq_true_iff b k.val).mpr fun j _ ↦ hb j
  rw [herschfeldBinarySeq_def]
  simp only [hpref, ↓reduceIte, Real.one_rpow]

/-- When `b n₀ = false` at some index `n₀ : ℕ+`, the dyadic roots of `herschfeldBinarySeq b`
vanish for all `k > n₀`, so their real limit superior is `0`. -/
theorem isRealLimsup_herschfeldBinarySeq_of_eq_false {b : ℕ+ → Bool} {n₀ : ℕ+}
    (hb : b n₀ = false) :
    IsRealLimsup (fun k ↦ (herschfeldBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) 0 := by
  have hpref_n₀ : prefixAllOnes b n₀.val = false := by
    cases hn₀ : prefixAllOnes b n₀.val with
    | false => rfl
    | true =>
      have htrue := (prefixAllOnes_eq_true_iff b n₀.val).mp hn₀ n₀ le_rfl
      rw [hb] at htrue
      exact absurd htrue Bool.false_ne_true
  refine isRealLimsup_of_eventually_const ⟨⟨n₀.val + 1, Nat.succ_pos _⟩, fun k hk ↦ ?_⟩
  have hk_sub : n₀.val ≤ k.val - 1 := by
    change n₀.val + 1 ≤ k.val at hk
    omega
  have hk_val : n₀.val ≤ k.val := by
    change n₀.val + 1 ≤ k.val at hk
    omega
  have hf1 : prefixAllOnes b k.val = false := prefixAllOnes_eq_false_of_le hpref_n₀ hk_val
  have hf2 : prefixAllOnes b (k.val - 1) = false := prefixAllOnes_eq_false_of_le hpref_n₀ hk_sub
  have hexp_ne : ((2 : ℝ) ^ (-(k.val : ℤ))) ≠ 0 := zpow_ne_zero _ two_ne_zero
  rw [herschfeldBinarySeq_def, hf1, hf2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Real.zero_rpow hexp_ne

/-- If the real limit superior `M` of the dyadic roots of `herschfeldBinarySeq b` satisfies
`M < 1`, then `¬ (∀ n, b n = true)`. -/
theorem not_forall_eq_true_of_isRealLimsup_lt_one {b : ℕ+ → Bool} {M : ℝ}
    (hM : IsRealLimsup (fun k ↦ (herschfeldBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M)
    (hlt : M < 1) : ¬ (∀ n, b n = true) := by
  intro hall
  exact hlt.ne (hM.unique (isRealLimsup_herschfeldBinarySeq_of_forall_true hall))

/-- Choice-free implication: if the real limit superior `M` of the dyadic roots of
`herschfeldBinarySeq b` satisfies `0 < M`, then `b n = true` for every `n : ℕ+`. -/
theorem forall_eq_true_of_isRealLimsup_pos {b : ℕ+ → Bool} {M : ℝ}
    (hM : IsRealLimsup (fun k ↦ (herschfeldBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M)
    (hpos : 0 < M) : ∀ n, b n = true := by
  intro n
  cases hb : b n with
  | true => rfl
  | false => exact absurd (hM.unique (isRealLimsup_herschfeldBinarySeq_of_eq_false hb)) hpos.ne'

/-- Computable `Type`-level witness eliminator extracting a decision
`PSum (∀ n, b n = true) (¬ ∀ n, b n = true)` from any finite real limit superior `M` of the dyadic
roots of `herschfeldBinarySeq b` and a cotransitivity witness `PSum (M < 1) (0 < M)`. -/
def herschfeldWLPOEliminator (b : ℕ+ → Bool) (M : ℝ)
    (hM : IsRealLimsup (fun k ↦ (herschfeldBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M)
    (hcot : PSum (M < 1) (0 < M)) :
    PSum (∀ n, b n = true) (¬ ∀ n, b n = true) :=
  match hcot with
  | PSum.inl hlt => PSum.inr (not_forall_eq_true_of_isRealLimsup_lt_one hM hlt)
  | PSum.inr hpos => PSum.inl (forall_eq_true_of_isRealLimsup_pos hM hpos)

theorem herschfeldWLPOEliminator_def (b : ℕ+ → Bool) (M : ℝ)
    (hM : IsRealLimsup (fun k ↦ (herschfeldBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M)
    (hcot : PSum (M < 1) (0 < M)) :
    herschfeldWLPOEliminator b M hM hcot =
      match hcot with
      | PSum.inl hlt => PSum.inr (not_forall_eq_true_of_isRealLimsup_lt_one hM hlt)
      | PSum.inr hpos => PSum.inl (forall_eq_true_of_isRealLimsup_pos hM hpos) := by rfl

@[simp, grind =] theorem herschfeldWLPOEliminator_inl (b : ℕ+ → Bool) (M : ℝ)
    (hM : IsRealLimsup (fun k ↦ (herschfeldBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M)
    (hlt : M < 1) :
    herschfeldWLPOEliminator b M hM (PSum.inl hlt) =
      PSum.inr (not_forall_eq_true_of_isRealLimsup_lt_one hM hlt) := by rfl

@[simp, grind =] theorem herschfeldWLPOEliminator_inr (b : ℕ+ → Bool) (M : ℝ)
    (hM : IsRealLimsup (fun k ↦ (herschfeldBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) M)
    (hpos : 0 < M) :
    herschfeldWLPOEliminator b M hM (PSum.inr hpos) =
      PSum.inl (forall_eq_true_of_isRealLimsup_pos hM hpos) := by rfl

/-- `StrongHCTb` implies `WLPO`: applying `StrongHCTb` to the convergent radical of
`herschfeldBinarySeq b` produces a real limit superior `M`, and splitting `M < 1 ∨ 0 < M`
decides whether every entry of `b` equals `true`. -/
theorem strongHCTb_imp_wlpo (h : StrongHCTb) : WLPO := by
  rw [wlpo_def]
  intro b
  obtain ⟨M, hM⟩ := h (herschfeldBinarySeq b) (herschfeldBinarySeq_nonneg b)
    (ordinaryRadicalConverges_herschfeldBinarySeq b)
  have hcot : M < 1 ∨ 0 < M := by
    rcases lt_or_ge M 1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  rcases hcot with hlt | hpos
  · exact Or.inr (not_forall_eq_true_of_isRealLimsup_lt_one hM hlt)
  · exact Or.inl (forall_eq_true_of_isRealLimsup_pos hM hpos)

/-! ### 4. Counterexamples for the un-normalized transition sequence -/

/-- Literal un-normalized piecewise sequence `c_n` from a binary sequence `b : ℕ → Bool`: equals
`1` when `b n.val = true`, equals `Real.goldenRatio` when `b (n.val - 1) = true` and
`b n.val = false`, and vanishes otherwise. -/
noncomputable def rawGutinBinarySeq (b : ℕ → Bool) (n : ℕ+) : ℝ :=
  if b n.val then 1
  else if b (n.val - 1) then Real.goldenRatio
  else 0

theorem rawGutinBinarySeq_def (b : ℕ → Bool) (n : ℕ+) :
    rawGutinBinarySeq b n =
      if b n.val then 1
      else if b (n.val - 1) then Real.goldenRatio
      else 0 := by rfl

/-- Every term of `rawGutinBinarySeq b` is nonnegative. -/
theorem rawGutinBinarySeq_nonneg (b : ℕ → Bool) (n : ℕ+) :
    0 ≤ rawGutinBinarySeq b n := by
  rw [rawGutinBinarySeq_def]
  split_ifs
  · exact zero_le_one
  · exact Real.goldenRatio_pos.le
  · exact le_rfl

/-- `rawGutinBinarySeq b` has a convergent ordinary infinite radical for every binary sequence
`b : ℕ → Bool`. -/
theorem ordinaryRadicalConverges_rawGutinBinarySeq (b : ℕ → Bool) :
    OrdinaryRadicalConverges (rawGutinBinarySeq b) := by
  apply strongHCTa_holds (rawGutinBinarySeq b) (rawGutinBinarySeq_nonneg b)
  rw [exists_isRealLimsup_iff_bddAbove
    (fun k ↦ Real.rpow_nonneg (rawGutinBinarySeq_nonneg b k) _)]
  refine ⟨Real.goldenRatio, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hle_phi : rawGutinBinarySeq b k ≤ Real.goldenRatio := by
    rw [rawGutinBinarySeq_def]
    split_ifs
    · exact Real.one_lt_goldenRatio.le
    · exact le_rfl
    · exact Real.goldenRatio_pos.le
  have hexp_le : (2 : ℝ) ^ (-(k.val : ℤ)) ≤ 1 := by
    calc (2 : ℝ) ^ (-(k.val : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      _ = 1 := zpow_zero 2
  calc (rawGutinBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))
      ≤ Real.goldenRatio ^ ((2 : ℝ) ^ (-(k.val : ℤ))) :=
        Real.rpow_le_rpow (rawGutinBinarySeq_nonneg b k) hle_phi (by positivity)
    _ ≤ Real.goldenRatio ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le hexp_le
    _ = Real.goldenRatio := Real.rpow_one Real.goldenRatio

private lemma tendsto_goldenRatio_dyadic_pnat :
    Tendsto (fun k : ℕ+ ↦ Real.goldenRatio ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (-(d : ℤ))) atTop (𝓝 0) := by
    rw [show (fun d : ℕ ↦ (2 : ℝ) ^ (-(d : ℤ))) = fun d : ℕ ↦ ((2 : ℝ)⁻¹) ^ d by
      ext d; rw [inv_pow, zpow_neg, zpow_natCast]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont : Continuous (fun t : ℝ ↦ Real.goldenRatio ^ t) := by
    rw [show (fun t : ℝ ↦ Real.goldenRatio ^ t) =
        fun t : ℝ ↦ Real.exp (Real.log Real.goldenRatio * t) by
      ext t; exact Real.rpow_def_of_pos Real.goldenRatio_pos t]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hnat : Tendsto (fun d : ℕ ↦ Real.goldenRatio ^ ((2 : ℝ) ^ (-(d : ℤ)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using hcont.continuousAt.tendsto.comp hexp
  have hval : Tendsto (Subtype.val : ℕ+ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨⟨m + 1, Nat.succ_pos m⟩, fun k hk ↦ by
      change m + 1 ≤ k.val at hk; omega⟩
  exact hnat.comp hval

/-- Counterexample to the un-normalized binary sequence `rawGutinBinarySeq` on the alternating
sequence `b k = decide (k % 2 = 1)`: although `b 2 = false`, the ordinary infinite radical
converges to a limit strictly greater than `Real.goldenRatio`, and the dyadic roots have finite
real limit superior `1 > 0`. -/
theorem rawGutinBinarySeq_alternating_counterexample :
    let b : ℕ → Bool := fun k ↦ decide (k % 2 = 1)
    b 2 = false ∧
      OrdinaryRadicalConverges (rawGutinBinarySeq b) ∧
      Real.goldenRatio < ordinaryRadical (rawGutinBinarySeq b) ∧
      IsRealLimsup (fun k : ℕ+ ↦ (rawGutinBinarySeq b k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))) 1 := by
  intro b
  have hb2 : b 2 = false := rfl
  have hconv : OrdinaryRadicalConverges (rawGutinBinarySeq b) :=
    ordinaryRadicalConverges_rawGutinBinarySeq b
  refine ⟨hb2, hconv, ?_, ?_⟩
  · let c : ℕ → ℝ := fun k ↦ rawGutinBinarySeq b ⟨k + 1, Nat.succ_pos k⟩
    have hc0 : c 0 = 1 := by
      dsimp only [c, b]; rw [rawGutinBinarySeq_def _ ⟨1, Nat.succ_pos 0⟩]; simp
    have hc1 : c 1 = Real.goldenRatio := by
      dsimp only [c, b]; rw [rawGutinBinarySeq_def _ ⟨2, Nat.succ_pos 1⟩]; simp
    have hc2 : c 2 = 1 := by
      dsimp only [c, b]; rw [rawGutinBinarySeq_def _ ⟨3, Nat.succ_pos 2⟩]; simp
    have hc3 : c 3 = Real.goldenRatio := by
      dsimp only [c, b]; rw [rawGutinBinarySeq_def _ ⟨4, Nat.succ_pos 3⟩]; simp
    have happrox4 : ordinaryRadicalApprox (rawGutinBinarySeq b) 4 =
        √(1 + √(Real.goldenRatio + √(1 + √Real.goldenRatio))) := by
      rw [ordinaryRadicalApprox_def, ← continuedComp_sqrt_eq_nestedSqrt]
      change continuedComp Real.sqrt c 4 0 = _
      rw [continuedComp_succ, continuedComp_succ, continuedComp_succ, continuedComp_succ,
        continuedComp_zero, add_zero, hc0, hc1, hc2, hc3]
    have hgt4 : Real.goldenRatio < ordinaryRadicalApprox (rawGutinBinarySeq b) 4 := by
      rw [happrox4]
      have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
      have h1 : 1 < √(1 + √Real.goldenRatio) := by
        conv_lhs => rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (Real.sqrt_pos.mpr hφ_pos))
      have h2 : Real.goldenRatio < √(Real.goldenRatio + √(1 + √Real.goldenRatio)) := by
        conv_lhs => rw [← Real.sqrt_sq hφ_pos.le]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        rw [Real.goldenRatio_sq]
        linarith
      conv_lhs => rw [← sqrt_one_add_goldenRatio]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hmono : Monotone (ordinaryRadicalApprox (rawGutinBinarySeq b)) := by
      rw [funext (ordinaryRadicalApprox_def (rawGutinBinarySeq b))]
      exact monotone_nestedSqrt fun k ↦ rawGutinBinarySeq_nonneg b ⟨k + 1, Nat.succ_pos k⟩
    have hle_lim : ordinaryRadicalApprox (rawGutinBinarySeq b) 4 ≤
        ordinaryRadical (rawGutinBinarySeq b) :=
      ge_of_tendsto hconv.tendsto ((eventually_ge_atTop 4).mono fun m hm ↦ hmono hm)
    exact hgt4.trans_le hle_lim
  · refine isRealLimsup_of_tendsto ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_goldenRatio_dyadic_pnat (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [rawGutinBinarySeq_def]
      have hprev : k.val % 2 = 1 ∨ (k.val % 2 = 0 ∧ (k.val - 1) % 2 = 1) := by
        have hk1 : 1 ≤ k.val := k.2
        omega
      rcases hprev with hodd | ⟨heven, hpred⟩
      · have hbt : b k.val = true := decide_eq_true hodd
        simp only [hbt, ↓reduceIte, Real.one_rpow, le_rfl]
      · have hbf : b k.val = false := decide_eq_false (by omega)
        have hbt : b (k.val - 1) = true := decide_eq_true hpred
        simp only [hbf, hbt, Bool.false_eq_true, ↓reduceIte]
        exact Real.one_le_rpow Real.one_lt_goldenRatio.le (by positivity)
    · have hle_phi : rawGutinBinarySeq b k ≤ Real.goldenRatio := by
        rw [rawGutinBinarySeq_def]
        split_ifs
        · exact Real.one_lt_goldenRatio.le
        · exact le_rfl
        · exact Real.goldenRatio_pos.le
      exact Real.rpow_le_rpow (rawGutinBinarySeq_nonneg b k) hle_phi (by positivity)

/-- Counterexample to placing `Real.goldenRatio` rather than `Real.goldenRatio ^ 2` at the first
`false` transition in `rawGutinBinarySeq`: on the monotone binary sequence
`b k = decide (k ≤ 1)`, the ordinary infinite radical converges to
`√(1 + √Real.goldenRatio) < Real.goldenRatio`. -/
theorem rawGutinBinarySeq_singleOne_counterexample :
    let b : ℕ → Bool := fun k ↦ decide (k ≤ 1)
    OrdinaryRadicalConverges (rawGutinBinarySeq b) ∧
      ordinaryRadical (rawGutinBinarySeq b) = √(1 + √Real.goldenRatio) ∧
      ordinaryRadical (rawGutinBinarySeq b) < Real.goldenRatio := by
  intro b
  let c : ℕ → ℝ := fun k ↦ rawGutinBinarySeq b ⟨k + 1, Nat.succ_pos k⟩
  have hc0 : c 0 = 1 := by
    dsimp only [c, b]; rw [rawGutinBinarySeq_def _ ⟨1, Nat.succ_pos 0⟩]; simp
  have hc1 : c 1 = Real.goldenRatio := by
    dsimp only [c, b]; rw [rawGutinBinarySeq_def _ ⟨2, Nat.succ_pos 1⟩]; simp
  have hc_ge2 : ∀ j : ℕ, c (2 + j) = 0 := fun j ↦ by
    dsimp only [c, b]
    rw [rawGutinBinarySeq_def _ ⟨2 + j + 1, Nat.succ_pos _⟩]
    have hf1 : ¬ (2 + j + 1 ≤ 1) := by omega
    have hf2 : ¬ (2 + j + 1 - 1 ≤ 1) := by omega
    simp only [PNat.mk_coe, decide_eq_true_eq, hf1, hf2, ↓reduceIte]
  have hconst : ∀ m ≥ 2, ordinaryRadicalApprox (rawGutinBinarySeq b) m =
      √(1 + √Real.goldenRatio) := fun m hm ↦ by
    rw [ordinaryRadicalApprox_def, ← continuedComp_sqrt_eq_nestedSqrt]
    change continuedComp Real.sqrt c m 0 = _
    rw [(Nat.add_sub_of_le hm).symm, continuedComp_add]
    have htail : continuedComp Real.sqrt (fun j ↦ c (2 + j)) (m - 2) 0 = 0 := by
      rw [continuedComp_congr (b := fun _ ↦ 0) fun j _ ↦ hc_ge2 j,
        continuedComp_const_zero, sqrt_iterate_zero]
    rw [htail, continuedComp_succ, continuedComp_succ, continuedComp_zero, add_zero, hc0, hc1]
  have htend : Tendsto (ordinaryRadicalApprox (rawGutinBinarySeq b)) atTop
      (𝓝 √(1 + √Real.goldenRatio)) :=
    tendsto_atTop_of_eventually_const hconst
  obtain ⟨hconv, hval⟩ := tendsto_ordinaryRadicalApprox_iff.mp htend
  refine ⟨hconv, hval, ?_⟩
  rw [hval]
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsqrt_lt : √Real.goldenRatio < Real.goldenRatio := by
    conv_rhs => rw [← Real.sqrt_sq hφ_pos.le]
    exact Real.sqrt_lt_sqrt hφ_pos.le (by nlinarith [Real.one_lt_goldenRatio])
  conv_rhs => rw [← sqrt_one_add_goldenRatio]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

end Papers.arxiv_1907_02700

end
