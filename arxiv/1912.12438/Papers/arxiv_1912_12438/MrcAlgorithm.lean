module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Pilot and Payload Power Allocation for
   Massive-MIMO-enabled URLLC IIoT Networks", arXiv:1912.12438 (v1),
   https://arxiv.org/abs/1912.12438. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GeometricProgramming.Basic
public import Papers.arxiv_1912_12438.Defs
public import Papers.arxiv_1912_12438.ProblemEquivalence
public import Papers.arxiv_1912_12438.RateCalculus

import Mathlib.Tactic.FinCases

/-!
# MRC Geometric Programming Surrogate and Initialization

Formalization of Section 3.1 and Section 3.2.1 (`Massive_MIMO_URLLC.tex:441-514`) of *Joint
Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*
(`arXiv:1912.12438v1`), under standard Lean axioms:

1. **Variable packing**: `MrcVarIdx`, `mrcPack`, coordinate accessors (`mrcChi`, `mrcPilotP`,
   `mrcPayloadP`), and positive-orthant characterization.
2. **Surrogate problem `(35)` and GP reformulation `(36)`**: `mrcSurrogateObj`,
   `mrcSurrogateFullObj`, `mrcSubproblemGP`, feasibility/optimality equivalence with Problem `(26)`,
   and log-space convexity via `Optimization.GeometricProgram`.
3. **Initialization problem `(37)`**: `Init30Feasible`, zero-power feasibility for MRC/ZF,
   equivalence between `Problem17Feasible` nonemptiness and `1 ≤ φ`, and the GP reformulation
   `init30GP` with log-space convexity.

## Main declarations

- `Papers.arxiv_1912_12438.MrcVarIdx`, `Papers.arxiv_1912_12438.mrcPack`,
  `Papers.arxiv_1912_12438.mrcChi`, `Papers.arxiv_1912_12438.mrcPilotP`,
  `Papers.arxiv_1912_12438.mrcPayloadP`.
- `Papers.arxiv_1912_12438.mrcSurrogateObj`, `Papers.arxiv_1912_12438.mrcSurrogateFullObj`,
  `Papers.arxiv_1912_12438.mrcSubproblemGP`,
  `Papers.arxiv_1912_12438.mrcSubproblemGP_isFeasible_iff`,
  `Papers.arxiv_1912_12438.mrcSubproblemGP_isPrimalOpt_iff`,
  `Papers.arxiv_1912_12438.convexOn_log_mrcSubproblemGP_obj`,
  `Papers.arxiv_1912_12438.convex_mrcSubproblemGP_logFeasibleSet`.
- `Papers.arxiv_1912_12438.Init30Feasible`, `Papers.arxiv_1912_12438.init30Feasible_zero`,
  `Papers.arxiv_1912_12438.init30Feasible_mrc_zero`,
  `Papers.arxiv_1912_12438.init30Feasible_zf_zero`,
  `Papers.arxiv_1912_12438.problem17Feasible_iff_exists_init30_ge_one`,
  `Papers.arxiv_1912_12438.init30GP`, `Papers.arxiv_1912_12438.init30GP_isFeasible_iff`,
  `Papers.arxiv_1912_12438.init30GP_isPrimalOpt_iff`,
  `Papers.arxiv_1912_12438.convexOn_log_init30GP_obj`,
  `Papers.arxiv_1912_12438.convex_init30GP_logFeasibleSet`.

## Source correspondence

Compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`):
- Equations `(34)`–`(35)` (`:445-461`): `mrcSurrogateFullObj`, `mrcSurrogateObj`.
- Equation `(36)` (`:466-477`): `mrcSubproblemGP` and log-convexity.
- Equation `(37)` (`:498-514`): `Init30Feasible`, `init30Feasible_zero`,
  `problem17Feasible_iff_exists_init30_ge_one`, `init30GP`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Finset Optimization Real Set
open scoped BigOperators

/-! ### 1. Decision Variable Indexing and Packing -/

/-- Variable index type `Fin K ⊕ (Fin K ⊕ Fin K)` representing `(χ, pP, pD)`. -/
abbrev MrcVarIdx (K : ℕ) : Type := Fin K ⊕ (Fin K ⊕ Fin K)

/-- Pack `(χ, pP, pD)` into a vector `MrcVarIdx K → ℝ`. -/
def mrcPack {K : ℕ} (χ pP pD : Fin K → ℝ) : MrcVarIdx K → ℝ :=
  Sum.elim χ (Sum.elim pP pD)

/-- Definitional unfolding of `mrcPack`. -/
theorem mrcPack_def {K : ℕ} (χ pP pD : Fin K → ℝ) :
    mrcPack χ pP pD = Sum.elim χ (Sum.elim pP pD) := by rfl

/-- Evaluation of `mrcPack` on `χ` coordinates. -/
@[simp]
theorem mrcPack_inl {K : ℕ} (χ pP pD : Fin K → ℝ) (k : Fin K) :
    mrcPack χ pP pD (Sum.inl k) = χ k := by rfl

/-- Evaluation of `mrcPack` on pilot power coordinates. -/
@[simp]
theorem mrcPack_inr_inl {K : ℕ} (χ pP pD : Fin K → ℝ) (k : Fin K) :
    mrcPack χ pP pD (Sum.inr (Sum.inl k)) = pP k := by rfl

/-- Evaluation of `mrcPack` on payload power coordinates. -/
@[simp]
theorem mrcPack_inr_inr {K : ℕ} (χ pP pD : Fin K → ℝ) (k : Fin K) :
    mrcPack χ pP pD (Sum.inr (Sum.inr k)) = pD k := by rfl

/-- Extract the auxiliary SINR coordinates `χ` from `x : MrcVarIdx K → ℝ`. -/
def mrcChi {K : ℕ} (x : MrcVarIdx K → ℝ) : Fin K → ℝ :=
  fun k ↦ x (Sum.inl k)

/-- Definitional unfolding of `mrcChi`. -/
theorem mrcChi_def {K : ℕ} (x : MrcVarIdx K → ℝ) :
    mrcChi x = fun k ↦ x (Sum.inl k) := by rfl

/-- Coordinate evaluation of `mrcChi`. -/
@[simp]
theorem mrcChi_apply {K : ℕ} (x : MrcVarIdx K → ℝ) (k : Fin K) :
    mrcChi x k = x (Sum.inl k) := by rfl

/-- Extract the pilot power coordinates `pP` from `x : MrcVarIdx K → ℝ`. -/
def mrcPilotP {K : ℕ} (x : MrcVarIdx K → ℝ) : Fin K → ℝ :=
  fun k ↦ x (Sum.inr (Sum.inl k))

/-- Definitional unfolding of `mrcPilotP`. -/
theorem mrcPilotP_def {K : ℕ} (x : MrcVarIdx K → ℝ) :
    mrcPilotP x = fun k ↦ x (Sum.inr (Sum.inl k)) := by rfl

/-- Coordinate evaluation of `mrcPilotP`. -/
@[simp]
theorem mrcPilotP_apply {K : ℕ} (x : MrcVarIdx K → ℝ) (k : Fin K) :
    mrcPilotP x k = x (Sum.inr (Sum.inl k)) := by rfl

/-- Extract the payload power coordinates `pD` from `x : MrcVarIdx K → ℝ`. -/
def mrcPayloadP {K : ℕ} (x : MrcVarIdx K → ℝ) : Fin K → ℝ :=
  fun k ↦ x (Sum.inr (Sum.inr k))

/-- Definitional unfolding of `mrcPayloadP`. -/
theorem mrcPayloadP_def {K : ℕ} (x : MrcVarIdx K → ℝ) :
    mrcPayloadP x = fun k ↦ x (Sum.inr (Sum.inr k)) := by rfl

/-- Coordinate evaluation of `mrcPayloadP`. -/
@[simp]
theorem mrcPayloadP_apply {K : ℕ} (x : MrcVarIdx K → ℝ) (k : Fin K) :
    mrcPayloadP x k = x (Sum.inr (Sum.inr k)) := by rfl

/-- Extracting `χ` from `mrcPack χ pP pD` recovers `χ`. -/
@[simp]
theorem mrcChi_mrcPack {K : ℕ} (χ pP pD : Fin K → ℝ) :
    mrcChi (mrcPack χ pP pD) = χ := by rfl

/-- Extracting `pP` from `mrcPack χ pP pD` recovers `pP`. -/
@[simp]
theorem mrcPilotP_mrcPack {K : ℕ} (χ pP pD : Fin K → ℝ) :
    mrcPilotP (mrcPack χ pP pD) = pP := by rfl

/-- Extracting `pD` from `mrcPack χ pP pD` recovers `pD`. -/
@[simp]
theorem mrcPayloadP_mrcPack {K : ℕ} (χ pP pD : Fin K → ℝ) :
    mrcPayloadP (mrcPack χ pP pD) = pD := by rfl

/-- Repacking the extracted components recovers `x`. -/
@[simp]
theorem mrcPack_unpack {K : ℕ} (x : MrcVarIdx K → ℝ) :
    mrcPack (mrcChi x) (mrcPilotP x) (mrcPayloadP x) = x := by
  ext v
  rcases v with k | (k | k) <;> rfl

/-- Injectivity of `mrcPack` on triples `(χ, pP, pD)`. -/
theorem mrcPack_injective {K : ℕ} {χ₁ χ₂ pP₁ pP₂ pD₁ pD₂ : Fin K → ℝ}
    (h : mrcPack χ₁ pP₁ pD₁ = mrcPack χ₂ pP₂ pD₂) :
    χ₁ = χ₂ ∧ pP₁ = pP₂ ∧ pD₁ = pD₂ :=
  ⟨congrArg mrcChi h, congrArg mrcPilotP h, congrArg mrcPayloadP h⟩

/-- Positive-orthant membership for `mrcPack χ pP pD`. -/
theorem mrcPack_mem_positiveOrthant_iff {K : ℕ} (χ pP pD : Fin K → ℝ) :
    mrcPack χ pP pD ∈ Optimization.positiveOrthant (MrcVarIdx K) ↔
      (∀ k, 0 < χ k) ∧ (∀ k, 0 < pP k) ∧ (∀ k, 0 < pD k) := by
  rw [Optimization.mem_positiveOrthant_iff]
  refine ⟨fun h ↦ ⟨fun k ↦ h (.inl k), fun k ↦ h (.inr (.inl k)),
    fun k ↦ h (.inr (.inr k))⟩, fun ⟨h1, h2, h3⟩ v ↦ ?_⟩
  rcases v with k | (k | k)
  · exact h1 k
  · exact h2 k
  · exact h3 k

/-- Positive-orthant membership for an arbitrary `x : MrcVarIdx K → ℝ`. -/
theorem mem_positiveOrthant_mrcVarIdx_iff {K : ℕ} (x : MrcVarIdx K → ℝ) :
    x ∈ Optimization.positiveOrthant (MrcVarIdx K) ↔
      (∀ k, 0 < mrcChi x k) ∧ (∀ k, 0 < mrcPilotP x k) ∧ (∀ k, 0 < mrcPayloadP x k) := by
  conv_lhs => rw [← mrcPack_unpack x]
  exact mrcPack_mem_positiveOrthant_iff (mrcChi x) (mrcPilotP x) (mrcPayloadP x)

/-! ### 2. Surrogate Problem `(35)` and GP Reformulation `(36)` -/

/-- Surrogate maximization objective of Problem `(35)`:
$\sum_k \hat{w}_k(\tilde{\chi}_k) \ln \chi_k$. -/
def mrcSurrogateObj (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, gpWeightCoeff K L (w k) (ε k) (χTilde k) * Real.log (χ k)

/-- Definitional unfolding of `mrcSurrogateObj`. -/
theorem mrcSurrogateObj_def (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) :
    mrcSurrogateObj K L w ε χTilde χ =
      ∑ k : Fin K, gpWeightCoeff K L (w k) (ε k) (χTilde k) * Real.log (χ k) := by rfl

/-- Full lower-bound surrogate objective from `(34)`, retaining constant
terms so that `mrcSurrogateFullObj K L w ε χ χ = weightedSumAuxObj K L w ε χ`. -/
def mrcSurrogateFullObj (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, scaledWeight K L (w k) *
    (logOneAddApprox (χTilde k) (χ k) -
      penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (χTilde k) (χ k))

/-- Definitional unfolding of `mrcSurrogateFullObj`. -/
theorem mrcSurrogateFullObj_def (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) :
    mrcSurrogateFullObj K L w ε χTilde χ =
      ∑ k : Fin K, scaledWeight K L (w k) *
        (logOneAddApprox (χTilde k) (χ k) -
          penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (χTilde k) (χ k)) := by rfl

/-- Self-tangency of `mrcSurrogateFullObj` at `χTilde = χ`. -/
@[simp]
theorem mrcSurrogateFullObj_self (K L : ℕ) (w ε χ : Fin K → ℝ) :
    mrcSurrogateFullObj K L w ε χ χ = weightedSumAuxObj K L w ε χ := by
  rw [mrcSurrogateFullObj_def, weightedSumAuxObj_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [logOneAddApprox_self, sqrtDispersionLogApprox_self]

/-- Algebraic decomposition splitting `mrcSurrogateFullObj` into `mrcSurrogateObj` plus a
constant independent of `χ`. -/
theorem mrcSurrogateFullObj_eq_mrcSurrogateObj_add_const (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) :
    mrcSurrogateFullObj K L w ε χTilde χ = mrcSurrogateObj K L w ε χTilde χ +
      ∑ k : Fin K, scaledWeight K L (w k) *
        (logOneAddApproxConst (χTilde k) -
          penaltyCoeff K L (ε k) * sqrtDispersionApproxConst (χTilde k)) := by
  rw [mrcSurrogateFullObj_def, surrogate_eq_gpWeightCoeff_sum, Finset.sum_add_distrib,
    mrcSurrogateObj_def]

/-- Equivalence of `mrcSurrogateFullObj` and `mrcSurrogateObj` inequalities at fixed anchor. -/
theorem mrcSurrogateFullObj_le_iff_mrcSurrogateObj_le (K L : ℕ) (w ε χTilde χ₁ χ₂ : Fin K → ℝ) :
    mrcSurrogateFullObj K L w ε χTilde χ₁ ≤ mrcSurrogateFullObj K L w ε χTilde χ₂ ↔
      mrcSurrogateObj K L w ε χTilde χ₁ ≤ mrcSurrogateObj K L w ε χTilde χ₂ := by
  rw [mrcSurrogateFullObj_eq_mrcSurrogateObj_add_const,
    mrcSurrogateFullObj_eq_mrcSurrogateObj_add_const]
  exact add_le_add_iff_right _

/-- Positivity of `gpWeightCoeff` at any point exceeding `reqSinrThreshold`. -/
theorem gpWeightCoeff_pos_of_reqSinrThreshold {K L : ℕ} (hKL : K < L) {w ε Rreq xTilde : ℝ}
    (hw : 0 < w) (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) (hR : 0 ≤ Rreq)
    (hx : reqSinrThreshold K L ε Rreq ≤ xTilde) :
    0 < gpWeightCoeff K L w ε xTilde := by
  have ha := penaltyCoeff_pos hKL hε0 hεHalf
  have hth_ge := reqSinrThreshold_ge_inv_rateThresholdInv hKL hε0 hεHalf hR
  have hinv_pos : 0 < (rateThresholdInv (penaltyCoeff K L ε))⁻¹ :=
    inv_pos.mpr (rateThresholdInv_pos ha)
  have hx0 : 0 < xTilde := hinv_pos.trans_le (hth_ge.trans hx)
  have hxMem : xTilde⁻¹ ∈ rateCoreOmega (penaltyCoeff K L ε) :=
    (mem_rateCoreOmega_iff _ _).mpr ⟨inv_pos.mpr hx0,
      (inv_anti₀ hinv_pos (hth_ge.trans hx)).trans_eq (inv_inv (rateThresholdInv _))⟩
  exact gpWeightCoeff_pos hKL hw hε0 hεHalf hx0 hxMem

private lemma prod_rpow_add {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (a b : ι → ℝ) :
    (∏ i : ι, x i ^ (a i + b i)) = (∏ i : ι, x i ^ a i) * (∏ i : ι, x i ^ b i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_add (hx i) (a i) (b i)

private lemma prod_rpow_pi_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (r : ℝ) :
    (∏ j : ι, x j ^ (Pi.single (M := fun _ : ι ↦ ℝ) i r j)) = x i ^ r := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Master algebraic equivalence converting `(36b)` (`∑ i ≠ k, ... ≤ (M - 1) K α_k^2 pP_k pD_k`)
into `r ≤ mrcEffSinr K M α pP pD k` for any scalar `r : ℝ`. -/
private theorem mrcSinrRatio_le_one_iff {K M : ℕ} (hK : 0 < K) (hM : 2 ≤ M)
    {α pP pD : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    (hpD : ∀ i, 0 < pD i) (k : Fin K) (r : ℝ) :
    (∑ i : {i : Fin K // i ≠ k},
      (α i.1 * α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
        (r * pD i.1 * (pD k)⁻¹)) +
      (∑ i : Fin K,
        α i / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
          (r * (pP k)⁻¹ * pD i * (pD k)⁻¹)) +
      (α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (r * (pD k)⁻¹) +
      1 / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (r * (pP k)⁻¹ * (pD k)⁻¹) ≤ 1 ↔
      r ≤ mrcEffSinr K M α pP pD k := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  set F : ℝ := ((M : ℝ) - 1) * (K : ℝ) * α k ^ 2
  have hαk := hα k
  have hF : 0 < F := mul_pos (mul_pos hM1 hKpos) (sq_pos_of_pos hαk)
  have hpkP := hpP k
  have hpkD := hpD k
  have hC : 0 < F * pP k * pD k := by positivity
  have hQ : 0 < α k * (K : ℝ) * pP k + 1 := by positivity
  have hD : 0 < (∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) +
      (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1 :=
    lt_of_lt_of_le zero_lt_one (mrcEffSinr_denom_ge_one hα (fun i ↦ (hpP i).le)
      (fun i ↦ (hpD i).le) k)
  have hsum_erase :
      (∑ i : {i : Fin K // i ≠ k},
        (α i.1 * α k * (K : ℝ)) / F * (r * pD i.1 * (pD k)⁻¹)) * (F * pP k * pD k) =
        r * (α k * (K : ℝ) * pP k) * ∑ i ∈ Finset.univ.erase k, α i * pD i := by
    rw [Finset.sum_mul]
    have hsub : (∑ i : {i : Fin K // i ≠ k},
        (α i.1 * α k * (K : ℝ)) / F * (r * pD i.1 * (pD k)⁻¹) * (F * pP k * pD k)) =
        ∑ i : {i : Fin K // i ≠ k}, r * (α k * (K : ℝ) * pP k) * (α i.1 * pD i.1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hF.ne', hpkD.ne']
    rw [hsub, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have hsum_all :
      (∑ i : Fin K, α i / F * (r * (pP k)⁻¹ * pD i * (pD k)⁻¹)) * (F * pP k * pD k) =
        r * ∑ i : Fin K, α i * pD i := by
    rw [Finset.sum_mul]
    have hsub : (∑ i : Fin K,
        α i / F * (r * (pP k)⁻¹ * pD i * (pD k)⁻¹) * (F * pP k * pD k)) =
        ∑ i : Fin K, r * (α i * pD i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hF.ne', hpkP.ne', hpkD.ne']
    rw [hsub, ← Finset.mul_sum]
  have h3 : (α k * (K : ℝ)) / F * (r * (pD k)⁻¹) * (F * pP k * pD k) =
      r * (α k * (K : ℝ) * pP k) := by
    field_simp [hF.ne', hpkD.ne']
  have h4 : 1 / F * (r * (pP k)⁻¹ * (pD k)⁻¹) * (F * pP k * pD k) = r := by
    field_simp [hF.ne', hpkP.ne', hpkD.ne']
  have hden_id :
      ((∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) +
        (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1) * (α k * (K : ℝ) * pP k + 1) =
        (α k * (K : ℝ) * pP k) * (∑ i ∈ Finset.univ.erase k, α i * pD i) +
          (∑ i : Fin K, α i * pD i) + α k * (K : ℝ) * pP k + 1 := by
    have hsplit : (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) =
        pD k * pilotErrVar (α k) K (pP k) +
          ∑ i ∈ Finset.univ.erase k, pD i * pilotErrVar (α i) K (pP i) :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ pD i * pilotErrVar (α i) K (pP i))
        (Finset.mem_univ k)).symm
    have hcomb :
        (∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) +
          (∑ i ∈ Finset.univ.erase k, pD i * pilotErrVar (α i) K (pP i)) =
          ∑ i ∈ Finset.univ.erase k, α i * pD i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_add, pilotEstVar_add_pilotErrVar (hα i).le K (hpP i).le, mul_comm]
    have hsplit_all : (∑ i : Fin K, α i * pD i) =
        α k * pD k + ∑ i ∈ Finset.univ.erase k, α i * pD i :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ α i * pD i) (Finset.mem_univ k)).symm
    have herr_mul : pD k * pilotErrVar (α k) K (pP k) * (α k * (K : ℝ) * pP k + 1) =
        α k * pD k := by
      rw [pilotErrVar_def]
      field_simp [hQ.ne']
    calc
      ((∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) +
          (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1) *
          (α k * (K : ℝ) * pP k + 1)
        = ((∑ i ∈ Finset.univ.erase k, α i * pD i) + pD k * pilotErrVar (α k) K (pP k) + 1) *
            (α k * (K : ℝ) * pP k + 1) := by
          rw [hsplit]
          have : (∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) +
              (pD k * pilotErrVar (α k) K (pP k) +
                ∑ i ∈ Finset.univ.erase k, pD i * pilotErrVar (α i) K (pP i)) =
              (∑ i ∈ Finset.univ.erase k, α i * pD i) + pD k * pilotErrVar (α k) K (pP k) := by
            linarith [hcomb]
          rw [this]
      _ = (α k * (K : ℝ) * pP k + 1) * (∑ i ∈ Finset.univ.erase k, α i * pD i) +
            pD k * pilotErrVar (α k) K (pP k) * (α k * (K : ℝ) * pP k + 1) +
            (α k * (K : ℝ) * pP k + 1) := by ring
      _ = (α k * (K : ℝ) * pP k) * (∑ i ∈ Finset.univ.erase k, α i * pD i) +
            (α k * pD k + ∑ i ∈ Finset.univ.erase k, α i * pD i) +
            α k * (K : ℝ) * pP k + 1 := by
          rw [herr_mul]; ring
      _ = _ := by rw [hsplit_all]
  have hnum_id :
      pD k * ((M : ℝ) - 1) * pilotEstVar (α k) K (pP k) * (α k * (K : ℝ) * pP k + 1) =
        F * pP k * pD k := by
    rw [pilotEstVar_def]
    dsimp [F]
    field_simp [hQ.ne']
  rw [← mul_le_mul_iff_left₀ hC, one_mul, add_mul, add_mul, add_mul,
    hsum_erase, hsum_all, h3, h4]
  conv_rhs =>
    rw [mrcEffSinr_def, le_div_iff₀ hD, ← mul_le_mul_iff_left₀ hQ, hnum_id, mul_assoc r _ _,
      hden_id]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Term index family for the GP constraints `(36b)`, `(36c)`, and `(24c)` of `mrcSubproblemGP`.
-/
@[expose] def MrcSubproblemTermIdx (K : ℕ) : Fin K ⊕ (Fin K ⊕ Fin K) → Type
  | .inl k => {i : Fin K // i ≠ k} ⊕ (Fin K ⊕ Fin 2)
  | .inr (.inl _) => Fin 1
  | .inr (.inr _) => Fin 2

/-- `Fintype` instance on `MrcSubproblemTermIdx K j`. -/
noncomputable instance instFintypeMrcSubproblemTermIdx (K : ℕ)
    (j : Fin K ⊕ (Fin K ⊕ Fin K)) : Fintype (MrcSubproblemTermIdx K j) :=
  match j with
  | .inl k => inferInstanceAs (Fintype ({i : Fin K // i ≠ k} ⊕ (Fin K ⊕ Fin 2)))
  | .inr (.inl _) => inferInstanceAs (Fintype (Fin 1))
  | .inr (.inr _) => inferInstanceAs (Fintype (Fin 2))

/-- `Nonempty` instance on `MrcSubproblemTermIdx K j`. -/
instance instNonemptyMrcSubproblemTermIdx (K : ℕ) (j : Fin K ⊕ (Fin K ⊕ Fin K)) :
    Nonempty (MrcSubproblemTermIdx K j) :=
  match j with
  | .inl _ => ⟨Sum.inr (Sum.inr (0 : Fin 2))⟩
  | .inr (.inl _) => ⟨(0 : Fin 1)⟩
  | .inr (.inr _) => ⟨(0 : Fin 2)⟩

private def mrcSinrIneqPosynomial {K M : ℕ} (hK : 0 < K) (hM : 2 ≤ M)
    {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) (k : Fin K) :
    Optimization.Posynomial (MrcVarIdx K) ({i : Fin K // i ≠ k} ⊕ (Fin K ⊕ Fin 2)) where
  terms := fun t ↦
    let F : ℝ := ((M : ℝ) - 1) * (K : ℝ) * α k ^ 2
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hαk := hα k
    have hF : 0 < F := mul_pos (mul_pos hM1 hKpos) (sq_pos_of_pos hαk)
    match t with
    | .inl i =>
      ⟨(α i.1 * α k * (K : ℝ)) / F, div_pos (mul_pos (mul_pos (hα i.1) (hα k)) hKpos) hF,
        Pi.single (.inl k) 1 + Pi.single (.inr (.inr i.1)) 1 +
          Pi.single (.inr (.inr k)) (-1)⟩
    | .inr (.inl i) =>
      ⟨α i / F, div_pos (hα i) hF,
        Pi.single (.inl k) 1 + Pi.single (.inr (.inl k)) (-1) +
          Pi.single (.inr (.inr i)) 1 + Pi.single (.inr (.inr k)) (-1)⟩
    | .inr (.inr 0) =>
      ⟨(α k * (K : ℝ)) / F, div_pos (mul_pos (hα k) hKpos) hF,
        Pi.single (.inl k) 1 + Pi.single (.inr (.inr k)) (-1)⟩
    | .inr (.inr 1) =>
      ⟨1 / F, div_pos one_pos hF,
        Pi.single (.inl k) 1 + Pi.single (.inr (.inl k)) (-1) +
          Pi.single (.inr (.inr k)) (-1)⟩

private theorem mrcSinrIneqPosynomial_eval_le_one_iff {K M : ℕ} (hK : 0 < K) (hM : 2 ≤ M)
    {α χ pP pD : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hχ : ∀ i, 0 < χ i) (hpP : ∀ i, 0 < pP i)
    (hpD : ∀ i, 0 < pD i) (k : Fin K) :
    (mrcSinrIneqPosynomial hK hM hα k).eval (mrcPack χ pP pD) ≤ 1 ↔
      χ k ≤ mrcEffSinr K M α pP pD k := by
  have hxpos : ∀ v : MrcVarIdx K, 0 < mrcPack χ pP pD v :=
    (mrcPack_mem_positiveOrthant_iff χ pP pD).mpr ⟨hχ, hpP, hpD⟩
  have heval : (mrcSinrIneqPosynomial hK hM hα k).eval (mrcPack χ pP pD) =
      (∑ i : {i : Fin K // i ≠ k},
        (α i.1 * α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
          (χ k * pD i.1 * (pD k)⁻¹)) +
        (∑ i : Fin K,
          α i / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
            (χ k * (pP k)⁻¹ * pD i * (pD k)⁻¹)) +
        (α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (χ k * (pD k)⁻¹) +
        1 / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (χ k * (pP k)⁻¹ * (pD k)⁻¹) := by
    rw [Optimization.Posynomial.eval_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    have hT1 : (∑ i : {i : Fin K // i ≠ k},
        ((mrcSinrIneqPosynomial hK hM hα k).terms (.inl i)).eval (mrcPack χ pP pD)) =
        ∑ i : {i : Fin K // i ≠ k},
          (α i.1 * α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
            (χ k * pD i.1 * (pD k)⁻¹) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mrcSinrIneqPosynomial, Optimization.Monomial.eval_def, Pi.add_apply,
        prod_rpow_add hxpos, prod_rpow_pi_single, mrcPack_inl, mrcPack_inr_inr, Real.rpow_one,
        Real.rpow_neg_one]
    have hT2 : (∑ i : Fin K,
        ((mrcSinrIneqPosynomial hK hM hα k).terms (.inr (.inl i))).eval (mrcPack χ pP pD)) =
        ∑ i : Fin K,
          α i / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
            (χ k * (pP k)⁻¹ * pD i * (pD k)⁻¹) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mrcSinrIneqPosynomial, Optimization.Monomial.eval_def, Pi.add_apply,
        prod_rpow_add hxpos, prod_rpow_pi_single, mrcPack_inl, mrcPack_inr_inl, mrcPack_inr_inr,
        Real.rpow_one, Real.rpow_neg_one]
    have hT3 : ((mrcSinrIneqPosynomial hK hM hα k).terms (.inr (.inr 0))).eval
        (mrcPack χ pP pD) =
        (α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (χ k * (pD k)⁻¹) := by
      simp only [mrcSinrIneqPosynomial, Optimization.Monomial.eval_def, Pi.add_apply,
        prod_rpow_add hxpos, prod_rpow_pi_single, mrcPack_inl, mrcPack_inr_inr, Real.rpow_one,
        Real.rpow_neg_one]
    have hT4 : ((mrcSinrIneqPosynomial hK hM hα k).terms (.inr (.inr 1))).eval
        (mrcPack χ pP pD) =
        1 / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (χ k * (pP k)⁻¹ * (pD k)⁻¹) := by
      simp only [mrcSinrIneqPosynomial, Optimization.Monomial.eval_def, Pi.add_apply,
        prod_rpow_add hxpos, prod_rpow_pi_single, mrcPack_inl, mrcPack_inr_inl, mrcPack_inr_inr,
        Real.rpow_one, Real.rpow_neg_one]
    rw [hT1, hT2, hT3, hT4]; ring
  rw [heval]
  exact mrcSinrRatio_le_one_iff hK hM hα hpP hpD k (χ k)

/-- Geometric program reformulation `(36)` of the MRC surrogate
subproblem `(35)` around anchor `χTilde`. -/
def mrcSubproblemGP (K L M : ℕ) (α w ε Rreq E χTilde : Fin K → ℝ)
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    Optimization.GeometricProgram (MrcVarIdx K) (Fin 1) Empty
      (Fin K ⊕ (Fin K ⊕ Fin K)) (MrcSubproblemTermIdx K) where
  obj := ⟨fun _ ↦ ⟨1, one_pos, Sum.elim (fun k ↦ -(gpWeightCoeff K L (w k) (ε k) (χTilde k)))
    (fun _ ↦ 0)⟩⟩
  eqCon := Empty.elim
  ineqCon := fun j ↦ match j with
    | .inl k => mrcSinrIneqPosynomial hK hM hα k
    | .inr (.inl k) =>
      ⟨fun _ ↦ ⟨reqSinrThreshold K L (ε k) (Rreq k),
        reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le,
        Pi.single (.inl k) (-1)⟩⟩
    | .inr (.inr k) =>
      ⟨fun (t : Fin 2) ↦ match t with
        | 0 => ⟨(K : ℝ) / E k, div_pos (Nat.cast_pos.mpr hK) (hE k),
            Pi.single (.inr (.inl k)) 1⟩
        | 1 => ⟨((L : ℝ) - (K : ℝ)) / E k,
            div_pos (sub_pos.mpr (Nat.cast_lt.mpr hKL)) (hE k),
            Pi.single (.inr (.inr k)) 1⟩⟩

/-- Exact evaluation of `mrcSubproblemGP.obj` on positive variables as `exp (-mrcSurrogateObj)`.
-/
theorem mrcSubproblemGP_obj_eval {K L M : ℕ} {α w ε Rreq E χTilde χ pP pD : Fin K → ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) (hχ : ∀ k, 0 < χ k) :
    (mrcSubproblemGP K L M α w ε Rreq E χTilde hK hKL hM hα hE hε0 hεHalf hR).obj.eval
      (mrcPack χ pP pD) = Real.exp (-mrcSurrogateObj K L w ε χTilde χ) := by
  simp only [mrcSubproblemGP, Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  have h1 : (∏ k : Fin K, (mrcPack χ pP pD (Sum.inl k)) ^
      (-(gpWeightCoeff K L (w k) (ε k) (χTilde k)))) =
      Real.exp (-mrcSurrogateObj K L w ε χTilde χ) := by
    rw [mrcSurrogateObj_def, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [mrcPack_inl, Real.rpow_def_of_pos (hχ k)]
    congr 1; ring
  have h2 : (∏ k : Fin K, (mrcPack χ pP pD (Sum.inr (Sum.inl k))) ^ (0 : ℝ)) = 1 :=
    Finset.prod_eq_one fun k _ ↦ Real.rpow_zero _
  have h3 : (∏ k : Fin K, (mrcPack χ pP pD (Sum.inr (Sum.inr k))) ^ (0 : ℝ)) = 1 :=
    Finset.prod_eq_one fun k _ ↦ Real.rpow_zero _
  simp only [Sum.elim_inl, Sum.elim_inr] at *
  rw [h1, h2, h3, mul_one, mul_one]

/-- Feasibility equivalence between `mrcSubproblemGP` and `Problem20Feasible`. -/
theorem mrcSubproblemGP_isFeasible_iff {K L M : ℕ}
    {α w ε Rreq E χTilde χ pP pD : Fin K → ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    (mrcSubproblemGP K L M α w ε Rreq E χTilde hK hKL hM hα hE hε0 hεHalf hR).IsFeasible
        (mrcPack χ pP pD) ↔
      Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E χ pP pD := by
  let G := mrcSubproblemGP K L M α w ε Rreq E χTilde hK hKL hM hα hE hε0 hεHalf hR
  change G.IsFeasible (mrcPack χ pP pD) ↔ _
  rw [Optimization.GeometricProgram.isFeasible_iff, mrcPack_mem_positiveOrthant_iff]
  refine ⟨fun ⟨⟨hχ, hpP, hpD⟩, _, hineq⟩ ↦ ?_, fun hfeas ↦ ?_⟩
  · refine (problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E χ pP pD).mpr
      ⟨(energyBudgetFeasible_iff K L E pP pD).mpr
        ⟨fun k ↦ (hpP k).le, fun k ↦ (hpD k).le, fun k ↦ ?_⟩, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hineq (.inr (.inr k))
      rw [Optimization.Posynomial.eval_def] at hk
      change ∑ t : Fin 2, ((G.ineqCon (.inr (.inr k))).terms t).eval (mrcPack χ pP pD) ≤ 1 at hk
      rw [Fin.sum_univ_two] at hk
      dsimp only [G, mrcSubproblemGP] at hk
      simp only [Optimization.Monomial.eval_def, prod_rpow_pi_single,
        mrcPack_inr_inl, mrcPack_inr_inr, Real.rpow_one] at hk
      have hEk : 0 < E k := hE k
      rw [← mul_le_mul_iff_left₀ hEk, add_mul, one_mul] at hk
      have heq1 : (K : ℝ) / E k * pP k * E k = (K : ℝ) * pP k := by field_simp [hEk.ne']
      have heq2 : ((L : ℝ) - (K : ℝ)) / E k * pD k * E k = ((L : ℝ) - (K : ℝ)) * pD k := by
        field_simp [hEk.ne']
      linarith
    · exact (mrcSinrIneqPosynomial_eval_le_one_iff hK hM hα hχ hpP hpD k).mp
        (hineq (.inl k))
    · have hk := hineq (.inr (.inl k))
      rw [Optimization.Posynomial.eval_def] at hk
      change ∑ t : Fin 1, ((G.ineqCon (.inr (.inl k))).terms t).eval (mrcPack χ pP pD) ≤ 1 at hk
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hk
      dsimp only [G, mrcSubproblemGP] at hk
      simp only [Optimization.Monomial.eval_def, prod_rpow_pi_single,
        mrcPack_inl, Real.rpow_neg_one] at hk
      have hχk := hχ k
      rw [← mul_le_mul_iff_left₀ hχk, one_mul, mul_assoc, inv_mul_cancel₀ hχk.ne',
        mul_one] at hk
      exact hk
  · obtain ⟨hχ, hpP, hpD⟩ := problem20Feasible_mrc_pos hKL hε0 hεHalf hR hfeas
    have h20 := (problem20Feasible_iff K L (mrcEffSinr K M α) ε Rreq E χ pP pD).mp hfeas
    obtain ⟨_, _, hbud⟩ := (energyBudgetFeasible_iff K L E pP pD).mp h20.1
    refine ⟨⟨hχ, hpP, hpD⟩, fun e ↦ Empty.elim e, fun j ↦ ?_⟩
    rcases j with k | (k | k)
    · exact (mrcSinrIneqPosynomial_eval_le_one_iff hK hM hα hχ hpP hpD k).mpr
        (h20.2.1 k)
    · rw [Optimization.Posynomial.eval_def]
      change ∑ t : Fin 1, ((G.ineqCon (.inr (.inl k))).terms t).eval (mrcPack χ pP pD) ≤ 1
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      dsimp only [G, mrcSubproblemGP]
      simp only [Optimization.Monomial.eval_def, prod_rpow_pi_single,
        mrcPack_inl, Real.rpow_neg_one]
      have hχk := hχ k
      rw [← mul_le_mul_iff_left₀ hχk, one_mul, mul_assoc, inv_mul_cancel₀ hχk.ne', mul_one]
      exact h20.2.2 k
    · rw [Optimization.Posynomial.eval_def]
      change ∑ t : Fin 2, ((G.ineqCon (.inr (.inr k))).terms t).eval
        (mrcPack χ pP pD) ≤ 1
      rw [Fin.sum_univ_two]
      dsimp only [G, mrcSubproblemGP]
      simp only [Optimization.Monomial.eval_def, prod_rpow_pi_single,
        mrcPack_inr_inl, mrcPack_inr_inr, Real.rpow_one]
      have hEk : 0 < E k := hE k
      rw [← mul_le_mul_iff_left₀ hEk, add_mul, one_mul]
      have heq1 : (K : ℝ) / E k * pP k * E k = (K : ℝ) * pP k := by field_simp [hEk.ne']
      have heq2 : ((L : ℝ) - (K : ℝ)) / E k * pD k * E k = ((L : ℝ) - (K : ℝ)) * pD k := by
        field_simp [hEk.ne']
      linarith [hbud k]

/-- Global optimality equivalence for `mrcSubproblemGP` and maximization of `mrcSurrogateObj`
over `Problem20Feasible`. -/
theorem mrcSubproblemGP_isPrimalOpt_iff {K L M : ℕ}
    {α w ε Rreq E χTilde χ pP pD : Fin K → ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    (mrcSubproblemGP K L M α w ε Rreq E χTilde hK hKL hM hα hE hε0 hεHalf hR).IsPrimalOpt
        (mrcPack χ pP pD) ↔
      Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E χ pP pD ∧
        ∀ χ' pP' pD', Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E χ' pP' pD' →
          mrcSurrogateObj K L w ε χTilde χ' ≤ mrcSurrogateObj K L w ε χTilde χ := by
  let G := mrcSubproblemGP K L M α w ε Rreq E χTilde hK hKL hM hα hE hε0 hεHalf hR
  change G.IsPrimalOpt (mrcPack χ pP pD) ↔ _
  rw [Optimization.GeometricProgram.isPrimalOpt_iff,
    mrcSubproblemGP_isFeasible_iff hK hKL hM hα hE hε0 hεHalf hR]
  refine and_congr_right fun hfeas ↦ ⟨fun hopt χ' pP' pD' hfeas' ↦ ?_, fun hopt x' hx' ↦ ?_⟩
  · have hχ := problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas
    have hχ' := problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas'
    have hle := hopt (mrcPack χ' pP' pD')
      ((mrcSubproblemGP_isFeasible_iff hK hKL hM hα hE hε0 hεHalf hR).mpr hfeas')
    rw [mrcSubproblemGP_obj_eval hK hKL hM hα hE hε0 hεHalf hR hχ,
      mrcSubproblemGP_obj_eval hK hKL hM hα hE hε0 hεHalf hR hχ',
      Real.exp_le_exp, neg_le_neg_iff] at hle
    exact hle
  · have hx'pack : mrcPack (mrcChi x') (mrcPilotP x') (mrcPayloadP x') = x' :=
      mrcPack_unpack x'
    rw [← hx'pack] at hx' ⊢
    have hfeas' := (mrcSubproblemGP_isFeasible_iff hK hKL hM hα hE hε0 hεHalf hR).mp hx'
    have hχ := problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas
    have hχ' := problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas'
    rw [mrcSubproblemGP_obj_eval hK hKL hM hα hE hε0 hεHalf hR hχ,
      mrcSubproblemGP_obj_eval hK hKL hM hα hE hε0 hεHalf hR hχ',
      Real.exp_le_exp, neg_le_neg_iff]
    exact hopt _ _ _ hfeas'

/-- Global convexity of the log-transformed objective of `mrcSubproblemGP`. -/
theorem convexOn_log_mrcSubproblemGP_obj {K L M : ℕ}
    {α w ε Rreq E χTilde : Fin K → ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    ConvexOn ℝ Set.univ (fun y : MrcVarIdx K → ℝ ↦
      Real.log ((mrcSubproblemGP K L M α w ε Rreq E χTilde
        hK hKL hM hα hE hε0 hεHalf hR).obj.eval (Optimization.coordExp y))) :=
  Optimization.Posynomial.convexOn_univ_log_eval_coordExp _

/-- Convexity of the log-transformed feasible set of `mrcSubproblemGP`. -/
theorem convex_mrcSubproblemGP_logFeasibleSet {K L M : ℕ}
    {α w ε Rreq E χTilde : Fin K → ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    Convex ℝ (mrcSubproblemGP K L M α w ε Rreq E χTilde
      hK hKL hM hα hE hε0 hεHalf hR).logFeasibleSet :=
  Optimization.GeometricProgram.convex_logFeasibleSet _

/-! ### 3. Initialization Problem `(37)` -/

/-- Feasibility predicate for Initialization Problem `(37)`:
$0 \le \varphi$, energy budget `(24c)`, and $\varphi \gamma_k^{\mathrm{req}} \le \hat{\gamma}_k$. -/
def Init30Feasible (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (ε Rreq E : Fin K → ℝ) (φ : ℝ) (pP pD : Fin K → ℝ) : Prop :=
  0 ≤ φ ∧ EnergyBudgetFeasible K L E pP pD ∧
    ∀ k, φ * reqSinrThreshold K L (ε k) (Rreq k) ≤ effSinr pP pD k

/-- Definitional unfolding of `Init30Feasible`. -/
theorem init30Feasible_def (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (ε Rreq E : Fin K → ℝ) (φ : ℝ) (pP pD : Fin K → ℝ) :
    Init30Feasible K L effSinr ε Rreq E φ pP pD =
      (0 ≤ φ ∧ EnergyBudgetFeasible K L E pP pD ∧
        ∀ k, φ * reqSinrThreshold K L (ε k) (Rreq k) ≤ effSinr pP pD k) := by rfl

/-- Equational characterization of `Init30Feasible`. -/
@[simp]
theorem init30Feasible_iff (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (ε Rreq E : Fin K → ℝ) (φ : ℝ) (pP pD : Fin K → ℝ) :
    Init30Feasible K L effSinr ε Rreq E φ pP pD ↔
      0 ≤ φ ∧ EnergyBudgetFeasible K L E pP pD ∧
        ∀ k, φ * reqSinrThreshold K L (ε k) (Rreq k) ≤ effSinr pP pD k := by rfl

/-- Problem `(37)` is always feasible at `(φ, pP, pD) = (0, 0, 0)` when `0 ≤ E k` and
`0 ≤ effSinr 0 0 k`. -/
theorem init30Feasible_zero (K L : ℕ) {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ}
    {ε Rreq E : Fin K → ℝ} (hE : ∀ k, 0 ≤ E k) (h0 : ∀ k, 0 ≤ effSinr 0 0 k) :
    Init30Feasible K L effSinr ε Rreq E 0 0 0 :=
  ⟨le_rfl, energyBudgetFeasible_zero K L hE, fun k ↦ by simpa using h0 k⟩

/-- Zero-power feasibility of Problem `(37)` for MRC (`1 ≤ M`). -/
theorem init30Feasible_mrc_zero {K L M : ℕ} (hM : 1 ≤ M) {α ε Rreq E : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 ≤ E k) :
    Init30Feasible K L (mrcEffSinr K M α) ε Rreq E 0 0 0 :=
  init30Feasible_zero K L hE fun k ↦
    mrcEffSinr_nonneg hM hα (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) k

/-- Zero-power feasibility of Problem `(37)` for ZF (`K ≤ M`). -/
theorem init30Feasible_zf_zero {K L M : ℕ} (hKM : K ≤ M) {α ε Rreq E : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 ≤ E k) :
    Init30Feasible K L (zfEffSinr K M α) ε Rreq E 0 0 0 :=
  init30Feasible_zero K L hE fun k ↦
    zfEffSinr_nonneg hKM hα (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) k

/-- Any `Init30Feasible` point with `1 ≤ φ` yields a `Problem17Feasible` power allocation. -/
theorem problem17Feasible_of_init30Feasible_ge_one {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E : Fin K → ℝ} {φ : ℝ}
    {pP pD : Fin K → ℝ} (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k)
    (hinit : Init30Feasible K L effSinr ε Rreq E φ pP pD) (hφ : 1 ≤ φ) :
    Problem17Feasible K L effSinr ε Rreq E pP pD := by
  refine (problem17Feasible_iff_reqSinrThreshold hKL hε0 hεHalf hR).mpr
    ⟨hinit.2.1, fun k ↦ ?_⟩
  have hth := reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le
  exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hφ hth.le)).trans
    (hinit.2.2 k)

/-- Problem `(24)` is feasible iff Problem `(37)` admits a feasible point with `1 ≤ φ`. -/
theorem problem17Feasible_iff_exists_init30_ge_one {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E : Fin K → ℝ}
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    (∃ pP pD, Problem17Feasible K L effSinr ε Rreq E pP pD) ↔
      ∃ φ pP pD, 1 ≤ φ ∧ Init30Feasible K L effSinr ε Rreq E φ pP pD := by
  refine ⟨fun ⟨pP, pD, h17⟩ ↦ ?_, fun ⟨φ, pP, pD, hφ, hinit⟩ ↦ ?_⟩
  · have h17' := (problem17Feasible_iff_reqSinrThreshold hKL hε0 hεHalf hR).mp h17
    exact ⟨1, pP, pD, le_rfl, zero_le_one, h17'.1, fun k ↦ by simpa using h17'.2 k⟩
  · exact ⟨pP, pD, problem17Feasible_of_init30Feasible_ge_one hKL hε0 hεHalf hR hinit hφ⟩

/-- Variable index type `Fin 1 ⊕ (Fin K ⊕ Fin K)` representing `(φ, pP, pD)` in `(37)`. -/
abbrev Init30VarIdx (K : ℕ) : Type := Fin 1 ⊕ (Fin K ⊕ Fin K)

/-- Pack `(φ, pP, pD)` into a vector `Init30VarIdx K → ℝ`. -/
def init30Pack {K : ℕ} (φ : ℝ) (pP pD : Fin K → ℝ) : Init30VarIdx K → ℝ :=
  Sum.elim (fun _ ↦ φ) (Sum.elim pP pD)

/-- Definitional unfolding of `init30Pack`. -/
theorem init30Pack_def {K : ℕ} (φ : ℝ) (pP pD : Fin K → ℝ) :
    init30Pack φ pP pD = Sum.elim (fun _ ↦ φ) (Sum.elim pP pD) := by rfl

/-- Evaluation of `init30Pack` on the `φ` coordinate. -/
@[simp]
theorem init30Pack_inl {K : ℕ} (φ : ℝ) (pP pD : Fin K → ℝ) (z : Fin 1) :
    init30Pack φ pP pD (Sum.inl z) = φ := by rfl

/-- Evaluation of `init30Pack` on pilot power coordinates. -/
@[simp]
theorem init30Pack_inr_inl {K : ℕ} (φ : ℝ) (pP pD : Fin K → ℝ) (k : Fin K) :
    init30Pack φ pP pD (Sum.inr (Sum.inl k)) = pP k := by rfl

/-- Evaluation of `init30Pack` on payload power coordinates. -/
@[simp]
theorem init30Pack_inr_inr {K : ℕ} (φ : ℝ) (pP pD : Fin K → ℝ) (k : Fin K) :
    init30Pack φ pP pD (Sum.inr (Sum.inr k)) = pD k := by rfl

/-- Extract `φ` from `x : Init30VarIdx K → ℝ`. -/
def init30Phi {K : ℕ} (x : Init30VarIdx K → ℝ) : ℝ := x (Sum.inl 0)

/-- Extract `pP` from `x : Init30VarIdx K → ℝ`. -/
def init30PilotP {K : ℕ} (x : Init30VarIdx K → ℝ) : Fin K → ℝ :=
  fun k ↦ x (Sum.inr (Sum.inl k))

/-- Extract `pD` from `x : Init30VarIdx K → ℝ`. -/
def init30PayloadP {K : ℕ} (x : Init30VarIdx K → ℝ) : Fin K → ℝ :=
  fun k ↦ x (Sum.inr (Sum.inr k))

/-- Positive-orthant membership for `init30Pack φ pP pD`. -/
theorem init30Pack_mem_positiveOrthant_iff {K : ℕ} (φ : ℝ) (pP pD : Fin K → ℝ) :
    init30Pack φ pP pD ∈ Optimization.positiveOrthant (Init30VarIdx K) ↔
      0 < φ ∧ (∀ k, 0 < pP k) ∧ (∀ k, 0 < pD k) := by
  rw [Optimization.mem_positiveOrthant_iff]
  refine ⟨fun h ↦ ⟨h (.inl 0), fun k ↦ h (.inr (.inl k)), fun k ↦ h (.inr (.inr k))⟩,
    fun ⟨h1, h2, h3⟩ v ↦ ?_⟩
  rcases v with z | (k | k)
  · exact h1
  · exact h2 k
  · exact h3 k

/-- Term index family for the GP constraints of Initialization Problem `(37)`. -/
@[expose] def Init30TermIdx (K : ℕ) : Fin K ⊕ Fin K → Type
  | .inl k => {i : Fin K // i ≠ k} ⊕ (Fin K ⊕ Fin 2)
  | .inr _ => Fin 2

/-- `Fintype` instance on `Init30TermIdx K j`. -/
noncomputable instance instFintypeInit30TermIdx (K : ℕ) (j : Fin K ⊕ Fin K) :
    Fintype (Init30TermIdx K j) :=
  match j with
  | .inl k => inferInstanceAs (Fintype ({i : Fin K // i ≠ k} ⊕ (Fin K ⊕ Fin 2)))
  | .inr _ => inferInstanceAs (Fintype (Fin 2))

/-- `Nonempty` instance on `Init30TermIdx K j`. -/
instance instNonemptyInit30TermIdx (K : ℕ) (j : Fin K ⊕ Fin K) :
    Nonempty (Init30TermIdx K j) :=
  match j with
  | .inl _ => ⟨Sum.inr (Sum.inr (0 : Fin 2))⟩
  | .inr _ => ⟨(0 : Fin 2)⟩

private def init30SinrIneqPosynomial {K L M : ℕ} (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    {α ε Rreq : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hε0 : ∀ i, 0 < ε i)
    (hεHalf : ∀ i, ε i < 1 / 2) (hR : ∀ i, 0 < Rreq i) (k : Fin K) :
    Optimization.Posynomial (Init30VarIdx K) ({i : Fin K // i ≠ k} ⊕ (Fin K ⊕ Fin 2)) where
  terms := fun t ↦
    let req := reqSinrThreshold K L (ε k) (Rreq k)
    let F : ℝ := ((M : ℝ) - 1) * (K : ℝ) * α k ^ 2
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hαk := hα k
    have hF : 0 < F := mul_pos (mul_pos hM1 hKpos) (sq_pos_of_pos hαk)
    have hreq : 0 < req := reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le
    match t with
    | .inl i =>
      ⟨req * (α i.1 * α k * (K : ℝ)) / F,
        div_pos (mul_pos hreq (mul_pos (mul_pos (hα i.1) (hα k)) hKpos)) hF,
        Pi.single (.inl 0) 1 + Pi.single (.inr (.inr i.1)) 1 +
          Pi.single (.inr (.inr k)) (-1)⟩
    | .inr (.inl i) =>
      ⟨req * α i / F, div_pos (mul_pos hreq (hα i)) hF,
        Pi.single (.inl 0) 1 + Pi.single (.inr (.inl k)) (-1) +
          Pi.single (.inr (.inr i)) 1 + Pi.single (.inr (.inr k)) (-1)⟩
    | .inr (.inr 0) =>
      ⟨req * (α k * (K : ℝ)) / F, div_pos (mul_pos hreq (mul_pos (hα k) hKpos)) hF,
        Pi.single (.inl 0) 1 + Pi.single (.inr (.inr k)) (-1)⟩
    | .inr (.inr 1) =>
      ⟨req / F, div_pos hreq hF,
        Pi.single (.inl 0) 1 + Pi.single (.inr (.inl k)) (-1) +
          Pi.single (.inr (.inr k)) (-1)⟩

private theorem init30SinrIneqPosynomial_eval_le_one_iff {K L M : ℕ} (hK : 0 < K)
    (hKL : K < L) (hM : 2 ≤ M) {α ε Rreq pP pD : Fin K → ℝ} {φ : ℝ}
    (hα : ∀ i, 0 < α i) (hε0 : ∀ i, 0 < ε i) (hεHalf : ∀ i, ε i < 1 / 2)
    (hR : ∀ i, 0 < Rreq i) (hφ : 0 < φ) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 < pD i)
    (k : Fin K) :
    (init30SinrIneqPosynomial hK hKL hM hα hε0 hεHalf hR k).eval (init30Pack φ pP pD) ≤ 1 ↔
      φ * reqSinrThreshold K L (ε k) (Rreq k) ≤ mrcEffSinr K M α pP pD k := by
  have hxpos : ∀ v : Init30VarIdx K, 0 < init30Pack φ pP pD v :=
    (init30Pack_mem_positiveOrthant_iff φ pP pD).mpr ⟨hφ, hpP, hpD⟩
  set req := reqSinrThreshold K L (ε k) (Rreq k)
  have heval : (init30SinrIneqPosynomial hK hKL hM hα hε0 hεHalf hR k).eval
      (init30Pack φ pP pD) =
      (∑ i : {i : Fin K // i ≠ k},
        (α i.1 * α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
          (φ * req * pD i.1 * (pD k)⁻¹)) +
        (∑ i : Fin K,
          α i / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
            (φ * req * (pP k)⁻¹ * pD i * (pD k)⁻¹)) +
        (α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (φ * req * (pD k)⁻¹) +
        1 / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (φ * req * (pP k)⁻¹ * (pD k)⁻¹) := by
    rw [Optimization.Posynomial.eval_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    have hT1 : (∑ i : {i : Fin K // i ≠ k},
        ((init30SinrIneqPosynomial hK hKL hM hα hε0 hεHalf hR k).terms (.inl i)).eval
          (init30Pack φ pP pD)) =
        ∑ i : {i : Fin K // i ≠ k},
          (α i.1 * α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
            (φ * req * pD i.1 * (pD k)⁻¹) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [init30SinrIneqPosynomial, Optimization.Monomial.eval_def, Pi.add_apply,
        prod_rpow_add hxpos, prod_rpow_pi_single, init30Pack_inl, init30Pack_inr_inr,
        Real.rpow_one, Real.rpow_neg_one]
      ring
    have hT2 : (∑ i : Fin K,
        ((init30SinrIneqPosynomial hK hKL hM hα hε0 hεHalf hR k).terms
          (.inr (.inl i))).eval (init30Pack φ pP pD)) =
        ∑ i : Fin K,
          α i / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) *
            (φ * req * (pP k)⁻¹ * pD i * (pD k)⁻¹) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [init30SinrIneqPosynomial, Optimization.Monomial.eval_def, Pi.add_apply,
        prod_rpow_add hxpos, prod_rpow_pi_single, init30Pack_inl, init30Pack_inr_inl,
        init30Pack_inr_inr, Real.rpow_one, Real.rpow_neg_one]
      ring
    have hT3 : ((init30SinrIneqPosynomial hK hKL hM hα hε0 hεHalf hR k).terms
        (.inr (.inr 0))).eval (init30Pack φ pP pD) =
        (α k * (K : ℝ)) / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (φ * req * (pD k)⁻¹) := by
      simp only [init30SinrIneqPosynomial, Optimization.Monomial.eval_def, Pi.add_apply,
        prod_rpow_add hxpos, prod_rpow_pi_single, init30Pack_inl, init30Pack_inr_inr,
        Real.rpow_one, Real.rpow_neg_one]
      ring
    have hT4 : ((init30SinrIneqPosynomial hK hKL hM hα hε0 hεHalf hR k).terms
        (.inr (.inr 1))).eval (init30Pack φ pP pD) =
        1 / (((M : ℝ) - 1) * (K : ℝ) * α k ^ 2) * (φ * req * (pP k)⁻¹ * (pD k)⁻¹) := by
      simp only [init30SinrIneqPosynomial, Optimization.Monomial.eval_def, Pi.add_apply,
        prod_rpow_add hxpos, prod_rpow_pi_single, init30Pack_inl, init30Pack_inr_inl,
        init30Pack_inr_inr, Real.rpow_one, Real.rpow_neg_one]
      ring
    rw [hT1, hT2, hT3, hT4]; ring
  rw [heval]
  exact mrcSinrRatio_le_one_iff hK hM hα hpP hpD k (φ * req)

/-- Geometric program reformulation of Initialization Problem `(37)`
for MRC, minimizing `φ⁻¹` over `0 < φ, 0 < pP k, 0 < pD k`. -/
def init30GP (K L M : ℕ) (α ε Rreq E : Fin K → ℝ)
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    Optimization.GeometricProgram (Init30VarIdx K) (Fin 1) Empty
      (Fin K ⊕ Fin K) (Init30TermIdx K) where
  obj := ⟨fun _ ↦ ⟨1, one_pos, Pi.single (.inl 0) (-1)⟩⟩
  eqCon := Empty.elim
  ineqCon := fun j ↦ match j with
    | .inl k => init30SinrIneqPosynomial hK hKL hM hα hε0 hεHalf hR k
    | .inr k =>
      ⟨fun (t : Fin 2) ↦ match t with
        | 0 => ⟨(K : ℝ) / E k, div_pos (Nat.cast_pos.mpr hK) (hE k),
            Pi.single (.inr (.inl k)) 1⟩
        | 1 => ⟨((L : ℝ) - (K : ℝ)) / E k,
            div_pos (sub_pos.mpr (Nat.cast_lt.mpr hKL)) (hE k),
            Pi.single (.inr (.inr k)) 1⟩⟩

/-- Objective evaluation `init30GP.obj.eval (init30Pack φ pP pD) = φ⁻¹`. -/
theorem init30GP_obj_eval {K L M : ℕ} {α ε Rreq E pP pD : Fin K → ℝ} {φ : ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    (init30GP K L M α ε Rreq E hK hKL hM hα hE hε0 hεHalf hR).obj.eval
      (init30Pack φ pP pD) = φ⁻¹ := by
  simp [init30GP, Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def,
    prod_rpow_pi_single, Real.rpow_neg_one]

/-- Feasibility equivalence for `init30GP` and `0 < φ ∧ Init30Feasible`. -/
theorem init30GP_isFeasible_iff {K L M : ℕ} {α ε Rreq E pP pD : Fin K → ℝ} {φ : ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    (init30GP K L M α ε Rreq E hK hKL hM hα hE hε0 hεHalf hR).IsFeasible
        (init30Pack φ pP pD) ↔
      0 < φ ∧ Init30Feasible K L (mrcEffSinr K M α) ε Rreq E φ pP pD := by
  let G := init30GP K L M α ε Rreq E hK hKL hM hα hE hε0 hεHalf hR
  change G.IsFeasible (init30Pack φ pP pD) ↔ _
  rw [Optimization.GeometricProgram.isFeasible_iff, init30Pack_mem_positiveOrthant_iff]
  refine ⟨fun ⟨⟨hφ, hpP, hpD⟩, _, hineq⟩ ↦ ?_, fun ⟨hφ, hinit⟩ ↦ ?_⟩
  · refine ⟨hφ, (init30Feasible_iff K L (mrcEffSinr K M α) ε Rreq E φ pP pD).mpr
      ⟨hφ.le, (energyBudgetFeasible_iff K L E pP pD).mpr
        ⟨fun k ↦ (hpP k).le, fun k ↦ (hpD k).le, fun k ↦ ?_⟩, fun k ↦ ?_⟩⟩
    · have hk := hineq (.inr k)
      rw [Optimization.Posynomial.eval_def] at hk
      change ∑ t : Fin 2, ((G.ineqCon (.inr k)).terms t).eval (init30Pack φ pP pD) ≤ 1 at hk
      rw [Fin.sum_univ_two] at hk
      dsimp only [G, init30GP] at hk
      simp only [Optimization.Monomial.eval_def, prod_rpow_pi_single,
        init30Pack_inr_inl, init30Pack_inr_inr, Real.rpow_one] at hk
      have hEk : 0 < E k := hE k
      rw [← mul_le_mul_iff_left₀ hEk, add_mul, one_mul] at hk
      have heq1 : (K : ℝ) / E k * pP k * E k = (K : ℝ) * pP k := by field_simp [hEk.ne']
      have heq2 : ((L : ℝ) - (K : ℝ)) / E k * pD k * E k = ((L : ℝ) - (K : ℝ)) * pD k := by
        field_simp [hEk.ne']
      linarith
    · exact (init30SinrIneqPosynomial_eval_le_one_iff hK hKL hM hα hε0 hεHalf hR
        hφ hpP hpD k).mp (hineq (.inl k))
  · have hinit' := (init30Feasible_iff K L (mrcEffSinr K M α) ε Rreq E φ pP pD).mp hinit
    obtain ⟨hpP_nn, hpD_nn, hbud⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hinit'.2.1
    have hsinr_pos : ∀ k, 0 < mrcEffSinr K M α pP pD k := fun k ↦
      lt_of_lt_of_le (mul_pos hφ (reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le))
        (hinit'.2.2 k)
    have hpP : ∀ k, 0 < pP k := fun k ↦
      (powers_pos_of_mrcEffSinr_pos (hpP_nn k) (hpD_nn k) (hsinr_pos k)).1
    have hpD : ∀ k, 0 < pD k := fun k ↦
      (powers_pos_of_mrcEffSinr_pos (hpP_nn k) (hpD_nn k) (hsinr_pos k)).2
    refine ⟨⟨hφ, hpP, hpD⟩, fun e ↦ Empty.elim e, fun j ↦ ?_⟩
    rcases j with k | k
    · exact (init30SinrIneqPosynomial_eval_le_one_iff hK hKL hM hα hε0 hεHalf hR
        hφ hpP hpD k).mpr (hinit'.2.2 k)
    · rw [Optimization.Posynomial.eval_def]
      change ∑ t : Fin 2, ((G.ineqCon (.inr k)).terms t).eval (init30Pack φ pP pD) ≤ 1
      rw [Fin.sum_univ_two]
      dsimp only [G, init30GP]
      simp only [Optimization.Monomial.eval_def, prod_rpow_pi_single,
        init30Pack_inr_inl, init30Pack_inr_inr, Real.rpow_one]
      have hEk : 0 < E k := hE k
      rw [← mul_le_mul_iff_left₀ hEk, add_mul, one_mul]
      have heq1 : (K : ℝ) / E k * pP k * E k = (K : ℝ) * pP k := by field_simp [hEk.ne']
      have heq2 : ((L : ℝ) - (K : ℝ)) / E k * pD k * E k = ((L : ℝ) - (K : ℝ)) * pD k := by
        field_simp [hEk.ne']
      linarith [hbud k]

/-- Global optimality equivalence for `init30GP`. -/
theorem init30GP_isPrimalOpt_iff {K L M : ℕ} {α ε Rreq E pP pD : Fin K → ℝ} {φ : ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    (init30GP K L M α ε Rreq E hK hKL hM hα hE hε0 hεHalf hR).IsPrimalOpt
        (init30Pack φ pP pD) ↔
      0 < φ ∧ Init30Feasible K L (mrcEffSinr K M α) ε Rreq E φ pP pD ∧
        ∀ φ' pP' pD', 0 < φ' → Init30Feasible K L (mrcEffSinr K M α) ε Rreq E φ' pP' pD' →
          φ' ≤ φ := by
  let G := init30GP K L M α ε Rreq E hK hKL hM hα hE hε0 hεHalf hR
  change G.IsPrimalOpt (init30Pack φ pP pD) ↔ _
  rw [Optimization.GeometricProgram.isPrimalOpt_iff,
    init30GP_isFeasible_iff hK hKL hM hα hE hε0 hεHalf hR]
  refine ⟨fun ⟨⟨hφ, hinit⟩, hopt⟩ ↦ ⟨hφ, hinit, fun φ' pP' pD' hφ' hinit' ↦ ?_⟩,
    fun ⟨hφ, hinit, hopt⟩ ↦ ⟨⟨hφ, hinit⟩, fun x' hx' ↦ ?_⟩⟩
  · have hle := hopt (init30Pack φ' pP' pD')
      ((init30GP_isFeasible_iff hK hKL hM hα hE hε0 hεHalf hR).mpr ⟨hφ', hinit'⟩)
    rw [init30GP_obj_eval, init30GP_obj_eval] at hle
    exact (inv_le_inv₀ hφ hφ').mp hle
  · have hx'pack : init30Pack (init30Phi x') (init30PilotP x') (init30PayloadP x') = x' := by
      ext v
      rcases v with z | (k | k)
      · rw [Fin.eq_zero z]; rfl
      · rfl
      · rfl
    rw [← hx'pack] at hx' ⊢
    obtain ⟨hφ', hinit'⟩ := (init30GP_isFeasible_iff hK hKL hM hα hE hε0 hεHalf hR).mp hx'
    rw [init30GP_obj_eval, init30GP_obj_eval]
    exact (inv_le_inv₀ hφ hφ').mpr (hopt _ _ _ hφ' hinit')

/-- If Problem `(24)` is feasible, any optimal solution of `init30GP` satisfies `1 ≤ φ` and
supplies a `Problem17Feasible` power allocation. -/
theorem problem17Feasible_of_init30GP_isPrimalOpt {K L M : ℕ}
    {α ε Rreq E pP pD : Fin K → ℝ} {φ : ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (hex : ∃ pP₀ pD₀, Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E pP₀ pD₀)
    (hopt : (init30GP K L M α ε Rreq E hK hKL hM hα hE hε0 hεHalf hR).IsPrimalOpt
      (init30Pack φ pP pD)) :
    1 ≤ φ ∧ Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E pP pD := by
  obtain ⟨_, hinit, hmax⟩ := (init30GP_isPrimalOpt_iff hK hKL hM hα hE hε0 hεHalf hR).mp hopt
  obtain ⟨φ₀, pP₀, pD₀, hφ₀, hinit₀⟩ :=
    (problem17Feasible_iff_exists_init30_ge_one hKL hε0 hεHalf hR).mp hex
  have h1le : 1 ≤ φ := hφ₀.trans (hmax φ₀ pP₀ pD₀ (lt_of_lt_of_le zero_lt_one hφ₀) hinit₀)
  exact ⟨h1le, problem17Feasible_of_init30Feasible_ge_one hKL hε0 hεHalf hR hinit h1le⟩

/-- Global convexity of the log-transformed objective of `init30GP`. -/
theorem convexOn_log_init30GP_obj {K L M : ℕ} {α ε Rreq E : Fin K → ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    ConvexOn ℝ Set.univ (fun y : Init30VarIdx K → ℝ ↦
      Real.log ((init30GP K L M α ε Rreq E
        hK hKL hM hα hE hε0 hεHalf hR).obj.eval (Optimization.coordExp y))) :=
  Optimization.Posynomial.convexOn_univ_log_eval_coordExp _

/-- Convexity of the log-transformed feasible set of `init30GP`. -/
theorem convex_init30GP_logFeasibleSet {K L M : ℕ} {α ε Rreq E : Fin K → ℝ}
    (hK : 0 < K) (hKL : K < L) (hM : 2 ≤ M)
    (hα : ∀ k, 0 < α k) (hE : ∀ k, 0 < E k) (hε0 : ∀ k, 0 < ε k)
    (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    Convex ℝ (init30GP K L M α ε Rreq E hK hKL hM hα hE hε0 hεHalf hR).logFeasibleSet :=
  Optimization.GeometricProgram.convex_logFeasibleSet _

end Papers.arxiv_1912_12438

end
