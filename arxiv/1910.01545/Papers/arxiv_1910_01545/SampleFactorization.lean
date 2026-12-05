module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Guss, Ruslan Salakhutdinov, "On
   Universal Approximation by Neural Networks with Uniform Guarantees on Approximation of
   Infinite Dimensional Maps", arXiv:1910.01545 (v1), https://arxiv.org/abs/1910.01545. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_01545.Layers
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Sample Factorizations, Partition-of-Unity Interpolation, and Map Factorization

This module formalizes Section 5.1 (`\label{sec:sample_factorizations}`) of Guss and Salakhutdinov
(`arXiv:1910.01545v1`), including Definition 7 (`SampleFactorization`), explicit continuous
partition-of-unity interpolation (`pouBasis`, `pouInterpCLM`), Lemma 9
(`exists_sampleFactorization_of_isCompact` and its explicit covering-number bound for Lipschitz
families), and Proposition 8 (`map_factorization`).

## Main declarations

- `Papers.arxiv_1910_01545.SampleFactorization`: linear encoder/decoder pair `(Δ, Δ*)` between
  `C(K, ℝ)` and `Fin M → ℝ` satisfying `Δ* ∘ Δ ≈_δ id` on `E` and `Δ ∘ Δ* = id` on `ℝ^M`.
- `Papers.arxiv_1910_01545.SampleFactorizable`: existence of `δ`-sample factorizations for every
  `δ > 0`.
- `Papers.arxiv_1910_01545.pointEvalCLM`: bounded linear point-evaluation map `f ↦ (f (x i))_i`.
- `Papers.arxiv_1910_01545.pouBasis`: continuous partition-of-unity basis subordinate to `γ`-balls
  with exact nodal Kronecker-delta interpolation `pouBasis ... i (x j) = if i = j then 1 else 0`.
- `Papers.arxiv_1910_01545.pouInterpCLM`: bounded linear partition-of-unity interpolator with
  operator norm `≤ 1` and exact right-inverse property `pointEvalCLM x ∘ pouInterpCLM = id`.
- `Papers.arxiv_1910_01545.exists_sampleFactorization_of_isCompact`: Lemma 9 existence of a
  point-evaluation sample factorization with decoder norm `≤ 1` on any compact `E ⊆ C(K, ℝ)`.
- `Papers.arxiv_1910_01545.exists_sampleFactorization_lipschitz_bound`: explicit covering-number
  sample factorization order `M = Metric.coveringNumber γ univ` for `λ`-Lipschitz function families.
- `Papers.arxiv_1910_01545.inducedFiniteMap`, `Papers.arxiv_1910_01545.realizedFactorMap`, and
  `Papers.arxiv_1910_01545.map_factorization`: Proposition 8 functorial map factorization.

## Source correspondence

In `arXiv:1910.01545v1`:
- `sections/proofs.tex:22-35` (`Definition 7`, `\label{def:sample_factorization}`):
  `SampleFactorization`, `SampleFactorizable`.
- `sections/proofs.tex:39-70` (`Proposition 8`, `\label{prop:map_factorization}`):
  `inducedFiniteMap`, `realizedFactorMap`, `map_factorization`.
- `sections/proofs.tex:75-119` (`Lemma 9`, `\label{lem:sample_conditions}`): `pouBasis`,
  `pouInterpCLM`, `exists_sampleFactorization_of_isCompact`,
  `exists_sampleFactorization_lipschitz_bound`.
-/

public section

namespace Papers.arxiv_1910_01545

open Metric Set
open scoped NNReal

/-! ### Definition 7: Sample Factorizations (`def:sample_factorization`) -/

section SampleFactorizationDefs

/-- **Sample factorization** (`Definition 7`, `\label{def:sample_factorization}`): a pair of
continuous linear maps `encode : C(K, ℝ) →L[ℝ] (Fin M → ℝ)` (`Δ`) and
`decode : (Fin M → ℝ) →L[ℝ] C(K, ℝ)` (`Δ*`) on a compact domain `K` such that `Δ* ∘ Δ`
`δ`-approximately commutes with `id` on `E ⊆ C(K, ℝ)` (`\natural_δ`) and `Δ ∘ Δ* = id` on `ℝ^M`
(`\natural_0`). -/
structure SampleFactorization {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (E : Set C(K, ℝ)) (M : ℕ) (δ : ℝ) where
  /-- Linear sampling operator `Δ : C(K, ℝ) →L[ℝ] (Fin M → ℝ)`. -/
  encode : C(K, ℝ) →L[ℝ] (Fin M → ℝ)
  /-- Linear reconstruction/interpolation operator `Δ* : (Fin M → ℝ) →L[ℝ] C(K, ℝ)`. -/
  decode : (Fin M → ℝ) →L[ℝ] C(K, ℝ)
  /-- Uniform reconstruction guarantee `sup_{f ∈ E} ‖Δ*(Δ f) - f‖ < δ`. -/
  approx_id : ApproxCommutesOn E δ (decode ∘ encode) id
  /-- Exact finite-dimensional section guarantee `Δ(Δ* y) = y` for all `y ∈ ℝ^M`. -/
  exact_retract : ∀ y : Fin M → ℝ, encode (decode y) = y

namespace SampleFactorization

/-- Composition `Δ̄ = Δ* ∘ Δ : C(K, ℝ) →L[ℝ] C(K, ℝ)` (`\Deltab` in Definition 7). -/
def reconCLM {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {E : Set C(K, ℝ)} {δ : ℝ} (sf : SampleFactorization E M δ) :
    C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  sf.decode.comp sf.encode

@[simp]
lemma reconCLM_apply {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {E : Set C(K, ℝ)} {δ : ℝ} (sf : SampleFactorization E M δ) (f : C(K, ℝ)) :
    sf.reconCLM f = sf.decode (sf.encode f) := by
  simp [reconCLM]

/-- Strict pointwise reconstruction bound `‖sf.decode (sf.encode f) - f‖ < δ` for `f ∈ E`. -/
theorem norm_decode_encode_sub_lt {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {E : Set C(K, ℝ)} {δ : ℝ} (sf : SampleFactorization E M δ) {f : C(K, ℝ)} (hf : f ∈ E) :
    ‖sf.decode (sf.encode f) - f‖ < δ := by
  simpa [dist_eq_norm] using sf.approx_id.lt hf

/-- Exact commutativity `\natural_0` of `encode ∘ decode` with `id` on `ℝ^M`. -/
theorem exactlyCommutesOn_encode_decode {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace K] {E : Set C(K, ℝ)} {δ : ℝ} (sf : SampleFactorization E M δ) :
    ExactlyCommutesOn univ (sf.encode ∘ sf.decode) id :=
  (exactlyCommutesOn_def _ _ _).mpr fun y _ ↦ sf.exact_retract y

end SampleFactorization

/-- A subset `E ⊆ C(K, ℝ)` is **sample factorizable** (`Definition 7`) if it admits a `δ`-sample
factorization of some finite order `M` for every error tolerance `δ > 0`. -/
def SampleFactorizable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (E : Set C(K, ℝ)) : Prop :=
  ∀ δ > 0, ∃ M : ℕ, Nonempty (SampleFactorization E M δ)

lemma sampleFactorizable_def {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (E : Set C(K, ℝ)) :
    SampleFactorizable E ↔ ∀ δ > 0, ∃ M : ℕ, Nonempty (SampleFactorization E M δ) :=
  Iff.rfl

end SampleFactorizationDefs

/-! ### Point Evaluation & Explicit Partition-of-Unity Interpolation -/

section PartitionOfUnityInterpolation

/-- Bounded linear point-evaluation operator `Δ : C(K, ℝ) →L[ℝ] (Fin M → ℝ)` mapping `f` to its
values `(f (x i))_{i : Fin M}` at sample nodes `x : Fin M → K`. -/
def pointEvalCLM {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) : C(K, ℝ) →L[ℝ] (Fin M → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousMap.evalCLM ℝ (x i)

@[simp]
lemma pointEvalCLM_apply {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (f : C(K, ℝ)) (i : Fin M) :
    pointEvalCLM x f i = f (x i) := by
  simp [pointEvalCLM]

/-- Operator norm bound `‖pointEvalCLM x‖ ≤ 1` with respect to the supremum norm on `C(K, ℝ)` and
`Fin M → ℝ`. -/
theorem norm_pointEvalCLM_le_one {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (x : Fin M → K) :
    ‖pointEvalCLM x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg f)]
  intro i
  exact f.norm_coe_le_norm (x i)

/-- Unnormalized nodal partition-of-unity weight
`w_i(u) = max 0 (γ - dist u (x i)) * ∏_{j ≠ i} dist u (x j)`, which vanishes outside the open ball
`B(x i, γ)` and at every other sample node `x j` (`j ≠ i`), while taking a strictly positive value
at `x i` and on `B(x i, γ)` away from other nodes. -/
private noncomputable def pouWeight {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (γ : ℝ) (i : Fin M) (u : K) : ℝ :=
  max 0 (γ - dist u (x i)) * ∏ j ∈ Finset.univ.erase i, dist u (x j)

private lemma pouWeight_nonneg {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (γ : ℝ) (i : Fin M) (u : K) :
    0 ≤ pouWeight x γ i u :=
  mul_nonneg (le_max_left 0 _) (Finset.prod_nonneg fun _ _ ↦ dist_nonneg)

private lemma continuous_pouWeight {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (γ : ℝ) (i : Fin M) :
    Continuous (pouWeight x γ i) := by
  unfold pouWeight
  refine Continuous.mul ?_ ?_
  · exact continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  · exact continuous_finsetProd _ fun j _ ↦ continuous_id.dist continuous_const

private lemma pouWeight_eq_zero_of_Node_ne {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (γ : ℝ) {i j : Fin M} (hij : i ≠ j) :
    pouWeight x γ i (x j) = 0 := by
  unfold pouWeight
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (dist_self (x j)),
    mul_zero]

private lemma pouWeight_node_pos {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    0 < pouWeight x γ i (x i) := by
  unfold pouWeight
  rw [dist_self, sub_zero, max_eq_right hγ.le]
  refine mul_pos hγ (Finset.prod_pos fun j hj ↦ ?_)
  exact dist_pos.mpr fun hxj ↦ (Finset.mem_erase.mp hj).1 (hx hxj.symm)

private lemma sum_pouWeight_pos {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) (u : K) :
    0 < ∑ k : Fin M, pouWeight x γ k u := by
  by_cases hnode : ∃ k : Fin M, u = x k
  · obtain ⟨k, rfl⟩ := hnode
    exact Finset.sum_pos' (fun j _ ↦ pouWeight_nonneg x γ j (x k))
      ⟨k, Finset.mem_univ k, pouWeight_node_pos x hx hγ k⟩
  · push Not at hnode
    obtain ⟨k, hk⟩ := hcov u
    refine Finset.sum_pos' (fun j _ ↦ pouWeight_nonneg x γ j u) ⟨k, Finset.mem_univ k, ?_⟩
    unfold pouWeight
    refine mul_pos ?_ (Finset.prod_pos fun j _ ↦ dist_pos.mpr (hnode j))
    exact lt_max_of_lt_right (sub_pos.mpr hk)

/-- Explicit continuous nodal partition-of-unity basis `pouBasis x hx hγ hcov : Fin M → C(K, ℝ)`
subordinate to the open cover `{B(x i, γ)}_{i : Fin M}` with exact Kronecker-delta property at the
distinct sample nodes `x : Fin M → K`. -/
noncomputable def pouBasis {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) (i : Fin M) : C(K, ℝ) where
  toFun u := pouWeight x γ i u / ∑ k : Fin M, pouWeight x γ k u
  continuous_toFun :=
    (continuous_pouWeight x γ i).div
      (continuous_finsetSum _ fun k _ ↦ continuous_pouWeight x γ k)
      fun u ↦ (sum_pouWeight_pos x hx hγ hcov u).ne'

/-- Non-negativity `0 ≤ pouBasis ... i u` of each partition-of-unity basis function. -/
theorem pouBasis_nonneg {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) (i : Fin M) (u : K) :
    0 ≤ pouBasis x hx hγ hcov i u :=
  div_nonneg (pouWeight_nonneg x γ i u) (sum_pouWeight_pos x hx hγ hcov u).le

/-- Partition-of-unity identity `∑ i, pouBasis ... i u = 1` at every point `u : K`. -/
theorem sum_pouBasis {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) (u : K) :
    ∑ i : Fin M, pouBasis x hx hγ hcov i u = 1 := by
  simp only [pouBasis, ContinuousMap.coe_mk, ← Finset.sum_div]
  exact div_self (sum_pouWeight_pos x hx hγ hcov u).ne'

/-- Nodal Kronecker-delta property `pouBasis ... i (x j) = if i = j then 1 else 0`. -/
theorem pouBasis_apply_self {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) (i j : Fin M) :
    pouBasis x hx hγ hcov i (x j) = if i = j then 1 else 0 := by
  simp only [pouBasis, ContinuousMap.coe_mk]
  have hsum : ∑ k : Fin M, pouWeight x γ k (x j) = pouWeight x γ j (x j) := by
    refine Finset.sum_eq_single j (fun k _ hkj ↦ pouWeight_eq_zero_of_Node_ne x γ hkj) ?_
    intro hj_not_mem
    exact False.elim (hj_not_mem (Finset.mem_univ j))
  rw [hsum]
  split_ifs with hij
  · subst hij
    exact div_self (pouWeight_node_pos x hx hγ i).ne'
  · rw [pouWeight_eq_zero_of_Node_ne x γ hij, zero_div]

/-- Support localization: whenever `pouBasis ... i u ≠ 0`, `dist u (x i) < γ`. -/
theorem dist_lt_of_pouBasis_ne_zero {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) {i : Fin M} {u : K}
    (hne : pouBasis x hx hγ hcov i u ≠ 0) :
    dist u (x i) < γ := by
  have hw_ne : pouWeight x γ i u ≠ 0 := by
    intro hw0
    apply hne
    simp [pouBasis, hw0]
  by_contra hge
  push Not at hge
  apply hw_ne
  unfold pouWeight
  rw [max_eq_left (sub_nonpos.mpr hge), zero_mul]

/-- Bounded linear partition-of-unity interpolation operator
`Δ* : (Fin M → ℝ) →L[ℝ] C(K, ℝ)` mapping `y ↦ ∑ i, y i • pouBasis ... i`. -/
noncomputable def pouInterpCLM {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) :
    (Fin M → ℝ) →L[ℝ] C(K, ℝ) :=
  ∑ i : Fin M, (ContinuousLinearMap.proj i).smulRight (pouBasis x hx hγ hcov i)

@[simp]
lemma pouInterpCLM_apply {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) (y : Fin M → ℝ) (u : K) :
    pouInterpCLM x hx hγ hcov y u = ∑ i : Fin M, y i * pouBasis x hx hγ hcov i u := by
  simp [pouInterpCLM]

/-- Exact finite-dimensional section identity `pointEvalCLM x (pouInterpCLM ... y) = y`. -/
@[simp]
theorem pointEvalCLM_comp_pouInterpCLM {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace K] (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) (y : Fin M → ℝ) :
    pointEvalCLM x (pouInterpCLM x hx hγ hcov y) = y := by
  ext j
  simp [pouBasis_apply_self]

/-- Stability in supremum norm: `‖pouInterpCLM ... y‖ ≤ ‖y‖` for every `y : Fin M → ℝ`. -/
theorem norm_pouInterpCLM_le {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) (y : Fin M → ℝ) :
    ‖pouInterpCLM x hx hγ hcov y‖ ≤ ‖y‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg y)]
  intro u
  rw [pouInterpCLM_apply, Real.norm_eq_abs]
  calc |∑ i : Fin M, y i * pouBasis x hx hγ hcov i u|
    _ ≤ ∑ i : Fin M, |y i * pouBasis x hx hγ hcov i u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin M, ‖y‖ * pouBasis x hx hγ hcov i u := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pouBasis_nonneg x hx hγ hcov i u)]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm y i) (pouBasis_nonneg x hx hγ hcov i u)
    _ = ‖y‖ := by
        rw [← Finset.mul_sum, sum_pouBasis x hx hγ hcov u, mul_one]

/-- Operator norm bound `‖pouInterpCLM ...‖ ≤ 1`. -/
theorem opNorm_pouInterpCLM_le_one {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) :
    ‖pouInterpCLM x hx hγ hcov‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  simpa using norm_pouInterpCLM_le x hx hγ hcov y

/-- Local modulus-of-continuity error bound for partition-of-unity interpolation: if `f` varies by
at most `η` on every `γ`-ball around the sample nodes `x i`, then
`‖pouInterpCLM ... (pointEvalCLM x f) - f‖ ≤ η`. -/
theorem norm_pouInterpCLM_pointEval_sub_le {d M : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace K] (x : Fin M → K) (hx : Function.Injective x) {γ : ℝ} (hγ : 0 < γ)
    (hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ) {f : C(K, ℝ)} {η : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ (i : Fin M) (u : K), dist u (x i) < γ → |f (x i) - f u| ≤ η) :
    ‖pouInterpCLM x hx hγ hcov (pointEvalCLM x f) - f‖ ≤ η := by
  rw [ContinuousMap.norm_le _ hη]
  intro u
  rw [ContinuousMap.coe_sub, Pi.sub_apply, pouInterpCLM_apply, Real.norm_eq_abs]
  have hdiff :
      (∑ i : Fin M, pointEvalCLM x f i * pouBasis x hx hγ hcov i u) - f u =
        ∑ i : Fin M, (f (x i) - f u) * pouBasis x hx hγ hcov i u := by
    have hfu : f u = ∑ i : Fin M, f u * pouBasis x hx hγ hcov i u := by
      rw [← Finset.mul_sum, sum_pouBasis x hx hγ hcov u, mul_one]
    conv_lhs => rw [hfu]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sub_mul]
  rw [hdiff]
  calc |∑ i : Fin M, (f (x i) - f u) * pouBasis x hx hγ hcov i u|
    _ ≤ ∑ i : Fin M, |(f (x i) - f u) * pouBasis x hx hγ hcov i u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin M, η * pouBasis x hx hγ hcov i u := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h0 : pouBasis x hx hγ hcov i u = 0
        · simp [h0]
        · rw [abs_mul, abs_of_nonneg (pouBasis_nonneg x hx hγ hcov i u)]
          exact mul_le_mul_of_nonneg_right
            (hosc i u (dist_lt_of_pouBasis_ne_zero x hx hγ hcov h0))
            (pouBasis_nonneg x hx hγ hcov i u)
    _ = η := by
        rw [← Finset.mul_sum, sum_pouBasis x hx hγ hcov u, mul_one]

end PartitionOfUnityInterpolation

/-! ### Lemma 9: Existence of Sample Factorizations (`lem:sample_conditions`) -/

section SampleConditions

private lemma exists_finset_ball_cover_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ S : Finset X, ∀ u : X, ∃ s ∈ S, dist u s < γ := by
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded γ hγ
  refine ⟨ht_fin.toFinset, fun u ↦ ?_⟩
  obtain ⟨s, hs_mem, hu_ball⟩ := mem_iUnion₂.mp (ht_cov (mem_univ u))
  exact ⟨s, ht_fin.mem_toFinset.mpr hs_mem, mem_ball.mp hu_ball⟩

/-- **Lemma 9** (`\label{lem:sample_conditions}`): For any compact domain
`K ⊆ EuclideanSpace ℝ (Fin d)`, any compact family `E ⊆ C(K, ℝ)`, and any error `δ > 0`, there
exist a finite sample count `M : ℕ`, injective sample nodes `x : Fin M → K`, and a `δ`-sample
factorization `sf : SampleFactorization E M δ` whose encoder is `pointEvalCLM x` and whose decoder
satisfies `‖sf.decode‖ ≤ 1`.

In place of the paper's intermediate claim that every `f' ∈ E` has a finite Lipschitz constant on
`K` (which fails for `√x` on `[0, 1]`; see `Errata.lean`), the proof uses Heine–Cantor uniform
continuity of the finitely many `(δ / 4)`-net centers on compact `K` together with the stability
bound `‖pouInterpCLM ...‖ ≤ 1`. -/
theorem exists_sampleFactorization_of_isCompact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {E : Set C(K, ℝ)} (hE : IsCompact E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (x : Fin M → K) (_ : Function.Injective x) (sf : SampleFactorization E M δ),
      sf.encode = pointEvalCLM x ∧ ‖sf.decode‖ ≤ 1 := by
  obtain ⟨t₀, ht₀_fin, ht₀_cov⟩ :=
    Metric.totallyBounded_iff.mp hE.totallyBounded (δ / 4) (by positivity)
  set F₀ : Finset C(K, ℝ) := ht₀_fin.toFinset
  have huc : ∀ g : C(K, ℝ), ∃ γ > 0, ∀ u v : K, dist u v < γ → |g v - g u| ≤ δ / 4 := by
    intro g
    obtain ⟨γ, hγ, hγ_uc⟩ :=
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.continuous)
        (δ / 4) (by positivity)
    exact ⟨γ, hγ, fun u v huv ↦ (Real.dist_eq (g v) (g u) ▸ (hγ_uc (dist_comm u v ▸ huv)).le)⟩
  choose γ_fn hγ_pos hγ_osc using huc
  set γ : ℝ := (1 : ℝ) ⊓ (if hne : F₀.Nonempty then F₀.inf' hne γ_fn else 1)
  have hγ : 0 < γ := by
    simp only [γ, lt_inf_iff]
    refine ⟨zero_lt_one, ?_⟩
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun g _ ↦ hγ_pos g
    · exact zero_lt_one
  have hγ_le : ∀ g ∈ F₀, γ ≤ γ_fn g := by
    intro g hg
    have hne : F₀.Nonempty := ⟨g, hg⟩
    calc γ ≤ if hne' : F₀.Nonempty then F₀.inf' hne' γ_fn else 1 := inf_le_right
      _ = F₀.inf' hne γ_fn := by simp [hne]
      _ ≤ γ_fn g := Finset.inf'_le γ_fn hg
  obtain ⟨S, hS_cov⟩ := exists_finset_ball_cover_compact (X := K) hγ
  set M : ℕ := S.card
  let e : Fin M ≃ S := S.equivFin.symm
  let x : Fin M → K := fun i ↦ (e i : K)
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ := by
    intro u
    obtain ⟨s, hs, hus⟩ := hS_cov u
    exact ⟨e.symm ⟨s, hs⟩, by simpa [x] using hus⟩
  set enc := pointEvalCLM x
  set dec := pouInterpCLM x hx hγ hcov
  have hexact : ∀ y : Fin M → ℝ, enc (dec y) = y :=
    pointEvalCLM_comp_pouInterpCLM x hx hγ hcov
  have hdec_norm : ‖dec‖ ≤ 1 := opNorm_pouInterpCLM_le_one x hx hγ hcov
  have henc_norm : ‖enc‖ ≤ 1 := norm_pointEvalCLM_le_one x
  have happrox : ApproxCommutesOn E δ (dec ∘ enc) id := by
    refine (approxCommutesOn_def _ _ _ _).mpr ⟨3 * δ / 4, by linarith, fun f hf ↦ ?_⟩
    obtain ⟨g, hg_mem_t₀, hfg_ball⟩ := mem_iUnion₂.mp (ht₀_cov hf)
    have hg_mem : g ∈ F₀ := ht₀_fin.mem_toFinset.mpr hg_mem_t₀
    have hfg : ‖f - g‖ ≤ δ / 4 := by
      simpa [dist_eq_norm] using (mem_ball.mp hfg_ball).le
    have hg_err : ‖dec (enc g) - g‖ ≤ δ / 4 := by
      refine norm_pouInterpCLM_pointEval_sub_le x hx hγ hcov (by positivity) fun i u hu ↦ ?_
      exact hγ_osc g u (x i) (hu.trans_le (hγ_le g hg_mem))
    have hdiff_err : ‖dec (enc (f - g))‖ ≤ δ / 4 := by
      calc ‖dec (enc (f - g))‖
        _ ≤ ‖dec‖ * ‖enc (f - g)‖ := dec.le_opNorm _
        _ ≤ 1 * (‖enc‖ * ‖f - g‖) :=
            mul_le_mul hdec_norm (enc.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * (δ / 4)) := by
            gcongr
        _ = δ / 4 := by ring
    rw [Function.comp_apply, id_eq, dist_eq_norm]
    have hdecomp : dec (enc f) - f = dec (enc (f - g)) + (dec (enc g) - g) - (f - g) := by
      simp only [map_sub]
      abel
    rw [hdecomp]
    calc ‖dec (enc (f - g)) + (dec (enc g) - g) - (f - g)‖
      _ ≤ ‖dec (enc (f - g)) + (dec (enc g) - g)‖ + ‖f - g‖ := norm_sub_le _ _
      _ ≤ ‖dec (enc (f - g))‖ + ‖dec (enc g) - g‖ + ‖f - g‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ δ / 4 + δ / 4 + δ / 4 := add_le_add (add_le_add hdiff_err hg_err) hfg
      _ = 3 * δ / 4 := by ring
  exact ⟨M, x, hx, ⟨enc, dec, happrox, hexact⟩, rfl, hdec_norm⟩

/-- Corollary of Lemma 9: every compact subset `E ⊆ C(K, ℝ)` on a compact domain `K` is sample
factorizable (`SampleFactorizable E`). -/
theorem sampleFactorizable_of_isCompact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {E : Set C(K, ℝ)} (hE : IsCompact E) :
    SampleFactorizable E := by
  intro δ hδ
  obtain ⟨M, _, _, sf, _, _⟩ := exists_sampleFactorization_of_isCompact hE hδ
  exact ⟨M, ⟨sf⟩⟩

/-- Explicit covering-number sample factorization bound (`Lemma 9`, Lipschitz regime): if every
`f ∈ E` is `lam`-Lipschitz on compact `K`, then for radius `γ₀ = ⟨δ / (4 * (lam + 1)), _⟩`,
there is a finite cover `S : Finset K` achieving `(S.card : ℕ∞) = Metric.coveringNumber γ₀ univ`
and a `δ`-sample factorization of order `S.card` on `S` (`Set.range x = (S : Set K)`) with
point-evaluation encoder and decoder norm `≤ 1`. -/
theorem exists_sampleFactorization_lipschitz_bound {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {E : Set C(K, ℝ)} {lam : ℝ≥0} (hLip : ∀ f ∈ E, LipschitzWith lam f)
    {δ : ℝ} (hδ : 0 < δ) :
    let γ₀ : ℝ≥0 := ⟨δ / (4 * ((lam : ℝ) + 1)), by positivity⟩
    ∃ (S : Finset K) (x : Fin S.card → K) (_ : Function.Injective x)
      (sf : SampleFactorization E S.card δ),
      (S.card : ℕ∞) = Metric.coveringNumber γ₀ (univ : Set K) ∧
      Set.range x = (S : Set K) ∧
      sf.encode = pointEvalCLM x ∧ ‖sf.decode‖ ≤ 1 := by
  intro γ₀
  have hγ₀_pos : (0 : ℝ) < γ₀ := by
    change 0 < δ / (4 * ((lam : ℝ) + 1))
    positivity
  have hγ₀_ne : γ₀ ≠ 0 := by
    intro h0
    exact hγ₀_pos.ne' (by simp [h0])
  have hcov_ne_top : Metric.coveringNumber γ₀ (univ : Set K) ≠ ⊤ := by
    obtain ⟨N, hN_sub, hN_fin, hN_cov⟩ :=
      Metric.exists_finite_isCover_of_isCompact hγ₀_ne (isCompact_univ (X := K))
    exact ne_top_of_le_ne_top hN_fin.encard_lt_top.ne
      (hN_cov.coveringNumber_le_encard hN_sub)
  obtain ⟨C, _, hC_fin, hC_cov, hC_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
  set S : Finset K := hC_fin.toFinset
  have hS_card : (S.card : ℕ∞) = Metric.coveringNumber γ₀ (univ : Set K) := by
    rw [← hC_card, ← hC_fin.encard_eq_coe_toFinset_card]
  set γ : ℝ := 2 * (γ₀ : ℝ)
  have hγ : 0 < γ := by positivity
  let e : Fin S.card ≃ S := S.equivFin.symm
  let x : Fin S.card → K := fun i ↦ (e i : K)
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hx_range : Set.range x = (S : Set K) := by
    ext u
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hu
      exact ⟨e.symm ⟨u, hu⟩, by simp [x]⟩
  have hcov : ∀ u : K, ∃ i : Fin S.card, dist u (x i) < γ := by
    intro u
    have hu_union := (Metric.isCover_iff_subset_iUnion_closedBall.mp hC_cov) (mem_univ u)
    obtain ⟨c, hc_mem, hu_ball⟩ := mem_iUnion₂.mp hu_union
    refine ⟨e.symm ⟨c, hC_fin.mem_toFinset.mpr hc_mem⟩, ?_⟩
    have hdist_le : dist u c ≤ γ₀ := mem_closedBall.mp hu_ball
    have hlt : (γ₀ : ℝ) < γ := by simp [γ, hγ₀_pos]
    simpa [x] using hdist_le.trans_lt hlt
  set enc := pointEvalCLM x
  set dec := pouInterpCLM x hx hγ hcov
  have happrox : ApproxCommutesOn E δ (dec ∘ enc) id := by
    refine (approxCommutesOn_def _ _ _ _).mpr ⟨δ / 2, half_lt_self hδ, fun f hf ↦ ?_⟩
    rw [Function.comp_apply, id_eq, dist_eq_norm]
    refine norm_pouInterpCLM_pointEval_sub_le x hx hγ hcov (by positivity) fun i u hu ↦ ?_
    have hlip_f := (hLip f hf).dist_le_mul (x i) u
    rw [Real.dist_eq] at hlip_f
    calc |f (x i) - f u|
      _ ≤ (lam : ℝ) * dist (x i) u := hlip_f
      _ = (lam : ℝ) * dist u (x i) := by rw [dist_comm]
      _ ≤ (lam : ℝ) * γ := mul_le_mul_of_nonneg_left hu.le lam.coe_nonneg
      _ ≤ ((lam : ℝ) + 1) * γ := by nlinarith [hγ.le]
      _ = δ / 2 := by
          have hlam1 : (lam : ℝ) + 1 ≠ 0 := by positivity
          change ((lam : ℝ) + 1) * (2 * (δ / (4 * ((lam : ℝ) + 1)))) = δ / 2
          field_simp [hlam1]
          ring
  exact ⟨S, x, hx, ⟨enc, dec, happrox, pointEvalCLM_comp_pouInterpCLM x hx hγ hcov⟩,
    hS_card, hx_range, rfl, opNorm_pouInterpCLM_le_one x hx hγ hcov⟩

end SampleConditions

/-! ### Proposition 8: Functorial Map Factorization (`prop:map_factorization`) -/

section MapFactorization

/-- Induced finite-dimensional map `F̃ = Δ_Y ∘ F ∘ Δ*_X : (Fin M₁ → ℝ) → (Fin M₂ → ℝ)` from
Proposition 8 (`\label{prop:map_factorization}`). -/
def inducedFiniteMap {d d' M₁ M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {E : Set C(K, ℝ)} {E' : Set C(K', ℝ)} {δ₁ δ₂ : ℝ}
    (sfX : SampleFactorization E M₁ δ₁) (sfY : SampleFactorization E' M₂ δ₂)
    (F : C(K, ℝ) → C(K', ℝ)) (y : Fin M₁ → ℝ) : Fin M₂ → ℝ :=
  sfY.encode (F (sfX.decode y))

@[simp]
lemma inducedFiniteMap_apply {d d' M₁ M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {E : Set C(K, ℝ)} {E' : Set C(K', ℝ)} {δ₁ δ₂ : ℝ}
    (sfX : SampleFactorization E M₁ δ₁) (sfY : SampleFactorization E' M₂ δ₂)
    (F : C(K, ℝ) → C(K', ℝ)) (y : Fin M₁ → ℝ) :
    inducedFiniteMap sfX sfY F y = sfY.encode (F (sfX.decode y)) := by
  simp [inducedFiniteMap]

/-- Continuity of `inducedFiniteMap sfX sfY F` whenever `F` is continuous. -/
theorem continuous_inducedFiniteMap {d d' M₁ M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {E : Set C(K, ℝ)} {E' : Set C(K', ℝ)} {δ₁ δ₂ : ℝ}
    (sfX : SampleFactorization E M₁ δ₁) (sfY : SampleFactorization E' M₂ δ₂)
    {F : C(K, ℝ) → C(K', ℝ)} (hF : Continuous F) :
    Continuous (inducedFiniteMap sfX sfY F) :=
  sfY.encode.continuous.comp (hF.comp sfX.decode.continuous)

/-- Realized factored operator `|F| = Δ*_Y ∘ F̃ ∘ Δ_X : C(K, ℝ) → C(K', ℝ)` from Proposition 8
(`\label{prop:map_factorization}`). -/
def realizedFactorMap {d d' M₁ M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {E : Set C(K, ℝ)} {E' : Set C(K', ℝ)} {δ₁ δ₂ : ℝ}
    (sfX : SampleFactorization E M₁ δ₁) (sfY : SampleFactorization E' M₂ δ₂)
    (F : C(K, ℝ) → C(K', ℝ)) (f : C(K, ℝ)) : C(K', ℝ) :=
  sfY.decode (inducedFiniteMap sfX sfY F (sfX.encode f))

@[simp]
lemma realizedFactorMap_apply {d d' M₁ M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {E : Set C(K, ℝ)} {E' : Set C(K', ℝ)} {δ₁ δ₂ : ℝ}
    (sfX : SampleFactorization E M₁ δ₁) (sfY : SampleFactorization E' M₂ δ₂)
    (F : C(K, ℝ) → C(K', ℝ)) (f : C(K, ℝ)) :
    realizedFactorMap sfX sfY F f = sfY.decode (sfY.encode (F (sfX.decode (sfX.encode f)))) := by
  simp [realizedFactorMap, inducedFiniteMap]

/-- Uniform continuity of an ambient continuous map around a compact subset `E`: for any `η > 0`,
there exists `δ > 0` such that `dist h f < δ` with `f ∈ E` implies `dist (F h) (F f) < η`, even
when `h` lies outside `E` (needed because `sfX.decode (sfX.encode f)` need not belong to `E`). -/
private lemma exists_delta_ambient_of_isCompact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} (hE : IsCompact E) {F : X → Y} (hF : Continuous F) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ f ∈ E, ∀ h : X, dist h f < δ → dist (F h) (F f) < η := by
  have hopen : ∀ x : X, ∃ r > 0, ∀ z : X, dist z x < r → dist (F z) (F x) < η / 2 :=
    fun x ↦ Metric.continuousAt_iff.mp hF.continuousAt (η / 2) (half_pos hη)
  choose r hr_pos hr_ball using hopen
  have hcov : E ⊆ ⋃ x ∈ E, ball x (r x / 2) := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (half_pos (hr_pos x))⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    hE.elim_finite_subcover_image (fun x _ ↦ isOpen_ball) hcov
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · refine ⟨1, zero_lt_one, fun f hf ↦ False.elim ?_⟩
    simpa using ht_cov hf
  · set T : Finset X := ht_fin.toFinset
    have hT_ne : T.Nonempty := ht_fin.toFinset_nonempty.mpr ht_ne
    set δ : ℝ := T.inf' hT_ne fun x ↦ r x / 2
    have hδ : 0 < δ := (Finset.lt_inf'_iff hT_ne).mpr fun x _ ↦ half_pos (hr_pos x)
    refine ⟨δ, hδ, fun f hf h hhf ↦ ?_⟩
    obtain ⟨x, hx_t, hfx⟩ := mem_iUnion₂.mp (ht_cov hf)
    have hx_T : x ∈ T := ht_fin.mem_toFinset.mpr hx_t
    have hδ_le : δ ≤ r x / 2 := Finset.inf'_le (fun z ↦ r z / 2) hx_T
    have hfx_lt : dist f x < r x :=
      (mem_ball.mp hfx).trans (half_lt_self (hr_pos x))
    have hhx_lt : dist h x < r x := by
      calc dist h x ≤ dist h f + dist f x := dist_triangle h f x
        _ < δ + r x / 2 := add_lt_add hhf (mem_ball.mp hfx)
        _ ≤ r x / 2 + r x / 2 := add_le_add_left hδ_le _
        _ = r x := add_halves (r x)
    calc dist (F h) (F f)
      _ ≤ dist (F h) (F x) + dist (F f) (F x) := dist_triangle_right _ _ _
      _ < η / 2 + η / 2 := add_lt_add (hr_ball x h hhx_lt) (hr_ball x f hfx_lt)
      _ = η := add_halves η

/-- **Proposition 8** (`Map Factorization`, `\label{prop:map_factorization}`): Let `K, K'` be
compact domains, `F : C(K, ℝ) → C(K', ℝ)` be continuous, `E ⊆ C(K, ℝ)` be compact, `ε > 0`, and
`sfY : SampleFactorization (F '' E) M₂ (ε / 2)` be an `(ε / 2)`-sample factorization of the image
`F '' E`. Then there exists an input tolerance `δX > 0` such that for every order `M₁ : ℕ` and
every `δX`-sample factorization `sfX : SampleFactorization E M₁ δX`, the realized factored map
`realizedFactorMap sfX sfY F` `ε`-approximately commutes with `F` on `E`
(`sup_{f ∈ E} ‖|F|(f) - F(f)‖ < ε`). -/
theorem map_factorization {d d' M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {F : C(K, ℝ) → C(K', ℝ)} (hF : Continuous F)
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    {ε : ℝ} (hε : 0 < ε)
    (sfY : SampleFactorization (F '' E) M₂ (ε / 2)) :
    ∃ δX > 0, ∀ (M₁ : ℕ) (sfX : SampleFactorization E M₁ δX),
      ApproxCommutesOn E ε (realizedFactorMap sfX sfY F) F := by
  set C : ℝ := ‖sfY.decode‖ * ‖sfY.encode‖
  have hC_nonneg : 0 ≤ C := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  set η : ℝ := ε / (4 * (C + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δX, hδX, hmod⟩ := exists_delta_ambient_of_isCompact hE hF hη
  obtain ⟨ηY, hηY_lt, hηY_bound⟩ := (approxCommutesOn_def _ _ _ _).mp sfY.approx_id
  refine ⟨δX, hδX, fun M₁ sfX ↦ ?_⟩
  refine (approxCommutesOn_def _ _ _ _).mpr
    ⟨ε / 4 + max ηY 0, by linarith [max_lt hηY_lt (half_pos hε)], fun f hf ↦ ?_⟩
  have hf_dist : dist (sfX.decode (sfX.encode f)) f < δX := sfX.approx_id.lt hf
  have hF_dist : dist (F (sfX.decode (sfX.encode f))) (F f) < η :=
    hmod f hf (sfX.decode (sfX.encode f)) hf_dist
  have hreconY : dist (sfY.decode (sfY.encode (F f))) (F f) ≤ max ηY 0 :=
    (hηY_bound (F f) (mem_image_of_mem F hf)).trans (le_max_left _ _)
  have hlinY :
      dist (sfY.decode (sfY.encode (F (sfX.decode (sfX.encode f)))))
        (sfY.decode (sfY.encode (F f))) ≤ ε / 4 := by
    rw [dist_eq_norm, ← map_sub, ← map_sub]
    calc ‖sfY.decode (sfY.encode (F (sfX.decode (sfX.encode f)) - F f))‖
      _ ≤ ‖sfY.decode‖ * ‖sfY.encode (F (sfX.decode (sfX.encode f)) - F f)‖ :=
          sfY.decode.le_opNorm _
      _ ≤ ‖sfY.decode‖ * (‖sfY.encode‖ * ‖F (sfX.decode (sfX.encode f)) - F f‖) :=
          mul_le_mul_of_nonneg_left (sfY.encode.le_opNorm _) (norm_nonneg _)
      _ = C * dist (F (sfX.decode (sfX.encode f))) (F f) := by
          rw [← mul_assoc, dist_eq_norm]
      _ ≤ C * η := mul_le_mul_of_nonneg_left hF_dist.le hC_nonneg
      _ ≤ ε / 4 := by
          have hC1 : C + 1 > 0 := by positivity
          simp only [η]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_four]
          nlinarith
  rw [realizedFactorMap_apply]
  exact (dist_triangle _ (sfY.decode (sfY.encode (F f))) _).trans (add_le_add hlinY hreconY)

end MapFactorization

end Papers.arxiv_1910_01545
