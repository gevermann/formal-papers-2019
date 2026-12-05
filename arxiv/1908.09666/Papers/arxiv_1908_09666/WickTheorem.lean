module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_09666.Adjacency
public import Papers.arxiv_1908_09666.FunctionStarProps
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wick Theorem and Wick Powers

Formalizes Section 4 (Eq. (4.1) through Remark 4.2, Eqs. (4.1)–(4.6)) of `arXiv:1908.09666v4`
under standard Lean axioms:
- Coordinate embedding `coordEmbedAlg`, diagonal bivector `diagBivectorOp`, coordinatewise star
  product `coordStarProd`, exponential and adjacency expansions (`coordStarProd_eq_formalExp`,
  `noncommProd_deriv_pow_prod`, `diagBivectorOp_pow_prod_of_supp`, `coordStarProd_coeff`).
- Repeated univariate star products (`diagAlgHom`, `constPropMatrix`, `diagStarHom`,
  `coordStarProd_replicate`, `coordStarProd_replicate_coeff`), matching matrices
  (`matchingAdjMatrices`, `card_matchingAdjMatrices_mul`, `edgeSupport`, `vertexSupport`),
  Wick powers (`wickPow`, `wickPow_coeff`, `wickPow_coeff_eq_hermite`,
  `wickPow_evalAt_eq_hermiteℝ`), and the matching-sum formula `coordStarProd_idSmooth1_coeff`.
- Generalized Wick theorem and inversions (`wick_theorem`, `wick_theorem_coeff`,
  `wick_theorem_coeff_zero_right`, `wick_theorem_zero_left`, `wickPow_inversion`).

## Source correspondence
- Section 4 (`main.tex`, lines 1292–1527): Eq. (4.1), Proposition 4.1 (Eq. (4.2)), Proposition 4.2
  (Eq. (4.3)), Corollary 4.1 (Eq. (4.4)), Definition 4.1 (Eq. (4.5)), Remark 4.1, Theorem 4.1
  (Eq. (4.6)), and Remark 4.2.
-/

public section

namespace Papers.arxiv_1908_09666

open scoped TensorProduct Papers.arxiv_1908_09666
open TopologicalSpace

section WickSection

variable {d : ℕ} {𝒜 : Type*} [CommRing 𝒜] [Algebra ℝ 𝒜]

/-! ### Univariate Coordinate Embedding and Diagonal Bivector Operator -/

/-- Canonical `𝒜`-algebra homomorphism embedding univariate smooth functions with coefficients in
`𝒜` as functions of the `i`-th coordinate in `C^∞_𝒜(ℝ^d)`. -/
noncomputable def coordEmbedAlg (i : Fin d) : (𝒜 ⊗[ℝ] SmoothFun1) →ₐ[𝒜] SmoothFunAlg d 𝒜 :=
  (SmoothFunAlg.toTensorAlgEquiv (d := d) (𝒜 := 𝒜)).symm.toAlgHom.comp
    (let φ := Algebra.TensorProduct.map (AlgHom.id ℝ 𝒜) (coordEmbed i)
    { φ.toRingHom with commutes' := fun a ↦ by change φ (a ⊗ₜ[ℝ] 1) = a ⊗ₜ[ℝ] 1; simp [φ] })

@[simp]
theorem coordEmbedAlg_tmul (i : Fin d) (a : 𝒜) (f : SmoothFun1) :
    coordEmbedAlg i (a ⊗ₜ[ℝ] f) = ⟨a ⊗ₜ[ℝ] coordEmbed i f⟩ := by
  simp [coordEmbedAlg]

theorem coordEmbedAlg_one_tmul (i : Fin d) (f : SmoothFun1) :
    coordEmbedAlg i ((1 : 𝒜) ⊗ₜ[ℝ] f) = ofSmoothFun (coordEmbed i f) := by
  simp [ofSmoothFun_apply]

/-- The diagonal bivector operator `∑_{i < j} K_{ij} ∂_i ∂_j` acting on `C^∞_𝒜(ℝ^d)`. -/
noncomputable def diagBivectorOp (K : Matrix (Fin d) (Fin d) 𝒜) :
    Module.End 𝒜 (SmoothFunAlg d 𝒜) :=
  ∑ p ∈ upperPairs d, K p.1 p.2 • (partialDeriv p.1 ∘ₗ partialDeriv p.2)

theorem diagBivectorOp_def (K : Matrix (Fin d) (Fin d) 𝒜) : diagBivectorOp K =
    ∑ p ∈ upperPairs d, K p.1 p.2 • (partialDeriv p.1 ∘ₗ partialDeriv p.2) := by rfl

theorem diagBivectorOp_apply (K : Matrix (Fin d) (Fin d) 𝒜) (f : SmoothFunAlg d 𝒜) :
    diagBivectorOp K f =
      ∑ p ∈ upperPairs d, K p.1 p.2 • partialDeriv p.1 (partialDeriv p.2 f) := by
  simp [diagBivectorOp]

@[simp]
theorem diagBivectorOp_zero : diagBivectorOp (d := d) (𝒜 := 𝒜) 0 = 0 := by simp [diagBivectorOp]

theorem diagBivectorOp_sub (K K' : Matrix (Fin d) (Fin d) 𝒜) :
    diagBivectorOp (K - K') = diagBivectorOp K - diagBivectorOp K' := LinearMap.ext fun _ ↦ by
  simp [diagBivectorOp_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma commute_partialDeriv_pair (i j k l : Fin d) :
    Commute (partialDeriv (d := d) (𝒜 := 𝒜) i ∘ₗ partialDeriv j)
      (partialDeriv k ∘ₗ partialDeriv l) := LinearMap.ext fun f ↦ by
  simp only [mul_apply_eq_comp, LinearMap.comp_apply]
  rw [partialDeriv_comm j k, partialDeriv_comm j l, partialDeriv_comm i k, partialDeriv_comm i l]

theorem commute_diagBivectorOp (K K' : Matrix (Fin d) (Fin d) 𝒜) :
    Commute (diagBivectorOp K) (diagBivectorOp K') :=
  Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun q _ ↦
    ((commute_partialDeriv_pair p.1 p.2 q.1 q.2).smul_left _).smul_right _

/-! ### Coordinatewise Star Product and Exponential Formula -/

omit [Algebra ℝ 𝒜] in
private lemma linearMap_pow_intertwine {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module 𝒜 M] [Module 𝒜 N] (L : M →ₗ[𝒜] N) (T₁ : Module.End 𝒜 M) (T₂ : Module.End 𝒜 N)
    (h : L.comp T₁ = T₂.comp L) : ∀ k x, L ((T₁ ^ k) x) = (T₂ ^ k) (L x)
  | 0, _ => by simp
  | k + 1, x => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← LinearMap.comp_apply, h,
      LinearMap.comp_apply, linearMap_pow_intertwine L T₁ T₂ h k x]

private noncomputable def biv2 (K : Matrix (Fin d) (Fin d) 𝒜) :
    Module.End 𝒜 (SmoothFunAlg d 𝒜 ⊗[𝒜] SmoothFunAlg d 𝒜) :=
  ∑ i : Fin d, ∑ j : Fin d, K i j • TensorProduct.map (partialDeriv i) (partialDeriv j)

private lemma starCoeffs_eq_mul_biv2 (K : Matrix (Fin d) (Fin d) 𝒜) (k : ℕ)
    (a b : SmoothFunAlg d 𝒜) : starCoeffs K k a b = algebraMap ℝ 𝒜 ((k.factorial : ℝ)⁻¹) •
      LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜) ((biv2 K ^ k) (a ⊗ₜ[𝒜] b)) := by
  let emb := TensorProduct.map (ofTensor1 (d := d) (𝒜 := 𝒜)).toLinearMap
    (ofTensor1 (d := d) (𝒜 := 𝒜)).toLinearMap
  have hT : emb.comp (biv2 K) = (bivectorOp (m := 1) (n := 1) K).comp emb :=
    TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.comp_apply, emb, biv2, bivectorOp_tmul, LinearMap.sum_apply,
        LinearMap.smul_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, map_sum, map_smul,
        tensorPartialDeriv_ofTensor1]
  have hmul : (tensorMul.comp (tensorSplitEquiv 1 1).toLinearMap).comp emb =
      LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜) := TensorProduct.ext' fun x y ↦ by
    change tensorMul (tensorSplitEquiv 1 1 (ofTensor1 x ⊗ₜ[𝒜] ofTensor1 y)) = x * y
    rw [tensorMul_tensorSplitEquiv, tensorMul_ofTensor1, tensorMul_ofTensor1]
  rw [starCoeffs_apply, ← show emb (a ⊗ₜ[𝒜] b) = ofTensor1 a ⊗ₜ[𝒜] ofTensor1 b from rfl,
    ← linearMap_pow_intertwine emb _ _ hT k (a ⊗ₜ[𝒜] b)]
  congr 1; exact LinearMap.congr_fun hmul _

private def SuppSubset (S : Set (Fin d)) (f : SmoothFunAlg d 𝒜) : Prop :=
  ∀ j : Fin d, j ∉ S → partialDeriv j f = 0

private lemma suppSubset_smul {S : Set (Fin d)} (c : 𝒜) {f : SmoothFunAlg d 𝒜}
    (h : SuppSubset S f) : SuppSubset S (c • f) := fun j hj ↦ by rw [map_smul, h j hj, smul_zero]

private lemma suppSubset_mul {S : Set (Fin d)} {f g : SmoothFunAlg d 𝒜} (hf : SuppSubset S f)
    (hg : SuppSubset S g) : SuppSubset S (f * g) := fun j hj ↦ by
  rw [partialDeriv_mul, hf j hj, hg j hj, zero_mul, mul_zero, add_zero]

private lemma suppSubset_sum {ι : Type*} {S : Set (Fin d)} (s : Finset ι)
    (f : ι → SmoothFunAlg d 𝒜) (hf : ∀ x ∈ s, SuppSubset S (f x)) :
    SuppSubset S (∑ x ∈ s, f x) :=
  fun j hj ↦ (map_sum _ _ _).trans (Finset.sum_eq_zero fun x hx ↦ hf x hx j hj)

private lemma suppSubset_partialDeriv {S : Set (Fin d)} (i : Fin d) {f : SmoothFunAlg d 𝒜}
    (hf : SuppSubset S f) : SuppSubset S (partialDeriv i f) :=
  fun j hj ↦ by rw [partialDeriv_comm, hf j hj, map_zero]

private noncomputable def diagBivectorOpPrefix (K : Matrix (Fin d) (Fin d) 𝒜) (m : ℕ) :
    Module.End 𝒜 (SmoothFunAlg d 𝒜) :=
  ∑ p ∈ upperPairs d, if p.2.1 < m then K p.1 p.2 • (partialDeriv p.1 ∘ₗ partialDeriv p.2) else 0

private noncomputable def diagBivectorOpStep (K : Matrix (Fin d) (Fin d) 𝒜) (m₀ : Fin d) :
    Module.End 𝒜 (SmoothFunAlg d 𝒜) :=
  ∑ i : Fin d, if i.1 < m₀.1 then K i m₀ • (partialDeriv i ∘ₗ partialDeriv m₀) else 0

private lemma diagBivectorOpPrefix_self (K : Matrix (Fin d) (Fin d) 𝒜) :
    diagBivectorOpPrefix K d = diagBivectorOp K := LinearMap.ext fun _ ↦ by
  simp only [diagBivectorOpPrefix, diagBivectorOp_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [ite_eq_left_iff.mpr fun h ↦ (h p.2.isLt).elim]; rfl

private lemma diagBivectorOpPrefix_succ (K : Matrix (Fin d) (Fin d) 𝒜) (m₀ : Fin d) :
    diagBivectorOpStep K m₀ + diagBivectorOpPrefix K m₀.1 =
      diagBivectorOpPrefix K (m₀.1 + 1) := LinearMap.ext fun f ↦ by
  simp only [LinearMap.add_apply, LinearMap.sum_apply, diagBivectorOpPrefix, diagBivectorOpStep]
  have hcol : (∑ p ∈ upperPairs d, if p.2 = m₀ then
        K p.1 p.2 • (partialDeriv p.1 ∘ₗ partialDeriv p.2) f else 0) = ∑ i : Fin d,
      (if i.1 < m₀.1 then K i m₀ • (partialDeriv i ∘ₗ partialDeriv m₀) else 0) f := by
    rw [upperPairs_sum (M := SmoothFunAlg d 𝒜) d (fun a b ↦
        if b = m₀ then K a b • (partialDeriv a ∘ₗ partialDeriv b) f else 0), Finset.sum_comm,
      Finset.sum_eq_single m₀ (fun _ _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp)
        (fun hm ↦ (hm (Finset.mem_univ m₀)).elim)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i.1 < m₀.1 <;> simp [show i < m₀ ↔ i.1 < m₀.1 from Iff.rfl, hi]
  rw [add_comm, ← hcol, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h2 : p.2 = m₀
  · subst h2; simp
  · have : p.2.1 ≠ m₀.1 := fun h ↦ h2 (Fin.ext h)
    simp [h2, show p.2.1 < m₀.1 + 1 ↔ p.2.1 < m₀.1 by omega]

private lemma commute_step_prefix (K : Matrix (Fin d) (Fin d) 𝒜) (m₀ : Fin d) :
    Commute (diagBivectorOpStep K m₀) (diagBivectorOpPrefix K m₀.1) := by
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun q _ ↦ ?_; split_ifs
  · exact ((commute_partialDeriv_pair i m₀ q.1 q.2).smul_left _).smul_right _
  all_goals simp [Commute, SemiconjBy]

private lemma mul'_biv2_pow_of_supp (K : Matrix (Fin d) (Fin d) 𝒜) (m₀ : Fin d) :
    ∀ (r : ℕ) (u v : SmoothFunAlg d 𝒜), SuppSubset {j : Fin d | j.1 < m₀.1} u →
      SuppSubset {m₀} v → LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜) ((biv2 K ^ r) (u ⊗ₜ[𝒜] v)) =
        (diagBivectorOpStep K m₀ ^ r) (u * v)
  | 0, _, _, _, _ => by simp
  | r + 1, u, v, hu, hv => by
    have hbiv : biv2 K (u ⊗ₜ[𝒜] v) = ∑ i : Fin d, if i.1 < m₀.1 then
        K i m₀ • (partialDeriv i u ⊗ₜ[𝒜] partialDeriv m₀ v) else 0 := by
      simp only [biv2, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single m₀ (fun j _ hj ↦ by rw [hv j hj, TensorProduct.tmul_zero,
        smul_zero]) (fun hm ↦ (hm (Finset.mem_univ m₀)).elim)]
      split_ifs with hi <;> [rfl; rw [hu i hi, TensorProduct.zero_tmul, smul_zero]]
    have hstep : diagBivectorOpStep K m₀ (u * v) = ∑ i : Fin d, if i.1 < m₀.1 then
        K i m₀ • (partialDeriv i u * partialDeriv m₀ v) else 0 := by
      simp only [diagBivectorOpStep, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi <;> [simp only [LinearMap.smul_apply, LinearMap.comp_apply]; rfl]
      congr 1; rw [partialDeriv_mul, hu m₀ (Nat.lt_irrefl _), zero_mul, zero_add,
        partialDeriv_mul, partialDeriv_comm i m₀,
        hv i (fun h ↦ by subst h; exact Nat.lt_irrefl _ hi), map_zero, mul_zero, add_zero]
    rw [pow_succ, mul_apply_eq_comp, hbiv, map_sum, map_sum, pow_succ, mul_apply_eq_comp,
      hstep, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi <;> [rw [map_smul, map_smul, map_smul, mul'_biv2_pow_of_supp K m₀ r _ _
      (suppSubset_partialDeriv i hu) (suppSubset_partialDeriv m₀ hv)]; simp]

private lemma formalExpSeries_mul_right_of_supp (K : Matrix (Fin d) (Fin d) 𝒜) (m₀ : Fin d)
    (S V : PowerSeries (SmoothFunAlg d 𝒜)) (hV : ∀ k, SuppSubset {m₀} (seriesCoeff k V)) :
    formalExpSeries (diagBivectorOpPrefix K m₀.1) S * V =
      formalExpSeries (diagBivectorOpPrefix K m₀.1) (S * V) := by
  let P := diagBivectorOpPrefix K m₀.1
  have hP_mul u v (hv : SuppSubset {m₀} v) : P (u * v) = P u * v := by
    simp only [P, diagBivectorOpPrefix, LinearMap.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; split_ifs with hlt <;> [skip; simp]
    have h1 := mem_upperPairs.mp hp
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_mul_assoc]; congr 1
    rw [partialDeriv_mul, hv p.2 (fun h ↦ by rw [h] at hlt; exact Nat.lt_irrefl _ hlt), mul_zero,
      add_zero, partialDeriv_mul, hv p.1 (fun h ↦ by rw [h] at h1; omega), mul_zero, add_zero]
  have hP_pow (r : ℕ) u v (hv : SuppSubset {m₀} v) : (P ^ r) (u * v) = (P ^ r) u * v := by
    induction r generalizing u with
    | zero => simp
    | succ r ih => rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hP_mul u v hv, ih _]
  refine powerSeries_ext_seriesCoeff fun n ↦ ?_
  rw [seriesCoeff_eq_coeff, PowerSeries.coeff_mul, seriesCoeff_formalExpSeries]
  trans ∑ x ∈ Finset.antidiagonal n, ∑ w ∈ Finset.antidiagonal x.1, algebraMap ℝ 𝒜
      ((w.1.factorial : ℝ)⁻¹) • ((P ^ w.1) (seriesCoeff w.2 S) * seriesCoeff x.2 V)
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← seriesCoeff_eq_coeff, seriesCoeff_formalExpSeries, Finset.sum_mul,
        ← seriesCoeff_eq_coeff]; exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc _ _ _
  · rw [← sum_antidiag_assoc n fun a b c ↦
        algebraMap ℝ 𝒜 ((a.factorial : ℝ)⁻¹) • ((P ^ a) (seriesCoeff b S) * seriesCoeff c V)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [seriesCoeff_eq_coeff, PowerSeries.coeff_mul, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [← seriesCoeff_eq_coeff, ← seriesCoeff_eq_coeff, hP_pow p.1 _ _ (hV q.2)]

private lemma suppSubset_seriesCoeff_prod_lt {m : ℕ} (hm : m ≤ d)
    (W : Fin d → PowerSeries (SmoothFunAlg d 𝒜))
    (hW : ∀ i k (j : Fin d), j ≠ i → partialDeriv j (seriesCoeff k (W i)) = 0) : ∀ k,
    SuppSubset {j : Fin d | j.1 < m}
      (seriesCoeff k (List.ofFn fun i : Fin m ↦ W (Fin.castLE hm i)).prod) := by
  induction m with
  | zero => intro _; rw [List.ofFn_zero, List.prod_nil, seriesCoeff_eq_coeff,
      PowerSeries.coeff_one]; split_ifs <;> intro _ _ <;> simp [partialDeriv_one]
  | succ m ih =>
    intro _; rw [List.ofFn_succ', List.prod_concat, seriesCoeff_eq_coeff, PowerSeries.coeff_mul]
    refine suppSubset_sum _ _ fun p _ ↦ suppSubset_mul ?_ ?_ <;> rw [← seriesCoeff_eq_coeff]
    · exact fun j hj ↦ ih (Nat.le_of_succ_le hm) p.1 j fun hm' ↦ hj (Nat.lt_succ_of_lt hm')
    · exact fun j hj ↦ hW _ p.2 j fun heq ↦ hj (by change j.1 < m + 1; rw [heq]; simp)

private lemma coordStarProd_series_prefix (K : Matrix (Fin d) (Fin d) 𝒜)
    (W : Fin d → PowerSeries (SmoothFunAlg d 𝒜))
    (hW : ∀ i k (j : Fin d), j ≠ i → partialDeriv j (seriesCoeff k (W i)) = 0) :
    ∀ (m : ℕ) (hm : m ≤ d), (List.ofFn fun i : Fin m ↦
        (⟨W (Fin.castLE hm i)⟩ : FormalStarSeries (starCoeffs K))).prod.toPowerSeries =
      formalExpSeries (diagBivectorOpPrefix K m)
        (List.ofFn fun i : Fin m ↦ W (Fin.castLE hm i)).prod
  | 0, _ => by rw [List.ofFn_zero, List.prod_nil, FormalStarSeries.toPowerSeries_one,
      List.ofFn_zero, List.prod_nil, show diagBivectorOpPrefix (d := d) (𝒜 := 𝒜) K 0 = 0 by
        simp [diagBivectorOpPrefix], formalExpSeries_zero]
  | m + 1, hm => by
    let m₀ : Fin d := ⟨m, hm⟩; have hm' : m ≤ d := Nat.le_of_succ_le hm
    let P_m : FormalStarSeries (starCoeffs K) :=
      (List.ofFn fun i : Fin m ↦ (⟨W (Fin.castLE hm' i)⟩ : FormalStarSeries (starCoeffs K))).prod
    have hpow (r : ℕ) u (hu : SuppSubset {j : Fin d | j.1 < m₀.1} u) :
        SuppSubset {j : Fin d | j.1 < m₀.1} ((diagBivectorOpPrefix K m ^ r) u) := by
      induction r with
      | zero => simpa using hu
      | succ r ih =>
        rw [pow_succ', mul_apply_eq_comp]; simp only [diagBivectorOpPrefix, LinearMap.sum_apply]
        refine suppSubset_sum _ _ fun q _ ↦ ?_; split_ifs
        · exact suppSubset_smul _ (suppSubset_partialDeriv _ (suppSubset_partialDeriv _ ih))
        · exact fun _ _ ↦ map_zero _
    have hPm_supp k : SuppSubset {j : Fin d | j.1 < m₀.1} (P_m.coeff k) := by
      rw [FormalStarSeries.coeff_def, ← seriesCoeff_eq_coeff,
        coordStarProd_series_prefix K W hW m hm', seriesCoeff_formalExpSeries]
      exact suppSubset_sum _ _ fun p _ ↦
        suppSubset_smul _ (hpow p.1 _ (suppSubset_seriesCoeff_prod_lt hm' W hW p.2))
    have hmul_ser : (P_m * (⟨W m₀⟩ : FormalStarSeries (starCoeffs K))).toPowerSeries =
        formalExpSeries (diagBivectorOpStep K m₀) (P_m.toPowerSeries * W m₀) := by
      refine powerSeries_ext_seriesCoeff fun n ↦ ?_
      rw [seriesCoeff_eq_coeff, ← FormalStarSeries.coeff_def, FormalStarSeries.coeff_mul,
        seriesCoeff_formalExpSeries]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [seriesCoeff_eq_coeff, PowerSeries.coeff_mul, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [starCoeffs_eq_mul_biv2, mul'_biv2_pow_of_supp K m₀ p.1 _ _ (hPm_supp q.1)
          (fun j hj ↦ by
            rw [FormalStarSeries.coeff_def, ← seriesCoeff_eq_coeff]; exact hW m₀ _ j hj),
          FormalStarSeries.coeff_def, FormalStarSeries.coeff_def]
    rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat]
    change (P_m * (⟨W m₀⟩ : FormalStarSeries (starCoeffs K))).toPowerSeries = _
    rw [hmul_ser, coordStarProd_series_prefix K W hW m hm']
    change formalExpSeries _ (formalExpSeries (diagBivectorOpPrefix K m₀.1) _ * W m₀) = _
    rw [formalExpSeries_mul_right_of_supp K m₀ _ (W m₀) (fun k j hj ↦ hW m₀ k j hj),
      formalExpSeries_comp (commute_step_prefix K m₀), diagBivectorOpPrefix_succ K m₀]; rfl

/-- Generalized Wick product formula for formal power series whose `i`-th factor depends only on
the `i`-th coordinate `x_i`: multiplying the series in `FormalStarSeries (starCoeffs K)` agrees
with `formalExpSeries (diagBivectorOp K)` applied to their commutative PowerSeries product. -/
theorem coordStarProd_series_eq_formalExpSeries (K : Matrix (Fin d) (Fin d) 𝒜)
    (W : Fin d → PowerSeries (SmoothFunAlg d 𝒜))
    (hW : ∀ i k (j : Fin d), j ≠ i → partialDeriv j (seriesCoeff k (W i)) = 0) :
    (List.ofFn fun i : Fin d ↦ (⟨W i⟩ : FormalStarSeries (starCoeffs K))).prod.toPowerSeries =
      formalExpSeries (diagBivectorOp K) (List.ofFn W).prod := by
  simpa only [Fin.castLE_refl, diagBivectorOpPrefix_self] using
    coordStarProd_series_prefix K W hW d le_rfl

/-- The coordinatewise star product `f₁(x₁) ★_K ⋯ ★_K f_d(x_d)` in
`FormalStarSeries (starCoeffs K)` for univariate smooth functions `f : Fin d → SmoothFun1`. -/
noncomputable def coordStarProd (K : Matrix (Fin d) (Fin d) 𝒜) (f : Fin d → SmoothFun1) :
    FormalStarSeries (starCoeffs K) :=
  (List.ofFn fun i : Fin d ↦
    FormalStarSeries.constLinear (starCoeffs K) (ofSmoothFun (coordEmbed i (f i)))).prod

theorem coordStarProd_def (K : Matrix (Fin d) (Fin d) 𝒜) (f : Fin d → SmoothFun1) :
    coordStarProd K f = (List.ofFn fun i : Fin d ↦ FormalStarSeries.constLinear (starCoeffs K)
      (ofSmoothFun (coordEmbed i (f i)))).prod := by rfl

/-- Exponential formula for the coordinatewise star product:
`f₁(x₁) ★_K ⋯ ★_K f_d(x_d) = exp(ℏ ∑_{i < j} K_{ij} ∂_i ∂_j) (f₁(x₁) ⋯ f_d(x_d))`. -/
theorem coordStarProd_eq_formalExp (K : Matrix (Fin d) (Fin d) 𝒜) (f : Fin d → SmoothFun1) :
    (coordStarProd K f).toPowerSeries =
      formalExp (diagBivectorOp K) (∏ i : Fin d, ofSmoothFun (coordEmbed i (f i))) := by
  let W : Fin d → PowerSeries (SmoothFunAlg d 𝒜) :=
    fun i ↦ PowerSeries.C (ofSmoothFun (coordEmbed i (f i)))
  have hW i k (j : Fin d) (hji : j ≠ i) : partialDeriv j (seriesCoeff k (W i)) = 0 := by
    rw [seriesCoeff_eq_coeff, PowerSeries.coeff_C]; split_ifs
    · rw [partialDeriv_coordEmbed, ite_eq_right_iff.mpr fun h ↦ (hji h).elim]
    · rw [map_zero]
  have hprod : (List.ofFn W).prod = PowerSeries.mk fun k ↦
      if k = 0 then ∏ i : Fin d, ofSmoothFun (coordEmbed i (f i)) else 0 := by
    rw [List.prod_ofFn, ← map_prod PowerSeries.C]; refine powerSeries_ext_seriesCoeff fun k ↦ ?_
    rw [seriesCoeff_eq_coeff, PowerSeries.coeff_C, seriesCoeff_mk]
  have hconst : (fun i : Fin d ↦ FormalStarSeries.constLinear (starCoeffs K)
      (ofSmoothFun (coordEmbed i (f i)))) =
      fun i : Fin d ↦ (⟨W i⟩ : FormalStarSeries (starCoeffs K)) :=
    funext fun _ ↦ FormalStarSeries.ext (FormalStarSeries.toPowerSeries_constLinear _)
  rw [coordStarProd_def, hconst, coordStarProd_series_eq_formalExpSeries K W hW, hprod,
    formalExpSeries_const]

omit [Algebra ℝ 𝒜] in
private lemma single_pow_mul_univ_noncommProd {n : ℕ} {R : Type*} [Ring R] (D : Fin n → R)
    (hD : ∀ i j, Commute (D i) (D j)) (q : Fin n) (r : ℕ) (f : Fin n → ℕ) :
    D q ^ r * Finset.univ.noncommProd (fun i ↦ D i ^ f i)
        (fun i _ j _ _ ↦ ((hD i j).pow_left _).pow_right _) =
      Finset.univ.noncommProd (fun i ↦ D i ^ ((if q = i then r else 0) + f i))
        (fun i _ j _ _ ↦ ((hD i j).pow_left _).pow_right _) := by
  classical
  have hc (g : Fin n → ℕ) : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Commute fun i ↦ D i ^ g i) :=
    fun _ _ _ _ _ ↦ ((hD _ _).pow_left _).pow_right _
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ q) _ (hc f),
    ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ q) _ (hc _), ← mul_assoc,
    ← pow_add, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  exact congrArg _ <| Finset.noncommProd_congr rfl
    (fun i hi ↦ by simp [(Finset.ne_of_mem_erase hi).symm]) _

omit [Algebra ℝ 𝒜] in
private lemma noncommProd_smul_pair_pow {n : ℕ} {M : Type*} [AddCommGroup M] [Module 𝒜 M]
    (c : Fin n → Fin n → 𝒜) (D : Fin n → Module.End 𝒜 M) (hD : ∀ i j, Commute (D i) (D j))
    (s : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℕ)
    (hs : (s : Set (Fin n × Fin n)).Pairwise
      (Function.onFun Commute fun p ↦ (c p.1 p.2 • (D p.1 ∘ₗ D p.2)) ^ w p)) :
    s.noncommProd (fun p ↦ (c p.1 p.2 • (D p.1 ∘ₗ D p.2)) ^ w p) hs =
      (∏ p ∈ s, c p.1 p.2 ^ w p) • Finset.univ.noncommProd (fun i ↦ D i ^
        ((∑ p ∈ s, if p.1 = i then w p else 0) + ∑ p ∈ s, if p.2 = i then w p else 0))
        (fun i _ j _ _ ↦ ((hD i j).pow_left _).pow_right _) := by
  classical induction s using Finset.cons_induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_smul, Finset.sum_empty, add_zero, pow_zero]
    exact (Finset.noncommProd_empty _ _).trans ((Finset.noncommProd_eq_pow_card Finset.univ
      (fun _ ↦ (1 : Module.End 𝒜 M)) _ 1 fun _ _ ↦ rfl).trans (one_pow _)).symm
  | cons q s hq ih =>
    have hsm (r : 𝒜) (L : Module.End 𝒜 M) (m : ℕ) : (r • L) ^ m = r ^ m • L ^ m := by
      induction m with | zero => simp | succ m ihm =>
        rw [pow_succ', pow_succ', ihm, smul_mul_smul_comm, ← pow_succ', ← pow_succ']
    refine (Finset.noncommProd_cons s q _ hq hs).trans ?_
    rw [ih (hs.mono fun _ ↦ Finset.mem_cons.2 ∘ .inr), hsm, smul_mul_smul_comm,
      show D q.1 ∘ₗ D q.2 = D q.1 * D q.2 from rfl, (hD q.1 q.2).mul_pow, mul_assoc,
      single_pow_mul_univ_noncommProd D hD q.2 (w q),
      single_pow_mul_univ_noncommProd D hD q.1 (w q), Finset.prod_cons]
    exact congrArg _ <| Finset.noncommProd_congr rfl
      (fun i _ ↦ by rw [Finset.sum_cons, Finset.sum_cons]; congr 1; omega) _

omit [Algebra ℝ 𝒜] in
private lemma sum_upperPairs_smul_pair_pow {n k : ℕ} {M : Type*} [AddCommGroup M] [Module 𝒜 M]
    (c : Fin n → Fin n → 𝒜) (D : Fin n → Module.End 𝒜 M) (hD : ∀ a b, Commute (D a) (D b)) :
    (∑ p ∈ upperPairs n, c p.1 p.2 • (D p.1 ∘ₗ D p.2)) ^ k =
      ∑ A ∈ adjMatricesOfDeg n k, (A.multinomialCoeff : 𝒜) •
        ((∏ p ∈ upperPairs n, c p.1 p.2 ^ A.val p.1 p.2) • Finset.univ.noncommProd
          (fun i ↦ D i ^ A.rowSum i) (fun a _ b _ _ ↦ ((hD a b).pow_left _).pow_right _)) := by
  have hcomm_T a b e f : Commute (c a b • (D a ∘ₗ D b)) (c e f • (D e ∘ₗ D f)) :=
    (((hD a e).mul_right (hD a f)).mul_left ((hD b e).mul_right (hD b f))).smul_left _
      |>.smul_right _
  rw [sum_upperPairs_pow_eq_adjMatrices _ hcomm_T k]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [show (A.multinomialCoeff : Module.End 𝒜 M) = (A.multinomialCoeff : 𝒜) • 1 from
    LinearMap.ext fun _ ↦ by simp [Nat.cast_smul_eq_nsmul], smul_mul_assoc, one_mul,
    noncommProd_smul_pair_pow c D hD (upperPairs n) (fun p ↦ A.val p.1 p.2)
      (fun p _ q _ _ ↦ ((hcomm_T p.1 p.2 q.1 q.2).pow_left _).pow_right _)]
  exact congrArg _ <| congrArg _ <| Finset.noncommProd_congr rfl
    (fun i _ ↦ by rw [← A.rowSum_eq_sum_upper]) _

omit [Algebra ℝ 𝒜] in
private lemma deriv_pow_prod {B : Type*} [CommRing B] [Algebra 𝒜 B] (D : Fin d → Module.End 𝒜 B)
    (hmul : ∀ i x y, D i (x * y) = D i x * y + x * D i y) (i : Fin d) (a : ℕ) (g : Fin d → B)
    (hg : ∀ j, j ≠ i → D i (g j) = 0) :
    (D i ^ a) (∏ j : Fin d, g j) = ∏ j : Fin d, if j = i then (D i ^ a) (g j) else g j := by
  have hd_prod (g' : Fin d → B) (s : Finset (Fin d)) :
      D i (∏ j ∈ s, g' j) = ∑ j ∈ s, ∏ k ∈ s, if k = j then D i (g' k) else g' k := by
    classical induction s using Finset.induction_on with
    | empty =>
      have h := hmul i 1 1; rw [mul_one, one_mul] at h
      simpa using (add_left_cancel (a := D i 1) (by simpa [add_zero] using h)).symm
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, hmul, ih, Finset.sum_insert hb, Finset.mul_sum]; congr 1
      · rw [Finset.prod_insert hb, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact congrArg _ <| Finset.prod_congr rfl fun k hk ↦ by
          simp [show k ≠ b from fun h ↦ hb (h ▸ hk)]
      · exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.prod_insert hb, ite_eq_right_iff.mpr fun (h : b = j) ↦ absurd (h ▸ hj) hb]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, hd_prod _ Finset.univ, Finset.sum_eq_single i]
    · exact Finset.prod_congr rfl fun k _ ↦ by
        by_cases hki : k = i <;> [subst hki; simp [hki]]; simp [mul_apply_eq_comp]
    · exact fun j _ hji ↦ Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hg j hji])
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

omit [Algebra ℝ 𝒜] in
/-- Iterated product rule for commuting derivations `D : Fin d → Module.End 𝒜 B` acting on a
coordinatewise product `∏ j, g j` with `D i (g j) = 0` for `i ≠ j`. -/
theorem noncommProd_deriv_pow_prod {B : Type*} [CommRing B] [Algebra 𝒜 B]
    (D : Fin d → Module.End 𝒜 B) (hcomm : ∀ a b, Commute (D a) (D b))
    (hmul : ∀ i x y, D i (x * y) = D i x * y + x * D i y)
    (s : Finset (Fin d)) (α : Fin d → ℕ) (g : Fin d → B)
    (hg : ∀ j i : Fin d, i ≠ j → D i (g j) = 0)
    (hpair : (s : Set (Fin d)).Pairwise (Function.onFun Commute fun i ↦ D i ^ α i)) :
    (s.noncommProd (fun i ↦ D i ^ α i) hpair) (∏ j : Fin d, g j) =
      ∏ j : Fin d, if j ∈ s then (D j ^ α j) (g j) else g j := by
  classical induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.noncommProd_cons s i (fun j ↦ D j ^ α j) hi hpair, mul_apply_eq_comp,
      ih (hpair.mono fun _ hx ↦ Finset.mem_cons.mpr (.inr hx)), deriv_pow_prod D hmul i (α i)]
    · exact Finset.prod_congr rfl fun j _ ↦ by
        by_cases hji : j = i <;> [subst hji; simp [hji]]; simp [hi]
    · intro j hji; split_ifs
      · have hcp := LinearMap.congr_fun ((hcomm i j).pow_right (α j)).eq (g j)
        change D i ((D j ^ α j) (g j)) = (D j ^ α j) (D i (g j)) at hcp
        rw [hcp, hg j i hji.symm, map_zero]
      · exact hg j i hji.symm

/-- Action of `(diagBivectorOp K)^k` on any product `∏ i, g i` of univariate-coordinate elements
in `C^∞_𝒜(ℝ^d)`. -/
theorem diagBivectorOp_pow_prod_of_supp (K : Matrix (Fin d) (Fin d) 𝒜) (k : ℕ)
    (g : Fin d → SmoothFunAlg d 𝒜) (hg : ∀ j i : Fin d, i ≠ j → partialDeriv i (g j) = 0) :
    (diagBivectorOp K ^ k) (∏ i : Fin d, g i) =
      ∑ M ∈ adjMatricesOfDeg d k, (M.multinomialCoeff : 𝒜) •
        ((∏ p ∈ upperPairs d, K p.1 p.2 ^ M.val p.1 p.2) •
          ∏ i : Fin d, (partialDeriv i ^ M.rowSum i) (g i)) := by
  have hcomm : ∀ a b : Fin d, Commute (partialDeriv (d := d) (𝒜 := 𝒜) a) (partialDeriv b) :=
    fun a b ↦ LinearMap.ext fun F ↦ partialDeriv_comm a b F
  rw [diagBivectorOp_def, sum_upperPairs_smul_pair_pow (fun a b ↦ K a b) _ hcomm]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun M _ ↦ congrArg _ <| congrArg _ ?_
  simpa only [Finset.mem_univ, ite_true] using noncommProd_deriv_pow_prod
    (partialDeriv (d := d) (𝒜 := 𝒜)) hcomm partialDeriv_mul Finset.univ M.rowSum g hg
    (fun a _ b _ _ ↦ ((hcomm a b).pow_left _).pow_right _)

private lemma partialDeriv_pow_coordEmbed (i : Fin d) : ∀ (a : ℕ) (g : SmoothFun1),
    (partialDeriv i ^ a) (ofSmoothFun (𝒜 := 𝒜) (coordEmbed i g)) =
      ofSmoothFun (coordEmbed i (derivSmooth^[a] g))
  | 0, _ => by simp
  | a + 1, g => by rw [pow_succ', mul_apply_eq_comp, partialDeriv_pow_coordEmbed i a g,
      partialDeriv_coordEmbed, ite_eq_left_iff.mpr (by simp), Function.iterate_succ_apply']

/-- Action of `(diagBivectorOp K)^k` on `∏ i, f_i(x_i)` expressed via adjacency matrices (Eq. 4.2
summand). -/
theorem diagBivectorOp_pow_prod (K : Matrix (Fin d) (Fin d) 𝒜) (k : ℕ) (f : Fin d → SmoothFun1) :
    (diagBivectorOp K ^ k) (∏ i : Fin d, ofSmoothFun (𝒜 := 𝒜) (coordEmbed i (f i))) =
      ∑ M ∈ adjMatricesOfDeg d k, (M.multinomialCoeff : 𝒜) •
        ((∏ p ∈ upperPairs d, K p.1 p.2 ^ M.val p.1 p.2) •
          ∏ i : Fin d, ofSmoothFun (𝒜 := 𝒜) (coordEmbed i (derivSmooth^[M.rowSum i] (f i)))) := by
  rw [diagBivectorOp_pow_prod_of_supp K k _ fun j i hij ↦ by
    rw [partialDeriv_coordEmbed, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]]
  exact Finset.sum_congr rfl fun M _ ↦ congrArg _ (congrArg _
    (Finset.prod_congr rfl fun i _ ↦ partialDeriv_pow_coordEmbed i (M.rowSum i) (f i)))

/-- Proposition 4.1 (Eq. 4.2): explicit adjacency-matrix expansion of the `ℏ^k` coefficient of
`f₁(x₁) ★_K ⋯ ★_K f_d(x_d)`. -/
theorem coordStarProd_coeff (K : Matrix (Fin d) (Fin d) 𝒜) (f : Fin d → SmoothFun1) (k : ℕ) :
    seriesCoeff k (coordStarProd K f).toPowerSeries =
      algebraMap ℝ 𝒜 ((k.factorial : ℝ)⁻¹) •
        ∑ M ∈ adjMatricesOfDeg d k, (M.multinomialCoeff : 𝒜) •
          ((∏ p ∈ upperPairs d, K p.1 p.2 ^ M.val p.1 p.2) •
            ∏ i : Fin d,
              ofSmoothFun (𝒜 := 𝒜) (coordEmbed i (derivSmooth^[M.rowSum i] (f i)))) := by
  rw [coordStarProd_eq_formalExp, seriesCoeff_formalExp, diagBivectorOp_pow_prod]

/-! ### Repeated Univariate Star Products (Proposition 4.2, Eq. 4.3) -/

private noncomputable def diagProjCLM (i : Fin d) (l : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  (EuclideanSpace.equiv (Fin l) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin l ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))

private noncomputable def diagFunAlgHom (i : Fin d) (l : ℕ) : SmoothFun l →ₐ[ℝ] SmoothFun d where
  toFun F := SmoothMap.compCLM ℝ (diagProjCLM i l)
    (diagProjCLM i l).contDiff.contDiffOn (Set.mapsTo_univ _ _) F
  map_one' := by ext; simp [SmoothMap.compCLM_apply]
  map_mul' _ _ := by ext; simp [SmoothMap.compCLM_apply]
  map_zero' := map_zero _
  map_add' _ _ := by ext; simp [SmoothMap.compCLM_apply]
  commutes' _ := by ext; simp [SmoothMap.compCLM_apply, SmoothMap.algebraMap_apply]

private lemma partialDerivSmooth_diagFunAlgHom (i : Fin d) (l : ℕ) (j : Fin d)
    (F : SmoothFun l) : partialDerivSmooth j (diagFunAlgHom i l F) =
      if j = i then ∑ r : Fin l, diagFunAlgHom i l (partialDerivSmooth r F) else 0 := by
  ext x; rw [partialDerivSmooth_apply]
  have happ G y : diagFunAlgHom i l G y = G ⟨diagProjCLM i l y.1, trivial⟩ := by
    simp [diagFunAlgHom, SmoothMap.compCLM_apply]
  have hext : (diagFunAlgHom i l F).extend = F.extend ∘ diagProjCLM i l := funext fun y ↦ by
    rw [(diagFunAlgHom i l F).extend_apply_of_mem trivial, happ F ⟨y, trivial⟩,
      Function.comp_apply, F.extend_coe ⟨diagProjCLM i l y, trivial⟩]
  have hF := ((F.contDiffAt_extend (x := diagProjCLM i l x.1) trivial).differentiableAt
    (by simp)).hasFDerivAt
  rw [hext, (hF.comp x.1 (diagProjCLM i l).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  have hpi (s : Finset (Fin l)) (u : Fin l → EuclideanSpace ℝ (Fin l)) k :
      (∑ r ∈ s, u r) k = ∑ r ∈ s, u r k := by
    classical induction s using Finset.induction_on <;> simp [*]
  have hsm (s : Finset (Fin l)) (g : Fin l → SmoothFun d) :
      (∑ r ∈ s, g r) x = ∑ r ∈ s, g r x := by
    classical induction s using Finset.induction_on <;> simp [*]
  by_cases hji : j = i
  · subst hji
    have hsingle : diagProjCLM j l (EuclideanSpace.single j (1 : ℝ)) =
        ∑ r : Fin l, EuclideanSpace.single r (1 : ℝ) := by
      ext k; rw [show (diagProjCLM j l _) k = (EuclideanSpace.single j (1 : ℝ)) j by
          simp [diagProjCLM], hpi, show (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 by
          simp [EuclideanSpace.single], Finset.sum_eq_single k
          (fun _ _ h ↦ by simp [EuclideanSpace.single, h.symm])
          (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp [EuclideanSpace.single]
    rw [hsingle, map_sum, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hsm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [happ _ x, partialDerivSmooth_apply]
  · have hzero : diagProjCLM i l (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      ext k; simp [diagProjCLM, EuclideanSpace.single, Ne.symm hji]
    rw [hzero, map_zero, ite_eq_right_iff.mpr fun h ↦ (hji h).elim]; rfl

/-- Diagonal pullback homomorphism `C^∞_𝒜(ℝ^l) →ₐ[𝒜] C^∞_𝒜(ℝ^d)` identifying all `l` coordinates
with `x_i`. -/
noncomputable def diagAlgHom (i : Fin d) (l : ℕ) : SmoothFunAlg l 𝒜 →ₐ[𝒜] SmoothFunAlg d 𝒜 :=
  let φ := Algebra.TensorProduct.map (AlgHom.id ℝ 𝒜) (diagFunAlgHom i l)
  let φA : (𝒜 ⊗[ℝ] SmoothFun l) →ₐ[𝒜] (𝒜 ⊗[ℝ] SmoothFun d) :=
    { φ.toRingHom with commutes' := fun a ↦ by change φ (a ⊗ₜ[ℝ] 1) = a ⊗ₜ[ℝ] 1; simp [φ] }
  (SmoothFunAlg.toTensorAlgEquiv (d := d) (𝒜 := 𝒜)).symm.toAlgHom.comp
    (φA.comp (SmoothFunAlg.toTensorAlgEquiv (d := l) (𝒜 := 𝒜)).toAlgHom)

private lemma diagAlgHom_tmul (i : Fin d) (l : ℕ) (a : 𝒜) (F : SmoothFun l) :
    diagAlgHom i l ⟨a ⊗ₜ[ℝ] F⟩ = ⟨a ⊗ₜ[ℝ] diagFunAlgHom i l F⟩ := by
  simp [diagAlgHom]

theorem diagAlgHom_coordEmbed (i : Fin d) (l : ℕ) (r : Fin l) (g : SmoothFun1) :
    diagAlgHom (𝒜 := 𝒜) i l (ofSmoothFun (coordEmbed r g)) = ofSmoothFun (coordEmbed i g) := by
  have h1 : diagFunAlgHom i l (coordEmbed r g) = coordEmbed i g := by
    ext x; simp [diagFunAlgHom, SmoothMap.compCLM_apply, diagProjCLM]
  simp [ofSmoothFun_apply, diagAlgHom_tmul, h1]

private lemma partialDeriv_diagAlgHom (i : Fin d) (l : ℕ) (j : Fin d) (F : SmoothFunAlg l 𝒜) :
    partialDeriv j (diagAlgHom i l F) =
      if j = i then ∑ r : Fin l, diagAlgHom i l (partialDeriv r F) else 0 := by
  induction F using SmoothFunAlg.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]; split_ifs <;> simp [Finset.sum_add_distrib]
  | tmul _ _ =>
    simp only [diagAlgHom_tmul, partialDeriv_tmul, partialDerivSmooth_diagFunAlgHom]
    split_ifs
    · rw [SmoothFunAlg.ext_iff, SmoothFunAlg.toTensor_sum, TensorProduct.tmul_sum]
    · simp

omit [CommRing 𝒜] [Algebra ℝ 𝒜] in
/-- Constant `l × l` propagator matrix with all entries equal to `c : 𝒜`. -/
def constPropMatrix (c : 𝒜) (l : ℕ) : Matrix (Fin l) (Fin l) 𝒜 := Matrix.of fun _ _ ↦ c

omit [CommRing 𝒜] [Algebra ℝ 𝒜] in
@[simp]
theorem constPropMatrix_apply (c : 𝒜) (l : ℕ) (a b : Fin l) : constPropMatrix c l a b = c := by
  simp [constPropMatrix]

private lemma diagAlgHom_starCoeffs (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l k : ℕ)
    (a b : SmoothFunAlg l 𝒜) :
    diagAlgHom i l (starCoeffs (constPropMatrix (K i i) l) k a b) =
      starCoeffs K k (diagAlgHom i l a) (diagAlgHom i l b) := by
  let Dmap := TensorProduct.map (diagAlgHom (𝒜 := 𝒜) i l).toLinearMap
    (diagAlgHom (𝒜 := 𝒜) i l).toLinearMap
  have hz c (hc : c ≠ i) (w : SmoothFunAlg l 𝒜) : partialDeriv c (diagAlgHom i l w) = 0 := by
    rw [partialDeriv_diagAlgHom, ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
  have hT : Dmap.comp (biv2 (constPropMatrix (K i i) l)) = (biv2 K).comp Dmap :=
    TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, Dmap, biv2, LinearMap.sum_apply, LinearMap.smul_apply,
        TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_sum, map_smul,
        constPropMatrix_apply]
      rw [show (∑ r : Fin l, ∑ s : Fin l, K i i • (diagAlgHom i l (partialDeriv r u) ⊗ₜ[𝒜]
            diagAlgHom i l (partialDeriv s v))) = K i i • (partialDeriv i (diagAlgHom i l u) ⊗ₜ[𝒜]
            partialDeriv i (diagAlgHom i l v)) by
          simp_rw [← Finset.smul_sum, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul,
            partialDeriv_diagAlgHom]; simp,
        Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [hz a hai u, TensorProduct.zero_tmul, smul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
      symm; exact Finset.sum_eq_single i (fun b _ hbi ↦ by
        rw [hz b hbi v, TensorProduct.tmul_zero, smul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim)
  have hmul : (diagAlgHom (𝒜 := 𝒜) i l).toLinearMap.comp (LinearMap.mul' 𝒜 _) =
      (LinearMap.mul' 𝒜 (SmoothFunAlg d 𝒜)).comp Dmap :=
    TensorProduct.ext' fun _ _ ↦ by simp [Dmap]
  rw [starCoeffs_eq_mul_biv2, starCoeffs_eq_mul_biv2, map_smul]; congr 1
  change (diagAlgHom i l).toLinearMap ((LinearMap.mul' 𝒜 _) _) = _
  rw [← LinearMap.comp_apply (diagAlgHom i l).toLinearMap, hmul, LinearMap.comp_apply,
    linearMap_pow_intertwine Dmap _ _ hT k (a ⊗ₜ[𝒜] b)]; dsimp [Dmap]

private lemma mk_mapSeries_diag_coeff (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l k : ℕ)
    (s : FormalStarSeries (starCoeffs (constPropMatrix (K i i) l))) :
    (⟨mapSeries (diagAlgHom i l).toLinearMap s.toPowerSeries⟩ :
      FormalStarSeries (starCoeffs K)).coeff k = diagAlgHom i l (s.coeff k) := by
  rw [FormalStarSeries.coeff_mk, ← seriesCoeff_eq_coeff, seriesCoeff_mapSeries,
    seriesCoeff_eq_coeff, ← FormalStarSeries.coeff_def, AlgHom.toLinearMap_apply]

/-- Algebra homomorphism transporting formal star series for `constPropMatrix (K i i) l` along the
diagonal pullback `diagAlgHom i l`. -/
noncomputable def diagStarHom (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l : ℕ) :
    FormalStarSeries (starCoeffs (constPropMatrix (K i i) l)) →ₐ[𝒜]
      FormalStarSeries (starCoeffs K) where
  toFun s := ⟨mapSeries (diagAlgHom i l).toLinearMap s.toPowerSeries⟩
  map_one' := FormalStarSeries.ext_coeff fun _ ↦ by
    rw [mk_mapSeries_diag_coeff, FormalStarSeries.coeff_one, FormalStarSeries.coeff_one]
    split_ifs <;> simp
  map_mul' _ _ := FormalStarSeries.ext_coeff fun _ ↦ by
    simp only [mk_mapSeries_diag_coeff, FormalStarSeries.coeff_mul, map_sum,
      diagAlgHom_starCoeffs]
  map_zero' := FormalStarSeries.ext_coeff fun _ ↦ by
    rw [mk_mapSeries_diag_coeff, FormalStarSeries.coeff_def, FormalStarSeries.coeff_def,
      FormalStarSeries.toPowerSeries_zero]; simp
  map_add' _ _ := FormalStarSeries.ext_coeff fun _ ↦ by
    rw [mk_mapSeries_diag_coeff, FormalStarSeries.coeff_add, map_add,
      FormalStarSeries.coeff_add, mk_mapSeries_diag_coeff, mk_mapSeries_diag_coeff]
  commutes' a := FormalStarSeries.ext_coeff fun k ↦ by
    rw [mk_mapSeries_diag_coeff]; cases k with
    | zero =>
      rw [FormalStarSeries.coeff_zero_algebraMap, FormalStarSeries.coeff_zero_algebraMap]
      exact (diagAlgHom i l).commutes a
    | succ _ => simp [FormalStarSeries.coeff_succ_algebraMap]

@[simp]
theorem diagStarHom_coeff (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l k : ℕ)
    (s : FormalStarSeries (starCoeffs (constPropMatrix (K i i) l))) :
    (diagStarHom K i l s).coeff k = diagAlgHom i l (s.coeff k) :=
  mk_mapSeries_diag_coeff K i l k s

/-- Proposition 4.2 (series form): `f(x_i)^l` in `FormalStarSeries (starCoeffs K)` is the image
under `diagStarHom K i l` of the `l`-fold coordinatewise product for
`constPropMatrix (K i i) l`. -/
theorem coordStarProd_replicate (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l : ℕ)
    (f : SmoothFun1) :
    diagStarHom K i l (coordStarProd (constPropMatrix (K i i) l) (fun _ : Fin l ↦ f)) =
      (FormalStarSeries.constLinear (starCoeffs K) (ofSmoothFun (coordEmbed i f))) ^ l := by
  rw [coordStarProd_def, map_list_prod, List.map_ofFn]; dsimp only [Function.comp_def]
  rw [show (List.ofFn fun _ : Fin l ↦ diagStarHom K i l (FormalStarSeries.constLinear
      (starCoeffs (constPropMatrix (K i i) l)) (ofSmoothFun (coordEmbed _ f)))) =
      List.replicate l (FormalStarSeries.constLinear (starCoeffs K)
        (ofSmoothFun (coordEmbed i f))) by
    refine List.ext_getElem (by simp) fun _ _ _ ↦ FormalStarSeries.ext_coeff fun k ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_replicate, diagStarHom_coeff]
    cases k with
    | zero => rw [FormalStarSeries.coeff_zero_constLinear,
        FormalStarSeries.coeff_zero_constLinear, diagAlgHom_coordEmbed]
    | succ _ => simp [FormalStarSeries.coeff_succ_constLinear], List.prod_replicate]

omit [CommRing 𝒜] [Algebra ℝ 𝒜] in
private lemma sum_upperPairs_val_eq_upperSum {m : ℕ} (M : AdjacencyMatrix m) :
    ∑ p ∈ upperPairs m, M.val p.1 p.2 = M.upperSum := by
  have hproj (π : Fin m × Fin m → Fin m) :
      (∑ i : Fin m, ∑ p ∈ upperPairs m, if π p = i then M.val p.1 p.2 else 0) =
        ∑ p ∈ upperPairs m, M.val p.1 p.2 :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp)
  have h2 : M.deg = 2 * ∑ p ∈ upperPairs m, M.val p.1 p.2 := by
    rw [M.deg_eq_sum_rowSum]; simp_rw [M.rowSum_eq_sum_upper, Finset.sum_add_distrib]
    rw [hproj Prod.fst, hproj Prod.snd, two_mul]
  have := M.deg_eq_two_mul_upperSum; omega

omit [Algebra ℝ 𝒜] in
private lemma prod_upper_constProp {l k : ℕ} (c : 𝒜) {M : AdjacencyMatrix l}
    (hM : M ∈ adjMatricesOfDeg l k) :
    (∏ p ∈ upperPairs l, constPropMatrix c l p.1 p.2 ^ M.val p.1 p.2) = c ^ k := by
  simp only [constPropMatrix_apply, Finset.prod_pow_eq_pow_sum, sum_upperPairs_val_eq_upperSum M]
  have hdeg := mem_adjMatricesOfDeg.mp hM; rw [M.deg_eq_two_mul_upperSum] at hdeg
  rw [show M.upperSum = k by omega]

/-- Proposition 4.2 (Eq. 4.3): `ℏ^k` coefficient of the `l`-fold star power
`f(x_i) ★_K ⋯ ★_K f(x_i)`. -/
theorem coordStarProd_replicate_coeff (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l k : ℕ)
    (f : SmoothFun1) :
    (FormalStarSeries.constLinear (starCoeffs K) (ofSmoothFun (coordEmbed i f)) ^ l).coeff k =
      algebraMap ℝ 𝒜 ((k.factorial : ℝ)⁻¹) •
        (K i i ^ k • ∑ M ∈ adjMatricesOfDeg l k, (M.multinomialCoeff : 𝒜) •
          ∏ r : Fin l, ofSmoothFun (𝒜 := 𝒜) (coordEmbed i (derivSmooth^[M.rowSum r] f))) := by
  rw [← coordStarProd_replicate, diagStarHom_coeff, FormalStarSeries.coeff_def,
    ← seriesCoeff_eq_coeff, coordStarProd_coeff, map_smul, map_sum]
  congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hprod : diagAlgHom (𝒜 := 𝒜) i l (∏ r : Fin l, ofSmoothFun (coordEmbed r
      (derivSmooth^[M.rowSum r] f))) = ∏ r : Fin l, ofSmoothFun (𝒜 := 𝒜)
        (coordEmbed i (derivSmooth^[M.rowSum r] f)) :=
    (map_prod _ _ _).trans (Finset.prod_congr rfl fun r _ ↦ diagAlgHom_coordEmbed i l r _)
  rw [map_smul, map_smul, prod_upper_constProp (K i i) hM,
    smul_comm (M.multinomialCoeff : 𝒜) (K i i ^ k), hprod]

end WickSection

/-! ### Matching Adjacency Matrices, Wick Powers, and Hermite Polynomials -/

private lemma adjacencyMatrix_ext_upper {m : ℕ} {M N : AdjacencyMatrix m}
    (h : ∀ p ∈ upperPairs m, M.val p.1 p.2 = N.val p.1 p.2) : M = N := by
  ext a b; rcases lt_trichotomy a b with hab | rfl | hba
  · exact h (a, b) (mem_upperPairs.mpr hab)
  · rw [M.diag_zero, N.diag_zero]
  · rw [M.isSymm, N.isSymm]; exact h (b, a) (mem_upperPairs.mpr hba)

private lemma unit_upper_val {m : ℕ} {p q : Fin m × Fin m} (hp : p ∈ upperPairs m)
    (hq : q ∈ upperPairs m) :
    (AdjacencyMatrix.unit p.1 p.2).val q.1 q.2 = if q = p then 1 else 0 := by
  let E := AdjacencyMatrix.ofUpper (fun r : Fin m × Fin m ↦ if r = p then 1 else 0)
  have hE := AdjacencyMatrix.eq_sum_unit E; rw [Finset.sum_eq_single p] at hE
  · rw [show E.val p.1 p.2 = 1 by
      simp [E, AdjacencyMatrix.ofUpper_val_of_lt _ (mem_upperPairs.mp hp)], one_smul] at hE
    rw [← hE, AdjacencyMatrix.ofUpper_val_of_lt _ (mem_upperPairs.mp hq)]
  · exact fun r hr hne ↦ by rw [AdjacencyMatrix.ofUpper_val_of_lt _ (mem_upperPairs.mp hr),
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_smul]
  · exact fun hm ↦ (hm hp).elim

private lemma rowSum_unit_of_lt {m : ℕ} {i j : Fin m} (hij : i < j) (k : Fin m) :
    (AdjacencyMatrix.unit i j).rowSum k = if k = i ∨ k = j then 1 else 0 := by
  rw [AdjacencyMatrix.rowSum_eq_sum_upper]
  have hp : (i, j) ∈ upperPairs m := (mem_upperPairs (p := (i, j))).mpr hij
  have hproj (π : Fin m × Fin m → Fin m) : (∑ q ∈ upperPairs m, if π q = k then
      (AdjacencyMatrix.unit i j).val q.1 q.2 else 0) = if π (i, j) = k then 1 else 0 :=
    (Finset.sum_eq_single (i, j) (fun q hq hne ↦ by simp [unit_upper_val hp hq, hne])
      (fun hm ↦ (hm hp).elim)).trans (by simp [unit_upper_val hp hp])
  rw [hproj Prod.fst, hproj Prod.snd]; have := ne_of_lt hij
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [Ne.symm]

private lemma deg_unit_of_lt {m : ℕ} {i j : Fin m} (hij : i < j) :
    (AdjacencyMatrix.unit i j).deg = 2 := by
  rw [AdjacencyMatrix.deg_eq_sum_rowSum]; simp_rw [rowSum_unit_of_lt hij]; have := ne_of_lt hij
  simp_rw [show ∀ k : Fin m, (if k = i ∨ k = j then 1 else 0) =
      (if k = i then 1 else 0) + if k = j then 1 else 0 from
    fun k ↦ by by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all]
  simp [Finset.sum_add_distrib]

private lemma val_le_rowSum {m : ℕ} (M : AdjacencyMatrix m) (a b : Fin m) :
    M.val a b ≤ M.rowSum a := by
  rw [M.rowSum_eq_sum_upper]; rcases lt_trichotomy a b with hab | rfl | hba
  · have := Finset.single_le_sum (f := fun p : Fin m × Fin m ↦
      if p.1 = a then M.val p.1 p.2 else 0) (fun _ _ ↦ Nat.zero_le _)
      ((mem_upperPairs (p := (a, b))).mpr hab); simp_all; omega
  · rw [M.diag_zero]; exact Nat.zero_le _
  · have := Finset.single_le_sum (f := fun p : Fin m × Fin m ↦
      if p.2 = a then M.val p.1 p.2 else 0) (fun _ _ ↦ Nat.zero_le _)
      ((mem_upperPairs (p := (b, a))).mpr hba); rw [M.isSymm]; simp_all; omega

/-- The finite set of `l × l` adjacency matrices of degree `2k` whose row sums are all `≤ 1`,
representing `k`-edge matchings on `l` vertices. -/
def matchingAdjMatrices (l k : ℕ) : Finset (AdjacencyMatrix l) :=
  (adjMatricesOfDeg l k).filter fun M ↦ ∀ r : Fin l, M.rowSum r ≤ 1

theorem mem_matchingAdjMatrices {l k : ℕ} {M : AdjacencyMatrix l} :
    M ∈ matchingAdjMatrices l k ↔ M.deg = 2 * k ∧ ∀ r : Fin l, M.rowSum r ≤ 1 := by
  simp [matchingAdjMatrices, mem_adjMatricesOfDeg]

theorem val_le_one_of_mem_matchingAdjMatrices {l k : ℕ} {M : AdjacencyMatrix l}
    (hM : M ∈ matchingAdjMatrices l k) (a b : Fin l) : M.val a b ≤ 1 :=
  le_trans (val_le_rowSum M a b) ((mem_matchingAdjMatrices.mp hM).2 a)

theorem multinomialCoeff_of_mem_matchingAdjMatrices {l k : ℕ} {M : AdjacencyMatrix l}
    (hM : M ∈ matchingAdjMatrices l k) : M.multinomialCoeff = k.factorial := by
  have hspec := M.multinomialCoeff_spec
  have hprod : (∏ p ∈ upperPairs l, (M.val p.1 p.2).factorial) = 1 :=
    Finset.prod_eq_one fun p _ ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (val_le_one_of_mem_matchingAdjMatrices hM p.1 p.2) with h | h <;> simp [h]
  have hdeg := (mem_matchingAdjMatrices.mp hM).1; rw [M.deg_eq_two_mul_upperSum] at hdeg
  rw [hprod, one_mul, show M.upperSum = k by omega] at hspec; exact hspec

/-- There are no `k`-edge matchings on `l` vertices when `l < 2 * k`. -/
theorem matchingAdjMatrices_eq_empty_of_lt {l k : ℕ} (h : l < 2 * k) :
    matchingAdjMatrices l k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦ by
  have hle : M.deg ≤ l := M.deg_eq_sum_rowSum ▸
    (Finset.sum_le_sum fun r _ ↦ (mem_matchingAdjMatrices.mp hM).2 r).trans (by simp)
  have := (mem_matchingAdjMatrices.mp hM).1; omega

/-- The set of contracted edges `{i, j}` (`i < j`) of a matching adjacency matrix `M`. -/
def edgeSupport {l : ℕ} (M : AdjacencyMatrix l) : Finset (Fin l × Fin l) :=
  (upperPairs l).filter fun p ↦ M.val p.1 p.2 = 1

theorem mem_edgeSupport {l : ℕ} {M : AdjacencyMatrix l} {p : Fin l × Fin l} :
    p ∈ edgeSupport M ↔ p.1 < p.2 ∧ M.val p.1 p.2 = 1 := by simp [edgeSupport]

/-- The set of matched vertices `r` (`M.rowSum r = 1`) of an adjacency matrix `M`. -/
def vertexSupport {l : ℕ} (M : AdjacencyMatrix l) : Finset (Fin l) :=
  Finset.univ.filter fun r ↦ M.rowSum r = 1

theorem mem_vertexSupport {l : ℕ} {M : AdjacencyMatrix l} {r : Fin l} :
    r ∈ vertexSupport M ↔ M.rowSum r = 1 := by simp [vertexSupport]

theorem edgeSupport_card {l k : ℕ} {M : AdjacencyMatrix l} (hM : M ∈ matchingAdjMatrices l k) :
    (edgeSupport M).card = k := by
  rw [edgeSupport, Finset.card_filter]
  have hsum : (∑ p ∈ upperPairs l, if M.val p.1 p.2 = 1 then 1 else 0) = M.upperSum :=
    (Finset.sum_congr rfl fun p _ ↦ by
      have := val_le_one_of_mem_matchingAdjMatrices hM p.1 p.2; split_ifs <;> omega).trans
      (sum_upperPairs_val_eq_upperSum M)
  have hdeg := (mem_matchingAdjMatrices.mp hM).1; rw [M.deg_eq_two_mul_upperSum] at hdeg; omega

theorem vertexSupport_card {l k : ℕ} {M : AdjacencyMatrix l} (hM : M ∈ matchingAdjMatrices l k) :
    (vertexSupport M).card = 2 * k := by
  rw [vertexSupport, Finset.card_filter]; obtain ⟨hdeg, hrow⟩ := mem_matchingAdjMatrices.mp hM
  rw [← hdeg, M.deg_eq_sum_rowSum]
  exact Finset.sum_congr rfl fun r _ ↦ by have := hrow r; split_ifs <;> omega

private lemma ofUpper_erase_add_unit {m : ℕ} {M : AdjacencyMatrix m} {p : Fin m × Fin m}
    (hp : p ∈ upperPairs m) (hv : M.val p.1 p.2 = 1) :
    AdjacencyMatrix.ofUpper (fun q ↦ if q = p then 0 else M.val q.1 q.2) +
      AdjacencyMatrix.unit p.1 p.2 = M := adjacencyMatrix_ext_upper fun q hq ↦ by
  rw [AdjacencyMatrix.val_add, Matrix.add_apply, unit_upper_val hp hq,
    AdjacencyMatrix.ofUpper_val_of_lt _ (mem_upperPairs.mp hq)]
  by_cases hqp : q = p <;> simp [hqp, hv]

private lemma two_mul_card_offDiag_lt {l : ℕ} (Z : Finset (Fin l)) :
    2 * (Z.offDiag.filter fun p ↦ p.1 < p.2).card = Z.card * (Z.card - 1) := by
  let U := Z.offDiag.filter fun p ↦ p.1 < p.2; let L := Z.offDiag.filter fun p ↦ p.2 < p.1
  have hUL : U.card = L.card := Finset.card_nbij' Prod.swap Prod.swap
    (fun _ _ ↦ by simp_all [U, L, Ne.symm]) (fun _ _ ↦ by simp_all [U, L, Ne.symm])
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have hunion : U ∪ L = Z.offDiag := Finset.ext fun p ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, U, L]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun ⟨h1, h2, hne⟩ ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ .inl ⟨⟨h1, h2, hne⟩, h⟩)
        (fun h ↦ .inr ⟨⟨h1, h2, hne⟩, h⟩)⟩
  rw [two_mul, show U.card + U.card = U.card + L.card by rw [hUL], ← Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h2).2), hunion, Finset.offDiag_card, ← Nat.mul_sub_one]

/-- Double-counting formula for the number of `k`-edge matchings on `l` vertices:
`|matchingAdjMatrices l k| * (2^k * k! * (l - 2k)!) = l!`. -/
theorem card_matchingAdjMatrices_mul {l k : ℕ} (h : 2 * k ≤ l) :
    (matchingAdjMatrices l k).card * (2 ^ k * k.factorial * (l - 2 * k).factorial) =
      l.factorial := by
  induction k with
  | zero =>
    rw [show matchingAdjMatrices l 0 = {0} from Finset.ext fun M ↦ by
      simp only [Finset.mem_singleton, mem_matchingAdjMatrices]
      refine ⟨fun ⟨hdeg, _⟩ ↦ adjacencyMatrix_ext_upper fun p hp ↦ ?_, by rintro rfl; simp⟩
      rw [M.deg_eq_two_mul_upperSum, ← sum_upperPairs_val_eq_upperSum M] at hdeg
      exact Finset.sum_eq_zero_iff.mp (by omega : ∑ p ∈ upperPairs l, M.val p.1 p.2 = 0) p hp]
    simp
  | succ k ih =>
    have ih' := ih (by omega)
    let S₁ := (matchingAdjMatrices l (k + 1)).sigma edgeSupport
    let S₂ := (matchingAdjMatrices l k).sigma fun N ↦
      (upperPairs l).filter fun p ↦ N.rowSum p.1 = 0 ∧ N.rowSum p.2 = 0
    have hS₁ : S₁.card = (matchingAdjMatrices l (k + 1)).card * (k + 1) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun _ ↦ edgeSupport_card]; simp
    have hS₂ : 2 * S₂.card =
        (matchingAdjMatrices l k).card * ((l - 2 * k) * (l - 2 * k - 1)) := by
      rw [Finset.card_sigma, Finset.mul_sum, Finset.sum_congr rfl fun N hN ↦ ?_,
        Finset.sum_const, smul_eq_mul]
      have hZ r : r ∈ Finset.univ \ vertexSupport N ↔ N.rowSum r = 0 := by
        have := (mem_matchingAdjMatrices.mp hN).2 r; simp [vertexSupport]; omega
      rw [show ((upperPairs l).filter fun p ↦ N.rowSum p.1 = 0 ∧ N.rowSum p.2 = 0) =
          (Finset.univ \ vertexSupport N).offDiag.filter fun p ↦ p.1 < p.2 by
        ext p; simp only [Finset.mem_filter, mem_upperPairs, Finset.mem_offDiag, hZ]
        exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨b, c, ne_of_lt a⟩, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a.1, a.2.1⟩⟩,
        two_mul_card_offDiag_lt, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, vertexSupport_card hN]
    have hbij : S₁.card = S₂.card := by
      let eraseM (M : AdjacencyMatrix l) (p : Fin l × Fin l) : AdjacencyMatrix l :=
        AdjacencyMatrix.ofUpper (fun q ↦ if q = p then 0 else M.val q.1 q.2)
      refine Finset.card_nbij' (fun x ↦ ⟨eraseM x.1 x.2, x.2⟩)
        (fun y ↦ ⟨y.1 + AdjacencyMatrix.unit y.2.1 y.2.2, y.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨M, p⟩ hx; simp only [Finset.mem_coe, Finset.mem_sigma, mem_matchingAdjMatrices,
          edgeSupport, Finset.mem_filter, S₁] at hx
        obtain ⟨⟨_, hrow⟩, hp, hval⟩ := hx; have hNM := ofUpper_erase_add_unit hp hval
        have hN_row r : (eraseM M p).rowSum r + (if r = p.1 ∨ r = p.2 then 1 else 0) =
            M.rowSum r := by
          rw [← rowSum_unit_of_lt (mem_upperPairs.mp hp), ← AdjacencyMatrix.rowSum_add, hNM]
        simp only [Finset.mem_coe, Finset.mem_sigma, mem_matchingAdjMatrices, Finset.mem_filter,
          S₂]
        refine ⟨⟨by have := deg_unit_of_lt (mem_upperPairs.mp hp)
                    have := AdjacencyMatrix.deg_add (eraseM M p) (AdjacencyMatrix.unit p.1 p.2)
                    rw [hNM] at this; omega,
          fun r ↦ by have := hN_row r; have := hrow r; split_ifs at * <;> omega⟩, hp,
          by have := hN_row p.1; have := hrow p.1; simp at *; omega,
          by have := hN_row p.2; have := hrow p.2; simp at *; omega⟩
      · rintro ⟨N, p⟩ hy; simp only [Finset.mem_coe, Finset.mem_sigma, mem_matchingAdjMatrices,
          Finset.mem_filter, S₂] at hy; obtain ⟨⟨hdeg, hrow⟩, hp, hr1, hr2⟩ := hy
        have hNp : N.val p.1 p.2 = 0 := by have := val_le_rowSum N p.1 p.2; omega
        simp only [Finset.mem_coe, Finset.mem_sigma, mem_matchingAdjMatrices, edgeSupport,
          Finset.mem_filter, S₁]
        refine ⟨⟨by rw [AdjacencyMatrix.deg_add, hdeg, deg_unit_of_lt (mem_upperPairs.mp hp)]
                    omega,
          fun r ↦ by rw [AdjacencyMatrix.rowSum_add, rowSum_unit_of_lt (mem_upperPairs.mp hp)]
                     by_cases h1 : r = p.1 <;> by_cases h2 : r = p.2 <;> simp_all [hrow r]⟩, hp,
          by rw [AdjacencyMatrix.val_add, Matrix.add_apply, unit_upper_val hp hp, hNp]; simp⟩
      · rintro ⟨M, p⟩ hx; simp only [Finset.mem_coe, Finset.mem_sigma, edgeSupport,
          Finset.mem_filter, S₁] at hx
        exact Sigma.ext (ofUpper_erase_add_unit hx.2.1 hx.2.2) (heq_of_eq rfl)
      · rintro ⟨N, p⟩ hy
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, S₂] at hy
        have hNp : N.val p.1 p.2 = 0 := by have := val_le_rowSum N p.1 p.2; omega
        refine Sigma.ext (adjacencyMatrix_ext_upper fun q hq ↦ ?_) (heq_of_eq rfl)
        change (eraseM (N + AdjacencyMatrix.unit p.1 p.2) p).val q.1 q.2 = N.val q.1 q.2
        rw [AdjacencyMatrix.ofUpper_val_of_lt _ (mem_upperPairs.mp hq), AdjacencyMatrix.val_add,
          Matrix.add_apply, unit_upper_val hy.2.1 hq]; by_cases hqp : q = p <;> simp [hqp, hNp]
    have hfac : (l - 2 * k) * (l - 2 * k - 1) * (l - 2 * (k + 1)).factorial =
        (l - 2 * k).factorial := by
      have h1 : l - 2 * k = (l - 2 * k - 1) + 1 := by omega
      have h2 : l - 2 * k - 1 = l - 2 * (k + 1) + 1 := by omega
      rw [mul_assoc]; conv_rhs => rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2]
    rw [show (matchingAdjMatrices l (k + 1)).card *
          (2 ^ (k + 1) * (k + 1).factorial * (l - 2 * (k + 1)).factorial) =
        (2 * ((matchingAdjMatrices l (k + 1)).card * (k + 1))) *
          (2 ^ k * k.factorial * (l - 2 * (k + 1)).factorial) by
      rw [pow_succ, Nat.factorial_succ]; ring, ← hS₁, hbij,
      show (2 * S₂.card) * (2 ^ k * k.factorial * (l - 2 * (k + 1)).factorial) =
        (matchingAdjMatrices l k).card * (2 ^ k * k.factorial *
          ((l - 2 * k) * (l - 2 * k - 1) * (l - 2 * (k + 1)).factorial)) by rw [hS₂]; ring,
      hfac, ih']

/-- The vertex support `I` of a matching matrix `M` is the union of its edges `P_I`. -/
theorem vertexSupport_eq_biUnion_edgeSupport {l k : ℕ} {M : AdjacencyMatrix l}
    (hM : M ∈ matchingAdjMatrices l k) :
    vertexSupport M = (edgeSupport M).biUnion fun p ↦ ({p.1, p.2} : Finset (Fin l)) := by
  ext r; simp only [vertexSupport, edgeSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hr ↦ ?_, fun ⟨p, ⟨hp, _⟩, hrp⟩ ↦ ?_⟩
  · have hsum := M.rowSum_eq_sum_upper r; rw [hr] at hsum; by_contra hnone; push Not at hnone
    have hz (π : Fin l × Fin l → Fin l) (hπ : ∀ p ∈ upperPairs l, M.val p.1 p.2 = 1 → π p ≠ r) :
        (∑ p ∈ upperPairs l, if π p = r then M.val p.1 p.2 else 0) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        split_ifs with hpr
        · have := val_le_one_of_mem_matchingAdjMatrices hM p.1 p.2
          have : M.val p.1 p.2 ≠ 1 := fun h1 ↦ hπ p hp h1 hpr; omega
        · rfl
    have := hz Prod.fst fun p hp h1 heq ↦ (hnone p ⟨hp, h1⟩).1 heq.symm
    have := hz Prod.snd fun p hp h1 heq ↦ (hnone p ⟨hp, h1⟩).2 heq.symm; omega
  · have hrow := (mem_matchingAdjMatrices.mp hM).2 r
    have hs (π : Fin l × Fin l → Fin l) (hπ : π p = r) :
        1 ≤ ∑ q ∈ upperPairs l, if π q = r then M.val q.1 q.2 else 0 := by
      have hle := Finset.single_le_sum (f := fun q : Fin l × Fin l ↦
        if π q = r then M.val q.1 q.2 else 0) (fun _ _ ↦ Nat.zero_le _) hp
      rw [hπ] at hle; simp only [ite_true] at hle; omega
    have hge : 1 ≤ M.rowSum r := by
      rw [M.rowSum_eq_sum_upper]
      rcases hrp with rfl | rfl <;> [have := hs Prod.fst rfl; have := hs Prod.snd rfl] <;> omega
    omega

/-- Distinct edges in `edgeSupport M` are pairwise disjoint, partitioning `vertexSupport M`. -/
theorem disjoint_edgeSupport_of_ne {l k : ℕ} {M : AdjacencyMatrix l}
    (hM : M ∈ matchingAdjMatrices l k) {p q : Fin l × Fin l} (hp : p ∈ edgeSupport M)
    (hq : q ∈ edgeSupport M) (hpq : p ≠ q) :
    Disjoint ({p.1, p.2} : Finset (Fin l)) {q.1, q.2} := by
  rw [Finset.disjoint_left]; intro r hrp hrq
  simp only [edgeSupport, Finset.mem_filter] at hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrp hrq
  have hsum : ∑ e ∈ ({p, q} : Finset (Fin l × Fin l)),
      ((if e.1 = r then M.val e.1 e.2 else 0) + (if e.2 = r then M.val e.1 e.2 else 0)) ≤
      M.rowSum r := by
    rw [M.rowSum_eq_sum_upper, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
    rcases Finset.mem_insert.mp he with rfl | hqm
    · exact hp.1
    · exact (Finset.mem_singleton.mp hqm) ▸ hq.1
  have hf (e : Fin l × Fin l) (he : e ∈ upperPairs l ∧ M.val e.1 e.2 = 1)
      (hr : r = e.1 ∨ r = e.2) :
      (if e.1 = r then M.val e.1 e.2 else 0) + (if e.2 = r then M.val e.1 e.2 else 0) = 1 := by
    have hlt := ne_of_lt (mem_upperPairs.mp he.1)
    rcases hr with rfl | rfl <;> simp [he.2, hlt, hlt.symm]
  rw [Finset.sum_pair hpq, hf p hp hrp, hf q hq hrq] at hsum
  have hrow := (mem_matchingAdjMatrices.mp hM).2 r; omega

section WickSection

variable {d : ℕ} {𝒜 : Type*} [CommRing 𝒜] [Algebra ℝ 𝒜]

/-- Definition 4.1 (Eq. 4.5): the `l`-th Wick power `:x_i^l:_K` as the `l`-fold star power of
the coordinate function `x_i` in `FormalStarSeries (starCoeffs K)`. -/
noncomputable def wickPow (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l : ℕ) :
    FormalStarSeries (starCoeffs K) :=
  (FormalStarSeries.constLinear (starCoeffs K) (ofSmoothFun (coordFun i))) ^ l

theorem wickPow_def (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l : ℕ) : wickPow K i l =
    (FormalStarSeries.constLinear (starCoeffs K) (ofSmoothFun (coordFun i))) ^ l := by rfl

private lemma derivSmooth_iterate_idSmooth1_add2 : ∀ m : ℕ, derivSmooth^[m + 2] idSmooth1 = 0
  | 0 => by simp [Function.iterate_succ_apply', derivSmooth_idSmooth1, derivSmooth_one]
  | m + 1 => by rw [Function.iterate_succ_apply', derivSmooth_iterate_idSmooth1_add2 m, map_zero]

private lemma derivSmooth_iterate_idSmooth1 :
    ∀ a : ℕ, derivSmooth^[a] idSmooth1 = if a = 0 then idSmooth1 else if a = 1 then 1 else 0
  | 0 => by simp | 1 => by simp | a + 2 => by simp [derivSmooth_iterate_idSmooth1_add2 a]

private lemma adjMatricesOfDeg_filter_matching (l k : ℕ) :
    (adjMatricesOfDeg l k).filter (· ∈ matchingAdjMatrices l k) = matchingAdjMatrices l k :=
  Finset.ext fun _ ↦ by
    simp only [Finset.mem_filter, mem_matchingAdjMatrices, mem_adjMatricesOfDeg]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

private lemma prod_coordEmbed_deriv_idSmooth1 {l k : ℕ} (coord : Fin l → Fin d)
    {M : AdjacencyMatrix l} (hM : M ∈ adjMatricesOfDeg l k) :
    (∏ r : Fin l, ofSmoothFun (𝒜 := 𝒜)
        (coordEmbed (coord r) (derivSmooth^[M.rowSum r] idSmooth1))) =
      if M ∈ matchingAdjMatrices l k then
        ∏ r ∈ Finset.univ \ vertexSupport M, ofSmoothFun (𝒜 := 𝒜) (coordFun (coord r))
      else 0 := by
  split_ifs with hmatch
  · rw [← Finset.prod_sdiff (Finset.subset_univ (vertexSupport M)),
      show (∏ r ∈ vertexSupport M, ofSmoothFun (𝒜 := 𝒜)
        (coordEmbed (coord r) (derivSmooth^[M.rowSum r] idSmooth1))) = 1 from
        Finset.prod_eq_one fun r hr ↦ by
          rw [derivSmooth_iterate_idSmooth1]; simp [mem_vertexSupport.mp hr]; rfl, mul_one]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have := (mem_matchingAdjMatrices.mp hmatch).2 r
    have hne1 : M.rowSum r ≠ 1 := by simpa [vertexSupport] using hr
    rw [derivSmooth_iterate_idSmooth1]; simp [show M.rowSum r = 0 by omega]
  · simp only [matchingAdjMatrices, Finset.mem_filter, hM, true_and] at hmatch
    push Not at hmatch; obtain ⟨r₀, hr₀⟩ := hmatch
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rw [derivSmooth_iterate_idSmooth1]
    simp [show M.rowSum r₀ ≠ 0 by omega, show M.rowSum r₀ ≠ 1 by omega]

private lemma card_matching_smul_inv {l k : ℕ} (hk : 2 * k ≤ l) (x : SmoothFunAlg d 𝒜) :
    algebraMap ℝ 𝒜 ((k.factorial : ℝ)⁻¹) •
      (((matchingAdjMatrices l k).card : 𝒜) • (k.factorial : 𝒜) • x) =
      algebraMap ℝ 𝒜 ((l.factorial : ℝ) /
        ((2 ^ k * k.factorial * (l - 2 * k).factorial : ℕ) : ℝ)) • x := by
  have hmul : ((matchingAdjMatrices l k).card : ℝ) *
      ((2 ^ k * k.factorial * (l - 2 * k).factorial : ℕ) : ℝ) = (l.factorial : ℝ) := by
    exact_mod_cast card_matchingAdjMatrices_mul hk
  rw [smul_smul, smul_smul, ← map_natCast (algebraMap ℝ 𝒜), ← map_natCast (algebraMap ℝ 𝒜),
    ← map_mul, ← map_mul, mul_comm ((k.factorial : ℝ)⁻¹), mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one, eq_div_of_mul_eq (by positivity) hmul]

/-- Corollary 4.1 (Eq. 4.4): explicit `ℏ^k` coefficient of the Wick power `:x_i^l:_K`. -/
theorem wickPow_coeff (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l k : ℕ) :
    (wickPow K i l).coeff k = if 2 * k ≤ l then
      algebraMap ℝ 𝒜 ((l.factorial : ℝ) /
        ((2 ^ k * k.factorial * (l - 2 * k).factorial : ℕ) : ℝ)) •
        (K i i ^ k • ofSmoothFun (coordFun i ^ (l - 2 * k))) else 0 := by
  conv_lhs => rw [wickPow_def, ← coordEmbed_idSmooth1 i, coordStarProd_replicate_coeff]
  have hfilt M (hM : M ∈ adjMatricesOfDeg l k) : (M.multinomialCoeff : 𝒜) • ∏ r : Fin l,
        ofSmoothFun (𝒜 := 𝒜) (coordEmbed i (derivSmooth^[M.rowSum r] idSmooth1)) =
      if M ∈ matchingAdjMatrices l k then
        (k.factorial : 𝒜) • ofSmoothFun (coordFun i ^ (l - 2 * k)) else 0 := by
    rw [prod_coordEmbed_deriv_idSmooth1 (fun _ ↦ i) hM]; split_ifs with hmatch
    · rw [multinomialCoeff_of_mem_matchingAdjMatrices hmatch, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        vertexSupport_card hmatch, ← map_pow]
    · exact smul_zero _
  rw [Finset.sum_congr rfl hfilt, ← Finset.sum_filter, adjMatricesOfDeg_filter_matching,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul 𝒜, smul_comm (K i i ^ k) (_ : 𝒜),
    smul_comm (K i i ^ k) (k.factorial : 𝒜)]
  split_ifs with hk
  · exact card_matching_smul_inv hk _
  · simp [matchingAdjMatrices_eq_empty_of_lt (Nat.lt_of_not_ge hk)]

/-- Remark 4.1 (`main.tex`, lines 1467–1470): relation between the `ℏ^k` coefficient of the Wick
power `:x_i^l:_K` and the `(l - 2k)`-th coefficient of the probabilists' Hermite polynomial
`He_l`. -/
theorem wickPow_coeff_eq_hermite (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l k : ℕ)
    (hk : 2 * k ≤ l) :
    (wickPow K i l).coeff k =
      algebraMap ℝ 𝒜 ((-1 : ℝ) ^ k * ((Polynomial.hermite l).coeff (l - 2 * k) : ℝ)) •
        (K i i ^ k • ofSmoothFun (coordFun i ^ (l - 2 * k))) := by
  rw [wickPow_coeff, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]; congr 2
  have hherm := Polynomial.coeff_hermite_explicit k (l - 2 * k)
  rw [show 2 * k + (l - 2 * k) = l by omega] at hherm
  have h2k : (2 * k).factorial = 2 ^ k * k.factorial * (2 * k - 1).doubleFactorial := by
    cases k with | zero => simp | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hch := Nat.choose_mul_factorial_mul_factorial (show l - 2 * k ≤ l by omega)
  rw [show l - (l - 2 * k) = 2 * k by omega, h2k] at hch
  have hchR : (l.choose (l - 2 * k) : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) *
      ((2 ^ k * k.factorial * (l - 2 * k).factorial : ℕ) : ℝ) = (l.factorial : ℝ) := by
    exact_mod_cast (show l.choose (l - 2 * k) * (2 * k - 1).doubleFactorial *
      (2 ^ k * k.factorial * (l - 2 * k).factorial) = l.factorial by rw [← hch]; ring)
  have hdiv : (l.factorial : ℝ) / ((2 ^ k * k.factorial * (l - 2 * k).factorial : ℕ) : ℝ) =
      ((2 * k - 1).doubleFactorial : ℝ) * (l.choose (l - 2 * k) : ℝ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (by positivity))).mpr (by linarith)
  have hhermR : ((Polynomial.hermite l).coeff (l - 2 * k) : ℝ) =
      (-1 : ℝ) ^ k * ((2 * k - 1).doubleFactorial : ℝ) * (l.choose (l - 2 * k) : ℝ) := by
    exact_mod_cast hherm
  rw [hdiv, hhermR, ← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num

/-- Explicit matching-sum formula for the `ℏ^k` coefficient of the coordinatewise star product
`x₁ ★_K ⋯ ★_K x_l`: it sums over `k`-edge matchings `M ∈ matchingAdjMatrices l k` of
`(∏ p ∈ edgeSupport M, K p.1 p.2) • ∏ r ∉ vertexSupport M, x_r`. -/
theorem coordStarProd_idSmooth1_coeff {l : ℕ} (K : Matrix (Fin l) (Fin l) 𝒜) (k : ℕ) :
    (coordStarProd K (fun _ : Fin l ↦ idSmooth1)).coeff k =
      ∑ M ∈ matchingAdjMatrices l k, (∏ p ∈ edgeSupport M, K p.1 p.2) •
        ∏ r ∈ Finset.univ \ vertexSupport M, ofSmoothFun (𝒜 := 𝒜) (coordFun r) := by
  rw [FormalStarSeries.coeff_def, ← seriesCoeff_eq_coeff, coordStarProd_coeff]
  have hfilt M (hM : M ∈ adjMatricesOfDeg l k) :
      (M.multinomialCoeff : 𝒜) • ((∏ p ∈ upperPairs l, K p.1 p.2 ^ M.val p.1 p.2) •
        ∏ r : Fin l, ofSmoothFun (𝒜 := 𝒜) (coordEmbed r (derivSmooth^[M.rowSum r] idSmooth1))) =
      if M ∈ matchingAdjMatrices l k then (k.factorial : 𝒜) • ((∏ p ∈ edgeSupport M, K p.1 p.2) •
        ∏ r ∈ Finset.univ \ vertexSupport M, ofSmoothFun (𝒜 := 𝒜) (coordFun r)) else 0 := by
    have hp := prod_coordEmbed_deriv_idSmooth1 (𝒜 := 𝒜) id hM; dsimp only [id_eq] at hp; rw [hp]
    split_ifs with hmatch
    · rw [multinomialCoeff_of_mem_matchingAdjMatrices hmatch]; congr 2
      rw [edgeSupport, Finset.prod_filter]; refine Finset.prod_congr rfl fun p _ ↦ ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (val_le_one_of_mem_matchingAdjMatrices hmatch p.1 p.2) with h | h <;> simp [h]
    · simp only [smul_zero]
  rw [Finset.sum_congr rfl hfilt, ← Finset.sum_filter, adjMatricesOfDeg_filter_matching,
    Finset.smul_sum]; exact Finset.sum_congr rfl fun M _ ↦ by
    rw [smul_smul, ← map_natCast (algebraMap ℝ 𝒜), ← map_mul, inv_mul_cancel₀ (by positivity),
      map_one, one_smul]

/-! ### Generalized Wick Theorem and Inversion Formulas (Theorem 4.1, Remark 4.2) -/

/-- Theorem 4.1 (Wick theorem, series form): comparing coordinatewise star products for
propagators `K` and `K'` via `exp(ℏ ∑_{i < j} (K_{ij} - K'_{ij}) ∂_i ∂_j)`. -/
theorem wick_theorem (K K' : Matrix (Fin d) (Fin d) 𝒜) (f : Fin d → SmoothFun1) :
    (coordStarProd K f).toPowerSeries =
      formalExpSeries (diagBivectorOp (K - K')) (coordStarProd K' f).toPowerSeries := by
  rw [coordStarProd_eq_formalExp, coordStarProd_eq_formalExp,
    formalExpSeries_formalExp (commute_diagBivectorOp _ _), diagBivectorOp_sub, sub_add_cancel]

/-- Theorem 4.1 (Eq. 4.6): explicit `ℏ^n` coefficient comparing `f₁ ★_K ⋯ ★_K f_d` with
`★_{K'}` via adjacency matrices weighted by `(K_{ij} - K'_{ij})^{m_{ij}}`. -/
theorem wick_theorem_coeff (K K' : Matrix (Fin d) (Fin d) 𝒜) (f : Fin d → SmoothFun1) (n : ℕ) :
    seriesCoeff n (coordStarProd K f).toPowerSeries =
      ∑ p ∈ Finset.antidiagonal n, algebraMap ℝ 𝒜 ((p.1.factorial : ℝ)⁻¹) •
        ∑ M ∈ adjMatricesOfDeg d p.1, (M.multinomialCoeff : 𝒜) •
          ((∏ q ∈ upperPairs d, (K q.1 q.2 - K' q.1 q.2) ^ M.val q.1 q.2) •
            seriesCoeff p.2
              (coordStarProd K' (fun i ↦ derivSmooth^[M.rowSum i] (f i))).toPowerSeries) := by
  rw [congrArg (seriesCoeff n) (wick_theorem K K' f), seriesCoeff_formalExpSeries]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
  rw [coordStarProd_eq_formalExp, seriesCoeff_formalExp, map_smul, ← mul_apply_eq_comp,
    (((commute_diagBivectorOp (K - K') K').pow_left p.1).pow_right p.2).eq, mul_apply_eq_comp,
    diagBivectorOp_pow_prod, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun M _ ↦ ?_
  simp only [Matrix.sub_apply]
  rw [map_smul, map_smul, smul_comm (algebraMap ℝ 𝒜 _) (M.multinomialCoeff : 𝒜),
    smul_comm (algebraMap ℝ 𝒜 _) (∏ q ∈ upperPairs d, _),
    ← seriesCoeff_formalExp (diagBivectorOp K') _ p.2, ← coordStarProd_eq_formalExp]

/-- Remark 4.2 (first item): setting `K' = 0` in Theorem 4.1 recovers Proposition 4.1. -/
theorem wick_theorem_coeff_zero_right (K : Matrix (Fin d) (Fin d) 𝒜) (f : Fin d → SmoothFun1)
    (n : ℕ) :
    seriesCoeff n (coordStarProd K f).toPowerSeries =
      algebraMap ℝ 𝒜 ((n.factorial : ℝ)⁻¹) •
        ∑ M ∈ adjMatricesOfDeg d n, (M.multinomialCoeff : 𝒜) •
          ((∏ p ∈ upperPairs d, K p.1 p.2 ^ M.val p.1 p.2) •
            ∏ i : Fin d,
              ofSmoothFun (𝒜 := 𝒜) (coordEmbed i (derivSmooth^[M.rowSum i] (f i)))) := by
  have hz g r : seriesCoeff r (coordStarProd (0 : Matrix (Fin d) (Fin d) 𝒜) g).toPowerSeries =
      if r = 0 then ∏ i : Fin d, ofSmoothFun (𝒜 := 𝒜) (coordEmbed i (g i)) else 0 := by
    rw [coordStarProd_eq_formalExp, diagBivectorOp_zero, formalExp_zero, seriesCoeff_mk]
  rw [wick_theorem_coeff K 0 f n, Finset.sum_eq_single (n, 0)]
  · simp [hz]
  · rintro ⟨u, _ | v⟩ hm hne <;> [exact (hne (Prod.ext (by simp_all) rfl)).elim; simp [hz]]
  · exact fun hm ↦ (hm (Finset.mem_antidiagonal.mpr (add_zero n))).elim

/-- Remark 4.2 (second item, general form): setting `K = 0` expresses the pointwise product
`f₁(x₁) ⋯ f_d(x_d)` in terms of `★_{K'}` products of derivatives. -/
theorem wick_theorem_zero_left (K' : Matrix (Fin d) (Fin d) 𝒜) (f : Fin d → SmoothFun1) (n : ℕ) :
    (if n = 0 then ∏ i : Fin d, ofSmoothFun (𝒜 := 𝒜) (coordEmbed i (f i)) else 0) =
      ∑ p ∈ Finset.antidiagonal n,
        algebraMap ℝ 𝒜 ((-1 : ℝ) ^ p.1 * (p.1.factorial : ℝ)⁻¹) •
          ∑ M ∈ adjMatricesOfDeg d p.1, (M.multinomialCoeff : 𝒜) •
            ((∏ q ∈ upperPairs d, K' q.1 q.2 ^ M.val q.1 q.2) •
              seriesCoeff p.2
                (coordStarProd K' (fun i ↦ derivSmooth^[M.rowSum i] (f i))).toPowerSeries) := by
  have h := wick_theorem_coeff 0 K' f n
  rw [coordStarProd_eq_formalExp, diagBivectorOp_zero, formalExp_zero, seriesCoeff_mk] at h
  rw [h]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  symm; rw [mul_comm ((-1 : ℝ) ^ p.1), map_mul, ← smul_smul, Finset.smul_sum]
  refine congrArg _ <| Finset.sum_congr rfl fun M hM ↦ ?_
  rw [smul_comm (algebraMap ℝ 𝒜 ((-1 : ℝ) ^ p.1)) (M.multinomialCoeff : 𝒜)]
  congr 1; rw [smul_smul]; refine congrArg (· • _) ?_
  have hdeg := mem_adjMatricesOfDeg.mp hM; rw [M.deg_eq_two_mul_upperSum] at hdeg
  have hneg q : q ∈ upperPairs d → ((0 : Matrix (Fin d) (Fin d) 𝒜) q.1 q.2 - K' q.1 q.2) ^
      M.val q.1 q.2 = (-1 : 𝒜) ^ M.val q.1 q.2 * K' q.1 q.2 ^ M.val q.1 q.2 := fun _ ↦ by
    rw [Matrix.zero_apply, zero_sub, neg_eq_neg_one_mul, mul_pow]
  rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_upperPairs_val_eq_upperSum M, show M.upperSum = p.1 by omega]; simp [map_pow]

omit [Algebra ℝ 𝒜] in
private lemma list_prod_ofFn_pow {R : Type*} [Monoid R] (a : R) :
    ∀ {m : ℕ} (f : Fin m → ℕ), (List.ofFn fun j ↦ a ^ f j).prod = a ^ ∑ j, f j
  | 0, _ => by simp
  | m + 1, f => by
    rw [List.ofFn_succ', List.prod_concat, list_prod_ofFn_pow, ← pow_add, ← Fin.sum_univ_castSucc]

/-- Remark 4.2 (Eq. 4.4 inversion): expresses the ordinary monomial `x_i^l` as a formal series
linear combination of Wick powers `(-ℏ)^k K_{ii}^k :x_i^{l-2k}:_K`. -/
theorem wickPow_inversion (K : Matrix (Fin d) (Fin d) 𝒜) (i : Fin d) (l n : ℕ) :
    (if n = 0 then ofSmoothFun (𝒜 := 𝒜) (coordFun i ^ l) else 0) =
      ∑ p ∈ Finset.antidiagonal n,
        if 2 * p.1 ≤ l then
          algebraMap ℝ 𝒜 ((-1 : ℝ) ^ p.1 * (l.factorial : ℝ) /
              ((2 ^ p.1 * p.1.factorial * (l - 2 * p.1).factorial : ℕ) : ℝ)) •
            (K i i ^ p.1 • (wickPow K i (l - 2 * p.1)).coeff p.2)
        else 0 := by
  have h0 := congrArg (diagAlgHom (𝒜 := 𝒜) i l)
    (wick_theorem_zero_left (constPropMatrix (K i i) l) (fun _ : Fin l ↦ idSmooth1) n)
  rw [show diagAlgHom (𝒜 := 𝒜) i l (if n = 0 then ∏ r : Fin l, ofSmoothFun (𝒜 := 𝒜)
        (coordEmbed r idSmooth1) else 0) = if n = 0 then ofSmoothFun (𝒜 := 𝒜)
        (coordFun i ^ l) else 0 from by split_ifs <;> [rw [map_prod, Finset.prod_congr rfl
      fun r _ ↦ by rw [diagAlgHom_coordEmbed, coordEmbed_idSmooth1], Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← map_pow]; exact map_zero _], map_sum] at h0
  rw [h0]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [map_smul, map_sum]
  have hterm M (hM : M ∈ adjMatricesOfDeg l p.1) : diagAlgHom (𝒜 := 𝒜) i l
      ((M.multinomialCoeff : 𝒜) • ((∏ q ∈ upperPairs l, constPropMatrix (K i i) l q.1 q.2 ^
        M.val q.1 q.2) • seriesCoeff p.2 (coordStarProd (constPropMatrix (K i i) l)
          (fun r ↦ derivSmooth^[M.rowSum r] idSmooth1)).toPowerSeries)) =
      if M ∈ matchingAdjMatrices l p.1 then
        (p.1.factorial : 𝒜) • (K i i ^ p.1 • (wickPow K i (l - 2 * p.1)).coeff p.2) else 0 := by
    split_ifs with hmatch
    · rw [multinomialCoeff_of_mem_matchingAdjMatrices hmatch, map_smul, map_smul,
        prod_upper_constProp (K i i) hM, seriesCoeff_eq_coeff, ← FormalStarSeries.coeff_def,
        ← diagStarHom_coeff K i l p.2]; congr 3
      have hfactor (r : Fin l) : diagStarHom K i l (FormalStarSeries.constLinear
            (starCoeffs (constPropMatrix (K i i) l))
            (ofSmoothFun (coordEmbed r (derivSmooth^[M.rowSum r] idSmooth1)))) =
          FormalStarSeries.constLinear (starCoeffs K) (ofSmoothFun (coordFun i)) ^
            (1 - M.rowSum r) := FormalStarSeries.ext_coeff fun _ ↦ by
        rw [diagStarHom_coeff]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
          ((mem_matchingAdjMatrices.mp hmatch).2 r) with hr | hr <;>
          rw [hr, derivSmooth_iterate_idSmooth1]
        · simp only [Nat.sub_zero, pow_one, ite_true, FormalStarSeries.coeff_constLinear]
          split_ifs <;> [rw [diagAlgHom_coordEmbed, coordEmbed_idSmooth1]; rw [map_zero]]
        · simp only [Nat.sub_self, pow_zero, Nat.one_ne_zero, ite_false, ite_true, map_one,
            FormalStarSeries.coeff_constLinear, FormalStarSeries.coeff_one]
          split_ifs <;> simp only [map_one, map_zero]
      have hcnt : ∑ r : Fin l, (1 - M.rowSum r) = l - 2 * p.1 := by
        obtain ⟨hdeg, hrow⟩ := mem_matchingAdjMatrices.mp hmatch
        have hsp : ∑ r : Fin l, (M.rowSum r + (1 - M.rowSum r)) = l := by
          rw [Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin l))) rfl fun r _ ↦
            show M.rowSum r + (1 - M.rowSum r) = 1 by have := hrow r; omega]; simp
        rw [Finset.sum_add_distrib, ← M.deg_eq_sum_rowSum, hdeg] at hsp; omega
      rw [coordStarProd_def, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, hfactor]; rw [list_prod_ofFn_pow, hcnt, wickPow_def]
    · simp only [matchingAdjMatrices, Finset.mem_filter, hM, true_and] at hmatch
      push Not at hmatch; obtain ⟨r₀, hr₀⟩ := hmatch
      rw [show coordStarProd (constPropMatrix (K i i) l)
          (fun r ↦ derivSmooth^[M.rowSum r] idSmooth1) = 0 from by
        rw [coordStarProd_def]; refine List.prod_eq_zero (List.mem_ofFn.mpr ⟨r₀, ?_⟩)
        rw [derivSmooth_iterate_idSmooth1]; simp [show M.rowSum r₀ ≠ 0 by omega,
          show M.rowSum r₀ ≠ 1 by omega], FormalStarSeries.toPowerSeries_zero,
        seriesCoeff_eq_coeff, map_zero, smul_zero, smul_zero, map_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, adjMatricesOfDeg_filter_matching,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul 𝒜]
  split_ifs with hp1
  · rw [map_mul, ← smul_smul, card_matching_smul_inv hp1, smul_smul, ← map_mul, mul_div_assoc']
  · simp [matchingAdjMatrices_eq_empty_of_lt (Nat.lt_of_not_ge hp1)]

end WickSection

/-- Remark 4.1 (`main.tex`, lines 1467–1470, specialization `𝒜 = ℝ`, `K_{ii} = -1`): evaluating
`:x_i^l:_K` at `ℏ = 1` recovers the probabilists' Hermite polynomial `He_l(x_i)`
(`TauCeti.hermiteℝ l`). -/
theorem wickPow_evalAt_eq_hermiteℝ {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (hK : K i i = -1) (l : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ Finset.range (l / 2 + 1), evalAt x ((wickPow K i l).coeff k) =
      (TauCeti.hermiteℝ l).eval (x i) := by
  have hev k (hk : k ∈ Finset.range (l / 2 + 1)) : evalAt x ((wickPow K i l).coeff k) =
      ((Polynomial.hermite l).coeff (l - 2 * k) : ℝ) * x i ^ (l - 2 * k) := by
    rw [wickPow_coeff_eq_hermite K i l k (by have := Finset.mem_range.mp hk; omega), map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, map_pow (ofSmoothFun (𝒜 := ℝ)), map_pow (evalAt x),
      evalAt_ofSmoothFun, hK]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, coordFun_apply]
    have hm1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((Polynomial.hermite l).coeff (l - 2 * k) : ℝ) * x i ^ (l - 2 * k) * hm1
  rw [Finset.sum_congr rfl hev, TauCeti.eval_hermiteℝ, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_hermite]; simp only [eq_intCast]
  rw [show ∑ j ∈ Finset.range (l + 1), ((Polynomial.hermite l).coeff j : ℝ) * x i ^ j =
      ∑ j ∈ (Finset.range (l + 1)).filter (fun j ↦ Even (l + j)),
        ((Polynomial.hermite l).coeff j : ℝ) * x i ^ j from
    (Finset.sum_filter_of_ne fun j _ h ↦ by_contra fun hodd ↦ h <| by
      simp [Polynomial.coeff_hermite_of_odd_add (Nat.not_even_iff_odd.mp hodd)]).symm]
  exact Finset.sum_nbij' (fun k ↦ l - 2 * k) (fun j ↦ (l - j) / 2)
    (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢; exact ⟨by omega,
      l - k, by omega⟩)
    (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le l j))))
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; omega) (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hj; rcases hj.2 with ⟨m, hm⟩; omega)
    fun _ _ ↦ rfl

end Papers.arxiv_1908_09666
