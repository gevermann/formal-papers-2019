module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iordanis Kerenidis, Anupam Prakash, Dániel
   Szilágyi, "Quantum algorithms for Second-Order Cone Programming and Support Vector Machines",
   arXiv:1908.06720, https://arxiv.org/abs/1908.06720, DOI:
   https://doi.org/10.22331/q-2021-04-08-427. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06720.QuantumBlockEncoding
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Amplitude Amplification, Spectral Calculus, VTAA, and QAE Infrastructure (Theorem 2)

Core quantum linear algebra primitives supporting Theorem 2 (`qlsa`, `main.tex:358-366`):

1. **Householder Reflections & Exact Amplitude Amplification**:
   Unitary reflections `reflectAcross` (`I - 2 |v⟩⟨v|`), Grover iterate `groverStep`, exact
   trigonometric evolution `groverStep_pow_apply`, and 1-ancilla exact amplitude amplification
   `exists_exact_amp_amp` (`O(1 / a)` rounds).
2. **Well-Conditioned Symmetric Matrices & Spectral Functional Calculus**:
   `IsWellConditionedSymm A κ` (eigenvalues in `[-1, -1/κ] ∪ [1/κ, 1]`), Parseval norm identity
   for `cfc f A`, `A⁻¹ = cfc (·⁻¹) A`, spectral bounds `1 ≤ ‖A⁻¹ b‖ ≤ κ` and
   `1 / κ ≤ ‖A b‖ ≤ 1`, and the automatic condition bound `1 ≤ κ * ζ`.
3. **Dyadic Spectral-Band VTAA & QAE Phase Grid**:
   Exact stopping-time RMS bound `vtaa_rms_div_sqrt_succ_le`, discrete QAE phase-grid error bound
   `qaePhaseEst_sin_error`, and exact `Cslib.Quantum.measureProb` evaluation on block encodings.

## Main definitions

* `reflectAcross`, `groverStep`, `ancillaZeroEmbed`: reflections and amplitude amplification.
* `IsWellConditionedSymm`, `normalizedRealState`, `padState`, `ancillaZeroSet`.
* `vtaaRmsTime`, `vtaaSuccProb`, `qaePhaseEst`.

## Main results

* `groverStep_pow_apply`, `exists_exact_amp_amp`.
* `spectral_norm_bounds`, `one_le_kappa_mul_zeta`, `norm_normalize_sub_le`.
* `vtaa_rms_div_sqrt_succ_le`, `qaePhaseEst_sin_error`.
* `blockEncoding_padState_measureProb`, `amplify_blockEncoding_output`.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped Matrix
open Cslib.Quantum

/-! ### Householder Reflections and Constructive Exact Amplitude Amplification -/

/-- Complex Householder reflection `I - 2 |v⟩⟨v|` across the hyperplane orthogonal to `v`. -/
@[expose] noncomputable def reflectAcross {ι : Type*} [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  1 - Matrix.of fun i j ↦ 2 * v.ofLp i * star (v.ofLp j)

/-- Grover / amplitude-amplification iterate `-(I - 2|ψ⟩⟨ψ|) (I - 2|G⟩⟨G|)`. -/
@[expose] noncomputable def groverStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  -(reflectAcross ψ) * reflectAcross G

theorem reflectAcross_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    reflectAcross v ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hv_sq : ∑ k : ι, star (v.ofLp k) * v.ofLp k = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at hnorm
    have hpt : ∀ k : ι, star (v.ofLp k) * v.ofLp k = ((‖v.ofLp k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hpt, ← Complex.ofReal_sum, ← hnorm, Complex.ofReal_one]
  have hstar : star (reflectAcross v) = reflectAcross v := by
    ext i j
    simp only [reflectAcross, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, star_sub, star_mul, star_star]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  rw [hstar]
  let R : Matrix ι ι ℂ := Matrix.of fun i j ↦ 2 * v.ofLp i * star (v.ofLp j)
  have hR2 : R * R = (2 : ℂ) • R := by
    ext i j
    simp only [Matrix.mul_apply, R, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k : ι, (2 * v.ofLp i * star (v.ofLp k)) * (2 * v.ofLp k * star (v.ofLp j))
        = (4 * v.ofLp i * star (v.ofLp j)) * ∑ k : ι, star (v.ofLp k) * v.ofLp k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 2 * (2 * v.ofLp i * star (v.ofLp j)) := by rw [hv_sq]; ring
  change (1 - R) * (1 - R) = 1
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, hR2]
  ext i j
  simp [R]; ring

theorem groverStep_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G ψ : EuclideanSpace ℂ ι} (hG : ‖G‖ = 1) (hψ : ‖ψ‖ = 1) :
    groverStep G ψ ∈ Matrix.unitaryGroup ι ℂ := by
  have h1 : reflectAcross G ∈ Matrix.unitaryGroup ι ℂ := reflectAcross_mem_unitaryGroup hG
  have h2 : -(reflectAcross ψ) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hψU := (Matrix.mem_unitaryGroup_iff).mp (reflectAcross_mem_unitaryGroup hψ)
    simpa [star_neg] using hψU
  exact Submonoid.mul_mem _ h2 h1

private theorem toEuclideanCLM_reflectAcross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (reflectAcross v) w =
      w - (2 * inner ℂ v w) • v := by
  ext i
  change ((reflectAcross v).mulVec w.ofLp) i = w.ofLp i - (2 * inner ℂ v w) * v.ofLp i
  rw [Matrix.mulVec, dotProduct]
  have hinner : inner ℂ v w = ∑ j : ι, star (v.ofLp j) * w.ofLp j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [RCLike.inner_apply, mul_comm]; rfl
  simp only [reflectAcross, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]
  have h1 : ∑ j : ι, (if i = j then (1 : ℂ) else 0) * w.ofLp j = w.ofLp i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h2 : ∑ j : ι, 2 * v.ofLp i * star (v.ofLp j) * w.ofLp j =
      (2 * inner ℂ v w) * v.ofLp i := by
    rw [hinner, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]

private theorem groverStep_apply_comb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G B : EuclideanSpace ℂ ι} (hG : ‖G‖ = 1) (hB : ‖B‖ = 1) (horth : inner ℂ G B = 0)
    (θ φ : ℝ) :
    let ψ : EuclideanSpace ℂ ι := (Real.sin θ : ℂ) • G + (Real.cos θ : ℂ) • B
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (groverStep G ψ)
        ((Real.sin φ : ℂ) • G + (Real.cos φ : ℂ) • B) =
      (Real.sin (φ + 2 * θ) : ℂ) • G + (Real.cos (φ + 2 * θ) : ℂ) • B := by
  intro ψ
  have hGG : inner ℂ G G = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hG]; simp
  have hBB : inner ℂ B B = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hB]; simp
  have hBG : inner ℂ B G = 0 := by rw [← inner_conj_symm, horth, map_zero]
  set v : EuclideanSpace ℂ ι := (Real.sin φ : ℂ) • G + (Real.cos φ : ℂ) • B
  have hSG : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (reflectAcross G) v =
      (-(Real.sin φ : ℂ)) • G + (Real.cos φ : ℂ) • B := by
    rw [toEuclideanCLM_reflectAcross]
    have hGv : inner ℂ G v = (Real.sin φ : ℂ) := by
      simp [v, inner_add_right, inner_smul_right, horth, hG]
    rw [hGv]
    ext i; simp [v]; ring
  have hψSG : inner ℂ ψ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (reflectAcross G) v) =
      (Real.cos (θ + φ) : ℂ) := by
    rw [hSG]
    simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hGG, hBB,
      horth, hBG, mul_one, mul_zero, add_zero, zero_add, Complex.conj_ofReal]
    rw [Real.cos_add]; push_cast; ring
  have hmul : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (groverStep G ψ) v =
      -(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (reflectAcross ψ)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (reflectAcross G) v)) := by
    unfold groverStep
    ext i
    change (((-(reflectAcross ψ) * reflectAcross G).mulVec v.ofLp) i) = _
    rw [Matrix.neg_mul, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec]
    rfl
  rw [hmul, toEuclideanCLM_reflectAcross, hψSG, hSG]
  ext i
  simp only [ψ, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsin : Real.sin (φ + 2 * θ) = 2 * Real.cos (θ + φ) * Real.sin θ + Real.sin φ := by
    rw [show φ + 2 * θ = (θ + φ) + θ by ring, Real.sin_add, Real.cos_add, Real.sin_add]
    linear_combination Real.sin φ * Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos (φ + 2 * θ) = 2 * Real.cos (θ + φ) * Real.cos θ - Real.cos φ := by
    rw [show φ + 2 * θ = (θ + φ) + θ by ring, Real.cos_add, Real.cos_add, Real.sin_add]
    linear_combination (-Real.cos φ) * Real.sin_sq_add_cos_sq θ
  rw [hsin, hcos]
  push_cast
  ring

/-- Exact trigonometric evolution of `r` Grover amplitude-amplification steps. -/
theorem groverStep_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G B : EuclideanSpace ℂ ι} (hG : ‖G‖ = 1) (hB : ‖B‖ = 1) (horth : inner ℂ G B = 0)
    (θ : ℝ) (r : ℕ) :
    let ψ : EuclideanSpace ℂ ι := (Real.sin θ : ℂ) • G + (Real.cos θ : ℂ) • B
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((groverStep G ψ) ^ r) ψ =
      (Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ) : ℂ) • G +
      (Real.cos (((2 * r + 1 : ℕ) : ℝ) * θ) : ℂ) • B := by
  intro ψ
  induction r with
  | zero =>
    simp only [pow_zero, mul_zero, zero_add, Nat.cast_one, one_mul]
    ext i
    change ((1 : Matrix ι ι ℂ).mulVec ψ.ofLp) i = ψ.ofLp i
    rw [Matrix.one_mulVec]
  | succ k ih =>
    have hpow : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((groverStep G ψ) ^ (k + 1)) ψ =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (groverStep G ψ)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((groverStep G ψ) ^ k) ψ) := by
      ext i
      change (((groverStep G ψ) ^ (k + 1)).mulVec ψ.ofLp) i = _
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    rw [hpow, ih, groverStep_apply_comb hG hB horth θ (((2 * k + 1 : ℕ) : ℝ) * θ)]
    have hang : ((2 * k + 1 : ℕ) : ℝ) * θ + 2 * θ = ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ := by
      push_cast; ring
    rw [hang]

/-- Embed a state on `ι` into the `false` ancilla branch of `Bool × ι`. -/
@[expose] def ancillaZeroEmbed {ι : Type*} (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι) :=
  WithLp.toLp 2 fun p ↦ if p.1 = false then v.ofLp p.2 else 0

theorem norm_ancillaZeroEmbed {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖ancillaZeroEmbed v‖ = ‖v‖ := by
  have hsq : ‖ancillaZeroEmbed v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
      EuclideanSpace.norm_sq_eq]
    simp [ancillaZeroEmbed]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem ancillaZeroEmbed_sub {ι : Type*} (u v : EuclideanSpace ℂ ι) :
    ancillaZeroEmbed u - ancillaZeroEmbed v = ancillaZeroEmbed (u - v) := by
  ext ⟨fl, k⟩
  by_cases hfl : fl = false
  · subst hfl; simp [ancillaZeroEmbed]
  · simp [ancillaZeroEmbed, hfl]

/-- Exact amplitude amplification (`O(1 / a)` Grover iterates) with 1 ancilla qubit: given
orthonormal `G, B` and amplitude `a ∈ (0, 1]`, there exists a unitary `W` built as `r ≤ ⌈π/(4a)⌉`
Grover iterates mapping an attenuated state `ψ'` (`‖ψ'‖ = 1`) EXACTLY onto `ancillaZeroEmbed G`. -/
theorem exists_exact_amp_amp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G B : EuclideanSpace ℂ ι} (hG : ‖G‖ = 1) (hB : ‖B‖ = 1) (horth : inner ℂ G B = 0)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ (r : ℕ) (ψ' : EuclideanSpace ℂ (Bool × ι))
      (W : Matrix.unitaryGroup (Bool × ι) ℂ),
      r ≤ ⌈Real.pi / (4 * a)⌉₊ ∧
      ‖ψ'‖ = 1 ∧
      Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) W.1 ψ' = ancillaZeroEmbed G := by
  by_cases ha_eq : a = 1
  · refine ⟨0, ancillaZeroEmbed G, 1, Nat.zero_le _, by rw [norm_ancillaZeroEmbed, hG], ?_⟩
    ext p
    change ((1 : Matrix (Bool × ι) (Bool × ι) ℂ).mulVec (ancillaZeroEmbed G).ofLp) p = _
    rw [Matrix.one_mulVec]
  · have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha_eq
    set r : ℕ := ⌈Real.pi / (4 * a)⌉₊
    set θ' : ℝ := Real.pi / (2 * ((2 * r + 1 : ℕ) : ℝ))
    have hdenom_pos : (0 : ℝ) < 2 * ((2 * r + 1 : ℕ) : ℝ) := by positivity
    have hθ'_pos : 0 < θ' := div_pos Real.pi_pos hdenom_pos
    have harcsin_ge : a ≤ Real.arcsin a := by
      have hnn : 0 ≤ Real.arcsin a := Real.arcsin_nonneg.mpr (le_of_lt ha0)
      have hsin := Real.sin_le hnn
      rwa [Real.sin_arcsin (by linarith) ha1] at hsin
    have harcsin_lt : Real.arcsin a < Real.pi / 2 := by
      have h := Real.arcsin_lt_arcsin (by linarith : (-1 : ℝ) ≤ a) ha_lt le_rfl
      rwa [Real.arcsin_one] at h
    have hθ'_le : θ' ≤ Real.arcsin a := by
      have hr_ge : Real.pi / (4 * a) ≤ (r : ℝ) := Nat.le_ceil _
      have h1 : Real.pi ≤ 4 * (r : ℝ) * a := by
        have := (div_le_iff₀ (by positivity : 0 < 4 * a)).mp hr_ge
        linarith
      have h2 : Real.pi ≤ 4 * (r : ℝ) * Real.arcsin a :=
        h1.trans (mul_le_mul_of_nonneg_left harcsin_ge (by positivity))
      have h3 : Real.pi ≤ 2 * ((2 * r + 1 : ℕ) : ℝ) * Real.arcsin a := by
        push_cast; nlinarith [lt_of_lt_of_le ha0 harcsin_ge]
      exact (div_le_iff₀ hdenom_pos).mpr (by linarith)
    have hθ'_lt_half : θ' < Real.pi / 2 := lt_of_le_of_lt hθ'_le harcsin_lt
    have hsin_le : Real.sin θ' ≤ a := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (le_of_lt harcsin_lt) hθ'_le
      rwa [Real.sin_arcsin (by linarith) ha1] at hmono
    have hcos_pos : 0 < Real.cos θ' :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'_lt_half⟩
    have hsin_sq_le : Real.sin θ' ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hθ'_pos (by linarith))) hsin_le 2
    let G' : EuclideanSpace ℂ (Bool × ι) := ancillaZeroEmbed G
    let c0 : ℝ := Real.sqrt (1 - a ^ 2) / Real.cos θ'
    let c1 : ℝ := Real.sqrt (a ^ 2 - Real.sin θ' ^ 2) / Real.cos θ'
    let B' : EuclideanSpace ℂ (Bool × ι) :=
      WithLp.toLp 2 fun p ↦
        match p.1 with
        | false => (c0 : ℂ) * B.ofLp p.2
        | true  => (c1 : ℂ) * G.ofLp p.2
    have hG'_norm : ‖G'‖ = 1 := by rw [norm_ancillaZeroEmbed, hG]
    have hc_sq : c0 ^ 2 + c1 ^ 2 = 1 := by
      dsimp only [c0, c1]
      rw [div_pow, div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by linarith), ← add_div]
      have hsc : 1 - Real.sin θ' ^ 2 = Real.cos θ' ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ']
      have hnum : 1 - a ^ 2 + (a ^ 2 - Real.sin θ' ^ 2) = Real.cos θ' ^ 2 := by linarith
      rw [hnum, div_self (ne_of_gt (sq_pos_of_pos hcos_pos))]
    have hB'_norm : ‖B'‖ = 1 := by
      have hsq : ‖B'‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [B', norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          ← Finset.mul_sum]
        have hGsq : ∑ i : ι, ‖G.ofLp i‖ ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq G; rw [hG, one_pow] at h; exact h.symm
        have hBsq : ∑ i : ι, ‖B.ofLp i‖ ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq B; rw [hB, one_pow] at h; exact h.symm
        rw [hGsq, hBsq]; linarith
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have horth' : inner ℂ G' B' = 0 := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [G', B', ancillaZeroEmbed, reduceCtorEq, ↓reduceIte, inner_zero_left,
        Finset.sum_const_zero, zero_add]
      have hterm : ∀ i : ι, inner ℂ (G.ofLp i) ((c0 : ℂ) * B.ofLp i) =
          (c0 : ℂ) * inner ℂ (G.ofLp i) (B.ofLp i) := fun i ↦ by
        rw [RCLike.inner_apply, RCLike.inner_apply]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hGB : ∑ i : ι, inner ℂ (G.ofLp i) (B.ofLp i) = inner ℂ G B :=
        (PiLp.inner_apply G B).symm
      rw [hGB, horth, mul_zero]
    let ψ' : EuclideanSpace ℂ (Bool × ι) := (Real.sin θ' : ℂ) • G' + (Real.cos θ' : ℂ) • B'
    have hψ'_norm : ‖ψ'‖ = 1 := by
      have hsq : ‖ψ'‖ ^ 2 = 1 := by
        have hinner : inner ℂ ψ' ψ' = 1 := by
          have hG'G' : inner ℂ G' G' = 1 := by rw [inner_self_eq_norm_sq_to_K, hG'_norm]; simp
          have hB'B' : inner ℂ B' B' = 1 := by rw [inner_self_eq_norm_sq_to_K, hB'_norm]; simp
          have hB'G' : inner ℂ B' G' = 0 := by rw [← inner_conj_symm, horth', map_zero]
          simp only [ψ', inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            hG'G', hB'B', horth', hB'G', mul_one, mul_zero, add_zero, zero_add, Complex.conj_ofReal]
          have hsc : ((Real.sin θ' ^ 2 + Real.cos θ' ^ 2 : ℝ) : ℂ) = 1 := by
            rw [Real.sin_sq_add_cos_sq, Complex.ofReal_one]
          rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow] at hsc
          linear_combination hsc
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hinner
        exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hinner)
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    let Wmat : Matrix (Bool × ι) (Bool × ι) ℂ := (groverStep G' ψ') ^ r
    have hW_mem : Wmat ∈ Matrix.unitaryGroup (Bool × ι) ℂ :=
      Submonoid.pow_mem _ (groverStep_mem_unitaryGroup hG'_norm hψ'_norm) r
    refine ⟨r, ψ', ⟨Wmat, hW_mem⟩, le_rfl, hψ'_norm, ?_⟩
    have hevol := groverStep_pow_apply hG'_norm hB'_norm horth' θ' r
    have hang : ((2 * r + 1 : ℕ) : ℝ) * θ' = Real.pi / 2 := by
      dsimp only [θ']; field_simp
    rw [hang, Real.sin_pi_div_two, Real.cos_pi_div_two] at hevol
    simpa only [Wmat, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]
      using hevol

/-! ### Well-Conditioned Symmetric Matrices and Spectral Functional Calculus -/

/-- Standing spectral hypothesis of Theorem 2 (`main.tex:359`): `A ∈ ℝ^{n × n}` is symmetric with
all eigenvalues in `[-1, -1/κ] ∪ [1/κ, 1]` (`κ ≥ 1`). -/
@[expose] def IsWellConditionedSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) : Prop :=
  ∃ hA : A.IsSymm, 1 ≤ κ ∧
    ∀ i : Fin n,
      let hHerm : A.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
      1 / κ ≤ |hHerm.eigenvalues i| ∧ |hHerm.eigenvalues i| ≤ 1

/-- Real symmetric matrices are Hermitian. -/
theorem isHermitian_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA

/-- Normalized real vector embedded into `EuclideanSpace ℂ (Fin n)`. -/
@[expose] noncomputable def normalizedRealState {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  realToComplexVec (‖v‖⁻¹ • v)

theorem norm_normalizedRealState {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖normalizedRealState v‖ = 1 := by
  rw [normalizedRealState, norm_realToComplexVec, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem normalizedRealState_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin n)) :
    normalizedRealState (c • v) = normalizedRealState v := by
  unfold normalizedRealState
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1
  field_simp [ne_of_gt hc]

theorem norm_normalizedRealState_sub {n : ℕ} (u w : EuclideanSpace ℝ (Fin n)) :
    ‖normalizedRealState u - normalizedRealState w‖ = ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖ := by
  rw [normalizedRealState, normalizedRealState, ← realToComplexVec_sub, norm_realToComplexVec]

/-- Pad a `ℂ^n` vector with zeros to `ℂ^{2^ℓ}` (`n ≤ 2^ℓ`). -/
@[expose] def padState {n ℓ : ℕ} (_hn : n ≤ 2 ^ ℓ) (v : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin (2 ^ ℓ)) :=
  WithLp.toLp 2 fun k ↦ if hk : k.val < n then v.ofLp ⟨k.val, hk⟩ else 0

theorem padState_sub {n ℓ : ℕ} (hn : n ≤ 2 ^ ℓ) (u v : EuclideanSpace ℂ (Fin n)) :
    padState hn u - padState hn v = padState hn (u - v) := by
  ext k
  by_cases hk : k.val < n <;> simp [padState, hk]

theorem norm_padState {n ℓ : ℕ} (hn : n ≤ 2 ^ ℓ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖padState hn v‖ = ‖v‖ := by
  have hsq : ‖padState hn v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hfilt : ∑ k : Fin (2 ^ ℓ), ‖(padState hn v).ofLp k‖ ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ ℓ) ↦ k.val < n),
          ‖(padState hn v).ofLp k‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      have hnot : ¬ k.val < n := by simpa [Finset.mem_filter] using hk
      simp [padState, hnot]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (Fin.castLE hn) ?_ ?_ ?_ ?_
    · intro i _; simp [Finset.mem_filter, Fin.castLE]
    · intro a _ b _ h; exact Fin.castLE_injective hn h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; simp [padState]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Ancilla-zero index set `{0, ..., n - 1} ⊆ Fin (2 ^ ℓ)`. -/
@[expose] def ancillaZeroSet {n ℓ : ℕ} (hn : n ≤ 2 ^ ℓ) : Finset (Fin (2 ^ ℓ)) :=
  Finset.univ.image (Fin.castLE hn)

/-- Normalized vector perturbation inequality: `‖u / ‖u‖ - w / ‖w‖‖ ≤ 2 ‖u - w‖ / ‖w‖`. -/
theorem norm_normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖ ≤ 2 * ‖u - w‖ / ‖w‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hdecomp : ‖u‖⁻¹ • u - ‖w‖⁻¹ • w = ‖w‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • u := by
    rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  have h1 : ‖‖w‖⁻¹ • (u - w)‖ = ‖u - w‖ / ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_eq_div]
  have h2 : ‖(‖u‖⁻¹ - ‖w‖⁻¹) • u‖ ≤ ‖u - w‖ / ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have halg : |‖u‖⁻¹ - ‖w‖⁻¹| * ‖u‖ = |‖w‖ - ‖u‖| / ‖w‖ := by
      have hsub : ‖u‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖u‖) / (‖u‖ * ‖w‖) := by
        field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
      rw [hsub, abs_div, abs_of_pos (mul_pos hu_pos hw_pos)]
      field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    rw [halg]
    exact div_le_div_of_nonneg_right
      (by simpa [abs_sub_comm] using abs_norm_sub_norm_le u w) (le_of_lt hw_pos)
  calc ‖‖w‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • u‖
      ≤ ‖‖w‖⁻¹ • (u - w)‖ + ‖(‖u‖⁻¹ - ‖w‖⁻¹) • u‖ := norm_add_le _ _
    _ ≤ ‖u - w‖ / ‖w‖ + ‖u - w‖ / ‖w‖ := add_le_add (le_of_eq h1) h2
    _ = 2 * ‖u - w‖ / ‖w‖ := by ring

/-- Parseval identity for `cfc f A` applied to a vector `b`. -/
theorem cfc_toEuclideanLin_norm_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (cfc f A) b‖ ^ 2 =
      ∑ i : Fin n, (f (hA.eigenvalues i) * inner ℝ (hA.eigenvectorBasis i) b) ^ 2 := by
  let v := hA.eigenvectorBasis
  have hb_exp : b = ∑ i : Fin n, inner ℝ (v i) b • v i := (v.sum_repr' b).symm
  have hAeig : ∀ i : Fin n, Matrix.toEuclideanLin A (v i) = hA.eigenvalues i • v i := fun i ↦ by
    ext j
    rw [toEuclideanLin_ofLp]
    exact congrArg (fun g : Fin n → ℝ ↦ g j) (hA.mulVec_eigenvectorBasis i)
  have hcfceig : ∀ i : Fin n,
      Matrix.toEuclideanLin (cfc f A) (v i) = f (hA.eigenvalues i) • v i := fun i ↦
    hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hAeig i)
  have happ : Matrix.toEuclideanLin (cfc f A) b =
      ∑ i : Fin n, (f (hA.eigenvalues i) * inner ℝ (v i) b) • v i := by
    conv_lhs => rw [hb_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hcfceig i, smul_smul, mul_comm]
  rw [happ, ← v.repr.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr : (v.repr (∑ j : Fin n, (f (hA.eigenvalues j) * inner ℝ (v j) b) • v j)).ofLp i =
      f (hA.eigenvalues i) * inner ℝ (v i) b := by
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [v.repr_self]
    · intro j _ hj; simp [v.repr_self, Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hrepr, Real.norm_eq_abs, sq_abs]

theorem matOpNorm_cfc_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ i : Fin n, |f (hA.eigenvalues i)| ≤ C) :
    matOpNorm (cfc f A) ≤ C := by
  apply matOpNorm_le_of_forall hC
  intro x
  have hsq : ‖Matrix.toEuclideanLin (cfc f A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [cfc_toEuclideanLin_norm_sq hA f x, mul_pow]
    have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, inner ℝ (hA.eigenvectorBasis i) x ^ 2 := by
      rw [← hA.eigenvectorBasis.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [hA.eigenvectorBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hx_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow]
    have hf2 : f (hA.eigenvalues i) ^ 2 ≤ C ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hbd i) 2
      simpa [sq_abs] using h
    exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hC (norm_nonneg x))] at habs

theorem cfc_smul_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (f : ℝ → ℝ) :
    cfc f (c • A) = cfc (fun t ↦ f (c * t)) A := by
  have hcA : (c • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
  apply Matrix.toEuclideanLin.injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis]
  have hAeig : Matrix.toEuclideanLin A (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
    ext j
    rw [toEuclideanLin_ofLp]
    exact congrArg (fun g : Fin n → ℝ ↦ g j) (hA.mulVec_eigenvectorBasis i)
  have hcAeig : Matrix.toEuclideanLin (c • A) (hA.eigenvectorBasis i) =
      (c * hA.eigenvalues i) • hA.eigenvectorBasis i := by
    rw [map_smul, LinearMap.smul_apply, hAeig, smul_smul]
  rw [hcA.toEuclideanLin_cfc_apply_of_apply_eq_smul f hcAeig,
    hA.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun t ↦ f (c * t)) hAeig]
  rfl

theorem inv_eq_cfc_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    (hA : IsWellConditionedSymm A κ) :
    A⁻¹ = cfc (fun t : ℝ ↦ t⁻¹) A := by
  rcases hA with ⟨hSymm, hκ, heig⟩
  have hHerm : A.IsHermitian := isHermitian_of_isSymm hSymm
  have hmul : A * cfc (fun t : ℝ ↦ t⁻¹) A = 1 := by
    rw [hHerm.mul_cfc]
    apply Matrix.toEuclideanLin.injective
    apply hHerm.eigenvectorBasis.toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis]
    have hAeig : Matrix.toEuclideanLin A (hHerm.eigenvectorBasis i) =
        hHerm.eigenvalues i • hHerm.eigenvectorBasis i := by
      ext j
      rw [toEuclideanLin_ofLp]
      exact congrArg (fun g : Fin n → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
    rw [hHerm.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x ↦ x * x⁻¹) hAeig,
      toEuclideanLin_one]
    have hne : hHerm.eigenvalues i ≠ 0 := by
      have hlo := (heig i).1
      have hpos : 0 < |hHerm.eigenvalues i| := lt_of_lt_of_le (by positivity) hlo
      exact abs_pos.mp hpos
    change (hHerm.eigenvalues i * (hHerm.eigenvalues i)⁻¹) • hHerm.eigenvectorBasis i =
      hHerm.eigenvectorBasis i
    rw [mul_inv_cancel₀ hne, one_smul]
  exact Matrix.inv_eq_right_inv hmul

theorem spectral_norm_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    (hA : IsWellConditionedSymm A κ) {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1) :
    1 ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ ∧
    ‖Matrix.toEuclideanLin A⁻¹ b‖ ≤ κ ∧
    1 / κ ≤ ‖Matrix.toEuclideanLin A b‖ ∧
    ‖Matrix.toEuclideanLin A b‖ ≤ 1 := by
  rcases hA with ⟨hSymm, hκ, heig⟩
  have hHerm : A.IsHermitian := isHermitian_of_isSymm hSymm
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hb_sq : ∑ i : Fin n, inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 = 1 := by
    have h := (hHerm.eigenvectorBasis.repr.norm_map b)
    rw [hb] at h
    have hsq := EuclideanSpace.norm_sq_eq (hHerm.eigenvectorBasis.repr b)
    rw [h, one_pow] at hsq
    simpa [hHerm.eigenvectorBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hA_cfc : A = cfc (id : ℝ → ℝ) A := by
    apply Matrix.toEuclideanLin.injective
    apply hHerm.eigenvectorBasis.toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis]
    have hAeig : Matrix.toEuclideanLin A (hHerm.eigenvectorBasis i) =
        hHerm.eigenvalues i • hHerm.eigenvectorBasis i := by
      ext j
      rw [toEuclideanLin_ofLp]
      exact congrArg (fun g : Fin n → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
    rw [hHerm.toEuclideanLin_cfc_apply_of_apply_eq_smul (id : ℝ → ℝ) hAeig, hAeig]; rfl
  have hinv_eq := inv_eq_cfc_inv ⟨hSymm, hκ, heig⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsq : 1 ^ 2 ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ ^ 2 := by
      rw [hinv_eq, cfc_toEuclideanLin_norm_sq hHerm, one_pow, ← hb_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      have hge1 : 1 ≤ (hHerm.eigenvalues i)⁻¹ ^ 2 := by
        have hpos : 0 < |hHerm.eigenvalues i| := lt_of_lt_of_le (by positivity) (heig i).1
        have hinv1 : 1 ≤ |hHerm.eigenvalues i|⁻¹ := (one_le_inv₀ hpos).mpr (heig i).2
        have h2 := pow_le_pow_left₀ zero_le_one hinv1 2
        simpa [inv_pow, sq_abs] using h2
      nlinarith [sq_nonneg (inner ℝ (hHerm.eigenvectorBasis i) b)]
    have habs := sq_le_sq.mp hsq
    rwa [abs_one, abs_of_nonneg (norm_nonneg _)] at habs
  · have hsq : ‖Matrix.toEuclideanLin A⁻¹ b‖ ^ 2 ≤ κ ^ 2 := by
      rw [hinv_eq, cfc_toEuclideanLin_norm_sq hHerm]
      calc ∑ i : Fin n, ((hHerm.eigenvalues i)⁻¹ * inner ℝ (hHerm.eigenvectorBasis i) b) ^ 2
          ≤ ∑ i : Fin n, κ ^ 2 * inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow]
            have hle : (hHerm.eigenvalues i)⁻¹ ^ 2 ≤ κ ^ 2 := by
              have hinv : |hHerm.eigenvalues i|⁻¹ ≤ κ := by
                have := inv_anti₀ (by positivity) (heig i).1
                simpa using this
              have h2 := pow_le_pow_left₀ (by positivity) hinv 2
              simpa [inv_pow, sq_abs] using h2
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = κ ^ 2 * ∑ i : Fin n, inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = κ ^ 2 := by rw [hb_sq, mul_one]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hκ_pos] at habs
  · have hsq : (1 / κ) ^ 2 ≤ ‖Matrix.toEuclideanLin A b‖ ^ 2 := by
      rw [hA_cfc, cfc_toEuclideanLin_norm_sq hHerm]
      calc (1 / κ) ^ 2 = (1 / κ) ^ 2 * ∑ i : Fin n, inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 := by
            rw [hb_sq, mul_one]
        _ = ∑ i : Fin n, (1 / κ) ^ 2 * inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin n, (hHerm.eigenvalues i * inner ℝ (hHerm.eigenvectorBasis i) b) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow]
            have hge : (1 / κ) ^ 2 ≤ hHerm.eigenvalues i ^ 2 := by
              have h2 := pow_le_pow_left₀ (by positivity) (heig i).1 2
              simpa [sq_abs] using h2
            exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_pos (by positivity), abs_of_nonneg (norm_nonneg _)] at habs
  · have hsq : ‖Matrix.toEuclideanLin A b‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hA_cfc, cfc_toEuclideanLin_norm_sq hHerm, one_pow, ← hb_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      dsimp only [id_eq]
      have hle : hHerm.eigenvalues i ^ 2 ≤ 1 := by
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (heig i).2 2
        simpa [sq_abs] using h2
      nlinarith [sq_nonneg (inner ℝ (hHerm.eigenvectorBasis i) b)]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_one] at habs

/-- Lower bound `1 / ζ ≤ ‖A⁻¹ b‖` for any `(ζ, ℓ)` block encoding of a well-conditioned `A`. -/
theorem inv_zeta_le_norm_inv_mul {n ℓ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {κ ζ : ℝ} {U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ}
    (hA : IsWellConditionedSymm A κ) (hU : IsBlockEncoding A ζ ℓ U)
    {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1) :
    1 / ζ ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ := by
  have hHerm : A.IsHermitian := isHermitian_of_isSymm hA.1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hA.2.1
  have hζ : 0 < ζ := hU.2.1
  have hsq : (1 / ζ) ^ 2 ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ ^ 2 := by
    rw [inv_eq_cfc_inv hA, cfc_toEuclideanLin_norm_sq hHerm]
    have hb_sq : ∑ i : Fin n, inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 = 1 := by
      have h := hHerm.eigenvectorBasis.repr.norm_map b
      rw [hb] at h
      have hsq' := EuclideanSpace.norm_sq_eq (hHerm.eigenvectorBasis.repr b)
      rw [h, one_pow] at hsq'
      simpa [hHerm.eigenvectorBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using hsq'.symm
    calc (1 / ζ) ^ 2 = (1 / ζ) ^ 2 * ∑ i : Fin n, inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 := by
          rw [hb_sq, mul_one]
      _ = ∑ i : Fin n, (1 / ζ) ^ 2 * inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, ((hHerm.eigenvalues i)⁻¹ * inner ℝ (hHerm.eigenvectorBasis i) b) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have heig_le : |hHerm.eigenvalues i| ≤ ζ := by
            have h1 : |hHerm.eigenvalues i| ≤ matOpNorm A := by
              let v := hHerm.eigenvectorBasis i
              have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
              have hAv : Matrix.toEuclideanLin A v = hHerm.eigenvalues i • v := by
                ext j; rw [toEuclideanLin_ofLp]
                exact congrArg (fun g : Fin n → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i)
              have h := norm_toEuclideanLin_le A v
              rw [hAv, norm_smul, Real.norm_eq_abs, hv, mul_one, mul_one] at h
              exact h
            exact h1.trans hU.opNorm_le
          have hpos_i : 0 < |hHerm.eigenvalues i| :=
            lt_of_lt_of_le (div_pos zero_lt_one hκ_pos) (hA.2.2 i).1
          have hinv_le : 1 / ζ ≤ |hHerm.eigenvalues i|⁻¹ := by
            rw [one_div]; exact inv_anti₀ hpos_i heig_le
          have h2 := pow_le_pow_left₀ (by positivity) hinv_le 2
          simpa [inv_pow, sq_abs] using h2
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_pos (by positivity), abs_of_nonneg (norm_nonneg _)] at habs

/-- From `0 < n`, `IsWellConditionedSymm A κ`, and `IsBlockEncoding A ζ ℓ U`, it follows
automatically that `1 ≤ κ * ζ`. -/
theorem one_le_kappa_mul_zeta {n ℓ : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {κ ζ : ℝ} {U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ}
    (hA : IsWellConditionedSymm A κ) (hU : IsBlockEncoding A ζ ℓ U) :
    1 ≤ κ * ζ := by
  rcases hA with ⟨hSymm, hκ, heig⟩
  have hHerm : A.IsHermitian := isHermitian_of_isSymm hSymm
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  let i0 : Fin n := ⟨0, hn⟩
  let v0 : EuclideanSpace ℝ (Fin n) := hHerm.eigenvectorBasis i0
  have hv0_norm : ‖v0‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i0
  have hAv0 : Matrix.toEuclideanLin A v0 = hHerm.eigenvalues i0 • v0 := by
    ext j
    rw [toEuclideanLin_ofLp]
    exact congrArg (fun g : Fin n → ℝ ↦ g j) (hHerm.mulVec_eigenvectorBasis i0)
  have hle_op : |hHerm.eigenvalues i0| ≤ matOpNorm A := by
    have h := norm_toEuclideanLin_le A v0
    rw [hAv0, norm_smul, Real.norm_eq_abs, hv0_norm, mul_one, mul_one] at h
    exact h
  have hle_ζ : 1 / κ ≤ ζ := ((heig i0).1.trans hle_op).trans hU.opNorm_le
  have hmul := mul_le_mul_of_nonneg_left hle_ζ (le_of_lt hκ_pos)
  rwa [mul_one_div_cancel (ne_of_gt hκ_pos)] at hmul

/-! ### Dyadic Spectral-Band VTAA Cost and QAE Phase Grid -/

/-- Dyadic stopping-time RMS `t_rms = √(∑_i ⟨v_i, b⟩² t_i²)` for variable-time amplitude
amplification of matrix inversion (`chakraborty2019power`). -/
@[expose] noncomputable def vtaaRmsTime {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℝ (Fin n)) (κ ζ ε T_U T_b : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n,
    inner ℝ (hA.eigenvectorBasis i) b ^ 2 *
      (T_b + 12 * T_U * ((2 : ℝ) ^ (Nat.log 2 ⌊|hA.eigenvalues i|⁻¹⌋₊) * ζ) *
        (Real.log (κ * ζ / ε) + 2)) ^ 2)

/-- VTAA unamplified success probability `p_succ = ‖A⁻¹ b‖² / κ²`. -/
@[expose] noncomputable def vtaaSuccProb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (κ : ℝ) : ℝ :=
  ‖Matrix.toEuclideanLin A⁻¹ b‖ ^ 2 / κ ^ 2

theorem sqrt_vtaaSuccProb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {κ : ℝ} (hκ : 0 < κ) :
    Real.sqrt (vtaaSuccProb A b κ) = ‖Matrix.toEuclideanLin A⁻¹ b‖ / κ := by
  unfold vtaaSuccProb
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hκ)]

/-- Stopping-time RMS upper bound `vtaaRmsTime ≤ T_b + 12 T_U ζ (ln(κ ζ / ε) + 2) ‖A⁻¹ b‖`. -/
theorem vtaaRmsTime_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ ζ ε T_U T_b : ℝ}
    (hA : IsWellConditionedSymm A κ) {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1)
    (hζ : 0 < ζ) (hκζ : 1 ≤ κ * ζ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hTU : 0 ≤ T_U) (hTb : 0 ≤ T_b) :
    let hHerm : A.IsHermitian := isHermitian_of_isSymm hA.1
    vtaaRmsTime hHerm b κ ζ ε T_U T_b ≤
      T_b + 12 * T_U * ζ * (Real.log (κ * ζ / ε) + 2) * ‖Matrix.toEuclideanLin A⁻¹ b‖ := by
  intro hHerm
  rcases hA with ⟨hSymm, hκ, heig⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hlog_nn : 0 ≤ Real.log (κ * ζ / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  set c : ℝ := 12 * T_U * ζ * (Real.log (κ * ζ / ε) + 2)
  have hc_nn : 0 ≤ c := by positivity
  let p : Fin n → ℝ := fun i ↦ inner ℝ (hHerm.eigenvectorBasis i) b ^ 2
  let d : Fin n → ℝ := fun i ↦ (2 : ℝ) ^ (Nat.log 2 ⌊|hHerm.eigenvalues i|⁻¹⌋₊)
  have hp_sum : ∑ i : Fin n, p i = 1 := by
    have h := hHerm.eigenvectorBasis.repr.norm_map b
    rw [hb] at h
    have hsq := EuclideanSpace.norm_sq_eq (hHerm.eigenvectorBasis.repr b)
    rw [h, one_pow] at hsq
    simpa [p, hHerm.eigenvectorBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hd_le : ∀ i : Fin n, d i ≤ |hHerm.eigenvalues i|⁻¹ := fun i ↦ by
    have hpos : 0 < |hHerm.eigenvalues i| := lt_of_lt_of_le (by positivity) (heig i).1
    have hge1 : 1 ≤ |hHerm.eigenvalues i|⁻¹ := (one_le_inv₀ hpos).mpr (heig i).2
    have hfl_pos : 0 < ⌊|hHerm.eigenvalues i|⁻¹⌋₊ :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by simpa using hge1))
    have hpow_nat : 2 ^ Nat.log 2 ⌊|hHerm.eigenvalues i|⁻¹⌋₊ ≤ ⌊|hHerm.eigenvalues i|⁻¹⌋₊ :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt hfl_pos)
    have hpow_r : d i ≤ (⌊|hHerm.eigenvalues i|⁻¹⌋₊ : ℝ) := by
      dsimp only [d]; exact_mod_cast hpow_nat
    exact hpow_r.trans (Nat.floor_le (by positivity))
  have hpd2 : ∑ i : Fin n, p i * d i ^ 2 ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ ^ 2 := by
    rw [inv_eq_cfc_inv ⟨hSymm, hκ, heig⟩, cfc_toEuclideanLin_norm_sq hHerm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow, mul_comm (p i)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 := pow_le_pow_left₀ (by positivity) (hd_le i) 2
    simpa [inv_pow, sq_abs] using h2
  have hcs : ∑ i : Fin n, p i * d i ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (p i) * d i)
    have hL : ∑ i : Fin n, Real.sqrt (p i) * (Real.sqrt (p i) * d i) = ∑ i : Fin n, p i * d i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (sq_nonneg _)]
    have hR1 : ∑ i : Fin n, Real.sqrt (p i) ^ 2 = 1 := by
      rw [← hp_sum]; exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (sq_nonneg _)
    have hR2 : ∑ i : Fin n, (Real.sqrt (p i) * d i) ^ 2 = ∑ i : Fin n, p i * d i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (sq_nonneg _)]
    rw [hL, hR1, hR2, one_mul] at h
    have hsq : (∑ i : Fin n, p i * d i) ^ 2 ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ ^ 2 := h.trans hpd2
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (by positivity)),
      abs_of_nonneg (norm_nonneg _)] at habs
  unfold vtaaRmsTime
  have hrad : ∑ i : Fin n, p i * (T_b + c * d i) ^ 2 ≤
      (T_b + c * ‖Matrix.toEuclideanLin A⁻¹ b‖) ^ 2 := by
    have hexp : ∑ i : Fin n, p i * (T_b + c * d i) ^ 2 =
        T_b ^ 2 * (∑ i : Fin n, p i) + 2 * T_b * c * (∑ i : Fin n, p i * d i) +
          c ^ 2 * (∑ i : Fin n, p i * d i ^ 2) := by
      have hpt : ∀ i : Fin n, p i * (T_b + c * d i) ^ 2 =
          T_b ^ 2 * p i + 2 * T_b * c * (p i * d i) + c ^ 2 * (p i * d i ^ 2) := fun i ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hp_sum, mul_one]
    have h1 : 2 * T_b * c * (∑ i : Fin n, p i * d i) ≤
        2 * T_b * c * ‖Matrix.toEuclideanLin A⁻¹ b‖ :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h2 : c ^ 2 * (∑ i : Fin n, p i * d i ^ 2) ≤
        c ^ 2 * ‖Matrix.toEuclideanLin A⁻¹ b‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpd2 (sq_nonneg _)
    nlinarith
  have heq_sum : ∑ i : Fin n,
      inner ℝ (hHerm.eigenvectorBasis i) b ^ 2 *
        (T_b + 12 * T_U * ((2 : ℝ) ^ (Nat.log 2 ⌊|hHerm.eigenvalues i|⁻¹⌋₊) * ζ) *
          (Real.log (κ * ζ / ε) + 2)) ^ 2 =
      ∑ i : Fin n, p i * (T_b + c * d i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [p, c, d]; ring
  rw [heq_sum]
  calc Real.sqrt (∑ i : Fin n, p i * (T_b + c * d i) ^ 2)
      ≤ Real.sqrt ((T_b + c * ‖Matrix.toEuclideanLin A⁻¹ b‖) ^ 2) := Real.sqrt_le_sqrt hrad
    _ = T_b + c * ‖Matrix.toEuclideanLin A⁻¹ b‖ := Real.sqrt_sq (by positivity)

/-- Dyadic VTAA RMS complexity bound (`t_rms / √p_succ ≤ 12 (T_U κ ζ + T_b κ) (ln(κ ζ / ε) + 2)`).
-/
theorem vtaa_rms_div_sqrt_succ_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ ζ ε T_U T_b : ℝ}
    (hA : IsWellConditionedSymm A κ) {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1)
    (hζ : 0 < ζ) (hκζ : 1 ≤ κ * ζ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hTU : 0 ≤ T_U) (hTb : 0 ≤ T_b) :
    let hHerm : A.IsHermitian := isHermitian_of_isSymm hA.1
    vtaaRmsTime hHerm b κ ζ ε T_U T_b / Real.sqrt (vtaaSuccProb A b κ) ≤
      12 * (T_U * κ * ζ + T_b * κ) * (Real.log (κ * ζ / ε) + 2) := by
  intro hHerm
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hA.2.1
  have hlog_nn : 0 ≤ Real.log (κ * ζ / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  have hinv_ge1 : 1 ≤ ‖Matrix.toEuclideanLin A⁻¹ b‖ := (spectral_norm_bounds hA hb).1
  have hinv_pos : 0 < ‖Matrix.toEuclideanLin A⁻¹ b‖ := lt_of_lt_of_le zero_lt_one hinv_ge1
  have hrms_le := vtaaRmsTime_le hA hb hζ hκζ hε hε1 hTU hTb
  have hsqrt_p : Real.sqrt (vtaaSuccProb A b κ) = ‖Matrix.toEuclideanLin A⁻¹ b‖ / κ := by
    unfold vtaaSuccProb
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hκ_pos)]
  rw [hsqrt_p]
  calc vtaaRmsTime hHerm b κ ζ ε T_U T_b / (‖Matrix.toEuclideanLin A⁻¹ b‖ / κ)
      ≤ (T_b + 12 * T_U * ζ * (Real.log (κ * ζ / ε) + 2) *
          ‖Matrix.toEuclideanLin A⁻¹ b‖) / (‖Matrix.toEuclideanLin A⁻¹ b‖ / κ) :=
        div_le_div_of_nonneg_right hrms_le (by positivity)
    _ = T_b * κ / ‖Matrix.toEuclideanLin A⁻¹ b‖ +
        12 * T_U * κ * ζ * (Real.log (κ * ζ / ε) + 2) := by
        field_simp [ne_of_gt hinv_pos, ne_of_gt hκ_pos]
    _ ≤ T_b * κ / 1 + 12 * T_U * κ * ζ * (Real.log (κ * ζ / ε) + 2) := by gcongr
    _ = T_b * κ + 12 * T_U * κ * ζ * (Real.log (κ * ζ / ε) + 2) := by ring
    _ ≤ 12 * (T_U * κ * ζ + T_b * κ) * (Real.log (κ * ζ / ε) + 2) := by
        nlinarith [mul_nonneg hTb (le_of_lt hκ_pos)]

/-- Discrete `M`-step QAE phase-grid estimate `θHat ∈ {k π / (2 M) | 0 ≤ k ≤ M}` for `θ ∈ [0, π/2]`.
-/
@[expose] noncomputable def qaePhaseEst (M : ℕ) (θ : ℝ) : ℝ :=
  ((min M ⌊2 * (M : ℝ) * θ / Real.pi + 1 / 2⌋₊ : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))

private theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
      ≤ 2 * |(x - y) / 2| * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = |x - y| := by rw [mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

theorem qaePhaseEst_sin_error {M : ℕ} (hM : 1 ≤ M) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    |Real.sin (qaePhaseEst M θ) - Real.sin θ| ≤ Real.pi / (4 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hpi : 0 < Real.pi := Real.pi_pos
  set y : ℝ := 2 * (M : ℝ) * θ / Real.pi
  have hy0 : 0 ≤ y := by positivity
  have hyM : y ≤ (M : ℝ) := by
    dsimp only [y]
    rw [div_le_iff₀ hpi]; nlinarith
  set k : ℕ := min M ⌊y + 1 / 2⌋₊
  have hk_diff : |(k : ℝ) - y| ≤ 1 / 2 := by
    by_cases hle : ⌊y + 1 / 2⌋₊ ≤ M
    · have hk_eq : (k : ℝ) = (⌊y + 1 / 2⌋₊ : ℝ) := by simp [k, min_eq_right hle]
      rw [hk_eq, abs_le]
      have h1 : (⌊y + 1 / 2⌋₊ : ℝ) ≤ y + 1 / 2 := Nat.floor_le (by linarith)
      have h2 : y + 1 / 2 - 1 < (⌊y + 1 / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      constructor <;> linarith
    · have hgt : M < ⌊y + 1 / 2⌋₊ := lt_of_not_ge hle
      have hk_eq : (k : ℝ) = (M : ℝ) := by simp [k, min_eq_left (le_of_lt hgt)]
      have hM_lt : (M : ℝ) < y + 1 / 2 := by
        have h1 : (M : ℝ) + 1 ≤ (⌊y + 1 / 2⌋₊ : ℝ) := by exact_mod_cast hgt
        have h2 : (⌊y + 1 / 2⌋₊ : ℝ) ≤ y + 1 / 2 := Nat.floor_le (by linarith)
        linarith
      rw [hk_eq, abs_le]; constructor <;> linarith
  have hθ_diff : |qaePhaseEst M θ - θ| ≤ Real.pi / (4 * (M : ℝ)) := by
    have hrew : qaePhaseEst M θ - θ = ((k : ℝ) - y) * (Real.pi / (2 * (M : ℝ))) := by
      dsimp only [qaePhaseEst, k, y]; field_simp
    have hstep_pos : 0 < Real.pi / (2 * (M : ℝ)) := div_pos hpi (by positivity)
    rw [hrew, abs_mul, abs_of_pos hstep_pos]
    calc |(k : ℝ) - y| * (Real.pi / (2 * (M : ℝ)))
        ≤ (1 / 2) * (Real.pi / (2 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hk_diff (le_of_lt hstep_pos)
      _ = Real.pi / (4 * (M : ℝ)) := by ring
  exact (abs_sin_sub_sin_le _ _).trans hθ_diff

/-! ### Block Encoding Action and Exact Amplitude Amplification of Block-Encoded Outputs -/

/-- Exact action of a `(ζ, ℓ)` block encoding `U` of `A` on `padState hn (realToComplexVec b)`:
the top `n` amplitudes equal `(A b)_i / ζ`, and the ancilla-0 measurement probability is
`‖A b‖² / ζ²`. -/
theorem blockEncoding_padState_measureProb {n ℓ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {ζ : ℝ} {U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ}
    (hU : IsBlockEncoding A ζ ℓ U) (b : EuclideanSpace ℝ (Fin n)) :
    ∃ hn : n ≤ 2 ^ ℓ,
      (∀ i : Fin n,
        (Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1
          (padState hn (realToComplexVec b))).ofLp (Fin.castLE hn i) =
          (((Matrix.toEuclideanLin A b).ofLp i / ζ : ℝ) : ℂ)) ∧
      measureProb (Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1
        (padState hn (realToComplexVec b))) (ancillaZeroSet hn) =
        (‖Matrix.toEuclideanLin A b‖ / ζ) ^ 2 := by
  rcases hU with ⟨_, hζ, hn, hblk⟩
  have htop : ∀ i : Fin n,
      (Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1
        (padState hn (realToComplexVec b))).ofLp (Fin.castLE hn i) =
        (((Matrix.toEuclideanLin A b).ofLp i / ζ : ℝ) : ℂ) := by
    intro i
    change (U.1.mulVec (padState hn (realToComplexVec b)).ofLp) (Fin.castLE hn i) = _
    rw [Matrix.mulVec, dotProduct]
    have hfilt : ∑ k : Fin (2 ^ ℓ),
          U.1 (Fin.castLE hn i) k * (padState hn (realToComplexVec b)).ofLp k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ ℓ) ↦ k.val < n),
          U.1 (Fin.castLE hn i) k * (padState hn (realToComplexVec b)).ofLp k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      have hnot : ¬ k.val < n := by simpa [Finset.mem_filter] using hk
      simp [padState, hnot]
    rw [hfilt]
    have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ ℓ) ↦ k.val < n),
          U.1 (Fin.castLE hn i) k * (padState hn (realToComplexVec b)).ofLp k =
        ∑ j : Fin n, (((A i j / ζ : ℝ) : ℂ) * (b.ofLp j : ℂ)) := by
      symm
      refine Finset.sum_nbij (Fin.castLE hn) ?_ ?_ ?_ ?_
      · intro j _; simp [Finset.mem_filter, Fin.castLE]
      · intro a _ b' _ h; exact Fin.castLE_injective hn h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro j _
        rw [hblk i j]
        simp [padState, realToComplexVec_ofLp]
    rw [hbij]
    have hAb : (Matrix.toEuclideanLin A b).ofLp i = ∑ j : Fin n, A i j * b.ofLp j := by
      rw [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct]
    rw [hAb, Finset.sum_div]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hn, htop, ?_⟩
  unfold measureProb ancillaZeroSet
  rw [Finset.sum_image fun a _ b' _ h ↦ Fin.castLE_injective hn h,
    div_pow, EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [htop i, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos hζ, div_pow]

/-- Apply exact amplitude amplification to a block-encoded output `M b` (`M b ≠ 0`), preparing
`ancillaZeroEmbed (padState hn (normalizedRealState (M b)))` in `r ≤ ⌈π / (4 ‖M b‖ / α)⌉₊`
Grover rounds. -/
theorem amplify_blockEncoding_output {n ℓ : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ}
    (hU : IsBlockEncoding M α ℓ U) {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1)
    (hMb : Matrix.toEuclideanLin M b ≠ 0) :
    ∃ (hn : n ≤ 2 ^ ℓ) (r : ℕ) (ψ' : EuclideanSpace ℂ (Bool × Fin (2 ^ ℓ)))
      (W : Matrix.unitaryGroup (Bool × Fin (2 ^ ℓ)) ℂ),
      r ≤ ⌈Real.pi / (4 * (‖Matrix.toEuclideanLin M b‖ / α))⌉₊ ∧
      ‖ψ'‖ = 1 ∧
      Matrix.toEuclideanCLM (n := Bool × Fin (2 ^ ℓ)) (𝕜 := ℂ) W.1 ψ' =
        ancillaZeroEmbed (padState hn (normalizedRealState (Matrix.toEuclideanLin M b))) := by
  rcases blockEncoding_padState_measureProb hU b with ⟨hn, _, hprob⟩
  have hα_pos : 0 < α := hU.2.1
  set v : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin M b
  set a : ℝ := ‖v‖ / α
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hMb
  have ha0 : 0 < a := div_pos hv_pos hα_pos
  have ha1 : a ≤ 1 := by
    have hle := norm_toEuclideanLin_le M b
    rw [hb, mul_one] at hle
    exact (div_le_one hα_pos).mpr (hle.trans hU.opNorm_le)
  set G : EuclideanSpace ℂ (Fin (2 ^ ℓ)) := padState hn (normalizedRealState v)
  have hG_norm : ‖G‖ = 1 := by
    rw [norm_padState, norm_normalizedRealState hMb]
  let ϕ : EuclideanSpace ℂ (Fin (2 ^ ℓ)) :=
    Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1 (padState hn (realToComplexVec b))
  have hϕ_norm : ‖ϕ‖ = 1 := by
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U.1).mp U.2, norm_padState,
      norm_realToComplexVec, hb]
  by_cases ha_eq : a = 1
  · refine ⟨hn, 0, ancillaZeroEmbed G, 1, Nat.zero_le _, by rw [norm_ancillaZeroEmbed, hG_norm], ?_⟩
    ext p
    change ((1 : Matrix (Bool × Fin (2 ^ ℓ)) (Bool × Fin (2 ^ ℓ)) ℂ).mulVec
      (ancillaZeroEmbed G).ofLp) p = _
    rw [Matrix.one_mulVec]
  · have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha_eq
    have hrem_pos : 0 < 1 - a ^ 2 := by nlinarith
    let tail : EuclideanSpace ℂ (Fin (2 ^ ℓ)) :=
      WithLp.toLp 2 fun k ↦ if k.val < n then 0 else ϕ.ofLp k
    have htail_sq : ‖tail‖ ^ 2 = 1 - a ^ 2 := by
      have hcompl := measureProb_compl ϕ (ancillaZeroSet hn)
      rw [hϕ_norm, one_pow, hprob] at hcompl
      have heq : ‖tail‖ ^ 2 = measureProb ϕ (ancillaZeroSet hn)ᶜ := by
        rw [EuclideanSpace.norm_sq_eq]
        unfold measureProb
        have hsub : ∑ k : Fin (2 ^ ℓ), ‖tail.ofLp k‖ ^ 2 =
            ∑ k ∈ (ancillaZeroSet hn)ᶜ, ‖tail.ofLp k‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
          have hmem : k ∈ ancillaZeroSet hn := by simpa using hk
          rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
          simp [tail, i.isLt]
        rw [hsub]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hnot : ¬ k.val < n := fun hlt ↦ by
          have hmem : k ∈ ancillaZeroSet hn :=
            Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
          exact (Finset.mem_compl.mp hk) hmem
        simp [tail, hnot]
      rw [heq, hcompl]
    have htail_norm : ‖tail‖ = Real.sqrt (1 - a ^ 2) := by
      rw [← htail_sq, Real.sqrt_sq (norm_nonneg _)]
    have htail_pos : 0 < ‖tail‖ := by rw [htail_norm]; exact Real.sqrt_pos.mpr hrem_pos
    let B : EuclideanSpace ℂ (Fin (2 ^ ℓ)) := ((‖tail‖⁻¹ : ℝ) : ℂ) • tail
    have hB_norm : ‖B‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htail_pos),
        inv_mul_cancel₀ (ne_of_gt htail_pos)]
    have horth : inner ℂ G B = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.val < n
      · simp [B, tail, hk]
      · simp [G, padState, hk]
    rcases exists_exact_amp_amp hG_norm hB_norm horth ha0 ha1 with ⟨r, ψ', W, hr, hψ', hW⟩
    exact ⟨hn, r, ψ', W, hr, hψ', hW⟩

end Papers.arxiv_1908_06720
