module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian-Horia Vasilescu, "Quaternionic
   Regularity via Analytic Functional Calculus", arXiv:1905.13051 (v1),
   https://arxiv.org/abs/1905.13051. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_13051.RightSliceRegular
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Spectrum of a Quaternion, $\mathbb{M}$-Valued Cauchy Kernel, and Spectral Projections

This module formalizes Section 3 of Florian-Horia Vasilescu, *Quaternionic Regularity via Analytic
Functional Calculus* (`arXiv:1905.13051v1`):

1. **Spectrum and resolvent of a quaternion (`Remark 1`, `\label{spectrum}`)**:
   The eigenvalues $s_\pm(q) = \mathrm{Re}(q) \pm i \|\mathrm{Im}(q)\|$ (`quatEigenvalPlus`,
   `quatEigenvalMinus`), equality of `spectrum ℂ (ComplexQuaternion.ofQuat q)` with
   `{s_+(q), s_-(q)}` (`spectrum_ofQuat_eq`), the explicit quadratic resolvent formula
   $(\zeta - q)^{-1} = (\zeta^2 - 2\zeta \mathrm{Re}(q) + \|q\|^2)^{-1} (\zeta - q^*)$, and the
   slice image $A_{\mathfrak{s}} = \tau_{\mathfrak{s}}(A)$.
2. **$\mathbb{M}$-valued Cauchy kernel (`Definition 1`, `\label{MCauchy}`; `Example 2`,
   `\label{SliceregCk}`)**:
   Spectral-idempotent decomposition $(\zeta - \iota_{\mathfrak{s}}(w))^{-1} =
   (\zeta - w)^{-1}\iota_+(\mathfrak{s}) + (\zeta - \bar{w})^{-1}\iota_-(\mathfrak{s})$ and
   right slice regularity of $q \mapsto (\zeta - q)^{-1}$ away from $\zeta$.
3. **Left multiplication $L_q$, spectral idempotents, and Lemma 1 (`Remark 2`, `\label{eigenval}`;
   `Lemma 1`, `\label{spproj}`)**:
   The left multiplication operator $L_q \in \mathcal{B}(\mathbb{M})$, the commuting spectral
   idempotents $\iota_\pm(\mathfrak{s}) = \frac{1}{2}(1 \mp i \mathfrak{s})$, the direct sum
   decomposition $\mathbb{M} = \iota_+(\mathfrak{s})\mathbb{H} \oplus
   \iota_-(\mathfrak{s})\mathbb{H}$, the eigenvector identities
   $q \iota_\pm(\mathfrak{s}_{\tilde{q}}) h = s_\pm(q) \iota_\pm(\mathfrak{s}_{\tilde{q}}) h$,
   and the contour-integral derivation of the spectral projections
   $P_\pm(q) a = \iota_\pm(\mathfrak{s}_{\tilde{q}}) a$ (`Lemma 1`).
-/

@[expose] public section

open Filter Set Topology Complex
open scoped Quaternion Real

namespace Papers.arxiv_1905_13051

/-! ### 1. Spectrum and Resolvent of a Quaternion (`Remark 1`, `\label{spectrum}`) -/

section Spectrum

/-- Upper eigenvalue $s_+(q) = \mathrm{Re}(q) + i \|\mathrm{Im}(q)\| \in \mathbb{C}$ of a
quaternion $q \in \mathbb{H}$ (`Remark 1(1)`, `\label{spectrum}`). -/
noncomputable def quatEigenvalPlus (q : ℍ) : ℂ :=
  ⟨q.re, ‖q.im‖⟩

theorem quatEigenvalPlus_def (q : ℍ) :
    quatEigenvalPlus q = ⟨q.re, ‖q.im‖⟩ :=
  rfl

/-- Lower eigenvalue $s_-(q) = \mathrm{Re}(q) - i \|\mathrm{Im}(q)\| \in \mathbb{C}$ of a
quaternion $q \in \mathbb{H}$ (`Remark 1(1)`, `\label{spectrum}`). -/
noncomputable def quatEigenvalMinus (q : ℍ) : ℂ :=
  ⟨q.re, -‖q.im‖⟩

theorem quatEigenvalMinus_def (q : ℍ) :
    quatEigenvalMinus q = ⟨q.re, -‖q.im‖⟩ :=
  rfl

/-- Spectrum $\sigma(q) = \{s_+(q), s_-(q)\} \subseteq \mathbb{C}$ of a quaternion
$q \in \mathbb{H}$ as an element of $\mathbb{M}$ (`Remark 1(1)`, `\label{spectrum}`). -/
noncomputable def quatSpectrum (q : ℍ) : Set ℂ :=
  {quatEigenvalPlus q, quatEigenvalMinus q}

theorem quatSpectrum_def (q : ℍ) :
    quatSpectrum q = {quatEigenvalPlus q, quatEigenvalMinus q} :=
  rfl

@[simp, grind =]
theorem mem_quatSpectrum_iff {q : ℍ} {c : ℂ} :
    c ∈ quatSpectrum q ↔ c = quatEigenvalPlus q ∨ c = quatEigenvalMinus q :=
  Iff.rfl

@[simp, grind =]
theorem star_quatEigenvalPlus (q : ℍ) :
    star (quatEigenvalPlus q) = quatEigenvalMinus q := by
  refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus, quatEigenvalMinus]

@[simp, grind =]
theorem star_quatEigenvalMinus (q : ℍ) :
    star (quatEigenvalMinus q) = quatEigenvalPlus q := by
  refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus, quatEigenvalMinus]

theorem quatEigenvalPlus_mem_quatSpectrum (q : ℍ) :
    quatEigenvalPlus q ∈ quatSpectrum q :=
  Or.inl rfl

theorem quatEigenvalMinus_mem_quatSpectrum (q : ℍ) :
    quatEigenvalMinus q ∈ quatSpectrum q :=
  Or.inr rfl

theorem quatEigenvalPlus_eq_quatEigenvalMinus_iff (q : ℍ) :
    quatEigenvalPlus q = quatEigenvalMinus q ↔ q.im = 0 := by
  simp only [quatEigenvalPlus, quatEigenvalMinus, Complex.ext_iff, true_and,
    eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, norm_eq_zero]

theorem quatEigenvalPlus_ne_quatEigenvalMinus {q : ℍ} (hq : q.im ≠ 0) :
    quatEigenvalPlus q ≠ quatEigenvalMinus q :=
  mt (quatEigenvalPlus_eq_quatEigenvalMinus_iff q).mp hq

theorem quatSpectrum_of_im_eq_zero {q : ℍ} (hq : q.im = 0) :
    quatSpectrum q = {(q.re : ℂ)} := by
  have hp : quatEigenvalPlus q = (q.re : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus, hq]
  have hm : quatEigenvalMinus q = (q.re : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalMinus, hq]
  simp [quatSpectrum, hp, hm]

theorem isCompact_quatSpectrum (q : ℍ) : IsCompact (quatSpectrum q) :=
  isCompact_singleton.insert _

/-- Characteristic quadratic polynomial
$P_q(\zeta) = \zeta^2 - 2\zeta\,\mathrm{Re}(q) + \|q\|^2 \in \mathbb{C}$ of a quaternion
$q \in \mathbb{H}$ (`Remark 1(1)`, `\label{spectrum}`). -/
noncomputable def quatCharPoly (q : ℍ) (c : ℂ) : ℂ :=
  c ^ 2 - 2 * c * (q.re : ℂ) + ((‖q‖ ^ 2 : ℝ) : ℂ)

theorem quatCharPoly_eq_mul (q : ℍ) (c : ℂ) :
    quatCharPoly q c = (c - quatEigenvalPlus q) * (c - quatEigenvalMinus q) := by
  have hnorm : ‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2 := by
    simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.im]
    norm_num
    ring
  refine Complex.ext ?_ ?_ <;>
    simp [quatCharPoly, quatEigenvalPlus, quatEigenvalMinus, hnorm, sq] <;> ring

theorem quatCharPoly_eq_zero_iff (q : ℍ) (c : ℂ) :
    quatCharPoly q c = 0 ↔ c ∈ quatSpectrum q := by
  rw [quatCharPoly_eq_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero, mem_quatSpectrum_iff]

/-- Key quadratic factorization in $\mathbb{M}$ (`Remark 1(1)`):
$(\lambda - q^*)(\lambda - q) = \lambda^2 - 2\lambda\,\mathrm{Re}(q) + \|q\|^2 \in \mathbb{C}$. -/
theorem charPoly_factor_left (c : ℂ) (q : ℍ) :
    (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q)) *
      (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q) =
      algebraMap ℂ ComplexQuaternion (quatCharPoly q c) := by
  have hcomm := Algebra.commutes c (ComplexQuaternion.ofQuat q)
  have hadd : ComplexQuaternion.ofQuat (star q) + ComplexQuaternion.ofQuat q =
      algebraMap ℂ ComplexQuaternion (2 * (q.re : ℂ)) := by
    have hre : (q.re : ℍ) = (2 : ℝ)⁻¹ • (q + star q) := quat_re_eq_half_add_star q
    have h2 : q + star q = (q.re : ℍ) + (q.re : ℍ) := by
      rw [← two_smul ℝ, hre, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    rw [← ofQuat_add, add_comm, h2, ofQuat_add,
      ← ComplexQuaternion.algebraMap_real_eq_ofQuat,
      IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion, ← map_add, two_mul]
    rfl
  have hmul : ComplexQuaternion.ofQuat (star q) * ComplexQuaternion.ofQuat q =
      algebraMap ℂ ComplexQuaternion ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    rw [← ofQuat_mul, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, ← sq, ← ComplexQuaternion.algebraMap_real_eq_ofQuat,
      IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion]
    rfl
  calc (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q)) *
        (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q)
      = algebraMap ℂ ComplexQuaternion c * algebraMap ℂ ComplexQuaternion c -
          algebraMap ℂ ComplexQuaternion c * ComplexQuaternion.ofQuat q -
          ComplexQuaternion.ofQuat (star q) * algebraMap ℂ ComplexQuaternion c +
          ComplexQuaternion.ofQuat (star q) * ComplexQuaternion.ofQuat q := by noncomm_ring
    _ = algebraMap ℂ ComplexQuaternion (c ^ 2) -
          (ComplexQuaternion.ofQuat (star q) + ComplexQuaternion.ofQuat q) *
            algebraMap ℂ ComplexQuaternion c +
          ComplexQuaternion.ofQuat (star q) * ComplexQuaternion.ofQuat q := by
        rw [sq, map_mul, hcomm]
        noncomm_ring
    _ = algebraMap ℂ ComplexQuaternion (quatCharPoly q c) := by
        rw [hadd, hmul, ← map_mul, ← map_sub, ← map_add]
        congr 1
        simp only [quatCharPoly]
        ring

theorem charPoly_factor_right (c : ℂ) (q : ℍ) :
    (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q) *
      (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q)) =
      algebraMap ℂ ComplexQuaternion (quatCharPoly q c) := by
  have h := charPoly_factor_left c (star q)
  have hnorm : ‖star q‖ = ‖q‖ := norm_star q
  have hcp : quatCharPoly (star q) c = quatCharPoly q c := by
    simp [quatCharPoly, hnorm]
  rwa [star_star, hcp] at h

/-- **Remark 1(1) (`\label{spectrum}`)**: for $\lambda \in \mathbb{C}$ and $q \in \mathbb{H}$,
$\lambda - q \in \mathbb{M}$ is a unit if and only if $\lambda \notin \sigma(q)$. -/
theorem isUnit_algebraMap_sub_ofQuat_iff (c : ℂ) (q : ℍ) :
    IsUnit (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q) ↔
      c ∉ quatSpectrum q := by
  have : Nontrivial ComplexQuaternion :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun x : ℍ ↦ x.re) (congrArg ComplexQuaternion.re h))⟩⟩
  constructor
  · rintro ⟨u, hu⟩ hc
    have h0 : quatCharPoly q c = 0 := (quatCharPoly_eq_zero_iff q c).mpr hc
    have hfac := charPoly_factor_left c q
    rw [← hu, h0, map_zero] at hfac
    have hzero : (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q)) = 0 := by
      have hmul := congrArg (fun x ↦ x * (↑u⁻¹ : ComplexQuaternion)) hfac
      simpa [mul_assoc] using hmul
    have hq : ComplexQuaternion.ofQuat (star q) = algebraMap ℂ ComplexQuaternion c :=
      (sub_eq_zero.mp hzero).symm
    have him : (ComplexQuaternion.ofQuat (star q)).im =
        (algebraMap ℂ ComplexQuaternion c).im := congrArg ComplexQuaternion.im hq
    simp only [ComplexQuaternion.ofQuat_im, ComplexQuaternion.algebraMap_complex_im] at him
    have hc_im : c.im = 0 := by
      have := congrArg (fun x : ℍ ↦ x.re) him
      simpa using this.symm
    have hcre : ComplexQuaternion.ofQuat (star q) = ComplexQuaternion.ofQuat (c.re : ℍ) := by
      rw [hq]
      apply ComplexQuaternion.ext <;> simp [hc_im]
    have hstarq : star q = (c.re : ℍ) := ComplexQuaternion.ofQuat_injective hcre
    have hq_real : q = (c.re : ℍ) := by
      simpa using congrArg Star.star hstarq
    have hcp1 : quatCharPoly q c = (c - (c.re : ℂ)) ^ 2 := by
      simp [quatCharPoly, hq_real, Real.norm_eq_abs, sq_abs]
      ring
    have hceq : c = (c.re : ℂ) := sub_eq_zero.mp (sq_eq_zero_iff.mp (hcp1.symm.trans h0))
    have hu0 : (u : ComplexQuaternion) = 0 := by
      rw [hu, hq_real, hceq, ← ComplexQuaternion.algebraMap_real_eq_ofQuat,
        IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion]
      exact sub_self _
    exact u.ne_zero hu0
  · intro hc
    have hne : quatCharPoly q c ≠ 0 := mt (quatCharPoly_eq_zero_iff q c).mp hc
    let invElem : ComplexQuaternion :=
      (quatCharPoly q c)⁻¹ •
        (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q))
    refine ⟨⟨algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q, invElem, ?_, ?_⟩, rfl⟩
    · simp only [invElem, mul_smul_comm]
      rw [charPoly_factor_right, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hne, map_one]
    · simp only [invElem, smul_mul_assoc]
      rw [charPoly_factor_left, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hne, map_one]

/-- **Remark 1(1) (`\label{spectrum}`)**: the complex Banach-algebra spectrum of
$\mathrm{ofQuat}(q) \in \mathbb{M}$ equals $\sigma(q) = \{s_+(q), s_-(q)\}$. -/
theorem spectrum_ofQuat_eq (q : ℍ) :
    spectrum ℂ (ComplexQuaternion.ofQuat q) = quatSpectrum q := by
  ext c
  rw [spectrum.mem_iff, isUnit_algebraMap_sub_ofQuat_iff, not_not]

/-- **Remark 1(1)–(2) (`\label{spectrum}`)**: explicit formula for the resolvent
$(\zeta - q)^{-1}$ for $\zeta \notin \sigma(q)$. -/
theorem resolvent_ofQuat_eq (q : ℍ) {c : ℂ} (hc : c ∉ quatSpectrum q) :
    resolvent (ComplexQuaternion.ofQuat q) c =
      (quatCharPoly q c)⁻¹ •
        (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q)) := by
  have hne : quatCharPoly q c ≠ 0 := mt (quatCharPoly_eq_zero_iff q c).mp hc
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_sub_ofQuat_iff c q).mpr hc
  rw [resolvent, ← hu, Ring.inverse_unit]
  apply (Units.mul_right_inj u).mp
  rw [Units.mul_inv]
  have hu' : (u : ComplexQuaternion) =
      algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q := hu
  rw [hu', mul_smul_comm, charPoly_factor_right, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ hne, map_one]

/-- **Remark 1(3) (`\label{spectrum}`)**: two quaternions have the same spectrum iff they have
the same real part and the same norm of their imaginary parts (i.e. lie on the same axial
$2$-sphere). -/
theorem quatSpectrum_eq_iff (x y : ℍ) :
    quatSpectrum x = quatSpectrum y ↔ x.re = y.re ∧ ‖x.im‖ = ‖y.im‖ := by
  constructor
  · intro h
    have hmem : quatEigenvalPlus x ∈ quatSpectrum y := h ▸ quatEigenvalPlus_mem_quatSpectrum x
    rcases hmem with h1 | h1
    · exact ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
    · have hre : x.re = y.re := congrArg Complex.re h1
      have him : ‖x.im‖ = -‖y.im‖ := congrArg Complex.im h1
      have h0x : ‖x.im‖ = 0 := by linarith [norm_nonneg x.im, norm_nonneg y.im]
      have h0y : ‖y.im‖ = 0 := by linarith [norm_nonneg x.im, norm_nonneg y.im]
      exact ⟨hre, h0x.trans h0y.symm⟩
  · rintro ⟨hre, him⟩
    have hp : quatEigenvalPlus x = quatEigenvalPlus y := by
      refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus, hre, him]
    have hm : quatEigenvalMinus x = quatEigenvalMinus y := by
      refine Complex.ext ?_ ?_ <;> simp [quatEigenvalMinus, hre, him]
    simp [quatSpectrum, hp, hm]

theorem quatSpectrum_eq_iff_mem_sAxialSphere (x y : ℍ) :
    quatSpectrum x = quatSpectrum y ↔ y ∈ Quaternion.sAxialSphere x := by
  rw [quatSpectrum_eq_iff, Quaternion.mem_sAxialSphere_iff_re_eq_and_norm_im_eq]
  tauto

/-- **Remark 1(4) (`\label{spectrum}`)**: for $u, v \in \mathbb{R}$ and $\mathfrak{s} \in
\mathbb{S}$, $\sigma(u + v\mathfrak{s}) = \{u + iv, u - iv\}$. -/
theorem quatSpectrum_sliceEmbed {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) (z : ℂ) :
    quatSpectrum (Quaternion.sliceEmbed s z) = {z, star z} := by
  have hs_re : s.re = 0 := Quaternion.re_eq_zero_of_mem_imaginaryUnitSphere hs
  have hre : (Quaternion.sliceEmbed s z).re = z.re := by
    change ((z.re : ℍ) + z.im • s).re = z.re
    simp [hs_re]
  have him : ‖(Quaternion.sliceEmbed s z).im‖ = |z.im| := by
    have him_eq : (Quaternion.sliceEmbed s z).im = z.im • s := by
      ext <;> simp [Quaternion.sliceEmbed_def, hs_re]
    rw [him_eq, norm_smul, Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere hs, mul_one,
      Real.norm_eq_abs]
  ext w
  simp only [mem_quatSpectrum_iff, mem_insert_iff, mem_singleton_iff, Complex.ext_iff,
    quatEigenvalPlus, quatEigenvalMinus, hre, him]
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  · rw [abs_of_nonpos hz, neg_neg]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
    tauto

/-- Slice image $A_{\mathfrak{s}} = \tau_{\mathfrak{s}}(A) = \{x + y\mathfrak{s} \mid x + iy \in
A\} \subseteq \mathbb{H}$ (`Remark 1(5)`, equation `\eqref{embedA}`). -/
def sliceImage (s : ℍ) (A : Set ℂ) : Set ℍ :=
  Quaternion.sliceEmbed s '' A

theorem sliceImage_def (s : ℍ) (A : Set ℂ) :
    sliceImage s A = Quaternion.sliceEmbed s '' A :=
  rfl

@[simp, grind =]
theorem mem_sliceImage_iff {s : ℍ} {A : Set ℂ} {q : ℍ} :
    q ∈ sliceImage s A ↔ ∃ z ∈ A, Quaternion.sliceEmbed s z = q :=
  Iff.rfl

theorem sliceEmbed_mem_sliceImage {s : ℍ} {A : Set ℂ} {z : ℂ} (hz : z ∈ A) :
    Quaternion.sliceEmbed s z ∈ sliceImage s A :=
  ⟨z, hz, rfl⟩

end Spectrum

/-! ### 2. $\mathbb{M}$-Valued Cauchy Kernel (`Definition 1`, `\label{MCauchy}`;
`Example 2`, `\label{SliceregCk}`) -/

section CauchyKernel

/-- **Definition 1 (`\label{MCauchy}`)**: the $\mathbb{M}$-valued Cauchy kernel
$(\zeta, q) \mapsto (\zeta - q)^{-1} \in \mathbb{M}$. -/
noncomputable def quatCauchyKernel (c : ℂ) (q : ℍ) : ComplexQuaternion :=
  resolvent (ComplexQuaternion.ofQuat q) c

theorem quatCauchyKernel_def (c : ℂ) (q : ℍ) :
    quatCauchyKernel c q = resolvent (ComplexQuaternion.ofQuat q) c :=
  rfl

/-- Spectral idempotent $\iota_+(\mathfrak{s}) = \frac{1}{2}(1 - i\mathfrak{s}) \in \mathbb{M}$
for $\mathfrak{s} \in \mathbb{S}$ (`Remark 2(2)`, `\label{eigenval}`). -/
noncomputable def spectralIdemPlus (s : ℍ) : ComplexQuaternion :=
  (2 : ℂ)⁻¹ • (1 - Complex.I • ComplexQuaternion.ofQuat s)

theorem spectralIdemPlus_def (s : ℍ) :
    spectralIdemPlus s = (2 : ℂ)⁻¹ • (1 - Complex.I • ComplexQuaternion.ofQuat s) :=
  rfl

/-- Spectral idempotent $\iota_-(\mathfrak{s}) = \frac{1}{2}(1 + i\mathfrak{s}) \in \mathbb{M}$
for $\mathfrak{s} \in \mathbb{S}$ (`Remark 2(2)`, `\label{eigenval}`). -/
noncomputable def spectralIdemMinus (s : ℍ) : ComplexQuaternion :=
  (2 : ℂ)⁻¹ • (1 + Complex.I • ComplexQuaternion.ofQuat s)

theorem spectralIdemMinus_def (s : ℍ) :
    spectralIdemMinus s = (2 : ℂ)⁻¹ • (1 + Complex.I • ComplexQuaternion.ofQuat s) :=
  rfl

theorem spectralIdemPlus_add_spectralIdemMinus (s : ℍ) :
    spectralIdemPlus s + spectralIdemMinus s = 1 := by
  simp only [spectralIdemPlus, spectralIdemMinus, ← smul_add]
  have h1 : (1 - Complex.I • ComplexQuaternion.ofQuat s) +
      (1 + Complex.I • ComplexQuaternion.ofQuat s) = (2 : ℂ) • (1 : ComplexQuaternion) := by
    rw [two_smul]
    abel
  rw [h1, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

theorem spectralIdemPlus_mul_spectralIdemMinus {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) :
    spectralIdemPlus s * spectralIdemMinus s = 0 := by
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs, ofQuat_neg,
      ofQuat_one]
  simp only [spectralIdemPlus, spectralIdemMinus, smul_mul_assoc, mul_smul_comm]
  have h1 : (1 - Complex.I • ComplexQuaternion.ofQuat s) *
      (1 + Complex.I • ComplexQuaternion.ofQuat s) = 0 := by
    calc (1 - Complex.I • ComplexQuaternion.ofQuat s) *
          (1 + Complex.I • ComplexQuaternion.ofQuat s)
        = 1 + Complex.I • ComplexQuaternion.ofQuat s - Complex.I • ComplexQuaternion.ofQuat s -
            (Complex.I • ComplexQuaternion.ofQuat s) *
              (Complex.I • ComplexQuaternion.ofQuat s) := by
          rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
          abel_nf
      _ = 1 - (Complex.I * Complex.I) •
            (ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s) := by
          rw [add_sub_cancel_right, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 0 := by
          rw [Complex.I_mul_I, hs2]
          norm_num
  rw [h1, smul_zero, smul_zero]

theorem spectralIdemMinus_mul_spectralIdemPlus {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) :
    spectralIdemMinus s * spectralIdemPlus s = 0 := by
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs, ofQuat_neg,
      ofQuat_one]
  simp only [spectralIdemPlus, spectralIdemMinus, smul_mul_assoc, mul_smul_comm]
  have h1 : (1 + Complex.I • ComplexQuaternion.ofQuat s) *
      (1 - Complex.I • ComplexQuaternion.ofQuat s) = 0 := by
    calc (1 + Complex.I • ComplexQuaternion.ofQuat s) *
          (1 - Complex.I • ComplexQuaternion.ofQuat s)
        = 1 - Complex.I • ComplexQuaternion.ofQuat s + Complex.I • ComplexQuaternion.ofQuat s -
            (Complex.I • ComplexQuaternion.ofQuat s) *
              (Complex.I • ComplexQuaternion.ofQuat s) := by
          rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]
          abel_nf
      _ = 1 - (Complex.I * Complex.I) •
            (ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s) := by
          rw [sub_add_cancel, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 0 := by
          rw [Complex.I_mul_I, hs2]
          norm_num
  rw [h1, smul_zero, smul_zero]

theorem spectralIdemPlus_mul_self {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) :
    spectralIdemPlus s * spectralIdemPlus s = spectralIdemPlus s := by
  have hsum := congrArg (fun x ↦ spectralIdemPlus s * x) (spectralIdemPlus_add_spectralIdemMinus s)
  rw [mul_add, mul_one, spectralIdemPlus_mul_spectralIdemMinus hs, add_zero] at hsum
  exact hsum

theorem spectralIdemMinus_mul_self {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) :
    spectralIdemMinus s * spectralIdemMinus s = spectralIdemMinus s := by
  have hsum := congrArg (fun x ↦ x * spectralIdemMinus s) (spectralIdemPlus_add_spectralIdemMinus s)
  rw [add_mul, one_mul, spectralIdemPlus_mul_spectralIdemMinus hs, zero_add] at hsum
  exact hsum

theorem spectralIdemPlus_mul_ofQuat {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) :
    spectralIdemPlus s * ComplexQuaternion.ofQuat s = Complex.I • spectralIdemPlus s := by
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs, ofQuat_neg,
      ofQuat_one]
  unfold spectralIdemPlus
  rw [smul_mul_assoc, smul_smul, mul_comm Complex.I (2 : ℂ)⁻¹, ← smul_smul]
  congr 1
  rw [sub_mul, one_mul, smul_mul_assoc, hs2, smul_neg, sub_neg_eq_add, smul_sub,
    smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

theorem spectralIdemMinus_mul_ofQuat {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) :
    spectralIdemMinus s * ComplexQuaternion.ofQuat s = (-Complex.I) • spectralIdemMinus s := by
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs, ofQuat_neg,
      ofQuat_one]
  unfold spectralIdemMinus
  rw [smul_mul_assoc, smul_smul, mul_comm (-Complex.I) (2 : ℂ)⁻¹, ← smul_smul]
  congr 1
  rw [add_mul, one_mul, smul_mul_assoc, hs2, smul_neg, ← sub_eq_add_neg, smul_add,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, add_comm, neg_smul, ← sub_eq_add_neg]

theorem ofQuat_mul_spectralIdemPlus {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) :
    ComplexQuaternion.ofQuat s * spectralIdemPlus s = Complex.I • spectralIdemPlus s := by
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs, ofQuat_neg,
      ofQuat_one]
  unfold spectralIdemPlus
  rw [mul_smul_comm, smul_smul, mul_comm Complex.I (2 : ℂ)⁻¹, ← smul_smul]
  congr 1
  rw [mul_sub, mul_one, mul_smul_comm, hs2, smul_neg, sub_neg_eq_add, smul_sub,
    smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

theorem ofQuat_mul_spectralIdemMinus {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) :
    ComplexQuaternion.ofQuat s * spectralIdemMinus s = (-Complex.I) • spectralIdemMinus s := by
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs, ofQuat_neg,
      ofQuat_one]
  unfold spectralIdemMinus
  rw [mul_smul_comm, smul_smul, mul_comm (-Complex.I) (2 : ℂ)⁻¹, ← smul_smul]
  congr 1
  rw [mul_add, mul_one, mul_smul_comm, hs2, smul_neg, ← sub_eq_add_neg, smul_add,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, add_comm, neg_smul, ← sub_eq_add_neg]

/-- Spectral splitting of a slice point $\iota_{\mathfrak{s}}(w) = w \, \iota_+(\mathfrak{s}) +
\bar{w} \, \iota_-(\mathfrak{s})$ for $\mathfrak{s} \in \mathbb{S}$ and $w \in \mathbb{C}$. -/
theorem ofQuat_sliceEmbed_eq_spectralIdem (s : ℍ) (w : ℂ) :
    ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s w) =
      w • spectralIdemPlus s + star w • spectralIdemMinus s := by
  have hse : Quaternion.sliceEmbed s w = (w.re : ℍ) + w.im • s := rfl
  rw [hse, ofQuat_add, ofQuat_rsmul]
  simp only [spectralIdemPlus, spectralIdemMinus,
    ← ComplexQuaternion.algebraMap_real_eq_ofQuat,
    IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion, Algebra.smul_def]
  have h1 : (w.re : ℂ) = w * (2 : ℂ)⁻¹ + star w * (2 : ℂ)⁻¹ := by
    (refine Complex.ext ?_ ?_ <;> simp); ring
  have h2 : (w.im : ℂ) = -(w * (2 : ℂ)⁻¹ * Complex.I) + star w * (2 : ℂ)⁻¹ * Complex.I := by
    (refine Complex.ext ?_ ?_ <;> simp); ring
  change algebraMap ℂ ComplexQuaternion (w.re : ℂ) +
      algebraMap ℂ ComplexQuaternion (w.im : ℂ) * ComplexQuaternion.ofQuat s =
    algebraMap ℂ ComplexQuaternion w *
        (algebraMap ℂ ComplexQuaternion (2 : ℂ)⁻¹ *
          (1 - algebraMap ℂ ComplexQuaternion Complex.I * ComplexQuaternion.ofQuat s)) +
      algebraMap ℂ ComplexQuaternion (star w) *
        (algebraMap ℂ ComplexQuaternion (2 : ℂ)⁻¹ *
          (1 + algebraMap ℂ ComplexQuaternion Complex.I * ComplexQuaternion.ofQuat s))
  rw [h1, h2, map_add, map_add, map_neg, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
  noncomm_ring

/-- Explicit spectral-idempotent decomposition of the resolvent on any complex slice
$\iota_{\mathfrak{s}}(w)$ (`Example 2`, `\label{SliceregCk}`): for $\mathfrak{s} \in \mathbb{S}$
and $\zeta \notin \{w, \bar{w}\}$,
$$(\zeta - \iota_{\mathfrak{s}}(w))^{-1} = (\zeta - w)^{-1}\iota_+(\mathfrak{s}) +
(\zeta - \bar{w})^{-1}\iota_-(\mathfrak{s}).$$ -/
theorem resolvent_ofQuat_sliceEmbed_eq {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere)
    {c w : ℂ} (hc : c ∉ quatSpectrum (Quaternion.sliceEmbed s w)) :
    resolvent (ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s w)) c =
      (c - w)⁻¹ • spectralIdemPlus s + (c - star w)⁻¹ • spectralIdemMinus s := by
  have hc_set : c ∉ ({w, star w} : Set ℂ) := by
    rwa [quatSpectrum_sliceEmbed hs w] at hc
  have hcw : c - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hc_set (Or.inl h)
  have hcw' : c - star w ≠ 0 := sub_ne_zero.mpr fun h ↦ hc_set (Or.inr h)
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_sub_ofQuat_iff c (Quaternion.sliceEmbed s w)).mpr hc
  rw [resolvent, ← hu, Ring.inverse_unit]
  apply (Units.mul_right_inj u).mp
  rw [Units.mul_inv]
  have hu' : (u : ComplexQuaternion) =
      (c - w) • spectralIdemPlus s + (c - star w) • spectralIdemMinus s := by
    rw [hu, ofQuat_sliceEmbed_eq_spectralIdem, Algebra.algebraMap_eq_smul_one,
      ← spectralIdemPlus_add_spectralIdemMinus s, smul_add, add_sub_add_comm, ← sub_smul,
      ← sub_smul]
  rw [hu', add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hcw, one_smul, spectralIdemPlus_mul_self hs,
    smul_mul_assoc, mul_smul_comm, spectralIdemPlus_mul_spectralIdemMinus hs, smul_zero, smul_zero,
    add_zero, smul_mul_assoc, mul_smul_comm, spectralIdemMinus_mul_spectralIdemPlus hs,
    smul_zero, smul_zero, zero_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hcw', one_smul, spectralIdemMinus_mul_self hs,
    (spectralIdemPlus_add_spectralIdemMinus s).symm]

/-- **Example 2 (`\label{SliceregCk}`)**: for fixed $\zeta \in \mathbb{C}$, the $\mathbb{M}$-valued
Cauchy kernel $q \mapsto (\zeta - q)^{-1}$ is right slice regular on any open set
$V \subseteq \mathbb{H}$ on which $\zeta \in \rho(q)$ for all $q \in V$. -/
theorem isRightSliceRegularOn_quatCauchyKernel {V : Set ℍ} (hV : IsOpen V) {c : ℂ}
    (hc : ∀ q ∈ V, c ∈ resolventSet ℂ (ComplexQuaternion.ofQuat q)) :
    IsRightSliceRegularOn (quatCauchyKernel c) V := by
  intro s hs z hz
  have hV_pre : IsOpen (Quaternion.slicePreimage s V) := by
    have hfun : Quaternion.sliceEmbed s = ⇑(Quaternion.sliceEmbedCLM s) :=
      funext fun w ↦ (Quaternion.sliceEmbedCLM_apply s w).symm
    rw [Quaternion.slicePreimage_def, hfun]
    exact hV.preimage (Quaternion.sliceEmbedCLM s).continuous
  have hnot_spec : ∀ w ∈ Quaternion.slicePreimage s V,
      c ∉ quatSpectrum (Quaternion.sliceEmbed s w) := by
    intro w hw
    rw [← spectrum_ofQuat_eq]
    exact spectrum.notMem_iff.mpr (spectrum.mem_resolventSet_iff.mp (hc _ hw))
  have hcz_set : c ∉ ({z, star z} : Set ℂ) := by
    rw [← quatSpectrum_sliceEmbed hs z]
    exact hnot_spec z hz
  have hcz : c - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hcz_set (Or.inl h)
  have hcz' : c - star z ≠ 0 := sub_ne_zero.mpr fun h ↦ hcz_set (Or.inr h)
  have hd1 : HasDerivAt (fun w : ℂ ↦ (c - w)⁻¹) ((c - z) ^ 2)⁻¹ z := by
    have h := ((hasDerivAt_id z).const_sub c).inv hcz
    convert h using 1
    · ext w; simp
    · simp only [id_eq]; field_simp [hcz]
  let smulPlus : ℂ →L[ℝ] ComplexQuaternion :=
    (ContinuousLinearMap.toSpanSingleton ℂ (spectralIdemPlus s)).restrictScalars ℝ
  let f1' : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ ((c - z) ^ 2)⁻¹).restrictScalars ℝ
  have hd1R : HasFDerivAt (fun w : ℂ ↦ (c - w)⁻¹ • spectralIdemPlus s)
      (smulPlus.comp f1') z := by
    change HasFDerivAt (⇑smulPlus ∘ fun w : ℂ ↦ (c - w)⁻¹) (smulPlus.comp f1') z
    exact smulPlus.hasFDerivAt.comp z (hd1.hasFDerivAt.restrictScalars ℝ)
  have hd2_base : HasDerivAt (fun u : ℂ ↦ (c - u)⁻¹) ((c - star z) ^ 2)⁻¹ (star z) := by
    have h := ((hasDerivAt_id (star z)).const_sub c).inv hcz'
    convert h using 1
    · ext u; simp
    · simp only [id_eq]; field_simp [hcz']
  let starCLM : ℂ →L[ℝ] ℂ := (starL' ℝ : ℂ ≃L[ℝ] ℂ)
  have hstar_fderiv : HasFDerivAt star starCLM z :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).hasFDerivAt
  let f2_base' : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ ((c - star z) ^ 2)⁻¹).restrictScalars ℝ
  have hd2C : HasFDerivAt (fun w : ℂ ↦ (c - star w)⁻¹)
      (f2_base'.comp starCLM) z :=
    (hd2_base.hasFDerivAt.restrictScalars ℝ).comp z hstar_fderiv
  let smulMinus : ℂ →L[ℝ] ComplexQuaternion :=
    (ContinuousLinearMap.toSpanSingleton ℂ (spectralIdemMinus s)).restrictScalars ℝ
  have hd2R : HasFDerivAt (fun w : ℂ ↦ (c - star w)⁻¹ • spectralIdemMinus s)
      (smulMinus.comp (f2_base'.comp starCLM)) z := by
    change HasFDerivAt (⇑smulMinus ∘ fun w : ℂ ↦ (c - star w)⁻¹)
      (smulMinus.comp (f2_base'.comp starCLM)) z
    exact smulMinus.hasFDerivAt.comp z hd2C
  let b : ComplexQuaternion :=
    ((c - z) ^ 2)⁻¹ • spectralIdemPlus s + ((c - star z) ^ 2)⁻¹ • spectralIdemMinus s
  have hsum := hd1R.add hd2R
  have hclm :
      (smulPlus.comp f1') + (smulMinus.comp (f2_base'.comp starCLM)) =
      sliceLeftMulCLM s b := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [smulPlus, smulMinus, f1', f2_base', starCLM, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, starL'_apply,
      smul_eq_mul, sliceLeftMulCLM_apply, b]
    rw [ofQuat_sliceEmbed_eq_spectralIdem s h, add_mul, mul_add, mul_add,
      smul_mul_assoc, mul_smul_comm, spectralIdemPlus_mul_self hs, smul_smul,
      smul_mul_assoc, mul_smul_comm, spectralIdemPlus_mul_spectralIdemMinus hs,
      smul_zero, smul_zero, add_zero,
      smul_mul_assoc, mul_smul_comm, spectralIdemMinus_mul_spectralIdemPlus hs,
      smul_zero, smul_zero, zero_add,
      smul_mul_assoc, mul_smul_comm, spectralIdemMinus_mul_self hs, smul_smul]
    congr 2 <;> ring
  rw [hclm] at hsum
  have hev : (fun w : ℂ ↦ quatCauchyKernel c (Quaternion.sliceEmbed s w)) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ (c - w)⁻¹ • spectralIdemPlus s + (c - star w)⁻¹ • spectralIdemMinus s) := by
    filter_upwards [hV_pre.mem_nhds hz] with w hw
    exact resolvent_ofQuat_sliceEmbed_eq hs (hnot_spec w hw)
  exact ⟨b, hsum.congr_of_eventuallyEq hev⟩

end CauchyKernel

/-! ### 3. Left Multiplication $L_q$, Spectral Idempotents, and Lemma 1 (`Remark 2`,
`\label{eigenval}`; `Lemma 1`, `\label{spproj}`) -/

section SpectralProjections

/-- Left multiplication operator $L_q \in \mathcal{B}(\mathbb{M})$, $L_q(a) = q a$
(`Remark 2(1)`, `\label{eigenval}`). -/
noncomputable def leftMulOp (q : ℍ) : ComplexQuaternion →L[ℂ] ComplexQuaternion :=
  ContinuousLinearMap.mul ℂ ComplexQuaternion (ComplexQuaternion.ofQuat q)

@[simp, grind =]
theorem leftMulOp_apply (q : ℍ) (a : ComplexQuaternion) :
    leftMulOp q a = ComplexQuaternion.ofQuat q * a :=
  rfl

theorem isUnit_algebraMap_sub_leftMulOp_iff (c : ℂ) (q : ℍ) :
    IsUnit (algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q) ↔
      IsUnit (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q) := by
  let d : ComplexQuaternion := algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q
  have hd_apply : ∀ y : ComplexQuaternion,
      (algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q) y = d * y := by
    intro y
    simp [d, Algebra.algebraMap_eq_smul_one, sub_mul]
  constructor
  · rintro ⟨U, hU⟩
    rw [isUnit_algebraMap_sub_ofQuat_iff]
    intro hc
    have h0 : quatCharPoly q c = 0 := (quatCharPoly_eq_zero_iff q c).mpr hc
    have hfac := charPoly_factor_right c q
    rw [h0, map_zero] at hfac
    have hinv_zero : ∀ y : ComplexQuaternion, U.inv (d * y) = y := by
      intro y
      have h := ContinuousLinearMap.ext_iff.mp U.inv_mul y
      change U.inv (U.val y) = y at h
      rwa [hU, hd_apply] at h
    have hstar : algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q) = 0 := by
      have h1 := hinv_zero (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q))
      change U.inv ((algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q) *
        (algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat (star q))) = _ at h1
      rw [hfac, map_zero] at h1
      exact h1.symm
    have hq : ComplexQuaternion.ofQuat (star q) = algebraMap ℂ ComplexQuaternion c :=
      (sub_eq_zero.mp hstar).symm
    have him : (ComplexQuaternion.ofQuat (star q)).im =
        (algebraMap ℂ ComplexQuaternion c).im := congrArg ComplexQuaternion.im hq
    simp only [ComplexQuaternion.ofQuat_im, ComplexQuaternion.algebraMap_complex_im] at him
    have hc_im : c.im = 0 := by
      have := congrArg (fun x : ℍ ↦ x.re) him
      simpa using this.symm
    have hcre : ComplexQuaternion.ofQuat (star q) = ComplexQuaternion.ofQuat (c.re : ℍ) := by
      rw [hq]
      apply ComplexQuaternion.ext <;> simp [hc_im]
    have hstarq : star q = (c.re : ℍ) := ComplexQuaternion.ofQuat_injective hcre
    have hq_real : q = (c.re : ℍ) := by
      simpa using congrArg Star.star hstarq
    have hcp1 : quatCharPoly q c = (c - (c.re : ℂ)) ^ 2 := by
      simp [quatCharPoly, hq_real, sq]
      ring
    have hceq : c = (c.re : ℂ) := sub_eq_zero.mp (sq_eq_zero_iff.mp (hcp1.symm.trans h0))
    have hd0 : d = 0 := by
      dsimp only [d]
      rw [hq_real, hceq, ← ComplexQuaternion.algebraMap_real_eq_ofQuat]
      change algebraMap ℂ ComplexQuaternion (algebraMap ℝ ℂ c.re) -
        algebraMap ℝ ComplexQuaternion c.re = 0
      rw [← IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion, sub_self]
    have h10 : (1 : ComplexQuaternion) = 0 := by
      have h1 := hinv_zero 1
      rw [hd0, zero_mul, map_zero] at h1
      exact h1.symm
    exact zero_ne_one (congrArg (fun x : ℍ ↦ x.re) (congrArg ComplexQuaternion.re h10.symm))
  · rintro ⟨u, hu⟩
    let Uinv : ComplexQuaternion →L[ℂ] ComplexQuaternion :=
      ContinuousLinearMap.mul ℂ ComplexQuaternion (u⁻¹ : ComplexQuaternionˣ)
    refine ⟨⟨algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q,
      Uinv, ?_, ?_⟩, rfl⟩
    · refine ContinuousLinearMap.ext fun a ↦ ?_
      change (algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q)
        ((u⁻¹ : ComplexQuaternionˣ) * a) = a
      rw [hd_apply]
      dsimp only [d]
      rw [← mul_assoc, ← hu, Units.mul_inv, one_mul]
    · refine ContinuousLinearMap.ext fun a ↦ ?_
      change (u⁻¹ : ComplexQuaternionˣ) *
        ((algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q) a) = a
      rw [hd_apply]
      dsimp only [d]
      rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]

/-- **Remark 2(1) (`\label{eigenval}`)**: $\sigma(L_q) = \sigma(q)$. -/
theorem spectrum_leftMulOp_eq (q : ℍ) :
    spectrum ℂ (leftMulOp q) = quatSpectrum q := by
  ext c
  rw [spectrum.mem_iff, isUnit_algebraMap_sub_leftMulOp_iff, ← spectrum.mem_iff, spectrum_ofQuat_eq]

theorem resolvent_leftMulOp_apply (q : ℍ) {c : ℂ} (hc : c ∉ quatSpectrum q)
    (a : ComplexQuaternion) :
    resolvent (leftMulOp q) c a = resolvent (ComplexQuaternion.ofQuat q) c * a := by
  obtain ⟨uL, huL⟩ :=
    (isUnit_algebraMap_sub_leftMulOp_iff c q).mpr ((isUnit_algebraMap_sub_ofQuat_iff c q).mpr hc)
  obtain ⟨uq, huq⟩ := (isUnit_algebraMap_sub_ofQuat_iff c q).mpr hc
  rw [resolvent, ← huL, Ring.inverse_unit, resolvent, ← huq, Ring.inverse_unit]
  have h1 : (algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q)
      ((↑uL⁻¹ : ComplexQuaternion →L[ℂ] ComplexQuaternion) a) = a := by
    have h := ContinuousLinearMap.ext_iff.mp uL.mul_inv a
    change uL.val (uL.inv a) = a at h
    rwa [huL] at h
  have h2 : (algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q)
      ((↑uq⁻¹ : ComplexQuaternion) * a) = a := by
    have hd : (algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q)
        ((↑uq⁻¹ : ComplexQuaternion) * a) =
        ((algebraMap ℂ ComplexQuaternion c - ComplexQuaternion.ofQuat q) *
          (↑uq⁻¹ : ComplexQuaternion)) * a := by
      simp [Algebra.algebraMap_eq_smul_one, sub_mul, mul_assoc]
    rw [hd, ← huq, Units.mul_inv, one_mul]
  have hmul : (algebraMap ℂ (ComplexQuaternion →L[ℂ] ComplexQuaternion) c - leftMulOp q)
      ((↑uL⁻¹ : ComplexQuaternion →L[ℂ] ComplexQuaternion) a -
        (↑uq⁻¹ : ComplexQuaternion) * a) = 0 := by
    rw [map_sub, h1, h2, sub_self]
  have hzero := ContinuousLinearMap.ext_iff.mp uL.inv_mul
    ((↑uL⁻¹ : ComplexQuaternion →L[ℂ] ComplexQuaternion) a -
      (↑uq⁻¹ : ComplexQuaternion) * a)
  change uL.inv (uL.val ((↑uL⁻¹ : ComplexQuaternion →L[ℂ] ComplexQuaternion) a -
    (↑uq⁻¹ : ComplexQuaternion) * a)) =
    (↑uL⁻¹ : ComplexQuaternion →L[ℂ] ComplexQuaternion) a - (↑uq⁻¹ : ComplexQuaternion) * a at hzero
  rw [huL, hmul, map_zero] at hzero
  exact sub_eq_zero.mp hzero.symm

/-- **Remark 2(2) (`\label{eigenval}`)**: direct-sum decomposition
$a = \iota_+(\mathfrak{s})(u + \mathfrak{s}v) + \iota_-(\mathfrak{s})(u - \mathfrak{s}v)$
for $a = u + i v \in \mathbb{M}$ and $\mathfrak{s} \in \mathbb{S}$. -/
theorem eq_spectralIdemPlus_mul_add_spectralIdemMinus_mul {s : ℍ}
    (hs : s ∈ Quaternion.imaginaryUnitSphere) (a : ComplexQuaternion) :
    a = spectralIdemPlus s * ComplexQuaternion.ofQuat (a.re + s * a.im) +
        spectralIdemMinus s * ComplexQuaternion.ofQuat (a.re - s * a.im) := by
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs, ofQuat_neg,
      ofQuat_one]
  have hplus : spectralIdemPlus s * ComplexQuaternion.ofQuat (a.re + s * a.im) =
      (2 : ℂ)⁻¹ • (ComplexQuaternion.ofQuat a.re + Complex.I • ComplexQuaternion.ofQuat a.im +
        ComplexQuaternion.ofQuat (s * a.im) - Complex.I • ComplexQuaternion.ofQuat (s * a.re)) := by
    rw [ofQuat_add]
    simp only [spectralIdemPlus, smul_mul_assoc]
    congr 1
    calc (1 - Complex.I • ComplexQuaternion.ofQuat s) *
          (ComplexQuaternion.ofQuat a.re + ComplexQuaternion.ofQuat (s * a.im))
        = ComplexQuaternion.ofQuat a.re +
            ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat a.im -
            Complex.I • (ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat a.re) -
            Complex.I • ((ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s) *
              ComplexQuaternion.ofQuat a.im) := by
          rw [ofQuat_mul s a.im, sub_mul, mul_add, mul_add, one_mul, one_mul, smul_mul_assoc,
            smul_mul_assoc, mul_assoc]
          abel_nf
      _ = ComplexQuaternion.ofQuat a.re + Complex.I • ComplexQuaternion.ofQuat a.im +
            ComplexQuaternion.ofQuat (s * a.im) -
            Complex.I • ComplexQuaternion.ofQuat (s * a.re) := by
          rw [hs2, neg_one_mul, smul_neg, sub_neg_eq_add,
            ← ofQuat_mul s a.im, ← ofQuat_mul s a.re]
          abel_nf
  have hminus : spectralIdemMinus s * ComplexQuaternion.ofQuat (a.re - s * a.im) =
      (2 : ℂ)⁻¹ • (ComplexQuaternion.ofQuat a.re + Complex.I • ComplexQuaternion.ofQuat a.im -
        ComplexQuaternion.ofQuat (s * a.im) + Complex.I • ComplexQuaternion.ofQuat (s * a.re)) := by
    rw [ofQuat_sub]
    simp only [spectralIdemMinus, smul_mul_assoc]
    congr 1
    calc (1 + Complex.I • ComplexQuaternion.ofQuat s) *
          (ComplexQuaternion.ofQuat a.re - ComplexQuaternion.ofQuat (s * a.im))
        = ComplexQuaternion.ofQuat a.re -
            ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat a.im +
            Complex.I • (ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat a.re) -
            Complex.I • ((ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s) *
              ComplexQuaternion.ofQuat a.im) := by
          rw [ofQuat_mul s a.im, add_mul, mul_sub, mul_sub, one_mul, one_mul, smul_mul_assoc,
            smul_mul_assoc, mul_assoc]
          abel_nf
      _ = ComplexQuaternion.ofQuat a.re + Complex.I • ComplexQuaternion.ofQuat a.im -
            ComplexQuaternion.ofQuat (s * a.im) +
            Complex.I • ComplexQuaternion.ofQuat (s * a.re) := by
          rw [hs2, neg_one_mul, smul_neg, sub_neg_eq_add, sub_eq_add_neg, sub_eq_add_neg,
            ← ofQuat_mul s a.im, ← ofQuat_mul s a.re]
          abel_nf
  rw [hplus, hminus, ← smul_add]
  have hsum :
      (ComplexQuaternion.ofQuat a.re + Complex.I • ComplexQuaternion.ofQuat a.im +
        ComplexQuaternion.ofQuat (s * a.im) - Complex.I • ComplexQuaternion.ofQuat (s * a.re)) +
      (ComplexQuaternion.ofQuat a.re + Complex.I • ComplexQuaternion.ofQuat a.im -
        ComplexQuaternion.ofQuat (s * a.im) + Complex.I • ComplexQuaternion.ofQuat (s * a.re)) =
      (2 : ℂ) • a := by
    rw [two_smul]
    conv_rhs => rw [ComplexQuaternion.eq_ofQuat_add_I_smul a]
    abel
  rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Normalized imaginary direction $\mathfrak{s}_{\tilde{q}} = \mathrm{Im}(q) / \|\mathrm{Im}(q)\|
\in \mathbb{S}$ for $q \in \mathbb{H} \setminus \mathbb{R}$, with totalized default $\mathbf{i} \in
\mathbb{S}$ when $\mathrm{Im}(q) = 0$ (`Remark 2(2)`). -/
noncomputable def imagUnit (q : ℍ) : ℍ := by
  classical
  exact if q.im = 0 then (⟨0, 1, 0, 0⟩ : ℍ) else ‖q.im‖⁻¹ • q.im

theorem imagUnit_of_im_ne_zero {q : ℍ} (hq : q.im ≠ 0) :
    imagUnit q = ‖q.im‖⁻¹ • q.im := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hq

theorem imagUnit_of_im_eq_zero {q : ℍ} (hq : q.im = 0) :
    imagUnit q = (⟨0, 1, 0, 0⟩ : ℍ) := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hq h

theorem imagUnit_mem_imaginaryUnitSphere (q : ℍ) :
    imagUnit q ∈ Quaternion.imaginaryUnitSphere := by
  classical
  by_cases hq : q.im = 0
  · have heq : imagUnit q = (⟨0, 1, 0, 0⟩ : ℍ) := ite_eq_left_iff.mpr fun h ↦ absurd hq h
    rw [heq]
    exact Quaternion.imI_mem_imaginaryUnitSphere
  · rw [imagUnit_of_im_ne_zero hq, Quaternion.mem_imaginaryUnitSphere_iff]
    refine ⟨?_, ?_⟩
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

theorem im_eq_norm_im_smul_imagUnit (q : ℍ) :
    q.im = ‖q.im‖ • imagUnit q := by
  by_cases hq : q.im = 0
  · simp [hq]
  · rw [imagUnit_of_im_ne_zero hq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]

theorem eq_re_add_norm_im_smul_imagUnit (q : ℍ) :
    q = (q.re : ℍ) + ‖q.im‖ • imagUnit q := by
  rw [← im_eq_norm_im_smul_imagUnit]
  exact (Quaternion.re_add_im q).symm

/-- **Remark 2(2), equation `\eqref{eigenvalue_f}`**:
$q \, \iota_+(\mathfrak{s}_{\tilde{q}}) = s_+(q) \, \iota_+(\mathfrak{s}_{\tilde{q}})$. -/
theorem ofQuat_mul_spectralIdemPlus_imagUnit (q : ℍ) :
    ComplexQuaternion.ofQuat q * spectralIdemPlus (imagUnit q) =
      quatEigenvalPlus q • spectralIdemPlus (imagUnit q) := by
  have hs := imagUnit_mem_imaginaryUnitSphere q
  have hof : ComplexQuaternion.ofQuat q =
      ComplexQuaternion.ofQuat (q.re : ℍ) +
        (‖q.im‖ : ℂ) • ComplexQuaternion.ofQuat (imagUnit q) := by
    conv_lhs => rw [eq_re_add_norm_im_smul_imagUnit q]
    rw [ofQuat_add, ofQuat_rsmul]
    congr 1
    have h1 : (‖q.im‖ • (1 : ℂ)) = (‖q.im‖ : ℂ) := by rw [Complex.real_smul, mul_one]
    rw [← h1, smul_assoc, one_smul]
  rw [hof, add_mul, smul_mul_assoc, ofQuat_mul_spectralIdemPlus hs,
    ← ComplexQuaternion.algebraMap_real_eq_ofQuat,
    IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion, ← Algebra.smul_def, smul_smul,
    ← add_smul]
  congr 1
  refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus]

/-- **Remark 2(2), equation `\eqref{eigenvalue_f}`**:
$q \, \iota_-(\mathfrak{s}_{\tilde{q}}) = s_-(q) \, \iota_-(\mathfrak{s}_{\tilde{q}})$. -/
theorem ofQuat_mul_spectralIdemMinus_imagUnit (q : ℍ) :
    ComplexQuaternion.ofQuat q * spectralIdemMinus (imagUnit q) =
      quatEigenvalMinus q • spectralIdemMinus (imagUnit q) := by
  have hs := imagUnit_mem_imaginaryUnitSphere q
  have hof : ComplexQuaternion.ofQuat q =
      ComplexQuaternion.ofQuat (q.re : ℍ) +
        (‖q.im‖ : ℂ) • ComplexQuaternion.ofQuat (imagUnit q) := by
    conv_lhs => rw [eq_re_add_norm_im_smul_imagUnit q]
    rw [ofQuat_add, ofQuat_rsmul]
    congr 1
    have h1 : (‖q.im‖ • (1 : ℂ)) = (‖q.im‖ : ℂ) := by rw [Complex.real_smul, mul_one]
    rw [← h1, smul_assoc, one_smul]
  rw [hof, add_mul, smul_mul_assoc, ofQuat_mul_spectralIdemMinus hs,
    ← ComplexQuaternion.algebraMap_real_eq_ofQuat,
    IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion, ← Algebra.smul_def, smul_smul,
    ← add_smul]
  congr 1
  refine Complex.ext ?_ ?_ <;> simp [quatEigenvalMinus]

theorem resolvent_ofQuat_mul_spectralIdemPlus (q : ℍ) {c : ℂ} (hc : c ∉ quatSpectrum q) :
    resolvent (ComplexQuaternion.ofQuat q) c * spectralIdemPlus (imagUnit q) =
      (c - quatEigenvalPlus q)⁻¹ • spectralIdemPlus (imagUnit q) := by
  have hne : c - quatEigenvalPlus q ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hc (h ▸ quatEigenvalPlus_mem_quatSpectrum q)
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_sub_ofQuat_iff c q).mpr hc
  have h1 : (u : ComplexQuaternion) * spectralIdemPlus (imagUnit q) =
      (c - quatEigenvalPlus q) • spectralIdemPlus (imagUnit q) := by
    rw [hu, sub_mul, ofQuat_mul_spectralIdemPlus_imagUnit, ← Algebra.smul_def, sub_smul]
  have h2 := congrArg (fun x ↦ (↑u⁻¹ : ComplexQuaternion) * x) h1
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm] at h2
  have h3 := congrArg (fun x ↦ (c - quatEigenvalPlus q)⁻¹ • x) h2
  unfold resolvent
  rw [← hu, Ring.inverse_unit]
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
  exact h3.symm

theorem resolvent_ofQuat_mul_spectralIdemMinus (q : ℍ) {c : ℂ} (hc : c ∉ quatSpectrum q) :
    resolvent (ComplexQuaternion.ofQuat q) c * spectralIdemMinus (imagUnit q) =
      (c - quatEigenvalMinus q)⁻¹ • spectralIdemMinus (imagUnit q) := by
  have hne : c - quatEigenvalMinus q ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hc (h ▸ quatEigenvalMinus_mem_quatSpectrum q)
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_sub_ofQuat_iff c q).mpr hc
  have h1 : (u : ComplexQuaternion) * spectralIdemMinus (imagUnit q) =
      (c - quatEigenvalMinus q) • spectralIdemMinus (imagUnit q) := by
    rw [hu, sub_mul, ofQuat_mul_spectralIdemMinus_imagUnit, ← Algebra.smul_def, sub_smul]
  have h2 := congrArg (fun x ↦ (↑u⁻¹ : ComplexQuaternion) * x) h1
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm] at h2
  have h3 := congrArg (fun x ↦ (c - quatEigenvalMinus q)⁻¹ • x) h2
  unfold resolvent
  rw [← hu, Ring.inverse_unit]
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
  exact h3.symm

/-- Spectral projection $P_+(q) : \mathbb{M} \to \mathbb{M}$, $P_+(q)(a) =
\iota_+(\mathfrak{s}_{\tilde{q}}) a$ (`Lemma 1`, `\label{spproj}`). -/
noncomputable def spectralProjPlus (q : ℍ) : ComplexQuaternion →L[ℂ] ComplexQuaternion :=
  ContinuousLinearMap.mul ℂ ComplexQuaternion (spectralIdemPlus (imagUnit q))

/-- Spectral projection $P_-(q) : \mathbb{M} \to \mathbb{M}$, $P_-(q)(a) =
\iota_-(\mathfrak{s}_{\tilde{q}}) a$ (`Lemma 1`, `\label{spproj}`). -/
noncomputable def spectralProjMinus (q : ℍ) : ComplexQuaternion →L[ℂ] ComplexQuaternion :=
  ContinuousLinearMap.mul ℂ ComplexQuaternion (spectralIdemMinus (imagUnit q))

@[simp, grind =]
theorem spectralProjPlus_apply (q : ℍ) (a : ComplexQuaternion) :
    spectralProjPlus q a = spectralIdemPlus (imagUnit q) * a :=
  rfl

@[simp, grind =]
theorem spectralProjMinus_apply (q : ℍ) (a : ComplexQuaternion) :
    spectralProjMinus q a = spectralIdemMinus (imagUnit q) * a :=
  rfl

/-- **Lemma 1 (`\label{spproj}`, projection identities)**:
$P_+(q) P_-(q) = P_-(q) P_+(q) = 0$ and $P_+(q) + P_-(q) = \mathrm{id}_{\mathbb{M}}$. -/
theorem spectralProjPlus_comp_spectralProjMinus (q : ℍ) :
    (spectralProjPlus q).comp (spectralProjMinus q) = 0 := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp [← mul_assoc, spectralIdemPlus_mul_spectralIdemMinus (imagUnit_mem_imaginaryUnitSphere q)]

theorem spectralProjMinus_comp_spectralProjPlus (q : ℍ) :
    (spectralProjMinus q).comp (spectralProjPlus q) = 0 := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp [← mul_assoc, spectralIdemMinus_mul_spectralIdemPlus (imagUnit_mem_imaginaryUnitSphere q)]

theorem spectralProjPlus_add_spectralProjMinus (q : ℍ) :
    spectralProjPlus q + spectralProjMinus q = ContinuousLinearMap.id ℂ ComplexQuaternion := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp [← add_mul, spectralIdemPlus_add_spectralIdemMinus]

private theorem cycleIntegral_inv_sub_eq_of_windingNumber {z : ℂ}
    {Γ : TauCeti.Contour.Cycle} (hoff : z ∉ TauCeti.Contour.Cycle.trace Γ) :
    TauCeti.Contour.Cycle.integral (fun w : ℂ ↦ (w - z)⁻¹) Γ =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.Cycle.windingNumber z Γ := by
  have h := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous
    (f := fun _ : ℂ ↦ (1 : ℂ)) (U := Set.univ) isOpen_univ
    (differentiableOn_const 1) (TauCeti.Contour.Cycle.isIn_iff.mpr (Set.subset_univ _))
    (TauCeti.Contour.Cycle.isNullHomologous_univ Γ) hoff
  have hcongr : (fun w : ℂ ↦ (w - z)⁻¹) = (fun w : ℂ ↦ (1 : ℂ) / (w - z)) := by
    ext1 w
    exact inv_eq_one_div (w - z)
  rw [hcongr]
  simpa using h

private lemma riesz_contour_eq_winding_combination {q : ℍ}
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn (quatSpectrum q)ᶜ)
    (a : ComplexQuaternion) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral (fun c ↦ resolvent (leftMulOp q) c a) Γ =
      TauCeti.Contour.Cycle.windingNumber (quatEigenvalPlus q) Γ •
          (spectralIdemPlus (imagUnit q) * a) +
        TauCeti.Contour.Cycle.windingNumber (quatEigenvalMinus q) Γ •
          (spectralIdemMinus (imagUnit q) * a) := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hoffPlus : quatEigenvalPlus q ∉ TauCeti.Contour.Cycle.trace Γ := fun hmem ↦
    TauCeti.Contour.Cycle.isIn_iff.mp hΓ hmem (quatEigenvalPlus_mem_quatSpectrum q)
  have hoffMinus : quatEigenvalMinus q ∉ TauCeti.Contour.Cycle.trace Γ := fun hmem ↦
    TauCeti.Contour.Cycle.isIn_iff.mp hΓ hmem (quatEigenvalMinus_mem_quatSpectrum q)
  have hdecomp : ∀ c ∈ TauCeti.Contour.Cycle.trace Γ,
      resolvent (leftMulOp q) c a =
        (c - quatEigenvalPlus q)⁻¹ • (spectralIdemPlus (imagUnit q) * a) +
        (c - quatEigenvalMinus q)⁻¹ • (spectralIdemMinus (imagUnit q) * a) := by
    intro c hc
    have hc_not : c ∉ quatSpectrum q := TauCeti.Contour.Cycle.isIn_iff.mp hΓ hc
    rw [resolvent_leftMulOp_apply q hc_not a]
    have ha1 : a = spectralIdemPlus (imagUnit q) * a + spectralIdemMinus (imagUnit q) * a := by
      rw [← add_mul, spectralIdemPlus_add_spectralIdemMinus, one_mul]
    conv_lhs => rw [ha1]
    rw [mul_add, ← mul_assoc, ← mul_assoc,
      resolvent_ofQuat_mul_spectralIdemPlus q hc_not,
      resolvent_ofQuat_mul_spectralIdemMinus q hc_not, smul_mul_assoc, smul_mul_assoc]
  have hcontPlus : ContinuousOn
      (fun c : ℂ ↦ (c - quatEigenvalPlus q)⁻¹ • (spectralIdemPlus (imagUnit q) * a))
      (TauCeti.Contour.Cycle.trace Γ) :=
    ((continuousOn_id.sub continuousOn_const).inv₀
      (f := fun c : ℂ ↦ c - quatEigenvalPlus q) fun c hc ↦
        sub_ne_zero.mpr fun h ↦ hoffPlus (h ▸ hc)).smul continuousOn_const
  have hcontMinus : ContinuousOn
      (fun c : ℂ ↦ (c - quatEigenvalMinus q)⁻¹ • (spectralIdemMinus (imagUnit q) * a))
      (TauCeti.Contour.Cycle.trace Γ) :=
    ((continuousOn_id.sub continuousOn_const).inv₀
      (f := fun c : ℂ ↦ c - quatEigenvalMinus q) fun c hc ↦
        sub_ne_zero.mpr fun h ↦ hoffMinus (h ▸ hc)).smul continuousOn_const
  rw [TauCeti.Contour.Cycle.integral_congr hdecomp,
    TauCeti.Contour.Cycle.integral_add hcontPlus hcontMinus,
    TauCeti.Contour.Cycle.integral_smul_const, TauCeti.Contour.Cycle.integral_smul_const,
    cycleIntegral_inv_sub_eq_of_windingNumber hoffPlus,
    cycleIntegral_inv_sub_eq_of_windingNumber hoffMinus,
    smul_add, smul_smul, smul_smul, inv_mul_cancel_left₀ h2pi, inv_mul_cancel_left₀ h2pi]

/-- **Lemma 1 (`\label{spproj}`, Riesz contour integral formula)**: for $q \in \mathbb{H} \setminus
\mathbb{R}$, integrating $\frac{1}{2\pi i}(\zeta - L_q)^{-1}(a)$ along any contour cycle
$\Gamma_\pm$ in $\rho(q)$ that winds once around $s_\pm(q)$ and zero times around $s_\mp(q)$
produces $P_\pm(q)(a) = \iota_\pm(\mathfrak{s}_{\tilde{q}}) a$. -/
theorem riesz_contour_eq_spectralProjPlus {q : ℍ}
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn (quatSpectrum q)ᶜ)
    (hwPlus : TauCeti.Contour.Cycle.windingNumber (quatEigenvalPlus q) Γ = 1)
    (hwMinus : TauCeti.Contour.Cycle.windingNumber (quatEigenvalMinus q) Γ = 0)
    (a : ComplexQuaternion) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral (fun c ↦ resolvent (leftMulOp q) c a) Γ =
      spectralProjPlus q a := by
  rw [riesz_contour_eq_winding_combination hΓ a, hwPlus, hwMinus]
  simp [spectralProjPlus_apply]

theorem riesz_contour_eq_spectralProjMinus {q : ℍ}
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn (quatSpectrum q)ᶜ)
    (hwPlus : TauCeti.Contour.Cycle.windingNumber (quatEigenvalPlus q) Γ = 0)
    (hwMinus : TauCeti.Contour.Cycle.windingNumber (quatEigenvalMinus q) Γ = 1)
    (a : ComplexQuaternion) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral (fun c ↦ resolvent (leftMulOp q) c a) Γ =
      spectralProjMinus q a := by
  rw [riesz_contour_eq_winding_combination hΓ a, hwPlus, hwMinus]
  simp [spectralProjMinus_apply]

/-- **Lemma 1 (`\label{spproj}`, real case $q \in \mathbb{R}$)**: when $q \in \mathbb{R}$,
$\sigma(q) = \{\mathrm{Re}(q)\}$ is a singleton and the contour integral around $\sigma(q)$ is
the identity on $\mathbb{M}$. -/
theorem riesz_contour_of_im_eq_zero {q : ℍ}
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn (quatSpectrum q)ᶜ)
    (hw : ∀ z ∈ quatSpectrum q, TauCeti.Contour.Cycle.windingNumber z Γ = 1)
    (a : ComplexQuaternion) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral (fun c ↦ resolvent (leftMulOp q) c a) Γ = a := by
  rw [riesz_contour_eq_winding_combination hΓ a,
    hw _ (quatEigenvalPlus_mem_quatSpectrum q),
    hw _ (quatEigenvalMinus_mem_quatSpectrum q)]
  simp [← add_mul, spectralIdemPlus_add_spectralIdemMinus]

end SpectralProjections

end Papers.arxiv_1905_13051
