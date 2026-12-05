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

public import PaperLib.Analysis.Quaternion.SliceRegular.Basic
public import Papers.arxiv_1905_13051.ComplexQuaternion

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Right Slice Regularity for $\mathbb{M}$-Valued Functions

This module formalizes Section 2.3 and Example 1 (`\label{exa_sr}`) of Florian-Horia Vasilescu,
*Quaternionic Regularity via Analytic Functional Calculus* (`arXiv:1905.13051v1`):

1. **Right slice derivatives and right slice regularity (`Section 2.3`)**:
   For an open subset $\Omega \subseteq \mathbb{H}$ and $F : \Omega \to \mathbb{M}$, $F$ is *right
   slice regular* on $\Omega$ (`IsRightSliceRegularOn`) if along every slice
   $\mathfrak{s} \in \mathbb{S}$ (`Quaternion.imaginaryUnitSphere`), the slice restriction
   $w \mapsto F(\iota_{\mathfrak{s}}(w))$ is real Fréchet differentiable on
   $\Omega_{\mathfrak{s}} = \iota_{\mathfrak{s}}^{-1}(\Omega)$ and satisfies the right
   Cullen--Cauchy--Riemann equation
   $$\bar{\partial}_{\mathfrak{s}} F(x + y\mathfrak{s})
   := \frac{1}{2}\left(\frac{\partial}{\partial x} + R_{\mathfrak{s}}
   \frac{\partial}{\partial y}\right) F(x + y\mathfrak{s}) = 0$$
   (`hasRightSliceDerivAt_iff_cullen_cauchy_riemann`), where $R_{\mathfrak{s}}$ denotes right
   multiplication by $\mathfrak{s}$ in $\mathbb{M}$.
2. **Algebraic closure and quaternionic power series (`Example 1`, `\label{exa_sr}`)**:
   Left-linear closure over $\mathbb{M}$ (`IsRightSliceRegularOn.add`,
   `IsRightSliceRegularOn.sub`, `IsRightSliceRegularOn.const_mul`,
   `IsRightSliceRegularOn.sum`), monomials $q \mapsto q^n$, left-coefficient polynomials
   $\sum_{k=0}^m a_k q^k$, and convergent power series $\sum_{k \ge 0} a_k q^k$ with
   $a_k \in \mathbb{M}$ on open quaternionic balls $\{q \in \mathbb{H} \mid \|q\| < R\}$.
-/

@[expose] public section

open Filter Set Topology Complex
open scoped Quaternion

namespace Papers.arxiv_1905_13051

/-! ### 1. Algebraic Helpers for $\mathbb{H} \hookrightarrow \mathbb{M}$ -/

section EmbeddingLemmas

@[simp, grind =]
theorem ofQuat_zero : ComplexQuaternion.ofQuat 0 = 0 := by
  rw [← ComplexQuaternion.coe_ofQuatStarAlgHom, map_zero]

@[simp, grind =]
theorem ofQuat_one : ComplexQuaternion.ofQuat 1 = 1 := by
  rw [← ComplexQuaternion.coe_ofQuatStarAlgHom, map_one]

@[simp, grind =]
theorem ofQuat_add (x y : ℍ) :
    ComplexQuaternion.ofQuat (x + y) = ComplexQuaternion.ofQuat x + ComplexQuaternion.ofQuat y := by
  rw [← ComplexQuaternion.coe_ofQuatStarAlgHom, map_add]

@[simp, grind =]
theorem ofQuat_sub (x y : ℍ) :
    ComplexQuaternion.ofQuat (x - y) = ComplexQuaternion.ofQuat x - ComplexQuaternion.ofQuat y := by
  rw [← ComplexQuaternion.coe_ofQuatStarAlgHom, map_sub]

@[simp, grind =]
theorem ofQuat_neg (x : ℍ) :
    ComplexQuaternion.ofQuat (-x) = -ComplexQuaternion.ofQuat x := by
  rw [← ComplexQuaternion.coe_ofQuatStarAlgHom, map_neg]

theorem ofQuat_mul (x y : ℍ) :
    ComplexQuaternion.ofQuat (x * y) = ComplexQuaternion.ofQuat x * ComplexQuaternion.ofQuat y := by
  rw [← ComplexQuaternion.coe_ofQuatStarAlgHom, map_mul]

@[simp, grind =]
theorem ofQuat_rsmul (r : ℝ) (x : ℍ) :
    ComplexQuaternion.ofQuat (r • x) = r • ComplexQuaternion.ofQuat x := by
  rw [← ComplexQuaternion.coe_ofQuatStarAlgHom, map_smul]

private theorem rsmul_module_eq (r : ℝ) (b : ComplexQuaternion) :
    @HSMul.hSMul ℝ ComplexQuaternion ComplexQuaternion
      (@instHSMul ℝ ComplexQuaternion DistribMulAction.toDistribSMul.toSMul) r b =
    @HSMul.hSMul ℝ ComplexQuaternion ComplexQuaternion
      (@instHSMul ℝ ComplexQuaternion ComplexQuaternion.instSMulReal) r b := by
  change (r : ℂ) • b = r • b
  have h1 : (r • (1 : ℂ)) = (r : ℂ) := by rw [Complex.real_smul, mul_one]
  rw [← h1, smul_assoc, one_smul]

end EmbeddingLemmas

/-! ### 2. Right Slice Derivatives and Right Slice Regularity (`Section 2.3`) -/

section RightSliceRegular

/-- Continuous left $\mathbb{C}$-linear left-multiplication operator $a \mapsto b a$ on
$\mathbb{M}$. -/
noncomputable def leftMulCLM (b : ComplexQuaternion) :
    ComplexQuaternion →L[ℂ] ComplexQuaternion :=
  ContinuousLinearMap.mul ℂ ComplexQuaternion b

@[simp, grind =]
theorem leftMulCLM_apply (b a : ComplexQuaternion) :
    leftMulCLM b a = b * a :=
  rfl

/-- Continuous $\mathbb{R}$-linear map $\mathbb{C} \to \mathbb{M}$ sending
$h \mapsto b \cdot \mathrm{ofQuat}(\iota_{\mathfrak{s}}(h))$, encoding right multiplication by
$\mathfrak{s}$ in the right Cullen--Cauchy--Riemann operator
$\bar{\partial}_{\mathfrak{s}} F(x + y\mathfrak{s}) = \frac{1}{2}(\partial_x + R_{\mathfrak{s}}
\partial_y) F(x + y\mathfrak{s}) = 0$. -/
noncomputable def sliceLeftMulCLM (s : ℍ) (b : ComplexQuaternion) :
    ℂ →L[ℝ] ComplexQuaternion :=
  ((leftMulCLM b).restrictScalars ℝ).comp
    ((ComplexQuaternion.ofQuatLI.toContinuousLinearMap).comp (Quaternion.sliceEmbedCLM s))

theorem sliceLeftMulCLM_def (s : ℍ) (b : ComplexQuaternion) :
    sliceLeftMulCLM s b = ((leftMulCLM b).restrictScalars ℝ).comp
      ((ComplexQuaternion.ofQuatLI.toContinuousLinearMap).comp (Quaternion.sliceEmbedCLM s)) :=
  rfl

@[simp, grind =]
theorem sliceLeftMulCLM_apply (s : ℍ) (b : ComplexQuaternion) (h : ℂ) :
    sliceLeftMulCLM s b h = b * ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s h) := by
  simp only [sliceLeftMulCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', leftMulCLM_apply,
    LinearIsometry.coe_toContinuousLinearMap, Quaternion.sliceEmbedCLM_apply]
  rfl

@[simp, grind =]
theorem sliceLeftMulCLM_zero (s : ℍ) : sliceLeftMulCLM s 0 = 0 := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp

theorem sliceLeftMulCLM_add (s : ℍ) (b₁ b₂ : ComplexQuaternion) :
    sliceLeftMulCLM s (b₁ + b₂) = sliceLeftMulCLM s b₁ + sliceLeftMulCLM s b₂ := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp [add_mul]

theorem sliceLeftMulCLM_sub (s : ℍ) (b₁ b₂ : ComplexQuaternion) :
    sliceLeftMulCLM s (b₁ - b₂) = sliceLeftMulCLM s b₁ - sliceLeftMulCLM s b₂ := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp [sub_mul]

theorem sliceLeftMulCLM_neg (s : ℍ) (b : ComplexQuaternion) :
    sliceLeftMulCLM s (-b) = -sliceLeftMulCLM s b := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp

theorem sliceLeftMulCLM_smul (s : ℍ) (r : ℝ) (b : ComplexQuaternion) :
    sliceLeftMulCLM s (r • b) = r • sliceLeftMulCLM s b := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  rw [smul_apply, rsmul_module_eq]
  simp only [sliceLeftMulCLM_apply, smul_mul_assoc]

theorem sliceLeftMulCLM_csmul (s : ℍ) (c : ℂ) (b : ComplexQuaternion) :
    sliceLeftMulCLM s (c • b) = c • sliceLeftMulCLM s b := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  change sliceLeftMulCLM s (c • b) h = c • (sliceLeftMulCLM s b h)
  simp only [sliceLeftMulCLM_apply, smul_mul_assoc]

/-- $F : \mathbb{H} \to \mathbb{M}$ has *right slice derivative* $b \in \mathbb{M}$ along
$\mathfrak{s} \in \mathbb{H}$ at $z \in \mathbb{C}$ if $w \mapsto F(\iota_{\mathfrak{s}}(w))$
has real Fréchet derivative $h \mapsto b \cdot \iota_{\mathfrak{s}}(h)$ at $z$ (equivalently,
$\partial_x F(x + y\mathfrak{s}) + (\partial_y F(x + y\mathfrak{s})) \mathfrak{s} = 0$ when
$\mathfrak{s} \in \mathbb{S}$). -/
def HasRightSliceDerivAt (F : ℍ → ComplexQuaternion) (s : ℍ) (z : ℂ)
    (b : ComplexQuaternion) : Prop :=
  HasFDerivAt (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) (sliceLeftMulCLM s b) z

theorem hasRightSliceDerivAt_def (F : ℍ → ComplexQuaternion) (s : ℍ) (z : ℂ)
    (b : ComplexQuaternion) :
    HasRightSliceDerivAt F s z b =
      HasFDerivAt (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) (sliceLeftMulCLM s b) z :=
  rfl

@[simp, grind =]
theorem hasRightSliceDerivAt_iff {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b : ComplexQuaternion} :
    HasRightSliceDerivAt F s z b ↔
      HasFDerivAt (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) (sliceLeftMulCLM s b) z :=
  Iff.rfl

theorem HasRightSliceDerivAt.differentiableAt {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b : ComplexQuaternion} (hF : HasRightSliceDerivAt F s z b) :
    DifferentiableAt ℝ (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) z :=
  HasFDerivAt.differentiableAt hF

theorem HasRightSliceDerivAt.fderiv_eq {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b : ComplexQuaternion} (hF : HasRightSliceDerivAt F s z b) :
    fderiv ℝ (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) z = sliceLeftMulCLM s b :=
  HasFDerivAt.fderiv hF

theorem HasRightSliceDerivAt.congr_of_eventuallyEq {F G : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b : ComplexQuaternion} (hF : HasRightSliceDerivAt F s z b)
    (hFG : (fun w : ℂ ↦ G (Quaternion.sliceEmbed s w)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) :
    HasRightSliceDerivAt G s z b :=
  HasFDerivAt.congr_of_eventuallyEq hF hFG

theorem HasRightSliceDerivAt.unique {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b₁ b₂ : ComplexQuaternion} (h₁ : HasRightSliceDerivAt F s z b₁)
    (h₂ : HasRightSliceDerivAt F s z b₂) : b₁ = b₂ := by
  have h1 := DFunLike.congr_fun (HasFDerivAt.unique h₁ h₂) 1
  have hse1 : Quaternion.sliceEmbed s 1 = 1 := by ext <;> simp [Quaternion.sliceEmbed_def]
  simpa [sliceLeftMulCLM_apply, hse1] using h1

/-- Right slice derivative $\partial_x (F \circ \iota_{\mathfrak{s}})(z)$ along $\mathfrak{s}$
at $z$. -/
noncomputable def rightSliceDeriv (F : ℍ → ComplexQuaternion) (s : ℍ) (z : ℂ) :
    ComplexQuaternion :=
  fderiv ℝ (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) z 1

theorem rightSliceDeriv_def (F : ℍ → ComplexQuaternion) (s : ℍ) (z : ℂ) :
    rightSliceDeriv F s z = fderiv ℝ (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) z 1 :=
  rfl

theorem HasRightSliceDerivAt.rightSliceDeriv_eq {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b : ComplexQuaternion} (hF : HasRightSliceDerivAt F s z b) :
    rightSliceDeriv F s z = b := by
  have hse1 : Quaternion.sliceEmbed s 1 = 1 := by ext <;> simp [Quaternion.sliceEmbed_def]
  simp [rightSliceDeriv_def, hF.fderiv_eq, hse1]

theorem exists_hasRightSliceDerivAt_iff {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ} :
    (∃ b : ComplexQuaternion, HasRightSliceDerivAt F s z b) ↔
      HasRightSliceDerivAt F s z (rightSliceDeriv F s z) :=
  ⟨fun ⟨_, hb⟩ ↦ hb.rightSliceDeriv_eq.symm ▸ hb, fun h ↦ ⟨_, h⟩⟩

/-- **Right slice regularity (`Section 2.3`)**: $F : \mathbb{H} \to \mathbb{M}$ is *right slice
regular* on $\Omega \subseteq \mathbb{H}$ if along every slice $\mathfrak{s} \in \mathbb{S}$ and
at every $z \in \Omega_{\mathfrak{s}} = \iota_{\mathfrak{s}}^{-1}(\Omega)$, $F$ admits a right
slice derivative. -/
def IsRightSliceRegularOn (F : ℍ → ComplexQuaternion) (Ω : Set ℍ) : Prop :=
  ∀ s ∈ Quaternion.imaginaryUnitSphere, ∀ z ∈ Quaternion.slicePreimage s Ω,
    ∃ b : ComplexQuaternion, HasRightSliceDerivAt F s z b

theorem isRightSliceRegularOn_def (F : ℍ → ComplexQuaternion) (Ω : Set ℍ) :
    IsRightSliceRegularOn F Ω ↔
      ∀ s ∈ Quaternion.imaginaryUnitSphere, ∀ z ∈ Quaternion.slicePreimage s Ω,
        ∃ b : ComplexQuaternion, HasRightSliceDerivAt F s z b :=
  Iff.rfl

theorem IsRightSliceRegularOn.mono {F : ℍ → ComplexQuaternion} {Ω₁ Ω₂ : Set ℍ}
    (hF : IsRightSliceRegularOn F Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsRightSliceRegularOn F Ω₁ :=
  fun s hs z hz ↦ hF s hs z (hsub hz)

/-- **Right Cullen--Cauchy--Riemann characterization (`Section 2.3`)**: for any $\mathfrak{s} \in
\mathbb{S}$, $F$ has a right slice derivative $b$ along $\mathfrak{s}$ at $z$ if and only if
$g(w) = F(\iota_{\mathfrak{s}}(w))$ is real Fréchet differentiable at $z$, its derivative at $1$
is $b$, and $\partial_x g(z) + \partial_y g(z) \cdot \mathfrak{s} = 0$. -/
theorem hasRightSliceDerivAt_iff_cullen_cauchy_riemann {F : ℍ → ComplexQuaternion} {s : ℍ}
    (hs : s ∈ Quaternion.imaginaryUnitSphere) {z : ℂ} {b : ComplexQuaternion} :
    HasRightSliceDerivAt F s z b ↔
      ∃ L : ℂ →L[ℝ] ComplexQuaternion,
        HasFDerivAt (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) L z ∧
          L 1 = b ∧ L 1 + L Complex.I * ComplexQuaternion.ofQuat s = 0 := by
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs, ofQuat_neg,
      ofQuat_one]
  have hse1 : Quaternion.sliceEmbed s 1 = 1 := by ext <;> simp [Quaternion.sliceEmbed_def]
  have hseI : Quaternion.sliceEmbed s Complex.I = s := by ext <;> simp [Quaternion.sliceEmbed_def]
  constructor
  · intro hF
    refine ⟨sliceLeftMulCLM s b, hF, ?_, ?_⟩
    · simp [sliceLeftMulCLM_apply, hse1]
    · simp only [sliceLeftMulCLM_apply, hse1, ofQuat_one, mul_one, hseI, mul_assoc, hs2,
        mul_neg_one, add_neg_cancel]
  · rintro ⟨L, hL, hL1, hCR⟩
    have hLI : L Complex.I = b * ComplexQuaternion.ofQuat s := by
      have h2 := congrArg (fun x ↦ x * ComplexQuaternion.ofQuat s) hCR
      simp only [zero_mul, add_mul, mul_assoc, hs2, mul_neg_one, hL1] at h2
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h2)).symm
    have heq : L = sliceLeftMulCLM s b := by
      refine ContinuousLinearMap.ext fun h ↦ ?_
      have hh : h = h.re • (1 : ℂ) + h.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      conv_lhs => rw [hh]
      rw [L.map_add, L.map_smul, L.map_smul, hL1, hLI]
      have hse : Quaternion.sliceEmbed s h = (h.re : ℍ) + h.im • s := rfl
      simp only [rsmul_module_eq, sliceLeftMulCLM_apply, hse, ofQuat_add, ofQuat_rsmul,
        mul_add, mul_smul_comm]
      have hre_smul : h.re • b = b * ComplexQuaternion.ofQuat (h.re : ℍ) := by
        rw [← rsmul_module_eq, ← ComplexQuaternion.algebraMap_real_eq_ofQuat, ← Algebra.commutes]
        change (h.re : ℂ) • b = algebraMap ℝ ComplexQuaternion h.re * b
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion]
        rfl
      rw [hre_smul]
    rwa [heq] at hL

theorem HasRightSliceDerivAt.const (c : ComplexQuaternion) (s : ℍ) (z : ℂ) :
    HasRightSliceDerivAt (fun _ : ℍ ↦ c) s z 0 := by
  simpa [HasRightSliceDerivAt] using hasFDerivAt_const c z

theorem isRightSliceRegularOn_const (c : ComplexQuaternion) (Ω : Set ℍ) :
    IsRightSliceRegularOn (fun _ : ℍ ↦ c) Ω :=
  fun s _ z _ ↦ ⟨0, HasRightSliceDerivAt.const c s z⟩

theorem HasRightSliceDerivAt.id (s : ℍ) (z : ℂ) :
    HasRightSliceDerivAt ComplexQuaternion.ofQuat s z 1 := by
  have h : (fun w : ℂ ↦ ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s w)) =
      (sliceLeftMulCLM s 1 : ℂ → ComplexQuaternion) := by
    ext1 w
    simp [sliceLeftMulCLM_apply]
  rw [HasRightSliceDerivAt, h]
  exact (sliceLeftMulCLM s 1).hasFDerivAt

theorem isRightSliceRegularOn_id (Ω : Set ℍ) :
    IsRightSliceRegularOn ComplexQuaternion.ofQuat Ω :=
  fun s _ z _ ↦ ⟨1, HasRightSliceDerivAt.id s z⟩

theorem HasRightSliceDerivAt.add {F G : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b₁ b₂ : ComplexQuaternion} (hF : HasRightSliceDerivAt F s z b₁)
    (hG : HasRightSliceDerivAt G s z b₂) :
    HasRightSliceDerivAt (fun q ↦ F q + G q) s z (b₁ + b₂) := by
  rw [HasRightSliceDerivAt, sliceLeftMulCLM_add]
  exact HasFDerivAt.add hF hG

theorem HasRightSliceDerivAt.sub {F G : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b₁ b₂ : ComplexQuaternion} (hF : HasRightSliceDerivAt F s z b₁)
    (hG : HasRightSliceDerivAt G s z b₂) :
    HasRightSliceDerivAt (fun q ↦ F q - G q) s z (b₁ - b₂) := by
  rw [HasRightSliceDerivAt, sliceLeftMulCLM_sub]
  exact HasFDerivAt.sub hF hG

theorem HasRightSliceDerivAt.neg {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b : ComplexQuaternion} (hF : HasRightSliceDerivAt F s z b) :
    HasRightSliceDerivAt (fun q ↦ -F q) s z (-b) := by
  rw [HasRightSliceDerivAt, sliceLeftMulCLM_neg]
  exact HasFDerivAt.neg hF

theorem HasRightSliceDerivAt.smul {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b : ComplexQuaternion} (r : ℝ) (hF : HasRightSliceDerivAt F s z b) :
    HasRightSliceDerivAt (fun q ↦ r • F q) s z (r • b) := by
  rw [HasRightSliceDerivAt, sliceLeftMulCLM_smul]
  simpa only [Pi.smul_def, rsmul_module_eq] using HasFDerivAt.const_smul hF r

theorem HasRightSliceDerivAt.csmul {F : ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ}
    {b : ComplexQuaternion} (c : ℂ) (hF : HasRightSliceDerivAt F s z b) :
    HasRightSliceDerivAt (fun q ↦ c • F q) s z (c • b) := by
  rw [HasRightSliceDerivAt, sliceLeftMulCLM_csmul]
  exact HasFDerivAt.const_smul hF c

theorem HasRightSliceDerivAt.const_mul (a : ComplexQuaternion) {F : ℍ → ComplexQuaternion}
    {s : ℍ} {z : ℂ} {b : ComplexQuaternion} (hF : HasRightSliceDerivAt F s z b) :
    HasRightSliceDerivAt (fun q ↦ a * F q) s z (a * b) := by
  let L : ComplexQuaternion →L[ℝ] ComplexQuaternion :=
    (leftMulCLM a).restrictScalars ℝ
  have hcomp : HasFDerivAt (fun w : ℂ ↦ a * F (Quaternion.sliceEmbed s w))
      (L.comp (sliceLeftMulCLM s b)) z :=
    L.hasFDerivAt.comp z hF
  have hL : L.comp (sliceLeftMulCLM s b) = sliceLeftMulCLM s (a * b) := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [L, mul_assoc]
  rwa [hL] at hcomp

theorem HasRightSliceDerivAt.sum {ι : Type*} (u : Finset ι)
    {F : ι → ℍ → ComplexQuaternion} {s : ℍ} {z : ℂ} {b : ι → ComplexQuaternion}
    (hF : ∀ i ∈ u, HasRightSliceDerivAt (F i) s z (b i)) :
    HasRightSliceDerivAt (fun q ↦ ∑ i ∈ u, F i q) s z (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using HasRightSliceDerivAt.const 0 s z
  | @insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem IsRightSliceRegularOn.add {F G : ℍ → ComplexQuaternion} {Ω : Set ℍ}
    (hF : IsRightSliceRegularOn F Ω) (hG : IsRightSliceRegularOn G Ω) :
    IsRightSliceRegularOn (fun q ↦ F q + G q) Ω := fun s hs z hz ↦ by
  obtain ⟨b₁, hb₁⟩ := hF s hs z hz
  obtain ⟨b₂, hb₂⟩ := hG s hs z hz
  exact ⟨b₁ + b₂, hb₁.add hb₂⟩

theorem IsRightSliceRegularOn.sub {F G : ℍ → ComplexQuaternion} {Ω : Set ℍ}
    (hF : IsRightSliceRegularOn F Ω) (hG : IsRightSliceRegularOn G Ω) :
    IsRightSliceRegularOn (fun q ↦ F q - G q) Ω := fun s hs z hz ↦ by
  obtain ⟨b₁, hb₁⟩ := hF s hs z hz
  obtain ⟨b₂, hb₂⟩ := hG s hs z hz
  exact ⟨b₁ - b₂, hb₁.sub hb₂⟩

theorem IsRightSliceRegularOn.smul {F : ℍ → ComplexQuaternion} {Ω : Set ℍ}
    (r : ℝ) (hF : IsRightSliceRegularOn F Ω) :
    IsRightSliceRegularOn (fun q ↦ r • F q) Ω := fun s hs z hz ↦ by
  obtain ⟨b, hb⟩ := hF s hs z hz
  exact ⟨r • b, hb.smul r⟩

theorem IsRightSliceRegularOn.csmul {F : ℍ → ComplexQuaternion} {Ω : Set ℍ}
    (c : ℂ) (hF : IsRightSliceRegularOn F Ω) :
    IsRightSliceRegularOn (fun q ↦ c • F q) Ω := fun s hs z hz ↦ by
  obtain ⟨b, hb⟩ := hF s hs z hz
  exact ⟨c • b, hb.csmul c⟩

theorem IsRightSliceRegularOn.const_mul (a : ComplexQuaternion)
    {F : ℍ → ComplexQuaternion} {Ω : Set ℍ} (hF : IsRightSliceRegularOn F Ω) :
    IsRightSliceRegularOn (fun q ↦ a * F q) Ω := fun s hs z hz ↦ by
  obtain ⟨b, hb⟩ := hF s hs z hz
  exact ⟨a * b, hb.const_mul a⟩

theorem IsRightSliceRegularOn.sum {ι : Type*} (u : Finset ι)
    {F : ι → ℍ → ComplexQuaternion} {Ω : Set ℍ}
    (hF : ∀ i ∈ u, IsRightSliceRegularOn (F i) Ω) :
    IsRightSliceRegularOn (fun q ↦ ∑ i ∈ u, F i q) Ω := fun s hs z hz ↦ by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa using ⟨0, HasRightSliceDerivAt.const 0 s z⟩
  | @insert a u ha ih =>
    obtain ⟨ba, hba⟩ := hF a (Finset.mem_insert_self a u) s hs z hz
    obtain ⟨bu, hbu⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    refine ⟨ba + bu, ?_⟩
    simpa [Finset.sum_insert ha] using hba.add hbu

/-- Complex differentiability of $g : \mathbb{C} \to \mathbb{C}$ implies right slice
differentiability of $q \mapsto \mathrm{ofQuat}(\iota_{\mathfrak{s}}(g(w)))$ along
$\mathfrak{s} \in \mathbb{S}$ when $F \circ \iota_{\mathfrak{s}} = \mathrm{ofQuat} \circ
\iota_{\mathfrak{s}} \circ g$. -/
theorem hasRightSliceDerivAt_of_hasDerivAt_sliceEmbed {F : ℍ → ComplexQuaternion} {g : ℂ → ℂ}
    {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere) {z : ℂ} {g' : ℂ}
    (hg : HasDerivAt g g' z)
    (hFg : ∀ w : ℂ, F (Quaternion.sliceEmbed s w) =
      ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s (g w))) :
    HasRightSliceDerivAt F s z (ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s g')) := by
  let emb : ℂ →L[ℝ] ComplexQuaternion :=
    ComplexQuaternion.ofQuatLI.toContinuousLinearMap.comp (Quaternion.sliceEmbedCLM s)
  have hemb_apply : ∀ w : ℂ, emb w = ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s w) := by
    intro w
    simp only [emb, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      Quaternion.sliceEmbedCLM_apply]
    rfl
  have hcomp := emb.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  have heq :
      emb.comp ((ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ) =
      sliceLeftMulCLM s (ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s g')) := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hemb_apply, sliceLeftMulCLM_apply,
      ← ofQuat_mul]
    congr 1
    rw [mul_comm h g', Quaternion.sliceEmbed_mul hs g' h]
  rw [heq] at hcomp
  have hfun : (fun w : ℂ ↦ F (Quaternion.sliceEmbed s w)) = (⇑emb ∘ g) :=
    funext fun w ↦ by rw [Function.comp_apply, hemb_apply, hFg w]
  rw [HasRightSliceDerivAt, hfun]
  exact hcomp

/-- Right slice differentiability of the monomial $q \mapsto q^n$ (`Example 1`,
`\label{exa_sr}`). -/
theorem hasRightSliceDerivAt_pow {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere)
    (z : ℂ) (n : ℕ) :
    HasRightSliceDerivAt (fun q : ℍ ↦ ComplexQuaternion.ofQuat (q ^ n)) s z
      (ComplexQuaternion.ofQuat ((n : ℍ) * Quaternion.sliceEmbed s z ^ (n - 1))) := by
  have hpow : ∀ w : ℂ,
      ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s w ^ n) =
        ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s (w ^ n)) := by
    intro w
    congr 1
    exact ((Quaternion.sliceStarAlgHom hs).map_pow w n).symm
  have hd : HasDerivAt (fun w : ℂ ↦ w ^ n) ((n : ℂ) * z ^ (n - 1)) z :=
    hasDerivAt_pow n z
  have h1 := hasRightSliceDerivAt_of_hasDerivAt_sliceEmbed
    (F := fun q ↦ ComplexQuaternion.ofQuat (q ^ n)) hs hd hpow
  have h2 : Quaternion.sliceEmbed s ((n : ℂ) * z ^ (n - 1)) =
      (n : ℍ) * Quaternion.sliceEmbed s z ^ (n - 1) := by
    have hn : Quaternion.sliceEmbed s (n : ℂ) = (n : ℍ) := by
      ext <;> simp [Quaternion.sliceEmbed_def]
    have hp : Quaternion.sliceEmbed s (z ^ (n - 1)) = Quaternion.sliceEmbed s z ^ (n - 1) :=
      (Quaternion.sliceStarAlgHom hs).map_pow z (n - 1)
    rw [Quaternion.sliceEmbed_mul hs, hn, hp]
  rwa [h2] at h1

theorem isRightSliceRegularOn_pow (n : ℕ) (Ω : Set ℍ) :
    IsRightSliceRegularOn (fun q : ℍ ↦ ComplexQuaternion.ofQuat (q ^ n)) Ω :=
  fun _ hs z _ ↦ ⟨_, hasRightSliceDerivAt_pow hs z n⟩

/-- **Example 1 (`\label{exa_sr}`, polynomial case)**: left-coefficient polynomials
$q \mapsto \sum_{k \in u} a_k q^k$ with $a_k \in \mathbb{M}$ are right slice regular on
$\mathbb{H}$. -/
theorem isRightSliceRegularOn_sum_left_const {ι : Type*} (u : Finset ι)
    (a : ι → ComplexQuaternion) (n : ι → ℕ) (Ω : Set ℍ) :
    IsRightSliceRegularOn (fun q : ℍ ↦ ∑ k ∈ u, a k * ComplexQuaternion.ofQuat (q ^ n k)) Ω :=
  IsRightSliceRegularOn.sum u fun k _ ↦ (isRightSliceRegularOn_pow (n k) Ω).const_mul (a k)

private theorem summable_nat_mul_pow_mul_norm_of_lt {a : ℕ → ComplexQuaternion} {R : ℝ}
    (hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ ‖a k‖ * r ^ k))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) :
    Summable (fun k : ℕ ↦ (k : ℝ) * r ^ (k - 1) * ‖a k‖) := by
  set r₁ : ℝ := (r + R) / 2 with hr₁_def
  have hr₁_pos : 0 < r₁ := by linarith
  have hrr₁ : r < r₁ := by linarith
  have hr₁R : r₁ < R := by linarith
  have hq0 : 0 ≤ r / r₁ := div_nonneg hr0 hr₁_pos.le
  have hq1 : ‖r / r₁‖ < 1 := by rw [Real.norm_of_nonneg hq0, div_lt_one hr₁_pos]; exact hrr₁
  have hmaj : Summable (fun m : ℕ ↦ r₁⁻¹ * ((m : ℝ) ^ 1 * (r / r₁) ^ m + (r / r₁) ^ m)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq1).add
      (summable_geometric_of_lt_one hq0 ((div_lt_one hr₁_pos).mpr hrr₁))).mul_left r₁⁻¹
  have htail : ∀ᶠ m : ℕ in atTop, ‖a (m + 1)‖ * r₁ ^ (m + 1) ≤ 1 :=
    (((summable_nat_add_iff 1).mpr (hconv r₁ hr₁_pos.le hr₁R)).tendsto_atTop_zero).eventually
      (ge_mem_nhds zero_lt_one)
  rw [← summable_nat_add_iff 1]
  refine hmaj.of_norm_bounded_eventually_nat ?_
  filter_upwards [htail] with m hm
  simp only [Nat.add_sub_cancel]
  rw [Real.norm_of_nonneg (by positivity)]
  have hr₁m : r₁ ^ m ≠ 0 := pow_ne_zero m hr₁_pos.ne'
  have hid : ((m + 1 : ℕ) : ℝ) * r ^ m * ‖a (m + 1)‖ =
      r₁⁻¹ * ((m : ℝ) ^ 1 * (r / r₁) ^ m + (r / r₁) ^ m) * (‖a (m + 1)‖ * r₁ ^ (m + 1)) := by
    rw [pow_one, div_pow, pow_succ r₁ m]; field_simp [hr₁_pos.ne', hr₁m]; push_cast; ring
  rw [hid]
  exact mul_le_of_le_one_right (by positivity) hm

private noncomputable def sliceLeftMulCLML (s : ℍ) :
    ComplexQuaternion →L[ℝ] (ℂ →L[ℝ] ComplexQuaternion) :=
  LinearMap.mkContinuous
    { toFun := sliceLeftMulCLM s
      map_add' := sliceLeftMulCLM_add s
      map_smul' := fun r b ↦ by
        simp only [RingHom.id_apply, rsmul_module_eq]
        exact sliceLeftMulCLM_smul s r b }
    (‖ComplexQuaternion.ofQuat s‖ + 1)
    fun b ↦ by
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, sliceLeftMulCLM_apply]
      have hh : ‖ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s h)‖ ≤
          (‖ComplexQuaternion.ofQuat s‖ + 1) * ‖h‖ := by
        have hse : Quaternion.sliceEmbed s h = (h.re : ℍ) + h.im • s := rfl
        rw [hse, ComplexQuaternion.norm_ofQuat]
        calc ‖(h.re : ℍ) + h.im • s‖
            ≤ ‖(h.re : ℍ)‖ + ‖h.im • s‖ := norm_add_le _ _
          _ = |h.re| + |h.im| * ‖s‖ := by
              rw [Quaternion.norm_coe, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖h‖ + ‖h‖ * ‖ComplexQuaternion.ofQuat s‖ := by
              rw [ComplexQuaternion.norm_ofQuat]
              have hre_le : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
              have him_le : |h.im| ≤ ‖h‖ := Complex.abs_im_le_norm h
              nlinarith [norm_nonneg s]
          _ = (‖ComplexQuaternion.ofQuat s‖ + 1) * ‖h‖ := by ring
      calc ‖b * ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s h)‖
          ≤ ‖b‖ * ‖ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s h)‖ := norm_mul_le _ _
        _ ≤ ‖b‖ * ((‖ComplexQuaternion.ofQuat s‖ + 1) * ‖h‖) :=
            mul_le_mul_of_nonneg_left hh (norm_nonneg b)
        _ = (‖ComplexQuaternion.ofQuat s‖ + 1) * ‖b‖ * ‖h‖ := by ring

private theorem sliceLeftMulCLML_apply (s : ℍ) (b : ComplexQuaternion) :
    sliceLeftMulCLML s b = sliceLeftMulCLM s b :=
  rfl

/-- **Example 1 (`\label{exa_sr}`, convergent power series)**: for any sequence $a_k \in \mathbb{M}$
such that $\sum_{k \ge 0} \|a_k\| \|q\|^k$ converges on the open ball $\{q \in \mathbb{H} \mid
\|q\| < R\}$, the series $F(q) = \sum_{k \ge 0} a_k q^k$ is right slice regular on $B(0, R)$. -/
theorem isRightSliceRegularOn_tsum_left_const (a : ℕ → ComplexQuaternion) {R : ℝ}
    (hsumm : ∀ q ∈ Metric.ball (0 : ℍ) R, Summable (fun k : ℕ ↦ ‖a k‖ * ‖q‖ ^ k)) :
    IsRightSliceRegularOn (fun q : ℍ ↦ ∑' k : ℕ, a k * ComplexQuaternion.ofQuat (q ^ k))
      (Metric.ball (0 : ℍ) R) := by
  intro s hs z hz
  have hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ ‖a k‖ * r ^ k) := by
    intro r hr0 hrR
    have hmem : Quaternion.sliceEmbed s (r : ℂ) ∈ Metric.ball (0 : ℍ) R := by
      rw [Metric.mem_ball, dist_zero_right, Quaternion.norm_sliceEmbed hs, Complex.norm_real,
        Real.norm_of_nonneg hr0]
      exact hrR
    have hnorm : ‖Quaternion.sliceEmbed s (r : ℂ)‖ = r := by
      rw [Quaternion.norm_sliceEmbed hs, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hsum := hsumm _ hmem
    rwa [hnorm] at hsum
  have hznorm : ‖z‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right, Quaternion.norm_sliceEmbed hs] using hz
  set r : ℝ := (‖z‖ + R) / 2 with hr_def
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hznorm
  have hr_pos : 0 < r := by linarith [norm_nonneg z]
  have hzr : ‖z‖ < r := by linarith
  have hrR : r < R := by linarith
  have hu := summable_nat_mul_pow_mul_norm_of_lt hconv hr_pos.le hrR
  let f : ℕ → ℂ → ComplexQuaternion :=
    fun k w ↦ a k * ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s w ^ k)
  let f' : ℕ → ℂ → ℂ →L[ℝ] ComplexQuaternion :=
    fun k w ↦ sliceLeftMulCLM s
      (a k * ComplexQuaternion.ofQuat ((k : ℍ) * Quaternion.sliceEmbed s w ^ (k - 1)))
  have hdiff : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, HasFDerivAt (f k) (f' k w) w :=
    fun k w _ ↦ (hasRightSliceDerivAt_pow hs w k).const_mul (a k)
  have hbound : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖f' k w‖ ≤ (k : ℝ) * r ^ (k - 1) * ‖a k‖ := by
    intro k w hw
    have hw_le : ‖w‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro h
    simp only [f', sliceLeftMulCLM_apply]
    calc ‖(a k * ComplexQuaternion.ofQuat ((k : ℍ) * Quaternion.sliceEmbed s w ^ (k - 1))) *
            ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s h)‖
        ≤ (‖a k‖ * ‖ComplexQuaternion.ofQuat ((k : ℍ) * Quaternion.sliceEmbed s w ^ (k - 1))‖) *
            ‖ComplexQuaternion.ofQuat (Quaternion.sliceEmbed s h)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖a k‖ * ((k : ℝ) * ‖w‖ ^ (k - 1))) * ‖h‖ := by
          rw [ComplexQuaternion.norm_ofQuat, norm_mul, ← Quaternion.coe_natCast,
            Quaternion.norm_coe, Real.norm_natCast, norm_pow,
            Quaternion.norm_sliceEmbed hs, ComplexQuaternion.norm_ofQuat,
            Quaternion.norm_sliceEmbed hs]
      _ ≤ ((k : ℝ) * r ^ (k - 1) * ‖a k‖) * ‖h‖ := by
          have hkpow : (k : ℝ) * ‖w‖ ^ (k - 1) ≤ (k : ℝ) * r ^ (k - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le _) (Nat.cast_nonneg k)
          have hmul1 : ‖a k‖ * ((k : ℝ) * ‖w‖ ^ (k - 1)) ≤ (k : ℝ) * r ^ (k - 1) * ‖a k‖ := by
            nlinarith [norm_nonneg (a k)]
          exact mul_le_mul_of_nonneg_right hmul1 (norm_nonneg h)
  have hf0 : Summable (fun k : ℕ ↦ f k 0) := by
    refine Summable.of_norm_bounded (hconv 0 le_rfl hR_pos) fun k ↦ ?_
    simp only [f]
    refine (norm_mul_le _ _).trans_eq ?_
    rw [ComplexQuaternion.norm_ofQuat, norm_pow, Quaternion.sliceEmbed_zero, norm_zero]
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hdiff hbound (Metric.mem_ball_self hr_pos) hf0
    (by simpa [Metric.mem_ball, dist_zero_right] using hzr)
  have hu' : Summable (fun k : ℕ ↦ ‖a k‖ * ((k : ℝ) * r ^ (k - 1))) :=
    hu.congr fun k ↦ by ring
  have hsum_b : Summable (fun k : ℕ ↦
      a k * ComplexQuaternion.ofQuat ((k : ℍ) * Quaternion.sliceEmbed s z ^ (k - 1))) := by
    refine Summable.of_norm_bounded hu' fun k ↦ ?_
    calc ‖a k * ComplexQuaternion.ofQuat ((k : ℍ) * Quaternion.sliceEmbed s z ^ (k - 1))‖
        ≤ ‖a k‖ * ‖ComplexQuaternion.ofQuat ((k : ℍ) * Quaternion.sliceEmbed s z ^ (k - 1))‖ :=
          norm_mul_le _ _
      _ = ‖a k‖ * ((k : ℝ) * ‖z‖ ^ (k - 1)) := by
          rw [ComplexQuaternion.norm_ofQuat, norm_mul, ← Quaternion.coe_natCast,
            Quaternion.norm_coe, Real.norm_natCast, norm_pow,
            Quaternion.norm_sliceEmbed hs]
      _ ≤ ‖a k‖ * ((k : ℝ) * r ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr.le _)
              (Nat.cast_nonneg k))
            (norm_nonneg (a k))
  have htsum_eq : (∑' k : ℕ, f' k z) =
      sliceLeftMulCLM s (∑' k : ℕ,
        a k * ComplexQuaternion.ofQuat ((k : ℍ) * Quaternion.sliceEmbed s z ^ (k - 1))) := by
    simp only [f', ← sliceLeftMulCLML_apply]
    exact ((sliceLeftMulCLML s).map_tsum hsum_b).symm
  rw [htsum_eq] at htsum
  exact ⟨_, htsum⟩

end RightSliceRegular

end Papers.arxiv_1905_13051
