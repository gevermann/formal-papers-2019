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

public import Papers.arxiv_1905_13051.AnalyticCalculus
public import PaperLib.Analysis.Quaternion.SliceRegular.Extension

/-!
# Slice Representation and Equivalence of Slice Regularity and $Q$-Regularity (Section 6, Part II)

This module formalizes the second half of Section 6 of Florian-Horia Vasilescu,
*Quaternionic Regularity via Analytic Functional Calculus* (`arXiv:1905.13051v1`):

1. **Slice representation formulas (`Remark 10`, `\label{repres_form}`; `Proposition 3`,
   Eq. (14), `\label{reprez}`)**:
   For any map $F : \mathbb{C} \to \mathbb{M}$ (in particular any stem function $F \in
   \mathcal{O}_s(U, \mathbb{M})$), any $\mathfrak{s} \in \mathbb{S}$, and any $x, y \in \mathbb{R}$,
   $$F(x + i y) = F_{\mathbb{H}}(x + y \mathfrak{s})\,\iota_+(\mathfrak{s}) +
   F_{\mathbb{H}}(x - y \mathfrak{s})\,\iota_-(\mathfrak{s}), \qquad
   F(x - i y) = F_{\mathbb{H}}(x - y \mathfrak{s})\,\iota_+(\mathfrak{s}) +
   F_{\mathbb{H}}(x + y \mathfrak{s})\,\iota_-(\mathfrak{s}).$$
2. **Extension from a single complex slice (`Lemma 3`, `\label{equiv-ons-dom}`)**:
   For an open conjugate-symmetric set $U \subseteq \mathbb{C}$ and a fixed unit imaginary
   quaternion $\mathfrak{s} \in \mathbb{S}$, any function $\Psi : \mathbb{H} \to \mathbb{H}$ that
   is right slice regular along $\mathfrak{s}$ on $U$ agrees on
   $U_{\mathfrak{s}} = \iota_{\mathfrak{s}}(U)$ with a $Q$-regular function
   $\Phi \in \mathcal{R}(U_{\mathbb{H}}, \mathbb{H})$.
3. **Equivalence of right slice regularity and $Q$-regularity (`Theorem 6`,
   `\label{equiv-ons-dom1}`)**:
   - Every $Q$-regular function $\Phi \in \mathcal{R}(\Omega, \mathbb{H})$ on a spectrally
     saturated open set $\Omega \subseteq \mathbb{H}$ is right slice regular on $\Omega$.
   - Conversely, if $\Omega \subseteq \mathbb{H}$ is a spectrally saturated open set every
     connected component of which meets $\mathbb{R}$ (in particular, if $\Omega$ is an axially
     symmetric slice domain), then every right slice-regular function on $\Omega$ is $Q$-regular
     on $\Omega$.
   - On spectrally saturated open product domains disjoint from $\mathbb{R}$ such as the
     path-connected domain $\Omega = \mathbb{H} \setminus \mathbb{R}$ (where each complex slice
     $\Omega_{\mathfrak{s}} \cong \mathbb{C} \setminus \mathbb{R}$ is disconnected), right slice
     regularity does not imply $Q$-regularity (`product_domain_rightSliceRegular_not_isQRegularOn`).
-/

@[expose] public section

open Filter Set Topology Complex
open scoped Quaternion Real

namespace Papers.arxiv_1905_13051

open ComplexQuaternion

/-! ### 1. Slice Representation Formulas (`Remark 10`, `\label{repres_form}`;
`Proposition 3`, `\label{reprez}`) -/

section SliceRepresentation

/-- **Proposition 3 (`\label{reprez}`, positive branch)**: for any $F : \mathbb{C} \to
\mathbb{M}$, any unit imaginary quaternion $\mathfrak{s} \in \mathbb{S}$, and any $x, y \in
\mathbb{R}$,
$$F(x + i y) = F_{\mathbb{H}}(x + y \mathfrak{s})\,\iota_+(\mathfrak{s}) +
F_{\mathbb{H}}(x - y \mathfrak{s})\,\iota_-(\mathfrak{s}).$$ -/
theorem quatFuncCalc_repr_plus (F : ℂ → ComplexQuaternion) {s : ℍ}
    (hs : s ∈ Quaternion.imaginaryUnitSphere) (x y : ℝ) :
    F ⟨x, y⟩ =
      quatFuncCalc F (Quaternion.sliceEmbed s ⟨x, y⟩) * spectralIdemPlus s +
        quatFuncCalc F (Quaternion.sliceEmbed s ⟨x, -y⟩) * spectralIdemMinus s := by
  set z : ℂ := ⟨x, y⟩
  have hstar : star z = ⟨x, -y⟩ := rfl
  rw [← hstar, quatFuncCalc_sliceEmbed F hs z, quatFuncCalc_sliceEmbed F hs (star z), star_star]
  rw [add_mul, mul_assoc (F z), spectralIdemPlus_mul_self hs,
    mul_assoc (F (star z)), spectralIdemMinus_mul_spectralIdemPlus hs, mul_zero, add_zero]
  rw [add_mul, mul_assoc (F (star z)), spectralIdemPlus_mul_spectralIdemMinus hs, mul_zero,
    zero_add, mul_assoc (F z), spectralIdemMinus_mul_self hs]
  rw [← mul_add, spectralIdemPlus_add_spectralIdemMinus, mul_one]

/-- **Proposition 3 (`\label{reprez}`, negative branch, repaired)**: for any $F : \mathbb{C} \to
\mathbb{M}$, any unit imaginary quaternion $\mathfrak{s} \in \mathbb{S}$, and any $x, y \in
\mathbb{R}$,
$$F(x - i y) = F_{\mathbb{H}}(x - y \mathfrak{s})\,\iota_+(\mathfrak{s}) +
F_{\mathbb{H}}(x + y \mathfrak{s})\,\iota_-(\mathfrak{s}),$$
matching equations Eq. (12)–Eq. (13) of the paper (correcting the $\mp$/$\pm$
sign swap in the combined display Eq. (14)). -/
theorem quatFuncCalc_repr_minus (F : ℂ → ComplexQuaternion) {s : ℍ}
    (hs : s ∈ Quaternion.imaginaryUnitSphere) (x y : ℝ) :
    F ⟨x, -y⟩ =
      quatFuncCalc F (Quaternion.sliceEmbed s ⟨x, -y⟩) * spectralIdemPlus s +
        quatFuncCalc F (Quaternion.sliceEmbed s ⟨x, y⟩) * spectralIdemMinus s := by
  have h := quatFuncCalc_repr_plus F hs x (-y)
  have hneg : ({ re := x, im := -(-y) } : ℂ) = ⟨x, y⟩ := Complex.ext rfl (neg_neg y)
  simpa only [hneg] using h

/-- Counterexample showing why the combined $\mp$/$\pm$ sign choice in Eq. (14) fails on
the negative branch: taking $F(z) = z$, $x = 0$, $y = 1$, and $\mathfrak{s} = \mathbf{i}$, the
right-hand side with $\iota_-$ and $\iota_+$ swapped evaluates to $i \neq -i = F(-i)$. -/
theorem quatFuncCalc_repr_minus_counterexample :
    let F : ℂ → ComplexQuaternion := fun z ↦ z • (1 : ComplexQuaternion)
    let s : ℍ := ⟨0, 1, 0, 0⟩
    s ∈ Quaternion.imaginaryUnitSphere ∧
      F ⟨0, -1⟩ ≠
        quatFuncCalc F (Quaternion.sliceEmbed s ⟨0, -1⟩) * spectralIdemMinus s +
          quatFuncCalc F (Quaternion.sliceEmbed s ⟨0, 1⟩) * spectralIdemPlus s := by
  intro F s
  have hs : s ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
  refine ⟨hs, ?_⟩
  have h := quatFuncCalc_repr_plus F hs 0 1
  intro heq
  have h01 : ({ re := (0 : ℝ), im := (1 : ℝ) } : ℂ) = Complex.I := Complex.ext rfl rfl
  have h0m1 : ({ re := (0 : ℝ), im := (-1 : ℝ) } : ℂ) = -Complex.I :=
    Complex.ext (by simp) (by simp)
  rw [h01, h0m1] at h heq
  have hI : (Complex.I • (1 : ComplexQuaternion)) = (-Complex.I) • (1 : ComplexQuaternion) := by
    calc Complex.I • (1 : ComplexQuaternion)
        = F Complex.I := rfl
      _ = quatFuncCalc F (Quaternion.sliceEmbed s Complex.I) * spectralIdemPlus s +
            quatFuncCalc F (Quaternion.sliceEmbed s (-Complex.I)) * spectralIdemMinus s := h
      _ = quatFuncCalc F (Quaternion.sliceEmbed s (-Complex.I)) * spectralIdemMinus s +
            quatFuncCalc F (Quaternion.sliceEmbed s Complex.I) * spectralIdemPlus s := add_comm _ _
      _ = F (-Complex.I) := heq.symm
      _ = (-Complex.I) • (1 : ComplexQuaternion) := rfl
  have h1 : (1 : ComplexQuaternion) = -(1 : ComplexQuaternion) := by
    have := congrArg (fun x : ComplexQuaternion ↦ (-Complex.I) • x) hI
    simpa [smul_smul] using this
  have hre := congrArg (fun x : ComplexQuaternion ↦ x.re.re) h1
  norm_num at hre

/-- **Proposition 3 (`\label{reprez}`, explicit $(1 \mp i\mathfrak{s})/2$ form)**:
$$F(x + i y) = F_{\mathbb{H}}(x + y\mathfrak{s})\left(\frac{1 - i\mathfrak{s}}{2}\right) +
F_{\mathbb{H}}(x - y\mathfrak{s})\left(\frac{1 + i\mathfrak{s}}{2}\right).$$ -/
theorem quatFuncCalc_repr_plus_explicit (F : ℂ → ComplexQuaternion) {s : ℍ}
    (hs : s ∈ Quaternion.imaginaryUnitSphere) (x y : ℝ) :
    F ⟨x, y⟩ =
      quatFuncCalc F ((x : ℍ) + y • s) *
          ((2 : ℂ)⁻¹ • (1 - Complex.I • ComplexQuaternion.ofQuat s)) +
        quatFuncCalc F ((x : ℍ) - y • s) *
          ((2 : ℂ)⁻¹ • (1 + Complex.I • ComplexQuaternion.ofQuat s)) := by
  have hp : Quaternion.sliceEmbed s ⟨x, y⟩ = (x : ℍ) + y • s := rfl
  have hm : Quaternion.sliceEmbed s ⟨x, -y⟩ = (x : ℍ) - y • s := by
    simp only [Quaternion.sliceEmbed_def, neg_smul, sub_eq_add_neg]
  rw [← hp, ← hm, ← spectralIdemPlus_def, ← spectralIdemMinus_def]
  exact quatFuncCalc_repr_plus F hs x y

/-- **Proposition 3 (`\label{reprez}`, stem-function form)**: for $F \in \mathcal{S}(U,
\mathbb{M})$ and $x \pm i y \in U$, $F(x \pm i y)$ is recovered from $F_{\mathbb{H}}(x \pm
y\mathfrak{s}) \in \mathbb{H}$. -/
theorem stemQuatFuncCalc_repr_plus {U : Set ℂ} {hU : IsConjSymmetric U}
    (F : StemFunction hU) {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere)
    {x y : ℝ} (hxy : ({ re := x, im := y } : ℂ) ∈ U) :
    F.toFun ⟨{ re := x, im := y }, hxy⟩ =
      ComplexQuaternion.ofQuat (stemQuatFuncCalc F (Quaternion.sliceEmbed s ⟨x, y⟩)) *
          spectralIdemPlus s +
        ComplexQuaternion.ofQuat (stemQuatFuncCalc F (Quaternion.sliceEmbed s ⟨x, -y⟩)) *
          spectralIdemMinus s := by
  have hxy_star : ({ re := x, im := -y } : ℂ) ∈ U := (hU { re := x, im := y }).mp hxy
  have hp_mem : Quaternion.sliceEmbed s ⟨x, y⟩ ∈ spectralHull U := by
    rw [mem_spectralHull_iff, quatSpectrum_sliceEmbed hs ⟨x, y⟩]
    intro w hw
    rcases hw with rfl | rfl
    · exact hxy
    · exact hxy_star
  have hm_mem : Quaternion.sliceEmbed s ⟨x, -y⟩ ∈ spectralHull U := by
    rw [mem_spectralHull_iff, quatSpectrum_sliceEmbed hs ⟨x, -y⟩]
    intro w hw
    rcases hw with rfl | rfl
    · exact hxy_star
    · have hst : star ({ re := x, im := -y } : ℂ) = { re := x, im := y } :=
        Complex.ext rfl (neg_neg y)
      rwa [hst]
  rw [ofQuat_stemQuatFuncCalc F hp_mem, ofQuat_stemQuatFuncCalc F hm_mem,
    ← F.extendByZero_apply ⟨{ re := x, im := y }, hxy⟩]
  exact quatFuncCalc_repr_plus F.extendByZero hs x y

theorem stemQuatFuncCalc_repr_minus {U : Set ℂ} {hU : IsConjSymmetric U}
    (F : StemFunction hU) {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere)
    {x y : ℝ} (hxy : ({ re := x, im := y } : ℂ) ∈ U) :
    F.toFun ⟨{ re := x, im := -y }, (hU { re := x, im := y }).mp hxy⟩ =
      ComplexQuaternion.ofQuat (stemQuatFuncCalc F (Quaternion.sliceEmbed s ⟨x, -y⟩)) *
          spectralIdemPlus s +
        ComplexQuaternion.ofQuat (stemQuatFuncCalc F (Quaternion.sliceEmbed s ⟨x, y⟩)) *
          spectralIdemMinus s := by
  have h := stemQuatFuncCalc_repr_plus F hs (x := x) (y := -y) ((hU { re := x, im := y }).mp hxy)
  have hneg : ({ re := x, im := -(-y) } : ℂ) = ⟨x, y⟩ := Complex.ext rfl (neg_neg y)
  simpa only [hneg] using h

end SliceRepresentation

/-! ### 2. Extension from a Single Slice (`Lemma 3`, `\label{equiv-ons-dom}`) -/

section SingleSliceExtension

/-- **Lemma 3 (`\label{equiv-ons-dom}`, unbundled form)**: let $U \subseteq \mathbb{C}$ be open
and conjugate symmetric, let $\mathfrak{s} \in \mathbb{S}$, and let $\Psi : \mathbb{H} \to
\mathbb{H}$ be right slice regular along $\mathfrak{s}$ on $U$. Then there exists a $Q$-regular
function $\Phi$ on $U_{\mathbb{H}}$ agreeing with $\Psi$ on $U_{\mathfrak{s}} =
\iota_{\mathfrak{s}}(U)$. -/
theorem exists_isQRegularOn_eqOn_sliceImage {U : Set ℂ} (hU_open : IsOpen U)
    (hU : IsConjSymmetric U) {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere)
    {Ψ : ℍ → ℍ}
    (hΨ : ∀ z ∈ U, ∃ b : ComplexQuaternion,
      HasRightSliceDerivAt (ComplexQuaternion.ofQuat ∘ Ψ) s z b) :
    ∃ Φ : ℍ → ℍ,
      IsQRegularOn (IsOpen.isOpen_spectralHull hU_open) (isSpectrallySaturated_spectralHull U) Φ ∧
        ∀ q ∈ sliceImage s U, Φ q = Ψ q := by
  let g : ℂ → ComplexQuaternion := fun w ↦ ComplexQuaternion.ofQuat (Ψ (Quaternion.sliceEmbed s w))
  let F : ℂ → ComplexQuaternion := fun w ↦
    g w * spectralIdemPlus s + g (star w) * spectralIdemMinus s
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z hz
    have hstarz : star z ∈ U := (hU z).mp hz
    obtain ⟨b₁, hb₁⟩ := hΨ z hz
    obtain ⟨b₂, hb₂⟩ := hΨ (star z) hstarz
    obtain ⟨L₁, hL₁, _, hCR₁⟩ := (hasRightSliceDerivAt_iff_cullen_cauchy_riemann hs).mp hb₁
    obtain ⟨L₂, hL₂, _, hCR₂⟩ := (hasRightSliceDerivAt_iff_cullen_cauchy_riemann hs).mp hb₂
    let R_plus : ComplexQuaternion →L[ℝ] ComplexQuaternion :=
      (((ContinuousLinearMap.mul ℂ ComplexQuaternion).flip (spectralIdemPlus s)).restrictScalars ℝ)
    let R_minus : ComplexQuaternion →L[ℝ] ComplexQuaternion :=
      (((ContinuousLinearMap.mul ℂ ComplexQuaternion).flip (spectralIdemMinus s)).restrictScalars ℝ)
    have h1 : HasFDerivAt (fun w ↦ g w * spectralIdemPlus s) (R_plus.comp L₁) z :=
      R_plus.hasFDerivAt.comp z hL₁
    have h2 : HasFDerivAt (fun w ↦ g (star w) * spectralIdemMinus s)
        (R_minus.comp (L₂.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z :=
      R_minus.hasFDerivAt.comp z (hL₂.comp z Complex.conjCLE.hasFDerivAt)
    let L : ℂ →L[ℝ] ComplexQuaternion :=
      R_plus.comp L₁ + R_minus.comp (L₂.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))
    have hFL : HasFDerivAt F L z := h1.add h2
    have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
      rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs,
        ofQuat_neg, ofQuat_one]
    have hL₁I : L₁ Complex.I = L₁ 1 * ComplexQuaternion.ofQuat s := by
      have h := congrArg (fun x ↦ x * ComplexQuaternion.ofQuat s) hCR₁
      simp only [zero_mul, add_mul, mul_assoc, hs2, mul_neg_one] at h
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h)).symm
    have hL₂I : L₂ Complex.I = L₂ 1 * ComplexQuaternion.ofQuat s := by
      have h := congrArg (fun x ↦ x * ComplexQuaternion.ofQuat s) hCR₂
      simp only [zero_mul, add_mul, mul_assoc, hs2, mul_neg_one] at h
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h)).symm
    have hLI : L Complex.I = Complex.I • L 1 := by
      have hconj1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
      have hconjI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := by
        simp [Complex.conj_I]
      have hL1_val : L 1 = L₁ 1 * spectralIdemPlus s + L₂ 1 * spectralIdemMinus s := by
        simp [L, R_plus, R_minus, hconj1]
      have hLI_val : L Complex.I =
          L₁ Complex.I * spectralIdemPlus s + L₂ (-Complex.I) * spectralIdemMinus s := by
        simp [L, R_plus, R_minus, hconjI]
      have hterm1 : L₁ Complex.I * spectralIdemPlus s =
          Complex.I • (L₁ 1 * spectralIdemPlus s) := by
        rw [hL₁I, mul_assoc, ofQuat_mul_spectralIdemPlus hs, ← mul_smul_comm]
      have hterm2 : L₂ (-Complex.I) * spectralIdemMinus s =
          Complex.I • (L₂ 1 * spectralIdemMinus s) := by
        rw [map_neg, hL₂I, neg_mul, mul_assoc, ofQuat_mul_spectralIdemMinus hs, neg_smul, mul_neg,
          neg_neg, ← mul_smul_comm]
      rw [hLI_val, hL1_val, hterm1, hterm2, smul_add]
    let LC : ℂ →L[ℂ] ComplexQuaternion := ContinuousLinearMap.toSpanSingleton ℂ (L 1)
    have hLC_eq : LC.restrictScalars ℝ = L := by
      refine ContinuousLinearMap.ext fun h ↦ ?_
      have hh : h = h.re • (1 : ℂ) + h.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      have h1 : (LC.restrictScalars ℝ) 1 = L 1 := by simp [LC]
      have hI : (LC.restrictScalars ℝ) Complex.I = L Complex.I := by
        change (Complex.I : ℂ) • L 1 = L Complex.I
        exact hLI.symm
      rw [hh, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
        map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, h1, hI]
    rw [← hLC_eq] at hFL
    have hFL_C : HasFDerivAt F LC z := by
      rw [hasFDerivAt_iff_isLittleO] at hFL ⊢
      exact hFL
    have hdiff_at : DifferentiableAt ℂ F z := ⟨LC, hFL_C⟩
    exact hdiff_at.differentiableWithinAt
  have hF_stem : IsStemFunction F U := by
    intro z _
    simp only [F, g, map_add, map_mul, conjM_ofQuat, conjM_spectralIdemPlus,
      conjM_spectralIdemMinus, star_star, add_comm]
  have hsupp_eq : spectralSupport (spectralHull U) = U :=
    hU.spectralSupport_spectralHull
  let Fhol : HolomorphicStemFunction
      (IsOpen.isOpen_spectralSupport (IsOpen.isOpen_spectralHull hU_open)
        (isSpectrallySaturated_spectralHull U))
      (isConjSymmetric_spectralSupport (spectralHull U)) :=
    { toFun := fun z ↦ F z.1
      isStem' := fun z ↦ hF_stem z.1 (Eq.mp (congrArg (z.1 ∈ ·) hsupp_eq) z.2)
      holo' := by
        refine ⟨F, ?_, fun _ ↦ rfl⟩
        rwa [hsupp_eq] }
  refine ⟨stemQuatFuncCalc Fhol.toStemFunction, ⟨Fhol, fun _ _ ↦ rfl⟩, ?_⟩
  rintro _ ⟨z, hzU, rfl⟩
  have hq_mem : Quaternion.sliceEmbed s z ∈ spectralHull U := by
    rw [mem_spectralHull_iff, quatSpectrum_sliceEmbed hs z]
    intro w hw
    rcases hw with rfl | rfl
    · exact hzU
    · exact (hU z).mp hzU
  have hq_mem' : Quaternion.sliceEmbed s z ∈ spectralHull (spectralSupport (spectralHull U)) := by
    rwa [hsupp_eq]
  apply ComplexQuaternion.ofQuat_injective
  rw [ofQuat_stemQuatFuncCalc Fhol.toStemFunction hq_mem']
  have hheq : quatFuncCalc Fhol.toStemFunction.extendByZero (Quaternion.sliceEmbed s z) =
      quatFuncCalc F (Quaternion.sliceEmbed s z) := by
    have hp_mem : quatEigenvalPlus (Quaternion.sliceEmbed s z) ∈
        spectralSupport (spectralHull U) := by
      rw [hsupp_eq]
      exact hq_mem (quatEigenvalPlus_mem_quatSpectrum _)
    have hm_mem : quatEigenvalMinus (Quaternion.sliceEmbed s z) ∈
        spectralSupport (spectralHull U) := by
      rw [hsupp_eq]
      exact hq_mem (quatEigenvalMinus_mem_quatSpectrum _)
    have hp := Fhol.toStemFunction.extendByZero_apply ⟨_, hp_mem⟩
    have hm := Fhol.toStemFunction.extendByZero_apply ⟨_, hm_mem⟩
    rw [quatFuncCalc_def, hp, hm]
    rfl
  rw [hheq, quatFuncCalc_sliceEmbed F hs z]
  simp only [F, g, star_star]
  rw [add_mul, mul_assoc (ComplexQuaternion.ofQuat (Ψ (Quaternion.sliceEmbed s z))),
    spectralIdemPlus_mul_self hs,
    mul_assoc (ComplexQuaternion.ofQuat (Ψ (Quaternion.sliceEmbed s (star z)))),
    spectralIdemMinus_mul_spectralIdemPlus hs, mul_zero, add_zero]
  rw [add_mul, mul_assoc (ComplexQuaternion.ofQuat (Ψ (Quaternion.sliceEmbed s (star z)))),
    spectralIdemPlus_mul_spectralIdemMinus hs, mul_zero, zero_add,
    mul_assoc (ComplexQuaternion.ofQuat (Ψ (Quaternion.sliceEmbed s z))),
    spectralIdemMinus_mul_self hs]
  rw [← mul_add, spectralIdemPlus_add_spectralIdemMinus, mul_one]

/-- **Lemma 3 (`\label{equiv-ons-dom}`, bundled $\mathcal{R}(U_{\mathbb{H}}, \mathbb{H})$
form)**: for $U \subseteq \mathbb{C}$ open and conjugate symmetric, $\mathfrak{s} \in \mathbb{S}$,
and $\Psi : \mathbb{H} \to \mathbb{H}$ right slice regular along $\mathfrak{s}$ on $U$, there
exists $\Phi \in \mathcal{R}(U_{\mathbb{H}}, \mathbb{H})$ agreeing with $\Psi$ on
$U_{\mathfrak{s}}$. -/
theorem exists_qRegularFun_eqOn_sliceImage {U : Set ℂ} (hU_open : IsOpen U)
    (hU : IsConjSymmetric U) {s : ℍ} (hs : s ∈ Quaternion.imaginaryUnitSphere)
    {Ψ : ℍ → ℍ}
    (hΨ : ∀ z ∈ U, ∃ b : ComplexQuaternion,
      HasRightSliceDerivAt (ComplexQuaternion.ofQuat ∘ Ψ) s z b) :
    ∃ Φ : QRegularFun (IsOpen.isOpen_spectralHull hU_open) (isSpectrallySaturated_spectralHull U),
      ∀ (z : ℂ) (hz : z ∈ U),
        Φ ⟨Quaternion.sliceEmbed s z, by
          rw [mem_spectralHull_iff, quatSpectrum_sliceEmbed hs z]
          intro w hw
          rcases hw with hw1 | hw2
          · rw [hw1]; exact hz
          · rw [hw2]; exact (hU z).mp hz⟩ = Ψ (Quaternion.sliceEmbed s z) := by
  obtain ⟨Φ₀, ⟨Fhol, hFhol⟩, hslice⟩ := exists_isQRegularOn_eqOn_sliceImage hU_open hU hs hΨ
  refine ⟨⟨fun q ↦ Φ₀ q.1, ⟨Fhol, fun q ↦ hFhol q.1 q.2⟩⟩, fun z hz ↦ ?_⟩
  exact hslice (Quaternion.sliceEmbed s z) ⟨z, hz, rfl⟩

end SingleSliceExtension

/-! ### 3. Equivalence of Right Slice Regularity and $Q$-Regularity (`Theorem 6`,
`\label{equiv-ons-dom1}`) and Counterexample on Product Domains -/

section EquivalenceAndCounterexample

/-- **Theorem 6 (`\label{equiv-ons-dom1}`, direction $(ii) \Rightarrow (i)$)**: every
$Q$-regular function $\Phi$ on a spectrally saturated open set $\Omega \subseteq \mathbb{H}$ is
right slice regular on $\Omega$. -/
theorem isRightSliceRegularOn_of_isQRegularOn {Ω : Set ℍ} (hΩ_open : IsOpen Ω)
    (hsat : IsSpectrallySaturated Ω) {Φ : ℍ → ℍ}
    (hΦ : IsQRegularOn hΩ_open hsat Φ) :
    IsRightSliceRegularOn (ComplexQuaternion.ofQuat ∘ Φ) Ω := by
  obtain ⟨Fhol, hFhol⟩ := hΦ
  have hU_open := IsOpen.isOpen_spectralSupport hΩ_open hsat
  have hU_sym := isConjSymmetric_spectralSupport Ω
  have hreg := isRightSliceRegularOn_quatFuncCalc hU_open hU_sym Fhol.differentiableOn_ambientFun
  intro s hs z hz
  have hqΩ : Quaternion.sliceEmbed s z ∈ Ω := hz
  have hqU : Quaternion.sliceEmbed s z ∈ spectralHull (spectralSupport Ω) := by
    rwa [hsat.spectralHull_spectralSupport]
  obtain ⟨b, hb⟩ := hreg s hs z hqU
  refine ⟨b, hb.congr_of_eventuallyEq ?_⟩
  have hopen_pre : IsOpen (Quaternion.slicePreimage s Ω) := by
    have hfun : Quaternion.sliceEmbed s = ⇑(Quaternion.sliceEmbedCLM s) :=
      funext fun w ↦ (Quaternion.sliceEmbedCLM_apply s w).symm
    rw [Quaternion.slicePreimage_def, hfun]
    exact hΩ_open.preimage (Quaternion.sliceEmbedCLM s).continuous
  filter_upwards [hopen_pre.mem_nhds hz] with w hw
  have hwU : Quaternion.sliceEmbed s w ∈ spectralHull (spectralSupport Ω) := by
    rwa [hsat.spectralHull_spectralSupport]
  change ComplexQuaternion.ofQuat (Φ (Quaternion.sliceEmbed s w)) =
    quatFuncCalc Fhol.ambientFun (Quaternion.sliceEmbed s w)
  rw [hFhol (Quaternion.sliceEmbed s w) hw, ofQuat_stemQuatFuncCalc Fhol.toStemFunction hwU]
  have hp_mem : quatEigenvalPlus (Quaternion.sliceEmbed s w) ∈ spectralSupport Ω :=
    hwU (quatEigenvalPlus_mem_quatSpectrum _)
  have hm_mem : quatEigenvalMinus (Quaternion.sliceEmbed s w) ∈ spectralSupport Ω :=
    hwU (quatEigenvalMinus_mem_quatSpectrum _)
  have hp := Fhol.toStemFunction.extendByZero_apply ⟨_, hp_mem⟩
  have hm := Fhol.toStemFunction.extendByZero_apply ⟨_, hm_mem⟩
  have hp_amb := Fhol.ambientFun_apply ⟨_, hp_mem⟩
  have hm_amb := Fhol.ambientFun_apply ⟨_, hm_mem⟩
  rw [quatFuncCalc_def, quatFuncCalc_def, hp, hm, hp_amb, hm_amb]
  rfl

private theorem isLeftSliceRegularOn_conjReflect {Ω : Set ℍ}
    (hsym : Quaternion.IsAxiallySymmetric Ω) {Φ : ℍ → ℍ}
    (hΦ : IsRightSliceRegularOn (ComplexQuaternion.ofQuat ∘ Φ) Ω) :
    Quaternion.IsLeftSliceRegularOn (fun q ↦ star (Φ (star q))) Ω := by
  have hre_cont : Continuous (fun a : ComplexQuaternion ↦ a.re) := by
    have hentry : ∀ i j : Fin 2, Continuous (fun a : ComplexQuaternion ↦
        ComplexQuaternion.toMatrixTwoCLE a i j) := by
      intro i j
      have h1 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i) := continuous_apply i
      have h2 : Continuous (fun r : Fin 2 → ℂ ↦ r j) := continuous_apply j
      exact (h2.comp h1).comp ComplexQuaternion.toMatrixTwoCLE.continuous
    have h_eq : (fun a : ComplexQuaternion ↦ a.re) = fun a ↦
        (ComplexQuaternion.ofMatrixTwoFun (ComplexQuaternion.toMatrixTwoCLE a)).re := by
      funext a
      exact congrArg ComplexQuaternion.re (ComplexQuaternion.ofMatrixTwoFun_toMatrixTwoFun a).symm
    have h_decomp : (fun a : ComplexQuaternion ↦
        (ComplexQuaternion.ofMatrixTwoFun (ComplexQuaternion.toMatrixTwoCLE a)).re) =
        fun a ↦
          (((((2⁻¹ : ℝ) : ℂ) * (ComplexQuaternion.toMatrixTwoCLE a 0 0 +
              ComplexQuaternion.toMatrixTwoCLE a 1 1)).re : ℝ) : ℍ) +
          (((-((2⁻¹ : ℝ) : ℂ) * Complex.I * (ComplexQuaternion.toMatrixTwoCLE a 0 0 -
              ComplexQuaternion.toMatrixTwoCLE a 1 1)).re)) • (⟨0, 1, 0, 0⟩ : ℍ) +
          ((((2⁻¹ : ℝ) : ℂ) * (ComplexQuaternion.toMatrixTwoCLE a 0 1 -
              ComplexQuaternion.toMatrixTwoCLE a 1 0)).re) • (⟨0, 0, 1, 0⟩ : ℍ) +
          (((-((2⁻¹ : ℝ) : ℂ) * Complex.I * (ComplexQuaternion.toMatrixTwoCLE a 0 1 +
              ComplexQuaternion.toMatrixTwoCLE a 1 0)).re)) • (⟨0, 0, 0, 1⟩ : ℍ) := by
      funext a
      rw [ComplexQuaternion.ofMatrixTwoFun_def]
      ext <;> simp [Quaternion.inv_def, Quaternion.normSq]; ring
    rw [h_eq, h_decomp]
    have h00 := hentry 0 0
    have h01 := hentry 0 1
    have h10 := hentry 1 0
    have h11 := hentry 1 1
    have hc0 : Continuous (fun a : ComplexQuaternion ↦
        (((2⁻¹ : ℝ) : ℂ) * (ComplexQuaternion.toMatrixTwoCLE a 0 0 +
          ComplexQuaternion.toMatrixTwoCLE a 1 1)).re) :=
      Complex.continuous_re.comp (continuous_const.mul (h00.add h11))
    have hc1 : Continuous (fun a : ComplexQuaternion ↦
        (-((2⁻¹ : ℝ) : ℂ) * Complex.I * (ComplexQuaternion.toMatrixTwoCLE a 0 0 -
          ComplexQuaternion.toMatrixTwoCLE a 1 1)).re) :=
      Complex.continuous_re.comp (continuous_const.mul (h00.sub h11))
    have hc2 : Continuous (fun a : ComplexQuaternion ↦
        (((2⁻¹ : ℝ) : ℂ) * (ComplexQuaternion.toMatrixTwoCLE a 0 1 -
          ComplexQuaternion.toMatrixTwoCLE a 1 0)).re) :=
      Complex.continuous_re.comp (continuous_const.mul (h01.sub h10))
    have hc3 : Continuous (fun a : ComplexQuaternion ↦
        (-((2⁻¹ : ℝ) : ℂ) * Complex.I * (ComplexQuaternion.toMatrixTwoCLE a 0 1 +
          ComplexQuaternion.toMatrixTwoCLE a 1 0)).re) :=
      Complex.continuous_re.comp (continuous_const.mul (h01.add h10))
    exact (((Quaternion.continuous_coe.comp hc0).add (hc1.smul continuous_const)).add
      (hc2.smul continuous_const)).add (hc3.smul continuous_const)
  let reCLM : ComplexQuaternion →L[ℝ] ℍ :=
    { toLinearMap :=
        { toFun := ComplexQuaternion.re
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r a ↦ by
            rw [← algebraMap_smul ℂ, ComplexQuaternion.csmul_re]
            simp }
      cont := hre_cont }
  intro I hI z hz
  have hstarz : star z ∈ Quaternion.slicePreimage I Ω :=
    (Quaternion.star_mem_slicePreimage_iff hsym hI).mpr hz
  obtain ⟨b, hb⟩ := hΦ I hI (star z) hstarz
  obtain ⟨L, hL, _, hCR⟩ := (hasRightSliceDerivAt_iff_cullen_cauchy_riemann hI).mp hb
  have hL_range : ∀ h : ℂ, ∃ q : ℍ, L h = ComplexQuaternion.ofQuat q := by
    intro h
    have hd : HasDerivAt (fun t : ℝ ↦ ComplexQuaternion.ofQuat
        (Φ (Quaternion.sliceEmbed I (star z + (t : ℂ) * h)))) (L h) 0 := by
      have h1 : HasFDerivAt
          (fun t : ℝ ↦
            ComplexQuaternion.ofQuat (Φ (Quaternion.sliceEmbed I (star z + (t : ℂ) * h))))
          (L.comp ((ContinuousLinearMap.toSpanSingleton ℝ h))) 0 := by
        have hlin : HasFDerivAt (fun t : ℝ ↦ star z + (t : ℂ) * h)
            (ContinuousLinearMap.toSpanSingleton ℝ h) 0 := by
          simpa [Complex.real_smul] using
            ((ContinuousLinearMap.toSpanSingleton ℝ h).hasFDerivAt.const_add (star z))
        have hL0 : HasFDerivAt (fun w ↦ ComplexQuaternion.ofQuat (Φ (Quaternion.sliceEmbed I w)))
            L (star z + ((0 : ℝ) : ℂ) * h) := by
          simpa using hL
        exact hL0.comp (0 : ℝ) hlin
      simpa using h1.hasDerivAt
    have hdiff :
        DifferentiableAt ℝ (fun t : ℝ ↦ Φ (Quaternion.sliceEmbed I (star z + (t : ℂ) * h))) 0 :=
      reCLM.differentiableAt.comp (0 : ℝ) hd.differentiableAt
    refine ⟨deriv (fun t : ℝ ↦ Φ (Quaternion.sliceEmbed I (star z + (t : ℂ) * h))) 0, ?_⟩
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ ComplexQuaternion.ofQuat (Φ (Quaternion.sliceEmbed I (star z + (t : ℂ) * h))))
        (ComplexQuaternion.ofQuat
          (deriv (fun t : ℝ ↦ Φ (Quaternion.sliceEmbed I (star z + (t : ℂ) * h))) 0)) 0 := by
      have h1 := (ComplexQuaternion.ofQuatLI.toContinuousLinearMap.hasFDerivAt.comp (0 : ℝ)
        hdiff.hasFDerivAt).hasDerivAt
      exact h1
    exact HasDerivAt.unique hd hd2
  choose L_H hL_H using hL_range
  let g : ℂ → ℍ := fun w ↦ Φ (Quaternion.sliceEmbed I w)
  have hg_fderiv : HasFDerivAt g (reCLM.comp L) (star z) :=
    reCLM.hasFDerivAt.comp (star z) hL
  let L_real : ℂ →L[ℝ] ℍ := reCLM.comp L
  have hL_real_eq : ∀ h : ℂ, L_real h = L_H h := by
    intro h
    simp only [L_real, ContinuousLinearMap.comp_apply, reCLM, ContinuousLinearMap.coe_mk', hL_H h]
    rfl
  have hCR_H : L_real 1 + L_real Complex.I * I = 0 := by
    apply ComplexQuaternion.ofQuat_injective
    rw [ofQuat_zero, ofQuat_add, ofQuat_mul]
    have h1 : ComplexQuaternion.ofQuat (L_real 1) = L 1 := by
      rw [hL_real_eq 1, ← hL_H 1]
    have hI_val : ComplexQuaternion.ofQuat (L_real Complex.I) = L Complex.I := by
      rw [hL_real_eq Complex.I, ← hL_H Complex.I]
    rw [h1, hI_val]
    exact hCR
  let starCLM : ℍ →L[ℝ] ℍ :=
    { toLinearMap :=
        { toFun := star
          map_add' := star_add
          map_smul' := fun r q ↦ by simp }
      cont := continuous_star }
  let L_conj : ℂ →L[ℝ] ℍ := starCLM.comp (L_real.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  have hh_fderiv : HasFDerivAt (fun w : ℂ ↦ star (Φ (star (Quaternion.sliceEmbed I w))))
      L_conj z := by
    have hfun : (fun w : ℂ ↦ star (Φ (star (Quaternion.sliceEmbed I w)))) =
        fun w : ℂ ↦ starCLM (g (star w)) := by
      funext w
      have hsw : star (Quaternion.sliceEmbed I w) = Quaternion.sliceEmbed I (star w) := by
        ext <;> simp [Quaternion.sliceEmbed_def,
          Quaternion.star_eq_neg_of_mem_imaginaryUnitSphere hI]
      simp only [g, starCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hsw]
    rw [hfun]
    exact starCLM.hasFDerivAt.comp z (hg_fderiv.comp z Complex.conjCLE.hasFDerivAt)
  have hCR_conj : L_conj 1 + I * L_conj Complex.I = 0 := by
    have hconj1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
    have hconjI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := by
      simp [Complex.conj_I]
    have h1 : L_conj 1 = star (L_real 1) := by
      simp [L_conj, starCLM, hconj1]
    have hI_val : L_conj Complex.I = -star (L_real Complex.I) := by
      simp [L_conj, starCLM, hconjI]
    have hstarI : star I = -I := Quaternion.star_eq_neg_of_mem_imaginaryUnitSphere hI
    have hstar_cr := congrArg star hCR_H
    rw [star_zero, star_add, star_mul, hstarI, neg_mul] at hstar_cr
    rw [h1, hI_val, mul_neg, ← sub_eq_add_neg]
    exact hstar_cr
  exact (Quaternion.exists_hasLeftSliceDerivAt_iff_cullen_cauchy_riemann hI).mpr
    ⟨⟨L_conj, hh_fderiv⟩, by rwa [hh_fderiv.fderiv]⟩

private theorem sAxialSphere_subset_connectedComponentIn {Ω : Set ℍ}
    (hsym : Quaternion.IsAxiallySymmetric Ω) {p : ℍ} (hp : p ∈ Ω) :
    Quaternion.sAxialSphere p ⊆ connectedComponentIn Ω p := by
  have h_not_neg_one : ∀ {p₀ u : ℍ}, p₀ ∈ Ω → ‖u‖ = 1 → u ≠ -1 →
      u * p₀ * u⁻¹ ∈ connectedComponentIn Ω p₀ := by
    intro p₀ u hp₀ hu1 hune
    have hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t : ℝ) • (1 : ℍ) + t • u ≠ 0 := by
      intro t ht hzero
      have h1 : t • u = -((1 - t : ℝ) • (1 : ℍ)) := eq_neg_of_add_eq_zero_right hzero
      have hnorm := congrArg norm h1
      rw [norm_smul, hu1, mul_one, norm_neg, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hnorm
      have ht_half : t = 2⁻¹ := by linarith
      rw [ht_half] at hzero
      have h2 : (2⁻¹ : ℝ) • ((1 : ℍ) + u) = 0 := by
        have : (1 - (2⁻¹ : ℝ)) • (1 : ℍ) + (2⁻¹ : ℝ) • u = (2⁻¹ : ℝ) • ((1 : ℍ) + u) := by
          rw [smul_add]
          congr 1
          norm_num
        rwa [this] at hzero
      have h3 : (1 : ℍ) + u = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
      exact hune (eq_neg_of_add_eq_zero_right h3)
    let γ : ℝ → ℍ := fun t ↦
      let v := (1 - t : ℝ) • (1 : ℍ) + t • u
      ‖v‖⁻¹ • v
    have hγ_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ = 1 := by
      intro t ht
      have hpos : 0 < ‖(1 - t : ℝ) • (1 : ℍ) + t • u‖ := norm_pos_iff.mpr (hγ_ne t ht)
      simp only [γ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    let path : ℝ → ℍ := fun t ↦ γ t * p₀ * (γ t)⁻¹
    have hpath_cont : ContinuousOn path (Set.Icc (0 : ℝ) 1) := by
      have hv_cont : Continuous (fun t : ℝ ↦ (1 - t : ℝ) • (1 : ℍ) + t • u) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
        have hnorm_cont : ContinuousOn (fun t : ℝ ↦ ‖(1 - t : ℝ) • (1 : ℍ) + t • u‖⁻¹)
            (Set.Icc (0 : ℝ) 1) :=
          hv_cont.norm.continuousOn.inv₀ (fun t ht ↦ norm_ne_zero_iff.mpr (hγ_ne t ht))
        exact hnorm_cont.smul hv_cont.continuousOn
      have hγ_inv_cont : ContinuousOn (fun t ↦ (γ t)⁻¹) (Set.Icc (0 : ℝ) 1) :=
        hγ_cont.inv₀ (fun t ht ↦ by
          intro h0
          have := hγ_norm t ht
          simp [h0] at this)
      exact (hγ_cont.mul continuousOn_const).mul hγ_inv_cont
    have hpath_sub : path '' Set.Icc (0 : ℝ) 1 ⊆ Ω := by
      rintro _ ⟨t, ht, rfl⟩
      refine hsym hp₀ (Quaternion.mem_sAxialSphere_iff_exists_norm_one_conj.mpr ?_)
      exact ⟨γ t, hγ_norm t ht, rfl⟩
    have hpath_conn : IsConnected (path '' Set.Icc (0 : ℝ) 1) :=
      (isConnected_Icc zero_le_one).image path hpath_cont
    have hp₀_mem : p₀ ∈ path '' Set.Icc (0 : ℝ) 1 := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [path, γ]
    have hsub_comp : path '' Set.Icc (0 : ℝ) 1 ⊆ connectedComponentIn Ω p₀ :=
      hpath_conn.isPreconnected.subset_connectedComponentIn hp₀_mem hpath_sub
    refine hsub_comp ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp [path, γ, hu1]
  intro q hq
  obtain ⟨u, hu1, rfl⟩ := Quaternion.mem_sAxialSphere_iff_exists_norm_one_conj.mp hq
  by_cases hune : u = -1
  · subst hune
    set i₀ : ℍ := ⟨0, 1, 0, 0⟩
    have hi₀_norm : ‖i₀‖ = 1 :=
      Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere Quaternion.imI_mem_imaginaryUnitSphere
    have hi₀_ne : i₀ ≠ -1 := by
      intro h
      have h1 := congrArg QuaternionAlgebra.imI h
      simp [i₀] at h1
    have hstep1 : i₀ * p * i₀⁻¹ ∈ connectedComponentIn Ω p :=
      h_not_neg_one hp hi₀_norm hi₀_ne
    have hp1 : i₀ * p * i₀⁻¹ ∈ Ω := connectedComponentIn_subset Ω p hstep1
    have hstep2 : i₀ * (i₀ * p * i₀⁻¹) * i₀⁻¹ ∈ connectedComponentIn Ω (i₀ * p * i₀⁻¹) :=
      h_not_neg_one hp1 hi₀_norm hi₀_ne
    have hcomp_eq : connectedComponentIn Ω (i₀ * p * i₀⁻¹) = connectedComponentIn Ω p :=
      (connectedComponentIn_eq hstep1).symm
    rw [hcomp_eq] at hstep2
    have hi₀_sq : i₀ * i₀ = -1 := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere
      Quaternion.imI_mem_imaginaryUnitSphere
    have hi₀_inv : i₀⁻¹ = -i₀ :=
      Quaternion.inv_eq_neg_of_mem_imaginaryUnitSphere Quaternion.imI_mem_imaginaryUnitSphere
    have hneg_inv : (-1 : ℍ)⁻¹ = -1 := by simp
    have heq_neg : i₀ * (i₀ * p * i₀⁻¹) * i₀⁻¹ = (-1 : ℍ) * p * (-1 : ℍ)⁻¹ := by
      rw [hneg_inv, hi₀_inv]
      calc i₀ * (i₀ * p * (-i₀)) * (-i₀)
          = (i₀ * i₀) * p * ((-i₀) * (-i₀)) := by simp [mul_assoc]
        _ = (-1) * p * (-1) := by rw [neg_mul_neg, hi₀_sq]
    rwa [← heq_neg]
  · exact h_not_neg_one hp hu1 hune

/-- **Theorem 6 (`\label{equiv-ons-dom1}`, direction $(i) \Rightarrow (ii)$ on domains whose
connected components meet $\mathbb{R}$)**: let $\Omega \subseteq \mathbb{H}$ be a spectrally
saturated open set such that every connected component of $\Omega$ intersects $\mathbb{R}$. Then
every function $\Phi : \mathbb{H} \to \mathbb{H}$ that is right slice regular on $\Omega$ is
$Q$-regular on $\Omega$. -/
theorem isQRegularOn_of_isRightSliceRegularOn_of_connectedComponent_inter_real
    {Ω : Set ℍ} (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω)
    (hcomp : ∀ q ∈ Ω, (connectedComponentIn Ω q ∩ Set.range ((↑) : ℝ → ℍ)).Nonempty)
    {Φ : ℍ → ℍ} (hΦ : IsRightSliceRegularOn (ComplexQuaternion.ofQuat ∘ Φ) Ω) :
    IsQRegularOn hΩ_open hsat Φ := by
  obtain ⟨s, hs⟩ := Quaternion.nonempty_imaginaryUnitSphere
  have hU_open := IsOpen.isOpen_spectralSupport hΩ_open hsat
  have hU_sym := isConjSymmetric_spectralSupport Ω
  have hΩ_sym : Quaternion.IsAxiallySymmetric Ω :=
    (isAxiallySymmetric_iff_isSpectrallySaturated Ω).mpr hsat
  have hΦ_slice : ∀ z ∈ spectralSupport Ω, ∃ b : ComplexQuaternion,
      HasRightSliceDerivAt (ComplexQuaternion.ofQuat ∘ Φ) s z b := by
    intro z hzU
    have hq_mem : Quaternion.sliceEmbed s z ∈ Ω := by
      rw [← hsat.spectralHull_spectralSupport, mem_spectralHull_iff, quatSpectrum_sliceEmbed hs z]
      intro w hw
      rcases hw with rfl | rfl
      · exact hzU
      · exact (hU_sym z).mp hzU
    exact hΦ s hs z hq_mem
  obtain ⟨Ψ, hΨ_qreg, hΨ_slice⟩ := exists_isQRegularOn_eqOn_sliceImage hU_open hU_sym hs hΦ_slice
  obtain ⟨Fhol, hFhol⟩ := hΨ_qreg
  have hsupp_eq : spectralSupport (spectralHull (spectralSupport Ω)) = spectralSupport Ω := by
    rw [hsat.spectralHull_spectralSupport]
  let Fhol' : HolomorphicStemFunction
      (IsOpen.isOpen_spectralSupport hΩ_open hsat) (isConjSymmetric_spectralSupport Ω) :=
    { toFun := fun z ↦ Fhol.toFun ⟨z.1, hsupp_eq.symm ▸ z.2⟩
      isStem' := fun z ↦ Fhol.isStem' ⟨z.1, hsupp_eq.symm ▸ z.2⟩
      holo' :=
        ⟨Fhol.ambientFun,
          Fhol.differentiableOn_ambientFun.mono (fun _ hz ↦ hsupp_eq.symm ▸ hz),
          fun z ↦ Fhol.ambientFun_apply ⟨z.1, hsupp_eq.symm ▸ z.2⟩⟩ }
  have hFhol' : ∀ x ∈ spectralHull (spectralSupport Ω),
      Ψ x = stemQuatFuncCalc Fhol'.toStemFunction x := by
    intro x hx
    rw [hFhol x hx, stemQuatFuncCalc_def, stemQuatFuncCalc_def, quatFuncCalc_def, quatFuncCalc_def]
    have hp : quatEigenvalPlus x ∈ spectralSupport Ω := hx (quatEigenvalPlus_mem_quatSpectrum x)
    have hm : quatEigenvalMinus x ∈ spectralSupport Ω := hx (quatEigenvalMinus_mem_quatSpectrum x)
    rw [Fhol.toStemFunction.extendByZero_apply ⟨_, hsupp_eq.symm ▸ hp⟩,
      Fhol.toStemFunction.extendByZero_apply ⟨_, hsupp_eq.symm ▸ hm⟩,
      Fhol'.toStemFunction.extendByZero_apply ⟨_, hp⟩,
      Fhol'.toStemFunction.extendByZero_apply ⟨_, hm⟩]
    rfl
  refine ⟨Fhol', fun q hq ↦ ?_⟩
  have hΨ_rreg : IsRightSliceRegularOn (ComplexQuaternion.ofQuat ∘ Ψ) Ω := by
    have hqreg' : IsQRegularOn hΩ_open hsat Ψ := ⟨Fhol', fun x hx ↦ by
      have hx' : x ∈ spectralHull (spectralSupport Ω) := by rwa [hsat.spectralHull_spectralSupport]
      exact hFhol' x hx'⟩
    exact isRightSliceRegularOn_of_isQRegularOn hΩ_open hsat hqreg'
  set C := connectedComponentIn Ω q
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω q
  have hC_dom : Quaternion.IsSliceDomain C :=
    ⟨hΩ_open.connectedComponentIn, isPreconnected_connectedComponentIn, hcomp q hq⟩
  have hC_sym : Quaternion.IsAxiallySymmetric C := by
    intro p hp
    have hpΩ : p ∈ Ω := hC_sub hp
    have hcomp_eq : connectedComponentIn Ω p = C := (connectedComponentIn_eq hp).symm
    rw [← hcomp_eq]
    exact sAxialSphere_subset_connectedComponentIn hΩ_sym hpΩ
  have hΦ_star_lreg : Quaternion.IsLeftSliceRegularOn (fun x ↦ star (Φ (star x))) C :=
    (isLeftSliceRegularOn_conjReflect hΩ_sym hΦ).mono hC_sub
  have hΨ_star_lreg : Quaternion.IsLeftSliceRegularOn (fun x ↦ star (Ψ (star x))) C :=
    (isLeftSliceRegularOn_conjReflect hΩ_sym hΨ_rreg).mono hC_sub
  have h_agree_slice : ∀ z ∈ Quaternion.slicePreimage s C,
      star (Φ (star (Quaternion.sliceEmbed s z))) =
        star (Ψ (star (Quaternion.sliceEmbed s z))) := by
    intro z hzC
    have hszC : star z ∈ Quaternion.slicePreimage s C :=
      (Quaternion.star_mem_slicePreimage_iff hC_sym hs).mpr hzC
    have hszΩ : Quaternion.sliceEmbed s (star z) ∈ Ω := hC_sub hszC
    have hszU : star z ∈ spectralSupport Ω := by
      rw [mem_spectralSupport_iff]
      refine ⟨Quaternion.sliceEmbed s (star z), hszΩ, ?_⟩
      rw [quatSpectrum_sliceEmbed hs (star z)]
      exact Or.inl rfl
    rw [Quaternion.star_sliceEmbed hs]
    exact congrArg star (hΨ_slice (Quaternion.sliceEmbed s (star z)) ⟨star z, hszU, rfl⟩).symm
  have h_eq1 : Set.EqOn
      (Quaternion.sliceExtend s (fun z ↦ star (Ψ (star (Quaternion.sliceEmbed s z)))))
      (fun x ↦ star (Φ (star x))) C :=
    Quaternion.sliceExtend_eqOn_of_isLeftSliceRegularOn hC_dom hC_sym hs hΦ_star_lreg
      (fun z hz ↦ h_agree_slice z hz)
  have h_eq2 : Set.EqOn
      (Quaternion.sliceExtend s (fun z ↦ star (Ψ (star (Quaternion.sliceEmbed s z)))))
      (fun x ↦ star (Ψ (star x))) C :=
    Quaternion.sliceExtend_eqOn_of_isLeftSliceRegularOn hC_dom hC_sym hs hΨ_star_lreg
      (fun _ _ ↦ rfl)
  have hqC : q ∈ C := mem_connectedComponentIn hq
  have hstarqC : star q ∈ C :=
    hC_sym hqC (Quaternion.mem_sAxialSphere_iff.mpr ⟨by simp, by simp⟩)
  have hstar_eq : star (Φ (star (star q))) = star (Ψ (star (star q))) :=
    (h_eq1 hstarqC).symm.trans (h_eq2 hstarqC)
  have hΦΨ_q : Φ q = Ψ q := by
    have h1 := congrArg star hstar_eq
    simpa only [star_star] using h1
  have hq_hull : q ∈ spectralHull (spectralSupport Ω) := by
    rwa [hsat.spectralHull_spectralSupport]
  rw [hΦΨ_q, hFhol' q hq_hull]

/-- **Theorem 6 (`\label{equiv-ons-dom1}`, full equivalence on axially symmetric slice
domains)**: if $\Omega \subseteq \mathbb{H}$ is a spectrally saturated slice domain, then
$\Phi : \mathbb{H} \to \mathbb{H}$ is right slice regular on $\Omega$ if and only if $\Phi$ is
$Q$-regular on $\Omega$. -/
theorem isRightSliceRegularOn_iff_isQRegularOn_of_isSliceDomain
    {Ω : Set ℍ} (hdom : Quaternion.IsSliceDomain Ω) (hsat : IsSpectrallySaturated Ω)
    (Φ : ℍ → ℍ) :
    IsRightSliceRegularOn (ComplexQuaternion.ofQuat ∘ Φ) Ω ↔
      IsQRegularOn hdom.1 hsat Φ := by
  refine ⟨fun hΦ ↦ ?_, isRightSliceRegularOn_of_isQRegularOn hdom.1 hsat⟩
  refine isQRegularOn_of_isRightSliceRegularOn_of_connectedComponent_inter_real
    hdom.1 hsat (fun q hq ↦ ?_) hΦ
  rw [hdom.2.1.connectedComponentIn hq]
  exact hdom.2.2

/-- **Sharpness / Product-domain counterexample (`Theorem 6`, `\label{equiv-ons-dom1}`)**:
on the path-connected, spectrally saturated open product domain $\Omega = \mathbb{H} \setminus
\mathbb{R} \cong \mathbb{R} \times (\mathbb{R}^3 \setminus \{0\})$ (disjoint from $\mathbb{R}$,
where each complex slice $\Omega_{\mathfrak{s}} \cong \mathbb{C} \setminus \mathbb{R}$ is
disconnected), $\Phi(q) = \mathbf{1}_{q.\mathrm{imI} > 0}$ is locally constant along every slice
(hence slicewise right slice regular, though globally discontinuous across
$\{q.\mathrm{imI} = 0\}$), yet not $Q$-regular on $\Omega$. Globally $C^\infty$ witnesses such as
$q_1^2 / \|\mathrm{Im}(q)\|^2$ also show Theorem 6 fails on product domains even under global
differentiability. -/
theorem product_domain_rightSliceRegular_not_isQRegularOn :
    let Ω : Set ℍ := {q : ℍ | q.im ≠ 0}
    ∃ (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω) (Φ : ℍ → ℍ),
      IsRightSliceRegularOn (ComplexQuaternion.ofQuat ∘ Φ) Ω ∧
        ¬ IsQRegularOn hΩ_open hsat Φ := by
  classical
  let Ω : Set ℍ := {q : ℍ | q.im ≠ 0}
  have hΩ_open : IsOpen Ω := isOpen_ne.preimage Quaternion.continuous_im
  have hsat : IsSpectrallySaturated Ω := by
    intro h q hspec hq
    have hiff := (quatSpectrum_eq_iff h q).mp hspec
    intro him0
    apply hq
    have : ‖q.im‖ = 0 := by rw [← hiff.2, him0, norm_zero]
    exact norm_eq_zero.mp this
  let Φ : ℍ → ℍ := fun q ↦ if 0 < q.imI then 1 else 0
  refine ⟨hΩ_open, hsat, Φ, ?_, ?_⟩
  · intro s hs z hz
    have hqz : (Quaternion.sliceEmbed s z).im ≠ 0 := hz
    have hzim : z.im ≠ 0 := by
      intro h0
      apply hqz
      ext <;> simp [Quaternion.sliceEmbed_def, h0]
    refine ⟨0, ?_⟩
    rw [hasRightSliceDerivAt_def, sliceLeftMulCLM_zero]
    by_cases hs_imI : s.imI = 0
    · have hconst : (fun w : ℂ ↦ (ComplexQuaternion.ofQuat ∘ Φ) (Quaternion.sliceEmbed s w)) =
          fun _ ↦ 0 := by
        funext w
        have hw_imI : (Quaternion.sliceEmbed s w).imI = 0 := by
          simp [Quaternion.sliceEmbed_def, hs_imI]
        simp [Φ, hw_imI]
      rw [hconst]
      exact hasFDerivAt_const 0 z
    · have hcont : Continuous (fun w : ℂ ↦ w.im * s.imI) :=
        Complex.continuous_im.mul continuous_const
      have hne0 : z.im * s.imI ≠ 0 := mul_ne_zero hzim hs_imI
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hev : (fun w : ℂ ↦ (ComplexQuaternion.ofQuat ∘ Φ) (Quaternion.sliceEmbed s w)) =ᶠ[𝓝 z]
            fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with w hw
          have hw_imI : (Quaternion.sliceEmbed s w).imI = w.im * s.imI := by
            simp [Quaternion.sliceEmbed_def]
          have hnot : ¬ (0 < (Quaternion.sliceEmbed s w).imI) := by linarith
          simp [Φ, hnot]
        exact (hasFDerivAt_const (0 : ComplexQuaternion) z).congr_of_eventuallyEq hev
      · have hev : (fun w : ℂ ↦ (ComplexQuaternion.ofQuat ∘ Φ) (Quaternion.sliceEmbed s w)) =ᶠ[𝓝 z]
            fun _ ↦ 1 := by
          filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hgt] with w hw
          have hw_imI : (Quaternion.sliceEmbed s w).imI = w.im * s.imI := by
            simp [Quaternion.sliceEmbed_def]
          have hpos : 0 < (Quaternion.sliceEmbed s w).imI := by linarith
          simp [Φ, hpos, ofQuat_one]
        exact (hasFDerivAt_const (1 : ComplexQuaternion) z).congr_of_eventuallyEq hev
  · rintro ⟨Fhol, hFhol⟩
    let j₀ : ℍ := ⟨0, 0, 1, 0⟩
    let i₀ : ℍ := ⟨0, 1, 0, 0⟩
    have hj₀_sphere : j₀ ∈ Quaternion.imaginaryUnitSphere := Quaternion.imJ_mem_imaginaryUnitSphere
    have hi₀_sphere : i₀ ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
    have hj₀_mem : j₀ ∈ Ω := by
      intro h0
      exact one_ne_zero (congrArg QuaternionAlgebra.imJ h0)
    have hneg_j₀_mem : -j₀ ∈ Ω := by
      intro h0
      have : j₀.im = 0 := by simpa using h0
      exact hj₀_mem this
    have hi₀_mem : i₀ ∈ Ω := by
      intro h0
      exact one_ne_zero (congrArg QuaternionAlgebra.imI h0)
    have hΦ_j₀ : Φ j₀ = 0 := by simp [Φ, j₀]
    have hΦ_neg_j₀ : Φ (-j₀) = 0 := by simp [Φ, j₀]
    have hΦ_i₀ : Φ i₀ = 1 := by simp [Φ, i₀]
    have hse_j_pos : Quaternion.sliceEmbed j₀ ⟨0, 1⟩ = j₀ := by
      ext <;> simp [Quaternion.sliceEmbed_def, j₀]
    have hse_j_neg : Quaternion.sliceEmbed j₀ ⟨0, -1⟩ = -j₀ := by
      ext <;> simp [Quaternion.sliceEmbed_def, j₀]
    have hse_i_pos : Quaternion.sliceEmbed i₀ ⟨0, 1⟩ = i₀ := by
      ext <;> simp [Quaternion.sliceEmbed_def, i₀]
    have hI_in_U : (⟨0, 1⟩ : ℂ) ∈ spectralSupport Ω := by
      rw [mem_spectralSupport_iff]
      refine ⟨j₀, hj₀_mem, ?_⟩
      rw [← hse_j_pos, quatSpectrum_sliceEmbed hj₀_sphere]
      exact Or.inl rfl
    have hnegI_in_U : (⟨0, -1⟩ : ℂ) ∈ spectralSupport Ω :=
      (isConjSymmetric_spectralSupport Ω ⟨0, 1⟩).mp hI_in_U
    have hrepr_pos := stemQuatFuncCalc_repr_plus Fhol.toStemFunction hj₀_sphere hI_in_U
    rw [hse_j_pos, hse_j_neg, ← hFhol j₀ hj₀_mem, ← hFhol (-j₀) hneg_j₀_mem,
      hΦ_j₀, hΦ_neg_j₀, ofQuat_zero, zero_mul, zero_mul, add_zero] at hrepr_pos
    have hrepr_neg := stemQuatFuncCalc_repr_minus Fhol.toStemFunction hj₀_sphere hI_in_U
    rw [hse_j_pos, hse_j_neg, ← hFhol j₀ hj₀_mem, ← hFhol (-j₀) hneg_j₀_mem,
      hΦ_j₀, hΦ_neg_j₀, ofQuat_zero, zero_mul, zero_mul, add_zero] at hrepr_neg
    have hi₀_hull : i₀ ∈ spectralHull (spectralSupport Ω) := by
      rwa [hsat.spectralHull_spectralSupport]
    have hval := ofQuat_stemQuatFuncCalc Fhol.toStemFunction hi₀_hull
    rw [← hFhol i₀ hi₀_mem, hΦ_i₀, ofQuat_one, ← hse_i_pos] at hval
    have h10 : (1 : ComplexQuaternion) = 0 := by
      have hp := Fhol.toStemFunction.extendByZero_apply ⟨_, hI_in_U⟩
      have hm := Fhol.toStemFunction.extendByZero_apply ⟨_, hnegI_in_U⟩
      have hstar : star (⟨0, 1⟩ : ℂ) = ⟨0, -1⟩ := rfl
      rw [quatFuncCalc_sliceEmbed Fhol.toStemFunction.extendByZero hi₀_sphere ⟨0, 1⟩, hstar, hp, hm,
        hrepr_pos, hrepr_neg, zero_mul, zero_mul, add_zero] at hval
      exact hval
    exact one_ne_zero (congrArg (fun x : ℍ ↦ x.re) (congrArg ComplexQuaternion.re h10))

end EquivalenceAndCounterexample

end Papers.arxiv_1905_13051
