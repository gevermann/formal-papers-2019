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

public import Papers.arxiv_1905_13051.Spectrum

/-!
# General Quaternionic Functional Calculus via Stem Functions (Section 4)

This module formalizes Section 4 of Florian-Horia Vasilescu,
*Quaternionic Regularity via Analytic Functional Calculus* (`arXiv:1905.13051v1`):

1. **Scalar-type operator functional calculus (`Remark 3`, `\label{GFC}`)**:
   The left multiplication operator
   $L_q = s_+(q) P_+(q) + s_-(q) P_-(q) \in \mathcal{B}(\mathbb{M})$
   admits an operator functional calculus
   $$F(L_q) = F(s_+(q)) \cdot P_+(q) + F(s_-(q)) \cdot P_-(q) \in \mathcal{B}(\mathbb{M})$$
   for arbitrary maps $F : \mathbb{C} \to \mathbb{M}$, whose evaluation at $1 \in \mathbb{M}$
   recovers $F_{\mathbb{H}}(q)$.
2. **Conjugate symmetry, spectral saturation & axial symmetry (`Definition 2` `\label{consym}`,
   `Remark 4` `\label{consymr}`, `Lemma 2` `\label{UH_tildeU}`)**:
   - Conjugate-symmetric subsets $S \subseteq \mathbb{C}$ (`IsConjSymmetric`), spectrally saturated
     subsets $A \subseteq \mathbb{H}$ (`IsSpectrallySaturated`), spectral support
     $\mathfrak{S}(A) = \bigcup_{q \in A} \sigma(q)$ (`spectralSupport`), and spectral hull
     $S_{\mathbb{H}} = \{q \in \mathbb{H} \mid \sigma(q) \subseteq S\}$ (`spectralHull`).
   - Galois-type bijection between conjugate-symmetric subsets of $\mathbb{C}$ and spectrally
     saturated subsets of $\mathbb{H}$, preservation of openness in both directions,
     $(\mathbb{D}_r)_{\mathbb{H}} = B_{\mathbb{H}}(0, r)$, and equivalence of spectral saturation
     with axial symmetry (`Quaternion.IsAxiallySymmetric`, `Lemma 2`).
3. **Stem functions & general functional calculus (`Definition 3` `\label{stem}`,
   `Definition 4` `\label{funccalc}`, `Theorem 2` `\label{sym_spec}`, `Remark 5` `\label{zeros}`,
   `Theorem 3` `\label{gfc}`)**:
   - $\mathbb{M}$-valued stem functions $\mathcal{S}(U, \mathbb{M})$ and $\mathbb{C}$-valued stem
     functions $\mathcal{S}(U)$.
   - Definition of $F_{\mathbb{H}}(q) = F(s_+(q))\iota_+(\mathfrak{s}_{\tilde{q}}) +
     F(s_-(q))\iota_-(\mathfrak{s}_{\tilde{q}})$.
   - **Theorem 2 (`\label{sym_spec}`) & Corollary 1**: $F_{\mathbb{H}}(q) \in \mathbb{H}$ for all
     $q \in U_{\mathbb{H}}$ if and only if $F \in \mathcal{S}(U, \mathbb{M})$.
   - **Remark 5 (`\label{zeros}`)**: the source's pointwise zero-set equality
     $\mathcal{Z}(F_{\mathbb{H}}) = \{q \in U_{\mathbb{H}} \mid \sigma(q) \subseteq
     \mathcal{Z}(F)\}$ fails for non-scalar stem functions (`remark_zeros_counterexample`), while
     the pointwise right-ideal characterization (`quatFuncCalc_eq_zero_iff_idem`) and the
     axial-sphere characterization (`quatFuncCalc_eq_zero_on_sphere_iff`) hold.
   - **Theorem 3 (`\label{gfc}`)**: $F \mapsto F_{\mathbb{H}}$ is an injective $\mathbb{R}$-linear
     map $\mathcal{S}(U, \mathbb{M}) \to \mathcal{F}(\Omega, \mathbb{H})$ satisfying
     $(F f)_{\mathbb{H}} = F_{\mathbb{H}} f_{\mathbb{H}}$, and restricts to a unital injective
     $\mathbb{R}$-algebra homomorphism $\mathcal{S}(U) \to \mathcal{F}(\Omega, \mathbb{H})$.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_1905_13051

open ComplexQuaternion

/-! ### 1. Scalar-type operator functional calculus (`Remark 3`, `\label{GFC}`) -/

section ScalarTypeCalculus

/-- **Remark 3 (`\label{GFC}`)**: scalar-type spectral representation
$L_q = s_+(q) P_+(q) + s_-(q) P_-(q) \in \mathcal{B}(\mathbb{M})$ for every $q \in \mathbb{H}$. -/
theorem leftMulOp_eq_smul_spectralProjPlus_add_smul_spectralProjMinus (q : ℍ) :
    leftMulOp q =
      quatEigenvalPlus q • spectralProjPlus q + quatEigenvalMinus q • spectralProjMinus q := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp only [leftMulOp_apply, add_apply, smul_apply,
    spectralProjPlus_apply, spectralProjMinus_apply]
  have hq : ComplexQuaternion.ofQuat q =
      quatEigenvalPlus q • spectralIdemPlus (imagUnit q) +
        quatEigenvalMinus q • spectralIdemMinus (imagUnit q) := by
    calc ComplexQuaternion.ofQuat q
        = ComplexQuaternion.ofQuat q *
            (spectralIdemPlus (imagUnit q) + spectralIdemMinus (imagUnit q)) := by
          rw [spectralIdemPlus_add_spectralIdemMinus, mul_one]
      _ = ComplexQuaternion.ofQuat q * spectralIdemPlus (imagUnit q) +
            ComplexQuaternion.ofQuat q * spectralIdemMinus (imagUnit q) := by rw [mul_add]
      _ = quatEigenvalPlus q • spectralIdemPlus (imagUnit q) +
            quatEigenvalMinus q • spectralIdemMinus (imagUnit q) := by
          rw [ofQuat_mul_spectralIdemPlus_imagUnit, ofQuat_mul_spectralIdemMinus_imagUnit]
  calc ComplexQuaternion.ofQuat q * a
      = (quatEigenvalPlus q • spectralIdemPlus (imagUnit q) +
          quatEigenvalMinus q • spectralIdemMinus (imagUnit q)) * a := by rw [hq]
    _ = quatEigenvalPlus q • (spectralIdemPlus (imagUnit q) * a) +
          quatEigenvalMinus q • (spectralIdemMinus (imagUnit q) * a) := by
        rw [add_mul, smul_mul_assoc, smul_mul_assoc]

/-- Left operator functional calculus $F(L_q) = F(s_+(q)) \cdot P_+(q) + F(s_-(q)) \cdot P_-(q)
\in \mathcal{B}(\mathbb{M})$ for an arbitrary map $F : \mathbb{C} \to \mathbb{M}$
(`Remark 3`, `\label{GFC}`). -/
noncomputable def opFuncCalc (F : ℂ → ComplexQuaternion) (q : ℍ) :
    ComplexQuaternion →L[ℂ] ComplexQuaternion :=
  (ContinuousLinearMap.mul ℂ ComplexQuaternion (F (quatEigenvalPlus q))).comp
      (spectralProjPlus q) +
    (ContinuousLinearMap.mul ℂ ComplexQuaternion (F (quatEigenvalMinus q))).comp
      (spectralProjMinus q)

@[simp]
theorem opFuncCalc_apply (F : ℂ → ComplexQuaternion) (q : ℍ) (a : ComplexQuaternion) :
    opFuncCalc F q a =
      F (quatEigenvalPlus q) * (spectralIdemPlus (imagUnit q) * a) +
        F (quatEigenvalMinus q) * (spectralIdemMinus (imagUnit q) * a) := by
  simp [opFuncCalc]

/-- Scalar-valued restriction
$f(L_q) = f(s_+(q)) P_+(q) + f(s_-(q)) P_-(q) \in \mathcal{B}(\mathbb{M})$
for $f : \mathbb{C} \to \mathbb{C}$ (`Remark 3`, `\label{GFC}`). -/
noncomputable def scalarOpFuncCalc (f : ℂ → ℂ) (q : ℍ) :
    ComplexQuaternion →L[ℂ] ComplexQuaternion :=
  f (quatEigenvalPlus q) • spectralProjPlus q + f (quatEigenvalMinus q) • spectralProjMinus q

theorem scalarOpFuncCalc_eq_opFuncCalc (f : ℂ → ℂ) (q : ℍ) :
    scalarOpFuncCalc f q = opFuncCalc (fun c ↦ algebraMap ℂ ComplexQuaternion (f c)) q := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp [scalarOpFuncCalc, opFuncCalc, Algebra.smul_def]

end ScalarTypeCalculus

/-! ### 2. Conjugate symmetry, spectral saturation & axial symmetry
(`Definition 2` `\label{consym}`, `Remark 4` `\label{consymr}`, `Lemma 2` `\label{UH_tildeU}`) -/

section SpectralSaturation

/-- **Definition 2(1) (`\label{consym}`)**: a subset $S \subseteq \mathbb{C}$ is
*conjugate symmetric* if $\zeta \in S \iff \bar{\zeta} \in S$. -/
def IsConjSymmetric (S : Set ℂ) : Prop :=
  ∀ c : ℂ, c ∈ S ↔ star c ∈ S

/-- **Definition 2(2) (`\label{consym}`)**: a subset $A \subseteq \mathbb{H}$ is
*spectrally saturated* if whenever $\sigma(h) = \sigma(q)$ with $q \in A$, we also have
$h \in A$. -/
def IsSpectrallySaturated (A : Set ℍ) : Prop :=
  ∀ ⦃h q : ℍ⦄, quatSpectrum h = quatSpectrum q → q ∈ A → h ∈ A

/-- Spectral support $\mathfrak{S}(A) = \bigcup_{q \in A} \sigma(q) \subseteq \mathbb{C}$ of a
subset $A \subseteq \mathbb{H}$ (`Definition 2(2)`, `\label{consym}`). -/
noncomputable def spectralSupport (A : Set ℍ) : Set ℂ :=
  ⋃ q ∈ A, quatSpectrum q

/-- Spectral hull $S_{\mathbb{H}} = \{q \in \mathbb{H} \mid \sigma(q) \subseteq S\} \subseteq
\mathbb{H}$ of a subset $S \subseteq \mathbb{C}$ (`Definition 2(2)`, `\label{consym}`). -/
noncomputable def spectralHull (S : Set ℂ) : Set ℍ :=
  {q : ℍ | quatSpectrum q ⊆ S}

@[simp]
theorem mem_spectralSupport_iff {A : Set ℍ} {c : ℂ} :
    c ∈ spectralSupport A ↔ ∃ q ∈ A, c ∈ quatSpectrum q := by
  simp [spectralSupport]

@[simp]
theorem mem_spectralHull_iff {S : Set ℂ} {q : ℍ} :
    q ∈ spectralHull S ↔ quatSpectrum q ⊆ S :=
  Iff.rfl

/-- **Remark 4(1) (`\label{consymr}`)**: $\mathfrak{S}(A)$ is conjugate symmetric for every
$A \subseteq \mathbb{H}$. -/
theorem isConjSymmetric_spectralSupport (A : Set ℍ) :
    IsConjSymmetric (spectralSupport A) := by
  have hstar : ∀ {q : ℍ} {c : ℂ}, c ∈ quatSpectrum q → star c ∈ quatSpectrum q := by
    intro q c hc
    rcases mem_quatSpectrum_iff.mp hc with rfl | rfl
    · rw [star_quatEigenvalPlus]
      exact quatEigenvalMinus_mem_quatSpectrum q
    · rw [star_quatEigenvalMinus]
      exact quatEigenvalPlus_mem_quatSpectrum q
  intro c
  simp only [mem_spectralSupport_iff]
  constructor
  · rintro ⟨q, hq, hc⟩
    exact ⟨q, hq, hstar hc⟩
  · rintro ⟨q, hq, hc⟩
    refine ⟨q, hq, ?_⟩
    simpa using hstar hc

/-- **Remark 4(1) (`\label{consymr}`)**: $S_{\mathbb{H}}$ is spectrally saturated for every
$S \subseteq \mathbb{C}$. -/
theorem isSpectrallySaturated_spectralHull (S : Set ℂ) :
    IsSpectrallySaturated (spectralHull S) := by
  intro h q hspec hq
  rw [mem_spectralHull_iff, hspec]
  exact hq

/-- **Remark 4(1) (`\label{consymr}`)**: $\mathfrak{S}(S_{\mathbb{H}}) = S$ whenever
$S \subseteq \mathbb{C}$ is conjugate symmetric. -/
theorem IsConjSymmetric.spectralSupport_spectralHull {S : Set ℂ} (hS : IsConjSymmetric S) :
    spectralSupport (spectralHull S) = S := by
  ext c
  simp only [mem_spectralSupport_iff, mem_spectralHull_iff]
  constructor
  · rintro ⟨q, hsub, hc⟩
    exact hsub hc
  · intro hc
    obtain ⟨s, hs⟩ := Quaternion.nonempty_imaginaryUnitSphere
    refine ⟨Quaternion.sliceEmbed s c, ?_, ?_⟩
    · rw [quatSpectrum_sliceEmbed hs c]
      intro w hw
      rcases hw with rfl | rfl
      · exact hc
      · exact (hS c).mp hc
    · rw [quatSpectrum_sliceEmbed hs c]
      exact Or.inl rfl

/-- **Remark 4(1) (`\label{consymr}`)**: $S \mapsto S_{\mathbb{H}}$ is injective on
conjugate-symmetric subsets of $\mathbb{C}$. -/
theorem spectralHull_injective_on_conjSymmetric {S T : Set ℂ}
    (hS : IsConjSymmetric S) (hT : IsConjSymmetric T)
    (h : spectralHull S = spectralHull T) : S = T := by
  rw [← hS.spectralSupport_spectralHull, ← hT.spectralSupport_spectralHull, h]

/-- **Remark 4(1) (`\label{consymr}`)**: $(\mathfrak{S}(A))_{\mathbb{H}} = A$ whenever
$A \subseteq \mathbb{H}$ is spectrally saturated. -/
theorem IsSpectrallySaturated.spectralHull_spectralSupport {A : Set ℍ}
    (hA : IsSpectrallySaturated A) :
    spectralHull (spectralSupport A) = A := by
  ext q
  rw [mem_spectralHull_iff]
  constructor
  · intro hsub
    have hmem : quatEigenvalPlus q ∈ spectralSupport A :=
      hsub (quatEigenvalPlus_mem_quatSpectrum q)
    rw [mem_spectralSupport_iff] at hmem
    obtain ⟨p, hpA, hp_mem⟩ := hmem
    have hspec : quatSpectrum q = quatSpectrum p := by
      rw [quatSpectrum_eq_iff]
      rcases mem_quatSpectrum_iff.mp hp_mem with h1 | h1
      · exact ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
      · have hre : q.re = p.re := congrArg Complex.re h1
        have him : ‖q.im‖ = -‖p.im‖ := congrArg Complex.im h1
        have h0q : ‖q.im‖ = 0 := by linarith [norm_nonneg q.im, norm_nonneg p.im]
        have h0p : ‖p.im‖ = 0 := by linarith [norm_nonneg q.im, norm_nonneg p.im]
        exact ⟨hre, h0q.trans h0p.symm⟩
    exact hA hspec hpA
  · intro hq c hc
    rw [mem_spectralSupport_iff]
    exact ⟨q, hq, hc⟩

/-- **Remark 4(1) (`\label{consymr}`)**: for spectrally saturated $A \subseteq \mathbb{H}$ and
conjugate-symmetric $S \subseteq \mathbb{C}$, $A = S_{\mathbb{H}} \iff S = \mathfrak{S}(A)$. -/
theorem IsSpectrallySaturated.eq_spectralHull_iff_eq_spectralSupport {A : Set ℍ}
    (hA : IsSpectrallySaturated A) {S : Set ℂ} (hS : IsConjSymmetric S) :
    A = spectralHull S ↔ S = spectralSupport A := by
  constructor
  · rintro rfl
    exact hS.spectralSupport_spectralHull.symm
  · rintro rfl
    exact hA.spectralHull_spectralSupport.symm

/-- **Lemma 2 (`\label{UH_tildeU}`)**: a subset $\Omega \subseteq \mathbb{H}$ is axially symmetric
if and only if it is spectrally saturated. -/
theorem isAxiallySymmetric_iff_isSpectrallySaturated (Ω : Set ℍ) :
    Quaternion.IsAxiallySymmetric Ω ↔ IsSpectrallySaturated Ω := by
  constructor
  · intro hax h q hspec hq
    have hmem : h ∈ Quaternion.sAxialSphere q :=
      (quatSpectrum_eq_iff_mem_sAxialSphere q h).mp hspec.symm
    exact hax hq hmem
  · intro hsat q hq h hmem
    have hspec : quatSpectrum h = quatSpectrum q :=
      ((quatSpectrum_eq_iff_mem_sAxialSphere q h).mpr hmem).symm
    exact hsat hspec hq

/-- **Remark 4(2) (`\label{consymr}`)**: if $\Omega \subseteq \mathbb{H}$ is open and spectrally
saturated, then $\mathfrak{S}(\Omega) \subseteq \mathbb{C}$ is open. -/
theorem IsOpen.isOpen_spectralSupport {Ω : Set ℍ} (hΩ : IsOpen Ω)
    (hsat : IsSpectrallySaturated Ω) : IsOpen (spectralSupport Ω) := by
  obtain ⟨s, hs⟩ := Quaternion.nonempty_imaginaryUnitSphere
  have heq : spectralSupport Ω = Quaternion.slicePreimage s Ω := by
    ext c
    simp only [mem_spectralSupport_iff, Quaternion.slicePreimage_def]
    constructor
    · rintro ⟨q, hq, hc⟩
      have hspec : quatSpectrum (Quaternion.sliceEmbed s c) = quatSpectrum q := by
        rw [quatSpectrum_sliceEmbed hs c]
        rcases mem_quatSpectrum_iff.mp hc with h1 | h1
        · subst h1
          rw [quatSpectrum_def, ← star_quatEigenvalPlus]
        · rw [h1, star_quatEigenvalMinus, quatSpectrum_def, ← star_quatEigenvalPlus,
            Set.pair_comm]
      exact hsat hspec hq
    · intro hmem
      refine ⟨Quaternion.sliceEmbed s c, hmem, ?_⟩
      rw [quatSpectrum_sliceEmbed hs c]
      exact Or.inl rfl
  rw [heq]
  have hfun : Quaternion.sliceEmbed s = ⇑(Quaternion.sliceEmbedCLM s) :=
    funext fun w ↦ (Quaternion.sliceEmbedCLM_apply s w).symm
  rw [Quaternion.slicePreimage_def, hfun]
  exact hΩ.preimage (Quaternion.sliceEmbedCLM s).continuous

/-- **Remark 4(2) (`\label{consymr}`)**: if $U \subseteq \mathbb{C}$ is open, then
$U_{\mathbb{H}} = \{q \in \mathbb{H} \mid \sigma(q) \subseteq U\}$ is open in $\mathbb{H}$. -/
theorem IsOpen.isOpen_spectralHull {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (spectralHull U) := by
  have hcont_re : Continuous (fun q : ℍ ↦ (q.re : ℂ)) :=
    Complex.continuous_ofReal.comp Quaternion.continuous_re
  have hcont_im : Continuous (fun q : ℍ ↦ (‖q.im‖ : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_norm.comp Quaternion.continuous_im)
  have hplus_fun : quatEigenvalPlus =
      fun q : ℍ ↦ (q.re : ℂ) + (‖q.im‖ : ℂ) * Complex.I := by
    funext q
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus_def]
  have hminus_fun : quatEigenvalMinus =
      fun q : ℍ ↦ (q.re : ℂ) - (‖q.im‖ : ℂ) * Complex.I := by
    funext q
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalMinus_def]
  have hplus_cont : Continuous quatEigenvalPlus := by
    rw [hplus_fun]
    exact hcont_re.add (hcont_im.mul continuous_const)
  have hminus_cont : Continuous quatEigenvalMinus := by
    rw [hminus_fun]
    exact hcont_re.sub (hcont_im.mul continuous_const)
  have heq : spectralHull U =
      (quatEigenvalPlus ⁻¹' U) ∩ (quatEigenvalMinus ⁻¹' U) := by
    ext q
    simp [spectralHull, quatSpectrum_def, Set.insert_subset_iff]
  rw [heq]
  exact (hU.preimage hplus_cont).inter (hU.preimage hminus_cont)

/-- **Remark 4(2) (`\label{consymr}`)**: for every $r > 0$, the spectral hull of the open complex
disk $\mathbb{D}_r = \{\zeta \in \mathbb{C} \mid \|\zeta\| < r\}$ is the open quaternionic ball
$B_{\mathbb{H}}(0, r) = \{q \in \mathbb{H} \mid \|q\| < r\}$. -/
theorem spectralHull_ball_zero (r : ℝ) :
    spectralHull (Metric.ball (0 : ℂ) r) = Metric.ball (0 : ℍ) r := by
  ext q
  have hnorm_plus : ‖quatEigenvalPlus q‖ = ‖q‖ := by
    have hsq : ‖quatEigenvalPlus q‖ ^ 2 = ‖q‖ ^ 2 := by
      have hre : (quatEigenvalPlus q).re = q.re := by simp [quatEigenvalPlus_def]
      have him : (quatEigenvalPlus q).im = ‖q.im‖ := by simp [quatEigenvalPlus_def]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.im]
      norm_num
      ring
    nlinarith [norm_nonneg (quatEigenvalPlus q), norm_nonneg q]
  have hnorm_minus : ‖quatEigenvalMinus q‖ = ‖q‖ := by
    rw [← star_quatEigenvalPlus, norm_star, hnorm_plus]
  simp only [mem_spectralHull_iff, Set.subset_def, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hsub
    rw [← hnorm_plus]
    exact hsub (quatEigenvalPlus q) (quatEigenvalPlus_mem_quatSpectrum q)
  · intro hq c hc
    rcases mem_quatSpectrum_iff.mp hc with rfl | rfl
    · rwa [hnorm_plus]
    · rwa [hnorm_minus]

end SpectralSaturation

/-! ### 3. Stem functions & general functional calculus (`Definition 3` `\label{stem}`,
`Definition 4` `\label{funccalc}`, `Theorem 2` `\label{sym_spec}`, `Remark 5` `\label{zeros}`,
`Theorem 3` `\label{gfc}`) -/

section StemAndFuncCalc

/-- **Definition 3 (`\label{stem}`)**: an $\mathbb{M}$-valued *stem function* on a
conjugate-symmetric set $U \subseteq \mathbb{C}$ satisfies $F(\bar{\zeta}) = \overline{F(\zeta)}$
for all $\zeta \in U$. -/
def IsStemFunction (F : ℂ → ComplexQuaternion) (U : Set ℂ) : Prop :=
  ∀ c ∈ U, F (star c) = conjM (F c)

/-- **Definition 3 (`\label{stem}`)**: a $\mathbb{C}$-valued *stem function* on
$U \subseteq \mathbb{C}$ satisfies $f(\bar{\zeta}) = \overline{f(\zeta)}$ for all
$\zeta \in U$. -/
def IsScalarStemFunction (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ c ∈ U, f (star c) = star (f c)

theorem isScalarStemFunction_iff_isStemFunction (f : ℂ → ℂ) (U : Set ℂ) :
    IsScalarStemFunction f U ↔
      IsStemFunction (fun c ↦ algebraMap ℂ ComplexQuaternion (f c)) U := by
  refine ⟨fun hf c hc ↦ ?_, fun hF c hc ↦ ?_⟩
  · dsimp only
    rw [hf c hc, conjM_algebraMap]
  · have h : algebraMap ℂ ComplexQuaternion (f (star c)) =
        algebraMap ℂ ComplexQuaternion (star (f c)) := by
      rw [← conjM_algebraMap]
      exact hF c hc
    have hre := congrArg (fun x : ComplexQuaternion ↦ x.re.re) h
    have him := congrArg (fun x : ComplexQuaternion ↦ x.im.re) h
    exact Complex.ext (by simpa using hre) (by simpa using him)

/-- The $\mathbb{R}$-vector space $\mathcal{S}(U, \mathbb{M}) = \{F : U \to \mathbb{M} \mid
F(\bar{\zeta}) = \overline{F(\zeta)}, \, \zeta \in U\}$ of $\mathbb{M}$-valued stem functions
on a conjugate-symmetric subset $U \subseteq \mathbb{C}$ (`Definition 3`). -/
@[ext]
structure StemFunction {U : Set ℂ} (hU : IsConjSymmetric U) where
  /-- Underlying $\mathbb{M}$-valued function on $U$. -/
  toFun : U → ComplexQuaternion
  /-- Conjugate-symmetry condition $F(\bar{\zeta}) = \overline{F(\zeta)}$ for $\zeta \in U$. -/
  isStem' : ∀ z : U, toFun ⟨star z.1, (hU z.1).mp z.2⟩ = conjM (toFun z)

instance {U : Set ℂ} (hU : IsConjSymmetric U) :
    CoeFun (StemFunction hU) (fun _ ↦ U → ComplexQuaternion) :=
  ⟨StemFunction.toFun⟩

namespace StemFunction

variable {U : Set ℂ} {hU : IsConjSymmetric U}

instance : Zero (StemFunction hU) where
  zero := { toFun := 0, isStem' := fun _ ↦ by simp }

instance : Add (StemFunction hU) where
  add F G :=
    { toFun := F.toFun + G.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.add_apply]
        rw [F.isStem' z, G.isStem' z, map_add] }

instance : Neg (StemFunction hU) where
  neg F :=
    { toFun := -F.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.neg_apply]
        rw [F.isStem' z, map_neg] }

instance : Sub (StemFunction hU) where
  sub F G :=
    { toFun := F.toFun - G.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.sub_apply]
        rw [F.isStem' z, G.isStem' z, map_sub] }

instance : SMul ℕ (StemFunction hU) where
  smul n F :=
    { toFun := n • F.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.smul_apply]
        rw [F.isStem' z, map_nsmul] }

instance : SMul ℤ (StemFunction hU) where
  smul n F :=
    { toFun := n • F.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.smul_apply]
        rw [F.isStem' z, map_zsmul] }

instance : SMul ℝ (StemFunction hU) where
  smul r F :=
    { toFun := r • F.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.smul_apply]
        rw [F.isStem' z]
        apply ComplexQuaternion.ext <;> simp }

noncomputable instance : AddCommGroup (StemFunction hU) :=
  Function.Injective.addCommGroup StemFunction.toFun
    (fun _ _ h ↦ StemFunction.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ (StemFunction hU) where
  one_smul F := StemFunction.ext (funext fun z ↦ by
    change (1 : ℝ) • F.toFun z = F.toFun z
    apply ComplexQuaternion.ext <;> simp)
  mul_smul r s F := StemFunction.ext (funext fun z ↦ by
    change (r * s) • F.toFun z = r • s • F.toFun z
    apply ComplexQuaternion.ext <;> simp [mul_smul])
  smul_zero r := StemFunction.ext (funext fun _ ↦ by
    change r • (0 : ComplexQuaternion) = 0
    apply ComplexQuaternion.ext <;> simp)
  smul_add r F G := StemFunction.ext (funext fun z ↦ by
    change r • (F.toFun z + G.toFun z) = r • F.toFun z + r • G.toFun z
    apply ComplexQuaternion.ext <;> simp [smul_add])
  add_smul r s F := StemFunction.ext (funext fun z ↦ by
    change (r + s) • F.toFun z = r • F.toFun z + s • F.toFun z
    apply ComplexQuaternion.ext <;> simp [add_smul])
  zero_smul F := StemFunction.ext (funext fun z ↦ by
    change (0 : ℝ) • F.toFun z = 0
    apply ComplexQuaternion.ext <;> simp)

/-- Totalized extension of $F \in \mathcal{S}(U, \mathbb{M})$ to $\mathbb{C}$ by zero outside $U$.
-/
noncomputable def extendByZero (F : StemFunction hU) : ℂ → ComplexQuaternion :=
  Function.extend Subtype.val F.toFun 0

theorem extendByZero_apply (F : StemFunction hU) (z : U) :
    F.extendByZero z.1 = F.toFun z :=
  Subtype.val_injective.extend_apply F.toFun 0 z

theorem isStemFunction_extendByZero (F : StemFunction hU) :
    IsStemFunction F.extendByZero U := by
  intro c hc
  have h1 : F.extendByZero (star c) = F.toFun ⟨star c, (hU c).mp hc⟩ :=
    F.extendByZero_apply ⟨star c, (hU c).mp hc⟩
  have h2 : F.extendByZero c = F.toFun ⟨c, hc⟩ :=
    F.extendByZero_apply ⟨c, hc⟩
  rw [h1, h2]
  exact F.isStem' ⟨c, hc⟩

end StemFunction

/-- The commutative $\mathbb{R}$-algebra $\mathcal{S}(U) = \{f : U \to \mathbb{C} \mid
f(\bar{\zeta}) = \overline{f(\zeta)}, \, \zeta \in U\}$ of $\mathbb{C}$-valued stem functions
on a conjugate-symmetric subset $U \subseteq \mathbb{C}$ (`Definition 3`). -/
@[ext]
structure ScalarStemFunction {U : Set ℂ} (hU : IsConjSymmetric U) where
  /-- Underlying $\mathbb{C}$-valued function on $U$. -/
  toFun : U → ℂ
  /-- Conjugate-symmetry condition $f(\bar{\zeta}) = \overline{f(\zeta)}$ for $\zeta \in U$. -/
  isStem' : ∀ z : U, toFun ⟨star z.1, (hU z.1).mp z.2⟩ = star (toFun z)

instance {U : Set ℂ} (hU : IsConjSymmetric U) :
    CoeFun (ScalarStemFunction hU) (fun _ ↦ U → ℂ) :=
  ⟨ScalarStemFunction.toFun⟩

namespace ScalarStemFunction

variable {U : Set ℂ} {hU : IsConjSymmetric U}

instance : Zero (ScalarStemFunction hU) where
  zero := { toFun := 0, isStem' := fun _ ↦ by simp }

instance : One (ScalarStemFunction hU) where
  one := { toFun := 1, isStem' := fun _ ↦ by simp }

instance : Add (ScalarStemFunction hU) where
  add f g :=
    { toFun := f.toFun + g.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.add_apply]
        rw [f.isStem' z, g.isStem' z, star_add] }

instance : Neg (ScalarStemFunction hU) where
  neg f :=
    { toFun := -f.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.neg_apply]
        rw [f.isStem' z, star_neg] }

instance : Sub (ScalarStemFunction hU) where
  sub f g :=
    { toFun := f.toFun - g.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.sub_apply]
        rw [f.isStem' z, g.isStem' z, star_sub] }

instance : Mul (ScalarStemFunction hU) where
  mul f g :=
    { toFun := f.toFun * g.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.mul_apply]
        rw [f.isStem' z, g.isStem' z, star_mul, mul_comm] }

instance : Pow (ScalarStemFunction hU) ℕ where
  pow f n :=
    { toFun := f.toFun ^ n
      isStem' := fun z ↦ by
        dsimp only [Pi.pow_apply]
        rw [f.isStem' z, star_pow] }

noncomputable instance : SMul ℝ (ScalarStemFunction hU) where
  smul r f :=
    { toFun := r • f.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.smul_apply]
        rw [f.isStem' z, star_smul]
        simp }

instance : NatCast (ScalarStemFunction hU) where
  natCast n := { toFun := (n : U → ℂ), isStem' := fun _ ↦ by simp }

instance : IntCast (ScalarStemFunction hU) where
  intCast n := { toFun := (n : U → ℂ), isStem' := fun _ ↦ by simp }

noncomputable instance : CommRing (ScalarStemFunction hU) where
  add_assoc f g h := ScalarStemFunction.ext (add_assoc f.toFun g.toFun h.toFun)
  zero_add f := ScalarStemFunction.ext (zero_add f.toFun)
  add_zero f := ScalarStemFunction.ext (add_zero f.toFun)
  neg_add_cancel f := ScalarStemFunction.ext (neg_add_cancel f.toFun)
  add_comm f g := ScalarStemFunction.ext (add_comm f.toFun g.toFun)
  sub_eq_add_neg f g := ScalarStemFunction.ext (sub_eq_add_neg f.toFun g.toFun)
  mul_assoc f g h := ScalarStemFunction.ext (mul_assoc f.toFun g.toFun h.toFun)
  one_mul f := ScalarStemFunction.ext (one_mul f.toFun)
  mul_one f := ScalarStemFunction.ext (mul_one f.toFun)
  left_distrib f g h := ScalarStemFunction.ext (left_distrib f.toFun g.toFun h.toFun)
  right_distrib f g h := ScalarStemFunction.ext (right_distrib f.toFun g.toFun h.toFun)
  zero_mul f := ScalarStemFunction.ext (zero_mul f.toFun)
  mul_zero f := ScalarStemFunction.ext (mul_zero f.toFun)
  mul_comm f g := ScalarStemFunction.ext (mul_comm f.toFun g.toFun)
  npow n f := f ^ n
  npow_zero f := ScalarStemFunction.ext (pow_zero f.toFun)
  npow_succ n f := ScalarStemFunction.ext (pow_succ f.toFun n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := ScalarStemFunction.ext (Nat.cast_zero)
  natCast_succ n := ScalarStemFunction.ext (Nat.cast_succ n)
  intCast_ofNat n := ScalarStemFunction.ext (Int.cast_natCast n)
  intCast_negSucc n := ScalarStemFunction.ext (Int.cast_negSucc n)

noncomputable instance : Algebra ℝ (ScalarStemFunction hU) where
  algebraMap :=
    { toFun := fun r ↦ { toFun := fun _ ↦ (r : ℂ), isStem' := fun _ ↦ by simp }
      map_one' := ScalarStemFunction.ext (funext fun _ ↦ Complex.ofReal_one)
      map_mul' := fun r s ↦ ScalarStemFunction.ext (funext fun _ ↦ Complex.ofReal_mul r s)
      map_zero' := ScalarStemFunction.ext (funext fun _ ↦ Complex.ofReal_zero)
      map_add' := fun r s ↦ ScalarStemFunction.ext (funext fun _ ↦ Complex.ofReal_add r s) }
  commutes' _ _ := ScalarStemFunction.ext (funext fun _ ↦ mul_comm _ _)
  smul_def' r f := ScalarStemFunction.ext (funext fun z ↦ by
    change r • f.toFun z = (r : ℂ) * f.toFun z
    exact Complex.real_smul)

/-- Embedding of $\mathcal{S}(U)$ into $\mathcal{S}(U, \mathbb{M})$. -/
noncomputable def toStemFunction (f : ScalarStemFunction hU) : StemFunction hU where
  toFun z := algebraMap ℂ ComplexQuaternion (f.toFun z)
  isStem' z := by
    rw [f.isStem' z, conjM_algebraMap]

/-- Right multiplication of an $\mathbb{M}$-valued stem function $F \in \mathcal{S}(U, \mathbb{M})$
by a $\mathbb{C}$-valued stem function $f \in \mathcal{S}(U)$ (`Definition 3`, `Theorem 3`). -/
noncomputable def mulRight (F : StemFunction hU) (f : ScalarStemFunction hU) : StemFunction hU where
  toFun z := F.toFun z * algebraMap ℂ ComplexQuaternion (f.toFun z)
  isStem' z := by
    rw [map_mul, F.isStem' z, f.isStem' z, conjM_algebraMap]

end ScalarStemFunction

/-- **Definition 4 (`\label{funccalc}`)**: general functional calculus
$$F_{\mathbb{H}}(q) = F(s_+(q)) \iota_+(\mathfrak{s}_{\tilde{q}}) +
F(s_-(q)) \iota_-(\mathfrak{s}_{\tilde{q}}) \in \mathbb{M}$$
for $F : \mathbb{C} \to \mathbb{M}$ and $q \in \mathbb{H}$. -/
noncomputable def quatFuncCalc (F : ℂ → ComplexQuaternion) (q : ℍ) : ComplexQuaternion :=
  F (quatEigenvalPlus q) * spectralIdemPlus (imagUnit q) +
    F (quatEigenvalMinus q) * spectralIdemMinus (imagUnit q)

theorem quatFuncCalc_def (F : ℂ → ComplexQuaternion) (q : ℍ) :
    quatFuncCalc F q =
      F (quatEigenvalPlus q) * spectralIdemPlus (imagUnit q) +
        F (quatEigenvalMinus q) * spectralIdemMinus (imagUnit q) :=
  rfl

/-- Scalar restriction $f_{\mathbb{H}}(q) \in \mathbb{M}$ for $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def scalarQuatFuncCalc (f : ℂ → ℂ) (q : ℍ) : ComplexQuaternion :=
  quatFuncCalc (fun c ↦ algebraMap ℂ ComplexQuaternion (f c)) q

theorem scalarQuatFuncCalc_def (f : ℂ → ℂ) (q : ℍ) :
    scalarQuatFuncCalc f q = quatFuncCalc (fun c ↦ algebraMap ℂ ComplexQuaternion (f c)) q :=
  rfl

theorem opFuncCalc_apply_one (F : ℂ → ComplexQuaternion) (q : ℍ) :
    opFuncCalc F q 1 = quatFuncCalc F q := by
  simp [opFuncCalc, quatFuncCalc, mul_one]

/-- On a real quaternion $x \in \mathbb{R}$, $F_{\mathbb{H}}(x) = F(x)$ (`Theorem 2`,
`Theorem 4`). -/
theorem quatFuncCalc_coe_real (F : ℂ → ComplexQuaternion) (x : ℝ) :
    quatFuncCalc F (x : ℍ) = F (x : ℂ) := by
  have hp : quatEigenvalPlus (x : ℍ) = (x : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus_def]
  have hm : quatEigenvalMinus (x : ℍ) = (x : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalMinus_def]
  simp only [quatFuncCalc, hp, hm, ← mul_add, spectralIdemPlus_add_spectralIdemMinus, mul_one]

@[simp]
theorem conjM_spectralIdemPlus (s : ℍ) :
    conjM (spectralIdemPlus s) = spectralIdemMinus s := by
  simp only [spectralIdemPlus_def, spectralIdemMinus_def, conjM_smul, map_sub, map_one,
    Complex.star_def, Complex.conj_I, neg_smul, conjM_ofQuat, sub_neg_eq_add]
  have h2 : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    refine Complex.ext ?_ ?_ <;> simp
  rw [h2]

@[simp]
theorem conjM_spectralIdemMinus (s : ℍ) :
    conjM (spectralIdemMinus s) = spectralIdemPlus s := by
  simp only [spectralIdemPlus_def, spectralIdemMinus_def, conjM_smul, map_add, map_one,
    Complex.star_def, Complex.conj_I, neg_smul, conjM_ofQuat, ← sub_eq_add_neg]
  have h2 : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    refine Complex.ext ?_ ?_ <;> simp
  rw [h2]

/-- Conjugation formula for $F_{\mathbb{H}}(q)$ (`Theorem 2`):
$$\overline{F_{\mathbb{H}}(q)} = \overline{F(s_+(q))} \iota_-(\mathfrak{s}_{\tilde{q}}) +
\overline{F(s_-(q))} \iota_+(\mathfrak{s}_{\tilde{q}}).$$ -/
theorem conjM_quatFuncCalc (F : ℂ → ComplexQuaternion) (q : ℍ) :
    conjM (quatFuncCalc F q) =
      conjM (F (quatEigenvalPlus q)) * spectralIdemMinus (imagUnit q) +
        conjM (F (quatEigenvalMinus q)) * spectralIdemPlus (imagUnit q) := by
  simp only [quatFuncCalc, map_add, map_mul, conjM_spectralIdemPlus, conjM_spectralIdemMinus]

/-- **Theorem 2 (`\label{sym_spec}`)**: let $U \subseteq \mathbb{C}$ be conjugate symmetric and
$F : \mathbb{C} \to \mathbb{M}$. Then $F_{\mathbb{H}}(q) \in \mathbb{H}$ for all
$q \in U_{\mathbb{H}}$ if and only if $F$ is a stem function on $U$. -/
theorem quatFuncCalc_range_subset_ofQuat_iff {U : Set ℂ} (hU : IsConjSymmetric U)
    (F : ℂ → ComplexQuaternion) :
    (∀ q ∈ spectralHull U, F (quatEigenvalPlus q) * spectralIdemPlus (imagUnit q) +
        F (quatEigenvalMinus q) * spectralIdemMinus (imagUnit q) ∈
          Set.range ComplexQuaternion.ofQuat) ↔
      IsStemFunction F U := by
  change (∀ q ∈ spectralHull U, quatFuncCalc F q ∈ Set.range ComplexQuaternion.ofQuat) ↔
    IsStemFunction F U
  constructor
  · intro hrange c hcU
    by_cases hcim : c.im = 0
    · have hceq : c = (c.re : ℂ) := Complex.ext rfl hcim
      have hq_mem : ((c.re : ℝ) : ℍ) ∈ spectralHull U := by
        rw [mem_spectralHull_iff, quatSpectrum_of_im_eq_zero (by simp), Set.singleton_subset_iff]
        simpa [← hceq] using hcU
      obtain ⟨h, hh⟩ := hrange ((c.re : ℝ) : ℍ) hq_mem
      rw [quatFuncCalc_coe_real, ← hceq] at hh
      have hconj : conjM (F c) = F c := by
        rw [← hh]
        exact conjM_ofQuat h
      have hstar : star c = c := by
        refine Complex.ext ?_ ?_ <;> simp [hcim]
      rw [hstar, hconj]
    · suffices hpos : ∀ w ∈ U, 0 < w.im → F (star w) = conjM (F w) by
        rcases lt_trichotomy c.im 0 with hlt | heq | hgt
        · have hstar_mem : star c ∈ U := (hU c).mp hcU
          have hstar_pos : 0 < (star c).im := by simp; linarith
          have h1 := hpos (star c) hstar_mem hstar_pos
          rw [star_star] at h1
          have h2 := congrArg conjM h1
          simp only [conjM_conjM] at h2
          exact h2.symm
        · exact absurd heq hcim
        · exact hpos c hcU hgt
      intro w hwU hwpos
      have hslice_calc : ∀ s ∈ Quaternion.imaginaryUnitSphere,
          quatEigenvalPlus (Quaternion.sliceEmbed s w) = w ∧
            quatEigenvalMinus (Quaternion.sliceEmbed s w) = star w ∧
            imagUnit (Quaternion.sliceEmbed s w) = s := by
        intro s hs
        have hs_re : s.re = 0 := Quaternion.re_eq_zero_of_mem_imaginaryUnitSphere hs
        have hre : (Quaternion.sliceEmbed s w).re = w.re := by
          change ((w.re : ℍ) + w.im • s).re = w.re
          simp [hs_re]
        have him_eq : (Quaternion.sliceEmbed s w).im = w.im • s := by
          ext <;> simp [Quaternion.sliceEmbed_def, hs_re]
        have him : ‖(Quaternion.sliceEmbed s w).im‖ = w.im := by
          rw [him_eq, norm_smul, Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere hs, mul_one,
            Real.norm_of_nonneg hwpos.le]
        have hp : quatEigenvalPlus (Quaternion.sliceEmbed s w) = w := Complex.ext hre him
        have hm : quatEigenvalMinus (Quaternion.sliceEmbed s w) = star w :=
          Complex.ext hre (by simp [quatEigenvalMinus_def, him])
        have him_ne : (Quaternion.sliceEmbed s w).im ≠ 0 := by
          intro h0
          have := congrArg norm h0
          simp [him] at this
          linarith
        have hu : imagUnit (Quaternion.sliceEmbed s w) = s := by
          rw [imagUnit_of_im_ne_zero him_ne, him, him_eq, smul_smul,
            inv_mul_cancel₀ hwpos.ne', one_smul]
        exact ⟨hp, hm, hu⟩
      let qI : ℍ := Quaternion.sliceEmbed ⟨0, 1, 0, 0⟩ w
      let qJ : ℍ := Quaternion.sliceEmbed ⟨0, 0, 1, 0⟩ w
      have hI_mem : (⟨0, 1, 0, 0⟩ : ℍ) ∈ Quaternion.imaginaryUnitSphere :=
        Quaternion.imI_mem_imaginaryUnitSphere
      have hJ_mem : (⟨0, 0, 1, 0⟩ : ℍ) ∈ Quaternion.imaginaryUnitSphere :=
        Quaternion.imJ_mem_imaginaryUnitSphere
      have hqI_hull : qI ∈ spectralHull U := by
        rw [mem_spectralHull_iff, quatSpectrum_sliceEmbed hI_mem w]
        intro z hz
        rcases hz with rfl | rfl
        · exact hwU
        · exact (hU w).mp hwU
      have hqJ_hull : qJ ∈ spectralHull U := by
        rw [mem_spectralHull_iff, quatSpectrum_sliceEmbed hJ_mem w]
        intro z hz
        rcases hz with rfl | rfl
        · exact hwU
        · exact (hU w).mp hwU
      obtain ⟨hqI_plus, hqI_minus, hqI_unit⟩ := hslice_calc ⟨0, 1, 0, 0⟩ hI_mem
      obtain ⟨hqJ_plus, hqJ_minus, hqJ_unit⟩ := hslice_calc ⟨0, 0, 1, 0⟩ hJ_mem
      have heq_I : conjM (quatFuncCalc F qI) = quatFuncCalc F qI :=
        (conjM_eq_self_iff _).mpr (hrange qI hqI_hull)
      have heq_J : conjM (quatFuncCalc F qJ) = quatFuncCalc F qJ :=
        (conjM_eq_self_iff _).mpr (hrange qJ hqJ_hull)
      set D : ComplexQuaternion := conjM (F (star w)) - F w
      have hconjD : conjM D = F (star w) - conjM (F w) := by
        simp only [D, map_sub, conjM_conjM]
      have hX_I : D * spectralIdemPlus ⟨0, 1, 0, 0⟩ =
          conjM (D * spectralIdemPlus ⟨0, 1, 0, 0⟩) := by
        have h := heq_I
        rw [conjM_quatFuncCalc, quatFuncCalc, hqI_plus, hqI_minus, hqI_unit] at h
        rw [map_mul, conjM_spectralIdemPlus, hconjD]
        dsimp only [D]
        rw [sub_mul, sub_mul]
        calc conjM (F (star w)) * spectralIdemPlus ⟨0, 1, 0, 0⟩ -
              F w * spectralIdemPlus ⟨0, 1, 0, 0⟩
            = (conjM (F w) * spectralIdemMinus ⟨0, 1, 0, 0⟩ +
                conjM (F (star w)) * spectralIdemPlus ⟨0, 1, 0, 0⟩) -
              conjM (F w) * spectralIdemMinus ⟨0, 1, 0, 0⟩ -
              F w * spectralIdemPlus ⟨0, 1, 0, 0⟩ := by noncomm_ring
          _ = (F w * spectralIdemPlus ⟨0, 1, 0, 0⟩ +
                F (star w) * spectralIdemMinus ⟨0, 1, 0, 0⟩) -
              conjM (F w) * spectralIdemMinus ⟨0, 1, 0, 0⟩ -
              F w * spectralIdemPlus ⟨0, 1, 0, 0⟩ := by rw [h]
          _ = F (star w) * spectralIdemMinus ⟨0, 1, 0, 0⟩ -
              conjM (F w) * spectralIdemMinus ⟨0, 1, 0, 0⟩ := by noncomm_ring
      have hX_J : D * spectralIdemPlus ⟨0, 0, 1, 0⟩ =
          conjM (D * spectralIdemPlus ⟨0, 0, 1, 0⟩) := by
        have h := heq_J
        rw [conjM_quatFuncCalc, quatFuncCalc, hqJ_plus, hqJ_minus, hqJ_unit] at h
        rw [map_mul, conjM_spectralIdemPlus, hconjD]
        dsimp only [D]
        rw [sub_mul, sub_mul]
        calc conjM (F (star w)) * spectralIdemPlus ⟨0, 0, 1, 0⟩ -
              F w * spectralIdemPlus ⟨0, 0, 1, 0⟩
            = (conjM (F w) * spectralIdemMinus ⟨0, 0, 1, 0⟩ +
                conjM (F (star w)) * spectralIdemPlus ⟨0, 0, 1, 0⟩) -
              conjM (F w) * spectralIdemMinus ⟨0, 0, 1, 0⟩ -
              F w * spectralIdemPlus ⟨0, 0, 1, 0⟩ := by noncomm_ring
          _ = (F w * spectralIdemPlus ⟨0, 0, 1, 0⟩ +
                F (star w) * spectralIdemMinus ⟨0, 0, 1, 0⟩) -
              conjM (F w) * spectralIdemMinus ⟨0, 0, 1, 0⟩ -
              F w * spectralIdemPlus ⟨0, 0, 1, 0⟩ := by rw [h]
          _ = F (star w) * spectralIdemMinus ⟨0, 0, 1, 0⟩ -
              conjM (F w) * spectralIdemMinus ⟨0, 0, 1, 0⟩ := by noncomm_ring
      have hsum_I : D - conjM D =
          Complex.I • ((D + conjM D) * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩) := by
        have h1 := congrArg (fun x ↦ (2 : ℂ) • x) hX_I
        have h2X : (2 : ℂ) • (D * spectralIdemPlus ⟨0, 1, 0, 0⟩) =
            D - Complex.I • (D * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩) := by
          simp only [spectralIdemPlus_def, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
            one_smul, mul_sub, mul_one, mul_smul_comm]
        have h2X_conj : (2 : ℂ) • conjM (D * spectralIdemPlus ⟨0, 1, 0, 0⟩) =
            conjM D + Complex.I • (conjM D * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩) := by
          have hc : (2 : ℂ) • conjM (D * spectralIdemPlus ⟨0, 1, 0, 0⟩) =
              conjM ((2 : ℂ) • (D * spectralIdemPlus ⟨0, 1, 0, 0⟩)) := by
            rw [conjM_smul]
            congr 1
            refine Complex.ext ?_ ?_ <;> simp
          rw [hc, h2X, map_sub, conjM_smul, map_mul, Complex.star_def, Complex.conj_I,
            neg_smul, conjM_ofQuat, sub_neg_eq_add]
        rw [h2X, h2X_conj] at h1
        rw [add_mul, smul_add]
        calc D - conjM D
            = (D - Complex.I • (D * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩)) -
                (conjM D + Complex.I • (conjM D * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩)) +
                Complex.I • (D * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩) +
                Complex.I • (conjM D * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩) := by noncomm_ring
          _ = Complex.I • (D * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩) +
                Complex.I • (conjM D * ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩) := by
              rw [h1, sub_self, zero_add]
      have hsum_J : D - conjM D =
          Complex.I • ((D + conjM D) * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩) := by
        have h1 := congrArg (fun x ↦ (2 : ℂ) • x) hX_J
        have h2X : (2 : ℂ) • (D * spectralIdemPlus ⟨0, 0, 1, 0⟩) =
            D - Complex.I • (D * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩) := by
          simp only [spectralIdemPlus_def, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
            one_smul, mul_sub, mul_one, mul_smul_comm]
        have h2X_conj : (2 : ℂ) • conjM (D * spectralIdemPlus ⟨0, 0, 1, 0⟩) =
            conjM D + Complex.I • (conjM D * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩) := by
          have hc : (2 : ℂ) • conjM (D * spectralIdemPlus ⟨0, 0, 1, 0⟩) =
              conjM ((2 : ℂ) • (D * spectralIdemPlus ⟨0, 0, 1, 0⟩)) := by
            rw [conjM_smul]
            congr 1
            refine Complex.ext ?_ ?_ <;> simp
          rw [hc, h2X, map_sub, conjM_smul, map_mul, Complex.star_def, Complex.conj_I,
            neg_smul, conjM_ofQuat, sub_neg_eq_add]
        rw [h2X, h2X_conj] at h1
        rw [add_mul, smul_add]
        calc D - conjM D
            = (D - Complex.I • (D * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩)) -
                (conjM D + Complex.I • (conjM D * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩)) +
                Complex.I • (D * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩) +
                Complex.I • (conjM D * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩) := by noncomm_ring
          _ = Complex.I • (D * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩) +
                Complex.I • (conjM D * ComplexQuaternion.ofQuat ⟨0, 0, 1, 0⟩) := by
              rw [h1, sub_self, zero_add]
      have hD_IJ : (D + conjM D) *
          ComplexQuaternion.ofQuat (⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩) = 0 := by
        have hsub : Complex.I • ((D + conjM D) *
            ComplexQuaternion.ofQuat (⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩)) = 0 := by
          rw [ofQuat_sub, mul_sub, smul_sub, ← hsum_I, ← hsum_J, sub_self]
        have hmulI := congrArg (fun x ↦ Complex.I • x) hsub
        simp only [smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero, neg_eq_zero] at hmulI
        exact hmulI
      have hIJ_ne : (⟨0, 1, 0, 0⟩ : ℍ) - ⟨0, 0, 1, 0⟩ ≠ 0 := by
        intro h0
        have := congrArg (fun x : ℍ ↦ x.imI) h0
        simp at this
      have hD_add_conj : D + conjM D = 0 := by
        have hinv : IsUnit (ComplexQuaternion.ofQuat (⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩)) :=
          ComplexQuaternion.ofQuatStarAlgHom.toRingHom.isUnit_map
            (isUnit_iff_ne_zero.mpr hIJ_ne)
        exact hinv.mul_left_eq_zero.mp hD_IJ
      have hconjD_eq : conjM D = -D := eq_neg_of_add_eq_zero_right hD_add_conj
      have hD_eq_conj : D = conjM D := sub_eq_zero.mp (by
        rw [hsum_I, hD_add_conj, zero_mul, smul_zero])
      have h2D : (2 : ℂ) • D = 0 := by
        rw [two_smul]
        conv_lhs => arg 2; rw [hD_eq_conj, hconjD_eq]
        exact add_neg_cancel D
      have hD0 : D = 0 := by
        have h3 := congrArg (fun x ↦ (2 : ℂ)⁻¹ • x) h2D
        simpa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)] using h3
      have hF_eq : conjM (F (star w)) = F w := sub_eq_zero.mp hD0
      have hF_star := congrArg conjM hF_eq
      simpa only [conjM_conjM] using hF_star
  · intro hstem q hq
    refine (conjM_eq_self_iff (quatFuncCalc F q)).mp ?_
    rw [conjM_quatFuncCalc]
    have hp_mem : quatEigenvalPlus q ∈ U := hq (quatEigenvalPlus_mem_quatSpectrum q)
    have hm_mem : quatEigenvalMinus q ∈ U := hq (quatEigenvalMinus_mem_quatSpectrum q)
    have h1 : F (star (quatEigenvalPlus q)) = conjM (F (quatEigenvalPlus q)) :=
      hstem _ hp_mem
    have h2 : F (star (quatEigenvalMinus q)) = conjM (F (quatEigenvalMinus q)) :=
      hstem _ hm_mem
    rw [← h1, ← h2, star_quatEigenvalPlus, star_quatEigenvalMinus, quatFuncCalc, add_comm]

/-- **Corollary to Theorem 2 (`\label{sym_spec}`)**: for $U \subseteq \mathbb{C}$ conjugate
symmetric and $f : \mathbb{C} \to \mathbb{C}$, $f_{\mathbb{H}}(q) \in \mathbb{H}$ for all
$q \in U_{\mathbb{H}}$ if and only if $f$ is a scalar stem function on $U$. -/
theorem scalarQuatFuncCalc_range_subset_ofQuat_iff {U : Set ℂ} (hU : IsConjSymmetric U)
    (f : ℂ → ℂ) :
    (∀ q ∈ spectralHull U, scalarQuatFuncCalc f q ∈ Set.range ComplexQuaternion.ofQuat) ↔
      IsScalarStemFunction f U := by
  rw [isScalarStemFunction_iff_isStemFunction]
  exact quatFuncCalc_range_subset_ofQuat_iff hU (fun c ↦ algebraMap ℂ ComplexQuaternion (f c))

/-- Unique quaternionic value $F_{\mathbb{H}}(q) \in \mathbb{H}$ for a stem function
$F \in \mathcal{S}(U, \mathbb{M})$. -/
noncomputable def stemQuatFuncCalc {U : Set ℂ} {hU : IsConjSymmetric U}
    (F : StemFunction hU) (q : ℍ) : ℍ :=
  (quatFuncCalc F.extendByZero q).re

theorem stemQuatFuncCalc_def {U : Set ℂ} {hU : IsConjSymmetric U}
    (F : StemFunction hU) (q : ℍ) :
    stemQuatFuncCalc F q = (quatFuncCalc F.extendByZero q).re :=
  rfl

theorem ofQuat_stemQuatFuncCalc {U : Set ℂ} {hU : IsConjSymmetric U}
    (F : StemFunction hU) {q : ℍ} (hq : q ∈ spectralHull U) :
    ComplexQuaternion.ofQuat (stemQuatFuncCalc F q) = quatFuncCalc F.extendByZero q := by
  obtain ⟨h, hh⟩ :=
    (quatFuncCalc_range_subset_ofQuat_iff hU F.extendByZero).mpr F.isStemFunction_extendByZero q hq
  change ComplexQuaternion.ofQuat h = quatFuncCalc F.extendByZero q at hh
  have hre : (quatFuncCalc F.extendByZero q).re = h := by
    rw [← hh, ComplexQuaternion.ofQuat_re]
  rw [stemQuatFuncCalc, hre, hh]

/-- Unique quaternionic value $f_{\mathbb{H}}(q) \in \mathbb{H}$ for a scalar stem function
$f \in \mathcal{S}(U)$. -/
noncomputable def scalarStemQuatFuncCalc {U : Set ℂ} {hU : IsConjSymmetric U}
    (f : ScalarStemFunction hU) (q : ℍ) : ℍ :=
  stemQuatFuncCalc f.toStemFunction q

theorem scalarStemQuatFuncCalc_def {U : Set ℂ} {hU : IsConjSymmetric U}
    (f : ScalarStemFunction hU) (q : ℍ) :
    scalarStemQuatFuncCalc f q = stemQuatFuncCalc f.toStemFunction q :=
  rfl

theorem ofQuat_scalarStemQuatFuncCalc {U : Set ℂ} {hU : IsConjSymmetric U}
    (f : ScalarStemFunction hU) {q : ℍ} (hq : q ∈ spectralHull U) :
    ComplexQuaternion.ofQuat (scalarStemQuatFuncCalc f q) =
      quatFuncCalc f.toStemFunction.extendByZero q :=
  ofQuat_stemQuatFuncCalc f.toStemFunction hq

/-- **Remark 5 (`\label{zeros}`), pointwise right-ideal condition**: at a single quaternion
$q \in U_{\mathbb{H}}$, $F_{\mathbb{H}}(q) = 0$ if and only if
$F(s_+(q))\iota_+(\mathfrak{s}_{\tilde{q}}) = 0$ and
$F(s_-(q))\iota_-(\mathfrak{s}_{\tilde{q}}) = 0$. -/
theorem quatFuncCalc_eq_zero_iff_idem {U : Set ℂ} {hU : IsConjSymmetric U}
    (F : StemFunction hU) {q : ℍ} (hq : q ∈ spectralHull U) :
    stemQuatFuncCalc F q = 0 ↔
      F.toFun ⟨quatEigenvalPlus q, hq (quatEigenvalPlus_mem_quatSpectrum q)⟩ *
          spectralIdemPlus (imagUnit q) = 0 ∧
        F.toFun ⟨quatEigenvalMinus q, hq (quatEigenvalMinus_mem_quatSpectrum q)⟩ *
          spectralIdemMinus (imagUnit q) = 0 := by
  have hs := imagUnit_mem_imaginaryUnitSphere q
  rw [← ComplexQuaternion.ofQuat_injective.eq_iff, ofQuat_stemQuatFuncCalc F hq, ofQuat_zero]
  have hp := F.extendByZero_apply ⟨quatEigenvalPlus q, hq (quatEigenvalPlus_mem_quatSpectrum q)⟩
  have hm := F.extendByZero_apply ⟨quatEigenvalMinus q, hq (quatEigenvalMinus_mem_quatSpectrum q)⟩
  rw [quatFuncCalc, hp, hm]
  constructor
  · intro hzero
    refine ⟨?_, ?_⟩
    · have h := congrArg (fun x ↦ x * spectralIdemPlus (imagUnit q)) hzero
      simp only [add_mul, mul_assoc, spectralIdemPlus_mul_self hs,
        spectralIdemMinus_mul_spectralIdemPlus hs, mul_zero, add_zero, zero_mul] at h
      exact h
    · have h := congrArg (fun x ↦ x * spectralIdemMinus (imagUnit q)) hzero
      simp only [add_mul, mul_assoc, spectralIdemPlus_mul_spectralIdemMinus hs,
        spectralIdemMinus_mul_self hs, mul_zero, zero_add, zero_mul] at h
      exact h
  · rintro ⟨h1, h2⟩
    rw [h1, h2, add_zero]

/-- **Remark 5 (`\label{zeros}`), axial-sphere zero characterization**: for
$U \subseteq \mathbb{C}$ conjugate symmetric and $F \in \mathcal{S}(U, \mathbb{M})$,
$F_{\mathbb{H}}$ vanishes identically on the axial sphere $\{h \in U_{\mathbb{H}} \mid
\sigma(h) = \sigma(q)\}$ if and only if $\sigma(q) \subseteq \mathcal{Z}(F)$. -/
theorem quatFuncCalc_eq_zero_on_sphere_iff {U : Set ℂ} {hU : IsConjSymmetric U}
    (F : StemFunction hU) {q : ℍ} (hq : q ∈ spectralHull U) :
    (∀ h ∈ spectralHull U, quatSpectrum h = quatSpectrum q → stemQuatFuncCalc F h = 0) ↔
      ∀ (c : ℂ) (hc : c ∈ quatSpectrum q), F.toFun ⟨c, hq hc⟩ = 0 := by
  constructor
  · intro hzero
    by_cases hqim : q.im = 0
    · have hq_real : q = (q.re : ℍ) := by
        conv_lhs => rw [← Quaternion.re_add_im q]
        rw [hqim, add_zero]
      have hq0 : stemQuatFuncCalc F q = 0 := hzero q hq rfl
      have hof0 : quatFuncCalc F.extendByZero (q.re : ℍ) = 0 := by
        rw [← hq_real, ← ofQuat_stemQuatFuncCalc F hq, hq0, ofQuat_zero]
      rw [quatFuncCalc_coe_real] at hof0
      intro c hc
      have hc' : c = (q.re : ℂ) := by
        rw [quatSpectrum_of_im_eq_zero hqim, Set.mem_singleton_iff] at hc
        exact hc
      subst hc'
      rw [← F.extendByZero_apply ⟨(q.re : ℂ), hq hc⟩]
      exact hof0
    · have hwpos : 0 < (quatEigenvalPlus q).im := norm_pos_iff.mpr hqim
      set w := quatEigenvalPlus q
      have hwU : w ∈ U := hq (quatEigenvalPlus_mem_quatSpectrum q)
      have hslice_unit : ∀ s ∈ Quaternion.imaginaryUnitSphere,
          quatEigenvalPlus (Quaternion.sliceEmbed s w) = w ∧
            imagUnit (Quaternion.sliceEmbed s w) = s := by
        intro s hs
        have hs_re : s.re = 0 := Quaternion.re_eq_zero_of_mem_imaginaryUnitSphere hs
        have hre : (Quaternion.sliceEmbed s w).re = w.re := by
          change ((w.re : ℍ) + w.im • s).re = w.re
          simp [hs_re]
        have him_eq : (Quaternion.sliceEmbed s w).im = w.im • s := by
          ext <;> simp [Quaternion.sliceEmbed_def, hs_re]
        have him : ‖(Quaternion.sliceEmbed s w).im‖ = w.im := by
          rw [him_eq, norm_smul, Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere hs, mul_one,
            Real.norm_of_nonneg hwpos.le]
        have hp : quatEigenvalPlus (Quaternion.sliceEmbed s w) = w := Complex.ext hre him
        have him_ne : (Quaternion.sliceEmbed s w).im ≠ 0 := by
          intro h0
          have := congrArg norm h0
          simp [him] at this
          linarith
        have hu : imagUnit (Quaternion.sliceEmbed s w) = s := by
          rw [imagUnit_of_im_ne_zero him_ne, him, him_eq, smul_smul,
            inv_mul_cancel₀ hwpos.ne', one_smul]
        exact ⟨hp, hu⟩
      have hspec_eq : ∀ s ∈ Quaternion.imaginaryUnitSphere,
          quatSpectrum (Quaternion.sliceEmbed s w) = quatSpectrum q := by
        intro s hs
        rw [quatSpectrum_sliceEmbed hs w, star_quatEigenvalPlus, quatSpectrum_def]
      let qI : ℍ := Quaternion.sliceEmbed ⟨0, 1, 0, 0⟩ w
      let qJ : ℍ := Quaternion.sliceEmbed ⟨0, 0, 1, 0⟩ w
      have hI_mem : (⟨0, 1, 0, 0⟩ : ℍ) ∈ Quaternion.imaginaryUnitSphere :=
        Quaternion.imI_mem_imaginaryUnitSphere
      have hJ_mem : (⟨0, 0, 1, 0⟩ : ℍ) ∈ Quaternion.imaginaryUnitSphere :=
        Quaternion.imJ_mem_imaginaryUnitSphere
      have hqI_spec : quatSpectrum qI = quatSpectrum q := hspec_eq ⟨0, 1, 0, 0⟩ hI_mem
      have hqJ_spec : quatSpectrum qJ = quatSpectrum q := hspec_eq ⟨0, 0, 1, 0⟩ hJ_mem
      have hqI_hull : qI ∈ spectralHull U := by
        rw [mem_spectralHull_iff, hqI_spec]
        exact hq
      have hqJ_hull : qJ ∈ spectralHull U := by
        rw [mem_spectralHull_iff, hqJ_spec]
        exact hq
      obtain ⟨hqI_plus, hqI_unit⟩ := hslice_unit ⟨0, 1, 0, 0⟩ hI_mem
      obtain ⟨hqJ_plus, hqJ_unit⟩ := hslice_unit ⟨0, 0, 1, 0⟩ hJ_mem
      have hI_idem := ((quatFuncCalc_eq_zero_iff_idem F hqI_hull).mp
        (hzero qI hqI_hull hqI_spec)).1
      have hJ_idem := ((quatFuncCalc_eq_zero_iff_idem F hqJ_hull).mp
        (hzero qJ hqJ_hull hqJ_spec)).1
      have hFw_I : F.toFun ⟨w, hwU⟩ * spectralIdemPlus ⟨0, 1, 0, 0⟩ = 0 := by
        have h := hI_idem
        have hsub : (⟨quatEigenvalPlus qI, hqI_hull (quatEigenvalPlus_mem_quatSpectrum qI)⟩ : U) =
            ⟨w, hwU⟩ := Subtype.ext hqI_plus
        rw [hsub, hqI_unit] at h
        exact h
      have hFw_J : F.toFun ⟨w, hwU⟩ * spectralIdemPlus ⟨0, 0, 1, 0⟩ = 0 := by
        have h := hJ_idem
        have hsub : (⟨quatEigenvalPlus qJ, hqJ_hull (quatEigenvalPlus_mem_quatSpectrum qJ)⟩ : U) =
            ⟨w, hwU⟩ := Subtype.ext hqJ_plus
        rw [hsub, hqJ_unit] at h
        exact h
      have hFw_diff : F.toFun ⟨w, hwU⟩ *
          (spectralIdemPlus ⟨0, 1, 0, 0⟩ - spectralIdemPlus ⟨0, 0, 1, 0⟩) = 0 := by
        rw [mul_sub, hFw_I, hFw_J, sub_self]
      have hidem_diff : spectralIdemPlus ⟨0, 1, 0, 0⟩ - spectralIdemPlus ⟨0, 0, 1, 0⟩ =
          (-(2 : ℂ)⁻¹ * Complex.I) •
            ComplexQuaternion.ofQuat (⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩) := by
        simp only [spectralIdemPlus_def, ofQuat_sub, ← smul_sub, sub_sub_sub_cancel_left,
          ← smul_sub, smul_smul]
        rw [← neg_sub (ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩), smul_neg, ← neg_smul]
        congr 1
        ring
      rw [hidem_diff, mul_smul_comm] at hFw_diff
      have hscalar_ne : -(2 : ℂ)⁻¹ * Complex.I ≠ 0 := by
        simp [Complex.I_ne_zero]
      have hFw_IJ : F.toFun ⟨w, hwU⟩ *
          ComplexQuaternion.ofQuat (⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩) = 0 := by
        have h1 := congrArg (fun x ↦ (-(2 : ℂ)⁻¹ * Complex.I)⁻¹ • x) hFw_diff
        simpa [smul_smul, inv_mul_cancel₀ hscalar_ne] using h1
      have hIJ_ne : (⟨0, 1, 0, 0⟩ : ℍ) - ⟨0, 0, 1, 0⟩ ≠ 0 := by
        intro h0
        have := congrArg (fun x : ℍ ↦ x.imI) h0
        simp at this
      have hFw0 : F.toFun ⟨w, hwU⟩ = 0 := by
        have hinv : IsUnit (ComplexQuaternion.ofQuat (⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩)) :=
          ComplexQuaternion.ofQuatStarAlgHom.toRingHom.isUnit_map
            (isUnit_iff_ne_zero.mpr hIJ_ne)
        exact hinv.mul_left_eq_zero.mp hFw_IJ
      have hFstar0 :
          F.toFun ⟨quatEigenvalMinus q, hq (quatEigenvalMinus_mem_quatSpectrum q)⟩ = 0 := by
        have h1 := F.isStem' ⟨w, hwU⟩
        have hstar : (⟨star (↑(⟨w, hwU⟩ : U) : ℂ), (hU w).mp hwU⟩ : U) =
            ⟨quatEigenvalMinus q, hq (quatEigenvalMinus_mem_quatSpectrum q)⟩ := by
          ext
          exact star_quatEigenvalPlus q
        rw [hstar, hFw0, map_zero] at h1
        exact h1
      intro c hc
      rcases mem_quatSpectrum_iff.mp hc with rfl | rfl
      · exact hFw0
      · exact hFstar0
  · intro hsub h hh hspec
    rw [quatFuncCalc_eq_zero_iff_idem F hh]
    have hp_mem : quatEigenvalPlus h ∈ quatSpectrum q :=
      hspec ▸ quatEigenvalPlus_mem_quatSpectrum h
    have hm_mem : quatEigenvalMinus h ∈ quatSpectrum q :=
      hspec ▸ quatEigenvalMinus_mem_quatSpectrum h
    exact ⟨by rw [hsub _ hp_mem, zero_mul], by rw [hsub _ hm_mem, zero_mul]⟩

/-- Counterexample to the pointwise zero-set claim in `Remark 5` (`\label{zeros}`): for the
holomorphic stem polynomial $F(\zeta) = \zeta \mathbf{i} - \zeta^2 \in \mathcal{O}_s(\mathbb{C},
\mathbb{M})$ and $q = \mathbf{i} \in \mathbb{H}$, one has $F_{\mathbb{H}}(\mathbf{i}) = 0$,
whereas $\sigma(\mathbf{i}) = \{i, -i\}$ and $F(i) = 1 + i\mathbf{i} \neq 0$. -/
theorem remark_zeros_counterexample :
    ∃ (F : StemFunction (U := Set.univ) (fun _ ↦ Iff.rfl)),
      stemQuatFuncCalc F ⟨0, 1, 0, 0⟩ = 0 ∧
        Complex.I ∈ quatSpectrum (⟨0, 1, 0, 0⟩ : ℍ) ∧
        F.toFun ⟨Complex.I, trivial⟩ ≠ 0 := by
  let F : StemFunction (U := Set.univ) (fun _ ↦ Iff.rfl) :=
    { toFun := fun z ↦ (z.1 • ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩) - (z.1 ^ 2) • 1
      isStem' := fun z ↦ by
        simp only [map_sub, conjM_smul, conjM_ofQuat, map_one, Complex.star_def, map_pow] }
  refine ⟨F, ?_, ?_, ?_⟩
  · have hI_mem : (⟨0, 1, 0, 0⟩ : ℍ) ∈ Quaternion.imaginaryUnitSphere :=
      Quaternion.imI_mem_imaginaryUnitSphere
    have him_eq : Quaternion.im (⟨0, 1, 0, 0⟩ : ℍ) = ⟨0, 1, 0, 0⟩ := by
      ext <;> simp
    have hnorm : ‖Quaternion.im (⟨0, 1, 0, 0⟩ : ℍ)‖ = 1 := by
      rw [him_eq]
      exact Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere hI_mem
    have hp : quatEigenvalPlus (⟨0, 1, 0, 0⟩ : ℍ) = Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus_def, hnorm]
    have hm : quatEigenvalMinus (⟨0, 1, 0, 0⟩ : ℍ) = -Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp [quatEigenvalMinus_def, hnorm]
    have hu : imagUnit (⟨0, 1, 0, 0⟩ : ℍ) = ⟨0, 1, 0, 0⟩ := by
      have hne : Quaternion.im (⟨0, 1, 0, 0⟩ : ℍ) ≠ 0 := by
        intro h0
        have := congrArg (fun x : ℍ ↦ x.imI) h0
        simp [him_eq] at this
      rw [imagUnit_of_im_ne_zero hne, hnorm, inv_one, one_smul, him_eq]
    rw [quatFuncCalc_eq_zero_iff_idem F (fun _ _ ↦ trivial)]
    have hidem_mul : ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩ * spectralIdemPlus ⟨0, 1, 0, 0⟩ =
        Complex.I • spectralIdemPlus ⟨0, 1, 0, 0⟩ :=
      ofQuat_mul_spectralIdemPlus hI_mem
    have hidem_mul_m : ComplexQuaternion.ofQuat ⟨0, 1, 0, 0⟩ * spectralIdemMinus ⟨0, 1, 0, 0⟩ =
        (-Complex.I) • spectralIdemMinus ⟨0, 1, 0, 0⟩ :=
      ofQuat_mul_spectralIdemMinus hI_mem
    refine ⟨?_, ?_⟩
    · dsimp only [F]
      rw [hp, hu, sub_mul, smul_mul_assoc, hidem_mul, smul_smul, Complex.I_mul_I,
        smul_mul_assoc, one_mul, Complex.I_sq, sub_self]
    · dsimp only [F]
      rw [hm, hu, sub_mul, smul_mul_assoc, hidem_mul_m, smul_smul, neg_mul_neg, Complex.I_mul_I,
        smul_mul_assoc, one_mul, neg_sq, Complex.I_sq, sub_self]
  · refine Or.inl ?_
    have him_eq : Quaternion.im (⟨0, 1, 0, 0⟩ : ℍ) = ⟨0, 1, 0, 0⟩ := by
      ext <;> simp
    have hnorm : ‖Quaternion.im (⟨0, 1, 0, 0⟩ : ℍ)‖ = 1 := by
      rw [him_eq]
      exact Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere Quaternion.imI_mem_imaginaryUnitSphere
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus_def, hnorm]
  · intro h0
    have hre := congrArg (fun x : ℍ ↦ x.re) (congrArg ComplexQuaternion.re h0)
    simp [F] at hre

/-- **Theorem 3 (`\label{gfc}`) — $\mathbb{R}$-linear map**: on $\Omega = U_{\mathbb{H}}$, the map
$\mathcal{S}(U, \mathbb{M}) \ni F \mapsto F_{\mathbb{H}} \in
\mathcal{F}(U_{\mathbb{H}}, \mathbb{H})$
is $\mathbb{R}$-linear. -/
noncomputable def stemQuatFuncCalcLinearMap {U : Set ℂ} (hU : IsConjSymmetric U) :
    StemFunction hU →ₗ[ℝ] (spectralHull U → ℍ) where
  toFun F q := stemQuatFuncCalc F q.1
  map_add' F G := by
    funext q
    apply ComplexQuaternion.ofQuat_injective
    rw [Pi.add_apply, ofQuat_add, ofQuat_stemQuatFuncCalc (F + G) q.2,
      ofQuat_stemQuatFuncCalc F q.2, ofQuat_stemQuatFuncCalc G q.2]
    have hp := (F + G).extendByZero_apply
      ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩
    have hm := (F + G).extendByZero_apply
      ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩
    have hFp := F.extendByZero_apply
      ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩
    have hFm := F.extendByZero_apply
      ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩
    have hGp := G.extendByZero_apply
      ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩
    have hGm := G.extendByZero_apply
      ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩
    simp only [quatFuncCalc, hp, hm, hFp, hFm, hGp, hGm]
    change (F.toFun ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩ +
          G.toFun ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩) *
        spectralIdemPlus (imagUnit q.1) +
        (F.toFun ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩ +
          G.toFun ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩) *
        spectralIdemMinus (imagUnit q.1) = _
    rw [add_mul, add_mul]
    abel
  map_smul' r F := by
    funext q
    apply ComplexQuaternion.ofQuat_injective
    rw [RingHom.id_apply, Pi.smul_apply, ofQuat_rsmul,
      ofQuat_stemQuatFuncCalc (r • F) q.2, ofQuat_stemQuatFuncCalc F q.2]
    have hp := (r • F).extendByZero_apply
      ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩
    have hm := (r • F).extendByZero_apply
      ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩
    have hFp := F.extendByZero_apply
      ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩
    have hFm := F.extendByZero_apply
      ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩
    simp only [quatFuncCalc, hp, hm, hFp, hFm]
    have h1 : (r • F).toFun ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩ =
        r • F.toFun ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩ := rfl
    have h2 : (r • F).toFun ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩ =
        r • F.toFun ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩ := rfl
    rw [h1, h2]
    refine ComplexQuaternion.ext ?_ ?_ <;>
      · ext <;> simp [smul_add]

@[simp]
theorem stemQuatFuncCalcLinearMap_apply {U : Set ℂ} (hU : IsConjSymmetric U)
    (F : StemFunction hU) (q : spectralHull U) :
    stemQuatFuncCalcLinearMap hU F q = stemQuatFuncCalc F q.1 :=
  rfl

/-- **Theorem 3 (`\label{gfc}`) — Injectivity**:
$\mathcal{S}(U, \mathbb{M}) \ni F \mapsto F_{\mathbb{H}} \in
\mathcal{F}(U_{\mathbb{H}}, \mathbb{H})$ is injective. -/
theorem stemQuatFuncCalcLinearMap_injective {U : Set ℂ} (hU : IsConjSymmetric U) :
    Function.Injective (stemQuatFuncCalcLinearMap hU) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  refine StemFunction.ext (funext fun ⟨c, hcU⟩ ↦ ?_)
  obtain ⟨s, hs⟩ := Quaternion.nonempty_imaginaryUnitSphere
  have hq_mem : Quaternion.sliceEmbed s c ∈ spectralHull U := by
    rw [mem_spectralHull_iff, quatSpectrum_sliceEmbed hs c]
    intro w hw
    rcases hw with rfl | rfl
    · exact hcU
    · exact (hU c).mp hcU
  have hsub := (quatFuncCalc_eq_zero_on_sphere_iff F hq_mem).mp
    (fun h hh _ ↦ congrFun hF ⟨h, hh⟩)
  have hc_spec : c ∈ quatSpectrum (Quaternion.sliceEmbed s c) := by
    rw [quatSpectrum_sliceEmbed hs c]
    exact Or.inl rfl
  exact hsub c hc_spec

/-- **Theorem 3 (`\label{gfc}`) — Right $\mathcal{S}(U)$-module multiplicativity**:
$(F \cdot f)_{\mathbb{H}}(q) = F_{\mathbb{H}}(q) \cdot f_{\mathbb{H}}(q)$ for all
$F \in \mathcal{S}(U, \mathbb{M})$, $f \in \mathcal{S}(U)$, and $q \in U_{\mathbb{H}}$. -/
theorem stemQuatFuncCalc_mul_scalar {U : Set ℂ} {hU : IsConjSymmetric U}
    (F : StemFunction hU) (f : ScalarStemFunction hU) {q : ℍ} (hq : q ∈ spectralHull U) :
    stemQuatFuncCalc (f.mulRight F) q =
      stemQuatFuncCalc F q * scalarStemQuatFuncCalc f q := by
  apply ComplexQuaternion.ofQuat_injective
  have hs := imagUnit_mem_imaginaryUnitSphere q
  rw [ofQuat_mul, ofQuat_stemQuatFuncCalc (f.mulRight F) hq,
    ofQuat_stemQuatFuncCalc F hq, ofQuat_scalarStemQuatFuncCalc f hq]
  have hp_mem := hq (quatEigenvalPlus_mem_quatSpectrum q)
  have hm_mem := hq (quatEigenvalMinus_mem_quatSpectrum q)
  have hFf_p := (f.mulRight F).extendByZero_apply ⟨quatEigenvalPlus q, hp_mem⟩
  have hFf_m := (f.mulRight F).extendByZero_apply ⟨quatEigenvalMinus q, hm_mem⟩
  have hFp := F.extendByZero_apply ⟨quatEigenvalPlus q, hp_mem⟩
  have hFm := F.extendByZero_apply ⟨quatEigenvalMinus q, hm_mem⟩
  have hfp := f.toStemFunction.extendByZero_apply ⟨quatEigenvalPlus q, hp_mem⟩
  have hfm := f.toStemFunction.extendByZero_apply ⟨quatEigenvalMinus q, hm_mem⟩
  simp only [quatFuncCalc, hFf_p, hFf_m, hFp, hFm, hfp, hfm]
  dsimp only [ScalarStemFunction.mulRight, ScalarStemFunction.toStemFunction]
  set Fp := F.toFun ⟨quatEigenvalPlus q, hp_mem⟩
  set Fm := F.toFun ⟨quatEigenvalMinus q, hm_mem⟩
  set fp := algebraMap ℂ ComplexQuaternion (f.toFun ⟨quatEigenvalPlus q, hp_mem⟩)
  set fm := algebraMap ℂ ComplexQuaternion (f.toFun ⟨quatEigenvalMinus q, hm_mem⟩)
  set ip := spectralIdemPlus (imagUnit q)
  set im := spectralIdemMinus (imagUnit q)
  have hcomm_p : fp * ip = ip * fp :=
    Algebra.commutes (f.toFun ⟨quatEigenvalPlus q, hp_mem⟩) ip
  have hcomm_m : fm * im = im * fm :=
    Algebra.commutes (f.toFun ⟨quatEigenvalMinus q, hm_mem⟩) im
  have hcomm_ip_fm : ip * fm = fm * ip :=
    (Algebra.commutes (f.toFun ⟨quatEigenvalMinus q, hm_mem⟩) ip).symm
  have hcomm_im_fp : im * fp = fp * im :=
    (Algebra.commutes (f.toFun ⟨quatEigenvalPlus q, hp_mem⟩) im).symm
  calc (Fp * fp) * ip + (Fm * fm) * im
      = Fp * (fp * ip) + Fm * (fm * im) := by rw [mul_assoc, mul_assoc]
    _ = Fp * (ip * fp) + Fm * (im * fm) := by rw [hcomm_p, hcomm_m]
    _ = (Fp * ip) * fp + (Fm * im) * fm := by rw [← mul_assoc, ← mul_assoc]
    _ = ((Fp * ip) * ip) * fp + ((Fm * im) * im) * fm := by
        rw [mul_assoc Fp ip ip, spectralIdemPlus_mul_self hs,
          mul_assoc Fm im im, spectralIdemMinus_mul_self hs]
    _ = (Fp * ip) * (ip * fp) + (Fm * im) * (im * fm) := by
        rw [mul_assoc (Fp * ip) ip fp, mul_assoc (Fm * im) im fm]
    _ = (Fp * ip) * (fp * ip) + (Fm * im) * (fm * im) := by rw [← hcomm_p, ← hcomm_m]
    _ = (Fp * ip + Fm * im) * (fp * ip + fm * im) := by
        have hcross1 : (Fp * ip) * (fm * im) = 0 := by
          calc (Fp * ip) * (fm * im) = Fp * ((ip * fm) * im) := by rw [mul_assoc, mul_assoc]
            _ = Fp * ((fm * ip) * im) := by rw [hcomm_ip_fm]
            _ = Fp * (fm * (ip * im)) := by rw [mul_assoc]
            _ = 0 := by rw [spectralIdemPlus_mul_spectralIdemMinus hs, mul_zero, mul_zero]
        have hcross2 : (Fm * im) * (fp * ip) = 0 := by
          calc (Fm * im) * (fp * ip) = Fm * ((im * fp) * ip) := by rw [mul_assoc, mul_assoc]
            _ = Fm * ((fp * im) * ip) := by rw [hcomm_im_fp]
            _ = Fm * (fp * (im * ip)) := by rw [mul_assoc]
            _ = 0 := by rw [spectralIdemMinus_mul_spectralIdemPlus hs, mul_zero, mul_zero]
        rw [add_mul, mul_add, mul_add, hcross1, hcross2, add_zero, zero_add]

/-- **Theorem 3 (`\label{gfc}`) — Unital injective $\mathbb{R}$-algebra homomorphism**:
$\mathcal{S}(U) \ni f \mapsto f_{\mathbb{H}} \in \mathcal{F}(U_{\mathbb{H}}, \mathbb{H})$ is a
unital, multiplicative $\mathbb{R}$-algebra homomorphism. -/
noncomputable def scalarStemQuatFuncCalcAlgHom {U : Set ℂ} (hU : IsConjSymmetric U) :
    ScalarStemFunction hU →ₐ[ℝ] (spectralHull U → ℍ) where
  toFun f q := scalarStemQuatFuncCalc f q.1
  map_one' := by
    funext q
    apply ComplexQuaternion.ofQuat_injective
    rw [Pi.one_apply, ofQuat_one, ofQuat_scalarStemQuatFuncCalc (1 : ScalarStemFunction hU) q.2]
    have hp := (1 : ScalarStemFunction hU).toStemFunction.extendByZero_apply
      ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩
    have hm := (1 : ScalarStemFunction hU).toStemFunction.extendByZero_apply
      ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩
    dsimp only [ScalarStemFunction.toStemFunction] at hp hm ⊢
    simp only [quatFuncCalc, hp, hm]
    have h1 : (1 : ScalarStemFunction hU).toFun
        ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩ = 1 := rfl
    have h2 : (1 : ScalarStemFunction hU).toFun
        ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩ = 1 := rfl
    rw [h1, h2, map_one, one_mul, one_mul, spectralIdemPlus_add_spectralIdemMinus]
  map_mul' f g := by
    funext q
    have hmul : (f * g).toStemFunction = g.mulRight f.toStemFunction := by
      refine StemFunction.ext (funext fun z ↦ ?_)
      dsimp only [ScalarStemFunction.toStemFunction, ScalarStemFunction.mulRight,
        HMul.hMul, Mul.mul]
      exact map_mul (algebraMap ℂ ComplexQuaternion) (f.toFun z) (g.toFun z)
    simp only [Pi.mul_apply, scalarStemQuatFuncCalc, hmul]
    exact stemQuatFuncCalc_mul_scalar f.toStemFunction g q.2
  map_zero' := by
    funext q
    apply ComplexQuaternion.ofQuat_injective
    rw [Pi.zero_apply, ofQuat_zero, ofQuat_scalarStemQuatFuncCalc (0 : ScalarStemFunction hU) q.2]
    have hp := (0 : ScalarStemFunction hU).toStemFunction.extendByZero_apply
      ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩
    have hm := (0 : ScalarStemFunction hU).toStemFunction.extendByZero_apply
      ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩
    dsimp only [ScalarStemFunction.toStemFunction] at hp hm ⊢
    simp only [quatFuncCalc, hp, hm]
    have h1 : (0 : ScalarStemFunction hU).toFun
        ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩ = 0 := rfl
    have h2 : (0 : ScalarStemFunction hU).toFun
        ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩ = 0 := rfl
    rw [h1, h2, map_zero, zero_mul, zero_mul, add_zero]
  map_add' f g := by
    have hadd : (f + g).toStemFunction = f.toStemFunction + g.toStemFunction := by
      refine StemFunction.ext (funext fun z ↦ ?_)
      dsimp only [ScalarStemFunction.toStemFunction, HAdd.hAdd, Add.add]
      exact map_add (algebraMap ℂ ComplexQuaternion) (f.toFun z) (g.toFun z)
    funext q
    simp only [Pi.add_apply, scalarStemQuatFuncCalc, hadd]
    exact congrFun ((stemQuatFuncCalcLinearMap hU).map_add f.toStemFunction g.toStemFunction) q
  commutes' r := by
    funext q
    change scalarStemQuatFuncCalc (algebraMap ℝ (ScalarStemFunction hU) r) q.1 = (r : ℍ)
    apply ComplexQuaternion.ofQuat_injective
    rw [← ComplexQuaternion.algebraMap_real_eq_ofQuat,
      ofQuat_scalarStemQuatFuncCalc (algebraMap ℝ (ScalarStemFunction hU) r) q.2]
    have hp := (algebraMap ℝ (ScalarStemFunction hU) r).toStemFunction.extendByZero_apply
      ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩
    have hm := (algebraMap ℝ (ScalarStemFunction hU) r).toStemFunction.extendByZero_apply
      ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩
    dsimp only [ScalarStemFunction.toStemFunction] at hp hm ⊢
    simp only [quatFuncCalc, hp, hm]
    have h1 : (algebraMap ℝ (ScalarStemFunction hU) r).toFun
        ⟨quatEigenvalPlus q.1, q.2 (quatEigenvalPlus_mem_quatSpectrum q.1)⟩ = (r : ℂ) := rfl
    have h2 : (algebraMap ℝ (ScalarStemFunction hU) r).toFun
        ⟨quatEigenvalMinus q.1, q.2 (quatEigenvalMinus_mem_quatSpectrum q.1)⟩ = (r : ℂ) := rfl
    rw [h1, h2, ← mul_add, spectralIdemPlus_add_spectralIdemMinus, mul_one]
    change algebraMap ℂ ComplexQuaternion (algebraMap ℝ ℂ r) = algebraMap ℝ ComplexQuaternion r
    rw [← IsScalarTower.algebraMap_apply ℝ ℂ ComplexQuaternion]

@[simp]
theorem scalarStemQuatFuncCalcAlgHom_apply {U : Set ℂ} (hU : IsConjSymmetric U)
    (f : ScalarStemFunction hU) (q : spectralHull U) :
    scalarStemQuatFuncCalcAlgHom hU f q = scalarStemQuatFuncCalc f q.1 :=
  rfl

theorem scalarStemQuatFuncCalcAlgHom_injective {U : Set ℂ} (hU : IsConjSymmetric U) :
    Function.Injective (scalarStemQuatFuncCalcAlgHom hU) := by
  intro f g hfg
  have hfg' : stemQuatFuncCalcLinearMap hU f.toStemFunction =
      stemQuatFuncCalcLinearMap hU g.toStemFunction := hfg
  have h1 : f.toStemFunction = g.toStemFunction :=
    stemQuatFuncCalcLinearMap_injective hU hfg'
  refine ScalarStemFunction.ext (funext fun z ↦ ?_)
  have h2 := congrArg (fun F : StemFunction hU ↦ F.toFun z) h1
  dsimp only [ScalarStemFunction.toStemFunction] at h2
  have hre := congrArg (fun a : ComplexQuaternion ↦ a.re.re) h2
  have him := congrArg (fun a : ComplexQuaternion ↦ a.im.re) h2
  exact Complex.ext (by simpa using hre) (by simpa using him)

end StemAndFuncCalc

end Papers.arxiv_1905_13051
