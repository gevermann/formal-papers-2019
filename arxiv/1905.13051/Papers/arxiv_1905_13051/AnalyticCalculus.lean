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

public import Papers.arxiv_1905_13051.CauchyTransform

/-!
# Analytic Functional Calculus in the Quaternionic Framework (Section 6, Part I)

This module formalizes the first half of Section 6 of Florian-Horia Vasilescu,
*Quaternionic Regularity via Analytic Functional Calculus* (`arXiv:1905.13051v1`):

1. **$Q$-regular function spaces $\mathcal{R}(\Omega)$ and $\mathcal{R}(\Omega, \mathbb{H})$
   (`Section 6`, `Remark 9`, `\label{deriv}`)**:
   For a spectrally saturated open subset $\Omega \subseteq \mathbb{H}$ with $U =
   \mathfrak{S}(\Omega)$, the commutative real algebra $\mathcal{R}(\Omega) = \{f_{\mathbb{H}} \mid
   f \in \mathcal{O}_s(U)\}$ (`ScalarQRegularFun`) and the right $\mathcal{R}(\Omega)$-module
   $\mathcal{R}(\Omega, \mathbb{H}) = \{F_{\mathbb{H}} \mid F \in \mathcal{O}_s(U, \mathbb{M})\}$
   (`QRegularFun`), together with the pointwise predicate `IsQRegularOn`.
2. **Analytic functional calculus isomorphism and polynomial evaluation
   (`Theorem 5`, `\label{H_afc}`)**:
   - The $\mathbb{R}$-linear isomorphism $\mathcal{O}_s(U, \mathbb{M}) \simeqₗ[\mathbb{R}]
     \mathcal{R}(\Omega, \mathbb{H})$ (`qRegularIso`),
   - The unital $\mathbb{R}$-algebra isomorphism $\mathcal{O}_s(U) \simeqₐ[\mathbb{R}]
     \mathcal{R}(\Omega)$ (`scalarQRegularAlgEquiv`),
   - Compatibility with the right module action $(F \cdot f)_{\mathbb{H}} = F_{\mathbb{H}} \cdot
     f_{\mathbb{H}}$,
   - Evaluation on quaternionic polynomials $P(\zeta) = \sum_{n=0}^m a_n \zeta^n$ ($a_n \in
     \mathbb{H}$): $P_{\mathbb{H}}(q) = \sum_{n=0}^m a_n q^n \in \mathbb{H}$ for all
     $q \in \mathbb{H}$.
3. **Extended derivatives and real-center Taylor expansion (`Remark 8`, `\label{n-deriv}`;
   `Proposition 2`, `\label{series}`)**:
   - Complex derivatives $F^{(n)}$ of $F \in \mathcal{O}_s(U, \mathbb{M})$ belong to
     $\mathcal{O}_s(U, \mathbb{M})$,
   - Extended derivatives $F^{(n)}_{\mathbb{H}}(q) = C[F^{(n)}](q)$ (`extendedDeriv`),
   - Real-center Taylor expansion $F_{\mathbb{H}}(q) = \sum_{n=0}^{\infty}
     \frac{F^{(n)}(s_0)}{n!} (q - s_0)^n$ for $s_0 \in \mathbb{R} \cap U$ and
     $\sigma(q) \subseteq B_{\mathbb{C}}(s_0, r) \subseteq U$ (`Proposition 2`).
-/

@[expose] public section

open Filter Set Topology Complex
open scoped Quaternion Real

namespace Papers.arxiv_1905_13051

open ComplexQuaternion

/-! ### 1. $Q$-Regular Function Spaces $\mathcal{R}(\Omega)$ and $\mathcal{R}(\Omega, \mathbb{H})$
(`Section 6`, `Remark 9`, `\label{deriv}`) -/

section QRegularSpaces

private lemma mem_spectralHull_spectralSupport {Ω : Set ℍ} (hsat : IsSpectrallySaturated Ω)
    {q : ℍ} (hq : q ∈ Ω) : q ∈ spectralHull (spectralSupport Ω) := by
  rwa [hsat.spectralHull_spectralSupport]

/-- Pointwise predicate (`Remark 9`, `\label{deriv}`): $\Phi : \mathbb{H} \to \mathbb{H}$ is
*$Q$-regular* on a spectrally saturated open set $\Omega \subseteq \mathbb{H}$ if it agrees on
$\Omega$ with $F_{\mathbb{H}}$ for some holomorphic stem function
$F \in \mathcal{O}_s(\mathfrak{S}(\Omega), \mathbb{M})$. -/
def IsQRegularOn {Ω : Set ℍ} (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω)
    (Φ : ℍ → ℍ) : Prop :=
  ∃ F : HolomorphicStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω),
    ∀ q ∈ Ω, Φ q = stemQuatFuncCalc F.toStemFunction q

theorem isQRegularOn_def {Ω : Set ℍ} (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω)
    (Φ : ℍ → ℍ) :
    IsQRegularOn hΩ_open hsat Φ ↔
      ∃ F : HolomorphicStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
          (isConjSymmetric_spectralSupport Ω),
        ∀ q ∈ Ω, Φ q = stemQuatFuncCalc F.toStemFunction q :=
  Iff.rfl

/-- The real vector space $\mathcal{R}(\Omega, \mathbb{H}) = \{F_{\mathbb{H}} \mid
F \in \mathcal{O}_s(\mathfrak{S}(\Omega), \mathbb{M})\}$ of $Q$-regular functions on a
spectrally saturated open set $\Omega \subseteq \mathbb{H}$ (`Section 6`, `Remark 9`). -/
@[ext]
structure QRegularFun {Ω : Set ℍ} (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω) where
  /-- Underlying $\mathbb{H}$-valued function on $\Omega$. -/
  toFun : Ω → ℍ
  /-- Witness that `toFun` is the image of some $F \in \mathcal{O}_s(\mathfrak{S}(\Omega),
  \mathbb{M})$ under $F \mapsto F_{\mathbb{H}}$. -/
  mem_range' : ∃ F : HolomorphicStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω),
    ∀ q : Ω, toFun q = stemQuatFuncCalc F.toStemFunction q.1

instance {Ω : Set ℍ} (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω) :
    CoeFun (QRegularFun hΩ_open hsat) (fun _ ↦ Ω → ℍ) :=
  ⟨QRegularFun.toFun⟩

namespace QRegularFun

variable {Ω : Set ℍ} {hΩ_open : IsOpen Ω} {hsat : IsSpectrallySaturated Ω}

instance : Zero (QRegularFun hΩ_open hsat) where
  zero :=
    { toFun := 0
      mem_range' := ⟨0, fun q ↦ by
        have h := congrFun
          ((stemQuatFuncCalcLinearMap (isConjSymmetric_spectralSupport Ω)).map_zero)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        exact h.symm⟩ }

instance : Add (QRegularFun hΩ_open hsat) where
  add Φ Ψ :=
    { toFun := Φ.toFun + Ψ.toFun
      mem_range' := by
        obtain ⟨F, hF⟩ := Φ.mem_range'
        obtain ⟨G, hG⟩ := Ψ.mem_range'
        refine ⟨F + G, fun q ↦ ?_⟩
        have hadd : (F + G).toStemFunction = F.toStemFunction + G.toStemFunction := rfl
        have h := congrFun
          ((stemQuatFuncCalcLinearMap (isConjSymmetric_spectralSupport Ω)).map_add
            F.toStemFunction G.toStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        dsimp only [Pi.add_apply] at h ⊢
        rw [hF q, hG q, hadd]
        exact h.symm }

instance : Neg (QRegularFun hΩ_open hsat) where
  neg Φ :=
    { toFun := -Φ.toFun
      mem_range' := by
        obtain ⟨F, hF⟩ := Φ.mem_range'
        refine ⟨-F, fun q ↦ ?_⟩
        have hneg : (-F).toStemFunction = -F.toStemFunction := rfl
        have h := congrFun
          ((stemQuatFuncCalcLinearMap (isConjSymmetric_spectralSupport Ω)).map_neg
            F.toStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        dsimp only [Pi.neg_apply] at h ⊢
        rw [hF q, hneg]
        exact h.symm }

instance : Sub (QRegularFun hΩ_open hsat) where
  sub Φ Ψ :=
    { toFun := Φ.toFun - Ψ.toFun
      mem_range' := by
        obtain ⟨F, hF⟩ := Φ.mem_range'
        obtain ⟨G, hG⟩ := Ψ.mem_range'
        refine ⟨F - G, fun q ↦ ?_⟩
        have hsub : (F - G).toStemFunction = F.toStemFunction - G.toStemFunction := rfl
        have h := congrFun
          ((stemQuatFuncCalcLinearMap (isConjSymmetric_spectralSupport Ω)).map_sub
            F.toStemFunction G.toStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        dsimp only [Pi.sub_apply] at h ⊢
        rw [hF q, hG q, hsub]
        exact h.symm }

instance : SMul ℝ (QRegularFun hΩ_open hsat) where
  smul r Φ :=
    { toFun := r • Φ.toFun
      mem_range' := by
        obtain ⟨F, hF⟩ := Φ.mem_range'
        refine ⟨r • F, fun q ↦ ?_⟩
        have hsmul : (r • F).toStemFunction = r • F.toStemFunction := rfl
        have h := congrFun
          ((stemQuatFuncCalcLinearMap (isConjSymmetric_spectralSupport Ω)).map_smul
            r F.toStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.smul_apply, stemQuatFuncCalcLinearMap_apply] at h ⊢
        rw [hF q, hsmul]
        exact h.symm }

noncomputable instance : AddCommGroup (QRegularFun hΩ_open hsat) where
  add_assoc Φ Ψ Χ := QRegularFun.ext (add_assoc Φ.toFun Ψ.toFun Χ.toFun)
  zero_add Φ := QRegularFun.ext (zero_add Φ.toFun)
  add_zero Φ := QRegularFun.ext (add_zero Φ.toFun)
  neg_add_cancel Φ := QRegularFun.ext (neg_add_cancel Φ.toFun)
  add_comm Φ Ψ := QRegularFun.ext (add_comm Φ.toFun Ψ.toFun)
  sub_eq_add_neg Φ Ψ := QRegularFun.ext (sub_eq_add_neg Φ.toFun Ψ.toFun)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module ℝ (QRegularFun hΩ_open hsat) :=
  Function.Injective.module ℝ
    { toFun := QRegularFun.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ QRegularFun.ext h) (fun _ _ ↦ rfl)

end QRegularFun

/-- The commutative real algebra $\mathcal{R}(\Omega) = \{f_{\mathbb{H}} \mid
f \in \mathcal{O}_s(\mathfrak{S}(\Omega))\}$ on a spectrally saturated open set
$\Omega \subseteq \mathbb{H}$ (`Section 6`, `Theorem 5`). -/
@[ext]
structure ScalarQRegularFun {Ω : Set ℍ} (hΩ_open : IsOpen Ω)
    (hsat : IsSpectrallySaturated Ω) where
  /-- Underlying $\mathbb{H}$-valued function on $\Omega$. -/
  toFun : Ω → ℍ
  /-- Witness that `toFun` is the image of some $f \in \mathcal{O}_s(\mathfrak{S}(\Omega))$
  under $f \mapsto f_{\mathbb{H}}$. -/
  mem_range' : ∃ f : HolomorphicScalarStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω),
    ∀ q : Ω, toFun q = scalarStemQuatFuncCalc f.toScalarStemFunction q.1

instance {Ω : Set ℍ} (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω) :
    CoeFun (ScalarQRegularFun hΩ_open hsat) (fun _ ↦ Ω → ℍ) :=
  ⟨ScalarQRegularFun.toFun⟩

namespace ScalarQRegularFun

variable {Ω : Set ℍ} {hΩ_open : IsOpen Ω} {hsat : IsSpectrallySaturated Ω}

private lemma scalarAlgHom_ringHom_apply {U : Set ℂ} (hU : IsConjSymmetric U)
    (f : ScalarStemFunction hU) (q : spectralHull U) :
    (scalarStemQuatFuncCalcAlgHom hU).toRingHom f q = scalarStemQuatFuncCalc f q.1 :=
  rfl

instance : Zero (ScalarQRegularFun hΩ_open hsat) where
  zero :=
    { toFun := 0
      mem_range' := ⟨0, fun q ↦ by
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_zero)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.zero_apply, scalarAlgHom_ringHom_apply] at h ⊢
        exact h.symm⟩ }

instance : One (ScalarQRegularFun hΩ_open hsat) where
  one :=
    { toFun := 1
      mem_range' := ⟨1, fun q ↦ by
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_one)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.one_apply, scalarAlgHom_ringHom_apply] at h ⊢
        exact h.symm⟩ }

instance : Add (ScalarQRegularFun hΩ_open hsat) where
  add φ ψ :=
    { toFun := φ.toFun + ψ.toFun
      mem_range' := by
        obtain ⟨f, hf⟩ := φ.mem_range'
        obtain ⟨g, hg⟩ := ψ.mem_range'
        refine ⟨f + g, fun q ↦ ?_⟩
        have hadd : (f + g).toScalarStemFunction =
            f.toScalarStemFunction + g.toScalarStemFunction := rfl
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_add
            f.toScalarStemFunction g.toScalarStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.add_apply, scalarAlgHom_ringHom_apply] at h ⊢
        rw [hf q, hg q, hadd]
        exact h.symm }

instance : Neg (ScalarQRegularFun hΩ_open hsat) where
  neg φ :=
    { toFun := -φ.toFun
      mem_range' := by
        obtain ⟨f, hf⟩ := φ.mem_range'
        refine ⟨-f, fun q ↦ ?_⟩
        have hneg : (-f).toScalarStemFunction = -f.toScalarStemFunction := rfl
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_neg
            f.toScalarStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.neg_apply, scalarAlgHom_ringHom_apply] at h ⊢
        rw [hf q, hneg]
        exact h.symm }

instance : Sub (ScalarQRegularFun hΩ_open hsat) where
  sub φ ψ :=
    { toFun := φ.toFun - ψ.toFun
      mem_range' := by
        obtain ⟨f, hf⟩ := φ.mem_range'
        obtain ⟨g, hg⟩ := ψ.mem_range'
        refine ⟨f - g, fun q ↦ ?_⟩
        have hsub : (f - g).toScalarStemFunction =
            f.toScalarStemFunction - g.toScalarStemFunction := rfl
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_sub
            f.toScalarStemFunction g.toScalarStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.sub_apply, scalarAlgHom_ringHom_apply] at h ⊢
        rw [hf q, hg q, hsub]
        exact h.symm }

instance : Mul (ScalarQRegularFun hΩ_open hsat) where
  mul φ ψ :=
    { toFun := φ.toFun * ψ.toFun
      mem_range' := by
        obtain ⟨f, hf⟩ := φ.mem_range'
        obtain ⟨g, hg⟩ := ψ.mem_range'
        refine ⟨f * g, fun q ↦ ?_⟩
        have hmul : (f * g).toScalarStemFunction =
            f.toScalarStemFunction * g.toScalarStemFunction := rfl
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_mul
            f.toScalarStemFunction g.toScalarStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.mul_apply, scalarAlgHom_ringHom_apply] at h ⊢
        rw [hf q, hg q, hmul]
        exact h.symm }

instance : Pow (ScalarQRegularFun hΩ_open hsat) ℕ where
  pow φ n :=
    { toFun := φ.toFun ^ n
      mem_range' := by
        obtain ⟨f, hf⟩ := φ.mem_range'
        refine ⟨f ^ n, fun q ↦ ?_⟩
        have hpow : (f ^ n).toScalarStemFunction = f.toScalarStemFunction ^ n := rfl
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_pow
            f.toScalarStemFunction n)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.pow_apply, scalarAlgHom_ringHom_apply] at h ⊢
        rw [hf q, hpow]
        exact h.symm }

noncomputable instance : SMul ℝ (ScalarQRegularFun hΩ_open hsat) where
  smul r φ :=
    { toFun := r • φ.toFun
      mem_range' := by
        obtain ⟨f, hf⟩ := φ.mem_range'
        refine ⟨r • f, fun q ↦ ?_⟩
        have hsmul : (r • f).toScalarStemFunction = r • f.toScalarStemFunction := rfl
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom
            (isConjSymmetric_spectralSupport Ω)).toLinearMap.map_smul r f.toScalarStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [AlgHom.toLinearMap_apply, Pi.smul_apply,
          scalarStemQuatFuncCalcAlgHom_apply] at h ⊢
        rw [hf q, hsmul]
        exact h.symm }

instance : NatCast (ScalarQRegularFun hΩ_open hsat) where
  natCast n :=
    { toFun := (n : Ω → ℍ)
      mem_range' := ⟨(n : HolomorphicScalarStemFunction
          (IsOpen.isOpen_spectralSupport hΩ_open hsat) (isConjSymmetric_spectralSupport Ω)),
        fun q ↦ by
          have h := congrFun
            (map_natCast
              (scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).toRingHom n)
            ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
          simp only [scalarAlgHom_ringHom_apply] at h ⊢
          exact h.symm⟩ }

instance : IntCast (ScalarQRegularFun hΩ_open hsat) where
  intCast n :=
    { toFun := (n : Ω → ℍ)
      mem_range' := ⟨(n : HolomorphicScalarStemFunction
          (IsOpen.isOpen_spectralSupport hΩ_open hsat) (isConjSymmetric_spectralSupport Ω)),
        fun q ↦ by
          have h := congrFun
            (map_intCast
              (scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).toRingHom n)
            ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
          simp only [scalarAlgHom_ringHom_apply] at h ⊢
          exact h.symm⟩ }

@[simp]
theorem coe_add (φ ψ : ScalarQRegularFun hΩ_open hsat) :
    (φ + ψ).toFun = φ.toFun + ψ.toFun :=
  rfl

@[simp]
theorem coe_mul (φ ψ : ScalarQRegularFun hΩ_open hsat) :
    (φ * ψ).toFun = φ.toFun * ψ.toFun :=
  rfl

@[simp]
theorem coe_smul (r : ℝ) (φ : ScalarQRegularFun hΩ_open hsat) :
    (r • φ).toFun = r • φ.toFun :=
  rfl

noncomputable instance : CommRing (ScalarQRegularFun hΩ_open hsat) where
  add_assoc φ ψ χ := ScalarQRegularFun.ext (add_assoc φ.toFun ψ.toFun χ.toFun)
  zero_add φ := ScalarQRegularFun.ext (zero_add φ.toFun)
  add_zero φ := ScalarQRegularFun.ext (add_zero φ.toFun)
  neg_add_cancel φ := ScalarQRegularFun.ext (neg_add_cancel φ.toFun)
  add_comm φ ψ := ScalarQRegularFun.ext (add_comm φ.toFun ψ.toFun)
  sub_eq_add_neg φ ψ := ScalarQRegularFun.ext (sub_eq_add_neg φ.toFun ψ.toFun)
  mul_assoc φ ψ χ := ScalarQRegularFun.ext (mul_assoc φ.toFun ψ.toFun χ.toFun)
  one_mul φ := ScalarQRegularFun.ext (one_mul φ.toFun)
  mul_one φ := ScalarQRegularFun.ext (mul_one φ.toFun)
  left_distrib φ ψ χ := ScalarQRegularFun.ext (left_distrib φ.toFun ψ.toFun χ.toFun)
  right_distrib φ ψ χ := ScalarQRegularFun.ext (right_distrib φ.toFun ψ.toFun χ.toFun)
  zero_mul φ := ScalarQRegularFun.ext (zero_mul φ.toFun)
  mul_zero φ := ScalarQRegularFun.ext (mul_zero φ.toFun)
  mul_comm φ ψ := by
    obtain ⟨f, hf⟩ := φ.mem_range'
    obtain ⟨g, hg⟩ := ψ.mem_range'
    refine ScalarQRegularFun.ext (funext fun q ↦ ?_)
    have hfg_comm : f.toScalarStemFunction * g.toScalarStemFunction =
        g.toScalarStemFunction * f.toScalarStemFunction := mul_comm _ _
    have h1 := congrFun
      ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_mul
        f.toScalarStemFunction g.toScalarStemFunction)
      ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
    have h2 := congrFun
      ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_mul
        g.toScalarStemFunction f.toScalarStemFunction)
      ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
    simp only [coe_mul, Pi.mul_apply, scalarAlgHom_ringHom_apply] at h1 h2 ⊢
    rw [hf q, hg q, ← h1, hfg_comm, h2]
  npow n φ := φ ^ n
  npow_zero φ := ScalarQRegularFun.ext (pow_zero φ.toFun)
  npow_succ n φ := ScalarQRegularFun.ext (pow_succ φ.toFun n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := ScalarQRegularFun.ext Nat.cast_zero
  natCast_succ n := ScalarQRegularFun.ext (Nat.cast_succ n)
  intCast_ofNat n := ScalarQRegularFun.ext (Int.cast_natCast n)
  intCast_negSucc n := ScalarQRegularFun.ext (funext fun _ ↦ Int.cast_negSucc n)

noncomputable instance : Algebra ℝ (ScalarQRegularFun hΩ_open hsat) where
  algebraMap :=
    { toFun := fun r ↦
        { toFun := fun _ ↦ (r : ℍ)
          mem_range' := ⟨algebraMap ℝ (HolomorphicScalarStemFunction
              (IsOpen.isOpen_spectralSupport hΩ_open hsat) (isConjSymmetric_spectralSupport Ω)) r,
            fun q ↦ by
              have h := congrFun
                ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).commutes r)
                ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
              simp only [scalarStemQuatFuncCalcAlgHom_apply] at h ⊢
              exact h.symm⟩ }
      map_one' := ScalarQRegularFun.ext (funext fun _ ↦ Quaternion.coe_one)
      map_mul' r s := ScalarQRegularFun.ext (funext fun _ ↦ by
        simp only [coe_mul, Pi.mul_apply]
        exact Quaternion.coe_mul r s)
      map_zero' := ScalarQRegularFun.ext (funext fun _ ↦ Quaternion.coe_zero)
      map_add' r s := ScalarQRegularFun.ext (funext fun _ ↦ by
        simp only [coe_add, Pi.add_apply]
        exact Quaternion.coe_add r s) }
  commutes' r φ := ScalarQRegularFun.ext (funext fun q ↦ by
    simp only [coe_mul, Pi.mul_apply]
    exact Algebra.commutes r (φ.toFun q))
  smul_def' r φ := ScalarQRegularFun.ext (funext fun q ↦ by
    simp only [coe_smul, coe_mul, Pi.smul_apply, Pi.mul_apply]
    exact Algebra.smul_def r (φ.toFun q))

/-- Right multiplication of a $Q$-regular function $\Phi \in \mathcal{R}(\Omega, \mathbb{H})$
by $\varphi \in \mathcal{R}(\Omega)$, yielding $(\Phi \cdot \varphi)(q) = \Phi(q)\varphi(q) \in
\mathcal{R}(\Omega, \mathbb{H})$ (`Theorem 5`, `\label{H_afc}`). -/
noncomputable def mulRight (Φ : QRegularFun hΩ_open hsat)
    (φ : ScalarQRegularFun hΩ_open hsat) : QRegularFun hΩ_open hsat where
  toFun q := Φ.toFun q * φ.toFun q
  mem_range' := by
    obtain ⟨F, hF⟩ := Φ.mem_range'
    obtain ⟨f, hf⟩ := φ.mem_range'
    refine ⟨f.mulRight F, fun q ↦ ?_⟩
    have hmul : (f.mulRight F).toStemFunction = f.toScalarStemFunction.mulRight F.toStemFunction :=
      rfl
    rw [hF q, hf q, hmul]
    exact (stemQuatFuncCalc_mul_scalar F.toStemFunction f.toScalarStemFunction
      (mem_spectralHull_spectralSupport hsat q.2)).symm

end ScalarQRegularFun

end QRegularSpaces

/-! ### 2. Analytic Functional Calculus Isomorphism & Polynomial Evaluation
(`Theorem 5`, `\label{H_afc}`) -/

section AnalyticFunctionalCalculus

private lemma scalarAlgHom_ringHom_apply' {U : Set ℂ} (hU : IsConjSymmetric U)
    (f : ScalarStemFunction hU) (q : spectralHull U) :
    (scalarStemQuatFuncCalcAlgHom hU).toRingHom f q = scalarStemQuatFuncCalc f q.1 :=
  rfl

/-- **Theorem 5 (`\label{H_afc}`, $\mathbb{R}$-linear isomorphism)**: for any spectrally
saturated open set $\Omega \subseteq \mathbb{H}$ with $U = \mathfrak{S}(\Omega)$, the map
$\mathcal{O}_s(U, \mathbb{M}) \ni F \mapsto F_{\mathbb{H}}|_{\Omega} \in
\mathcal{R}(\Omega, \mathbb{H})$ is an $\mathbb{R}$-linear isomorphism. -/
noncomputable def qRegularIso {Ω : Set ℍ} (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω) :
    HolomorphicStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω) ≃ₗ[ℝ] QRegularFun hΩ_open hsat :=
  let toLin : HolomorphicStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω) →ₗ[ℝ] QRegularFun hΩ_open hsat :=
    { toFun := fun F ↦
        { toFun := fun q ↦ stemQuatFuncCalc F.toStemFunction q.1
          mem_range' := ⟨F, fun _ ↦ rfl⟩ }
      map_add' := fun F G ↦ QRegularFun.ext (funext fun q ↦ by
        have hadd : (F + G).toStemFunction = F.toStemFunction + G.toStemFunction := rfl
        have h := congrFun
          ((stemQuatFuncCalcLinearMap (isConjSymmetric_spectralSupport Ω)).map_add
            F.toStemFunction G.toStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.add_apply, stemQuatFuncCalcLinearMap_apply] at h ⊢
        rw [hadd]
        exact h)
      map_smul' := fun r F ↦ QRegularFun.ext (funext fun q ↦ by
        have h := congrFun
          ((stemQuatFuncCalcLinearMap (isConjSymmetric_spectralSupport Ω)).map_smul
            r F.toStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.smul_apply, stemQuatFuncCalcLinearMap_apply] at h ⊢
        exact h) }
  LinearEquiv.ofBijective toLin
    ⟨fun F G hFG ↦ by
      have hstem : F.toStemFunction = G.toStemFunction := by
        refine stemQuatFuncCalcLinearMap_injective (isConjSymmetric_spectralSupport Ω) ?_
        funext ⟨q, hq⟩
        have hqΩ : q ∈ Ω := by rwa [hsat.spectralHull_spectralSupport] at hq
        exact congrFun (congrArg QRegularFun.toFun hFG) ⟨q, hqΩ⟩
      exact HolomorphicStemFunction.toStemFunction_injective hstem,
    fun Φ ↦ by
      obtain ⟨F, hF⟩ := Φ.mem_range'
      exact ⟨F, QRegularFun.ext (funext fun q ↦ (hF q).symm)⟩⟩

/-- **Theorem 5 (`\label{H_afc}`, $\mathbb{R}$-algebra isomorphism)**: for any spectrally
saturated open set $\Omega \subseteq \mathbb{H}$ with $U = \mathfrak{S}(\Omega)$, the map
$\mathcal{O}_s(U) \ni f \mapsto f_{\mathbb{H}}|_{\Omega} \in \mathcal{R}(\Omega)$ is a unital
$\mathbb{R}$-algebra isomorphism. -/
noncomputable def scalarQRegularAlgEquiv {Ω : Set ℍ} (hΩ_open : IsOpen Ω)
    (hsat : IsSpectrallySaturated Ω) :
    HolomorphicScalarStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω) ≃ₐ[ℝ] ScalarQRegularFun hΩ_open hsat :=
  let toAlg : HolomorphicScalarStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω) →ₐ[ℝ] ScalarQRegularFun hΩ_open hsat :=
    { toFun := fun f ↦
        { toFun := fun q ↦ scalarStemQuatFuncCalc f.toScalarStemFunction q.1
          mem_range' := ⟨f, fun _ ↦ rfl⟩ }
      map_one' := ScalarQRegularFun.ext (funext fun q ↦ by
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_one)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.one_apply, scalarAlgHom_ringHom_apply'] at h ⊢
        change scalarStemQuatFuncCalc 1 q.1 = 1
        exact h)
      map_mul' := fun f g ↦ ScalarQRegularFun.ext (funext fun q ↦ by
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_mul
            f.toScalarStemFunction g.toScalarStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.mul_apply, scalarAlgHom_ringHom_apply'] at h ⊢
        have hmul : (f * g).toScalarStemFunction =
            f.toScalarStemFunction * g.toScalarStemFunction := rfl
        rw [hmul]
        exact h)
      map_zero' := ScalarQRegularFun.ext (funext fun q ↦ by
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_zero)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.zero_apply, scalarAlgHom_ringHom_apply'] at h ⊢
        change scalarStemQuatFuncCalc 0 q.1 = 0
        exact h)
      map_add' := fun f g ↦ ScalarQRegularFun.ext (funext fun q ↦ by
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).map_add
            f.toScalarStemFunction g.toScalarStemFunction)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [Pi.add_apply, scalarAlgHom_ringHom_apply'] at h ⊢
        have hadd : (f + g).toScalarStemFunction =
            f.toScalarStemFunction + g.toScalarStemFunction := rfl
        rw [hadd]
        exact h)
      commutes' := fun r ↦ ScalarQRegularFun.ext (funext fun q ↦ by
        have h := congrFun
          ((scalarStemQuatFuncCalcAlgHom (isConjSymmetric_spectralSupport Ω)).commutes r)
          ⟨q.1, mem_spectralHull_spectralSupport hsat q.2⟩
        simp only [scalarStemQuatFuncCalcAlgHom_apply] at h ⊢
        have hcomm :
            (algebraMap ℝ (HolomorphicScalarStemFunction
              (IsOpen.isOpen_spectralSupport hΩ_open hsat)
              (isConjSymmetric_spectralSupport Ω)) r).toScalarStemFunction =
            algebraMap ℝ (ScalarStemFunction (isConjSymmetric_spectralSupport Ω)) r := rfl
        rw [hcomm]
        exact h) }
  AlgEquiv.ofBijective toAlg
    ⟨fun f g hfg ↦ by
      have hstem : f.toScalarStemFunction = g.toScalarStemFunction := by
        refine scalarStemQuatFuncCalcAlgHom_injective (isConjSymmetric_spectralSupport Ω) ?_
        funext ⟨q, hq⟩
        have hqΩ : q ∈ Ω := by rwa [hsat.spectralHull_spectralSupport] at hq
        exact congrFun (congrArg ScalarQRegularFun.toFun hfg) ⟨q, hqΩ⟩
      exact HolomorphicScalarStemFunction.toScalarStemFunction_injective hstem,
    fun φ ↦ by
      obtain ⟨f, hf⟩ := φ.mem_range'
      exact ⟨f, ScalarQRegularFun.ext (funext fun q ↦ (hf q).symm)⟩⟩

/-- **Theorem 5 (`\label{H_afc}`, right module compatibility)**:
$(F \cdot f)_{\mathbb{H}} = F_{\mathbb{H}} \cdot f_{\mathbb{H}}$ under `qRegularIso` and
`scalarQRegularAlgEquiv`. -/
theorem qRegularIso_mulRight {Ω : Set ℍ} (hΩ_open : IsOpen Ω) (hsat : IsSpectrallySaturated Ω)
    (F : HolomorphicStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω))
    (f : HolomorphicScalarStemFunction (IsOpen.isOpen_spectralSupport hΩ_open hsat)
      (isConjSymmetric_spectralSupport Ω)) :
    qRegularIso hΩ_open hsat (f.mulRight F) =
      (scalarQRegularAlgEquiv hΩ_open hsat f).mulRight (qRegularIso hΩ_open hsat F) := by
  refine QRegularFun.ext (funext fun q ↦ ?_)
  dsimp only [qRegularIso, scalarQRegularAlgEquiv, LinearEquiv.ofBijective_apply,
    AlgEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.coe_mk,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ScalarQRegularFun.mulRight]
  exact stemQuatFuncCalc_mul_scalar F.toStemFunction f.toScalarStemFunction
    (mem_spectralHull_spectralSupport hsat q.2)

/-- Single monomial evaluation $(a \zeta^n)_{\mathbb{H}}(q) = a q^n \in \mathbb{H}$ for $a \in
\mathbb{H}$ (`Theorem 5`, `\label{H_afc}`). -/
theorem quatFuncCalc_monomial (a : ℍ) (n : ℕ) (q : ℍ) :
    quatFuncCalc (fun c : ℂ ↦ c ^ n • ComplexQuaternion.ofQuat a) q =
      ComplexQuaternion.ofQuat (a * q ^ n) := by
  rw [quatFuncCalc_def, smul_mul_assoc, smul_mul_assoc,
    ← mul_smul_comm (quatEigenvalPlus q ^ n) (ComplexQuaternion.ofQuat a),
    ← mul_smul_comm (quatEigenvalMinus q ^ n) (ComplexQuaternion.ofQuat a),
    quatEigenvalPlus_pow_smul_spectralIdemPlus, quatEigenvalMinus_pow_smul_spectralIdemMinus,
    ← mul_assoc, ← mul_assoc, ← mul_add, spectralIdemPlus_add_spectralIdemMinus, mul_one,
    ofQuat_mul]

/-- **Theorem 5 (`\label{H_afc}`, polynomial evaluation)**: for every quaternionic polynomial
$P(\zeta) = \sum_{n=0}^m a_n \zeta^n$ with $a_n \in \mathbb{H}$ ($n = 0, \dots, m$) and every
$q \in \mathbb{H}$,
$$P_{\mathbb{H}}(q) = \sum_{n=0}^m a_n q^n \in \mathbb{H}.$$ -/
theorem quatFuncCalc_polynomial (m : ℕ) (a : ℕ → ℍ) (q : ℍ) :
    quatFuncCalc
        (fun c : ℂ ↦ ∑ n ∈ Finset.range (m + 1), c ^ n • ComplexQuaternion.ofQuat (a n)) q =
      ComplexQuaternion.ofQuat (∑ n ∈ Finset.range (m + 1), a n * q ^ n) := by
  induction m with
  | zero =>
    simp [quatFuncCalc_def, ← mul_add, spectralIdemPlus_add_spectralIdemMinus]
  | succ m ih =>
    have hsplit :
        quatFuncCalc (fun c : ℂ ↦
          (∑ x ∈ Finset.range (m + 1), c ^ x • ComplexQuaternion.ofQuat (a x)) +
            c ^ (m + 1) • ComplexQuaternion.ofQuat (a (m + 1))) q =
        quatFuncCalc
            (fun c : ℂ ↦ ∑ n ∈ Finset.range (m + 1), c ^ n • ComplexQuaternion.ofQuat (a n)) q +
          quatFuncCalc (fun c : ℂ ↦ c ^ (m + 1) • ComplexQuaternion.ofQuat (a (m + 1))) q := by
      simp only [quatFuncCalc_def, add_mul]
      abel
    have hfun :
        (fun c : ℂ ↦ ∑ n ∈ Finset.range (m + 2), c ^ n • ComplexQuaternion.ofQuat (a n)) =
        fun c : ℂ ↦
          (∑ x ∈ Finset.range (m + 1), c ^ x • ComplexQuaternion.ofQuat (a x)) +
            c ^ (m + 1) • ComplexQuaternion.ofQuat (a (m + 1)) := by
      funext c
      exact Finset.sum_range_succ _ (m + 1)
    rw [hfun, hsplit, Finset.sum_range_succ, ih, quatFuncCalc_monomial, ofQuat_add]

end AnalyticFunctionalCalculus

/-! ### 3. Extended Derivatives (`Remark 8`, `\label{n-deriv}`) & Real-Center Taylor Series
(`Proposition 2`, `\label{series}`) -/

section ExtendedDerivativesAndSeries

/-- Continuous $\mathbb{R}$-linear conjugation map $a \mapsto \bar{a}$ on $\mathbb{M}$. -/
noncomputable def conjMCLE : ComplexQuaternion →L[ℝ] ComplexQuaternion :=
  have : FiniteDimensional ℝ ComplexQuaternion :=
    LinearEquiv.finiteDimensional
      (ComplexQuaternion.toMatrixTwoCLE.toLinearEquiv.restrictScalars ℝ).symm
  let conjLM : ComplexQuaternion →ₗ[ℝ] ComplexQuaternion :=
    { toFun := conjM
      map_add' := map_add conjM
      map_smul' := fun r a ↦ by
        change conjM ((r : ℂ) • a) = (r : ℂ) • conjM a
        rw [conjM_smul, Complex.star_def, Complex.conj_ofReal] }
  conjLM.toContinuousLinearMap

private theorem conjMCLE_apply (a : ComplexQuaternion) : conjMCLE a = conjM a := rfl

/-- **Remark 8 (`\label{n-deriv}`, first derivative)**: if $U \subseteq \mathbb{C}$ is open
and conjugate symmetric and $F : \mathbb{C} \to \mathbb{M}$ is complex differentiable on $U$ with
$F(\bar{\zeta}) = \overline{F(\zeta)}$, then $F'$ also satisfies $F'(\bar{\zeta}) =
\overline{F'(\zeta)}$ on $U$. -/
theorem IsStemFunction.derivOn {U : Set ℂ} (hU_open : IsOpen U) (hU : IsConjSymmetric U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) (hstem : IsStemFunction F U) :
    IsStemFunction (_root_.deriv F) U := by
  intro z hz
  have hstarz : star z ∈ U := (hU z).mp hz
  have hd_z : HasDerivAt F (_root_.deriv F z) z :=
    (hF z hz).differentiableAt (hU_open.mem_nhds hz) |>.hasDerivAt
  have hd_starz : HasDerivAt F (_root_.deriv F (star z)) (star z) :=
    (hF (star z) hstarz).differentiableAt (hU_open.mem_nhds hstarz) |>.hasDerivAt
  have hL_lhs : HasFDerivAt (fun w : ℂ ↦ F (star w))
      (((ContinuousLinearMap.toSpanSingleton ℂ (_root_.deriv F (star z))).restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (hd_starz.hasFDerivAt.restrictScalars ℝ).comp z Complex.conjCLE.hasFDerivAt
  have hL_rhs : HasFDerivAt (fun w : ℂ ↦ conjM (F w))
      (conjMCLE.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (_root_.deriv F z)).restrictScalars ℝ)) z :=
    conjMCLE.hasFDerivAt.comp z (hd_z.hasFDerivAt.restrictScalars ℝ)
  have hev : (fun w : ℂ ↦ conjM (F w)) =ᶠ[𝓝 z] fun w : ℂ ↦ F (star w) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact (hstem w hw).symm
  have huniq := HasFDerivAt.unique hL_lhs (hL_rhs.congr_of_eventuallyEq hev.symm)
  have h1 := DFunLike.congr_fun huniq 1
  simpa [conjMCLE_apply] using h1

private theorem differentiableOn_iteratedDeriv {U : Set ℂ} (hU_open : IsOpen U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) (n : ℕ) :
    DifferentiableOn ℂ (_root_.iteratedDeriv n F) U := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [_root_.iteratedDeriv_succ]
    exact ih.deriv hU_open

/-- **Remark 8 (`\label{n-deriv}`, higher derivatives)**: for any $F \in \mathcal{O}_s(U,
\mathbb{M})$ and any $n \in \mathbb{N}$, the $n$-th complex derivative $F^{(n)}$ belongs to
$\mathcal{O}_s(U, \mathbb{M})$. -/
theorem IsStemFunction.iteratedDerivOn {U : Set ℂ} (hU_open : IsOpen U) (hU : IsConjSymmetric U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) (hstem : IsStemFunction F U)
    (n : ℕ) :
    IsStemFunction (_root_.iteratedDeriv n F) U := by
  induction n with
  | zero => simpa using hstem
  | succ n ih =>
    rw [_root_.iteratedDeriv_succ]
    exact ih.derivOn hU_open hU (differentiableOn_iteratedDeriv hU_open hF n)

/-- **Remark 8 (`\label{n-deriv}`, equation `\eqref{Cauchy_vect_deriv}`)**: extended $n$-th
derivative $F^{(n)}_{\mathbb{H}}(q) = \frac{1}{2\pi i} \int_\Gamma F^{(n)}(\zeta)(\zeta - q)^{-1}
\, d\zeta$ on $U_{\mathbb{H}}$. -/
noncomputable def extendedDeriv {U : Set ℂ} (hU_open : IsOpen U)
    (F : ℂ → ComplexQuaternion) (n : ℕ) (q : ℍ) : ComplexQuaternion :=
  cauchyTransform hU_open (_root_.iteratedDeriv n F) q

theorem extendedDeriv_eq_quatFuncCalc {U : Set ℂ} (hU_open : IsOpen U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) (n : ℕ)
    {q : ℍ} (hq : q ∈ spectralHull U) :
    extendedDeriv hU_open F n q = quatFuncCalc (_root_.iteratedDeriv n F) q :=
  cauchyTransform_eq_quatFuncCalc hU_open (differentiableOn_iteratedDeriv hU_open hF n) hq

theorem extendedDeriv_mem_range_ofQuat {U : Set ℂ} (hU_open : IsOpen U) (hU : IsConjSymmetric U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) (hstem : IsStemFunction F U)
    (n : ℕ) {q : ℍ} (hq : q ∈ spectralHull U) :
    extendedDeriv hU_open F n q ∈ Set.range ComplexQuaternion.ofQuat := by
  rw [extendedDeriv_eq_quatFuncCalc hU_open hF n hq]
  exact (quatFuncCalc_range_subset_ofQuat_iff hU (_root_.iteratedDeriv n F)).mpr
    (hstem.iteratedDerivOn hU_open hU hF n) q hq

/-- **Remark 8 (`\label{n-deriv}`, first derivative on a disk)**: for any $F$ analytic on
$U \supseteq B_{\mathbb{C}}(0, r)$ and $\|q\| < r$,
$F'_{\mathbb{H}}(q) = \sum_{n=0}^{\infty} \frac{F^{(n+1)}(0)}{n!} \, q^n$. -/
theorem hasSum_extendedDeriv_one_taylorSeries_zero {U : Set ℂ} (hU_open : IsOpen U)
    {r : ℝ} (hrU : Metric.ball (0 : ℂ) r ⊆ U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U)
    {q : ℍ} (hq : ‖q‖ < r) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • _root_.iteratedDeriv (n + 1) F 0) *
      ComplexQuaternion.ofQuat (q ^ n)) (extendedDeriv hU_open F 1 q) := by
  have h1 : extendedDeriv hU_open F 1 q =
      cauchyTransform hU_open (_root_.iteratedDeriv 1 F) q := rfl
  have h2 : _root_.iteratedDeriv 1 F = _root_.deriv F := _root_.iteratedDeriv_one
  have h3 : DifferentiableOn ℂ (_root_.deriv F) U := hF.deriv hU_open
  rw [h1, h2]
  convert hasSum_cauchyTransform_taylorSeries_zero hU_open hrU h3 hq using 3 with n
  rw [_root_.iteratedDeriv_succ']

/-- Characterization of $\sigma(q) \subseteq B_{\mathbb{C}}(s_0, r)$ for $s_0 \in \mathbb{R}$:
$\sigma(q) \subseteq B_{\mathbb{C}}(s_0, r) \iff \|q - s_0\| < r$ (`Proposition 2`,
`\label{series}`). -/
theorem quatSpectrum_subset_ball_coe_real_iff (s₀ r : ℝ) (q : ℍ) :
    quatSpectrum q ⊆ Metric.ball (s₀ : ℂ) r ↔ ‖q - (s₀ : ℍ)‖ < r := by
  have hnorm_plus : ‖quatEigenvalPlus q - (s₀ : ℂ)‖ = ‖q - (s₀ : ℍ)‖ := by
    have hsq : ‖quatEigenvalPlus q - (s₀ : ℂ)‖ ^ 2 = ‖q - (s₀ : ℍ)‖ ^ 2 := by
      have hre : (quatEigenvalPlus q - (s₀ : ℂ)).re = (q - (s₀ : ℍ)).re := by
        simp [quatEigenvalPlus_def]
      have him : (quatEigenvalPlus q - (s₀ : ℂ)).im = ‖(q - (s₀ : ℍ)).im‖ := by
        have him_eq : (q - (s₀ : ℍ)).im = q.im := by ext <;> simp
        simp [quatEigenvalPlus_def, him_eq]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.im]
      norm_num
      ring
    nlinarith [norm_nonneg (quatEigenvalPlus q - (s₀ : ℂ)), norm_nonneg (q - (s₀ : ℍ))]
  have hnorm_minus : ‖quatEigenvalMinus q - (s₀ : ℂ)‖ = ‖q - (s₀ : ℍ)‖ := by
    have hstar : star (quatEigenvalPlus q - (s₀ : ℂ)) = quatEigenvalMinus q - (s₀ : ℂ) := by
      simp [star_quatEigenvalPlus]
    rw [← hstar, norm_star, hnorm_plus]
  simp only [Set.subset_def, Metric.mem_ball, dist_eq_norm]
  constructor
  · intro hsub
    rw [← hnorm_plus]
    exact hsub (quatEigenvalPlus q) (quatEigenvalPlus_mem_quatSpectrum q)
  · intro hq c hc
    rcases mem_quatSpectrum_iff.mp hc with rfl | rfl
    · rwa [hnorm_plus]
    · rwa [hnorm_minus]

private theorem imagUnit_sub_coe_real (s₀ : ℝ) (q : ℍ) :
    imagUnit (q - (s₀ : ℍ)) = imagUnit q := by
  have him : (q - (s₀ : ℍ)).im = q.im := by ext <;> simp
  by_cases hq : q.im = 0
  · have hq' : (q - (s₀ : ℍ)).im = 0 := him.trans hq
    rw [imagUnit_of_im_eq_zero hq', imagUnit_of_im_eq_zero hq]
  · have hq' : (q - (s₀ : ℍ)).im ≠ 0 := by rwa [him]
    rw [imagUnit_of_im_ne_zero hq', imagUnit_of_im_ne_zero hq, him]

/-- Auxiliary binomial power-idempotent identity around $s_0 \in \mathbb{R}$:
$(s_\pm(q) - s_0)^n \bullet \iota_\pm(\mathfrak{s}_{\tilde{q}}) =
(q - s_0)^n \cdot \iota_\pm(\mathfrak{s}_{\tilde{q}})$. -/
theorem quatEigenvalPlus_sub_pow_smul_spectralIdemPlus (s₀ : ℝ) (q : ℍ) (n : ℕ) :
    ((quatEigenvalPlus q - (s₀ : ℂ)) ^ n) • spectralIdemPlus (imagUnit q) =
      ComplexQuaternion.ofQuat ((q - (s₀ : ℍ)) ^ n) * spectralIdemPlus (imagUnit q) := by
  have hp : quatEigenvalPlus (q - (s₀ : ℍ)) = quatEigenvalPlus q - (s₀ : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalPlus_def]
  rw [← hp, ← imagUnit_sub_coe_real s₀ q]
  exact quatEigenvalPlus_pow_smul_spectralIdemPlus (q - (s₀ : ℍ)) n

theorem quatEigenvalMinus_sub_pow_smul_spectralIdemMinus (s₀ : ℝ) (q : ℍ) (n : ℕ) :
    ((quatEigenvalMinus q - (s₀ : ℂ)) ^ n) • spectralIdemMinus (imagUnit q) =
      ComplexQuaternion.ofQuat ((q - (s₀ : ℍ)) ^ n) * spectralIdemMinus (imagUnit q) := by
  have hm : quatEigenvalMinus (q - (s₀ : ℍ)) = quatEigenvalMinus q - (s₀ : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [quatEigenvalMinus_def]
  rw [← hm, ← imagUnit_sub_coe_real s₀ q]
  exact quatEigenvalMinus_pow_smul_spectralIdemMinus (q - (s₀ : ℍ)) n

/-- For a stem function $F \in \mathcal{O}_s(U, \mathbb{M})$ and a real point $s_0 \in \mathbb{R}
\cap U$, all derivatives $F^{(n)}(s_0)$ lie in $\mathbb{H}$ (`Proposition 2`, `\label{series}`). -/
theorem iteratedDeriv_coe_real_mem_range_ofQuat {U : Set ℂ} (hU_open : IsOpen U)
    (hU : IsConjSymmetric U) {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U)
    (hstem : IsStemFunction F U) {s₀ : ℝ} (hs₀ : (s₀ : ℂ) ∈ U) (n : ℕ) :
    _root_.iteratedDeriv n F (s₀ : ℂ) ∈ Set.range ComplexQuaternion.ofQuat := by
  have hstem_n := hstem.iteratedDerivOn hU_open hU hF n (s₀ : ℂ) hs₀
  have hstar : star (s₀ : ℂ) = (s₀ : ℂ) := by simp
  rw [hstar] at hstem_n
  exact (conjM_eq_self_iff _).mp hstem_n.symm

/-- **Proposition 2 (`\label{series}`)**: let $U \subseteq \mathbb{C}$ be open and conjugate
symmetric, let $F \in \mathcal{O}_s(U, \mathbb{M})$, let $s_0 \in \mathbb{R} \cap U$, and let
$r > 0$ be such that $D_0 = B_{\mathbb{C}}(s_0, r) \subseteq U$. Then for every $q \in \mathbb{H}$
with $\sigma(q) \subseteq D_0$ (equivalently $\|q - s_0\| < r$),
$$F_{\mathbb{H}}(q) = \sum_{n=0}^{\infty} \frac{F^{(n)}(s_0)}{n!} (q - s_0)^n.$$ -/
theorem hasSum_quatFuncCalc_taylorSeries_real {U : Set ℂ}
    {s₀ r : ℝ} (hrU : Metric.ball (s₀ : ℂ) r ⊆ U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U)
    {q : ℍ} (hq : quatSpectrum q ⊆ Metric.ball (s₀ : ℂ) r) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • _root_.iteratedDeriv n F (s₀ : ℂ)) *
      ComplexQuaternion.ofQuat ((q - (s₀ : ℍ)) ^ n)) (quatFuncCalc F q) := by
  have hp_ball : quatEigenvalPlus q ∈ Metric.ball (s₀ : ℂ) r :=
    hq (quatEigenvalPlus_mem_quatSpectrum q)
  have hm_ball : quatEigenvalMinus q ∈ Metric.ball (s₀ : ℂ) r :=
    hq (quatEigenvalMinus_mem_quatSpectrum q)
  have hF_ball : DifferentiableOn ℂ F (Metric.ball (s₀ : ℂ) r) := hF.mono hrU
  have hsum_plus := Complex.hasSum_taylorSeries_on_ball hF_ball hp_ball
  have hsum_minus := Complex.hasSum_taylorSeries_on_ball hF_ball hm_ball
  set ip := spectralIdemPlus (imagUnit q)
  set im := spectralIdemMinus (imagUnit q)
  have hmul_plus : HasSum
      (fun n : ℕ ↦
        ((n.factorial : ℂ)⁻¹ • ((quatEigenvalPlus q - (s₀ : ℂ)) ^ n •
          _root_.iteratedDeriv n F (s₀ : ℂ))) * ip)
      (F (quatEigenvalPlus q) * ip) :=
    ((ContinuousLinearMap.mul ℂ ComplexQuaternion).flip ip).hasSum hsum_plus
  have hmul_minus : HasSum
      (fun n : ℕ ↦
        ((n.factorial : ℂ)⁻¹ • ((quatEigenvalMinus q - (s₀ : ℂ)) ^ n •
          _root_.iteratedDeriv n F (s₀ : ℂ))) * im)
      (F (quatEigenvalMinus q) * im) :=
    ((ContinuousLinearMap.mul ℂ ComplexQuaternion).flip im).hasSum hsum_minus
  rw [quatFuncCalc_def]
  have hsum_tot := hmul_plus.add hmul_minus
  convert hsum_tot using 2 with n
  have hp_term :
      ((n.factorial : ℂ)⁻¹ • ((quatEigenvalPlus q - (s₀ : ℂ)) ^ n •
        _root_.iteratedDeriv n F (s₀ : ℂ))) * ip =
        ((n.factorial : ℂ)⁻¹ • _root_.iteratedDeriv n F (s₀ : ℂ)) *
          (ComplexQuaternion.ofQuat ((q - (s₀ : ℍ)) ^ n) * ip) := by
    rw [smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm,
      quatEigenvalPlus_sub_pow_smul_spectralIdemPlus, ← smul_mul_assoc]
  have hm_term :
      ((n.factorial : ℂ)⁻¹ • ((quatEigenvalMinus q - (s₀ : ℂ)) ^ n •
        _root_.iteratedDeriv n F (s₀ : ℂ))) * im =
        ((n.factorial : ℂ)⁻¹ • _root_.iteratedDeriv n F (s₀ : ℂ)) *
          (ComplexQuaternion.ofQuat ((q - (s₀ : ℍ)) ^ n) * im) := by
    rw [smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm,
      quatEigenvalMinus_sub_pow_smul_spectralIdemMinus, ← smul_mul_assoc]
  rw [hp_term, hm_term, ← mul_add, ← mul_add, spectralIdemPlus_add_spectralIdemMinus, mul_one]

end ExtendedDerivativesAndSeries

end Papers.arxiv_1905_13051
