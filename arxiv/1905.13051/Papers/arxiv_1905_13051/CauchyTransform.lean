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

public import Papers.arxiv_1905_13051.GeneralCalculus
public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Contour.Cycle.Grid

/-!
# The Quaternionic Cauchy Transform (Section 5)

This module formalizes Section 5 of Florian-Horia Vasilescu,
*Quaternionic Regularity via Analytic Functional Calculus* (`arXiv:1905.13051v1`):

1. **Holomorphic stem function algebras $\mathcal{O}_s(U, \mathbb{M})$ and $\mathcal{O}_s(U)$**:
   Real vector space $\mathcal{O}_s(U, \mathbb{M})$ (`HolomorphicStemFunction`) and commutative
   $\mathbb{R}$-algebra $\mathcal{O}_s(U)$ (`HolomorphicScalarStemFunction`) of analytic stem
   functions on an open conjugate-symmetric set $U \subseteq \mathbb{C}$.
2. **Quaternionic Cauchy transform (`Definition 5`, `\label{vect_fc}`,
   equation `\eqref{Cauchy_vect}`)**:
   $$C[F](q) = \frac{1}{2\pi i} \int_\Gamma F(\zeta)(\zeta - q)^{-1} \, d\zeta,
   \qquad q \in U_{\mathbb{H}},$$
   defined via contour cycles $\Gamma$ in $U \setminus \sigma(q)$ that are null-homologous in $U$
   and wind once around $\sigma(q)$, proof of cycle independence, and identification
   $C[F](q) = F_{\mathbb{H}}(q)$ (`Remark 7`, `\label{bi_not}`).
3. **$\mathbb{H}$-valued characterization (`Theorem 4`, `\label{vect_afc}`)**:
   For $U \subseteq \mathbb{C}$ open and conjugate symmetric and $F \in \mathcal{O}(U, \mathbb{M})$,
   $C[F](q) \in \mathbb{H}$ for all $q \in U_{\mathbb{H}}$ if and only if
   $F \in \mathcal{O}_s(U, \mathbb{M})$ (and analogously for scalar $f \in \mathcal{O}(U)$).
4. **Right slice regularity and Taylor series (`Proposition 1`, `\label{right_reg}`;
   `Remark 6(2)`)**:
   Every Cauchy transform $C[F]$ ($F \in \mathcal{O}(U, \mathbb{M})$) is right slice regular on
   $U_{\mathbb{H}}$, and admits the convergent power series expansion
   $C[F](q) = \sum_{n \ge 0} \frac{F^{(n)}(0)}{n!} q^n$ on any ball $\|q\| < r$ with
   $\mathbb{D}_r \subseteq U$.
-/

@[expose] public section

open Filter Set Topology Complex
open scoped Quaternion Real

namespace Papers.arxiv_1905_13051

open ComplexQuaternion

/-! ### 1. Holomorphic Stem Function Spaces $\mathcal{O}_s(U, \mathbb{M})$ and $\mathcal{O}_s(U)$ -/

section HolomorphicStemSpaces

/-- The real vector space $\mathcal{O}_s(U, \mathbb{M})$ of $\mathbb{M}$-valued analytic stem
functions on an open conjugate-symmetric set $U \subseteq \mathbb{C}$ (`Section 5`). -/
@[ext]
structure HolomorphicStemFunction {U : Set ℂ} (hU_open : IsOpen U) (hU : IsConjSymmetric U) where
  /-- Underlying $\mathbb{M}$-valued function on $U$. -/
  toFun : U → ComplexQuaternion
  /-- Conjugate-symmetry condition $F(\bar{\zeta}) = \overline{F(\zeta)}$ for $\zeta \in U$. -/
  isStem' : ∀ z : U, toFun ⟨star z.1, (hU z.1).mp z.2⟩ = conjM (toFun z)
  /-- Complex analyticity on $U$, witnessed by an analytic extension on $U$. -/
  holo' : ∃ g : ℂ → ComplexQuaternion, DifferentiableOn ℂ g U ∧ ∀ z : U, g z.1 = toFun z

instance {U : Set ℂ} (hU_open : IsOpen U) (hU : IsConjSymmetric U) :
    CoeFun (HolomorphicStemFunction hU_open hU) (fun _ ↦ U → ComplexQuaternion) :=
  ⟨HolomorphicStemFunction.toFun⟩

namespace HolomorphicStemFunction

variable {U : Set ℂ} {hU_open : IsOpen U} {hU : IsConjSymmetric U}

/-- Underlying stem function in $\mathcal{S}(U, \mathbb{M})$. -/
def toStemFunction (F : HolomorphicStemFunction hU_open hU) : StemFunction hU where
  toFun := F.toFun
  isStem' := F.isStem'

theorem toStemFunction_injective :
    Function.Injective (toStemFunction (hU_open := hU_open) (hU := hU)) := by
  intro F G h
  exact HolomorphicStemFunction.ext (congrArg StemFunction.toFun h)

/-- Choice of complex-differentiable ambient function extending $F$ on $U$. -/
noncomputable def ambientFun (F : HolomorphicStemFunction hU_open hU) : ℂ → ComplexQuaternion :=
  Classical.choose F.holo'

theorem differentiableOn_ambientFun (F : HolomorphicStemFunction hU_open hU) :
    DifferentiableOn ℂ F.ambientFun U :=
  (Classical.choose_spec F.holo').1

theorem ambientFun_apply (F : HolomorphicStemFunction hU_open hU) (z : U) :
    F.ambientFun z.1 = F.toFun z :=
  (Classical.choose_spec F.holo').2 z

instance : Zero (HolomorphicStemFunction hU_open hU) where
  zero :=
    { toFun := 0
      isStem' := fun _ ↦ by simp
      holo' := ⟨0, differentiableOn_const 0, fun _ ↦ rfl⟩ }

instance : Add (HolomorphicStemFunction hU_open hU) where
  add F G :=
    { toFun := F.toFun + G.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.add_apply]
        rw [F.isStem' z, G.isStem' z, map_add]
      holo' :=
        ⟨F.ambientFun + G.ambientFun,
          F.differentiableOn_ambientFun.add G.differentiableOn_ambientFun,
          fun z ↦ by simp [F.ambientFun_apply z, G.ambientFun_apply z]⟩ }

instance : Neg (HolomorphicStemFunction hU_open hU) where
  neg F :=
    { toFun := -F.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.neg_apply]
        rw [F.isStem' z, map_neg]
      holo' :=
        ⟨-F.ambientFun, F.differentiableOn_ambientFun.neg,
          fun z ↦ by simp [F.ambientFun_apply z]⟩ }

instance : Sub (HolomorphicStemFunction hU_open hU) where
  sub F G :=
    { toFun := F.toFun - G.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.sub_apply]
        rw [F.isStem' z, G.isStem' z, map_sub]
      holo' :=
        ⟨F.ambientFun - G.ambientFun,
          F.differentiableOn_ambientFun.sub G.differentiableOn_ambientFun,
          fun z ↦ by simp [F.ambientFun_apply z, G.ambientFun_apply z]⟩ }

instance : SMul ℝ (HolomorphicStemFunction hU_open hU) where
  smul r F :=
    { toFun := r • F.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.smul_apply]
        rw [F.isStem' z]
        apply ComplexQuaternion.ext <;> simp
      holo' :=
        ⟨fun w ↦ (r : ℂ) • F.ambientFun w,
          (differentiableOn_const (r : ℂ)).smul F.differentiableOn_ambientFun,
          fun z ↦ by
            dsimp only [Pi.smul_apply]
            rw [F.ambientFun_apply z]
            have h1 : (r • (1 : ℂ)) = (r : ℂ) := by rw [Complex.real_smul, mul_one]
            rw [← h1, smul_assoc, one_smul]⟩ }

noncomputable instance : AddCommGroup (HolomorphicStemFunction hU_open hU) where
  add_assoc F G H := HolomorphicStemFunction.ext (add_assoc F.toFun G.toFun H.toFun)
  zero_add F := HolomorphicStemFunction.ext (zero_add F.toFun)
  add_zero F := HolomorphicStemFunction.ext (add_zero F.toFun)
  neg_add_cancel F := HolomorphicStemFunction.ext (neg_add_cancel F.toFun)
  add_comm F G := HolomorphicStemFunction.ext (add_comm F.toFun G.toFun)
  sub_eq_add_neg F G := HolomorphicStemFunction.ext (sub_eq_add_neg F.toFun G.toFun)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module ℝ (HolomorphicStemFunction hU_open hU) :=
  Function.Injective.module ℝ
    { toFun := HolomorphicStemFunction.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ HolomorphicStemFunction.ext h)
    (fun r F ↦ funext fun z ↦ by
      change r • F.toFun z = (r : ℂ) • F.toFun z
      have h1 : (r • (1 : ℂ)) = (r : ℂ) := by rw [Complex.real_smul, mul_one]
      rw [← h1, smul_assoc, one_smul])

end HolomorphicStemFunction

/-- The commutative real algebra $\mathcal{O}_s(U)$ of $\mathbb{C}$-valued analytic stem
functions on an open conjugate-symmetric set $U \subseteq \mathbb{C}$ (`Section 5`). -/
@[ext]
structure HolomorphicScalarStemFunction {U : Set ℂ} (hU_open : IsOpen U)
    (hU : IsConjSymmetric U) where
  /-- Underlying $\mathbb{C}$-valued function on $U$. -/
  toFun : U → ℂ
  /-- Conjugate-symmetry condition $f(\bar{\zeta}) = \overline{f(\zeta)}$ for $\zeta \in U$. -/
  isStem' : ∀ z : U, toFun ⟨star z.1, (hU z.1).mp z.2⟩ = star (toFun z)
  /-- Complex analyticity on $U$, witnessed by an analytic extension on $U$. -/
  holo' : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z : U, g z.1 = toFun z

instance {U : Set ℂ} (hU_open : IsOpen U) (hU : IsConjSymmetric U) :
    CoeFun (HolomorphicScalarStemFunction hU_open hU) (fun _ ↦ U → ℂ) :=
  ⟨HolomorphicScalarStemFunction.toFun⟩

namespace HolomorphicScalarStemFunction

variable {U : Set ℂ} {hU_open : IsOpen U} {hU : IsConjSymmetric U}

/-- Underlying scalar stem function in $\mathcal{S}(U)$. -/
def toScalarStemFunction (f : HolomorphicScalarStemFunction hU_open hU) :
    ScalarStemFunction hU where
  toFun := f.toFun
  isStem' := f.isStem'

theorem toScalarStemFunction_injective :
    Function.Injective (toScalarStemFunction (hU_open := hU_open) (hU := hU)) := by
  intro f g h
  exact HolomorphicScalarStemFunction.ext (congrArg ScalarStemFunction.toFun h)

/-- Choice of complex-differentiable ambient function extending $f$ on $U$. -/
noncomputable def ambientFun (f : HolomorphicScalarStemFunction hU_open hU) : ℂ → ℂ :=
  Classical.choose f.holo'

theorem differentiableOn_ambientFun (f : HolomorphicScalarStemFunction hU_open hU) :
    DifferentiableOn ℂ f.ambientFun U :=
  (Classical.choose_spec f.holo').1

theorem ambientFun_apply (f : HolomorphicScalarStemFunction hU_open hU) (z : U) :
    f.ambientFun z.1 = f.toFun z :=
  (Classical.choose_spec f.holo').2 z

instance : Zero (HolomorphicScalarStemFunction hU_open hU) where
  zero :=
    { toFun := 0
      isStem' := fun _ ↦ by simp
      holo' := ⟨0, differentiableOn_const 0, fun _ ↦ rfl⟩ }

instance : One (HolomorphicScalarStemFunction hU_open hU) where
  one :=
    { toFun := 1
      isStem' := fun _ ↦ by simp
      holo' := ⟨1, differentiableOn_const 1, fun _ ↦ rfl⟩ }

instance : Add (HolomorphicScalarStemFunction hU_open hU) where
  add f g :=
    { toFun := f.toFun + g.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.add_apply]
        rw [f.isStem' z, g.isStem' z, star_add]
      holo' :=
        ⟨f.ambientFun + g.ambientFun,
          f.differentiableOn_ambientFun.add g.differentiableOn_ambientFun,
          fun z ↦ by simp [f.ambientFun_apply z, g.ambientFun_apply z]⟩ }

instance : Neg (HolomorphicScalarStemFunction hU_open hU) where
  neg f :=
    { toFun := -f.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.neg_apply]
        rw [f.isStem' z, star_neg]
      holo' :=
        ⟨-f.ambientFun, f.differentiableOn_ambientFun.neg,
          fun z ↦ by simp [f.ambientFun_apply z]⟩ }

instance : Sub (HolomorphicScalarStemFunction hU_open hU) where
  sub f g :=
    { toFun := f.toFun - g.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.sub_apply]
        rw [f.isStem' z, g.isStem' z, star_sub]
      holo' :=
        ⟨f.ambientFun - g.ambientFun,
          f.differentiableOn_ambientFun.sub g.differentiableOn_ambientFun,
          fun z ↦ by simp [f.ambientFun_apply z, g.ambientFun_apply z]⟩ }

instance : Mul (HolomorphicScalarStemFunction hU_open hU) where
  mul f g :=
    { toFun := f.toFun * g.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.mul_apply]
        rw [f.isStem' z, g.isStem' z, star_mul, mul_comm]
      holo' :=
        ⟨f.ambientFun * g.ambientFun,
          f.differentiableOn_ambientFun.mul g.differentiableOn_ambientFun,
          fun z ↦ by simp [f.ambientFun_apply z, g.ambientFun_apply z]⟩ }

instance : Pow (HolomorphicScalarStemFunction hU_open hU) ℕ where
  pow f n :=
    { toFun := f.toFun ^ n
      isStem' := fun z ↦ by
        dsimp only [Pi.pow_apply]
        rw [f.isStem' z, star_pow]
      holo' :=
        ⟨f.ambientFun ^ n, f.differentiableOn_ambientFun.pow n,
          fun z ↦ by simp [f.ambientFun_apply z]⟩ }

noncomputable instance : SMul ℝ (HolomorphicScalarStemFunction hU_open hU) where
  smul r f :=
    { toFun := r • f.toFun
      isStem' := fun z ↦ by
        dsimp only [Pi.smul_apply]
        rw [f.isStem' z, star_smul]
        simp
      holo' :=
        ⟨fun w ↦ (r : ℂ) * f.ambientFun w,
          (differentiableOn_const (r : ℂ)).mul f.differentiableOn_ambientFun,
          fun z ↦ by
            dsimp only [Pi.smul_apply]
            rw [f.ambientFun_apply z, Complex.real_smul]⟩ }

instance : NatCast (HolomorphicScalarStemFunction hU_open hU) where
  natCast n :=
    { toFun := (n : U → ℂ)
      isStem' := fun _ ↦ by simp
      holo' := ⟨fun _ ↦ (n : ℂ), differentiableOn_const _, fun _ ↦ rfl⟩ }

instance : IntCast (HolomorphicScalarStemFunction hU_open hU) where
  intCast n :=
    { toFun := (n : U → ℂ)
      isStem' := fun _ ↦ by simp
      holo' := ⟨fun _ ↦ (n : ℂ), differentiableOn_const _, fun _ ↦ rfl⟩ }

noncomputable instance : CommRing (HolomorphicScalarStemFunction hU_open hU) where
  add_assoc f g h := HolomorphicScalarStemFunction.ext (add_assoc f.toFun g.toFun h.toFun)
  zero_add f := HolomorphicScalarStemFunction.ext (zero_add f.toFun)
  add_zero f := HolomorphicScalarStemFunction.ext (add_zero f.toFun)
  neg_add_cancel f := HolomorphicScalarStemFunction.ext (neg_add_cancel f.toFun)
  add_comm f g := HolomorphicScalarStemFunction.ext (add_comm f.toFun g.toFun)
  sub_eq_add_neg f g := HolomorphicScalarStemFunction.ext (sub_eq_add_neg f.toFun g.toFun)
  mul_assoc f g h := HolomorphicScalarStemFunction.ext (mul_assoc f.toFun g.toFun h.toFun)
  one_mul f := HolomorphicScalarStemFunction.ext (one_mul f.toFun)
  mul_one f := HolomorphicScalarStemFunction.ext (mul_one f.toFun)
  left_distrib f g h := HolomorphicScalarStemFunction.ext (left_distrib f.toFun g.toFun h.toFun)
  right_distrib f g h := HolomorphicScalarStemFunction.ext (right_distrib f.toFun g.toFun h.toFun)
  zero_mul f := HolomorphicScalarStemFunction.ext (zero_mul f.toFun)
  mul_zero f := HolomorphicScalarStemFunction.ext (mul_zero f.toFun)
  mul_comm f g := HolomorphicScalarStemFunction.ext (mul_comm f.toFun g.toFun)
  npow n f := f ^ n
  npow_zero f := HolomorphicScalarStemFunction.ext (pow_zero f.toFun)
  npow_succ n f := HolomorphicScalarStemFunction.ext (pow_succ f.toFun n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := HolomorphicScalarStemFunction.ext (Nat.cast_zero)
  natCast_succ n := HolomorphicScalarStemFunction.ext (Nat.cast_succ n)
  intCast_ofNat n := HolomorphicScalarStemFunction.ext (Int.cast_natCast n)
  intCast_negSucc n := HolomorphicScalarStemFunction.ext (Int.cast_negSucc n)

noncomputable instance : Algebra ℝ (HolomorphicScalarStemFunction hU_open hU) where
  algebraMap :=
    { toFun := fun r ↦
        { toFun := fun _ ↦ (r : ℂ)
          isStem' := fun _ ↦ by simp
          holo' := ⟨fun _ ↦ (r : ℂ), differentiableOn_const _, fun _ ↦ rfl⟩ }
      map_one' := HolomorphicScalarStemFunction.ext (funext fun _ ↦ Complex.ofReal_one)
      map_mul' := fun r s ↦
        HolomorphicScalarStemFunction.ext (funext fun _ ↦ Complex.ofReal_mul r s)
      map_zero' := HolomorphicScalarStemFunction.ext (funext fun _ ↦ Complex.ofReal_zero)
      map_add' := fun r s ↦
        HolomorphicScalarStemFunction.ext (funext fun _ ↦ Complex.ofReal_add r s) }
  commutes' _ _ := HolomorphicScalarStemFunction.ext (funext fun _ ↦ mul_comm _ _)
  smul_def' r f := HolomorphicScalarStemFunction.ext (funext fun z ↦ by
    change r • f.toFun z = (r : ℂ) * f.toFun z
    exact Complex.real_smul)

/-- Embedding of $\mathcal{O}_s(U)$ into $\mathcal{O}_s(U, \mathbb{M})$. -/
noncomputable def toHolomorphicStemFunction
    (f : HolomorphicScalarStemFunction hU_open hU) : HolomorphicStemFunction hU_open hU where
  toFun z := algebraMap ℂ ComplexQuaternion (f.toFun z)
  isStem' z := by
    rw [f.isStem' z, conjM_algebraMap]
  holo' :=
    ⟨fun w ↦ algebraMap ℂ ComplexQuaternion (f.ambientFun w),
      (Algebra.linearMap ℂ ComplexQuaternion).toContinuousLinearMap.differentiable
        |>.comp_differentiableOn f.differentiableOn_ambientFun,
      fun z ↦ by simp [f.ambientFun_apply z]⟩

/-- Right multiplication of $F \in \mathcal{O}_s(U, \mathbb{M})$ by
$f \in \mathcal{O}_s(U)$. -/
noncomputable def mulRight (F : HolomorphicStemFunction hU_open hU)
    (f : HolomorphicScalarStemFunction hU_open hU) : HolomorphicStemFunction hU_open hU where
  toFun z := F.toFun z * algebraMap ℂ ComplexQuaternion (f.toFun z)
  isStem' z := by
    rw [map_mul, F.isStem' z, f.isStem' z, conjM_algebraMap]
  holo' :=
    ⟨fun w ↦ F.ambientFun w * algebraMap ℂ ComplexQuaternion (f.ambientFun w),
      F.differentiableOn_ambientFun.mul
        ((Algebra.linearMap ℂ ComplexQuaternion).toContinuousLinearMap.differentiable
          |>.comp_differentiableOn f.differentiableOn_ambientFun),
      fun z ↦ by simp [F.ambientFun_apply z, f.ambientFun_apply z]⟩

end HolomorphicScalarStemFunction

end HolomorphicStemSpaces

/-! ### 2. Quaternionic Cauchy Transform (`Definition 5` `\label{vect_fc}`,
`Theorem 4` `\label{vect_afc}`, `Remark 7` `\label{bi_not}`) -/

section CauchyTransform

/-- Contour-cycle quaternionic Cauchy integral
$$C_\Gamma[F](q) = \frac{1}{2\pi i} \int_\Gamma F(\zeta)(\zeta - q)^{-1} \, d\zeta \in \mathbb{M}$$
along a contour cycle $\Gamma$ (`Definition 5`, `\label{vect_fc}`, equation `\eqref{Cauchy_vect}`).
-/
noncomputable def cauchyTransformOnCycle (F : ℂ → ComplexQuaternion)
    (Γ : TauCeti.Contour.Cycle) (q : ℍ) : ComplexQuaternion :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    TauCeti.Contour.Cycle.integral (fun c ↦ F c * quatCauchyKernel c q) Γ

/-- **Definition 5 (`\label{vect_fc}`) — Cycle independence**: for $F$ analytic on an open set
$U \subseteq \mathbb{C}$ and $q \in U_{\mathbb{H}}$, the Cauchy integral $C_\Gamma[F](q)$ is
independent of the choice of null-homologous cycle $\Gamma$ in $U \setminus \sigma(q)$ having
given winding numbers around $\sigma(q)$. -/
theorem cauchyTransformOnCycle_eq_of_windingNumber_eq {U : Set ℂ} (hU_open : IsOpen U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) {q : ℍ}
    {Γ₁ Γ₂ : TauCeti.Contour.Cycle}
    (hΓ₁ : Γ₁.IsIn (U \ quatSpectrum q)) (hΓ₂ : Γ₂.IsIn (U \ quatSpectrum q))
    (hnull₁ : Γ₁.IsNullHomologous U) (hnull₂ : Γ₂.IsNullHomologous U)
    (hwind : ∀ z ∈ quatSpectrum q,
      TauCeti.Contour.Cycle.windingNumber z Γ₁ = TauCeti.Contour.Cycle.windingNumber z Γ₂) :
    cauchyTransformOnCycle F Γ₁ q = cauchyTransformOnCycle F Γ₂ q := by
  unfold cauchyTransformOnCycle
  congr 1
  have hres_diff : DifferentiableOn ℂ (fun c ↦ quatCauchyKernel c q) (U \ quatSpectrum q) := by
    have hsub : U \ quatSpectrum q ⊆ resolventSet ℂ (ComplexQuaternion.ofQuat q) := fun _ hc ↦
      (isUnit_algebraMap_sub_ofQuat_iff _ q).mpr hc.2
    exact (spectrum.differentiableOn_resolvent (ComplexQuaternion.ofQuat q)).mono hsub
  have hprod_diff : DifferentiableOn ℂ (fun c ↦ F c * quatCauchyKernel c q)
      (U \ quatSpectrum q) :=
    (hF.mono Set.sdiff_subset).mul hres_diff
  exact TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq hU_open
    (isCompact_quatSpectrum q).isClosed hprod_diff hΓ₁ hΓ₂ hnull₁ hnull₂ hwind

/-- **Theorem 4 & Remark 7(1) (`\label{vect_afc}`, `\label{bi_not}`) — Evaluation via Cauchy's
integral formula**: for any $F$ analytic on an open set $U \subseteq \mathbb{C}$, any
$q \in U_{\mathbb{H}}$, and any cycle $\Gamma$ in $U \setminus \sigma(q)$ that is
null-homologous in $U$ and winds once around $\sigma(q)$,
$$C_\Gamma[F](q) = F_{\mathbb{H}}(q) = F(s_+(q)) \iota_+(\mathfrak{s}_{\tilde{q}}) +
F(s_-(q)) \iota_-(\mathfrak{s}_{\tilde{q}}).$$ -/
theorem cauchyTransformOnCycle_eq_quatFuncCalc {U : Set ℂ} (hU_open : IsOpen U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) {q : ℍ}
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn (U \ quatSpectrum q))
    (hnull : Γ.IsNullHomologous U)
    (hwind : ∀ z ∈ quatSpectrum q, TauCeti.Contour.Cycle.windingNumber z Γ = 1) :
    cauchyTransformOnCycle F Γ q = quatFuncCalc F q := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hΓU : Γ.IsIn U :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun c hc ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hc).1
  have hoffPlus : quatEigenvalPlus q ∉ TauCeti.Contour.Cycle.trace Γ := fun hmem ↦
    (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hmem).2 (quatEigenvalPlus_mem_quatSpectrum q)
  have hoffMinus : quatEigenvalMinus q ∉ TauCeti.Contour.Cycle.trace Γ := fun hmem ↦
    (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hmem).2 (quatEigenvalMinus_mem_quatSpectrum q)
  set ip := spectralIdemPlus (imagUnit q)
  set im := spectralIdemMinus (imagUnit q)
  have hdecomp : ∀ c ∈ TauCeti.Contour.Cycle.trace Γ,
      F c * quatCauchyKernel c q =
        (c - quatEigenvalPlus q)⁻¹ • (F c * ip) +
        (c - quatEigenvalMinus q)⁻¹ • (F c * im) := by
    intro c hc
    have hc_not : c ∉ quatSpectrum q := (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hc).2
    have hidem : quatCauchyKernel c q =
        quatCauchyKernel c q * ip + quatCauchyKernel c q * im := by
      rw [← mul_add, spectralIdemPlus_add_spectralIdemMinus, mul_one]
    calc F c * quatCauchyKernel c q
        = F c * (quatCauchyKernel c q * ip + quatCauchyKernel c q * im) := by rw [← hidem]
      _ = F c * (quatCauchyKernel c q * ip) + F c * (quatCauchyKernel c q * im) := by
          rw [mul_add]
      _ = F c * ((c - quatEigenvalPlus q)⁻¹ • ip) +
            F c * ((c - quatEigenvalMinus q)⁻¹ • im) := by
          rw [quatCauchyKernel_def,
            resolvent_ofQuat_mul_spectralIdemPlus q hc_not,
            resolvent_ofQuat_mul_spectralIdemMinus q hc_not]
      _ = (c - quatEigenvalPlus q)⁻¹ • (F c * ip) +
            (c - quatEigenvalMinus q)⁻¹ • (F c * im) := by
          rw [mul_smul_comm, mul_smul_comm]
  have hF_cont : ContinuousOn F (TauCeti.Contour.Cycle.trace Γ) :=
    hF.continuousOn.mono (TauCeti.Contour.Cycle.isIn_iff.mp hΓU)
  have hcontPlus : ContinuousOn
      (fun c : ℂ ↦ (c - quatEigenvalPlus q)⁻¹ • (F c * ip))
      (TauCeti.Contour.Cycle.trace Γ) :=
    ((continuousOn_id.sub continuousOn_const).inv₀
      (f := fun c : ℂ ↦ c - quatEigenvalPlus q) fun c hc ↦
        sub_ne_zero.mpr fun h ↦ hoffPlus (h ▸ hc)).smul
      (hF_cont.mul continuousOn_const)
  have hcontMinus : ContinuousOn
      (fun c : ℂ ↦ (c - quatEigenvalMinus q)⁻¹ • (F c * im))
      (TauCeti.Contour.Cycle.trace Γ) :=
    ((continuousOn_id.sub continuousOn_const).inv₀
      (f := fun c : ℂ ↦ c - quatEigenvalMinus q) fun c hc ↦
        sub_ne_zero.mpr fun h ↦ hoffMinus (h ▸ hc)).smul
      (hF_cont.mul continuousOn_const)
  have hdiffPlus : DifferentiableOn ℂ (fun c ↦ F c * ip) U := hF.mul_const ip
  have hdiffMinus : DifferentiableOn ℂ (fun c ↦ F c * im) U := hF.mul_const im
  unfold cauchyTransformOnCycle
  rw [TauCeti.Contour.Cycle.integral_congr hdecomp,
    TauCeti.Contour.Cycle.integral_add hcontPlus hcontMinus,
    TauCeti.Contour.Cycle.cauchyIntegralFormula_smul_nullHomologous
      hU_open hdiffPlus hΓU hnull hoffPlus,
    TauCeti.Contour.Cycle.cauchyIntegralFormula_smul_nullHomologous
      hU_open hdiffMinus hΓU hnull hoffMinus,
    hwind _ (quatEigenvalPlus_mem_quatSpectrum q),
    hwind _ (quatEigenvalMinus_mem_quatSpectrum q)]
  simp only [mul_one, ← smul_add, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  rfl

/-- **Definition 5 (`\label{vect_fc}`)**: the quaternionic Cauchy transform
$$C[F](q) = \frac{1}{2\pi i} \int_\Gamma F(\zeta)(\zeta - q)^{-1} \, d\zeta,
\qquad q \in U_{\mathbb{H}},$$
extended by $0$ outside $U_{\mathbb{H}}$. -/
noncomputable def cauchyTransform {U : Set ℂ} (hU_open : IsOpen U)
    (F : ℂ → ComplexQuaternion) (q : ℍ) : ComplexQuaternion := by
  classical
  exact if hq : q ∈ spectralHull U then
    cauchyTransformOnCycle F
      (Classical.choose
        (IsCompact.exists_cycle_windingNumber_eq_one
          (isCompact_quatSpectrum q) hU_open hq)) q
  else 0

theorem cauchyTransform_eq_cauchyTransformOnCycle {U : Set ℂ} (hU_open : IsOpen U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) {q : ℍ}
    (hq : q ∈ spectralHull U) {Γ : TauCeti.Contour.Cycle}
    (hΓ : Γ.IsIn (U \ quatSpectrum q)) (hnull : Γ.IsNullHomologous U)
    (hwind : ∀ z ∈ quatSpectrum q, TauCeti.Contour.Cycle.windingNumber z Γ = 1) :
    cauchyTransform hU_open F q = cauchyTransformOnCycle F Γ q := by
  classical
  simp only [cauchyTransform, hq, ↓reduceDIte]
  obtain ⟨hΓ₀, hnull₀, hwind₀⟩ :=
    Classical.choose_spec
      (IsCompact.exists_cycle_windingNumber_eq_one (isCompact_quatSpectrum q) hU_open hq)
  exact cauchyTransformOnCycle_eq_of_windingNumber_eq hU_open hF hΓ₀ hΓ hnull₀ hnull
    fun z hz ↦ (hwind₀ z hz).trans (hwind z hz).symm

/-- **Remark 7(1) (`\label{bi_not}`)**: for every analytic $F \in \mathcal{O}(U, \mathbb{M})$ and
every $q \in U_{\mathbb{H}}$, the Cauchy transform $C[F](q)$ agrees with the general functional
calculus $F_{\mathbb{H}}(q)$. -/
theorem cauchyTransform_eq_quatFuncCalc {U : Set ℂ} (hU_open : IsOpen U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) {q : ℍ}
    (hq : q ∈ spectralHull U) :
    cauchyTransform hU_open F q = quatFuncCalc F q := by
  classical
  simp only [cauchyTransform, hq, ↓reduceDIte]
  obtain ⟨hΓ₀, hnull₀, hwind₀⟩ :=
    Classical.choose_spec
      (IsCompact.exists_cycle_windingNumber_eq_one (isCompact_quatSpectrum q) hU_open hq)
  exact cauchyTransformOnCycle_eq_quatFuncCalc hU_open hF hΓ₀ hnull₀ hwind₀

/-- **Remark 7(2) (`\label{bi_not}`)**: quaternionic Cauchy transform $C[f]$ of a complex-valued
analytic function $f \in \mathcal{O}(U)$. -/
noncomputable def scalarCauchyTransform {U : Set ℂ} (hU_open : IsOpen U)
    (f : ℂ → ℂ) (q : ℍ) : ComplexQuaternion :=
  cauchyTransform hU_open (fun c ↦ algebraMap ℂ ComplexQuaternion (f c)) q

theorem scalarCauchyTransform_eq_scalarQuatFuncCalc {U : Set ℂ} (hU_open : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {q : ℍ} (hq : q ∈ spectralHull U) :
    scalarCauchyTransform hU_open f q = scalarQuatFuncCalc f q := by
  have hF : DifferentiableOn ℂ (fun c ↦ algebraMap ℂ ComplexQuaternion (f c)) U :=
    (Algebra.linearMap ℂ ComplexQuaternion).toContinuousLinearMap.differentiable
      |>.comp_differentiableOn hf
  exact cauchyTransform_eq_quatFuncCalc hU_open hF hq

/-- **Theorem 4 (`\label{vect_afc}`)**: let $U \subseteq \mathbb{C}$ be open and conjugate
symmetric, and let $F \in \mathcal{O}(U, \mathbb{M})$. Then $C[F](q) \in \mathbb{H}$ for all
$q \in U_{\mathbb{H}}$ if and only if $F$ is a stem function on $U$ (i.e.
$F \in \mathcal{O}_s(U, \mathbb{M})$). -/
theorem cauchyTransform_range_subset_ofQuat_iff {U : Set ℂ} (hU_open : IsOpen U)
    (hU : IsConjSymmetric U) {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) :
    (∀ q ∈ spectralHull U, ∃ x : ℍ, cauchyTransform hU_open F q = ComplexQuaternion.ofQuat x) ↔
      IsStemFunction F U := by
  rw [← quatFuncCalc_range_subset_ofQuat_iff hU F]
  simp only [← quatFuncCalc_def, Set.mem_range, eq_comm]
  refine forall₂_congr fun q hq ↦ ?_
  rw [cauchyTransform_eq_quatFuncCalc hU_open hF hq]

/-- **Remark 7(2) (`\label{bi_not}`)**: for $U \subseteq \mathbb{C}$ open and conjugate
symmetric and $f \in \mathcal{O}(U)$, $C[f](q) \in \mathbb{H}$ for all $q \in U_{\mathbb{H}}$
if and only if $f \in \mathcal{O}_s(U)$. -/
theorem scalarCauchyTransform_range_subset_ofQuat_iff {U : Set ℂ} (hU_open : IsOpen U)
    (hU : IsConjSymmetric U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (∀ q ∈ spectralHull U,
        ∃ x : ℍ, scalarCauchyTransform hU_open f q = ComplexQuaternion.ofQuat x) ↔
      IsScalarStemFunction f U := by
  have hF : DifferentiableOn ℂ (fun c ↦ algebraMap ℂ ComplexQuaternion (f c)) U :=
    (Algebra.linearMap ℂ ComplexQuaternion).toContinuousLinearMap.differentiable
      |>.comp_differentiableOn hf
  rw [isScalarStemFunction_iff_isStemFunction]
  exact cauchyTransform_range_subset_ofQuat_iff hU_open hU hF

end CauchyTransform

/-! ### 3. Right Slice Regularity (`Proposition 1`, `\label{right_reg}`) & Power Series
(`Remark 6(2)`) -/

section SliceRegularityAndSeries

/-- **Universal slice representation**: for any map $F : \mathbb{C} \to \mathbb{M}$, any unit
imaginary quaternion $\mathfrak{s} \in \mathbb{S}$, and any $z = x + iy \in \mathbb{C}$,
$$F_{\mathbb{H}}(x + y\mathfrak{s}) = F(x + iy)\iota_+(\mathfrak{s}) +
F(x - iy)\iota_-(\mathfrak{s}),$$
uniformly across $y > 0$, $y = 0$, and $y < 0$. -/
theorem quatFuncCalc_sliceEmbed (F : ℂ → ComplexQuaternion) {s : ℍ}
    (hs : s ∈ Quaternion.imaginaryUnitSphere) (z : ℂ) :
    quatFuncCalc F (Quaternion.sliceEmbed s z) =
      F z * spectralIdemPlus s + F (star z) * spectralIdemMinus s := by
  have hs_re : s.re = 0 := Quaternion.re_eq_zero_of_mem_imaginaryUnitSphere hs
  have hs_norm : ‖s‖ = 1 := Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere hs
  set q := Quaternion.sliceEmbed s z
  have hq_re : q.re = z.re := by
    change ((z.re : ℍ) + z.im • s).re = z.re
    simp [hs_re]
  have hq_im : q.im = z.im • s := by
    ext <;> simp [q, Quaternion.sliceEmbed_def, hs_re]
  have hq_norm_im : ‖q.im‖ = |z.im| := by
    rw [hq_im, norm_smul, hs_norm, mul_one, Real.norm_eq_abs]
  rcases lt_trichotomy 0 z.im with hz_pos | hz_zero | hz_neg
  · have hplus : quatEigenvalPlus q = z := by
      refine Complex.ext ?_ ?_
      · simp [quatEigenvalPlus_def, hq_re]
      · simp [quatEigenvalPlus_def, hq_norm_im, abs_of_pos hz_pos]
    have hminus : quatEigenvalMinus q = star z := by
      rw [← star_quatEigenvalPlus, hplus]
    have hunit : imagUnit q = s := by
      have hne : q.im ≠ 0 := by
        rw [hq_im]
        exact smul_ne_zero hz_pos.ne' (Quaternion.ne_zero_of_mem_imaginaryUnitSphere hs)
      rw [imagUnit_of_im_ne_zero hne, hq_norm_im, hq_im, abs_of_pos hz_pos, smul_smul,
        inv_mul_cancel₀ hz_pos.ne', one_smul]
    simp only [quatFuncCalc_def, hplus, hminus, hunit]
  · have hz_star : star z = z := by
      refine Complex.ext ?_ ?_ <;> simp [← hz_zero]
    have hq_real : q = (z.re : ℍ) := by
      ext <;> simp [q, Quaternion.sliceEmbed_def, ← hz_zero]
    have hz_eq : (z.re : ℂ) = z := by
      refine Complex.ext ?_ ?_ <;> simp [← hz_zero]
    rw [hq_real, quatFuncCalc_coe_real, hz_eq, hz_star, ← mul_add,
      spectralIdemPlus_add_spectralIdemMinus, mul_one]
  · have hplus : quatEigenvalPlus q = star z := by
      refine Complex.ext ?_ ?_
      · simp [quatEigenvalPlus_def, hq_re]
      · simp [quatEigenvalPlus_def, hq_norm_im, abs_of_neg hz_neg]
    have hminus : quatEigenvalMinus q = z := by
      rw [← star_quatEigenvalMinus] at hplus
      exact star_injective hplus
    have hunit : imagUnit q = -s := by
      have hne : q.im ≠ 0 := by
        rw [hq_im]
        exact smul_ne_zero hz_neg.ne (Quaternion.ne_zero_of_mem_imaginaryUnitSphere hs)
      have habs : |z.im| = -z.im := abs_of_neg hz_neg
      rw [imagUnit_of_im_ne_zero hne, hq_norm_im, hq_im, habs, smul_smul,
        inv_neg, neg_mul, inv_mul_cancel₀ hz_neg.ne, neg_one_smul]
    have hidem_p : spectralIdemPlus (-s) = spectralIdemMinus s := by
      simp [spectralIdemPlus_def, spectralIdemMinus_def, ofQuat_neg, sub_eq_add_neg]
    have hidem_m : spectralIdemMinus (-s) = spectralIdemPlus s := by
      simp [spectralIdemPlus_def, spectralIdemMinus_def, ofQuat_neg, sub_eq_add_neg]
    simp only [quatFuncCalc_def, hplus, hminus, hunit, hidem_p, hidem_m, add_comm]

/-- For any function $F : \mathbb{C} \to \mathbb{M}$ complex differentiable on an open
conjugate-symmetric set $U \subseteq \mathbb{C}$, $F_{\mathbb{H}}$ is right slice regular on
$U_{\mathbb{H}}$. -/
theorem isRightSliceRegularOn_quatFuncCalc {U : Set ℂ} (hU_open : IsOpen U)
    (hU : IsConjSymmetric U) {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) :
    IsRightSliceRegularOn (quatFuncCalc F) (spectralHull U) := by
  intro s hs z hz
  have hq_mem : Quaternion.sliceEmbed s z ∈ spectralHull U := hz
  have hzU : z ∈ U := hq_mem (by rw [quatSpectrum_sliceEmbed hs z]; exact Or.inl rfl)
  have hstarzU : star z ∈ U := (hU z).mp hzU
  have hF_at_z : HasDerivAt F (deriv F z) z :=
    (hF z hzU).differentiableAt (hU_open.mem_nhds hzU) |>.hasDerivAt
  have hF_at_starz : HasDerivAt F (deriv F (star z)) (star z) :=
    (hF (star z) hstarzU).differentiableAt (hU_open.mem_nhds hstarzU) |>.hasDerivAt
  set ip := spectralIdemPlus s
  set im := spectralIdemMinus s
  let L₁ : ℂ →L[ℝ] ComplexQuaternion :=
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv F z * ip)).restrictScalars ℝ
  let L₂ : ℂ →L[ℝ] ComplexQuaternion :=
    ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (star z) * im)).restrictScalars ℝ).comp
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hL₁ : HasFDerivAt (fun w : ℂ ↦ F w * ip) L₁ z :=
    (hF_at_z.mul_const ip).hasFDerivAt.restrictScalars ℝ
  have hL₂ : HasFDerivAt (fun w : ℂ ↦ F (star w) * im) L₂ z :=
    ((hF_at_starz.mul_const im).hasFDerivAt.restrictScalars ℝ).comp z
      Complex.conjCLE.hasFDerivAt
  have hsum : HasFDerivAt (fun w : ℂ ↦ quatFuncCalc F (Quaternion.sliceEmbed s w))
      (L₁ + L₂) z := by
    have hfun : (fun w : ℂ ↦ quatFuncCalc F (Quaternion.sliceEmbed s w)) =
        fun w : ℂ ↦ F w * ip + F (star w) * im :=
      funext fun w ↦ quatFuncCalc_sliceEmbed F hs w
    rw [hfun]
    exact hL₁.add hL₂
  have hs2 : ComplexQuaternion.ofQuat s * ComplexQuaternion.ofQuat s = -1 := by
    rw [← ofQuat_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hs,
      ofQuat_neg, ofQuat_one]
  have hI_ip : Complex.I • ip = ip * ComplexQuaternion.ofQuat s :=
    (spectralIdemPlus_mul_ofQuat hs).symm
  have hI_im : Complex.I • im = -(im * ComplexQuaternion.ofQuat s) := by
    rw [spectralIdemMinus_mul_ofQuat hs, neg_smul, neg_neg]
  refine ⟨(L₁ + L₂) 1,
    (hasRightSliceDerivAt_iff_cullen_cauchy_riemann hs).mpr ⟨L₁ + L₂, hsum, rfl, ?_⟩⟩
  have hL1_val : (L₁ + L₂) 1 = deriv F z * ip + deriv F (star z) * im := by
    simp [L₁, L₂]
  have hLI_val : (L₁ + L₂) Complex.I =
      deriv F z * (Complex.I • ip) - deriv F (star z) * (Complex.I • im) := by
    have h1 : L₁ Complex.I = deriv F z * (Complex.I • ip) := by
      change Complex.I • (deriv F z * ip) = deriv F z * (Complex.I • ip)
      exact (mul_smul_comm Complex.I (deriv F z) ip).symm
    have h2 : L₂ Complex.I = -(deriv F (star z) * (Complex.I • im)) := by
      have hconjI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := by
        simp [Complex.conj_I]
      change (ContinuousLinearMap.toSpanSingleton ℂ (deriv F (star z) * im))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I) = -(deriv F (star z) * (Complex.I • im))
      rw [hconjI, ContinuousLinearMap.toSpanSingleton_apply, neg_smul, mul_smul_comm]
    change L₁ Complex.I + L₂ Complex.I = _
    rw [h1, h2, sub_eq_add_neg]
  rw [hL1_val, hLI_val, hI_ip, hI_im, mul_neg, sub_neg_eq_add, add_mul,
    mul_assoc (deriv F z), mul_assoc ip, hs2, mul_neg_one,
    mul_assoc (deriv F (star z)), mul_assoc im, hs2, mul_neg_one]
  simp only [mul_neg]
  abel

/-- **Proposition 1 (`\label{right_reg}`)**: for every open conjugate-symmetric set
$U \subseteq \mathbb{C}$ and every $F \in \mathcal{O}(U, \mathbb{M})$, the quaternionic Cauchy
transform $C[F]$ is right slice regular on $U_{\mathbb{H}}$. -/
theorem isRightSliceRegularOn_cauchyTransform {U : Set ℂ} (hU_open : IsOpen U)
    (hU : IsConjSymmetric U) {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U) :
    IsRightSliceRegularOn (cauchyTransform hU_open F) (spectralHull U) := by
  have hreg := isRightSliceRegularOn_quatFuncCalc hU_open hU hF
  intro s hs z hz
  obtain ⟨b, hb⟩ := hreg s hs z hz
  refine ⟨b, hb.congr_of_eventuallyEq ?_⟩
  have hopen_pre : IsOpen (Quaternion.slicePreimage s (spectralHull U)) := by
    have hfun : Quaternion.sliceEmbed s = ⇑(Quaternion.sliceEmbedCLM s) :=
      funext fun w ↦ (Quaternion.sliceEmbedCLM_apply s w).symm
    rw [Quaternion.slicePreimage_def, hfun]
    exact (IsOpen.isOpen_spectralHull hU_open).preimage (Quaternion.sliceEmbedCLM s).continuous
  filter_upwards [hopen_pre.mem_nhds hz] with w hw
  exact cauchyTransform_eq_quatFuncCalc hU_open hF hw

/-- Auxiliary power-idempotent identity: $s_\pm(q)^n \bullet \iota_\pm(\mathfrak{s}_{\tilde{q}}) =
q^n \cdot \iota_\pm(\mathfrak{s}_{\tilde{q}})$ for all $n \in \mathbb{N}$. -/
theorem quatEigenvalPlus_pow_smul_spectralIdemPlus (q : ℍ) (n : ℕ) :
    (quatEigenvalPlus q ^ n) • spectralIdemPlus (imagUnit q) =
      ComplexQuaternion.ofQuat (q ^ n) * spectralIdemPlus (imagUnit q) := by
  induction n with
  | zero => simp [ofQuat_one]
  | succ n ih =>
    rw [pow_succ, pow_succ', ofQuat_mul, mul_assoc, ← ih, mul_smul_comm,
      ofQuat_mul_spectralIdemPlus_imagUnit, smul_smul, mul_comm]

theorem quatEigenvalMinus_pow_smul_spectralIdemMinus (q : ℍ) (n : ℕ) :
    (quatEigenvalMinus q ^ n) • spectralIdemMinus (imagUnit q) =
      ComplexQuaternion.ofQuat (q ^ n) * spectralIdemMinus (imagUnit q) := by
  induction n with
  | zero => simp [ofQuat_one]
  | succ n ih =>
    rw [pow_succ, pow_succ', ofQuat_mul, mul_assoc, ← ih, mul_smul_comm,
      ofQuat_mul_spectralIdemMinus_imagUnit, smul_smul, mul_comm]

/-- **Remark 6(2)**: if $r > 0$ and $\mathbb{D}_r = B_{\mathbb{C}}(0, r)
\subseteq U$, then for every $F \in \mathcal{O}(U, \mathbb{M})$ and every $q \in \mathbb{H}$ with
$\|q\| < r$,
$$C[F](q) = \sum_{n=0}^{\infty} \frac{F^{(n)}(0)}{n!} \, q^n,$$
with convergence in $\mathbb{M}$. -/
theorem hasSum_cauchyTransform_taylorSeries_zero {U : Set ℂ} (hU_open : IsOpen U)
    {r : ℝ} (hrU : Metric.ball (0 : ℂ) r ⊆ U)
    {F : ℂ → ComplexQuaternion} (hF : DifferentiableOn ℂ F U)
    {q : ℍ} (hq : ‖q‖ < r) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • iteratedDeriv n F 0) *
      ComplexQuaternion.ofQuat (q ^ n)) (cauchyTransform hU_open F q) := by
  have hball_hull : q ∈ spectralHull (Metric.ball (0 : ℂ) r) := by
    rw [spectralHull_ball_zero, Metric.mem_ball, dist_zero_right]
    exact hq
  have hqU : q ∈ spectralHull U := fun c hc ↦ hrU (hball_hull hc)
  rw [cauchyTransform_eq_quatFuncCalc hU_open hF hqU, quatFuncCalc_def]
  have hp_ball : quatEigenvalPlus q ∈ Metric.ball (0 : ℂ) r :=
    hball_hull (quatEigenvalPlus_mem_quatSpectrum q)
  have hm_ball : quatEigenvalMinus q ∈ Metric.ball (0 : ℂ) r :=
    hball_hull (quatEigenvalMinus_mem_quatSpectrum q)
  have hF_ball : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) r) := hF.mono hrU
  have hsum_plus := Complex.hasSum_taylorSeries_on_ball hF_ball hp_ball
  have hsum_minus := Complex.hasSum_taylorSeries_on_ball hF_ball hm_ball
  simp only [sub_zero] at hsum_plus hsum_minus
  set ip := spectralIdemPlus (imagUnit q)
  set im := spectralIdemMinus (imagUnit q)
  have hmul_plus : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (quatEigenvalPlus q ^ n • iteratedDeriv n F 0)) * ip)
      (F (quatEigenvalPlus q) * ip) :=
    ((ContinuousLinearMap.mul ℂ ComplexQuaternion).flip ip).hasSum hsum_plus
  have hmul_minus : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (quatEigenvalMinus q ^ n • iteratedDeriv n F 0)) * im)
      (F (quatEigenvalMinus q) * im) :=
    ((ContinuousLinearMap.mul ℂ ComplexQuaternion).flip im).hasSum hsum_minus
  have hsum_tot := hmul_plus.add hmul_minus
  convert hsum_tot using 2 with n
  have hp_term :
      ((n.factorial : ℂ)⁻¹ • (quatEigenvalPlus q ^ n • iteratedDeriv n F 0)) * ip =
        ((n.factorial : ℂ)⁻¹ • iteratedDeriv n F 0) * (ComplexQuaternion.ofQuat (q ^ n) * ip) := by
    rw [smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm,
      quatEigenvalPlus_pow_smul_spectralIdemPlus, ← smul_mul_assoc]
  have hm_term :
      ((n.factorial : ℂ)⁻¹ • (quatEigenvalMinus q ^ n • iteratedDeriv n F 0)) * im =
        ((n.factorial : ℂ)⁻¹ • iteratedDeriv n F 0) * (ComplexQuaternion.ofQuat (q ^ n) * im) := by
    rw [smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm,
      quatEigenvalMinus_pow_smul_spectralIdemMinus, ← smul_mul_assoc]
  rw [hp_term, hm_term, ← mul_add, ← mul_add, spectralIdemPlus_add_spectralIdemMinus, mul_one]

end SliceRegularityAndSeries

end Papers.arxiv_1905_13051
