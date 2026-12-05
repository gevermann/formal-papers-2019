module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Karaçuha, "Covariant Differential
   Calculus Over Monoidal Hom-Hopf Algebras", arXiv:1905.10639v1,
   https://arxiv.org/abs/1905.10639. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidalHomHopf.FiniteDual
public import PaperLib.Algebra.MonoidalHomHopf.CovariantBimodule
public import Papers.arxiv_1905_10639.HopfFODCCorrespondence
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quantum Hom-Tangent Space and Dual Hom-Hopf Coproducts

Formalization of Section 4.2 ("Quantum Hom-Tangent Space") of Serkan Karaçuha, *Covariant
Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`), built on the
canonical `HomDual`, `bullet`, `FiniteDual`, and `LeftCovariantHopfFODC` interfaces under standard
Lean axioms:

1. **Quantum Hom-tangent space (Definition 4.5)**: `quantumHomTangentSpace R H Γ` as a
   Hom-submodule of `HomDual R H` (`instIsHomSubmoduleQuantumHomTangentSpace`).
2. **Canonical dual pairing (Proposition 4.6)**: `tangentPairing R H Γ` over any commutative ring
   `R`, uniquely determined by `<X, h · dg> = ε(h) X(g)` (`tangentPairing_hsmulLeft_diff`,
   `tangentPairing_unique`), Hom-bilinear (`tangentPairing_twist`), satisfying
   `<X, ω(h)> = X(α⁻¹(h))` (`tangentPairing_omegaVal`), with right nondegeneracy over any
   commutative ring (`tangentPairing_right_nondegenerate`), canonical isomorphism
   `tangentDualEquiv : quantumHomTangentSpace R H Γ ≃ₗ[R] Module.Dual R (leftCoinvariants R H Γ)`,
   and left nondegeneracy over any field (`tangentPairing_left_nondegenerate`).
3. **Dual bases, structure functionals, and Proposition 4.7**: twist matrices `twistMat` and
   `twistInvMat`, structure functionals `structFunc` and `barStructFunc`, multiplication and unit
   laws (`structFunc_one`, `structFunc_hmul`), the basis derivation formula (`diff_eq_sum_bullet`,
   eq. (4.14)), the intermediate `bullet`-product identity (`bullet_tangent_hmul`), and the
   tangent product law (`tangent_hmul`, eq. (4.15)).
4. **Membership and coproducts in `FiniteDual K H`**: `structFuncFD`, `barStructFuncFD`,
   `tangentFD`, and their coproduct formulas `comul_structFuncFD` (eq. (4.16)) and `comul_tangentFD`
   (repaired eq. (4.17)).

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 4.2 (lines 528–621):
  - Lines 539–542 (Definition 4.5): `quantumHomTangentSpace`, `mem_quantumHomTangentSpace_iff`,
    `quantumHomTangentSpace_bar`, `instIsHomSubmoduleQuantumHomTangentSpace`.
  - Lines 544–569 (Proposition 4.6, `\label{bilinear-form}`): `tangentPairing`,
    `tangentPairing_hsmulLeft_diff`, `tangentPairing_omegaVal`, `tangentPairing_omega`,
    `tangentPairing_unique`, `tangentPairing_twist`, `tangentPairing_right_nondegenerate`,
    `tangentPairing_left_nondegenerate`, `tangentDualEquiv`.
  - Lines 571–596 (dual bases, structure functionals, Proposition 4.7): `twistMat`, `twistInvMat`,
    `twistMat_mul_twistInvMat`, `twistInvMat_mul_twistMat`, `structFunc`, `barStructFunc`,
    `structFunc_one`, `structFunc_hmul`, `diff_eq_sum_bullet`, `bullet_tangent_hmul`,
    `tangent_hmul`.
  - Lines 598–621 (`FiniteDual K H` and eqs. (4.16)–(4.17)): `structFunc_mem_finiteDual`,
    `barStructFunc_mem_finiteDual`, `tangent_mem_finiteDual`, `structFuncFD`, `barStructFuncFD`,
    `tangentFD`, `comul_structFuncFD`, `comul_tangentFD`.

## Formalization notes

- **Finite basis assumption (`main.tex:571–579`)**: `diff_eq_sum_bullet`, `bullet_tangent_hmul`,
  and `tangent_hmul` explicitly assume `[Fintype ι]`, matching the finite-dimensionality hypothesis
  stated explicitly at `main.tex:617`.
- **Coproduct of `X_l` in `H^∘`** (`main.tex:620`, eq. (4.17)): using the paper's convention
  `γ'(ω_a) = γ^a_b ω_b` (`twistMat bC a b`), eq. (4.15) (`main.tex:577`) and `tangent_hmul` give
  `Δ(X_l) = ∑_j X_j ⊗ (∑_k γ^k_l f̄^j_k) + ε ⊗ (∑_i γ^i_l X_i)` (`comul_tangentFD`), whereas
  `main.tex:620` has the transposed index `γ^l_i` in the second term (and `main.tex:594` in the
  proof body swaps upper/lower indices). The literal transposed formula of `main.tex:620` is
  refuted in `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct Matrix

/-! ### 1. Quantum Hom-tangent space (Definition 4.5) -/

/-- The quantum Hom-tangent space `𝒯_Γ = {X ∈ H' | X(1) = 0, ∀ h ∈ ℛ_Γ, X(h) = 0}` associated
to a left-covariant `(H, α)`-Hom-FODC `(Γ, γ)` (`main.tex:539-542`, Definition 4.5). -/
def quantumHomTangentSpace (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    Submodule R (HomDual R H) where
  carrier := {X : HomDual R H |
    X (one (R := R) (A := H)) = 0 ∧ ∀ h ∈ associatedRightHomIdeal R H Γ, X h = 0}
  add_mem' {X Y} hX hY := by
    refine ⟨?_, fun h hh ↦ ?_⟩
    · simp [hX.1, hY.1]
    · simp [hX.2 h hh, hY.2 h hh]
  zero_mem' := ⟨by simp, fun _ _ ↦ by simp⟩
  smul_mem' r {X} hX := by
    refine ⟨?_, fun h hh ↦ ?_⟩
    · simp [hX.1]
    · simp [hX.2 h hh]

section QuantumHomTangentSpaceAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

@[simp] theorem mem_quantumHomTangentSpace_iff (X : HomDual R H) :
    X ∈ quantumHomTangentSpace R H Γ ↔
      X (one (R := R) (A := H)) = 0 ∧ ∀ h ∈ associatedRightHomIdeal R H Γ, X h = 0 :=
  Iff.rfl

@[simp] theorem quantumHomTangentSpace_one (X : quantumHomTangentSpace R H Γ) :
    X.1 (one (R := R) (A := H)) = 0 :=
  X.2.1

theorem quantumHomTangentSpace_apply_of_mem (X : quantumHomTangentSpace R H Γ) {h : H}
    (hh : h ∈ associatedRightHomIdeal R H Γ) : X.1 h = 0 :=
  X.2.2 h hh

/-- Any functional in `𝒯_Γ` satisfies `X(bar h) = X(h)` since `X(1) = 0`. -/
theorem quantumHomTangentSpace_bar {X : HomDual R H} (hX : X ∈ quantumHomTangentSpace R H Γ)
    (h : H) : X (bar R h) = X h := by
  rw [bar_def, map_sub, map_smul, smul_eq_mul, hX.1, mul_zero, sub_zero]

/-- `𝒯_Γ` is a Hom-submodule of `(H', ᾱ)` (`main.tex:541`). -/
instance instIsHomSubmoduleQuantumHomTangentSpace :
    IsHomSubmodule R (quantumHomTangentSpace R H Γ) where
  twist_mem' X hX := by
    rw [mem_quantumHomTangentSpace_iff] at hX ⊢
    refine ⟨?_, fun h hh ↦ ?_⟩
    · rw [HomDual.twist_apply, twistInv_one, hX.1]
    · rw [HomDual.twist_apply]
      exact hX.2 _ (isHomSubmodule_associatedRightHomIdeal.twistInv_mem' hh)
  twistInv_mem' X hX := by
    rw [mem_quantumHomTangentSpace_iff] at hX ⊢
    refine ⟨?_, fun h hh ↦ ?_⟩
    · rw [HomDual.twistInv_apply, twist_one, hX.1]
    · rw [HomDual.twistInv_apply]
      exact hX.2 _ (isHomSubmodule_associatedRightHomIdeal.twist_mem' hh)

theorem twist_quantumHomTangentSpace_apply (X : quantumHomTangentSpace R H Γ) (h : H) :
    (twist (R := R) X).1 h = X.1 (twistInv (R := R) h) := by
  rw [twist_coe_subtype, HomDual.twist_apply]

theorem twistInv_quantumHomTangentSpace_apply (X : quantumHomTangentSpace R H Γ) (h : H) :
    (twistInv (R := R) X).1 h = X.1 (twist (R := R) h) := by
  rw [twistInv_coe_subtype, HomDual.twistInv_apply]

end QuantumHomTangentSpaceAPI

/-! ### 2. Canonical dual pairing (Proposition 4.6) -/

private lemma ker_omega_le_ker_twist {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]
    (X : quantumHomTangentSpace R H Γ) :
    LinearMap.ker (omega R H Γ) ≤ LinearMap.ker (twist (R := R) X.1).toLinearMap := by
  intro h hh
  rw [LinearMap.mem_ker] at hh ⊢
  have hbar : bar R h ∈ associatedRightHomIdeal R H Γ := by
    rw [mem_associatedRightHomIdeal_iff]
    exact ⟨LinearMap.mem_ker.mp (bar_mem_kerCounit h), by rw [omega_bar, hh]⟩
  have hXtwist : twist (R := R) X.1 ∈ quantumHomTangentSpace R H Γ :=
    twist_mem (R := R) X.2
  rw [HomDual.toLinearMap_apply, ← quantumHomTangentSpace_bar hXtwist h]
  exact hXtwist.2 _ hbar

private noncomputable def tangentPairingCoinv (R H Γ : Type*) [CommRing R] [AddCommGroup H]
    [Module R H] [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ]
    [LeftCovariantHopfFODC R H Γ] (X : quantumHomTangentSpace R H Γ) :
    leftCoinvariants R H Γ →ₗ[R] R :=
  (Submodule.liftQ (LinearMap.ker (omega R H Γ)) (twist (R := R) X.1).toLinearMap
      (ker_omega_le_ker_twist X)).comp
    (LinearMap.quotKerEquivOfSurjective (omega R H Γ)
      (LinearMap.range_eq_top.mp (range_omega_eq_top (R := R) (H := H) (Γ := Γ)))).symm.toLinearMap

private lemma tangentPairingCoinv_omega {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]
    (X : quantumHomTangentSpace R H Γ) (h : H) :
    tangentPairingCoinv R H Γ X (omega R H Γ h) = X.1 (twistInv (R := R) h) := by
  have heq : (LinearMap.quotKerEquivOfSurjective (omega R H Γ)
      (LinearMap.range_eq_top.mp (range_omega_eq_top (R := R) (H := H) (Γ := Γ)))).symm
      (omega R H Γ h) = Submodule.Quotient.mk h := by
    apply (LinearMap.quotKerEquivOfSurjective (omega R H Γ)
      (LinearMap.range_eq_top.mp (range_omega_eq_top (R := R) (H := H) (Γ := Γ)))).injective
    simp [LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp only [tangentPairingCoinv, LinearMap.comp_apply, LinearEquiv.coe_coe, heq,
    Submodule.liftQ_apply, HomDual.toLinearMap_apply, HomDual.twist_apply]

/-- The canonical bilinear pairing `<·, ·> : 𝒯_Γ × Γ → R` of Proposition 4.6
(`main.tex:544-569`, `\label{bilinear-form}`), defined over any commutative ring `R`. -/
noncomputable def tangentPairing (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    quantumHomTangentSpace R H Γ →ₗ[R] Γ →ₗ[R] R where
  toFun X := (tangentPairingCoinv R H Γ X).comp (projLeftHopf R H Γ)
  map_add' X Y := by
    ext ρ
    obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
      ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸ Submodule.mem_top :
        projLeftHopf R H Γ ρ ∈ LinearMap.range (omega R H Γ))
    simp only [LinearMap.comp_apply, LinearMap.add_apply, ← hh, tangentPairingCoinv_omega,
      Submodule.coe_add, HomDual.add_apply]
  map_smul' r X := by
    ext ρ
    obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
      ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸ Submodule.mem_top :
        projLeftHopf R H Γ ρ ∈ LinearMap.range (omega R H Γ))
    simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, ← hh,
      tangentPairingCoinv_omega, SetLike.val_smul, HomDual.smul_apply]

section TangentPairingAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

/-- The pairing `<X, ρ>` factors through the left coinvariant projection `P_L`. -/
@[simp] theorem tangentPairing_projLeftVal (X : quantumHomTangentSpace R H Γ) (ρ : Γ) :
    tangentPairing R H Γ X (projLeftValHopf R H Γ ρ) = tangentPairing R H Γ X ρ := by
  change tangentPairingCoinv R H Γ X (projLeftHopf R H Γ (projLeftValHopf R H Γ ρ)) =
    tangentPairingCoinv R H Γ X (projLeftHopf R H Γ ρ)
  rw [← coe_projLeftHopf, projLeftHopf_coe]

/-- Coinvariant subtype form of eq. (4.13): `<X, (ω(h) : Γ)> = X(α⁻¹(h))`. -/
theorem tangentPairing_omega (X : quantumHomTangentSpace R H Γ) (h : H) :
    tangentPairing R H Γ X ((omega R H Γ h : leftCoinvariants R H Γ) : Γ) =
      X.1 (twistInv (R := R) h) := by
  change tangentPairingCoinv R H Γ X (projLeftHopf R H Γ ((omega R H Γ h :
    leftCoinvariants R H Γ) : Γ)) = X.1 (twistInv (R := R) h)
  rw [projLeftHopf_coe, tangentPairingCoinv_omega]

/-- Formula (4.13) (`main.tex:549`, `\label{bil-form-wrt-omega}`): `<X, ω(h)> = X(α⁻¹(h))`. -/
@[simp] theorem tangentPairing_omegaVal (X : quantumHomTangentSpace R H Γ) (h : H) :
    tangentPairing R H Γ X (omegaVal R H Γ h) = X.1 (twistInv (R := R) h) := by
  rw [← coe_omega]
  exact tangentPairing_omega X h

/-- Formula (4.12) (`main.tex:546`): `<X, h · dg> = ε(h) X(g)`. -/
@[simp] theorem tangentPairing_hsmulLeft_diff (X : quantumHomTangentSpace R H Γ) (h g : H) :
    tangentPairing R H Γ X (hsmulLeft R h (diff (R := R) (Γ := Γ) g)) =
      counit (R := R) (C := H) h * X.1 g := by
  change tangentPairingCoinv R H Γ X
    (projLeftHopf R H Γ (hsmulLeft R h (diff (R := R) (Γ := Γ) g))) = _
  rw [projLeftHopf_hsmulLeft, projLeftHopf_diff, ← omega_twist, map_smul, smul_eq_mul,
    tangentPairingCoinv_omega, twistInv_twist]

/-- Uniqueness of the bilinear form of Proposition 4.6 (`main.tex:544-562`): any bilinear form
`B : 𝒯_Γ →ₗ[R] Γ →ₗ[R] R` satisfying `B X (h · dg) = ε(h) X(g)` equals `tangentPairing`. -/
theorem tangentPairing_unique (B : quantumHomTangentSpace R H Γ →ₗ[R] Γ →ₗ[R] R)
    (hB : ∀ (X : quantumHomTangentSpace R H Γ) (h g : H),
      B X (hsmulLeft R h (diff (R := R) (Γ := Γ) g)) = counit (R := R) (C := H) h * X.1 g) :
    B = tangentPairing R H Γ := by
  ext X ρ
  obtain ⟨n, a, b, hab⟩ := HomFODC.exists_fin_sum_eq (R := R) (A := H) (Γ := Γ) ρ
  rw [hab, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB, tangentPairing_hsmulLeft_diff]

/-- Hom-bilinearity in `ℋ(ℳ_R)` (`main.tex:564-567`): `<ᾱ(X), γ(ρ)> = <X, ρ>`. -/
@[simp] theorem tangentPairing_twist (X : quantumHomTangentSpace R H Γ) (ρ : Γ) :
    tangentPairing R H Γ (twist (R := R) X) (twist (R := R) ρ) = tangentPairing R H Γ X ρ := by
  change tangentPairingCoinv R H Γ (twist (R := R) X) (projLeftHopf R H Γ (twist (R := R) ρ)) =
    tangentPairingCoinv R H Γ X (projLeftHopf R H Γ ρ)
  obtain ⟨h, hh⟩ := LinearMap.mem_range.mp
    ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸ Submodule.mem_top :
      projLeftHopf R H Γ ρ ∈ LinearMap.range (omega R H Γ))
  rw [projLeftHopf_twist, ← hh, ← omega_twist, tangentPairingCoinv_omega,
    tangentPairingCoinv_omega, twist_quantumHomTangentSpace_apply, twistInv_twist]

/-- Inverse-twist invariance: `<ᾱ⁻¹(X), γ⁻¹(ρ)> = <X, ρ>`. -/
@[simp] theorem tangentPairing_twistInv (X : quantumHomTangentSpace R H Γ) (ρ : Γ) :
    tangentPairing R H Γ (twistInv (R := R) X) (twistInv (R := R) ρ) =
      tangentPairing R H Γ X ρ := by
  have h := tangentPairing_twist (R := R) (H := H) (Γ := Γ)
    (twistInv (R := R) X) (twistInv (R := R) ρ)
  simpa only [twist_twistInv] using h.symm

/-- Right nondegeneracy of the dual pairing (`main.tex:568`): if `<X, u> = 0` for all
`u ∈ ^{coH} Γ`, then `X = 0`. Holds over any commutative ring `R`. -/
theorem tangentPairing_right_nondegenerate {X : quantumHomTangentSpace R H Γ}
    (hX : ∀ u : leftCoinvariants R H Γ, tangentPairing R H Γ X (u : Γ) = 0) : X = 0 := by
  apply Subtype.ext
  apply HomDual.ext
  intro h
  have h1 := hX (omega R H Γ (twist (R := R) h))
  rw [tangentPairing_omega, twistInv_twist] at h1
  simpa only [ZeroMemClass.coe_zero, HomDual.zero_apply] using h1

end TangentPairingAPI

/-- Canonical `R`-linear isomorphism `𝒯_Γ ≃ₗ[R] (^{coH} Γ)*` induced by `tangentPairing`. -/
noncomputable def tangentDualEquiv (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ] :
    quantumHomTangentSpace R H Γ ≃ₗ[R] Module.Dual R (leftCoinvariants R H Γ) :=
  LinearEquiv.ofLinearMap
    { toFun := fun X ↦ (tangentPairing R H Γ X).comp (leftCoinvariants R H Γ).subtype
      map_add' := fun X Y ↦ by ext u; simp
      map_smul' := fun r X ↦ by ext u; simp }
    { toFun := fun φ ↦
        ⟨⟨(φ.comp (omega R H Γ)).comp (twist (R := R) (M := H)).toLinearMap⟩, by
          rw [mem_quantumHomTangentSpace_iff]
          refine ⟨by simp, fun h hh ↦ ?_⟩
          have htw := isHomSubmodule_associatedRightHomIdeal.twist_mem' hh
          rw [mem_associatedRightHomIdeal_iff] at htw
          simp [htw.2]⟩
      map_add' := fun φ ψ ↦ by
        apply Subtype.ext; apply HomDual.ext; intro h; simp
      map_smul' := fun r φ ↦ by
        apply Subtype.ext; apply HomDual.ext; intro h; simp }
    (by
      ext φ u
      obtain ⟨h, rfl⟩ := LinearMap.mem_range.mp
        ((range_omega_eq_top (R := R) (H := H) (Γ := Γ)).symm ▸ Submodule.mem_top :
          u ∈ LinearMap.range (omega R H Γ))
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.subtype_apply,
        LinearMap.id_apply, coe_omega, tangentPairing_omegaVal, HomDual.mk_apply,
        LinearEquiv.coe_coe, twist_twistInv])
    (by
      ext X h
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, HomDual.mk_apply,
        LinearEquiv.coe_coe, Submodule.subtype_apply, coe_omega, tangentPairing_omegaVal,
        twistInv_twist, LinearMap.id_apply])

section TangentDualEquivAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [LeftCovariantHopfFODC R H Γ]

@[simp] theorem tangentDualEquiv_apply (X : quantumHomTangentSpace R H Γ)
    (u : leftCoinvariants R H Γ) :
    tangentDualEquiv R H Γ X u = tangentPairing R H Γ X (u : Γ) := by
  rfl

@[simp] theorem tangentDualEquiv_symm_apply (φ : Module.Dual R (leftCoinvariants R H Γ)) (h : H) :
    ((tangentDualEquiv R H Γ).symm φ).1 h = φ (omega R H Γ (twist (R := R) h)) := by
  rfl

end TangentDualEquivAPI

section TangentPairingField

variable {K H Γ : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomHopfAlgebra K H]
  [AddCommGroup Γ] [Module K Γ] [LeftCovariantHopfFODC K H Γ]

/-- Left nondegeneracy of the dual pairing over a field `K` (`main.tex:568`): if `<X, u> = 0` for
all `X ∈ 𝒯_Γ`, then `u = 0`. -/
theorem tangentPairing_left_nondegenerate {u : leftCoinvariants K H Γ}
    (hu : ∀ X : quantumHomTangentSpace K H Γ, tangentPairing K H Γ X (u : Γ) = 0) : u = 0 := by
  by_contra hne
  let b := Module.Basis.ofVectorSpace K (leftCoinvariants K H Γ)
  have hrepr : b.repr u ≠ 0 := by
    intro h0
    exact hne (b.repr.injective (by rw [h0, map_zero]))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  have hzero := hu ((tangentDualEquiv K H Γ).symm (b.coord i))
  rw [← tangentDualEquiv_apply, LinearEquiv.apply_symm_apply] at hzero
  exact hi hzero

end TangentPairingField

/-! ### 3. Dual bases, structure functionals, and Proposition 4.7 -/

section StructureFunctionals

variable {K H Γ ι : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomHopfAlgebra K H]
  [AddCommGroup Γ] [Module K Γ] [LeftCovariantHopfFODC K H Γ]

/-- The matrix `(γ^i_j)` of the coinvariant twist `γ'` in a basis `bC` of `^{coH} Γ`, with
`γ'(ω_i) = ∑_j γ^i_j ω_j` (`main.tex:573`). -/
noncomputable def twistMat (bC : Module.Basis ι K (leftCoinvariants K H Γ)) : Matrix ι ι K :=
  fun i j ↦ bC.repr (twist (R := K) (bC i)) j

/-- The matrix `(γ̄^i_j)` of the inverse coinvariant twist `γ'⁻¹` in a basis `bC` of `^{coH} Γ`,
with `γ'⁻¹(ω_i) = ∑_j γ̄^i_j ω_j` (`main.tex:573`). -/
noncomputable def twistInvMat (bC : Module.Basis ι K (leftCoinvariants K H Γ)) : Matrix ι ι K :=
  fun i j ↦ bC.repr (twistInv (R := K) (bC i)) j

/-- The structure functionals `f^i_j ∈ H'` defined by `ω_i ◁ h = ∑_j f^i_j(h) ω_j`
(`main.tex:571`). -/
noncomputable def structFunc (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) :
    HomDual K H :=
  ⟨(bC.coord j).comp ((hract (R := K)).comp
    (TensorProduct.mk K (leftCoinvariants K H Γ) H (bC i)))⟩

@[simp] theorem twistMat_apply (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) :
    twistMat bC i j = bC.repr (twist (R := K) (bC i)) j := by
  rfl

@[simp] theorem twistInvMat_apply (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) :
    twistInvMat bC i j = bC.repr (twistInv (R := K) (bC i)) j := by
  rfl

@[simp] theorem structFunc_apply (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι)
    (h : H) : structFunc bC i j h = bC.repr (hsmulRight K (bC i) h) j := by
  change (bC.coord j) (hract (R := K) (bC i ⊗ₜ[K] h)) = _
  rw [hract_tmul, Module.Basis.coord_apply]

/-- Unit evaluation (`main.tex:572`): `f^i_j(1) = γ^i_j`. -/
theorem structFunc_one (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) :
    structFunc bC i j (one (R := K) (A := H)) = twistMat bC i j := by
  rw [structFunc_apply, hsmulRight_one, twistMat_apply]

end StructureFunctionals

section FiniteSumHelpers

variable {K H Γ ι : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomHopfAlgebra K H]
  [AddCommGroup Γ] [Module K Γ] [LeftCovariantHopfFODC K H Γ]

private lemma bullet_sum (s : Finset ι) (f : ι → HomDual K H) (h : H) :
    bullet K (∑ i ∈ s, f i) h = ∑ i ∈ s, bullet K (f i) h := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_bullet]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_bullet, ih]

private lemma sum_hmul (s : Finset ι) (f : ι → H) (b : H) :
    hmul K (∑ i ∈ s, f i) b = ∑ i ∈ s, hmul K (f i) b := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_hmul]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_hmul, ih]

private lemma hmul_sum (a : H) (s : Finset ι) (f : ι → H) :
    hmul K a (∑ i ∈ s, f i) = ∑ i ∈ s, hmul K a (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hmul_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hmul_add, ih]

private lemma sum_hsmulLeft (s : Finset ι) (f : ι → H) (ρ : Γ) :
    hsmulLeft K (∑ i ∈ s, f i) ρ = ∑ i ∈ s, hsmulLeft K (f i) ρ := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_hsmulLeft]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_hsmulLeft, ih]

private lemma hsmulLeft_sum (h : H) (s : Finset ι) (f : ι → Γ) :
    hsmulLeft K h (∑ i ∈ s, f i) = ∑ i ∈ s, hsmulLeft K h (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hsmulLeft_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hsmulLeft_add, ih]

private lemma hsmulRight_sum (s : Finset ι) (f : ι → Γ) (h : H) :
    hsmulRight K (∑ i ∈ s, f i) h = ∑ i ∈ s, hsmulRight K (f i) h := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_hsmulRight]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_hsmulRight, ih]

private lemma bullet_twistInv_twistInv_eq (X : HomDual K H) (h : H) :
    bullet K X (twistInv (R := K) (twistInv (R := K) h)) =
      (TensorProduct.rid K H) ((TensorProduct.map LinearMap.id
        (X.toLinearMap.comp (twistInv (R := K) (M := H)).toLinearMap))
          (comul (R := K) (C := H) h)) := by
  have hct : ∀ x : H, comul (R := K) (C := H) (twistInv (R := K) x) =
      (TensorProduct.map (twistInv (R := K) (M := H)).toLinearMap
        (twistInv (R := K) (M := H)).toLinearMap) (comul (R := K) (C := H) x) := by
    intro x
    simpa [LinearMap.comp_apply, LinearEquiv.coe_coe] using
      DFunLike.congr_fun (comul_twistInv (R := K) (C := H)) x
  rw [bullet_def, hct, hct]
  generalize comul (R := K) (C := H) h = ch
  induction ch using TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply, TensorProduct.rid_tmul, twist_twistInv]
  | add _ _ hx hy => simp only [map_add, hx, hy]

end FiniteSumHelpers

section FiniteBasisStructure

variable {K H Γ ι : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomHopfAlgebra K H]
  [AddCommGroup Γ] [Module K Γ] [LeftCovariantHopfFODC K H Γ] [Fintype ι]

/-- Basis expansion of `γ'(ω_i)` (`main.tex:573`): `γ'(ω_i) = ∑_j γ^i_j ω_j`. -/
theorem twist_basis_eq_sum (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i : ι) :
    twist (R := K) (bC i) = ∑ j, twistMat bC i j • bC j := by
  conv_lhs => rw [← bC.sum_repr (twist (R := K) (bC i))]
  rfl

/-- Basis expansion of `γ'⁻¹(ω_i)` (`main.tex:573`): `γ'⁻¹(ω_i) = ∑_j γ̄^i_j ω_j`. -/
theorem twistInv_basis_eq_sum (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i : ι) :
    twistInv (R := K) (bC i) = ∑ j, twistInvMat bC i j • bC j := by
  conv_lhs => rw [← bC.sum_repr (twistInv (R := K) (bC i))]
  rfl

/-- Basis expansion of `ω_i ◁ h` (`main.tex:571`): `ω_i ◁ h = ∑_j f^i_j(h) ω_j`. -/
theorem hsmulRight_basis_eq_sum (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i : ι) (h : H) :
    hsmulRight K (bC i) h = ∑ j, structFunc bC i j h • bC j := by
  conv_lhs => rw [← bC.sum_repr (hsmulRight K (bC i) h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [structFunc_apply]

/-- Matrix inverse identity (`main.tex:573`): `(γ^i_j)(γ̄^j_k) = I`. -/
theorem twistMat_mul_twistInvMat [DecidableEq ι]
    (bC : Module.Basis ι K (leftCoinvariants K H Γ)) :
    twistMat bC * twistInvMat bC = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : bC i = ∑ j, twistMat bC i j • twistInv (R := K) (bC j) := by
    calc bC i = twistInv (R := K) (twist (R := K) (bC i)) := (twistInv_twist _).symm
      _ = twistInv (R := K) (∑ j, twistMat bC i j • bC j) := by rw [twist_basis_eq_sum]
      _ = ∑ j, twistMat bC i j • twistInv (R := K) (bC j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  have h2 := congrArg (bC.coord k) h1
  rw [Module.Basis.coord_apply, bC.repr_self, Finsupp.single_apply, map_sum] at h2
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← twistInvMat_apply] at h2
  exact h2.symm

/-- Matrix inverse identity (`main.tex:573`): `(γ̄^i_j)(γ^j_k) = I`. -/
theorem twistInvMat_mul_twistMat [DecidableEq ι]
    (bC : Module.Basis ι K (leftCoinvariants K H Γ)) :
    twistInvMat bC * twistMat bC = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : bC i = ∑ j, twistInvMat bC i j • twist (R := K) (bC j) := by
    calc bC i = twist (R := K) (twistInv (R := K) (bC i)) := (twist_twistInv _).symm
      _ = twist (R := K) (∑ j, twistInvMat bC i j • bC j) := by rw [twistInv_basis_eq_sum]
      _ = ∑ j, twistInvMat bC i j • twist (R := K) (bC j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  have h2 := congrArg (bC.coord k) h1
  rw [Module.Basis.coord_apply, bC.repr_self, Finsupp.single_apply, map_sum] at h2
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← twistMat_apply] at h2
  exact h2.symm

/-- Twisted structure functionals `f̄^i_j = ∑_p γ̄^i_p f^p_j` (`main.tex:578`). -/
noncomputable def barStructFunc (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) :
    HomDual K H :=
  ∑ p, twistInvMat bC i p • structFunc bC p j

/-- Definitional formula for `barStructFunc`. -/
theorem barStructFunc_def (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) :
    barStructFunc bC i j = ∑ p, twistInvMat bC i p • structFunc bC p j := by
  rfl

@[simp] theorem barStructFunc_apply (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι)
    (h : H) : barStructFunc bC i j h = ∑ p, twistInvMat bC i p * structFunc bC p j h := by
  rw [barStructFunc_def, HomDual.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [HomDual.smul_apply]

/-- Coordinate characterization of `barStructFunc`: `f̄^i_j(h)` is the `j`-th coordinate of
`γ'⁻¹(ω_i) ◁ h`. -/
theorem barStructFunc_eq_repr (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) (h : H) :
    barStructFunc bC i j h = bC.repr (hsmulRight K (twistInv (R := K) (bC i)) h) j := by
  have hsum : hsmulRight K (twistInv (R := K) (bC i)) h =
      ∑ p, twistInvMat bC i p • hsmulRight K (bC p) h := by
    rw [twistInv_basis_eq_sum]
    have hact : ∀ s : Finset ι,
        hsmulRight K (∑ p ∈ s, twistInvMat bC i p • bC p) h =
          ∑ p ∈ s, twistInvMat bC i p • hsmulRight K (bC p) h := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_hsmulRight,
          smul_hsmulRight, ih]
    exact hact Finset.univ
  have hcoord := congrArg (bC.coord j) hsum
  rw [Module.Basis.coord_apply, map_sum] at hcoord
  rw [hcoord, barStructFunc_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, structFunc_apply]

/-- Basis expansion of `γ'⁻¹(ω_i) ◁ h`: `γ'⁻¹(ω_i) ◁ h = ∑_j f̄^i_j(h) ω_j`. -/
theorem hsmulRight_twistInv_basis_eq_sum (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i : ι) (h : H) :
    hsmulRight K (twistInv (R := K) (bC i)) h = ∑ j, barStructFunc bC i j h • bC j := by
  conv_lhs => rw [← bC.sum_repr (hsmulRight K (twistInv (R := K) (bC i)) h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [barStructFunc_eq_repr]

/-- Product identity for structure functionals (`main.tex:572`):
`f^i_j(hg) = ∑_l f̄^i_l(h) f^l_j(α(g))`. -/
theorem structFunc_hmul (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) (h g : H) :
    structFunc bC i j (hmul K h g) =
      ∑ l, barStructFunc bC i l h * structFunc bC l j (twist (R := K) g) := by
  have h1 : hsmulRight K (bC i) (hmul K h g) =
      hsmulRight K (hsmulRight K (twistInv (R := K) (bC i)) h) (twist (R := K) g) := by
    rw [hsmulRight_hsmulRight, twist_twistInv, twistInv_twist]
  have h2 : hsmulRight K (hsmulRight K (twistInv (R := K) (bC i)) h) (twist (R := K) g) =
      ∑ l, barStructFunc bC i l h • hsmulRight K (bC l) (twist (R := K) g) := by
    rw [hsmulRight_twistInv_basis_eq_sum]
    have hact : ∀ s : Finset ι,
        hsmulRight K (∑ l ∈ s, barStructFunc bC i l h • bC l) (twist (R := K) g) =
          ∑ l ∈ s, barStructFunc bC i l h • hsmulRight K (bC l) (twist (R := K) g) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_hsmulRight,
          smul_hsmulRight, ih]
    exact hact Finset.univ
  have hcoord := congrArg (bC.coord j) (h1.trans h2)
  rw [Module.Basis.coord_apply, map_sum] at hcoord
  rw [structFunc_apply, hcoord]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, structFunc_apply]

private lemma sum_hsmulLeft_bullet_twistInv_twistInv (f : ι → HomDual K H)
    (v : ι → Γ) (h : H) :
    ∑ i, hsmulLeft K (bullet K (f i) (twistInv (R := K) (twistInv (R := K) h))) (v i) =
      (hlact (R := K) (A := H) (M := Γ))
        ((TensorProduct.map LinearMap.id
          (∑ i, ((f i).toLinearMap.comp (twistInv (R := K) (M := H)).toLinearMap).smulRight (v i)))
          (comul (R := K) (C := H) h)) := by
  simp_rw [bullet_twistInv_twistInv_eq]
  generalize comul (R := K) (C := H) h = ch
  induction ch using TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.sum_apply, LinearMap.smulRight_apply,
      hlact_tmul, hsmulLeft_sum, hsmulLeft_smul, smul_hsmulLeft]
  | add _ _ hx hy =>
    simp only [map_add, add_hsmulLeft, Finset.sum_add_distrib, hx, hy]

/-- Right action identity used in the proof of Proposition 4.7 (`main.tex:587`):
`ω_j · α⁻¹(g) = ∑_k (f̄^j_k • α⁻²(g)) · ω_k`. -/
theorem hsmulRight_basis_coe_twistInv
    (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (j : ι) (g : H) :
    hsmulRight K (bC j : Γ) (twistInv (R := K) g) =
      ∑ k, hsmulLeft K (bullet K (barStructFunc bC j k)
        (twistInv (R := K) (twistInv (R := K) g))) (bC k : Γ) := by
  rw [sum_hsmulLeft_bullet_twistInv_twistInv, coe_leftCoinvariants_hsmulRight_hopf]
  have hct : comul (R := K) (C := H) (twistInv (R := K) g) =
      (TensorProduct.map (twistInv (R := K) (M := H)).toLinearMap
        (twistInv (R := K) (M := H)).toLinearMap) (comul (R := K) (C := H) g) := by
    simpa [LinearMap.comp_apply, LinearEquiv.coe_coe] using
      DFunLike.congr_fun (comul_twistInv (R := K) (C := H)) g
  rw [hct]
  generalize comul (R := K) (C := H) g = cg
  induction cg using TensorProduct.inductionOn with
  | tmul g₁ g₂ =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply, twist_twistInv, Submodule.subtype_apply, TensorProduct.mk_apply,
      hract_tmul, hlact_tmul, LinearMap.sum_apply, LinearMap.smulRight_apply,
      HomDual.toLinearMap_apply]
    congr 1
    rw [hsmulRight_twistInv_basis_eq_sum]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma sum_hsmulLeft_basis_injective
    (bC : Module.Basis ι K (leftCoinvariants K H Γ)) {a a' : ι → H}
    (h : ∑ l, hsmulLeft K (a l) (bC l : Γ) = ∑ l, hsmulLeft K (a' l) (bC l : Γ)) (l : ι) :
    a l = a' l := by
  classical
  let _ : LeftCovariantBimodule K H Γ := leftCovariantBimoduleOfHopfFODC K H Γ
  have heq : equivLeftCoinvariants K H Γ (∑ m, a m ⊗ₜ[K] bC m) =
      equivLeftCoinvariants K H Γ (∑ m, a' m ⊗ₜ[K] bC m) := by
    simp only [map_sum, equivLeftCoinvariants_tmul, h]
  have hten : (∑ m, a m ⊗ₜ[K] bC m : H ⊗[K] leftCoinvariants K H Γ) =
      ∑ m, a' m ⊗ₜ[K] bC m :=
    (equivLeftCoinvariants K H Γ).injective heq
  have happ := congrArg
    (fun z ↦ (TensorProduct.rid K H) ((TensorProduct.map LinearMap.id (bC.coord l)) z)) hten
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, Module.Basis.coord_apply,
    bC.repr_self, Finsupp.single_apply, TensorProduct.rid_tmul, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
  exact happ

end FiniteBasisStructure

section Proposition47

variable {K H Γ ι : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomHopfAlgebra K H]
  [AddCommGroup Γ] [Module K Γ] [LeftCovariantHopfFODC K H Γ]

/-- In a dual pair of bases `(bT, bC)`, the `i`-th coordinate of any left coinvariant `u` is
`<X_i, u>`. -/
theorem repr_eq_tangentPairing [Finite ι] [DecidableEq ι]
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (u : leftCoinvariants K H Γ) (i : ι) :
    bC.repr u i = tangentPairing K H Γ (bT i) (u : Γ) := by
  have := Fintype.ofFinite ι
  have hu : (u : Γ) = ∑ j, bC.repr u j • (bC j : Γ) := by
    conv_lhs => rw [← bC.sum_repr u]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [hu, map_sum]
  simp only [map_smul, smul_eq_mul, hdual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

variable [Fintype ι] [DecidableEq ι]

/-- Dual basis expansion of `ω(h)` (`main.tex:581`): `ω(h) = ∑_i X_i(α⁻¹(h)) ω_i`. -/
theorem omega_eq_sum_tangent
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (h : H) :
    omega K H Γ h = ∑ i, (bT i).1 (twistInv (R := K) h) • bC i := by
  conv_lhs => rw [← bC.sum_repr (omega K H Γ h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [repr_eq_tangentPairing bT bC hdual, tangentPairing_omega]

/-- `Γ`-valued dual basis expansion of `ω(h)`: `ω_Γ(h) = ∑_i X_i(α⁻¹(h)) (ω_i : Γ)`. -/
theorem omegaVal_eq_sum_tangent
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (h : H) :
    omegaVal K H Γ h = ∑ i, (bT i).1 (twistInv (R := K) h) • (bC i : Γ) := by
  rw [← coe_omega, omega_eq_sum_tangent bT bC hdual]
  simp only [Submodule.coe_sum, SetLike.val_smul]

/-- Proposition 4.7, eq. (4.14) (`main.tex:576`, `\label{derivation-by-basis-of-tangent-space}`):
`dh = ∑_i (X_i • α⁻²(h)) · ω_i`. -/
theorem diff_eq_sum_bullet
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (h : H) :
    diff (R := K) (Γ := Γ) h =
      ∑ i, hsmulLeft K (bullet K (bT i).1
        (twistInv (R := K) (twistInv (R := K) h))) (bC i : Γ) := by
  rw [sum_hsmulLeft_bullet_twistInv_twistInv, diff_eq_hlact_omega]
  have hmap :
      (∑ i, ((bT i).1.toLinearMap.comp
          (twistInv (R := K) (M := H)).toLinearMap).smulRight (bC i : Γ)) = omegaVal K H Γ := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, HomDual.toLinearMap_apply]
    exact (omegaVal_eq_sum_tangent bT bC hdual x).symm
  rw [hmap]

/-- Intermediate `bullet`-action formula in the proof of Proposition 4.7 (`main.tex:592`):
`X_l • (hg) = α(h) ((∑_i γ^i_l X_i) • g) + ∑_j (X_j • h) ((∑_k γ^k_l f̄^j_k) • g)`. -/
theorem bullet_tangent_hmul
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (l : ι) (h g : H) :
    bullet K (bT l).1 (hmul K h g) =
      hmul K (twist (R := K) h) (bullet K (∑ i, twistMat bC i l • (bT i).1) g) +
        ∑ j, hmul K (bullet K (bT j).1 h)
          (bullet K (∑ k, twistMat bC k l • barStructFunc bC j k) g) := by
  let h' := twist (R := K) (twist (R := K) h)
  let g' := twist (R := K) (twist (R := K) g)
  have hh' : twistInv (R := K) (twistInv (R := K) h') = h := by simp [h']
  have hg' : twistInv (R := K) (twistInv (R := K) g') = g := by simp [g']
  have hhg' : twistInv (R := K) (twistInv (R := K) (hmul K h' g')) = hmul K h g := by
    rw [← hmul_twistInv, ← hmul_twistInv, hh', hg']
  have htw_h' : twistInv (R := K) h' = twist (R := K) h := by simp [h']
  have hterm1 : hsmulRight K (diff (R := K) (Γ := Γ) h') g' =
      ∑ m, hsmulLeft K (∑ j, hmul K (bullet K (bT j).1 h)
        (bullet K (∑ k, twistMat bC k m • barStructFunc bC j k) g)) (bC m : Γ) := by
    rw [diff_eq_sum_bullet bT bC hdual, hh', hsmulRight_sum]
    calc ∑ j, hsmulRight K (hsmulLeft K (bullet K (bT j).1 h) (bC j : Γ)) g'
        = ∑ j, hsmulLeft K (twist (R := K) (bullet K (bT j).1 h))
            (hsmulRight K (bC j : Γ) (twistInv (R := K) g')) := by
          refine Finset.sum_congr rfl fun j _ ↦ hsmulRight_hsmulLeft _ _ _
      _ = ∑ j, ∑ k, hsmulLeft K (hmul K (bullet K (bT j).1 h)
            (bullet K (barStructFunc bC j k) g)) (twist (R := K) (bC k : Γ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsmulRight_basis_coe_twistInv bC j g', hg', hsmulLeft_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hsmulLeft_hsmulLeft, twistInv_twist]
      _ = ∑ j, ∑ k, ∑ m, twistMat bC k m •
            hsmulLeft K (hmul K (bullet K (bT j).1 h)
              (bullet K (barStructFunc bC j k) g)) (bC m : Γ) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have htw : twist (R := K) (bC k : Γ) = ∑ m, twistMat bC k m • (bC m : Γ) := by
            rw [← twist_coe_subtype, twist_basis_eq_sum]
            simp only [Submodule.coe_sum, SetLike.val_smul]
          rw [htw, hsmulLeft_sum]
          refine Finset.sum_congr rfl fun m _ ↦ hsmulLeft_smul _ _ _
      _ = ∑ m, hsmulLeft K (∑ j, hmul K (bullet K (bT j).1 h)
            (bullet K (∑ k, twistMat bC k m • barStructFunc bC j k) g)) (bC m : Γ) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [sum_hsmulLeft, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [bullet_sum, hmul_sum, sum_hsmulLeft]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_bullet, hmul_smul, smul_hsmulLeft]
  have hterm2 : hsmulLeft K h' (diff (R := K) (Γ := Γ) g') =
      ∑ m, hsmulLeft K (hmul K (twist (R := K) h)
        (bullet K (∑ i, twistMat bC i m • (bT i).1) g)) (bC m : Γ) := by
    rw [diff_eq_sum_bullet bT bC hdual, hg', hsmulLeft_sum]
    calc ∑ i, hsmulLeft K h' (hsmulLeft K (bullet K (bT i).1 g) (bC i : Γ))
        = ∑ i, hsmulLeft K (hmul K (twist (R := K) h) (bullet K (bT i).1 g))
            (twist (R := K) (bC i : Γ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsmulLeft_hsmulLeft, htw_h']
      _ = ∑ i, ∑ m, twistMat bC i m •
            hsmulLeft K (hmul K (twist (R := K) h) (bullet K (bT i).1 g)) (bC m : Γ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have htw : twist (R := K) (bC i : Γ) = ∑ m, twistMat bC i m • (bC m : Γ) := by
            rw [← twist_coe_subtype, twist_basis_eq_sum]
            simp only [Submodule.coe_sum, SetLike.val_smul]
          rw [htw, hsmulLeft_sum]
          refine Finset.sum_congr rfl fun m _ ↦ hsmulLeft_smul _ _ _
      _ = ∑ m, hsmulLeft K (hmul K (twist (R := K) h)
            (bullet K (∑ i, twistMat bC i m • (bT i).1) g)) (bC m : Γ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [bullet_sum, hmul_sum, sum_hsmulLeft]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_bullet, hmul_smul, smul_hsmulLeft]
  have hdiff : ∑ m, hsmulLeft K (bullet K (bT m).1 (hmul K h g)) (bC m : Γ) =
      ∑ m, hsmulLeft K (hmul K (twist (R := K) h)
        (bullet K (∑ i, twistMat bC i m • (bT i).1) g) +
        ∑ j, hmul K (bullet K (bT j).1 h)
          (bullet K (∑ k, twistMat bC k m • barStructFunc bC j k) g)) (bC m : Γ) := by
    calc ∑ m, hsmulLeft K (bullet K (bT m).1 (hmul K h g)) (bC m : Γ)
        = diff (R := K) (Γ := Γ) (hmul K h' g') := by
          rw [diff_eq_sum_bullet bT bC hdual, hhg']
      _ = hsmulLeft K h' (diff (R := K) (Γ := Γ) g') +
            hsmulRight K (diff (R := K) (Γ := Γ) h') g' := diff_hmul_apply h' g'
      _ = _ := by
          rw [hterm1, hterm2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ (add_hsmulLeft _ _ _).symm
  exact sum_hsmulLeft_basis_injective bC hdiff l

/-- Proposition 4.7, eq. (4.15) (`main.tex:577`, `\label{action-of-tangents-on-product}`):
`X_l(hg) = ε(h) (∑_i γ^i_l X_i)(g) + ∑_j X_j(h) (∑_k γ^k_l f̄^j_k)(g)`. -/
theorem tangent_hmul
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (l : ι) (h g : H) :
    (bT l).1 (hmul K h g) =
      counit (R := K) (C := H) h * (∑ i, twistMat bC i l • (bT i).1) g +
        ∑ j, (bT j).1 h * (∑ k, twistMat bC k l • barStructFunc bC j k) g := by
  have h1 := congrArg (counit (R := K) (C := H)) (bullet_tangent_hmul bT bC hdual l h g)
  rw [counit_bullet, map_add, counit_hmul_apply, counit_twist_apply, counit_bullet, map_sum] at h1
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [counit_hmul_apply, counit_bullet, counit_bullet]

end Proposition47

/-! ### 4. Membership and coproducts in the dual Hom-Hopf algebra `FiniteDual K H` -/

section FiniteDualMembership

variable {K H Γ ι : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomHopfAlgebra K H]
  [AddCommGroup Γ] [Module K Γ] [LeftCovariantHopfFODC K H Γ]

/-- Every structure functional `f^i_j` lies in the finite dual `H^∘` (`main.tex:617`). -/
theorem structFunc_mem_finiteDual [Finite ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) : structFunc bC i j ∈ finiteDualSubmodule K H := by
  have := Fintype.ofFinite ι
  rw [mem_finiteDualSubmodule, isFiniteDualPred_def]
  refine ⟨∑ l, barStructFunc bC i l ⊗ₜ[K] twistInv (R := K) (structFunc bC l j), fun h g ↦ ?_⟩
  rw [map_sum, HomDual.sum_apply, structFunc_hmul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dualTensorMap_tmul_apply, HomDual.twistInv_apply]

/-- Structure functional `f^i_j` viewed as an element of the dual Hom-Hopf algebra
`FiniteDual K H`. -/
noncomputable def structFuncFD [Finite ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) : FiniteDual K H :=
  ⟨structFunc bC i j, structFunc_mem_finiteDual bC i j⟩

@[simp] theorem structFuncFD_apply [Finite ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) (h : H) : structFuncFD bC i j h = structFunc bC i j h := by
  rfl

theorem val_structFuncFD [Finite ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) :
    (structFuncFD bC i j).val = structFunc bC i j := by
  rfl

theorem counit_structFuncFD [Finite ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) : counit (R := K) (structFuncFD bC i j) = twistMat bC i j := by
  rw [FiniteDual.counit_apply, structFuncFD_apply, structFunc_one]

/-- Every twisted structure functional `f̄^i_j` lies in the finite dual `H^∘`. -/
theorem barStructFunc_mem_finiteDual [Fintype ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) : barStructFunc bC i j ∈ finiteDualSubmodule K H := by
  rw [barStructFunc_def]
  exact Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (structFunc_mem_finiteDual bC p j)

/-- Twisted structure functional `f̄^i_j` viewed as an element of `FiniteDual K H`. -/
noncomputable def barStructFuncFD [Fintype ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) : FiniteDual K H :=
  ⟨barStructFunc bC i j, barStructFunc_mem_finiteDual bC i j⟩

@[simp] theorem barStructFuncFD_apply [Fintype ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) (h : H) : barStructFuncFD bC i j h = barStructFunc bC i j h := by
  rfl

theorem val_barStructFuncFD [Fintype ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) : (barStructFuncFD bC i j).val = barStructFunc bC i j := by
  rfl

theorem barStructFuncFD_eq_sum [Fintype ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (i j : ι) : barStructFuncFD bC i j = ∑ p, twistInvMat bC i p • structFuncFD bC p j := by
  apply FiniteDual.ext
  intro h
  rw [barStructFuncFD_apply, barStructFunc_apply, FiniteDual.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [FiniteDual.smul_apply, structFuncFD_apply]

/-- Coproduct of structure functionals in `H^∘` (`main.tex:619`, eq. (4.16)):
`Δ(f^i_j) = ∑_l f̄^i_l ⊗ (f^l_j ∘ α) = ∑_l f̄^i_l ⊗ ᾱ⁻¹(f^l_j)`. -/
theorem comul_structFuncFD [Fintype ι] (bC : Module.Basis ι K (leftCoinvariants K H Γ)) (i j : ι) :
    comul (R := K) (structFuncFD bC i j) =
      ∑ l, barStructFuncFD bC i l ⊗ₜ[K] twistInv (R := K) (structFuncFD bC l j) := by
  rw [FiniteDual.comul_eq_iff]
  intro h g
  rw [structFuncFD_apply, structFunc_hmul, map_sum, HomDual.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [FiniteDual.tensorMap_tmul_apply, barStructFuncFD_apply, FiniteDual.twistInv_apply,
    structFuncFD_apply]

/-- Every tangent basis functional `X_l` lies in the finite dual `H^∘` (`main.tex:617`). -/
theorem tangent_mem_finiteDual [Finite ι] [DecidableEq ι]
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (l : ι) :
    (bT l).1 ∈ finiteDualSubmodule K H := by
  have := Fintype.ofFinite ι
  rw [mem_finiteDualSubmodule, isFiniteDualPred_def]
  refine ⟨(one (R := K) : HomDual K H) ⊗ₜ[K] (∑ i, twistMat bC i l • (bT i).1) +
      ∑ j, (bT j).1 ⊗ₜ[K] (∑ k, twistMat bC k l • barStructFunc bC j k), fun h g ↦ ?_⟩
  rw [tangent_hmul bT bC hdual l h g, map_add, HomDual.add_apply, dualTensorMap_tmul_apply,
    HomDual.one_apply, map_sum]
  congr 1
  rw [HomDual.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dualTensorMap_tmul_apply]

/-- When `𝒯_Γ` and `^{coH} Γ` admit finite dual bases, every `X ∈ 𝒯_Γ` belongs to `H^∘`. -/
theorem mem_finiteDual_of_mem_quantumHomTangentSpace [Finite ι] [DecidableEq ι]
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (X : quantumHomTangentSpace K H Γ) :
    X.1 ∈ finiteDualSubmodule K H := by
  have := Fintype.ofFinite ι
  have hX : X.1 = ∑ l, bT.repr X l • (bT l).1 := by
    conv_lhs => rw [← bT.sum_repr X]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [hX]
  exact Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (tangent_mem_finiteDual bT bC hdual l)

/-- Tangent basis functional `X_l` viewed as an element of the dual Hom-Hopf algebra
`FiniteDual K H`. -/
noncomputable def tangentFD [Finite ι] [DecidableEq ι]
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (l : ι) : FiniteDual K H :=
  ⟨(bT l).1, tangent_mem_finiteDual bT bC hdual l⟩

@[simp] theorem tangentFD_apply [Finite ι] [DecidableEq ι]
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (l : ι) (h : H) :
    tangentFD bT bC hdual l h = (bT l).1 h := by
  rfl

theorem val_tangentFD [Finite ι] [DecidableEq ι]
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (l : ι) :
    (tangentFD bT bC hdual l).val = (bT l).1 := by
  rfl

theorem counit_tangentFD [Finite ι] [DecidableEq ι]
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (l : ι) :
    counit (R := K) (tangentFD bT bC hdual l) = 0 := by
  rw [FiniteDual.counit_apply, tangentFD_apply, quantumHomTangentSpace_one]

/-- Repaired coproduct of tangent basis functionals in `H^∘` (eq. (4.17), repairing the index
transposition `γ^l_i` in the second term of `main.tex:620`):
`Δ(X_l) = ∑_j X_j ⊗ (∑_k γ^k_l f̄^j_k) + ε ⊗ (∑_i γ^i_l X_i)`. -/
theorem comul_tangentFD [Fintype ι] [DecidableEq ι]
    (bT : Module.Basis ι K (quantumHomTangentSpace K H Γ))
    (bC : Module.Basis ι K (leftCoinvariants K H Γ))
    (hdual : ∀ i j, tangentPairing K H Γ (bT i) (bC j : Γ) = if i = j then 1 else 0)
    (l : ι) :
    comul (R := K) (tangentFD bT bC hdual l) =
      ∑ j, tangentFD bT bC hdual j ⊗ₜ[K]
          (∑ k, twistMat bC k l • barStructFuncFD bC j k) +
        (one (R := K) : FiniteDual K H) ⊗ₜ[K]
          (∑ i, twistMat bC i l • tangentFD bT bC hdual i) := by
  rw [FiniteDual.comul_eq_iff]
  intro h g
  rw [tangentFD_apply, tangent_hmul bT bC hdual l h g, map_add, HomDual.add_apply, map_sum,
    FiniteDual.tensorMap_tmul_apply, FiniteDual.one_apply, add_comm]
  congr 1
  · rw [HomDual.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [FiniteDual.tensorMap_tmul_apply, tangentFD_apply, FiniteDual.sum_apply, HomDual.sum_apply]
    congr 1
  · rw [FiniteDual.sum_apply, HomDual.sum_apply]
    congr 1

end FiniteDualMembership

end Papers.arxiv_1905_10639
