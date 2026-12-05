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

public import PaperLib.Algebra.MonoidalHomHopf.WoronowiczBraiding
public import Papers.arxiv_1905_10639.BicovariantFODCQuotients
public import Papers.arxiv_1905_10639.QuantumHomTangentSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Quantum Monoidal Hom-Lie Algebra of a Bicovariant Hom-FODC

Section 5.3 ("Quantum Monoidal Hom-Lie Algebra") of Serkan Karaçuha, *Covariant Differential
Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`):

1. **Quantum Hom-Lie bracket (eq. (5.19))**: `homLieBracket` and `homLieBracketMap` on
   `quantumHomTangentSpace R H Γ`, defined by `[X, Y](h) = (X ⊗ Y)(Ad_R(h))`, together with
   closure in `𝒯_Γ` and Hom-linearity (`isHomMap_homLieBracketMap`).
2. **Second-order pairing and Woronowicz braiding on `Γ ⊗_H Γ` (eqs. (5.20)–(5.21))**:
   `coinvPairForm`, `pairForm`, `fodcBraiding`, `fodcCoinvBraiding`, and the explicit braiding
   formula on `ω(h) ⊗_H ω(g)` (`fodcBraiding_omegaVal_tmul`, `fodcCoinvBraiding_omega_tmul`).
3. **Transpose braiding `B^t` and inclusion `𝒯_Γ ↪ H^∘`**:
   `finite_leftCoinvariants_of_finite_tangent`, `coinvPairFormEquiv`, `transposeBraiding`,
   `coinvPairForm_transposeBraiding`, `pairForm_transposeBraiding`, `isHomMap_transposeBraiding`,
   `tangentToFiniteDual`, and the explicit dual formula `transposeBraiding_in_finiteDual`.
4. **Theorem 5.8 and Remark 5.9**:
   - Part (1): `[X, Y] = adRight X Y = X Y - m_{H^∘}(B^t(X ⊗ Y))`
     (`homLieBracket_eq_adRight`, `homLieBracket_eq_hmul_sub_mul_transposeBraiding`).
   - Part (2): quantum antisymmetry (`homLieBracketMap_eq_zero_of_transposeBraiding_fixed`,
     `sum_homLieBracket_eq_zero_of_transposeBraiding_fixed`).
   - Part (3) (repaired): quantum Hom-Jacobi identity (`homLieBracket_jacobi_repaired`,
     `homLieBracket_jacobi_sum_repaired`, `homLieBracket_jacobi_twistInv`).
   - Remark 5.9: flip braiding specialization yielding commutator bracket, antisymmetry, and
     the Hom-Jacobi identity (`homLieBracket_homJacobi_of_braiding_eq_comm`).

## Source correspondence

- `main.tex` (`arXiv:1905.10639v1`), Section 5.3 (lines 720–824):
  - Lines 724–733 (eq. (5.19)): `homLieBracket`, `homLieBracketMap`, `homLieBracket_apply`,
    `homLieBracket_twist`, `isHomMap_homLieBracketMap`.
  - Lines 735–746 (eqs. (5.20)–(5.21)): `coinvPairForm`, `pairForm`, `pairForm_unique`,
    `fodcBraiding`, `fodcCoinvBraiding`, `fodcBraiding_omegaVal_tmul`,
    `fodcCoinvBraiding_omega_tmul`.
  - Lines 747–751: `finite_leftCoinvariants_of_finite_tangent`, `coinvPairFormEquiv`,
    `transposeBraiding`, `pairForm_transposeBraiding`, `isHomMap_transposeBraiding`,
    `tangentToFiniteDual`.
  - Lines 752–810 (Theorem 5.8): `transposeBraiding_in_finiteDual`, `homLieBracket_eq_adRight`,
    `homLieBracket_eq_hmul_sub_mul_transposeBraiding`,
    `homLieBracketMap_eq_zero_of_transposeBraiding_fixed`,
    `sum_homLieBracket_eq_zero_of_transposeBraiding_fixed`,
    `homLieBracket_jacobi_repaired`, `homLieBracket_jacobi_sum_repaired`,
    `homLieBracket_jacobi_twistInv`.
  - Lines 812–823 (Remark 5.9): `transposeBraiding_eq_comm_of_braiding_eq_comm`,
    `homLieBracket_eq_commutator_of_braiding_eq_comm`,
    `homLieBracket_antisymm_of_braiding_eq_comm`,
    `homLieBracket_homJacobi_of_braiding_eq_comm`.

## Formalization notes

- **Theorem 5.8(3) (`main.tex:756, 804–808`, repaired)**: In the proof at `main.tex:804`, the
  expansion of `B^t(Y ⊗ τ⁻¹(Z))` is written as `∑_i τ⁻¹(Z_i) ⊗ Y_i` from `B^t(Y ⊗ Z) = ∑_i Z_i ⊗
  Y_i`. Because `B^t` commutes with `τ⁻¹ ⊗ τ⁻¹` rather than `id ⊗ τ⁻¹`, the literal identity
  `[τ(X), [Y, τ⁻¹(Z)]] = [[X, Y], Z] - ∑_i [[X, τ⁻¹(Z_i)], τ(Y_i)]` fails when `τ ≠ id` and `H`
  is non-cocommutative (refuted in `Counterexamples.lean`). The sharp repaired identities proved
  here are `[τ(X), [Y, Z]] = [[X, Y], τ(Z)] - ∑_i [[X, Z_i], τ(Y_i)]` for
  `B^t(Y ⊗ Z) = ∑_i Z_i ⊗ Y_i` (`homLieBracket_jacobi_repaired`,
  `homLieBracket_jacobi_sum_repaired`), equivalently
  `[τ(X), [Y, τ⁻¹(Z)]] = [[X, Y], Z] - ∑_j [[X, U_j], τ(V_j)]` for
  `B^t(Y ⊗ τ⁻¹(Z)) = ∑_j U_j ⊗ V_j` (`homLieBracket_jacobi_twistInv`).
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-! ### 1. Quantum Hom-Lie bracket (eq. (5.19)) -/

section HomLieBracket

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [BicovariantHopfFODC R H Γ]

private def rawBracketDual (X Y : HomDual R H) : HomDual R H :=
  ⟨((TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map X.toLinearMap Y.toLinearMap)).comp (adRightCoact R H)⟩

private lemma rawBracketDual_apply (X Y : HomDual R H) (h : H) :
    rawBracketDual X Y h =
      (TensorProduct.lid R R)
        ((TensorProduct.map X.toLinearMap Y.toLinearMap) (adRightCoact R H h)) :=
  rfl

private lemma rawBracketDual_mem_tangent (X Y : quantumHomTangentSpace R H Γ) :
    rawBracketDual X.1 Y.1 ∈ quantumHomTangentSpace R H Γ := by
  rw [mem_quantumHomTangentSpace_iff]
  refine ⟨?_, fun h hh ↦ ?_⟩
  · rw [rawBracketDual_apply, adRightCoact_one, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      HomDual.toLinearMap_apply, HomDual.toLinearMap_apply, smul_eq_mul,
      quantumHomTangentSpace_one, zero_mul]
  · rw [rawBracketDual_apply]
    obtain ⟨w, hw⟩ := adRightCoact_mem_range_of_bicovariant (R := R) (H := H) (Γ := Γ) hh
    rw [← hw]; clear hw
    induction w using TensorProduct.inductionOn with
    | tmul r k =>
      simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
        TensorProduct.lid_tmul, HomDual.toLinearMap_apply, smul_eq_mul,
        quantumHomTangentSpace_apply_of_mem X r.2, zero_mul]
    | add _ _ hx hy => simp only [map_add, hx, hy, add_zero]

variable (R H Γ) in
/-- The quantum Hom-Lie bracket `[X, Y](h) = (X ⊗ Y)(Ad_R(h))` on `𝒯_Γ` (`main.tex:725`,
eq. (5.19)). -/
def homLieBracket (X Y : quantumHomTangentSpace R H Γ) : quantumHomTangentSpace R H Γ :=
  ⟨rawBracketDual X.1 Y.1, rawBracketDual_mem_tangent X Y⟩

/-- Evaluation of `[X, Y]` on `h ∈ H` (`main.tex:725`): `[X, Y](h) = (X ⊗ Y)(Ad_R(h))`. -/
@[simp] theorem homLieBracket_apply (X Y : quantumHomTangentSpace R H Γ) (h : H) :
    (homLieBracket R H Γ X Y).1 h =
      (TensorProduct.lid R R)
        ((TensorProduct.map X.1.toLinearMap Y.1.toLinearMap) (adRightCoact R H h)) := by
  rfl

@[simp] theorem homLieBracket_add_left (X₁ X₂ Y : quantumHomTangentSpace R H Γ) :
    homLieBracket R H Γ (X₁ + X₂) Y = homLieBracket R H Γ X₁ Y + homLieBracket R H Γ X₂ Y := by
  apply Subtype.ext; apply HomDual.ext; intro h
  simp only [homLieBracket_apply, Submodule.coe_add, HomDual.add_apply, HomDual.toLinearMap_add,
    TensorProduct.map_add_left, LinearMap.add_apply, map_add]

@[simp] theorem homLieBracket_add_right (X Y₁ Y₂ : quantumHomTangentSpace R H Γ) :
    homLieBracket R H Γ X (Y₁ + Y₂) = homLieBracket R H Γ X Y₁ + homLieBracket R H Γ X Y₂ := by
  apply Subtype.ext; apply HomDual.ext; intro h
  simp only [homLieBracket_apply, Submodule.coe_add, HomDual.add_apply, HomDual.toLinearMap_add,
    TensorProduct.map_add_right, LinearMap.add_apply, map_add]

@[simp] theorem homLieBracket_smul_left (r : R) (X Y : quantumHomTangentSpace R H Γ) :
    homLieBracket R H Γ (r • X) Y = r • homLieBracket R H Γ X Y := by
  apply Subtype.ext; apply HomDual.ext; intro h
  simp only [homLieBracket_apply, SetLike.val_smul, HomDual.smul_apply, HomDual.toLinearMap_smul,
    TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, smul_eq_mul]

@[simp] theorem homLieBracket_smul_right (r : R) (X Y : quantumHomTangentSpace R H Γ) :
    homLieBracket R H Γ X (r • Y) = r • homLieBracket R H Γ X Y := by
  apply Subtype.ext; apply HomDual.ext; intro h
  simp only [homLieBracket_apply, SetLike.val_smul, HomDual.smul_apply, HomDual.toLinearMap_smul,
    TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, smul_eq_mul]

@[simp] theorem homLieBracket_zero_left (Y : quantumHomTangentSpace R H Γ) :
    homLieBracket R H Γ 0 Y = 0 := by
  simpa using homLieBracket_smul_left (0 : R) (0 : quantumHomTangentSpace R H Γ) Y

@[simp] theorem homLieBracket_zero_right (X : quantumHomTangentSpace R H Γ) :
    homLieBracket R H Γ X 0 = 0 := by
  simpa using homLieBracket_smul_right (0 : R) X (0 : quantumHomTangentSpace R H Γ)

variable (R H Γ) in
/-- Bundled `R`-linear bracket map `[-, -] : 𝒯_Γ ⊗[R] 𝒯_Γ →ₗ[R] 𝒯_Γ` (`main.tex:724`). -/
def homLieBracketMap :
    quantumHomTangentSpace R H Γ ⊗[R] quantumHomTangentSpace R H Γ →ₗ[R]
      quantumHomTangentSpace R H Γ :=
  TensorProduct.lift <| LinearMap.mk₂ R (homLieBracket R H Γ)
    (fun _ _ _ ↦ homLieBracket_add_left _ _ _)
    (fun _ _ _ ↦ homLieBracket_smul_left _ _ _)
    (fun _ _ _ ↦ homLieBracket_add_right _ _ _)
    (fun _ _ _ ↦ homLieBracket_smul_right _ _ _)

@[simp] theorem homLieBracketMap_tmul (X Y : quantumHomTangentSpace R H Γ) :
    homLieBracketMap R H Γ (X ⊗ₜ[R] Y) = homLieBracket R H Γ X Y := by
  rfl

/-- Hom-linearity of the quantum Hom-Lie bracket (`main.tex:728-733`):
`[τ(X), τ(Y)] = τ([X, Y])`. -/
@[simp] theorem homLieBracket_twist (X Y : quantumHomTangentSpace R H Γ) :
    homLieBracket R H Γ (twist (R := R) X) (twist (R := R) Y) =
      twist (R := R) (homLieBracket R H Γ X Y) := by
  apply Subtype.ext; apply HomDual.ext; intro h
  rw [homLieBracket_apply, twist_quantumHomTangentSpace_apply, homLieBracket_apply]
  have htw : adRightCoact R H (twistInv (R := R) h) =
      twistInv (R := R) (adRightCoact R H h) :=
    (isHomMap_adRightCoact (R := R) (H := H)).map_twistInv h
  rw [htw]
  generalize adRightCoact R H h = w
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Inverse-twist equivariance of the quantum Hom-Lie bracket:
`[τ⁻¹(X), τ⁻¹(Y)] = τ⁻¹([X, Y])`. -/
@[simp] theorem homLieBracket_twistInv (X Y : quantumHomTangentSpace R H Γ) :
    homLieBracket R H Γ (twistInv (R := R) X) (twistInv (R := R) Y) =
      twistInv (R := R) (homLieBracket R H Γ X Y) := by
  apply (twist (R := R) (M := quantumHomTangentSpace R H Γ)).injective
  rw [← homLieBracket_twist, twist_twistInv, twist_twistInv, twist_twistInv]

/-- The bracket `homLieBracketMap` is a morphism in `ℋ(ℳ_R)` (`main.tex:733`). -/
theorem isHomMap_homLieBracketMap : IsHomMap (homLieBracketMap R H Γ) := by
  rw [isHomMap_def]
  apply TensorProduct.ext'
  intro X Y
  simp

end HomLieBracket

/-! ### 2. Second-order pairing `<·, ·>_2` and Woronowicz braiding on `Γ ⊗_H Γ` -/

section SecondOrderPairingAndBraiding

variable (R H Γ : Type*) [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [BicovariantHopfFODC R H Γ]

/-- Left coinvariants of `Γ ⊗_H Γ` equipped with the induced bicovariant Hom-bimodule structure
from `bicovariantBimoduleOfHopfFODC R H Γ`. -/
abbrev FODCBalancedLeftCoinv : Type _ :=
  let _ : LeftCovariantBimodule R H Γ := leftCovariantBimoduleOfHopfFODC R H Γ
  leftCoinvariants R H (BalancedTensor R H Γ Γ)

/-- Canonical linear equivalence `^{coH}(Γ ⊗_H Γ) ≃ₗ[R] ^{coH} Γ ⊗[R] ^{coH} Γ`. -/
def fodcBalancedCoinvEquiv :
    FODCBalancedLeftCoinv R H Γ ≃ₗ[R]
      leftCoinvariants R H Γ ⊗[R] leftCoinvariants R H Γ :=
  @leftCoinvariantsBalancedTensorEquiv R H Γ Γ _ _ _ _ _ _
    (leftCovariantBimoduleOfHopfFODC R H Γ) _ _ (leftCovariantBimoduleOfHopfFODC R H Γ)

/-- Woronowicz braiding `B : Γ ⊗_H Γ →ₗ[R] Γ ⊗_H Γ` on a bicovariant `(H, α)`-Hom-FODC
(`main.tex:739`). -/
def fodcBraiding : BalancedTensor R H Γ Γ →ₗ[R] BalancedTensor R H Γ Γ :=
  @woronowiczBraiding R H Γ Γ _ _ _ _ _ _ (bicovariantBimoduleOfHopfFODC R H Γ) _ _
    (bicovariantBimoduleOfHopfFODC R H Γ)

/-- Woronowicz braiding restricted to `^{coH} Γ ⊗[R] ^{coH} Γ`. -/
def fodcCoinvBraiding :
    leftCoinvariants R H Γ ⊗[R] leftCoinvariants R H Γ →ₗ[R]
      leftCoinvariants R H Γ ⊗[R] leftCoinvariants R H Γ :=
  @woronowiczBraidingCoinv R H Γ Γ _ _ _ _ _ _ (bicovariantBimoduleOfHopfFODC R H Γ) _ _
    (bicovariantBimoduleOfHopfFODC R H Γ)

/-- Woronowicz braiding restricted to `^{coH}(Γ ⊗_H Γ)`. -/
def fodcBalancedCoinvBraiding :
    FODCBalancedLeftCoinv R H Γ →ₗ[R] FODCBalancedLeftCoinv R H Γ :=
  @woronowiczBraidingLeftCoinvariants R H Γ Γ _ _ _ _ _ _ (bicovariantBimoduleOfHopfFODC R H Γ)
    _ _ (bicovariantBimoduleOfHopfFODC R H Γ)

/-- Second-order bilinear pairing on `(𝒯_Γ ⊗ 𝒯_Γ) × (^{coH} Γ ⊗ ^{coH} Γ)` given by
`⟨X ⊗ Y, u ⊗ v⟩ = ⟨X, u⟩ ⟨Y, v⟩`. -/
noncomputable def coinvPairForm :
    (quantumHomTangentSpace R H Γ ⊗[R] quantumHomTangentSpace R H Γ) →ₗ[R]
      (leftCoinvariants R H Γ ⊗[R] leftCoinvariants R H Γ) →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun X Y ↦ (TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map
        ((tangentPairing R H Γ X).comp (leftCoinvariants R H Γ).subtype)
        ((tangentPairing R H Γ Y).comp (leftCoinvariants R H Γ).subtype)))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_left_comm])

/-- Second-order bilinear pairing `<·, ·>_2 : (𝒯_Γ ⊗ 𝒯_Γ) × ^{coH}(Γ ⊗_H Γ) → R`
(`main.tex:735-738`, eq. (5.20)). -/
noncomputable def pairForm :
    (quantumHomTangentSpace R H Γ ⊗[R] quantumHomTangentSpace R H Γ) →ₗ[R]
      FODCBalancedLeftCoinv R H Γ →ₗ[R] R :=
  (LinearMap.lcomp R R (fodcBalancedCoinvEquiv R H Γ).toLinearMap).comp (coinvPairForm R H Γ)

end SecondOrderPairingAndBraiding

section PairingAndBraidingAPI

variable {R H Γ : Type*} [CommRing R] [AddCommGroup H] [Module R H] [MonoidalHomHopfAlgebra R H]
  [AddCommGroup Γ] [Module R Γ] [BicovariantHopfFODC R H Γ]

@[simp] theorem coinvPairForm_tmul (X Y : quantumHomTangentSpace R H Γ)
    (u v : leftCoinvariants R H Γ) :
    coinvPairForm R H Γ (X ⊗ₜ[R] Y) (u ⊗ₜ[R] v) =
      tangentPairing R H Γ X (u : Γ) * tangentPairing R H Γ Y (v : Γ) := by
  simp [coinvPairForm]

@[simp] theorem pairForm_apply (z : quantumHomTangentSpace R H Γ ⊗[R] quantumHomTangentSpace R H Γ)
    (w : FODCBalancedLeftCoinv R H Γ) :
    pairForm R H Γ z w = coinvPairForm R H Γ z (fodcBalancedCoinvEquiv R H Γ w) := by
  rfl

/-- Evaluation of `<·, ·>_2` on pure tensors (`main.tex:737`, eq. (5.20)):
`<X ⊗ Y, u ⊗_H v>_2 = <X, u> <Y, v>`. -/
theorem pairForm_tmul (X Y : quantumHomTangentSpace R H Γ)
    (u v : leftCoinvariants R H Γ) :
    pairForm R H Γ (X ⊗ₜ[R] Y) ((fodcBalancedCoinvEquiv R H Γ).symm (u ⊗ₜ[R] v)) =
      tangentPairing R H Γ X (u : Γ) * tangentPairing R H Γ Y (v : Γ) := by
  simp

/-- Uniqueness of `<·, ·>_2` (`main.tex:735-737`): any bilinear form on
`(𝒯_Γ ⊗ 𝒯_Γ) × ^{coH}(Γ ⊗_H Γ)` satisfying `B (X ⊗ Y) (u ⊗_H v) = <X, u> <Y, v>` equals
`pairForm`. -/
theorem pairForm_unique
    (B : (quantumHomTangentSpace R H Γ ⊗[R] quantumHomTangentSpace R H Γ) →ₗ[R]
      FODCBalancedLeftCoinv R H Γ →ₗ[R] R)
    (hB : ∀ (X Y : quantumHomTangentSpace R H Γ) (u v : leftCoinvariants R H Γ),
      B (X ⊗ₜ[R] Y) ((fodcBalancedCoinvEquiv R H Γ).symm (u ⊗ₜ[R] v)) =
        tangentPairing R H Γ X (u : Γ) * tangentPairing R H Γ Y (v : Γ)) :
    B = pairForm R H Γ := by
  apply TensorProduct.ext'
  intro X Y
  ext w
  rw [← (fodcBalancedCoinvEquiv R H Γ).symm_apply_apply w]
  generalize fodcBalancedCoinvEquiv R H Γ w = uv
  induction uv using TensorProduct.inductionOn with
  | tmul u v =>
    rw [hB, pairForm_tmul]
  | add _ _ hx hy =>
    simp only [map_add, hx, hy]

/-- Twist invariance of `coinvPairForm`: `<(τ ⊗ τ)(z), (γ ⊗ γ)(w)> = <z, w>`. -/
@[simp] theorem coinvPairForm_twist
    (z : quantumHomTangentSpace R H Γ ⊗[R] quantumHomTangentSpace R H Γ)
    (w : leftCoinvariants R H Γ ⊗[R] leftCoinvariants R H Γ) :
    coinvPairForm R H Γ (twist (R := R) z) (twist (R := R) w) = coinvPairForm R H Γ z w := by
  induction z using TensorProduct.inductionOn with
  | tmul X Y =>
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      simp [twist_coe_subtype]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Inverse-twist invariance of `coinvPairForm`. -/
@[simp] theorem coinvPairForm_twistInv
    (z : quantumHomTangentSpace R H Γ ⊗[R] quantumHomTangentSpace R H Γ)
    (w : leftCoinvariants R H Γ ⊗[R] leftCoinvariants R H Γ) :
    coinvPairForm R H Γ (twistInv (R := R) z) (twistInv (R := R) w) = coinvPairForm R H Γ z w := by
  have h := coinvPairForm_twist (R := R) (H := H) (Γ := Γ)
    (twistInv (R := R) z) (twistInv (R := R) w)
  simpa only [twist_twistInv] using h.symm

theorem isHomMap_fodcCoinvBraiding : IsHomMap (fodcCoinvBraiding R H Γ) :=
  @isHomMap_woronowiczBraidingCoinv R H Γ Γ _ _ _ _ _ _ (bicovariantBimoduleOfHopfFODC R H Γ) _ _
    (bicovariantBimoduleOfHopfFODC R H Γ)

theorem fodcBalancedCoinvEquiv_braiding (w : FODCBalancedLeftCoinv R H Γ) :
    fodcBalancedCoinvEquiv R H Γ (fodcBalancedCoinvBraiding R H Γ w) =
      fodcCoinvBraiding R H Γ (fodcBalancedCoinvEquiv R H Γ w) := by
  let _ : BicovariantBimodule R H Γ := bicovariantBimoduleOfHopfFODC R H Γ
  change leftCoinvariantsBalancedTensorEquiv R H Γ Γ
      (woronowiczBraidingLeftCoinvariants R H Γ Γ w) =
    woronowiczBraidingCoinv R H Γ Γ (leftCoinvariantsBalancedTensorEquiv R H Γ Γ w)
  rw [woronowiczBraidingLeftCoinvariants_apply, LinearEquiv.apply_symm_apply]

/-- Coinvariant form of eq. (5.21) (`main.tex:741-746`):
`B(ω(h) ⊗ ω(g)) = ∑ ω(α²(g₁₂)) ⊗ ω(bar(α⁻¹(h)) (S(g₁₁) α⁻¹(g₂)))`. -/
theorem fodcCoinvBraiding_omega_tmul (h g : H) :
    fodcCoinvBraiding R H Γ (omega R H Γ h ⊗ₜ[R] omega R H Γ g) =
      (TensorProduct.map
        ((omega R H Γ).comp (twist (R := R) (M := H)).toLinearMap)
        ((omega R H Γ).comp ((mul (R := R) (A := H)).comp
          (TensorProduct.mk R H H (bar R (twistInv (R := R) h))))))
        (adRightCoact R H g) := by
  let _ : BicovariantBimodule R H Γ := bicovariantBimoduleOfHopfFODC R H Γ
  change woronowiczBraidingCoinv R H Γ Γ (omega R H Γ h ⊗ₜ[R] omega R H Γ g) = _
  rw [woronowiczBraidingCoinv_tmul, coactRightCoinvariants_omega]
  generalize adRightCoact R H g = w
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply, TensorProduct.mk_apply, hract_tmul, ← omega_twist, ← omega_twistInv,
      omega_hsmulRight, ← hmul_def]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Formula (5.21) (`main.tex:741-746`, `\label{action-of-Woronowicz-braiding}`):
`B(ω(h) ⊗_H ω(g)) = ∑ ω(α²(g₁₂)) ⊗_H ω(bar(α⁻¹(h)) (S(g₁₁) α⁻¹(g₂)))`. -/
theorem fodcBraiding_omegaVal_tmul (h g : H) :
    fodcBraiding R H Γ (BalancedTensor.tmul R H (omegaVal R H Γ h) (omegaVal R H Γ g)) =
      (TensorProduct.lift (BalancedTensor.mkBilin R H Γ Γ))
        ((TensorProduct.map
          ((omegaVal R H Γ).comp (twist (R := R) (M := H)).toLinearMap)
          ((omegaVal R H Γ).comp ((mul (R := R) (A := H)).comp
            (TensorProduct.mk R H H (bar R (twistInv (R := R) h))))))
          (adRightCoact R H g)) := by
  let _ : BicovariantBimodule R H Γ := bicovariantBimoduleOfHopfFODC R H Γ
  rw [← coe_omega, ← coe_omega]
  change woronowiczBraiding R H Γ Γ
    (BalancedTensor.tmul R H ((omega R H Γ h : leftCoinvariants R H Γ) : Γ)
      ((omega R H Γ g : leftCoinvariants R H Γ) : Γ)) = _
  rw [woronowiczBraiding_tmul_coinv]
  change ((leftCoinvariantsBalancedTensorEquiv R H Γ Γ).symm
    (fodcCoinvBraiding R H Γ (omega R H Γ h ⊗ₜ[R] omega R H Γ g)) :
      BalancedTensor R H Γ Γ) = _
  rw [fodcCoinvBraiding_omega_tmul]
  generalize adRightCoact R H g = w
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    simp [coe_omega]
  | add _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

end PairingAndBraidingAPI

/-! ### 3. Finite-dimensionality, transpose braiding `B^t`, and `𝒯_Γ ↪ H^∘` -/

section FiniteDimensionalQuantumLie

variable {K H Γ : Type*} [Field K] [AddCommGroup H] [Module K H] [MonoidalHomHopfAlgebra K H]
  [AddCommGroup Γ] [Module K Γ] [BicovariantHopfFODC K H Γ]

/-- If the quantum Hom-tangent space `𝒯_Γ` is finite-dimensional over a field `K`, then the space
of left coinvariants `^{coH} Γ` is also finite-dimensional (since `𝒯_Γ ≃ₗ[K] (^{coH} Γ)*`). -/
theorem finite_leftCoinvariants_of_finite_tangent
    [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    Module.Finite K (leftCoinvariants K H Γ) := by
  classical
  have _ : Module.Finite K (Module.Dual K (leftCoinvariants K H Γ)) :=
    Module.Finite.equiv (tangentDualEquiv K H Γ)
  let b := Module.Basis.ofVectorSpace K (leftCoinvariants K H Γ)
  have hli : LinearIndependent K (fun i ↦ b.coord i) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have happ := congrArg (fun φ : Module.Dual K (leftCoinvariants K H Γ) ↦ φ (b i)) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hi, ↓reduceIte] at happ
    exact happ
  exact Module.Finite.of_injective
    ((Finsupp.linearCombination K fun i ↦ b.coord i).comp b.repr.toLinearMap)
    ((show Function.Injective (Finsupp.linearCombination K fun i ↦ b.coord i) from hli).comp
      b.repr.injective)

variable (K H Γ) in
private noncomputable def coinvBasis :
    Module.Basis (Module.Basis.ofVectorSpaceIndex K (leftCoinvariants K H Γ)) K
      (leftCoinvariants K H Γ) :=
  Module.Basis.ofVectorSpace K (leftCoinvariants K H Γ)

variable (K H Γ) in
private lemma finite_coinvBasisIndex [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    Finite (Module.Basis.ofVectorSpaceIndex K (leftCoinvariants K H Γ)) := by
  have _ : Module.Finite K (leftCoinvariants K H Γ) :=
    finite_leftCoinvariants_of_finite_tangent (K := K) (H := H) (Γ := Γ)
  infer_instance

variable (K H Γ) in
private noncomputable def tangentDualBasis [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    Module.Basis (Module.Basis.ofVectorSpaceIndex K (leftCoinvariants K H Γ)) K
      (quantumHomTangentSpace K H Γ) := by
  classical
  have _ := finite_coinvBasisIndex K H Γ
  have _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex K (leftCoinvariants K H Γ))
  exact (coinvBasis K H Γ).dualBasis.map (tangentDualEquiv K H Γ).symm

private lemma tangentDualBasis_pairing
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    [DecidableEq (Module.Basis.ofVectorSpaceIndex K (leftCoinvariants K H Γ))]
    (i j : Module.Basis.ofVectorSpaceIndex K (leftCoinvariants K H Γ)) :
    tangentPairing K H Γ (tangentDualBasis K H Γ i) (coinvBasis K H Γ j : Γ) =
      if i = j then 1 else 0 := by
  have h1 : tangentPairing K H Γ (tangentDualBasis K H Γ i) (coinvBasis K H Γ j : Γ) =
      tangentDualEquiv K H Γ (tangentDualBasis K H Γ i) (coinvBasis K H Γ j) := by
    rw [tangentDualEquiv_apply]
  rw [h1, tangentDualBasis]
  simp [Finsupp.single_apply, eq_comm]

variable (K H Γ) in
/-- When `𝒯_Γ` is finite-dimensional, `coinvPairForm` is a `K`-linear equivalence
`(𝒯_Γ ⊗ 𝒯_Γ) ≃ₗ[K] (^{coH} Γ ⊗ ^{coH} Γ)*`. -/
noncomputable def coinvPairFormEquiv [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    (quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) ≃ₗ[K]
      Module.Dual K (leftCoinvariants K H Γ ⊗[K] leftCoinvariants K H Γ) := by
  classical
  have _ := finite_coinvBasisIndex K H Γ
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex K (leftCoinvariants K H Γ)) :=
    Fintype.ofFinite _
  let bC := coinvBasis K H Γ
  let bT := tangentDualBasis K H Γ
  let inv : Module.Dual K (leftCoinvariants K H Γ ⊗[K] leftCoinvariants K H Γ) →ₗ[K]
      quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ :=
    { toFun := fun φ ↦ ∑ i, ∑ j, φ (bC i ⊗ₜ[K] bC j) • (bT i ⊗ₜ[K] bT j)
      map_add' := fun φ ψ ↦ by
        simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          ← Finset.smul_sum] }
  refine LinearEquiv.ofLinearMap (coinvPairForm K H Γ) inv ?_ ?_
  · apply LinearMap.ext; intro φ
    apply TensorProduct.ext'
    intro u v
    rw [← bC.sum_repr u, ← bC.sum_repr v]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk, AddHom.coe_mk,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sum, LinearMap.sum_apply, map_smul, smul_eq_mul,
      coinvPairForm_tmul, bT, bC, tangentDualBasis_pairing, Submodule.coe_smul,
      LinearMap.smul_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
  · apply TensorProduct.ext'
    intro X Y
    rw [← bT.sum_repr X, ← bT.sum_repr Y]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk, AddHom.coe_mk,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sum, map_smul, LinearMap.smul_apply,
      smul_eq_mul, coinvPairForm_tmul, bT, bC, tangentDualBasis_pairing, mul_ite, mul_one,
      mul_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [hb.symm]
    · simp

@[simp] theorem coinvPairFormEquiv_apply [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (z : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) :
    coinvPairFormEquiv K H Γ z = coinvPairForm K H Γ z := by
  rfl

/-- Right nondegeneracy of `<·, ·>_2` (`main.tex:739`): if `<z, w>_2 = 0` for all `w`, then
`z = 0`. -/
theorem pairForm_right_nondegenerate [Module.Finite K (quantumHomTangentSpace K H Γ)]
    {z : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ}
    (hz : ∀ w : FODCBalancedLeftCoinv K H Γ, pairForm K H Γ z w = 0) : z = 0 := by
  apply (coinvPairFormEquiv K H Γ).injective
  rw [map_zero]
  apply LinearMap.ext; intro uv
  have h := hz ((fodcBalancedCoinvEquiv K H Γ).symm uv)
  simpa using h

/-- Left nondegeneracy of `<·, ·>_2` (`main.tex:739`): if `<z, w>_2 = 0` for all `z`, then
`w = 0`. -/
theorem pairForm_left_nondegenerate [Module.Finite K (quantumHomTangentSpace K H Γ)]
    {w : FODCBalancedLeftCoinv K H Γ}
    (hw : ∀ z : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ,
      pairForm K H Γ z w = 0) : w = 0 := by
  apply (fodcBalancedCoinvEquiv K H Γ).injective
  rw [map_zero]
  by_contra hne
  let uv := fodcBalancedCoinvEquiv K H Γ w
  let b := Module.Basis.ofVectorSpace K (leftCoinvariants K H Γ ⊗[K] leftCoinvariants K H Γ)
  have hrepr : b.repr uv ≠ 0 := fun h0 ↦ hne (b.repr.injective (by rw [h0, map_zero]))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  have h0 := hw ((coinvPairFormEquiv K H Γ).symm (b.coord i))
  rw [pairForm_apply, ← coinvPairFormEquiv_apply, LinearEquiv.apply_symm_apply] at h0
  exact hi h0

variable (K H Γ) in
/-- The transpose braiding `B^t : 𝒯_Γ ⊗ 𝒯_Γ →ₗ[K] 𝒯_Γ ⊗ 𝒯_Γ` (`main.tex:747-748`), uniquely
characterized by `<B^t(z), w>_2 = <z, B(w)>_2`. -/
noncomputable def transposeBraiding [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    (quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) →ₗ[K]
      (quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) :=
  (coinvPairFormEquiv K H Γ).symm.toLinearMap.comp
    ((LinearMap.lcomp K K (fodcCoinvBraiding K H Γ)).comp (coinvPairFormEquiv K H Γ).toLinearMap)

/-- Defining adjunction for `B^t` on coinvariants:
`<B^t(z), w> = <z, B(w)>`. -/
@[simp] theorem coinvPairForm_transposeBraiding [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (z : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ)
    (w : leftCoinvariants K H Γ ⊗[K] leftCoinvariants K H Γ) :
    coinvPairForm K H Γ (transposeBraiding K H Γ z) w =
      coinvPairForm K H Γ z (fodcCoinvBraiding K H Γ w) := by
  rw [transposeBraiding, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, ← coinvPairFormEquiv_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Defining adjunction for `B^t` on `^{coH}(Γ ⊗_H Γ)` (`main.tex:748`):
`<B^t(z), w>_2 = <z, B(w)>_2`. -/
theorem pairForm_transposeBraiding [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (z : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ)
    (w : FODCBalancedLeftCoinv K H Γ) :
    pairForm K H Γ (transposeBraiding K H Γ z) w =
      pairForm K H Γ z (fodcBalancedCoinvBraiding K H Γ w) := by
  rw [pairForm_apply, pairForm_apply, fodcBalancedCoinvEquiv_braiding,
    coinvPairForm_transposeBraiding]

/-- Uniqueness of `B^t` (`main.tex:747-748`). -/
theorem transposeBraiding_unique [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (T : (quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) →ₗ[K]
      (quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ))
    (hT : ∀ z w, pairForm K H Γ (T z) w = pairForm K H Γ z (fodcBalancedCoinvBraiding K H Γ w)) :
    T = transposeBraiding K H Γ := by
  apply LinearMap.ext; intro z
  apply sub_eq_zero.mp
  apply pairForm_right_nondegenerate
  intro w
  rw [map_sub, LinearMap.sub_apply, hT, pairForm_transposeBraiding, sub_self]

/-- `B^t` is Hom-linear: `B^t((τ ⊗ τ)(z)) = (τ ⊗ τ)(B^t(z))`. -/
theorem isHomMap_transposeBraiding [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    IsHomMap (transposeBraiding K H Γ) := by
  rw [isHomMap_iff]
  intro z
  apply (coinvPairFormEquiv K H Γ).injective
  apply LinearMap.ext; intro w
  rw [coinvPairFormEquiv_apply, coinvPairFormEquiv_apply, coinvPairForm_transposeBraiding]
  calc coinvPairForm K H Γ (twist (R := K) z) (fodcCoinvBraiding K H Γ w)
      = coinvPairForm K H Γ (twist (R := K) z)
          (twist (R := K) (twistInv (R := K) (fodcCoinvBraiding K H Γ w))) := by
        rw [twist_twistInv]
    _ = coinvPairForm K H Γ z (twistInv (R := K) (fodcCoinvBraiding K H Γ w)) :=
        coinvPairForm_twist _ _
    _ = coinvPairForm K H Γ z (fodcCoinvBraiding K H Γ (twistInv (R := K) w)) := by
        rw [(isHomMap_fodcCoinvBraiding (R := K) (H := H) (Γ := Γ)).map_twistInv]
    _ = coinvPairForm K H Γ (transposeBraiding K H Γ z) (twistInv (R := K) w) :=
        (coinvPairForm_transposeBraiding _ _).symm
    _ = coinvPairForm K H Γ (twist (R := K) (transposeBraiding K H Γ z))
          (twist (R := K) (twistInv (R := K) w)) :=
        (coinvPairForm_twist _ _).symm
    _ = coinvPairForm K H Γ (twist (R := K) (transposeBraiding K H Γ z)) w := by
        rw [twist_twistInv]

@[simp] theorem transposeBraiding_twist [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (z : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) :
    transposeBraiding K H Γ (twist (R := K) z) = twist (R := K) (transposeBraiding K H Γ z) :=
  isHomMap_transposeBraiding.map_twist z

@[simp] theorem transposeBraiding_twistInv [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (z : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) :
    transposeBraiding K H Γ (twistInv (R := K) z) =
      twistInv (R := K) (transposeBraiding K H Γ z) :=
  isHomMap_transposeBraiding.map_twistInv z

/-- Every tangent vector `X ∈ 𝒯_Γ` belongs to the finite dual `H^∘` when `𝒯_Γ` is
finite-dimensional (`main.tex:750`). -/
theorem mem_finiteDual_of_finite_tangent [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X : quantumHomTangentSpace K H Γ) :
    X.1 ∈ finiteDualSubmodule K H := by
  classical
  have _ := finite_coinvBasisIndex K H Γ
  exact mem_finiteDual_of_mem_quantumHomTangentSpace
    (tangentDualBasis K H Γ) (coinvBasis K H Γ) (fun i j ↦ tangentDualBasis_pairing i j) X

variable (K H Γ) in
/-- Canonical `K`-linear inclusion `𝒯_Γ ↪ H^∘` when `𝒯_Γ` is finite-dimensional
(`main.tex:750`). -/
noncomputable def tangentToFiniteDual [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    quantumHomTangentSpace K H Γ →ₗ[K] FiniteDual K H where
  toFun X := ⟨X.1, mem_finiteDual_of_finite_tangent X⟩
  map_add' _ _ := FiniteDual.ext fun _ ↦ rfl
  map_smul' _ _ := FiniteDual.ext fun _ ↦ rfl

@[simp] theorem tangentToFiniteDual_apply [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X : quantumHomTangentSpace K H Γ) (h : H) :
    tangentToFiniteDual K H Γ X h = X.1 h := by
  rfl

@[simp] theorem val_tangentToFiniteDual [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X : quantumHomTangentSpace K H Γ) :
    (tangentToFiniteDual K H Γ X).val = X.1 := by
  rfl

theorem tangentToFiniteDual_injective [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    Function.Injective (tangentToFiniteDual K H Γ) := fun _ _ h ↦
  Subtype.ext <| HomDual.ext fun x ↦ by
    simpa [tangentToFiniteDual_apply] using congrArg (fun f : FiniteDual K H ↦ f x) h

@[simp] theorem tangentToFiniteDual_twist [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X : quantumHomTangentSpace K H Γ) :
    tangentToFiniteDual K H Γ (twist (R := K) X) =
      twist (R := K) (tangentToFiniteDual K H Γ X) := by
  apply FiniteDual.ext; intro h
  simp

@[simp] theorem tangentToFiniteDual_twistInv [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X : quantumHomTangentSpace K H Γ) :
    tangentToFiniteDual K H Γ (twistInv (R := K) X) =
      twistInv (R := K) (tangentToFiniteDual K H Γ X) := by
  apply FiniteDual.ext; intro h
  simp

theorem isHomMap_tangentToFiniteDual [Module.Finite K (quantumHomTangentSpace K H Γ)] :
    IsHomMap (tangentToFiniteDual K H Γ) :=
  (isHomMap_iff _).mpr tangentToFiniteDual_twist

theorem counit_tangentToFiniteDual [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X : quantumHomTangentSpace K H Γ) :
    counit (R := K) (tangentToFiniteDual K H Γ X) = 0 := by
  rw [FiniteDual.counit_apply, tangentToFiniteDual_apply, quantumHomTangentSpace_one]

/-! ### 4. Theorem 5.8 (Quantum Monoidal Hom-Lie Algebra Identities) -/

private lemma adRight_finiteDual_eval (x y : FiniteDual K H) (h : H) :
    adRight K x y h =
      (TensorProduct.lid K K)
        ((TensorProduct.map x.val.toLinearMap y.val.toLinearMap) (adRightCoact K H h)) := by
  rw [adRight_def, adRightCoact_def]
  have hstep (w : FiniteDual K H ⊗[K] FiniteDual K H) :
      adRightStep K x w h =
        (TensorProduct.lid K K) ((TensorProduct.map x.val.toLinearMap
            (FiniteDual.tensorMap K H w).toLinearMap)
          ((TensorProduct.map (twist (R := K) (M := H)).toLinearMap
              ((TensorProduct.map (antipode (R := K) (H := H))
                (twistInv (R := K) (M := H)).toLinearMap)))
            ((TensorProduct.assoc K H H H).toLinearMap
              ((TensorProduct.map (TensorProduct.comm K H H).toLinearMap LinearMap.id)
                ((TensorProduct.map (comul (R := K) (C := H)) LinearMap.id)
                  (comul (R := K) (C := H) h)))))) := by
    induction w using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [adRightStep_tmul, FiniteDual.hmul_apply, HomDual.hmul_apply,
        FiniteDual.val_hmul, FiniteDual.val_antipode, FiniteDual.val_twist,
        FiniteDual.val_twistInv]
      generalize comul (R := K) (C := H) h = ch
      induction ch using TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
          HomDual.toLinearMap_apply, HomDual.hmul_apply]
        generalize comul (R := K) (C := H) h₁ = ch₁
        induction ch₁ using TensorProduct.inductionOn with
        | tmul h₁₁ h₁₂ =>
          simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
            LinearEquiv.coe_coe, TensorProduct.lid_tmul,
            HomDual.toLinearMap_apply, LinearMap.comp_apply,
            HomDual.twistInv_apply, HomDual.twist_apply, FiniteDual.tensorMap_tmul_apply,
            FiniteDual.val_apply, smul_eq_mul]
          ring
        | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, add_smul, u, v]
      | add _ _ u v => simp only [map_add, u, v]
    | add _ _ u v =>
      simp only [map_add, FiniteDual.add_apply, HomDual.toLinearMap_add,
        TensorProduct.map_add_right, LinearMap.add_apply, u, v]
  rw [hstep (comul (R := K) y)]
  generalize comul (R := K) (C := H) h = ch
  induction ch using TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
    generalize comul (R := K) (C := H) h₁ = ch₁
    induction ch₁ using TensorProduct.inductionOn with
    | tmul h₁₁ h₁₂ =>
      simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        HomDual.toLinearMap_apply, FiniteDual.tensorMap_comul_apply, adRightFromThree_tmul,
        FiniteDual.val_apply, smul_eq_mul]
    | add _ _ u v => simp only [TensorProduct.add_tmul, map_add, u, v]
  | add _ _ u v => simp only [map_add, u, v]

/-- Theorem 5.8(1), first equality (`main.tex:754, 762-768`):
in `H^∘`, `[X, Y] = adRight X Y`. -/
theorem homLieBracket_eq_adRight [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X Y : quantumHomTangentSpace K H Γ) :
    tangentToFiniteDual K H Γ (homLieBracket K H Γ X Y) =
      adRight K (tangentToFiniteDual K H Γ X) (tangentToFiniteDual K H Γ Y) := by
  apply FiniteDual.ext; intro h
  rw [tangentToFiniteDual_apply, homLieBracket_apply, adRight_finiteDual_eval,
    val_tangentToFiniteDual, val_tangentToFiniteDual]

/-- Explicit formula for `B^t(X ⊗ Y)` inside `H^∘ ⊗ H^∘` (`main.tex:769-784`):
`B^t(X ⊗ Y) = ∑ bar(τ(Y₁)) ⊗ adRight (τ⁻¹ X) Y₂`. -/
theorem transposeBraiding_in_finiteDual [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X Y : quantumHomTangentSpace K H Γ) :
    (TensorProduct.map (tangentToFiniteDual K H Γ) (tangentToFiniteDual K H Γ))
        (transposeBraiding K H Γ (X ⊗ₜ[K] Y)) =
      (TensorProduct.map
        ((barLinearMap K (FiniteDual K H)).comp
          (twist (R := K) (M := FiniteDual K H)).toLinearMap)
        ((adRightMap K (FiniteDual K H)).comp
          (TensorProduct.mk K (FiniteDual K H) (FiniteDual K H)
            (twistInv (R := K) (tangentToFiniteDual K H Γ X)))))
        (comul (R := K) (tangentToFiniteDual K H Γ Y)) := by
  apply FiniteDual.tensorMap_injective K H
  apply HomDual.ext; intro z
  induction z using TensorProduct.inductionOn with
  | tmul h g =>
    have hLHS :
        FiniteDual.tensorMap K H
          ((TensorProduct.map (tangentToFiniteDual K H Γ) (tangentToFiniteDual K H Γ))
            (transposeBraiding K H Γ (X ⊗ₜ[K] Y))) (h ⊗ₜ[K] g) =
        coinvPairForm K H Γ (transposeBraiding K H Γ (twistInv (R := K) (X ⊗ₜ[K] Y)))
          (omega K H Γ h ⊗ₜ[K] omega K H Γ g) := by
      rw [transposeBraiding_twistInv]
      generalize transposeBraiding K H Γ (X ⊗ₜ[K] Y) = w
      induction w using TensorProduct.inductionOn with
      | tmul U V =>
        simp only [TensorProduct.map_tmul, FiniteDual.tensorMap_tmul_apply,
          tangentToFiniteDual_apply, twistInv_tmul, coinvPairForm_tmul,
          tangentPairing_omega, twistInv_quantumHomTangentSpace_apply, twist_twistInv]
      | add _ _ hx hy =>
        simp only [map_add, HomDual.add_apply, LinearMap.add_apply, hx, hy]
    rw [hLHS, coinvPairForm_transposeBraiding, twistInv_tmul, fodcCoinvBraiding_omega_tmul]
    have hpair (w : H ⊗[K] H) :
        coinvPairForm K H Γ (twistInv (R := K) X ⊗ₜ[K] twistInv (R := K) Y)
          ((TensorProduct.map
            ((omega K H Γ).comp (twist (R := K) (M := H)).toLinearMap)
            ((omega K H Γ).comp ((mul (R := K) (A := H)).comp
              (TensorProduct.mk K H H (bar K (twistInv (R := K) h)))))) w) =
        (TensorProduct.lid K K)
          ((TensorProduct.map
            ((twistInv (R := K) (tangentToFiniteDual K H Γ X)).val.toLinearMap)
            ((tangentToFiniteDual K H Γ Y).val.toLinearMap.comp
              ((mul (R := K) (A := H)).comp
                (TensorProduct.mk K H H (bar K (twistInv (R := K) h)))))) w) := by
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.mk_apply, coinvPairForm_tmul, tangentPairing_omega,
          twistInv_quantumHomTangentSpace_apply, twist_twistInv, TensorProduct.lid_tmul,
          HomDual.toLinearMap_apply, FiniteDual.val_apply, FiniteDual.twistInv_apply,
          tangentToFiniteDual_apply, ← hmul_def, smul_eq_mul]
      | add _ _ hx hy => simp only [map_add, hx, hy]
    rw [hpair (adRightCoact K H g)]
    have hRHS :
        FiniteDual.tensorMap K H
          ((TensorProduct.map
            ((barLinearMap K (FiniteDual K H)).comp
              (twist (R := K) (M := FiniteDual K H)).toLinearMap)
            ((adRightMap K (FiniteDual K H)).comp
              (TensorProduct.mk K (FiniteDual K H) (FiniteDual K H)
                (twistInv (R := K) (tangentToFiniteDual K H Γ X)))))
            (comul (R := K) (tangentToFiniteDual K H Γ Y))) (h ⊗ₜ[K] g) =
        (TensorProduct.lid K K)
          ((TensorProduct.map
            ((twistInv (R := K) (tangentToFiniteDual K H Γ X)).val.toLinearMap)
            ((FiniteDual.tensorMap K H
              (comul (R := K) (tangentToFiniteDual K H Γ Y))).toLinearMap.comp
              (TensorProduct.mk K H H (bar K (twistInv (R := K) h)))))
            (adRightCoact K H g)) := by
      generalize comul (R := K) (tangentToFiniteDual K H Γ Y) = cy
      induction cy using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.mk_apply, adRightMap_tmul, FiniteDual.tensorMap_tmul_apply,
          adRight_finiteDual_eval]
        have hbar : (barLinearMap K (FiniteDual K H) (twist (R := K) y₁)) h =
            y₁ (bar K (twistInv (R := K) h)) := by
          rw [barLinearMap_apply, bar_def, bar_def, FiniteDual.sub_apply, FiniteDual.smul_apply,
            FiniteDual.twist_apply, FiniteDual.counit_apply, FiniteDual.twist_apply, twistInv_one,
            FiniteDual.one_apply, map_sub, map_smul, smul_eq_mul, counit_twistInv_apply, mul_comm]
        rw [hbar]
        generalize adRightCoact K H g = ag
        induction ag using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [TensorProduct.map_tmul, LinearMap.comp_apply,
            TensorProduct.mk_apply, TensorProduct.lid_tmul, HomDual.toLinearMap_apply,
            FiniteDual.tensorMap_tmul_apply, FiniteDual.val_apply, smul_eq_mul]
          ring
        | add _ _ hx hy => simp only [map_add, mul_add, hx, hy]
      | add _ _ hx hy =>
        simp only [map_add, HomDual.add_apply, HomDual.toLinearMap_add, LinearMap.add_comp,
          TensorProduct.map_add_right, LinearMap.add_apply, hx, hy]
    rw [hRHS]
    generalize adRightCoact K H g = ag
    induction ag using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
        TensorProduct.lid_tmul, HomDual.toLinearMap_apply, FiniteDual.val_apply,
        FiniteDual.tensorMap_comul_apply, ← hmul_def, smul_eq_mul]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private def hopfBarAdRightContraction {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [MonoidalHomHopfAlgebra R A] (x : A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] A :=
  (mul (R := R) (A := A)).comp
    ((TensorProduct.map
      ((mul (R := R) (A := A)).comp
        (TensorProduct.map (twist (R := R) (M := A)).toLinearMap
          ((antipode (R := R) (H := A)).comp (twist (R := R) (M := A)).toLinearMap)))
      ((mul (R := R) (A := A)).comp
        ((TensorProduct.mk R A A (twistInv (R := R) x)).comp
          (twist (R := R) (M := A)).toLinearMap))).comp
      (TensorProduct.assoc R A A A).symm.toLinearMap)

private lemma hopfBarAdRightContraction_tmul {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [MonoidalHomHopfAlgebra R A] (x a b c : A) :
    hopfBarAdRightContraction (R := R) x (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      hmul R (hmul R (twist (R := R) a) (antipode (R := R) (twist (R := R) b)))
        (hmul R (twistInv (R := R) x) (twist (R := R) c)) := by
  simp [hopfBarAdRightContraction, hmul_def]

private lemma mul_bar_twist_adRight_eq {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [MonoidalHomHopfAlgebra R A] (x y : A) :
    mul (R := R)
        ((TensorProduct.map
          ((barLinearMap R A).comp (twist (R := R) (M := A)).toLinearMap)
          ((adRightMap R A).comp (TensorProduct.mk R A A (twistInv (R := R) x))))
          (comul (R := R) y)) =
      hmul R x y - adRight R x y := by
  have hsplit :
      mul (R := R)
          ((TensorProduct.map
            ((barLinearMap R A).comp (twist (R := R) (M := A)).toLinearMap)
            ((adRightMap R A).comp (TensorProduct.mk R A A (twistInv (R := R) x))))
            (comul (R := R) y)) =
        mul (R := R)
          ((TensorProduct.map (twist (R := R) (M := A)).toLinearMap
            ((adRightMap R A).comp (TensorProduct.mk R A A (twistInv (R := R) x))))
            (comul (R := R) y)) -
        mul (R := R)
          ((TensorProduct.map
            ((counit (R := R) (C := A)).smulRight (one (R := R) (A := A)))
            ((adRightMap R A).comp (TensorProduct.mk R A A (twistInv (R := R) x))))
            (comul (R := R) y)) := by
    generalize comul (R := R) y = cy
    induction cy using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        barLinearMap_apply, bar_def, counit_twist_apply, TensorProduct.mk_apply, adRightMap_tmul,
        LinearMap.smulRight_apply, ← hmul_def, sub_hmul]
    | add _ _ hx hy =>
      simp only [map_add, hx, hy]; abel
  have hterm2 :
      mul (R := R)
          ((TensorProduct.map
            ((counit (R := R) (C := A)).smulRight (one (R := R) (A := A)))
            ((adRightMap R A).comp (TensorProduct.mk R A A (twistInv (R := R) x))))
            (comul (R := R) y)) =
        adRight R x y := by
    have hstep (w : A ⊗[R] A) :
        mul (R := R)
          ((TensorProduct.map
            ((counit (R := R) (C := A)).smulRight (one (R := R) (A := A)))
            ((adRightMap R A).comp (TensorProduct.mk R A A (twistInv (R := R) x)))) w) =
        twist (R := R) (adRight R (twistInv (R := R) x)
          ((TensorProduct.lid R A)
            ((TensorProduct.map (counit (R := R) (C := A)) LinearMap.id) w))) := by
      induction w using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        simp [← hmul_def, smul_hmul, one_hmul]
      | add _ _ hx hy => simp only [map_add, adRight_add, hx, hy]
    have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := A)) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hl
    rw [hstep (comul (R := R) y), hl, adRight_twistInv, twist_twistInv]
  have hterm1 :
      mul (R := R)
          ((TensorProduct.map (twist (R := R) (M := A)).toLinearMap
            ((adRightMap R A).comp (TensorProduct.mk R A A (twistInv (R := R) x))))
            (comul (R := R) y)) =
        hmul R x y := by
    have hLHS :
        mul (R := R)
          ((TensorProduct.map (twist (R := R) (M := A)).toLinearMap
            ((adRightMap R A).comp (TensorProduct.mk R A A (twistInv (R := R) x))))
            (comul (R := R) y)) =
        hopfBarAdRightContraction (R := R) x
          ((TensorProduct.map (twistInv (R := R) (M := A)).toLinearMap (comul (R := R) (C := A)))
            (comul (R := R) y)) := by
      generalize comul (R := R) y = cy
      induction cy using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.comp_apply,
          TensorProduct.mk_apply, adRightMap_tmul, ← hmul_def, adRight_def]
        generalize comul (R := R) y₂ = cy₂
        induction cy₂ using TensorProduct.inductionOn with
        | tmul y₂₁ y₂₂ =>
          simp only [adRightStep_tmul, hopfBarAdRightContraction_tmul, twist_twistInv]
          rw [← hom_assoc (R := R) (antipode (R := R) y₂₁)
                (twistInv (R := R) (twistInv (R := R) x)) y₂₂,
            hom_assoc (R := R) y₁ (twist (R := R) (antipode (R := R) y₂₁))
                (hmul R (twistInv (R := R) (twistInv (R := R) x)) y₂₂),
            ← hmul_twist, twist_twistInv, antipode_twist_apply]
        | add _ _ hx hy =>
          simp only [map_add, hmul_add, TensorProduct.tmul_add, hx, hy]
      | add _ _ hx hy => simp only [map_add, hx, hy]
    have hRHS :
        hopfBarAdRightContraction (R := R) x
          ((TensorProduct.assoc R A A A)
            ((TensorProduct.map (comul (R := R) (C := A)) (twistInv (R := R) (M := A)).toLinearMap)
              (comul (R := R) y))) =
        hmul R x y := by
      have hstep (w : A ⊗[R] A) :
          hopfBarAdRightContraction (R := R) x
            ((TensorProduct.assoc R A A A)
              ((TensorProduct.map (comul (R := R) (C := A))
                (twistInv (R := R) (M := A)).toLinearMap) w)) =
          hmul R (one (R := R) (A := A))
            (hmul R (twistInv (R := R) x)
              ((TensorProduct.lid R A)
                ((TensorProduct.map (counit (R := R) (C := A)) LinearMap.id) w))) := by
        induction w using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
            TensorProduct.lid_tmul]
          have hconv := DFunLike.congr_fun (convMul_id_antipode (R := R) (H := A)) y₁
          simp only [convMul_apply, convOne_apply] at hconv
          have hinner (c : A ⊗[R] A) :
              hopfBarAdRightContraction (R := R) x
                ((TensorProduct.assoc R A A A) (c ⊗ₜ[R] twistInv (R := R) y₂)) =
              hmul R (twist (R := R) ((mul (R := R))
                ((TensorProduct.map LinearMap.id (antipode (R := R) (H := A))) c)))
                (hmul R (twistInv (R := R) x) y₂) := by
            induction c using TensorProduct.inductionOn with
            | tmul a b =>
              simp only [TensorProduct.assoc_tmul, hopfBarAdRightContraction_tmul,
                twist_twistInv, TensorProduct.map_tmul, LinearMap.id_apply, ← hmul_def,
                ← antipode_twist_apply, ← hmul_twist]
            | add _ _ u v =>
              simp only [TensorProduct.add_tmul, map_add, add_hmul, u, v]
          rw [hinner (comul (R := R) y₁), hconv, map_smul, twist_one, smul_hmul, hmul_smul,
            hmul_smul]
        | add _ _ hx hy => simp only [map_add, hmul_add, hx, hy]
      have hl := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := A)) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hl
      rw [hstep (comul (R := R) y), hl, one_hmul, ← hmul_twist, twist_twistInv, twist_twistInv]
    have hco := hom_coassoc_apply (R := R) (C := A) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
    rw [hLHS, hco, hRHS]
  rw [hsplit, hterm1, hterm2]

/-- Theorem 5.8(1), second equality (`main.tex:754, 786-796`):
in `H^∘`, `[X, Y] = X Y - m_{H^∘}(B^t(X ⊗ Y))`. -/
theorem homLieBracket_eq_hmul_sub_mul_transposeBraiding
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X Y : quantumHomTangentSpace K H Γ) :
    tangentToFiniteDual K H Γ (homLieBracket K H Γ X Y) =
      hmul K (tangentToFiniteDual K H Γ X) (tangentToFiniteDual K H Γ Y) -
        mul (R := K)
          ((TensorProduct.map (tangentToFiniteDual K H Γ) (tangentToFiniteDual K H Γ))
            (transposeBraiding K H Γ (X ⊗ₜ[K] Y))) := by
  rw [homLieBracket_eq_adRight, transposeBraiding_in_finiteDual, mul_bar_twist_adRight_eq]
  abel

/-- Bundled linear form of Theorem 5.8(1): on any `χ ∈ 𝒯_Γ ⊗ 𝒯_Γ`,
`ι([-,-](χ)) = m_{H^∘}(χ) - m_{H^∘}(B^t(χ))`. -/
theorem tangentToFiniteDual_homLieBracketMap
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (χ : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) :
    tangentToFiniteDual K H Γ (homLieBracketMap K H Γ χ) =
      mul (R := K)
        ((TensorProduct.map (tangentToFiniteDual K H Γ) (tangentToFiniteDual K H Γ)) χ) -
      mul (R := K)
        ((TensorProduct.map (tangentToFiniteDual K H Γ) (tangentToFiniteDual K H Γ))
          (transposeBraiding K H Γ χ)) := by
  induction χ using TensorProduct.inductionOn with
  | tmul X Y =>
    simp only [homLieBracketMap_tmul, TensorProduct.map_tmul, ← hmul_def]
    exact homLieBracket_eq_hmul_sub_mul_transposeBraiding X Y
  | add _ _ hx hy =>
    simp only [map_add, hx, hy]; abel

/-- Theorem 5.8(2) (`main.tex:755, 798`, quantum antisymmetry): if `B^t(χ) = χ` for
`χ ∈ 𝒯_Γ ⊗ 𝒯_Γ`, then `[-,-](χ) = 0`. -/
theorem homLieBracketMap_eq_zero_of_transposeBraiding_fixed
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    {χ : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ}
    (hχ : transposeBraiding K H Γ χ = χ) :
    homLieBracketMap K H Γ χ = 0 := by
  apply tangentToFiniteDual_injective (K := K) (H := H) (Γ := Γ)
  rw [tangentToFiniteDual_homLieBracketMap, hχ, sub_self, map_zero]

/-- Finite-sum form of Theorem 5.8(2) (`main.tex:755`): if `χ = ∑ i ∈ s, X_i ⊗ Y_i` satisfies
`B^t(χ) = χ`, then `∑ i ∈ s, [X_i, Y_i] = 0`. -/
theorem sum_homLieBracket_eq_zero_of_transposeBraiding_fixed
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    {ι : Type*} (s : Finset ι) (X Y : ι → quantumHomTangentSpace K H Γ)
    (hχ : transposeBraiding K H Γ (∑ i ∈ s, X i ⊗ₜ[K] Y i) = ∑ i ∈ s, X i ⊗ₜ[K] Y i) :
    ∑ i ∈ s, homLieBracket K H Γ (X i) (Y i) = 0 := by
  have h := homLieBracketMap_eq_zero_of_transposeBraiding_fixed hχ
  simpa only [map_sum, homLieBracketMap_tmul] using h

variable (K H Γ) in
/-- Auxiliary contraction `(U ⊗ V) ↦ [[X, U], τ(V)]` appearing in the quantum Hom-Jacobi
identity (Theorem 5.8(3)). -/
def jacobiBraidedTerm (X : quantumHomTangentSpace K H Γ) :
    quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ →ₗ[K]
      quantumHomTangentSpace K H Γ :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun U V ↦ homLieBracket K H Γ (homLieBracket K H Γ X U) (twist (R := K) V))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

@[simp] theorem jacobiBraidedTerm_tmul (X U V : quantumHomTangentSpace K H Γ) :
    jacobiBraidedTerm K H Γ X (U ⊗ₜ[K] V) =
      homLieBracket K H Γ (homLieBracket K H Γ X U) (twist (R := K) V) := by
  rfl

/-- Theorem 5.8(3) (repaired `main.tex:756, 800-808`, quantum Hom-Jacobi identity):
for all `X, Y, Z ∈ 𝒯_Γ`,
`[τ(X), [Y, Z]] = [[X, Y], τ(Z)] - ∑_i [[X, Z_i], τ(Y_i)]`, where `B^t(Y ⊗ Z) = ∑_i Z_i ⊗ Y_i`. -/
theorem homLieBracket_jacobi_repaired [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (X Y Z : quantumHomTangentSpace K H Γ) :
    homLieBracket K H Γ (twist (R := K) X) (homLieBracket K H Γ Y Z) =
      homLieBracket K H Γ (homLieBracket K H Γ X Y) (twist (R := K) Z) -
        jacobiBraidedTerm K H Γ X (transposeBraiding K H Γ (Y ⊗ₜ[K] Z)) := by
  apply tangentToFiniteDual_injective (K := K) (H := H) (Γ := Γ)
  have hterm (w : quantumHomTangentSpace K H Γ ⊗[K] quantumHomTangentSpace K H Γ) :
      tangentToFiniteDual K H Γ (jacobiBraidedTerm K H Γ X w) =
        adRight K (twist (R := K) (tangentToFiniteDual K H Γ X))
          (mul (R := K)
            ((TensorProduct.map (tangentToFiniteDual K H Γ) (tangentToFiniteDual K H Γ)) w)) := by
    induction w using TensorProduct.inductionOn with
    | tmul U V =>
      simp only [jacobiBraidedTerm_tmul, homLieBracket_eq_adRight, tangentToFiniteDual_twist,
        TensorProduct.map_tmul, ← hmul_def, twist_adRight_hmul]
    | add _ _ hx hy => simp only [map_add, adRight_add, hx, hy]
  rw [map_sub, hterm, homLieBracket_eq_adRight (twist (R := K) X),
    homLieBracket_eq_adRight (homLieBracket K H Γ X Y), homLieBracket_eq_adRight X Y,
    tangentToFiniteDual_twist, tangentToFiniteDual_twist,
    homLieBracket_eq_hmul_sub_mul_transposeBraiding Y Z,
    ← adRightMap_tmul, TensorProduct.tmul_sub, map_sub, adRightMap_tmul, adRightMap_tmul,
    twist_adRight_hmul]

/-- Finite-sum form of repaired Theorem 5.8(3) (`main.tex:756`): if
`B^t(Y ⊗ Z) = ∑ i ∈ s, Z_i ⊗ Y_i`, then
`[τ(X), [Y, Z]] = [[X, Y], τ(Z)] - ∑ i ∈ s, [[X, Z_i], τ(Y_i)]`. -/
theorem homLieBracket_jacobi_sum_repaired [Module.Finite K (quantumHomTangentSpace K H Γ)]
    {ι : Type*} (s : Finset ι) (X Y Z : quantumHomTangentSpace K H Γ)
    (Zs Ys : ι → quantumHomTangentSpace K H Γ)
    (hB : transposeBraiding K H Γ (Y ⊗ₜ[K] Z) = ∑ i ∈ s, Zs i ⊗ₜ[K] Ys i) :
    homLieBracket K H Γ (twist (R := K) X) (homLieBracket K H Γ Y Z) =
      homLieBracket K H Γ (homLieBracket K H Γ X Y) (twist (R := K) Z) -
        ∑ i ∈ s, homLieBracket K H Γ (homLieBracket K H Γ X (Zs i)) (twist (R := K) (Ys i)) := by
  rw [homLieBracket_jacobi_repaired, hB, map_sum]
  simp only [jacobiBraidedTerm_tmul]

/-- Equivalent `τ⁻¹(Z)` form of repaired Theorem 5.8(3): if
`B^t(Y ⊗ τ⁻¹(Z)) = ∑ i ∈ s, U_i ⊗ V_i`, then
`[τ(X), [Y, τ⁻¹(Z)]] = [[X, Y], Z] - ∑ i ∈ s, [[X, U_i], τ(V_i)]`. -/
theorem homLieBracket_jacobi_twistInv [Module.Finite K (quantumHomTangentSpace K H Γ)]
    {ι : Type*} (s : Finset ι) (X Y Z : quantumHomTangentSpace K H Γ)
    (Us Vs : ι → quantumHomTangentSpace K H Γ)
    (hB : transposeBraiding K H Γ (Y ⊗ₜ[K] twistInv (R := K) Z) = ∑ i ∈ s, Us i ⊗ₜ[K] Vs i) :
    homLieBracket K H Γ (twist (R := K) X) (homLieBracket K H Γ Y (twistInv (R := K) Z)) =
      homLieBracket K H Γ (homLieBracket K H Γ X Y) Z -
        ∑ i ∈ s, homLieBracket K H Γ (homLieBracket K H Γ X (Us i)) (twist (R := K) (Vs i)) := by
  simpa only [twist_twistInv] using
    homLieBracket_jacobi_sum_repaired s X Y (twistInv (R := K) Z) Us Vs hB

/-! ### 5. Remark 5.9 (Flip Braiding Specialization and Hom-Jacobi Identity) -/

/-- Remark 5.9 (`main.tex:812`): if `B` acts as the flip on `^{coH} Γ ⊗ ^{coH} Γ`, then `B^t` is
the flip on `𝒯_Γ ⊗ 𝒯_Γ`. -/
theorem transposeBraiding_eq_comm_of_braiding_eq_comm
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (hflip : fodcCoinvBraiding K H Γ =
      (TensorProduct.comm K (leftCoinvariants K H Γ) (leftCoinvariants K H Γ)).toLinearMap) :
    transposeBraiding K H Γ =
      (TensorProduct.comm K (quantumHomTangentSpace K H Γ)
        (quantumHomTangentSpace K H Γ)).toLinearMap := by
  symm
  apply transposeBraiding_unique
  intro z w
  rw [pairForm_apply, pairForm_apply, fodcBalancedCoinvEquiv_braiding, hflip]
  generalize fodcBalancedCoinvEquiv K H Γ w = uv
  induction z using TensorProduct.inductionOn with
  | tmul X Y =>
    induction uv using TensorProduct.inductionOn with
    | tmul u v =>
      simp [mul_comm]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Remark 5.9 (`main.tex:814`, commutator formula): when `B` is the flip, `[X, Y] = XY - YX`
inside `H^∘`. -/
theorem homLieBracket_eq_commutator_of_braiding_eq_comm
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (hflip : fodcCoinvBraiding K H Γ =
      (TensorProduct.comm K (leftCoinvariants K H Γ) (leftCoinvariants K H Γ)).toLinearMap)
    (X Y : quantumHomTangentSpace K H Γ) :
    tangentToFiniteDual K H Γ (homLieBracket K H Γ X Y) =
      hmul K (tangentToFiniteDual K H Γ X) (tangentToFiniteDual K H Γ Y) -
        hmul K (tangentToFiniteDual K H Γ Y) (tangentToFiniteDual K H Γ X) := by
  rw [homLieBracket_eq_hmul_sub_mul_transposeBraiding,
    transposeBraiding_eq_comm_of_braiding_eq_comm hflip]
  simp [← hmul_def]

/-- Remark 5.9 (`main.tex:814`, antisymmetry): when `B` is the flip, `[X, Y] + [Y, X] = 0`. -/
theorem homLieBracket_antisymm_of_braiding_eq_comm
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (hflip : fodcCoinvBraiding K H Γ =
      (TensorProduct.comm K (leftCoinvariants K H Γ) (leftCoinvariants K H Γ)).toLinearMap)
    (X Y : quantumHomTangentSpace K H Γ) :
    homLieBracket K H Γ X Y + homLieBracket K H Γ Y X = 0 := by
  have h := homLieBracketMap_eq_zero_of_transposeBraiding_fixed
    (χ := X ⊗ₜ[K] Y + Y ⊗ₜ[K] X) (by
      rw [transposeBraiding_eq_comm_of_braiding_eq_comm hflip]
      simp [add_comm])
  simpa only [map_add, homLieBracketMap_tmul] using h

/-- Remark 5.9 (`main.tex:820`, Hom-Jacobi identity): when `B` is the flip,
`[τ(X), [Y, Z]] + [τ(Y), [Z, X]] + [τ(Z), [X, Y]] = 0`. -/
theorem homLieBracket_homJacobi_of_braiding_eq_comm
    [Module.Finite K (quantumHomTangentSpace K H Γ)]
    (hflip : fodcCoinvBraiding K H Γ =
      (TensorProduct.comm K (leftCoinvariants K H Γ) (leftCoinvariants K H Γ)).toLinearMap)
    (X Y Z : quantumHomTangentSpace K H Γ) :
    homLieBracket K H Γ (twist (R := K) X) (homLieBracket K H Γ Y Z) +
      homLieBracket K H Γ (twist (R := K) Y) (homLieBracket K H Γ Z X) +
      homLieBracket K H Γ (twist (R := K) Z) (homLieBracket K H Γ X Y) = 0 := by
  have hanti : ∀ A B : quantumHomTangentSpace K H Γ,
      homLieBracket K H Γ A B = -homLieBracket K H Γ B A := fun A B ↦
    eq_neg_of_add_eq_zero_left (homLieBracket_antisymm_of_braiding_eq_comm hflip A B)
  have hJ := homLieBracket_jacobi_repaired (K := K) (H := H) (Γ := Γ) X Y Z
  rw [transposeBraiding_eq_comm_of_braiding_eq_comm hflip] at hJ
  simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, jacobiBraidedTerm_tmul] at hJ
  rw [hJ, hanti (homLieBracket K H Γ X Y) (twist (R := K) Z),
    hanti (homLieBracket K H Γ X Z) (twist (R := K) Y),
    hanti X Z]
  have hneg : homLieBracket K H Γ (twist (R := K) Y) (-homLieBracket K H Γ Z X) =
      -homLieBracket K H Γ (twist (R := K) Y) (homLieBracket K H Γ Z X) := by
    have h0 := homLieBracket_smul_right (-1 : K) (twist (R := K) Y) (homLieBracket K H Γ Z X)
    simpa only [neg_one_smul] using h0
  rw [hneg]
  abel

end FiniteDimensionalQuantumLie

end Papers.arxiv_1905_10639
