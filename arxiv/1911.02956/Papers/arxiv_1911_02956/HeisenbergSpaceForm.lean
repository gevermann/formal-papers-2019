module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Ssekajja, "On contact screen
   conformal null submanifolds", arXiv:1911.02956v1, https://arxiv.org/abs/1911.02956. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1911_02956.IndefiniteSasakian

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Standard Indefinite Heisenberg Sasakian Space Form and Boothby–Wang Horizontal Lifts

Concrete model of the standard indefinite Sasakian space form `ℝ^{2n+1}_{2q}(-3)` of constant
`φ̄`-sectional curvature `c = -3` and signature `(2(n - q) + 1, 2q)` on
`EuclideanSpace ℝ (Fin (2 * n + 1))`, with its pseudo-orthonormal frame `{E_a, F_a, ζ}`,
Levi-Civita connection, curvature tensor, Boothby–Wang horizontal projection/lift over
`(ℝ^{2n}_{2q}, g₀, J₀)`, and benchmark instances `ℝ⁵₂(-3)` and `ℝ⁹₄(-3)`, formalized in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_1911_02956.heisE`, `heisF`, `heisZeta`, `heisEta`, `heisPhi`, `heisMetricCLM`,
  `heisBasis`, `heisMetric`: global Heisenberg frame, contact `1`-form, endomorphism `φ`, and
  indefinite Sasakian metric on `EuclideanSpace ℝ (Fin (2 * n + 1))`.
- `Papers.arxiv_1911_02956.heisenbergIndefiniteSasakian`, `signature_heisenberg`,
  `isIndefiniteSasakian_heisenberg`, `isIndefiniteSasakianSpaceForm_heisenberg`: the indefinite
  Sasakian space form `ℝ^{2n+1}_{2q}(-3)` of signature `(2(n - q) + 1, 2q)` and `c = -3`.
- `Papers.arxiv_1911_02956.heisProjBase`, `heisHorizLiftVec`, `heisBaseMetric`, `heisBaseJ`,
  `heisEta_heisHorizLiftVec`, `heisMetricCLM_heisHorizLiftVec`, `heisPhi_heisHorizLiftVec`,
  `cov_heisHorizLift_heisHorizLiftVec`, `cov_heisHorizLift_heisZeta`: Boothby–Wang horizontal
  projection/lift and its Levi-Civita covariant derivative formulas.
- `Papers.arxiv_1911_02956.heisenbergR5_2`, `isIndefiniteSasakianSpaceForm_heisenbergR5_2`,
  `heisenbergR9_4`, `isIndefiniteSasakianSpaceForm_heisenbergR9_4`: explicit `ℝ⁵₂(-3)` and
  `ℝ⁹₄(-3)` instances.

## Source correspondence

- `main.tex`, Section 2, lines 113–133 (Eqs. (2.10)–(2.15)), and Section 3 (ambient space-form
  models `ℝ⁵₂(-3)` and `ℝ⁹₄(-3)`).
-/
public section
open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Papers.arxiv_1911_02956

private lemma bilin_nondegenerate_of_isSymm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hS : B.IsSymm)
    (hL : ∀ u, (∀ v, B u v = 0) → u = 0) : B.Nondegenerate :=
  ⟨hL, fun v hv ↦ hL v fun u ↦ by rw [hS.eq]; exact hv u⟩

private lemma linear1_eq_of_basis {ι V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (b : Module.Basis ι ℝ V) (f g : V → W)
    (hf_add : ∀ x y, f (x + y) = f x + f y) (hf_smul : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (hg_add : ∀ x y, g (x + y) = g x + g y) (hg_smul : ∀ (r : ℝ) x, g (r • x) = r • g x)
    (hb : ∀ i, f (b i) = g (b i)) (v : V) : f v = g v :=
  LinearMap.congr_fun (b.ext hb : (⟨⟨f, hf_add⟩, hf_smul⟩ : V →ₗ[ℝ] W) = ⟨⟨g, hg_add⟩, hg_smul⟩) v

/-! ### 1. Standard Indefinite Heisenberg Sasakian Structure `ℝ^{2n+1}_{2q}` -/

section HeisenbergModel
local notation:max "HeisSpace " n:arg => EuclideanSpace ℝ (Fin (2 * n + 1))
local notation:max "HeisBase " n:arg => EuclideanSpace ℝ (Fin (2 * n))
/-- `x_a` coordinate index `a ∈ {0, …, n - 1}` in `Fin (2 * n + 1)`. -/
@[expose] def idxX (n : ℕ) (a : Fin n) : Fin (2 * n + 1) := ⟨a.1, by omega⟩
/-- `y_a` coordinate index `n + a ∈ {n, …, 2n - 1}` in `Fin (2 * n + 1)`. -/
@[expose] def idxY (n : ℕ) (a : Fin n) : Fin (2 * n + 1) := ⟨n + a.1, by omega⟩
/-- Contact `z` coordinate index `2n` in `Fin (2 * n + 1)`. -/
@[expose] def idxZ (n : ℕ) : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
@[simp] lemma idxX_inj {n : ℕ} {a b : Fin n} : idxX n a = idxX n b ↔ a = b := by
  simp [idxX, Fin.ext_iff]
@[simp] lemma idxY_inj {n : ℕ} {a b : Fin n} : idxY n a = idxY n b ↔ a = b := by
  simp [idxY, Fin.ext_iff]
@[simp] lemma idxX_ne_idxY {n : ℕ} (a b : Fin n) : idxX n a ≠ idxY n b := by
  simp [idxX, idxY, Fin.ext_iff]; omega
@[simp] lemma idxY_ne_idxX {n : ℕ} (a b : Fin n) : idxY n a ≠ idxX n b :=
  (idxX_ne_idxY b a).symm
@[simp] lemma idxX_ne_idxZ {n : ℕ} (a : Fin n) : idxX n a ≠ idxZ n := by
  simp [idxX, idxZ, Fin.ext_iff]; omega
@[simp] lemma idxZ_ne_idxX {n : ℕ} (a : Fin n) : idxZ n ≠ idxX n a := (idxX_ne_idxZ a).symm
@[simp] lemma idxY_ne_idxZ {n : ℕ} (a : Fin n) : idxY n a ≠ idxZ n := by
  simp [idxY, idxZ, Fin.ext_iff]; omega
@[simp] lemma idxZ_ne_idxY {n : ℕ} (a : Fin n) : idxZ n ≠ idxY n a := (idxY_ne_idxZ a).symm
/-- Canonical equivalence `(Fin n ⊕ Fin n ⊕ Unit) ≃ Fin (2 * n + 1)`. -/
def heisIndexEquiv (n : ℕ) : (Fin n ⊕ Fin n ⊕ Unit) ≃ Fin (2 * n + 1) where
  toFun := fun | Sum.inl a => idxX n a | Sum.inr (Sum.inl a) => idxY n a
               | Sum.inr (Sum.inr _) => idxZ n
  invFun k := if hk1 : k.1 < n then Sum.inl ⟨k.1, hk1⟩
    else if hk2 : k.1 < 2 * n then Sum.inr (Sum.inl ⟨k.1 - n, by omega⟩) else Sum.inr (Sum.inr ())
  left_inv := by
    rintro (a | a | ⟨⟩); · simp [idxX]
    · have h1 : ¬ (n + a.1 < n) := by omega
      have h2 : n + a.1 < 2 * n := by omega
      simp [idxY, h1, h2]
    · simp [idxZ]; omega
  right_inv k := by
    by_cases hk1 : k.1 < n; · simp [hk1, idxX]
    · by_cases hk2 : k.1 < 2 * n <;> simp only [hk1, hk2, ↓reduceDIte, idxY, idxZ, Fin.ext_iff] <;>
        omega
/-- Continuous linear projection `x_a` on `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def coordX (n : ℕ) (a : Fin n) : HeisSpace n →L[ℝ] ℝ := EuclideanSpace.proj (idxX n a)
/-- Continuous linear projection `y_a` on `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def coordY (n : ℕ) (a : Fin n) : HeisSpace n →L[ℝ] ℝ := EuclideanSpace.proj (idxY n a)
/-- Continuous linear projection `z` on `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def coordZ (n : ℕ) : HeisSpace n →L[ℝ] ℝ := EuclideanSpace.proj (idxZ n)
theorem coordX_apply (n : ℕ) (a : Fin n) (p : HeisSpace n) : coordX n a p = p (idxX n a) := by rfl
theorem coordY_apply (n : ℕ) (a : Fin n) (p : HeisSpace n) : coordY n a p = p (idxY n a) := by rfl
theorem coordZ_apply (n : ℕ) (p : HeisSpace n) : coordZ n p = p (idxZ n) := by rfl
/-- Coordinate basis vector `∂_{x_a}` in `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def basisX (n : ℕ) (a : Fin n) : HeisSpace n :=
  EuclideanSpace.basisFun (Fin (2 * n + 1)) ℝ (idxX n a)
/-- Coordinate basis vector `∂_{y_a}` in `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def basisY (n : ℕ) (a : Fin n) : HeisSpace n :=
  EuclideanSpace.basisFun (Fin (2 * n + 1)) ℝ (idxY n a)
/-- Coordinate basis vector `∂_z` in `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def basisZ (n : ℕ) : HeisSpace n := EuclideanSpace.basisFun (Fin (2 * n + 1)) ℝ (idxZ n)
/-- Two vectors in `HeisSpace n` are equal iff their `coordX`, `coordY`, and `coordZ` agree. -/
theorem heisVec_ext {n : ℕ} {u v : HeisSpace n} (hx : ∀ a : Fin n, coordX n a u = coordX n a v)
    (hy : ∀ a : Fin n, coordY n a u = coordY n a v) (hz : coordZ n u = coordZ n v) : u = v := by
  ext k; obtain ⟨a | a | ⟨⟩, rfl⟩ := (heisIndexEquiv n).surjective k
  · exact hx a
  · exact hy a
  · exact hz
@[simp, grind =] lemma coordX_basisX (n : ℕ) (a b : Fin n) :
    coordX n a (basisX n b) = if a = b then 1 else 0 := by simp [coordX_apply, basisX]
@[simp, grind =] lemma coordX_basisY (n : ℕ) (a b : Fin n) :
    coordX n a (basisY n b) = 0 := by simp [coordX_apply, basisY]
@[simp, grind =] lemma coordX_basisZ (n : ℕ) (a : Fin n) :
    coordX n a (basisZ n) = 0 := by simp [coordX_apply, basisZ]
@[simp, grind =] lemma coordY_basisX (n : ℕ) (a b : Fin n) :
    coordY n a (basisX n b) = 0 := by simp [coordY_apply, basisX]
@[simp, grind =] lemma coordY_basisY (n : ℕ) (a b : Fin n) :
    coordY n a (basisY n b) = if a = b then 1 else 0 := by simp [coordY_apply, basisY]
@[simp, grind =] lemma coordY_basisZ (n : ℕ) (a : Fin n) :
    coordY n a (basisZ n) = 0 := by simp [coordY_apply, basisZ]
@[simp, grind =] lemma coordZ_basisX (n : ℕ) (a : Fin n) :
    coordZ n (basisX n a) = 0 := by simp [coordZ_apply, basisX]
@[simp, grind =] lemma coordZ_basisY (n : ℕ) (a : Fin n) :
    coordZ n (basisY n a) = 0 := by simp [coordZ_apply, basisY]
@[simp, grind =] lemma coordZ_basisZ (n : ℕ) :
    coordZ n (basisZ n) = 1 := by simp [coordZ_apply, basisZ]
/-- Global Heisenberg frame vector field `E_a(p) = 2 (∂_{x_a} + ε_a y_a ∂_z)`. -/
@[expose] def heisE (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) : HeisSpace n :=
  (2 : ℝ) • (basisX n a + (ε a * coordY n a p) • basisZ n)
/-- Global Heisenberg frame vector field `F_a(p) = 2 ∂_{y_a}`. -/
@[expose] def heisF (n : ℕ) (a : Fin n) (_p : HeisSpace n) : HeisSpace n := (2 : ℝ) • basisY n a
/-- Characteristic Reeb vector field `ζ(p) = 2 ∂_z` of the Heisenberg model. -/
@[expose] def heisZeta (n : ℕ) (_p : HeisSpace n) : HeisSpace n := (2 : ℝ) • basisZ n
/-- Contact `1`-form `η_p = (1 / 2) (dz - ∑_{a=1}^n ε_a y_a dx_a)` at `p`. -/
def heisEta (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) : HeisSpace n →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (coordZ n - ∑ a : Fin n, (ε a * coordY n a p) • coordX n a)
/-- Almost contact endomorphism `φ_p` (`φ_p(E_a) = -F_a`, `φ_p(F_a) = E_a`, `φ_p(ζ) = 0`). -/
def heisPhi (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) : HeisSpace n →L[ℝ] HeisSpace n :=
  ∑ a : Fin n, ((coordY n a).smulRight (basisX n a + (ε a * coordY n a p) • basisZ n) -
    (coordX n a).smulRight (basisY n a))
/-- Indefinite Sasakian metric `g_p = η_p ⊗ η_p + (1 / 4) ∑_{a=1}^n ε_a (dx_a² + dy_a²)`. -/
def heisMetricCLM (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    HeisSpace n →L[ℝ] HeisSpace n →L[ℝ] ℝ :=
  (heisEta n ε p).smulRight (heisEta n ε p) + (1 / 4 : ℝ) • ∑ a : Fin n,
    ε a • ((coordX n a).smulRight (coordX n a) + (coordY n a).smulRight (coordY n a))

theorem heisEta_apply (n : ℕ) (ε : Fin n → ℝ) (p u : HeisSpace n) :
    heisEta n ε p u =
      (1 / 2 : ℝ) * (coordZ n u - ∑ a : Fin n, ε a * coordY n a p * coordX n a u) := by
  simp [heisEta, mul_assoc]
theorem heisPhi_apply (n : ℕ) (ε : Fin n → ℝ) (p u : HeisSpace n) :
    heisPhi n ε p u = ∑ a : Fin n,
      (coordY n a u • (basisX n a + (ε a * coordY n a p) • basisZ n) -
        coordX n a u • basisY n a) := by simp [heisPhi]
theorem heisMetricCLM_apply (n : ℕ) (ε : Fin n → ℝ) (p u v : HeisSpace n) :
    heisMetricCLM n ε p u v = heisEta n ε p u * heisEta n ε p v +
      (1 / 4 : ℝ) * ∑ a : Fin n,
        ε a * (coordX n a u * coordX n a v + coordY n a u * coordY n a v) := by
  simp only [heisMetricCLM, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]

@[simp] private lemma coordX_heisE (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    coordX n a (heisE n ε b p) = if a = b then 2 else 0 := by simp [heisE]
@[simp] private lemma coordY_heisE (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    coordY n a (heisE n ε b p) = 0 := by simp [heisE]
@[simp] private lemma coordZ_heisE (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    coordZ n (heisE n ε a p) = 2 * ε a * coordY n a p := by simp [heisE]; ring
@[simp] private lemma coordX_heisF (n : ℕ) (a b : Fin n) (p : HeisSpace n) :
    coordX n a (heisF n b p) = 0 := by simp [heisF]
@[simp] private lemma coordY_heisF (n : ℕ) (a b : Fin n) (p : HeisSpace n) :
    coordY n a (heisF n b p) = if a = b then 2 else 0 := by simp [heisF]
@[simp] private lemma coordZ_heisF (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    coordZ n (heisF n a p) = 0 := by simp [heisF]
@[simp] private lemma coordX_heisZeta (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    coordX n a (heisZeta n p) = 0 := by simp [heisZeta]
@[simp] private lemma coordY_heisZeta (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    coordY n a (heisZeta n p) = 0 := by simp [heisZeta]
@[simp] private lemma coordZ_heisZeta (n : ℕ) (p : HeisSpace n) :
    coordZ n (heisZeta n p) = 2 := by simp [heisZeta]
@[simp] private lemma coordX_heisPhi (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p u : HeisSpace n) :
    coordX n a (heisPhi n ε p u) = coordY n a u := by rw [heisPhi_apply, map_sum]; simp
@[simp] private lemma coordY_heisPhi (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p u : HeisSpace n) :
    coordY n a (heisPhi n ε p u) = -coordX n a u := by rw [heisPhi_apply, map_sum]; simp
@[simp] private lemma coordZ_heisPhi (n : ℕ) (ε : Fin n → ℝ) (p u : HeisSpace n) :
    coordZ n (heisPhi n ε p u) = ∑ a : Fin n, ε a * coordY n a p * coordY n a u := by
  rw [heisPhi_apply, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_sub, map_smul, map_add, smul_eq_mul, coordZ_basisX, coordZ_basisZ,
    coordZ_basisY, mul_zero, zero_add, mul_one, sub_zero]; ring
@[simp, grind =] theorem heisEta_heisZeta (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    heisEta n ε p (heisZeta n p) = 1 := by simp [heisEta_apply]
@[simp, grind =] theorem heisEta_heisE (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    heisEta n ε p (heisE n ε a p) = 0 := by simp [heisEta_apply]; ring
@[simp, grind =] theorem heisEta_heisF (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    heisEta n ε p (heisF n a p) = 0 := by simp [heisEta_apply]
@[simp, grind =] theorem heisEta_heisPhi (n : ℕ) (ε : Fin n → ℝ) (p u : HeisSpace n) :
    heisEta n ε p (heisPhi n ε p u) = 0 := by simp [heisEta_apply]
@[simp, grind =] theorem heisPhi_apply_heisPhi (n : ℕ) (ε : Fin n → ℝ) (p u : HeisSpace n) :
    heisPhi n ε p (heisPhi n ε p u) = -u + heisEta n ε p u • heisZeta n p := by
  refine heisVec_ext (fun a ↦ by simp) (fun a ↦ by simp) ?_
  simp only [coordZ_heisPhi, coordY_heisPhi, map_add, map_neg, map_smul, smul_eq_mul,
    coordZ_heisZeta, heisEta_apply]
  have hsum : (∑ a : Fin n, ε a * coordY n a p * -coordX n a u) =
      -(∑ a : Fin n, ε a * coordY n a p * coordX n a u) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]; ring
@[simp, grind =] theorem heisPhi_heisE (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    heisPhi n ε p (heisE n ε a p) = -heisF n a p :=
  heisVec_ext (fun b ↦ by simp) (fun b ↦ by simp [eq_comm]) (by simp)
@[simp, grind =] theorem heisPhi_heisF (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    heisPhi n ε p (heisF n a p) = heisE n ε a p :=
  heisVec_ext (fun b ↦ by simp [eq_comm]) (fun b ↦ by simp) (by simp [eq_comm]; ring)
@[simp, grind =] theorem heisPhi_heisZeta (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    heisPhi n ε p (heisZeta n p) = 0 :=
  heisVec_ext (fun b ↦ by simp) (fun b ↦ by simp) (by simp)

/-- Pointwise `TauCeti.AlmostContactStructure` of the Heisenberg model at `p`. -/
def heisAlmostContact (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    TauCeti.AlmostContactStructure (TangentSpace 𝓘(ℝ, HeisSpace n) p) :=
  ⟨(heisPhi n ε p).toLinearMap, heisZeta n p, (heisEta n ε p).toLinearMap,
    heisEta_heisZeta n ε p, heisPhi_apply_heisPhi n ε p⟩
/-- Indexed Heisenberg frame `Fin n ⊕ Fin n ⊕ Unit → ℝ^{2n+1}` combining `E_a`, `F_a`, and `ζ`. -/
def heisFrameVec (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    (Fin n ⊕ Fin n ⊕ Unit) → HeisSpace n :=
  fun | Sum.inl a => heisE n ε a p | Sum.inr (Sum.inl a) => heisF n a p
      | Sum.inr (Sum.inr _) => heisZeta n p
/-- Causal sign vector `(ε_a, ε_a, +1)` of the Heisenberg frame `{E_a, F_a, ζ}`. -/
def heisFrameSign {n : ℕ} (ε : Fin n → ℝ) : (Fin n ⊕ Fin n ⊕ Unit) → ℝ :=
  fun | Sum.inl a => ε a | Sum.inr (Sum.inl a) => ε a | Sum.inr (Sum.inr _) => 1
/-- Global `Module.Basis` of `ℝ^{2n+1}` at `p` given by `{E_a(p), F_a(p), ζ(p)}`. -/
def heisBasis (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    Module.Basis (Fin n ⊕ Fin n ⊕ Unit) ℝ (HeisSpace n) := by
  refine basisOfLinearIndependentOfCardEqFinrank (b := heisFrameVec n ε p) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro g hg
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, heisFrameVec] at hg
    have hx (b : Fin n) : g (Sum.inl b) = 0 := by
      have h := congrArg (coordX n b) hg
      simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, coordX_heisE, coordX_heisF,
        coordX_heisZeta, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, add_zero] at h; linarith
    have hy (b : Fin n) : g (Sum.inr (Sum.inl b)) = 0 := by
      have h := congrArg (coordY n b) hg
      simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, coordY_heisE, coordY_heisF,
        coordY_heisZeta, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, add_zero, zero_add] at h; linarith
    have hz : g (Sum.inr (Sum.inr ())) = 0 := by
      simp only [hx, hy, zero_smul, Finset.sum_const_zero, zero_add] at hg
      have h := congrArg (coordZ n) hg
      simp only [map_smul, map_zero, smul_eq_mul, coordZ_heisZeta] at h; linarith
    rintro (b | b | ⟨⟩); · exact hx b
    · exact hy b
    · exact hz
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, finrank_euclideanSpace]
    omega
@[simp] theorem heisBasis_apply (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n)
    (i : Fin n ⊕ Fin n ⊕ Unit) : heisBasis n ε p i = heisFrameVec n ε p i := by simp [heisBasis]
@[simp] theorem heisMetricCLM_heisE_heisE (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisE n ε a p) (heisE n ε b p) = if a = b then ε a else 0 := by
  rw [heisMetricCLM_apply]
  simp only [heisEta_heisE, zero_mul, zero_add, coordX_heisE, coordY_heisE, add_zero, ite_mul,
    mul_ite, mul_zero, zero_mul]
  split_ifs with hab; · subst hab; simp; ring
  · simp [Ne.symm hab]
@[simp] theorem heisMetricCLM_heisF_heisF (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisF n a p) (heisF n b p) = if a = b then ε a else 0 := by
  rw [heisMetricCLM_apply]
  simp only [heisEta_heisF, zero_mul, zero_add, coordX_heisF, coordY_heisF, zero_add, ite_mul,
    mul_ite, mul_zero, zero_mul]
  split_ifs with hab; · subst hab; simp; ring
  · simp [Ne.symm hab]

@[simp] theorem heisMetricCLM_heisE_heisF (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisE n ε a p) (heisF n b p) = 0 := by simp [heisMetricCLM_apply]
@[simp] theorem heisMetricCLM_heisF_heisE (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisF n a p) (heisE n ε b p) = 0 := by simp [heisMetricCLM_apply]
@[simp] theorem heisMetricCLM_heisE_heisZeta (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisE n ε a p) (heisZeta n p) = 0 := by simp [heisMetricCLM_apply]
@[simp] theorem heisMetricCLM_heisZeta_heisE (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisZeta n p) (heisE n ε a p) = 0 := by simp [heisMetricCLM_apply]
@[simp] theorem heisMetricCLM_heisF_heisZeta (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisF n a p) (heisZeta n p) = 0 := by simp [heisMetricCLM_apply]
@[simp] theorem heisMetricCLM_heisZeta_heisF (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisZeta n p) (heisF n a p) = 0 := by simp [heisMetricCLM_apply]
@[simp] theorem heisMetricCLM_heisZeta_heisZeta (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    heisMetricCLM n ε p (heisZeta n p) (heisZeta n p) = 1 := by simp [heisMetricCLM_apply]
/-- Pseudo-orthonormality of `heisBasis` with respect to `heisMetricCLM`. -/
theorem heisMetricCLM_heisBasis (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n)
    (i j : Fin n ⊕ Fin n ⊕ Unit) :
    heisMetricCLM n ε p (heisBasis n ε p i) (heisBasis n ε p j) =
      if i = j then heisFrameSign ε i else 0 := by
  rcases i with a | a | ⟨⟩ <;> rcases j with b | b | ⟨⟩ <;>
    simp [heisBasis_apply, heisFrameVec, heisFrameSign]
private lemma heisMetricCLM_isSymm (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    (heisMetricCLM n ε p).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    change heisMetricCLM n ε p u v = heisMetricCLM n ε p v u
    rw [heisMetricCLM_apply, heisMetricCLM_apply]; congr 1; · ring
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring⟩
private lemma heisMetricCLM_nondegenerate (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (p : HeisSpace n) : (heisMetricCLM n ε p).toBilinForm.Nondegenerate := by
  refine bilin_nondegenerate_of_isSymm (heisMetricCLM_isSymm n ε p) fun u hu ↦ ?_
  have hεa (a : Fin n) : ε a ≠ 0 := fun h0 ↦
    zero_ne_one ((zero_pow (by norm_num) : (0 : ℝ) ^ 2 = 0).symm.trans (h0 ▸ hε a))
  have hε0 (i : Fin n ⊕ Fin n ⊕ Unit) : heisFrameSign ε i ≠ 0 := by
    rcases i with a | a | ⟨⟩ <;> simp [heisFrameSign, hεa]
  rw [← (heisBasis n ε p).sum_repr u]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := hu (heisBasis n ε p i)
  change heisMetricCLM n ε p u (heisBasis n ε p i) = 0 at hi
  rw [← (heisBasis n ε p).sum_repr u, map_sum] at hi
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    heisMetricCLM_heisBasis, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hi
  rw [(mul_eq_zero.mp hi).resolve_right (hε0 i), zero_smul]

private lemma contMDiff_trivial_section {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : B → E} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, B) (𝓘(ℝ, B).prod 𝓘(ℝ, E)) ∞
      (fun x ↦ TotalSpace.mk' E x (f x : Bundle.Trivial B E x)) := by
  intro x; rw [contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_id, (contMDiff_iff_contDiff.mpr hf).contMDiffAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [Bundle.Trivial.eq_trivialization B E (trivializationAt E (Bundle.Trivial B E) _)]
      rfl)⟩

/-- Smooth nondegenerate semi-Riemannian metric of the Heisenberg model on `HeisSpace n`. -/
def heisMetric (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))))
      (M := EuclideanSpace ℝ (Fin (2 * n + 1))) where
  toContMDiffSection :=
    ⟨heisMetricCLM n ε, by
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, HeisSpace n)) (M := HeisSpace n)
        (V := TangentSpace 𝓘(ℝ, HeisSpace n))
        (W := fun y ↦ TangentSpace 𝓘(ℝ, HeisSpace n) y →L[ℝ] ℝ)
        (heisMetricCLM n ε)).2 fun X hX ↦ ?_
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, HeisSpace n)) (M := HeisSpace n)
        (V := TangentSpace 𝓘(ℝ, HeisSpace n)) (W := Bundle.Trivial (HeisSpace n) ℝ)
        (fun p ↦ heisMetricCLM n ε p (X p))).2 fun Y hY ↦ ?_
      let X' : HeisSpace n → HeisSpace n := X; let Y' : HeisSpace n → HeisSpace n := Y
      have hX' : ContDiff ℝ ∞ X' := contMDiff_vectorSpace_iff_contDiff.mp hX
      have hY' : ContDiff ℝ ∞ Y' := contMDiff_vectorSpace_iff_contDiff.mp hY
      refine contMDiff_trivial_section (B := HeisSpace n) (E := ℝ)
        (f := fun p ↦ heisMetricCLM n ε p (X' p) (Y' p)) ?_
      have heq : (fun p : HeisSpace n ↦ heisMetricCLM n ε p (X' p) (Y' p)) = fun p ↦
          heisEta n ε p (X' p) * heisEta n ε p (Y' p) + (1 / 4 : ℝ) * ∑ a : Fin n,
            ε a * (coordX n a (X' p) * coordX n a (Y' p) +
              coordY n a (X' p) * coordY n a (Y' p)) :=
        funext fun p ↦ heisMetricCLM_apply n ε p (X' p) (Y' p)
      rw [heq]; simp only [heisEta_apply]; fun_prop⟩
  symm := heisMetricCLM_isSymm n ε
  nondegenerate := heisMetricCLM_nondegenerate n ε hε

@[simp, grind =] theorem heisMetric_apply (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (p : HeisSpace n) (u v : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    heisMetric n ε hε p u v = heisMetricCLM n ε p u v := by rfl

/-- Exact signature `(2 * (n - q) + 1, 2 * q)` of `heisMetric n ε hε` at `p`. -/
theorem signature_heisMetric (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1) (p : HeisSpace n) :
    (heisMetric n ε hε).signature p =
      (2 * (n - (Finset.univ.filter (fun a : Fin n ↦ ε a = -1)).card) + 1,
        2 * (Finset.univ.filter (fun a : Fin n ↦ ε a = -1)).card) := by
  classical
  let B := (heisMetricCLM n ε p).toBilinForm
  have hs_pm (i : Fin n ⊕ Fin n ⊕ Unit) : heisFrameSign ε i = 1 ∨ heisFrameSign ε i = -1 := by
    rcases i with a | a | ⟨⟩; · exact sq_eq_one_iff.mp (hε a)
    · exact sq_eq_one_iff.mp (hε a)
    · simp [heisFrameSign]
  let Ip := {i : Fin n ⊕ Fin n ⊕ Unit // heisFrameSign ε i = 1}
  let In := {i : Fin n ⊕ Fin n ⊕ Unit // heisFrameSign ε i = -1}
  have horth (s : ℝ) : B.iIsOrtho
      (fun x : {i : Fin n ⊕ Fin n ⊕ Unit // heisFrameSign ε i = s} ↦ heisBasis n ε p x.1) :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun x y hxy ↦ by
      have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      change heisMetricCLM n ε p (heisBasis n ε p x.1) (heisBasis n ε p y.1) = 0
      rw [heisMetricCLM_heisBasis]; simp [hne]
  have hle_p : Fintype.card Ip ≤ sigPos B.toQuadraticMap :=
    LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B (horth 1) fun x ↦ by
      change 0 < heisMetricCLM n ε p (heisBasis n ε p x.1) (heisBasis n ε p x.1)
      rw [heisMetricCLM_heisBasis]; simp [x.2]
  have hle_n : Fintype.card In ≤ sigNeg B.toQuadraticMap :=
    LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B (horth (-1)) fun x ↦ by
      change heisMetricCLM n ε p (heisBasis n ε p x.1) (heisBasis n ε p x.1) < 0
      rw [heisMetricCLM_heisBasis]; simp [x.2]
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
    ((heisMetricCLM_nondegenerate n ε hε p).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (heisMetricCLM_isSymm n ε p)))
  change sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = Module.finrank ℝ (HeisSpace n) at hsum
  rw [finrank_euclideanSpace, Fintype.card_fin] at hsum
  let eIn : ({a : Fin n // ε a = -1} ⊕ {a : Fin n // ε a = -1}) ≃ In :=
    { toFun := fun | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
                   | Sum.inr ⟨a, ha⟩ => ⟨Sum.inr (Sum.inl a), ha⟩
      invFun := fun
        | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩
        | ⟨Sum.inr (Sum.inl a), ha⟩ => Sum.inr ⟨a, ha⟩
        | ⟨Sum.inr (Sum.inr ()), ha⟩ => False.elim (by simp [heisFrameSign] at ha; norm_num at ha)
      left_inv := by rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;> rfl
      right_inv := by
        rintro ⟨a | a | ⟨⟩, ha⟩; · rfl
        · rfl
        · exact False.elim (by simp [heisFrameSign] at ha; norm_num at ha) }
  have hcard_n : Fintype.card In = 2 * (Finset.univ.filter (fun a : Fin n ↦ ε a = -1)).card := by
    rw [← Fintype.card_congr eIn, Fintype.card_sum, Fintype.card_subtype]; omega
  have hcard_tot : Fintype.card Ip + Fintype.card In = 2 * n + 1 := by
    have heq_p : Fintype.card Ip =
        Fintype.card {i : Fin n ⊕ Fin n ⊕ Unit // ¬ heisFrameSign ε i = -1} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by
        rcases hs_pm i with h | h <;> simp [h] <;> norm_num)
    have hcompl := Fintype.card_congr
      (Equiv.sumCompl (fun i : Fin n ⊕ Fin n ⊕ Unit ↦ heisFrameSign ε i = -1))
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique] at hcompl
    change Fintype.card In +
      Fintype.card {i : Fin n ⊕ Fin n ⊕ Unit // ¬ heisFrameSign ε i = -1} = n + (n + 1) at hcompl
    omega
  have hle_q : (Finset.univ.filter (fun a : Fin n ↦ ε a = -1)).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun a ↦ ε a = -1)
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst]
    change sigPos B.toQuadraticMap = _; omega
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd]
    change sigNeg B.toQuadraticMap = _; omega
/-- Standard **indefinite Sasakian Heisenberg model** `ℝ^{2n+1}_{2q}` on
`EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
def heisenbergIndefiniteSasakian (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) :
    IndefiniteAlmostContactMetricStructure
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) (EuclideanSpace ℝ (Fin (2 * n + 1))) where
  toAlmostContact := heisAlmostContact n ε
  metric := heisMetric n ε hε
  contMDiff_ζ := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  contMDiff_φ := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, HeisSpace n)) (M := HeisSpace n)
      (V := TangentSpace 𝓘(ℝ, HeisSpace n)) (W := TangentSpace 𝓘(ℝ, HeisSpace n))
      (fun p ↦ (heisAlmostContact n ε p).φ.toContinuousLinearMap)).2 fun X hX ↦ ?_
    let X' : HeisSpace n → HeisSpace n := X
    have hX' : ContDiff ℝ ∞ X' := contMDiff_vectorSpace_iff_contDiff.mp hX
    have hval : ContDiff ℝ ∞ (fun p : HeisSpace n ↦ heisPhi n ε p (X' p)) := by
      have heq : (fun p ↦ heisPhi n ε p (X' p)) = fun p ↦
          ∑ a : Fin n, (coordY n a (X' p) • (basisX n a + (ε a * coordY n a p) • basisZ n) -
            coordX n a (X' p) • basisY n a) := funext fun p ↦ heisPhi_apply n ε p (X' p)
      rw [heq]; fun_prop
    exact contMDiff_vectorSpace_iff_contDiff.mpr hval
  metric_φ_φ p u v := by
    let u' : HeisSpace n := u; let v' : HeisSpace n := v
    change heisMetricCLM n ε p (heisPhi n ε p u') (heisPhi n ε p v') =
      heisMetricCLM n ε p u' v' - heisEta n ε p u' * heisEta n ε p v'
    rw [heisMetricCLM_apply, heisMetricCLM_apply]
    simp only [heisEta_heisPhi, mul_zero, zero_add, coordX_heisPhi, coordY_heisPhi]
    have hsum : (∑ a : Fin n, ε a * (coordY n a u' * coordY n a v' +
        -coordX n a u' * -coordX n a v')) =
        ∑ a : Fin n, ε a * (coordX n a u' * coordX n a v' + coordY n a u' * coordY n a v') :=
      Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum]; ring
  indefinite p := by
    rw [signature_heisMetric n ε hε p]; obtain ⟨a, ha⟩ := hneg
    have hpos : 0 < (Finset.univ.filter (fun b : Fin n ↦ ε b = -1)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    dsimp only; omega
@[simp, grind =] theorem heisenbergIndefiniteSasakian_φ (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1) (p : HeisSpace n)
    (u : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    (heisenbergIndefiniteSasakian n ε hε hneg).φ p u = heisPhi n ε p u := by rfl
@[simp, grind =] theorem heisenbergIndefiniteSasakian_ζ (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).ζ p = heisZeta n p := by rfl
@[simp, grind =] theorem heisenbergIndefiniteSasakian_η (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1) (p : HeisSpace n)
    (u : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    (heisenbergIndefiniteSasakian n ε hε hneg).η p u = heisEta n ε p u := by rfl
@[simp, grind =] theorem heisenbergIndefiniteSasakian_metric (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1) :
    (heisenbergIndefiniteSasakian n ε hε hneg).metric = heisMetric n ε hε := by rfl
/-- Signature of `heisenbergIndefiniteSasakian` at `p`. -/
theorem signature_heisenberg (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).metric.signature p =
      (2 * (n - (Finset.univ.filter (fun a : Fin n ↦ ε a = -1)).card) + 1,
        2 * (Finset.univ.filter (fun a : Fin n ↦ ε a = -1)).card) :=
  signature_heisMetric n ε hε p
/-! ### 2. Frame Lie Brackets, Levi-Civita Connection, and Space-Form Curvature `c = -3` -/

/-- Tangent-section view of `heisE n ε a`. -/
abbrev heisESec (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    TangentSpace 𝓘(ℝ, HeisSpace n) p := heisE n ε a p
/-- Tangent-section view of `heisF n a`. -/
abbrev heisFSec (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    TangentSpace 𝓘(ℝ, HeisSpace n) p := heisF n a p
/-- Tangent-section view of `heisZeta n`. -/
abbrev heisZetaSec (n : ℕ) (p : HeisSpace n) :
    TangentSpace 𝓘(ℝ, HeisSpace n) p := heisZeta n p
theorem contMDiff_heisE (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) : CMDiff ∞ (T% (heisESec n ε a)) := by
  refine contMDiff_vectorSpace_iff_contDiff.mpr ?_
  change ContDiff ℝ ∞ (fun p : HeisSpace n ↦
    (2 : ℝ) • (basisX n a + (ε a * coordY n a p) • basisZ n)); fun_prop
theorem contMDiff_heisF (n : ℕ) (a : Fin n) : CMDiff ∞ (T% (heisFSec n a)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
theorem contMDiff_heisZeta (n : ℕ) : CMDiff ∞ (T% (heisZetaSec n)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
private lemma fderiv_heisE (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p u : HeisSpace n) :
    fderiv ℝ (heisE n ε a) p u = (ε a * coordY n a u) • heisZeta n p := by
  let L : HeisSpace n →L[ℝ] HeisSpace n := (2 * ε a) • (coordY n a).smulRight (basisZ n)
  have heq : heisE n ε a = fun q ↦ (2 : ℝ) • basisX n a + L q := by
    ext q k; simp only [heisE, L, PiLp.add_apply, PiLp.smul_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  rw [(by rw [heq]; exact L.hasFDerivAt.const_add ((2 : ℝ) • basisX n a) :
    HasFDerivAt (heisE n ε a) L p).fderiv]
  simp only [L, heisZeta, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]; ring_nf
@[simp] theorem mlieBracket_heisE_heisE (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisESec n ε a) (heisESec n ε b) p = 0 := by
  rw [congrFun VectorField.mlieBracket_eq_lieBracket p]
  change fderiv ℝ (heisE n ε b) p (heisE n ε a p) - fderiv ℝ (heisE n ε a) p (heisE n ε b p) = 0
  rw [fderiv_heisE, fderiv_heisE]; simp
@[simp] theorem mlieBracket_heisF_heisF (n : ℕ) (a b : Fin n) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisFSec n a) (heisFSec n b) p = 0 :=
  VectorField.mlieBracket_const_model_space _ _ p
@[simp] theorem mlieBracket_heisZeta_heisZeta (n : ℕ) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisZetaSec n) (heisZetaSec n) p = 0 :=
  VectorField.mlieBracket_const_model_space _ _ p
@[simp] theorem mlieBracket_heisE_heisZeta (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisESec n ε a) (heisZetaSec n) p = 0 := by
  change mlieBracket 𝓘(ℝ, HeisSpace n) (heisESec n ε a) (fun _ ↦ (2 : ℝ) • basisZ n) p = 0
  rw [VectorField.mlieBracket_const_right_model_space]
  change -(fderiv ℝ (heisE n ε a) p ((2 : ℝ) • basisZ n)) = 0; rw [fderiv_heisE]; simp
@[simp] theorem mlieBracket_heisZeta_heisE (n : ℕ) (ε : Fin n → ℝ) (a : Fin n) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisZetaSec n) (heisESec n ε a) p = 0 := by
  rw [mlieBracket_swap_apply, mlieBracket_heisE_heisZeta, neg_zero]
@[simp] theorem mlieBracket_heisF_heisZeta (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisFSec n a) (heisZetaSec n) p = 0 :=
  VectorField.mlieBracket_const_model_space _ _ p
@[simp] theorem mlieBracket_heisZeta_heisF (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisZetaSec n) (heisFSec n a) p = 0 :=
  VectorField.mlieBracket_const_model_space _ _ p
/-- Canonical Heisenberg commutator `[E_a, F_b] = -2 ε_a δ_{ab} ζ`. -/
@[simp] theorem mlieBracket_heisE_heisF (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisESec n ε a) (heisFSec n b) p =
      if a = b then (-2 * ε a) • heisZetaSec n p else 0 := by
  change mlieBracket 𝓘(ℝ, HeisSpace n) (heisESec n ε a) (fun _ ↦ (2 : ℝ) • basisY n b) p = _
  rw [VectorField.mlieBracket_const_right_model_space]
  change -(fderiv ℝ (heisE n ε a) p (heisF n b p)) =
    (if a = b then (-2 * ε a) • heisZeta n p else 0)
  rw [fderiv_heisE, coordY_heisF]; split_ifs <;> simp; ring_nf
@[simp] theorem mlieBracket_heisF_heisE (n : ℕ) (ε : Fin n → ℝ) (a b : Fin n) (p : HeisSpace n) :
    mlieBracket 𝓘(ℝ, HeisSpace n) (heisFSec n a) (heisESec n ε b) p =
      if b = a then (2 * ε b) • heisZetaSec n p else 0 := by
  rw [mlieBracket_swap_apply, mlieBracket_heisE_heisF]
  split_ifs with h
  · subst h; change -((-2 * ε b) • heisZeta n p) = (2 * ε b) • heisZeta n p; module
  · exact neg_zero
private def heisFrameSec (n : ℕ) (ε : Fin n → ℝ) :
    (Fin n ⊕ Fin n ⊕ Unit) → Π p : HeisSpace n, TangentSpace 𝓘(ℝ, HeisSpace n) p :=
  fun | Sum.inl a => heisESec n ε a | Sum.inr (Sum.inl a) => heisFSec n a
      | Sum.inr (Sum.inr _) => heisZetaSec n
private lemma contMDiff_heisFrameSec (n : ℕ) (ε : Fin n → ℝ) (i : Fin n ⊕ Fin n ⊕ Unit) :
    CMDiff ∞ (T% (heisFrameSec n ε i)) := by
  rcases i with a | a | ⟨⟩; · exact contMDiff_heisE n ε a
  · exact contMDiff_heisF n a
  · exact contMDiff_heisZeta n
private def toTang {n : ℕ} {p : HeisSpace n} (v : HeisSpace n) :
    TangentSpace 𝓘(ℝ, HeisSpace n) p := v
private def ofTang {n : ℕ} {p : HeisSpace n} (v : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    HeisSpace n := v
private lemma heisFrameSec_eq (n : ℕ) (ε : Fin n → ℝ) (i : Fin n ⊕ Fin n ⊕ Unit)
    (p : HeisSpace n) : ofTang (heisFrameSec n ε i p) = heisFrameVec n ε p i := by
  rcases i with a | a | ⟨⟩ <;> rfl
private lemma ofTang_injective {n : ℕ} {p : HeisSpace n} :
    Function.Injective (ofTang (n := n) (p := p)) := fun _ _ h ↦ h
@[simp] private lemma ofTang_zero {n : ℕ} {p : HeisSpace n} :
    ofTang (0 : TangentSpace 𝓘(ℝ, HeisSpace n) p) = 0 := rfl
@[simp] private lemma ofTang_add {n : ℕ} {p : HeisSpace n}
    (u v : TangentSpace 𝓘(ℝ, HeisSpace n) p) : ofTang (u + v) = ofTang u + ofTang v := rfl
@[simp] private lemma ofTang_sub {n : ℕ} {p : HeisSpace n}
    (u v : TangentSpace 𝓘(ℝ, HeisSpace n) p) : ofTang (u - v) = ofTang u - ofTang v := rfl
@[simp] private lemma ofTang_neg {n : ℕ} {p : HeisSpace n}
    (u : TangentSpace 𝓘(ℝ, HeisSpace n) p) : ofTang (-u) = -ofTang u := rfl
@[simp] private lemma ofTang_smul {n : ℕ} {p : HeisSpace n} (r : ℝ)
    (u : TangentSpace 𝓘(ℝ, HeisSpace n) p) : ofTang (r • u) = r • ofTang u := rfl
@[simp] private lemma ofTang_sum {ι : Type*} {n : ℕ} {p : HeisSpace n} (s : Finset ι)
    (f : ι → TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    ofTang (∑ i ∈ s, f i) = ∑ i ∈ s, ofTang (f i) := rfl
@[simp] private lemma ofTang_ite {n : ℕ} {p : HeisSpace n} (P : Prop) [Decidable P]
    (u v : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    ofTang (if P then u else v) = if P then ofTang u else ofTang v := by split_ifs <;> rfl
@[simp] private lemma ofTang_heisESec {n : ℕ} {ε : Fin n → ℝ} {a : Fin n} {p : HeisSpace n} :
    ofTang (heisESec n ε a p) = heisE n ε a p := rfl
@[simp] private lemma ofTang_heisFSec {n : ℕ} {a : Fin n} {p : HeisSpace n} :
    ofTang (heisFSec n a p) = heisF n a p := rfl
@[simp] private lemma ofTang_heisZetaSec {n : ℕ} {p : HeisSpace n} :
    ofTang (heisZetaSec n p) = heisZeta n p := rfl
private lemma metric_cov_eq_of_koszul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E)}
    {cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E))}
    (hcov : g.IsLeviCivitaConnection cov) (p : E) {X Y Z : Π y : E, TangentSpace 𝓘(ℝ, E) y}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) {cYZ cZX cXY : ℝ}
    (hYZ : (fun y : E ↦ g y (Y y) (Z y)) = fun _ ↦ cYZ)
    (hZX : (fun y : E ↦ g y (Z y) (X y)) = fun _ ↦ cZX)
    (hXY : (fun y : E ↦ g y (X y) (Y y)) = fun _ ↦ cXY) {w : TangentSpace 𝓘(ℝ, E) p}
    (hw : 2 * g p w (Z p) = g p (mlieBracket 𝓘(ℝ, E) X Y p) (Z p) -
      g p (mlieBracket 𝓘(ℝ, E) X Z p) (Y p) - g p (mlieBracket 𝓘(ℝ, E) Y Z p) (X p)) :
    g p (cov Y p (X p)) (Z p) = g p w (Z p) := by
  have hkos := hcov.two_apply_eq_koszul hX hY hZ (x := p)
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply, hYZ, hZX, hXY, mvfderiv_const,
    mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, zero_apply, add_zero, sub_zero,
    zero_add] at hkos
  exact mul_left_cancel₀ two_ne_zero (hkos.trans hw.symm)
private lemma cov_frame_eq_of_isLeviCivita (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, HeisSpace n)) (M := HeisSpace n)}
    (hg : ∀ y u v, g y u v = heisMetricCLM n ε y (ofTang u) (ofTang v))
    {cov : CovariantDerivative 𝓘(ℝ, HeisSpace n) (HeisSpace n) (TangentSpace 𝓘(ℝ, HeisSpace n))}
    (hcov : g.IsLeviCivitaConnection cov) (p : HeisSpace n)
    (i j : Fin n ⊕ Fin n ⊕ Unit) (w : TangentSpace 𝓘(ℝ, HeisSpace n) p)
    (hw : ∀ k : Fin n ⊕ Fin n ⊕ Unit,
      2 * g p w (heisFrameSec n ε k p) =
        g p (mlieBracket 𝓘(ℝ, HeisSpace n) (heisFrameSec n ε i) (heisFrameSec n ε j) p)
          (heisFrameSec n ε k p) -
        g p (mlieBracket 𝓘(ℝ, HeisSpace n) (heisFrameSec n ε i) (heisFrameSec n ε k) p)
          (heisFrameSec n ε j p) -
        g p (mlieBracket 𝓘(ℝ, HeisSpace n) (heisFrameSec n ε j) (heisFrameSec n ε k) p)
          (heisFrameSec n ε i p)) :
    cov (heisFrameSec n ε j) p (heisFrameSec n ε i p) = w := by
  refine ofTang_injective (sub_eq_zero.mp
    ((heisMetricCLM_nondegenerate n ε hε p).1 _ fun v ↦ ?_))
  suffices hbas : ∀ k : Fin n ⊕ Fin n ⊕ Unit,
      heisMetricCLM n ε p
        (ofTang (cov (heisFrameSec n ε j) p (heisFrameSec n ε i p)) - ofTang w)
        (heisFrameVec n ε p k) = 0 by
    change heisMetricCLM n ε p _ v = 0; rw [← (heisBasis n ε p).sum_repr v, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, smul_eq_mul, heisBasis_apply, hbas k, mul_zero]
  intro k
  have hconst (r s : Fin n ⊕ Fin n ⊕ Unit) :
      (fun y ↦ g y (heisFrameSec n ε r y) (heisFrameSec n ε s y)) =
        fun _ ↦ (if r = s then heisFrameSign ε r else 0) :=
    funext fun y ↦ by
      rw [hg, heisFrameSec_eq, heisFrameSec_eq, ← heisBasis_apply,
        ← heisBasis_apply, heisMetricCLM_heisBasis]
  have heq := metric_cov_eq_of_koszul_const hcov p
    ((contMDiff_heisFrameSec n ε i).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_heisFrameSec n ε j).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_heisFrameSec n ε k).contMDiffAt.mdifferentiableAt (by simp))
    (hconst j k) (hconst k i) (hconst i j) (hw k)
  rw [hg, hg, heisFrameSec_eq] at heq
  rw [map_sub, sub_apply, sub_eq_zero]; exact heq

@[simp] theorem cov_heisE_heisE (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a b : Fin n) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisESec n ε b) p (heisESec n ε a p) = 0 := by
  refine cov_frame_eq_of_isLeviCivita n ε hε (fun _ _ _ ↦ rfl)
    (heisenbergIndefiniteSasakian n ε hε hneg).isLeviCivitaConnection p (Sum.inl a) (Sum.inl b)
    0 fun k ↦ ?_
  rcases k with c | c | ⟨⟩ <;> dsimp only [heisFrameSec]
  · simp
  · by_cases hac : a = c <;> by_cases hbc : b = c <;> simp [hac, hbc]
  · simp
@[simp] theorem cov_heisF_heisF (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a b : Fin n) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisFSec n b) p (heisFSec n a p) = 0 := by
  refine cov_frame_eq_of_isLeviCivita n ε hε (fun _ _ _ ↦ rfl)
    (heisenbergIndefiniteSasakian n ε hε hneg).isLeviCivitaConnection p (Sum.inr (Sum.inl a))
    (Sum.inr (Sum.inl b)) 0 fun k ↦ ?_
  rcases k with c | c | ⟨⟩ <;> dsimp only [heisFrameSec]
  · by_cases hab : a = b; · subst hab; by_cases hca : c = a <;> simp [hca]
    · by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [hab, Ne.symm hab, hca, hcb]
  · simp
  · simp
@[simp] theorem cov_heisZeta_heisZeta (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisZetaSec n) p (heisZetaSec n p) = 0 := by
  refine cov_frame_eq_of_isLeviCivita n ε hε (fun _ _ _ ↦ rfl)
    (heisenbergIndefiniteSasakian n ε hε hneg).isLeviCivitaConnection p (Sum.inr (Sum.inr ()))
    (Sum.inr (Sum.inr ())) 0 fun k ↦ ?_
  rcases k with c | c | ⟨⟩ <;> dsimp only [heisFrameSec] <;> simp
@[simp] theorem cov_heisE_heisF (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a b : Fin n) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisFSec n b) p (heisESec n ε a p) =
      if a = b then (-ε a) • heisZetaSec n p else 0 := by
  refine cov_frame_eq_of_isLeviCivita n ε hε (fun _ _ _ ↦ rfl)
    (heisenbergIndefiniteSasakian n ε hε hneg).isLeviCivitaConnection p (Sum.inl a)
    (Sum.inr (Sum.inl b)) (if a = b then (-ε a) • heisZetaSec n p else 0) fun k ↦ ?_
  rcases k with c | c | ⟨⟩ <;> dsimp only [heisFrameSec]
  · by_cases hab : a = b <;> by_cases hcb : c = b <;> simp [hab, hcb]
  · by_cases hab : a = b; · subst hab; by_cases hac : a = c <;> simp [hac]
    · by_cases hac : a = c; · subst hac; simp [hab]
      · by_cases hcb : c = b <;> simp [hab, hac, hcb]
  · by_cases hab : a = b; · subst hab; simp
    · simp [hab]
@[simp] theorem cov_heisF_heisE (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a b : Fin n) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisESec n ε b) p (heisFSec n a p) =
      if b = a then ε b • heisZetaSec n p else 0 := by
  have ht := (heisenbergIndefiniteSasakian n ε hε hneg).cov_sub_cov_eq_mlieBracket
    ((contMDiff_heisF n a).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_heisE n ε b).contMDiffAt.mdifferentiableAt (by simp)) (x := p)
  rw [eq_add_of_sub_eq' ht, cov_heisE_heisF, mlieBracket_heisF_heisE]; split_ifs <;> simp; module
@[simp] theorem cov_heisE_heisZeta (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a : Fin n) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisZetaSec n) p (heisESec n ε a p) =
      heisFSec n a p := by
  refine cov_frame_eq_of_isLeviCivita n ε hε (fun _ _ _ ↦ rfl)
    (heisenbergIndefiniteSasakian n ε hε hneg).isLeviCivitaConnection p (Sum.inl a)
    (Sum.inr (Sum.inr ())) (heisFSec n a p) fun k ↦ ?_
  rcases k with c | c | ⟨⟩ <;> dsimp only [heisFrameSec]; · simp
  · by_cases hac : a = c <;> simp [hac]
  · simp
@[simp] theorem cov_heisZeta_heisE (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a : Fin n) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisESec n ε a) p (heisZetaSec n p) =
      heisFSec n a p := by
  have ht := (heisenbergIndefiniteSasakian n ε hε hneg).cov_sub_cov_eq_mlieBracket
    ((contMDiff_heisZeta n).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_heisE n ε a).contMDiffAt.mdifferentiableAt (by simp)) (x := p)
  rw [eq_add_of_sub_eq' ht, cov_heisE_heisZeta, mlieBracket_heisZeta_heisE, add_zero]
@[simp] theorem cov_heisF_heisZeta (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a : Fin n) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisZetaSec n) p (heisFSec n a p) =
      -heisESec n ε a p := by
  refine cov_frame_eq_of_isLeviCivita n ε hε (fun _ _ _ ↦ rfl)
    (heisenbergIndefiniteSasakian n ε hε hneg).isLeviCivitaConnection p (Sum.inr (Sum.inl a))
    (Sum.inr (Sum.inr ())) (-heisESec n ε a p) fun k ↦ ?_
  rcases k with c | c | ⟨⟩ <;> dsimp only [heisFrameSec]
  · by_cases hac : a = c; · subst hac; simp
    · simp [hac, Ne.symm hac]
  · simp
  · simp
@[simp] theorem cov_heisZeta_heisF (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a : Fin n) (p : HeisSpace n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisFSec n a) p (heisZetaSec n p) =
      -heisESec n ε a p := by
  have ht := (heisenbergIndefiniteSasakian n ε hε hneg).cov_sub_cov_eq_mlieBracket
    ((contMDiff_heisZeta n).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_heisF n a).contMDiffAt.mdifferentiableAt (by simp)) (x := p)
  rw [eq_add_of_sub_eq' ht, cov_heisF_heisZeta, mlieBracket_heisZeta_heisF, add_zero]
private lemma cov_const_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E))) (r : ℝ)
    {f : Π q : E, TangentSpace 𝓘(ℝ, E) q} {p : E} (hf : DifferentiableAt ℝ f p)
    (z : TangentSpace 𝓘(ℝ, E) p) : cov (fun q ↦ r • f q) p z = r • cov f p z := by
  have heq : (fun q ↦ r • f q) = (fun _ : E ↦ r) • f := rfl
  rw [heq, cov.isCovariantDerivativeOnUniv.leibniz
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hf)
    (mdifferentiableAt_const (c := r)) (Set.mem_univ p)]; simp [mvfderiv_const]
private lemma cov_neg_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E)))
    {f : Π q : E, TangentSpace 𝓘(ℝ, E) q} {p : E} (hf : DifferentiableAt ℝ f p)
    (z : TangentSpace 𝓘(ℝ, E) p) : cov (fun q ↦ -f q) p z = -cov f p z := by
  have heq : (fun q ↦ -f q) = fun q ↦ (-1 : ℝ) • f q := by ext q; simp
  rw [heq, cov_const_smul_apply cov (-1) hf z, neg_one_smul]
@[simp] private lemma cov_zero_sec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E))) (p : E)
    (z : TangentSpace 𝓘(ℝ, E) p) : cov (fun q ↦ (0 : TangentSpace 𝓘(ℝ, E) q)) p z = 0 := by
  change cov 0 p z = 0; rw [cov.zero]; rfl
@[simp] private lemma cov_ite_smul_zeta (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (P : Prop) [Decidable P] (r : ℝ) (p : HeisSpace n)
    (z : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov
      (fun q ↦ if P then r • heisZetaSec n q else 0) p z =
      if P then r • (heisenbergIndefiniteSasakian n ε hε hneg).cov (heisZetaSec n) p z else 0 := by
  split_ifs
  · exact cov_const_smul_apply _ r (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
      ((contMDiff_heisZeta n).contMDiffAt.mdifferentiableAt (by simp))) z
  · exact cov_zero_sec_apply _ p z
@[simp] private lemma cov_apply_ite_smul_zeta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E)))
    (X : Π q : E, TangentSpace 𝓘(ℝ, E) q) (P : Prop) [Decidable P] (r : ℝ) (p : E)
    (z : TangentSpace 𝓘(ℝ, E) p) :
    cov X p (if P then r • z else 0) = if P then r • cov X p z else 0 := by split_ifs <;> simp
@[simp] private lemma cov_neg_heisE (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a : Fin n) (p : HeisSpace n) (z : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (fun q ↦ -heisESec n ε a q) p z =
      -(heisenbergIndefiniteSasakian n ε hε hneg).cov (heisESec n ε a) p z :=
  cov_neg_apply _ (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
    ((contMDiff_heisE n ε a).contMDiffAt.mdifferentiableAt (by simp))) z
@[simp] private lemma cov_neg_heisF (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (a : Fin n) (p : HeisSpace n) (z : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov (fun q ↦ -heisFSec n a q) p z =
      -(heisenbergIndefiniteSasakian n ε hε hneg).cov (heisFSec n a) p z :=
  cov_neg_apply _ (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
    ((contMDiff_heisF n a).contMDiffAt.mdifferentiableAt (by simp))) z
/-- **Theorem**: `heisenbergIndefiniteSasakian n ε hε hneg` is an **indefinite Sasakian manifold**.
-/
theorem isIndefiniteSasakian_heisenberg (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) :
    (heisenbergIndefiniteSasakian n ε hε hneg).IsIndefiniteSasakian := by
  let S := heisenbergIndefiniteSasakian n ε hε hneg
  change S.IsIndefiniteSasakian
  rw [IndefiniteAlmostContactMetricStructure.isIndefiniteSasakian_def]; intro p u v
  let b : Module.Basis (Fin n ⊕ Fin n ⊕ Unit) ℝ (TangentSpace 𝓘(ℝ, HeisSpace n) p) :=
    heisBasis n ε p
  have hb (k : Fin n ⊕ Fin n ⊕ Unit) : b k = heisFrameSec n ε k p := by
    rcases k with a | a | ⟨⟩ <;> exact heisBasis_apply n ε p _
  refine linear1_eq_of_basis b
    (fun u' ↦ S.covDerivPhi p u' v) (fun u' ↦ S.metric p u' v • S.ζ p - S.η p v • u')
    (fun x y ↦ by simp only [map_add, LinearMap.add_apply])
    (fun r x ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun x y ↦ by simp only [map_add, add_apply]; module)
    (fun r x ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; module)
    (fun i ↦ linear1_eq_of_basis b
      (fun v' ↦ S.covDerivPhi p (b i) v')
      (fun v' ↦ S.metric p (b i) v' • S.ζ p - S.η p v' • b i)
      (fun x y ↦ map_add _ x y) (fun r x ↦ map_smul _ r x)
      (fun x y ↦ by simp only [map_add]; module)
      (fun r x ↦ by simp only [map_smul, smul_eq_mul]; module)
      (fun j ↦ ?_) v) u
  rw [hb i, hb j, S.covDerivPhi_apply
    ((contMDiff_heisFrameSec n ε j).contMDiffAt.mdifferentiableAt (by simp))
    (heisFrameSec n ε i p)]
  have hm (x y : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
      S.metric p x y = heisMetricCLM n ε p (ofTang x) (ofTang y) := rfl
  have hη (x : TangentSpace 𝓘(ℝ, HeisSpace n) p) : S.η p x = heisEta n ε p (ofTang x) := rfl
  have hφ (x : TangentSpace 𝓘(ℝ, HeisSpace n) p) : ofTang (S.φ p x) = heisPhi n ε p (ofTang x) :=
    rfl
  have hζ : ofTang (S.ζ p) = heisZeta n p := rfl
  rcases j with c | c | ⟨⟩ <;> dsimp only [heisFrameSec]
  · have hφE : (fun y ↦ S.φ y (heisESec n ε c y)) = fun y ↦ -heisFSec n c y :=
      funext fun y ↦ heisPhi_heisE n ε c y
    rw [hφE]; rcases i with a | a | ⟨⟩ <;> dsimp only [heisFrameSec] <;>
      refine ofTang_injective ?_ <;>
      simp only [hφ, hζ, hm, hη, S, cov_neg_heisF, cov_heisE_heisE, cov_heisE_heisF,
        cov_heisF_heisE, cov_heisF_heisF, cov_heisZeta_heisE, cov_heisZeta_heisF,
        ofTang_sub, ofTang_neg, ofTang_smul, ofTang_ite, ofTang_zero,
        ofTang_heisESec, ofTang_heisFSec, ofTang_heisZetaSec]
    · by_cases hac : a = c <;> simp [hac]
    · by_cases hca : c = a <;> simp [hca]
    · simp
  · have hφF : (fun y ↦ S.φ y (heisFSec n c y)) = heisESec n ε c :=
      funext fun y ↦ heisPhi_heisF n ε c y
    rw [hφF]; rcases i with a | a | ⟨⟩ <;> dsimp only [heisFrameSec] <;>
      refine ofTang_injective ?_ <;>
      simp only [hφ, hζ, hm, hη, S, cov_heisE_heisE, cov_heisE_heisF, cov_heisF_heisE,
        cov_heisF_heisF, cov_heisZeta_heisE, cov_heisZeta_heisF,
        ofTang_sub, ofTang_neg, ofTang_smul, ofTang_ite, ofTang_zero,
        ofTang_heisESec, ofTang_heisFSec, ofTang_heisZetaSec]
    · by_cases hac : a = c <;> simp [hac]
    · by_cases hca : c = a <;> simp [hca, eq_comm]
    · simp
  · have hφZ : (fun y ↦ S.φ y (heisZetaSec n y)) = 0 := funext fun y ↦ heisPhi_heisZeta n ε y
    rw [hφZ, S.cov.zero, Pi.zero_apply, zero_apply]
    rcases i with a | a | ⟨⟩ <;> dsimp only [heisFrameSec] <;>
      refine ofTang_injective ?_ <;>
      simp only [hφ, hζ, hm, hη, S, cov_heisE_heisZeta, cov_heisF_heisZeta, cov_heisZeta_heisZeta,
        ofTang_sub, ofTang_neg, ofTang_smul, ofTang_zero, ofTang_heisESec, ofTang_heisFSec,
        ofTang_heisZetaSec] <;>
      simp

private def heisCurvRHS (n : ℕ) (ε : Fin n → ℝ) (p u v w : HeisSpace n) : HeisSpace n :=
  (-4 : ℝ) • ((heisEta n ε p u * heisEta n ε p w) • v - (heisEta n ε p v * heisEta n ε p w) • u +
    (heisMetricCLM n ε p u w * heisEta n ε p v) • heisZeta n p -
    (heisMetricCLM n ε p v w * heisEta n ε p u) • heisZeta n p +
    heisMetricCLM n ε p (heisPhi n ε p v) w • heisPhi n ε p u -
    heisMetricCLM n ε p (heisPhi n ε p u) w • heisPhi n ε p v -
    (2 * heisMetricCLM n ε p (heisPhi n ε p u) v) • heisPhi n ε p w)

private lemma heisCurv_horiz (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (p : HeisSpace n) (i' j' k' : Fin n ⊕ Fin n ⊕ Unit)
    (hor : (∃ a c, i' = Sum.inl a ∧ j' = Sum.inl c) ∨
      (∃ a c, i' = Sum.inr (Sum.inl a) ∧ j' = Sum.inr (Sum.inl c)) ∨
      (∃ a c, i' = Sum.inl a ∧ j' = Sum.inr (Sum.inl c))) :
    ofTang ((4 : ℝ) • (heisenbergIndefiniteSasakian n ε hε hneg).cov.curvatureTensor p
      (heisFrameSec n ε i' p) (heisFrameSec n ε j' p) (heisFrameSec n ε k' p)) =
      heisCurvRHS n ε p (ofTang (heisFrameSec n ε i' p)) (ofTang (heisFrameSec n ε j' p))
        (ofTang (heisFrameSec n ε k' p)) := by
  rw [ofTang_smul, (heisenbergIndefiniteSasakian n ε hε hneg).cov.curvatureTensor_apply p
    (contMDiff_heisFrameSec n ε i') (contMDiff_heisFrameSec n ε j')
    (contMDiff_heisFrameSec n ε k'), CovariantDerivative.curvatureOperator_apply, heisCurvRHS]
  rcases hor with ⟨a, c, rfl, rfl⟩ | ⟨a, c, rfl, rfl⟩ | ⟨a, c, rfl, rfl⟩ <;>
    rcases k' with d | d | ⟨⟩ <;> dsimp only [heisFrameSec] <;>
    simp only [cov_heisE_heisE, cov_heisF_heisF, cov_heisZeta_heisZeta, cov_heisE_heisF,
      cov_heisF_heisE, cov_heisE_heisZeta, cov_heisZeta_heisE, cov_heisF_heisZeta,
      cov_heisZeta_heisF, cov_ite_smul_zeta, cov_apply_ite_smul_zeta, cov_neg_heisE,
      cov_zero_sec_apply, mlieBracket_heisE_heisE, mlieBracket_heisF_heisF,
      mlieBracket_heisE_heisF, map_zero, sub_zero, zero_sub, ofTang_sub, ofTang_neg,
      ofTang_smul, ofTang_ite, ofTang_zero, ofTang_heisESec, ofTang_heisFSec,
      ofTang_heisZetaSec]
  · simp
  · by_cases hcd : c = d <;> by_cases had : a = d <;> simp [hcd, had]
  · by_cases hac : a = c <;> simp [hac, Ne.symm]
  · by_cases hcd : c = d <;> by_cases had : a = d
    · subst hcd; subst had; simp
    · subst hcd; simp [had, Ne.symm had]
    · subst had; simp [hcd, Ne.symm hcd]
    · simp [hcd, had, Ne.symm hcd, Ne.symm had]
  · simp
  · by_cases hca : c = a; · subst hca; simp
    · simp [hca, Ne.symm hca]
  · by_cases hdc : d = c <;> by_cases hac : a = c
    · subst hdc; subst hac; simp; module
    · subst hdc; simp [hac]
    · subst hac; simp [hdc, Ne.symm hdc]
    · simp [hdc, Ne.symm hdc, hac]
  · by_cases had : a = d <;> by_cases hac : a = c
    · subst had; subst hac; simp; module
    · subst had; simp [hac]
    · subst hac; simp [had]
    · simp [had, hac]
  · by_cases hac : a = c <;> simp [hac]

private lemma heisCurv_zeta (n : ℕ) (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (p : HeisSpace n) (i' j' k' : Fin n ⊕ Fin n ⊕ Unit)
    (hvert : (∃ a, i' = Sum.inl a ∧ j' = Sum.inr (Sum.inr ())) ∨
      (∃ a, i' = Sum.inr (Sum.inl a) ∧ j' = Sum.inr (Sum.inr ()))) :
    ofTang ((4 : ℝ) • (heisenbergIndefiniteSasakian n ε hε hneg).cov.curvatureTensor p
      (heisFrameSec n ε i' p) (heisFrameSec n ε j' p) (heisFrameSec n ε k' p)) =
      heisCurvRHS n ε p (ofTang (heisFrameSec n ε i' p)) (ofTang (heisFrameSec n ε j' p))
        (ofTang (heisFrameSec n ε k' p)) := by
  rw [ofTang_smul, (heisenbergIndefiniteSasakian n ε hε hneg).cov.curvatureTensor_apply p
    (contMDiff_heisFrameSec n ε i') (contMDiff_heisFrameSec n ε j')
    (contMDiff_heisFrameSec n ε k'), CovariantDerivative.curvatureOperator_apply, heisCurvRHS]
  rcases hvert with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;>
    rcases k' with d | d | ⟨⟩ <;> dsimp only [heisFrameSec] <;>
    simp only [cov_heisE_heisE, cov_heisF_heisF, cov_heisZeta_heisZeta, cov_heisE_heisF,
      cov_heisF_heisE, cov_heisE_heisZeta, cov_heisZeta_heisE, cov_heisF_heisZeta,
      cov_heisZeta_heisF, cov_ite_smul_zeta, cov_neg_heisE, cov_zero_sec_apply,
      mlieBracket_heisE_heisZeta, mlieBracket_heisF_heisZeta, map_zero, sub_zero, zero_sub,
      ofTang_sub, ofTang_neg, ofTang_smul, ofTang_ite, ofTang_zero, ofTang_heisESec,
      ofTang_heisFSec, ofTang_heisZetaSec]
  · by_cases had : a = d <;> simp [had]
  · by_cases had : a = d <;> simp [had]
  · simp
  · by_cases hda : d = a <;> simp [hda]
  · by_cases hda : d = a
    · subst hda; simp
    · simp [hda, Ne.symm hda]
  · simp

/-- **Main Model Theorem**: `heisenbergIndefiniteSasakian n ε hε hneg` is an **indefinite Sasakian
space form `ℝ^{2n+1}_{2q}(-3)` of constant `φ`-sectional curvature `c = -3`**. -/
theorem isIndefiniteSasakianSpaceForm_heisenberg (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1) :
    (heisenbergIndefiniteSasakian n ε hε hneg).IsIndefiniteSasakianSpaceForm (-3) := by
  let S := heisenbergIndefiniteSasakian n ε hε hneg
  change S.IsIndefiniteSasakianSpaceForm (-3)
  rw [IndefiniteAlmostContactMetricStructure.isIndefiniteSasakianSpaceForm_def]
  refine ⟨isIndefiniteSasakian_heisenberg n ε hε hneg, fun p u v w ↦ ?_⟩
  let b : Module.Basis (Fin n ⊕ Fin n ⊕ Unit) ℝ (TangentSpace 𝓘(ℝ, HeisSpace n) p) :=
    heisBasis n ε p
  have hb (m : Fin n ⊕ Fin n ⊕ Unit) : b m = heisFrameSec n ε m p := by
    rcases m with a | a | ⟨⟩ <;> exact heisBasis_apply n ε p _
  let Rt (u' v' w' : TangentSpace 𝓘(ℝ, HeisSpace n) p) : TangentSpace 𝓘(ℝ, HeisSpace n) p :=
    ((-3 : ℝ) + 3) • (S.metric p v' w' • u' - S.metric p u' w' • v') +
      ((-3 : ℝ) - 1) • ((S.η p u' * S.η p w') • v' - (S.η p v' * S.η p w') • u' +
        (S.metric p u' w' * S.η p v') • S.ζ p - (S.metric p v' w' * S.η p u') • S.ζ p +
        S.metric p (S.φ p v') w' • S.φ p u' - S.metric p (S.φ p u') w' • S.φ p v' -
        (2 * S.metric p (S.φ p u') v') • S.φ p w')
  refine linear1_eq_of_basis b
    (fun u' ↦ (4 : ℝ) • S.cov.curvatureTensor p u' v w) (fun u' ↦ Rt u' v w)
    (fun x y ↦ by simp only [map_add, LinearMap.add_apply, smul_add])
    (fun r x ↦ by simp only [map_smul, LinearMap.smul_apply, smul_comm (4 : ℝ) r])
    (fun x y ↦ by simp only [Rt, map_add, add_apply]; module)
    (fun r x ↦ by simp only [Rt, map_smul, smul_apply, smul_eq_mul]; module)
    (fun i ↦ linear1_eq_of_basis b
      (fun v' ↦ (4 : ℝ) • S.cov.curvatureTensor p (b i) v' w) (fun v' ↦ Rt (b i) v' w)
      (fun x y ↦ by simp only [map_add, LinearMap.add_apply, smul_add])
      (fun r x ↦ by simp only [map_smul, LinearMap.smul_apply, smul_comm (4 : ℝ) r])
      (fun x y ↦ by simp only [Rt, map_add, add_apply]; module)
      (fun r x ↦ by simp only [Rt, map_smul, smul_apply, smul_eq_mul]; module)
      (fun j ↦ linear1_eq_of_basis b
        (fun w' ↦ (4 : ℝ) • S.cov.curvatureTensor p (b i) (b j) w') (fun w' ↦ Rt (b i) (b j) w')
        (fun x y ↦ by simp only [map_add, smul_add])
        (fun r x ↦ by simp only [map_smul, smul_comm (4 : ℝ) r])
        (fun x y ↦ by simp only [Rt, map_add]; module)
        (fun r x ↦ by simp only [Rt, map_smul, smul_eq_mul]; module)
        (fun k ↦ ?_) w) v) u
  rw [hb i, hb j, hb k]
  have hanti_L (u' v' w' : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
      (4 : ℝ) • S.cov.curvatureTensor p v' u' w' =
        -((4 : ℝ) • S.cov.curvatureTensor p u' v' w') := by
    rw [S.cov.curvatureTensor_antisymm p v' u', LinearMap.neg_apply, smul_neg]
  have hanti_R (u' v' w' : TangentSpace 𝓘(ℝ, HeisSpace n) p) : Rt v' u' w' = -Rt u' v' w' := by
    dsimp only [Rt]
    have hskew : S.metric p (S.φ p v') u' = -S.metric p (S.φ p u') v' := by
      rw [S.metric_φ_left, S.metric.apply_comm]
    rw [hskew]; module
  have hm (x y : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
      S.metric p x y = heisMetricCLM n ε p (ofTang x) (ofTang y) := rfl
  have hη (x : TangentSpace 𝓘(ℝ, HeisSpace n) p) : S.η p x = heisEta n ε p (ofTang x) := rfl
  have hφ (x : TangentSpace 𝓘(ℝ, HeisSpace n) p) : ofTang (S.φ p x) = heisPhi n ε p (ofTang x) :=
    rfl
  have hζ : ofTang (S.ζ p) = heisZeta n p := rfl
  have hRt_of (u' v' w' : TangentSpace 𝓘(ℝ, HeisSpace n) p) :
      ofTang (Rt u' v' w') = heisCurvRHS n ε p (ofTang u') (ofTang v') (ofTang w') := by
    dsimp only [Rt, heisCurvRHS]
    simp only [ofTang_add, ofTang_sub, ofTang_smul, hm, hη, hφ, hζ]; module
  have hH {i' j'} (h : (∃ a c, i' = Sum.inl a ∧ j' = Sum.inl c) ∨
      (∃ a c, i' = Sum.inr (Sum.inl a) ∧ j' = Sum.inr (Sum.inl c)) ∨
      (∃ a c, i' = Sum.inl a ∧ j' = Sum.inr (Sum.inl c))) :
      (4 : ℝ) • S.cov.curvatureTensor p (heisFrameSec n ε i' p) (heisFrameSec n ε j' p)
        (heisFrameSec n ε k p) =
        Rt (heisFrameSec n ε i' p) (heisFrameSec n ε j' p) (heisFrameSec n ε k p) :=
    ofTang_injective ((heisCurv_horiz n ε hε hneg p i' j' k h).trans (hRt_of _ _ _).symm)
  have hV {i' j'} (h : (∃ a, i' = Sum.inl a ∧ j' = Sum.inr (Sum.inr ())) ∨
      (∃ a, i' = Sum.inr (Sum.inl a) ∧ j' = Sum.inr (Sum.inr ()))) :
      (4 : ℝ) • S.cov.curvatureTensor p (heisFrameSec n ε i' p) (heisFrameSec n ε j' p)
        (heisFrameSec n ε k p) =
        Rt (heisFrameSec n ε i' p) (heisFrameSec n ε j' p) (heisFrameSec n ε k p) :=
    ofTang_injective ((heisCurv_zeta n ε hε hneg p i' j' k h).trans (hRt_of _ _ _).symm)
  rcases i with a | a | u <;> rcases j with c | c | v
  · exact hH (Or.inl ⟨a, c, rfl, rfl⟩)
  · exact hH (Or.inr (Or.inr ⟨a, c, rfl, rfl⟩))
  · cases v; exact hV (Or.inl ⟨a, rfl, rfl⟩)
  · rw [hanti_L, hanti_R, hH (Or.inr (Or.inr ⟨c, a, rfl, rfl⟩))]
  · exact hH (Or.inr (Or.inl ⟨a, c, rfl, rfl⟩))
  · cases v; exact hV (Or.inr ⟨a, rfl, rfl⟩)
  · cases u; rw [hanti_L, hanti_R, hV (Or.inl ⟨c, rfl, rfl⟩)]
  · cases u; rw [hanti_L, hanti_R, hV (Or.inr ⟨c, rfl, rfl⟩)]
  · rw [S.cov.curvatureTensor_self, LinearMap.zero_apply, smul_zero]
    dsimp only [heisFrameSec]; refine ofTang_injective ?_
    rw [ofTang_zero, hRt_of, heisCurvRHS]; simp

/-! ### 3. Boothby–Wang Horizontal Projection and Lift Infrastructure -/

/-- `x_a` coordinate index `a ∈ {0, …, n - 1}` in the horizontal base `Fin (2 * n)`. -/
@[expose] def idxX0 {n : ℕ} (a : Fin n) : Fin (2 * n) := ⟨a.1, by omega⟩
/-- `y_a` coordinate index `n + a ∈ {n, …, 2n - 1}` in the horizontal base `Fin (2 * n)`. -/
@[expose] def idxY0 {n : ℕ} (a : Fin n) : Fin (2 * n) := ⟨n + a.1, by omega⟩
@[simp] lemma idxX0_inj {n : ℕ} {a b : Fin n} : idxX0 a = idxX0 b ↔ a = b := by
  simp [idxX0, Fin.ext_iff]
@[simp] lemma idxY0_inj {n : ℕ} {a b : Fin n} : idxY0 a = idxY0 b ↔ a = b := by
  simp [idxY0, Fin.ext_iff]
@[simp] lemma idxX0_ne_idxY0 {n : ℕ} (a b : Fin n) : idxX0 a ≠ idxY0 b := by
  simp [idxX0, idxY0, Fin.ext_iff]; omega
@[simp] lemma idxY0_ne_idxX0 {n : ℕ} (a b : Fin n) : idxY0 a ≠ idxX0 b :=
  (idxX0_ne_idxY0 b a).symm
/-- Canonical equivalence `(Fin n ⊕ Fin n) ≃ Fin (2 * n)`. -/
def heisBaseIndexEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ Fin (2 * n) where
  toFun := fun | Sum.inl a => idxX0 a | Sum.inr a => idxY0 a
  invFun k := if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - n, by omega⟩
  left_inv := by
    rintro (a | a); · simp [idxX0]
    · have h1 : ¬ (n + a.1 < n) := by omega
      simp [idxY0, h1]
  right_inv k := by
    by_cases hk : k.1 < n; · simp [hk, idxX0]
    · simp only [hk, ↓reduceDIte, idxY0, Fin.ext_iff]; omega
/-- Continuous linear projection `x_a` on the base `EuclideanSpace ℝ (Fin (2 * n))`. -/
@[expose] def coordX0 (n : ℕ) (a : Fin n) : HeisBase n →L[ℝ] ℝ := EuclideanSpace.proj (idxX0 a)
/-- Continuous linear projection `y_a` on the base `EuclideanSpace ℝ (Fin (2 * n))`. -/
@[expose] def coordY0 (n : ℕ) (a : Fin n) : HeisBase n →L[ℝ] ℝ := EuclideanSpace.proj (idxY0 a)
theorem coordX0_apply (n : ℕ) (a : Fin n) (u₀ : HeisBase n) : coordX0 n a u₀ = u₀ (idxX0 a) := rfl
theorem coordY0_apply (n : ℕ) (a : Fin n) (u₀ : HeisBase n) : coordY0 n a u₀ = u₀ (idxY0 a) := rfl
/-- Coordinate basis vector `∂_{x_a}` in `EuclideanSpace ℝ (Fin (2 * n))`. -/
@[expose] def basisX0 (n : ℕ) (a : Fin n) : HeisBase n :=
  EuclideanSpace.basisFun (Fin (2 * n)) ℝ (idxX0 a)
/-- Coordinate basis vector `∂_{y_a}` in `EuclideanSpace ℝ (Fin (2 * n))`. -/
@[expose] def basisY0 (n : ℕ) (a : Fin n) : HeisBase n :=
  EuclideanSpace.basisFun (Fin (2 * n)) ℝ (idxY0 a)
/-- Two vectors in `HeisBase n` are equal iff their `coordX0` and `coordY0` coordinates agree. -/
theorem heisBaseVec_ext {n : ℕ} {u₀ v₀ : HeisBase n}
    (hx : ∀ a : Fin n, coordX0 n a u₀ = coordX0 n a v₀)
    (hy : ∀ a : Fin n, coordY0 n a u₀ = coordY0 n a v₀) : u₀ = v₀ := by
  ext k; obtain ⟨a | a, rfl⟩ := (heisBaseIndexEquiv n).surjective k
  · exact hx a
  · exact hy a
@[simp, grind =] lemma coordX0_basisX0 (n : ℕ) (a b : Fin n) :
    coordX0 n a (basisX0 n b) = if a = b then 1 else 0 := by simp [coordX0_apply, basisX0]
@[simp, grind =] lemma coordX0_basisY0 (n : ℕ) (a b : Fin n) :
    coordX0 n a (basisY0 n b) = 0 := by simp [coordX0_apply, basisY0]
@[simp, grind =] lemma coordY0_basisX0 (n : ℕ) (a b : Fin n) :
    coordY0 n a (basisX0 n b) = 0 := by simp [coordY0_apply, basisX0]
@[simp, grind =] lemma coordY0_basisY0 (n : ℕ) (a b : Fin n) :
    coordY0 n a (basisY0 n b) = if a = b then 1 else 0 := by simp [coordY0_apply, basisY0]

/-- Boothby–Wang horizontal base projection `(x, y, z) ↦ (x, y)` dropping `z` (`idxZ n`). -/
def heisProjBase (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  ∑ a : Fin n, ((coordX n a).smulRight (basisX0 n a) + (coordY n a).smulRight (basisY0 n a))
theorem heisProjBase_apply_sum (n : ℕ) (p : HeisSpace n) :
    heisProjBase n p = ∑ a : Fin n, (coordX n a p • basisX0 n a + coordY n a p • basisY0 n a) := by
  simp [heisProjBase]
@[simp, grind =] theorem coordX0_heisProjBase (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    coordX0 n a (heisProjBase n p) = coordX n a p := by rw [heisProjBase_apply_sum, map_sum]; simp
@[simp, grind =] theorem coordY0_heisProjBase (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    coordY0 n a (heisProjBase n p) = coordY n a p := by rw [heisProjBase_apply_sum, map_sum]; simp
@[simp] theorem heisProjBase_idxX0 (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    heisProjBase n p (idxX0 a) = p (idxX n a) := coordX0_heisProjBase n a p
@[simp] theorem heisProjBase_idxY0 (n : ℕ) (a : Fin n) (p : HeisSpace n) :
    heisProjBase n p (idxY0 a) = p (idxY n a) := coordY0_heisProjBase n a p
@[simp, grind =] theorem heisProjBase_heisZeta (n : ℕ) (p : HeisSpace n) :
    heisProjBase n (heisZeta n p) = 0 := heisBaseVec_ext (fun a ↦ by simp) (fun a ↦ by simp)
/-- Boothby–Wang horizontal lift of `u₀ ∈ ℝ^{2n}` to `ker(η_p) ⊂ ℝ^{2n+1}` at `p`. -/
def heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (u₀ : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  ∑ a : Fin n, (((1 / 2 : ℝ) * coordX0 n a u₀) • heisE n ε a p +
    ((1 / 2 : ℝ) * coordY0 n a u₀) • heisF n a p)
theorem heisHorizLiftVec_def (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) (u₀ : HeisBase n) :
    heisHorizLiftVec n ε p u₀ = ∑ a : Fin n, (((1 / 2 : ℝ) * coordX0 n a u₀) • heisE n ε a p +
      ((1 / 2 : ℝ) * coordY0 n a u₀) • heisF n a p) := by rfl
/-- Base flat indefinite Kähler bilinear form `g₀` on `ℝ^{2n}`. -/
def heisBaseMetric (n : ℕ) (ε : Fin n → ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin (2 * n))) : ℝ :=
  (1 / 4 : ℝ) * ∑ a : Fin n, ε a * (u₀ (idxX0 a) * v₀ (idxX0 a) + u₀ (idxY0 a) * v₀ (idxY0 a))
theorem heisBaseMetric_def (n : ℕ) (ε : Fin n → ℝ) (u₀ v₀ : HeisBase n) :
    heisBaseMetric n ε u₀ v₀ = (1 / 4 : ℝ) * ∑ a : Fin n,
      ε a * (u₀ (idxX0 a) * v₀ (idxX0 a) + u₀ (idxY0 a) * v₀ (idxY0 a)) := by rfl
/-- Base complex structure `J₀ : ℝ^{2n} →L[ℝ] ℝ^{2n}`. -/
def heisBaseJ (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  ∑ a : Fin n, ((coordY0 n a).smulRight (basisX0 n a) - (coordX0 n a).smulRight (basisY0 n a))
theorem heisBaseJ_apply (n : ℕ) (u₀ : HeisBase n) :
    heisBaseJ n u₀ = ∑ a : Fin n, (coordY0 n a u₀ • basisX0 n a - coordX0 n a u₀ • basisY0 n a) :=
  by simp [heisBaseJ]
@[simp, grind =] theorem coordX0_heisBaseJ (n : ℕ) (a : Fin n) (u₀ : HeisBase n) :
    coordX0 n a (heisBaseJ n u₀) = coordY0 n a u₀ := by rw [heisBaseJ_apply, map_sum]; simp
@[simp, grind =] theorem coordY0_heisBaseJ (n : ℕ) (a : Fin n) (u₀ : HeisBase n) :
    coordY0 n a (heisBaseJ n u₀) = -coordX0 n a u₀ := by rw [heisBaseJ_apply, map_sum]; simp
@[simp] theorem heisBaseJ_basisX0 (n : ℕ) (a : Fin n) : heisBaseJ n (basisX0 n a) = -basisY0 n a :=
  heisBaseVec_ext (fun b ↦ by simp) (fun b ↦ by simp [eq_comm])
@[simp] theorem heisBaseJ_basisY0 (n : ℕ) (a : Fin n) : heisBaseJ n (basisY0 n a) = basisX0 n a :=
  heisBaseVec_ext (fun b ↦ by simp [eq_comm]) (fun b ↦ by simp)
@[simp, grind =] theorem heisBaseJ_apply_heisBaseJ (n : ℕ) (u₀ : HeisBase n) :
    heisBaseJ n (heisBaseJ n u₀) = -u₀ := heisBaseVec_ext (fun a ↦ by simp) (fun a ↦ by simp)
theorem heisBaseMetric_comm (n : ℕ) (ε : Fin n → ℝ) (u₀ v₀ : HeisBase n) :
    heisBaseMetric n ε u₀ v₀ = heisBaseMetric n ε v₀ u₀ := by
  rw [heisBaseMetric_def, heisBaseMetric_def]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by ring
@[simp, grind =] theorem heisBaseMetric_heisBaseJ_heisBaseJ (n : ℕ) (ε : Fin n → ℝ)
    (u₀ v₀ : HeisBase n) :
    heisBaseMetric n ε (heisBaseJ n u₀) (heisBaseJ n v₀) = heisBaseMetric n ε u₀ v₀ := by
  rw [heisBaseMetric_def, heisBaseMetric_def]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [← coordX0_apply, ← coordY0_apply, coordX0_heisBaseJ, coordY0_heisBaseJ]; ring
theorem heisBaseMetric_heisBaseJ_left (n : ℕ) (ε : Fin n → ℝ) (u₀ v₀ : HeisBase n) :
    heisBaseMetric n ε (heisBaseJ n u₀) v₀ = -heisBaseMetric n ε u₀ (heisBaseJ n v₀) := by
  rw [heisBaseMetric_def, heisBaseMetric_def, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [← coordX0_apply, ← coordY0_apply, coordX0_heisBaseJ, coordY0_heisBaseJ]; ring
@[simp, grind =] theorem heisBaseMetric_heisBaseJ_self (n : ℕ) (ε : Fin n → ℝ) (u₀ : HeisBase n) :
    heisBaseMetric n ε (heisBaseJ n u₀) u₀ = 0 := by
  have h := heisBaseMetric_heisBaseJ_left n ε u₀ u₀
  rw [heisBaseMetric_comm n ε u₀ (heisBaseJ n u₀)] at h; linarith
@[simp, grind =] theorem heisBaseMetric_self_heisBaseJ (n : ℕ) (ε : Fin n → ℝ) (u₀ : HeisBase n) :
    heisBaseMetric n ε u₀ (heisBaseJ n u₀) = 0 := by
  rw [heisBaseMetric_comm, heisBaseMetric_heisBaseJ_self]
@[simp, grind =] theorem coordX_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ) (a : Fin n)
    (p : HeisSpace n) (u₀ : HeisBase n) : coordX n a (heisHorizLiftVec n ε p u₀) = coordX0 n a u₀ :=
  by rw [heisHorizLiftVec_def, map_sum]; simp; ring
@[simp, grind =] theorem coordY_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ) (a : Fin n)
    (p : HeisSpace n) (u₀ : HeisBase n) : coordY n a (heisHorizLiftVec n ε p u₀) = coordY0 n a u₀ :=
  by rw [heisHorizLiftVec_def, map_sum]; simp; ring
@[simp, grind =] theorem coordZ_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ)
    (p : HeisSpace n) (u₀ : HeisBase n) :
    coordZ n (heisHorizLiftVec n ε p u₀) = ∑ a : Fin n, ε a * coordY n a p * coordX0 n a u₀ := by
  rw [heisHorizLiftVec_def, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_add, map_smul, smul_eq_mul, coordZ_heisE, coordZ_heisF, mul_zero, add_zero]; ring
@[simp, grind =] theorem heisHorizLiftVec_zero (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) :
    heisHorizLiftVec n ε p 0 = 0 := by simp [heisHorizLiftVec_def]
@[simp] theorem heisHorizLiftVec_add (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n)
    (u₀ v₀ : HeisBase n) :
    heisHorizLiftVec n ε p (u₀ + v₀) = heisHorizLiftVec n ε p u₀ + heisHorizLiftVec n ε p v₀ := by
  rw [heisHorizLiftVec_def, heisHorizLiftVec_def, heisHorizLiftVec_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; simp only [map_add]; module
@[simp] theorem heisHorizLiftVec_neg (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) (u₀ : HeisBase n) :
    heisHorizLiftVec n ε p (-u₀) = -heisHorizLiftVec n ε p u₀ := by
  rw [heisHorizLiftVec_def, heisHorizLiftVec_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; simp only [map_neg]; module
@[simp] theorem heisHorizLiftVec_sub (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n)
    (u₀ v₀ : HeisBase n) :
    heisHorizLiftVec n ε p (u₀ - v₀) = heisHorizLiftVec n ε p u₀ - heisHorizLiftVec n ε p v₀ := by
  rw [sub_eq_add_neg, heisHorizLiftVec_add, heisHorizLiftVec_neg, sub_eq_add_neg]
@[simp] theorem heisHorizLiftVec_smul (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n) (r : ℝ)
    (u₀ : HeisBase n) : heisHorizLiftVec n ε p (r • u₀) = r • heisHorizLiftVec n ε p u₀ := by
  rw [heisHorizLiftVec_def, heisHorizLiftVec_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; simp only [map_smul, smul_eq_mul]; module
@[simp, grind =] theorem heisProjBase_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n)
    (u₀ : HeisBase n) : heisProjBase n (heisHorizLiftVec n ε p u₀) = u₀ :=
  heisBaseVec_ext (fun a ↦ by simp) (fun a ↦ by simp)
@[simp, grind =] theorem heisProjBase_heisPhi (n : ℕ) (ε : Fin n → ℝ) (p u : HeisSpace n) :
    heisProjBase n (heisPhi n ε p u) = heisBaseJ n (heisProjBase n u) :=
  heisBaseVec_ext (fun a ↦ by simp) (fun a ↦ by simp)
/-- Every horizontal lift lies in `ker(η_p)`: `η_p(u₀^~) = 0`. -/
@[simp, grind =] theorem heisEta_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n)
    (u₀ : HeisBase n) : heisEta n ε p (heisHorizLiftVec n ε p u₀) = 0 := by simp [heisEta_apply]
/-- Horizontal-vertical decomposition `u = (π_* u)^~ + η_p(u) • ζ(p)`. -/
theorem heisHorizLiftVec_heisProjBase_add_heisEta_smul_heisZeta (n : ℕ) (ε : Fin n → ℝ)
    (p u : HeisSpace n) :
    heisHorizLiftVec n ε p (heisProjBase n u) + heisEta n ε p u • heisZeta n p = u := by
  refine heisVec_ext (fun a ↦ by simp) (fun a ↦ by simp) ?_; simp [heisEta_apply]; ring
/-- Riemannian submersion isometry `g_p(u₀^~, v₀^~) = g₀(u₀, v₀)` on horizontal lifts. -/
@[simp, grind =] theorem heisMetricCLM_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n)
    (u₀ v₀ : HeisBase n) :
    heisMetricCLM n ε p (heisHorizLiftVec n ε p u₀) (heisHorizLiftVec n ε p v₀) =
      heisBaseMetric n ε u₀ v₀ := by
  rw [heisMetricCLM_apply, heisBaseMetric_def]; simp [coordX0_apply, coordY0_apply]
/-- Every horizontal lift is `g_p`-orthogonal to `ζ(p)`. -/
@[simp, grind =] theorem heisMetricCLM_heisHorizLiftVec_heisZeta (n : ℕ) (ε : Fin n → ℝ)
    (p : HeisSpace n) (u₀ : HeisBase n) :
    heisMetricCLM n ε p (heisHorizLiftVec n ε p u₀) (heisZeta n p) = 0 := by
  simp [heisMetricCLM_apply]
@[simp, grind =] theorem heisMetricCLM_heisZeta_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ)
    (p : HeisSpace n) (u₀ : HeisBase n) :
    heisMetricCLM n ε p (heisZeta n p) (heisHorizLiftVec n ε p u₀) = 0 := by
  simp [heisMetricCLM_apply]
/-- Intertwining `φ_p(u₀^~) = (J₀ u₀)^~` between `heisPhi` and `heisBaseJ`. -/
@[simp, grind =] theorem heisPhi_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ) (p : HeisSpace n)
    (u₀ : HeisBase n) :
    heisPhi n ε p (heisHorizLiftVec n ε p u₀) = heisHorizLiftVec n ε p (heisBaseJ n u₀) :=
  heisVec_ext (fun a ↦ by simp) (fun a ↦ by simp) (by simp)
/-- Tangent-section horizontal lift `q ↦ heisHorizLiftVec n ε q (Y₀ (heisProjBase n q))`. -/
abbrev heisHorizLiftSec (n : ℕ) (ε : Fin n → ℝ) (Y₀ : HeisBase n → HeisBase n) (q : HeisSpace n) :
    TangentSpace 𝓘(ℝ, HeisSpace n) q := heisHorizLiftVec n ε q (Y₀ (heisProjBase n q))
/-- Smoothness of the horizontal lift of a smooth base vector field `Y₀`. -/
theorem contMDiff_heisHorizLift (n : ℕ) (ε : Fin n → ℝ) {Y₀ : HeisBase n → HeisBase n}
    (hY₀ : ContDiff ℝ ∞ Y₀) : CMDiff ∞ (T% (heisHorizLiftSec n ε Y₀)) := by
  refine contMDiff_vectorSpace_iff_contDiff.mpr ?_
  change ContDiff ℝ ∞ (fun q : HeisSpace n ↦ ∑ a : Fin n,
    (((1 / 2 : ℝ) * coordX0 n a (Y₀ (heisProjBase n q))) •
        (2 : ℝ) • (basisX n a + (ε a * coordY n a q) • basisZ n) +
      ((1 / 2 : ℝ) * coordY0 n a (Y₀ (heisProjBase n q))) • ((2 : ℝ) • basisY n a)))
  fun_prop
/-- Differentiability at `p` of the horizontal lift of a base vector field `Y₀`. -/
theorem mdifferentiableAt_heisHorizLift (n : ℕ) (ε : Fin n → ℝ) {Y₀ : HeisBase n → HeisBase n}
    {p : HeisSpace n} (hY₀ : DifferentiableAt ℝ Y₀ (heisProjBase n p)) :
    MDiffAt (T% (heisHorizLiftSec n ε Y₀)) p := by
  refine TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr ?_
  have hcomp : DifferentiableAt ℝ (Y₀ ∘ heisProjBase n) p :=
    hY₀.comp p (heisProjBase n).differentiableAt
  have hdiffE (a : Fin n) : DifferentiableAt ℝ (heisE n ε a) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
      ((contMDiff_heisE n ε a).contMDiffAt.mdifferentiableAt (by simp))
  have hdiffF (a : Fin n) : DifferentiableAt ℝ (heisF n a) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
      ((contMDiff_heisF n a).contMDiffAt.mdifferentiableAt (by simp))
  exact DifferentiableAt.fun_sum fun a _ ↦
    ((((1 / 2 : ℝ) • coordX0 n a).differentiableAt.comp p hcomp).smul (hdiffE a)).add
      ((((1 / 2 : ℝ) • coordY0 n a).differentiableAt.comp p hcomp).smul (hdiffF a))

private lemma cov_fun_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E)))
    (f g : Π q : E, TangentSpace 𝓘(ℝ, E) q) {p : E}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    cov (fun q ↦ f q + g q) p = cov f p + cov g p :=
  cov.isCovariantDerivativeOnUniv.add
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hf)
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hg) (Set.mem_univ p)
private lemma cov_fun_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E)))
    (s : Finset ι) (f : ι → Π q : E, TangentSpace 𝓘(ℝ, E) q) {p : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    cov (fun q ↦ ∑ i ∈ s, f i q) p = ∑ i ∈ s, cov (f i) p := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]; exact cov.isCovariantDerivativeOnUniv.zero (Set.mem_univ p)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum : DifferentiableAt ℝ (fun q ↦ ∑ j ∈ s, f j q) p :=
      DifferentiableAt.fun_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [cov_fun_add cov (f i) (fun q ↦ ∑ j ∈ s, f j q) (hf i (Finset.mem_insert_self i s)) hsum,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
private lemma cov_fun_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E)))
    (c : E → ℝ) (f : Π q : E, TangentSpace 𝓘(ℝ, E) q) {p : E}
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) (w : TangentSpace 𝓘(ℝ, E) p) :
    cov (fun q ↦ c q • f q) p w = c p • cov f p w + (fderiv ℝ c p w) • f p := by
  have hl := DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.leibniz
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hf)
    hc.mdifferentiableAt (Set.mem_univ p)) w
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hl
  rw [TauCeti.mvfderiv_eq_fderiv_apply] at hl; exact hl

private lemma cov_heisHorizLift_apply (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1)
    {Y₀ : HeisBase n → HeisBase n} {p : HeisSpace n}
    (hY₀ : DifferentiableAt ℝ Y₀ (heisProjBase n p)) (w : HeisSpace n) :
    ofTang ((heisenbergIndefiniteSasakian n ε hε hneg).cov
        (heisHorizLiftSec n ε Y₀) p (toTang w)) =
      heisHorizLiftVec n ε p (fderiv ℝ Y₀ (heisProjBase n p) (heisProjBase n w)) +
        ∑ a : Fin n,
          (((1 / 2 : ℝ) * coordX0 n a (Y₀ (heisProjBase n p))) •
              ofTang ((heisenbergIndefiniteSasakian n ε hε hneg).cov
                (heisESec n ε a) p (toTang w)) +
            ((1 / 2 : ℝ) * coordY0 n a (Y₀ (heisProjBase n p))) •
              ofTang ((heisenbergIndefiniteSasakian n ε hε hneg).cov
                (heisFSec n a) p (toTang w))) := by
  let S := heisenbergIndefiniteSasakian n ε hε hneg
  let cx (a : Fin n) : HeisSpace n → ℝ := (((1 / 2 : ℝ) • coordX0 n a) ∘ Y₀) ∘ heisProjBase n
  let cy (a : Fin n) : HeisSpace n → ℝ := (((1 / 2 : ℝ) • coordY0 n a) ∘ Y₀) ∘ heisProjBase n
  have hcomp : DifferentiableAt ℝ (Y₀ ∘ heisProjBase n) p :=
    hY₀.comp p (heisProjBase n).differentiableAt
  have hcx (a : Fin n) : DifferentiableAt ℝ (cx a) p :=
    ((1 / 2 : ℝ) • coordX0 n a).differentiableAt.comp p hcomp
  have hcy (a : Fin n) : DifferentiableAt ℝ (cy a) p :=
    ((1 / 2 : ℝ) • coordY0 n a).differentiableAt.comp p hcomp
  have hdcx (a : Fin n) : fderiv ℝ (cx a) p w =
      (1 / 2 : ℝ) * coordX0 n a (fderiv ℝ Y₀ (heisProjBase n p) (heisProjBase n w)) := by
    change fderiv ℝ (((1 / 2 : ℝ) • coordX0 n a) ∘ (Y₀ ∘ heisProjBase n)) p w = _
    rw [fderiv_comp p ((1 / 2 : ℝ) • coordX0 n a).differentiableAt hcomp,
      fderiv_comp p hY₀ (heisProjBase n).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]; rfl
  have hdcy (a : Fin n) : fderiv ℝ (cy a) p w =
      (1 / 2 : ℝ) * coordY0 n a (fderiv ℝ Y₀ (heisProjBase n p) (heisProjBase n w)) := by
    change fderiv ℝ (((1 / 2 : ℝ) • coordY0 n a) ∘ (Y₀ ∘ heisProjBase n)) p w = _
    rw [fderiv_comp p ((1 / 2 : ℝ) • coordY0 n a).differentiableAt hcomp,
      fderiv_comp p hY₀ (heisProjBase n).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]; rfl
  have hdiffE (a : Fin n) : DifferentiableAt ℝ (heisESec n ε a) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
      ((contMDiff_heisE n ε a).contMDiffAt.mdifferentiableAt (by simp))
  have hdiffF (a : Fin n) : DifferentiableAt ℝ (heisFSec n a) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
      ((contMDiff_heisF n a).contMDiffAt.mdifferentiableAt (by simp))
  let term (a : Fin n) : Π q : HeisSpace n, TangentSpace 𝓘(ℝ, HeisSpace n) q :=
    fun q ↦ cx a q • heisESec n ε a q + cy a q • heisFSec n a q
  have hsec : heisHorizLiftSec n ε Y₀ = fun q ↦ ∑ a : Fin n, term a q := rfl
  have hmain : S.cov (heisHorizLiftSec n ε Y₀) p (toTang w) =
      ∑ a : Fin n,
        ((cx a p • S.cov (heisESec n ε a) p (toTang w) +
            cy a p • S.cov (heisFSec n a) p (toTang w)) +
          (fderiv ℝ (cx a) p (toTang (p := p) w) • heisESec n ε a p +
            fderiv ℝ (cy a) p (toTang (p := p) w) • heisFSec n a p)) := by
    rw [hsec, cov_fun_sum S.cov Finset.univ term
      (fun a _ ↦ ((hcx a).smul (hdiffE a)).add ((hcy a).smul (hdiffF a))),
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [cov_fun_add S.cov (fun q ↦ cx a q • heisESec n ε a q) (fun q ↦ cy a q • heisFSec n a q)
        ((hcx a).smul (hdiffE a)) ((hcy a).smul (hdiffF a)), add_apply,
      cov_fun_smul_apply S.cov (cx a) (heisESec n ε a) (hcx a) (hdiffE a) (toTang (p := p) w),
      cov_fun_smul_apply S.cov (cy a) (heisFSec n a) (hcy a) (hdiffF a) (toTang (p := p) w)]
    abel
  have hmain' := congrArg ofTang hmain
  have hdcx' (a : Fin n) : fderiv ℝ (cx a) p (toTang (p := p) w) =
      (1 / 2 : ℝ) * coordX0 n a (fderiv ℝ Y₀ (heisProjBase n p) (heisProjBase n w)) := hdcx a
  have hdcy' (a : Fin n) : fderiv ℝ (cy a) p (toTang (p := p) w) =
      (1 / 2 : ℝ) * coordY0 n a (fderiv ℝ Y₀ (heisProjBase n p) (heisProjBase n w)) := hdcy a
  simp only [S, ofTang_sum, ofTang_add, ofTang_smul, ofTang_heisESec, ofTang_heisFSec,
    hdcx', hdcy'] at hmain'
  rw [Finset.sum_add_distrib] at hmain'
  rw [hmain']; exact add_comm _ _

/-- **Levi-Civita covariant derivative of horizontal lifts along horizontal vectors**: for any
`Y₀ : ℝ^{2n} → ℝ^{2n}` differentiable at `x₀ = heisProjBase n p` and `u₀ ∈ ℝ^{2n}`,
`∇_{u₀^~} Ỹ = (dY₀_{x₀}(u₀))^~ - g₀(u₀, J₀ Y₀(x₀)) • ζ(p)`. -/
theorem cov_heisHorizLift_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1)
    {Y₀ : HeisBase n → HeisBase n} {p : HeisSpace n}
    (hY₀ : DifferentiableAt ℝ Y₀ (heisProjBase n p)) (u₀ : HeisBase n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov
      (fun q ↦ heisHorizLiftVec n ε q (Y₀ (heisProjBase n q))) p
      (heisHorizLiftVec n ε p u₀) =
      heisHorizLiftVec n ε p (fderiv ℝ Y₀ (heisProjBase n p) u₀) -
        heisBaseMetric n ε u₀ (heisBaseJ n (Y₀ (heisProjBase n p))) • heisZeta n p := by
  let S := heisenbergIndefiniteSasakian n ε hε hneg
  have hmain := cov_heisHorizLift_apply n ε hε hneg hY₀ (heisHorizLiftVec n ε p u₀)
  rw [heisProjBase_heisHorizLiftVec] at hmain
  have hu : toTang (p := p) (heisHorizLiftVec n ε p u₀) =
      ∑ b : Fin n, (((1 / 2 : ℝ) * coordX0 n b u₀) • heisESec n ε b p +
        ((1 / 2 : ℝ) * coordY0 n b u₀) • heisFSec n b p) := rfl
  have hcovE (a : Fin n) :
      ofTang (S.cov (heisESec n ε a) p (toTang (heisHorizLiftVec n ε p u₀))) =
        ((1 / 2 : ℝ) * coordY0 n a u₀ * ε a) • heisZeta n p := by
    rw [hu, map_sum]; simp only [S, map_add, map_smul, cov_heisE_heisE, cov_heisF_heisE,
      smul_zero, zero_add, smul_ite, smul_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ofTang_smul, ofTang_heisZetaSec]
  have hcovF (a : Fin n) :
      ofTang (S.cov (heisFSec n a) p (toTang (heisHorizLiftVec n ε p u₀))) =
        (-(1 / 2 : ℝ) * coordX0 n a u₀ * ε a) • heisZeta n p := by
    rw [hu, map_sum]; simp only [S, map_add, map_smul, cov_heisE_heisF, cov_heisF_heisF,
      smul_zero, add_zero, smul_ite, smul_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ofTang_smul, ofTang_heisZetaSec]
    congr 1; ring
  refine ofTang_injective ?_
  change ofTang ((heisenbergIndefiniteSasakian n ε hε hneg).cov (heisHorizLiftSec n ε Y₀) p
    (toTang (heisHorizLiftVec n ε p u₀))) =
    heisHorizLiftVec n ε p (fderiv ℝ Y₀ (heisProjBase n p) u₀) -
      heisBaseMetric n ε u₀ (heisBaseJ n (Y₀ (heisProjBase n p))) • heisZeta n p
  rw [hmain]; simp only [S] at hcovE hcovF
  simp only [hcovE, hcovF, smul_smul, ← add_smul, ← Finset.sum_smul]
  rw [sub_eq_add_neg, ← neg_smul]; congr 1; congr 1
  rw [heisBaseMetric_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [← coordX0_apply, ← coordY0_apply, coordX0_heisBaseJ, coordY0_heisBaseJ]; ring
/-- Equivalent form `∇_{u₀^~} Ỹ = (dY₀_{x₀}(u₀))^~ + g₀(J₀ u₀, Y₀(x₀)) • ζ(p)`. -/
theorem cov_heisHorizLift_heisHorizLiftVec' (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1)
    {Y₀ : HeisBase n → HeisBase n} {p : HeisSpace n}
    (hY₀ : DifferentiableAt ℝ Y₀ (heisProjBase n p)) (u₀ : HeisBase n) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov
      (fun q ↦ heisHorizLiftVec n ε q (Y₀ (heisProjBase n q))) p
      (heisHorizLiftVec n ε p u₀) =
      heisHorizLiftVec n ε p (fderiv ℝ Y₀ (heisProjBase n p) u₀) +
        heisBaseMetric n ε (heisBaseJ n u₀) (Y₀ (heisProjBase n p)) • heisZeta n p := by
  rw [cov_heisHorizLift_heisHorizLiftVec n ε hε hneg hY₀ u₀,
    heisBaseMetric_heisBaseJ_left, neg_smul, sub_eq_add_neg]
/-- **Levi-Civita covariant derivative of horizontal lifts along `ζ`**:
`∇_ζ Ỹ = -(J₀ Y₀(x₀))^~ = -φ_p(Ỹ(p))`. -/
theorem cov_heisHorizLift_heisZeta (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1)
    {Y₀ : HeisBase n → HeisBase n} {p : HeisSpace n}
    (hY₀ : DifferentiableAt ℝ Y₀ (heisProjBase n p)) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov
      (fun q ↦ heisHorizLiftVec n ε q (Y₀ (heisProjBase n q))) p (heisZeta n p) =
      -heisHorizLiftVec n ε p (heisBaseJ n (Y₀ (heisProjBase n p))) := by
  have hmain := cov_heisHorizLift_apply n ε hε hneg hY₀ (heisZeta n p)
  refine ofTang_injective ?_
  change ofTang ((heisenbergIndefiniteSasakian n ε hε hneg).cov (heisHorizLiftSec n ε Y₀) p
    (toTang (heisZeta n p))) =
    -heisHorizLiftVec n ε p (heisBaseJ n (Y₀ (heisProjBase n p)))
  rw [hmain]
  have hZ : toTang (p := p) (heisZeta n p) = heisZetaSec n p := rfl
  simp only [heisProjBase_heisZeta, map_zero, heisHorizLiftVec_zero, zero_add, hZ,
    cov_heisZeta_heisE, cov_heisZeta_heisF, ofTang_neg, ofTang_heisESec, ofTang_heisFSec]
  rw [heisHorizLiftVec_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [coordX0_heisBaseJ, coordY0_heisBaseJ]; module
/-- Equivalent form `∇_ζ Ỹ = -φ_p(Ỹ(p))` of `cov_heisHorizLift_heisZeta`. -/
theorem cov_heisHorizLift_heisZeta_eq_neg_heisPhi (n : ℕ) (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1)
    {Y₀ : HeisBase n → HeisBase n} {p : HeisSpace n}
    (hY₀ : DifferentiableAt ℝ Y₀ (heisProjBase n p)) :
    (heisenbergIndefiniteSasakian n ε hε hneg).cov
      (fun q ↦ heisHorizLiftVec n ε q (Y₀ (heisProjBase n q))) p (heisZeta n p) =
      -heisPhi n ε p (heisHorizLiftVec n ε p (Y₀ (heisProjBase n p))) := by
  rw [cov_heisHorizLift_heisZeta n ε hε hneg hY₀, heisPhi_heisHorizLiftVec]

/-! ### 4. Concrete Benchmark Instances `ℝ⁵₂(-3)` and `ℝ⁹₄(-3)` -/

/-- Causal sign vector `![-1, 1]` on `Fin 2` for `ℝ⁵₂(-3)`. -/
@[expose] def signR5_2 : Fin 2 → ℝ := ![-1, 1]
lemma signR5_2_sq (a : Fin 2) : signR5_2 a ^ 2 = 1 := by
  fin_cases a <;> norm_num [signR5_2]
lemma signR5_2_neg : ∃ a : Fin 2, signR5_2 a = -1 := ⟨0, rfl⟩
/-- The `5`-dimensional indefinite Sasakian space form `ℝ⁵₂(-3)` of signature `(3, 2)`. -/
@[expose] def heisenbergR5_2 :
    IndefiniteAlmostContactMetricStructure
      𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) :=
  heisenbergIndefiniteSasakian 2 signR5_2 signR5_2_sq signR5_2_neg
/-- `heisenbergR5_2` is an indefinite Sasakian space form (`c = -3`) of signature `(3, 2)`. -/
theorem isIndefiniteSasakianSpaceForm_heisenbergR5_2 :
    heisenbergR5_2.IsIndefiniteSasakianSpaceForm (-3) ∧
      ∀ p : EuclideanSpace ℝ (Fin 5), heisenbergR5_2.metric.signature p = (3, 2) := by
  refine ⟨isIndefiniteSasakianSpaceForm_heisenberg 2 signR5_2 signR5_2_sq signR5_2_neg, fun p ↦ ?_⟩
  rw [heisenbergR5_2, signature_heisenberg, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  have h0 : signR5_2 0 = -1 := rfl
  have h1 : ¬ signR5_2 1 = -1 := by norm_num [signR5_2]
  simp only [Finset.filter_insert, Finset.filter_singleton, h0, h1, ↓reduceIte]; decide

/-- Causal sign vector `![-1, -1, 1, 1]` on `Fin 4` for `ℝ⁹₄(-3)`. -/
@[expose] def signR9_4 : Fin 4 → ℝ := ![-1, -1, 1, 1]
lemma signR9_4_sq (a : Fin 4) : signR9_4 a ^ 2 = 1 := by
  fin_cases a <;> norm_num [signR9_4]
lemma signR9_4_neg : ∃ a : Fin 4, signR9_4 a = -1 := ⟨0, rfl⟩
/-- The `9`-dimensional indefinite Sasakian space form `ℝ⁹₄(-3)` of signature `(5, 4)`. -/
@[expose] def heisenbergR9_4 :
    IndefiniteAlmostContactMetricStructure
      𝓘(ℝ, EuclideanSpace ℝ (Fin 9)) (EuclideanSpace ℝ (Fin 9)) :=
  heisenbergIndefiniteSasakian 4 signR9_4 signR9_4_sq signR9_4_neg
/-- `heisenbergR9_4` is an indefinite Sasakian space form (`c = -3`) of signature `(5, 4)`. -/
theorem isIndefiniteSasakianSpaceForm_heisenbergR9_4 :
    heisenbergR9_4.IsIndefiniteSasakianSpaceForm (-3) ∧
      ∀ p : EuclideanSpace ℝ (Fin 9), heisenbergR9_4.metric.signature p = (5, 4) := by
  refine ⟨isIndefiniteSasakianSpaceForm_heisenberg 4 signR9_4 signR9_4_sq signR9_4_neg, fun p ↦ ?_⟩
  rw [heisenbergR9_4, signature_heisenberg,
    show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  have h0 : signR9_4 0 = -1 := rfl
  have h1 : signR9_4 1 = -1 := rfl
  have h2 : ¬ signR9_4 2 = -1 := by norm_num [signR9_4]
  have h3 : ¬ signR9_4 3 = -1 := by norm_num [signR9_4]
  simp only [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2, h3, ↓reduceIte]; decide

end HeisenbergModel
end Papers.arxiv_1911_02956
end
