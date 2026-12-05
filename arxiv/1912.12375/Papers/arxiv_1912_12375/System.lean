module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Dods and Corey Shanbrom,
   "Self-similarity in the Kepler-Heisenberg problem", arXiv:1912.12375v2
   (https://arxiv.org/abs/1912.12375v2), J. Nonlinear Sci. 31 (2021),
   DOI: 10.1007/s00332-021-09709-1. Original work copyright (c) 2019-2021 Victor Dods and
   Corey Shanbrom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The Kepler-Heisenberg Hamiltonian System

Formalization of the Kepler-Heisenberg sub-Riemannian Hamiltonian system, its symmetries,
conserved quantities, and orbit predicates from Section 1 and Sections 2 and 4 of Victor Dods and
Corey Shanbrom, *Self-similarity in the Kepler-Heisenberg problem*
(`arXiv:1912.12375v2`, `self_sim_jnls_revision.tex`).

## Main declarations

- **Configuration and phase space**: `ConfigSpace`, `configEquivProd`, `configToNil`,
  `PhaseSpace`, `sympForm`.
- **Sub-Riemannian structure**: `horizX`, `horizY`, `horizontalDistribution`,
  `mem_horizontalDistribution_iff`, `mem_horizontalDistribution_iff_nil_velocity`,
  `nil_inner_of_mem_horizontalDistribution`, `momX`, `momY`.
- **Potential, Hamiltonian, and Hamilton's equations**: `planarRadiusSq`, `koranyiNormFourth`,
  `puncturedDomain`, `offZAxisDomain`, `puncturedOpen`, `kineticEnergy`, `keplerPotential`,
  `keplerHeisenbergH`, `contDiffOn_keplerHeisenbergH`, `hamiltonianField`,
  `hasFDerivAt_keplerHeisenbergH`, `hamiltonianField_apply`, `contDiffOn_hamiltonianField`.
- **Symmetries and conserved quantities**: `carnotDilation`, `carnotDilationEquiv`,
  `zAxisRotation`, `zAxisRotationEquiv`, group laws, commutation (`zAxisRotation_carnotDilation`),
  symplectic invariance, Hamiltonian scaling, vector-field equivariance, orbit preservation,
  `angMom`, `dilMom`, conservation of `keplerHeisenbergH` and `angMom`, and `dilMom` rate `2 H`.
- **Orbits and maximal existence**: `IsKhOrbitOn`, `IsMaximalKhOrbit`, `eqOn_of_isKhOrbitOn`,
  `exists_isMaximalKhOrbit`, `eventually_notMem_nhdsLT_of_isMaximalKhOrbit`,
  `eventually_notMem_nhdsGT_of_isMaximalKhOrbit`, `IsAOrbit`, `IsConsecutiveZeros`.

## Source correspondence

Read against `self_sim_jnls_revision.tex`:
- Section 1 (lines 62–95): `ConfigSpace`, `configToNil`, `horizX`, `horizY`, `momX`, `momY`,
  `kineticEnergy`, `keplerPotential`, `keplerHeisenbergH`, `hamiltonianField`, `angMom`, `dilMom`,
  `carnotDilation`, conservation laws for `keplerHeisenbergH`, `angMom`, and `dilMom`.
- Section 2 (lines 107–116): `IsAOrbit` (conditions `(A1)`–`(A3)`).
- Section 3 (lines 175–206): `zAxisRotation`, symplectic invariance, and Hamiltonian scaling.
- Section 4 (lines 278–292, 377–390): `IsKhOrbitOn`, `IsMaximalKhOrbit`, `IsConsecutiveZeros`,
  `eqOn_of_isKhOrbitOn`, `exists_isMaximalKhOrbit`, and finite-endpoint compact escape.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_1912_12375

/-! ### Configuration space, phase space, and symmetric Heisenberg coordinates -/

/-- Configuration space $\mathcal{H} \cong \mathbb{R}^3$ with standard Euclidean coordinates
$(x, y, z) = (q_0, q_1, q_2)$. -/
abbrev ConfigSpace : Type := EuclideanSpace ℝ (Fin 3)

/-- Continuous linear equivalence between `ConfigSpace` and `ℝ × ℝ × ℝ`. -/
def configEquivProd : ConfigSpace ≃L[ℝ] ℝ × ℝ × ℝ where
  toFun q := (q 0, q 1, q 2)
  invFun r := WithLp.toLp 2 ![r.1, r.2.1, r.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv q := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous)
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

@[simp] theorem configEquivProd_apply (q : ConfigSpace) : configEquivProd q = (q 0, q 1, q 2) := rfl
@[simp] theorem configEquivProd_symm_apply_zero (r : ℝ × ℝ × ℝ) :
    (configEquivProd.symm r) 0 = r.1 := rfl
@[simp] theorem configEquivProd_symm_apply_one (r : ℝ × ℝ × ℝ) :
    (configEquivProd.symm r) 1 = r.2.1 := rfl
@[simp] theorem configEquivProd_symm_apply_two (r : ℝ × ℝ × ℝ) :
    (configEquivProd.symm r) 2 = r.2.2 := rfl

private lemma configSpace_inner (u v : ConfigSpace) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring

/-- Equivalence between symmetric Heisenberg coordinates `(x, y, z)` on `ConfigSpace` and
`TauCeti.Nil`, sending `(x, y, z)` to `(x, y, z + x * y / 2)`. -/
def configToNil : ConfigSpace ≃ TauCeti.Nil where
  toFun q := TauCeti.Nil.mk (q 0) (q 1) (q 2 + q 0 * q 1 / 2)
  invFun p := configEquivProd.symm (p.x, p.y, p.z - p.x * p.y / 2)
  left_inv q := by ext i; fin_cases i <;> simp [add_sub_cancel_right]
  right_inv p := by ext <;> simp

@[simp] theorem x_configToNil (q : ConfigSpace) : (configToNil q).x = q 0 := TauCeti.Nil.x_mk _ _ _
@[simp] theorem y_configToNil (q : ConfigSpace) : (configToNil q).y = q 1 := TauCeti.Nil.y_mk _ _ _
@[simp] theorem z_configToNil (q : ConfigSpace) :
    (configToNil q).z = q 2 + q 0 * q 1 / 2 := TauCeti.Nil.z_mk _ _ _
@[simp] theorem configToNil_symm_apply_zero (p : TauCeti.Nil) : (configToNil.symm p) 0 = p.x := rfl
@[simp] theorem configToNil_symm_apply_one (p : TauCeti.Nil) : (configToNil.symm p) 1 = p.y := rfl
@[simp] theorem configToNil_symm_apply_two (p : TauCeti.Nil) :
    (configToNil.symm p) 2 = p.z - p.x * p.y / 2 := rfl

/-- Cotangent bundle phase space $T^*\mathcal{H} \cong \mathbb{R}^3 \times \mathbb{R}^3$. -/
abbrev PhaseSpace : Type := ConfigSpace × ConfigSpace

/-- Standard symplectic form $\omega_0 = \sum dx_i \wedge dp_i$ on `PhaseSpace`. -/
abbrev sympForm : TauCeti.SymplecticForm PhaseSpace := TauCeti.stdSymplecticForm

/-! ### Heisenberg horizontal vector fields, distribution, and dual momenta -/

/-- Horizontal vector field $X = \partial_x - \frac{1}{2} y \partial_z$ on `ConfigSpace`. -/
def horizX (q : ConfigSpace) : ConfigSpace := configEquivProd.symm (1, 0, -q 1 / 2)

/-- Unfolding `horizX`. -/
theorem horizX_def (q : ConfigSpace) : horizX q = configEquivProd.symm (1, 0, -q 1 / 2) := rfl
@[simp] theorem horizX_apply_zero (q : ConfigSpace) : (horizX q) 0 = 1 := rfl
@[simp] theorem horizX_apply_one (q : ConfigSpace) : (horizX q) 1 = 0 := rfl
@[simp] theorem horizX_apply_two (q : ConfigSpace) : (horizX q) 2 = -q 1 / 2 := rfl

/-- Horizontal vector field $Y = \partial_y + \frac{1}{2} x \partial_z$ on `ConfigSpace`. -/
def horizY (q : ConfigSpace) : ConfigSpace := configEquivProd.symm (0, 1, q 0 / 2)

/-- Unfolding `horizY`. -/
theorem horizY_def (q : ConfigSpace) : horizY q = configEquivProd.symm (0, 1, q 0 / 2) := rfl
@[simp] theorem horizY_apply_zero (q : ConfigSpace) : (horizY q) 0 = 0 := rfl
@[simp] theorem horizY_apply_one (q : ConfigSpace) : (horizY q) 1 = 1 := rfl
@[simp] theorem horizY_apply_two (q : ConfigSpace) : (horizY q) 2 = q 0 / 2 := rfl

/-- The Heisenberg horizontal distribution $D_q = \mathrm{span}\{X(q), Y(q)\}$ at `q`. -/
def horizontalDistribution (q : ConfigSpace) : Submodule ℝ ConfigSpace :=
  Submodule.span ℝ {horizX q, horizY q}

/-- Unfolding `horizontalDistribution`. -/
theorem horizontalDistribution_def (q : ConfigSpace) :
    horizontalDistribution q = Submodule.span ℝ {horizX q, horizY q} := rfl

/-- The horizontal vector field `horizX q` lies in `horizontalDistribution q`. -/
theorem horizX_mem_horizontalDistribution (q : ConfigSpace) :
    horizX q ∈ horizontalDistribution q := Submodule.subset_span (Set.mem_insert _ _)

/-- The horizontal vector field `horizY q` lies in `horizontalDistribution q`. -/
theorem horizY_mem_horizontalDistribution (q : ConfigSpace) :
    horizY q ∈ horizontalDistribution q :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- A vector `v` at `q` belongs to `horizontalDistribution q` iff
$v_z = \frac{1}{2}(x v_y - y v_x)$. -/
@[simp]
theorem mem_horizontalDistribution_iff (q v : ConfigSpace) :
    v ∈ horizontalDistribution q ↔ v 2 = (q 0 * v 1 - q 1 * v 0) / 2 := by
  rw [horizontalDistribution_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; simp; ring
  · intro hv; refine ⟨v 0, v 1, ?_⟩; ext i; fin_cases i <;> simp [hv]; ring

private def configToNilFDeriv (q : ConfigSpace) : ConfigSpace →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).prod
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 +
        (q 0 / 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 +
        (q 1 / 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0))

private lemma hasFDerivAt_toProd_comp_configToNil (q : ConfigSpace) :
    HasFDerivAt (TauCeti.Nil.toProd ∘ configToNil) (configToNilFDeriv q) q := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := q)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := q)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt (x := q)
  have hmul : HasFDerivAt (fun r : ConfigSpace ↦ r 2 + r 0 * r 1 / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 +
        (q 0 / 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 +
        (q 1 / 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) q :=
    ((h2.add ((h0.mul h1).mul_const (2⁻¹ : ℝ))).congr_of_eventuallyEq
      (.of_forall fun r ↦ by simp [div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
  exact (h0.prodMk (h1.prodMk hmul)).congr_of_eventuallyEq
    (.of_forall fun r ↦ by simp [Function.comp_apply, configToNil])

/-- The differential of `TauCeti.Nil.toProd ∘ configToNil` at `q` sends `v` to
`(v 0, v 1, v 2 + (q 0 * v 1 + q 1 * v 0) / 2)`. -/
theorem fderiv_toProd_comp_configToNil_apply (q v : ConfigSpace) :
    fderiv ℝ (TauCeti.Nil.toProd ∘ configToNil) q v =
      (v 0, v 1, v 2 + (q 0 * v 1 + q 1 * v 0) / 2) := by
  rw [(hasFDerivAt_toProd_comp_configToNil q).fderiv]
  simp only [configToNilFDeriv, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  ring_nf

/-- `TauCeti.Nil.toProd ∘ configToNil` pushes `horizX q` forward to `(1, 0, 0)`. -/
@[simp]
theorem fderiv_toProd_comp_configToNil_horizX (q : ConfigSpace) :
    fderiv ℝ (TauCeti.Nil.toProd ∘ configToNil) q (horizX q) = (1, 0, 0) := by
  rw [fderiv_toProd_comp_configToNil_apply]; ext <;> simp; ring

/-- `TauCeti.Nil.toProd ∘ configToNil` pushes `horizY q` forward to
`(0, 1, (configToNil q).x)`. -/
@[simp]
theorem fderiv_toProd_comp_configToNil_horizY (q : ConfigSpace) :
    fderiv ℝ (TauCeti.Nil.toProd ∘ configToNil) q (horizY q) = (0, 1, (configToNil q).x) := by
  rw [fderiv_toProd_comp_configToNil_apply]; ext <;> simp

/-- A vector `v` lies in `horizontalDistribution q` iff its pushforward
`w = fderiv ℝ (TauCeti.Nil.toProd ∘ configToNil) q v` satisfies
`w.2.2 = (configToNil q).x * w.2.1` (`dz - x dy = 0`) in `TauCeti.Nil`. -/
theorem mem_horizontalDistribution_iff_nil_velocity (q v : ConfigSpace) :
    v ∈ horizontalDistribution q ↔
      let w := fderiv ℝ (TauCeti.Nil.toProd ∘ configToNil) q v
      w.2.2 = (configToNil q).x * w.2.1 := by
  rw [mem_horizontalDistribution_iff, fderiv_toProd_comp_configToNil_apply, x_configToNil]
  constructor <;> intro h <;> linarith

/-- Pushing horizontal vectors at `q` into `TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (configToNil q)` via
`TauCeti.Nil.toProd ∘ configToNil` pulls `TauCeti.Nil.inner_def` back to `dx² + dy²`. -/
theorem nil_inner_of_mem_horizontalDistribution {q v w : ConfigSpace}
    (hv : v ∈ horizontalDistribution q) (hw : w ∈ horizontalDistribution q) :
    let e := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (configToNil q)
    inner ℝ (e.symm (fderiv ℝ (TauCeti.Nil.toProd ∘ configToNil) q v))
        (e.symm (fderiv ℝ (TauCeti.Nil.toProd ∘ configToNil) q w)) =
      v 0 * w 0 + v 1 * w 1 := by
  have hv' := (mem_horizontalDistribution_iff_nil_velocity q v).1 hv
  have hw' := (mem_horizontalDistribution_iff_nil_velocity q w).1 hw
  dsimp only at hv' hw' ⊢
  rw [TauCeti.Nil.inner_def, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, hv', hw', sub_self, zero_mul, add_zero,
    fderiv_toProd_comp_configToNil_apply, fderiv_toProd_comp_configToNil_apply]

/-- Dual momentum $P_X = \langle p, X(q) \rangle = p_x - \frac{1}{2} y p_z$. -/
def momX (z : PhaseSpace) : ℝ := ⟪z.2, horizX z.1⟫_ℝ

/-- Unfolding `momX`. -/
theorem momX_def (z : PhaseSpace) : momX z = ⟪z.2, horizX z.1⟫_ℝ := rfl

@[simp]
theorem momX_apply (z : PhaseSpace) : momX z = z.2 0 - z.1 1 * z.2 2 / 2 := by
  rw [momX_def, configSpace_inner]; simp; ring

/-- Dual momentum $P_Y = \langle p, Y(q) \rangle = p_y + \frac{1}{2} x p_z$. -/
def momY (z : PhaseSpace) : ℝ := ⟪z.2, horizY z.1⟫_ℝ

/-- Unfolding `momY`. -/
theorem momY_def (z : PhaseSpace) : momY z = ⟪z.2, horizY z.1⟫_ℝ := rfl

@[simp]
theorem momY_apply (z : PhaseSpace) : momY z = z.2 1 + z.1 0 * z.2 2 / 2 := by
  rw [momY_def, configSpace_inner]; simp; ring

/-! ### Planar radius, Korányi norm, domains, and the Kepler-Heisenberg Hamiltonian -/

/-- Squared planar radius $R = x^2 + y^2$. -/
def planarRadiusSq (q : ConfigSpace) : ℝ := q 0 ^ 2 + q 1 ^ 2

/-- Unfolding `planarRadiusSq`. -/
theorem planarRadiusSq_def (q : ConfigSpace) : planarRadiusSq q = q 0 ^ 2 + q 1 ^ 2 := rfl

/-- `planarRadiusSq` is nonnegative. -/
theorem planarRadiusSq_nonneg (q : ConfigSpace) : 0 ≤ planarRadiusSq q := by
  rw [planarRadiusSq_def]; positivity

/-- `planarRadiusSq q = 0` iff `q` lies on the $z$-axis (`q 0 = 0 ∧ q 1 = 0`). -/
theorem planarRadiusSq_eq_zero_iff (q : ConfigSpace) :
    planarRadiusSq q = 0 ↔ q 0 = 0 ∧ q 1 = 0 := by
  rw [planarRadiusSq_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]

/-- `planarRadiusSq q > 0` iff `planarRadiusSq q ≠ 0`. -/
theorem planarRadiusSq_pos_iff (q : ConfigSpace) :
    0 < planarRadiusSq q ↔ planarRadiusSq q ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_eq, eq_comm (a := (0 : ℝ))]
  exact and_iff_right (planarRadiusSq_nonneg q)

/-- Fourth power of the Korányi-Cygan norm, $\mu(q) = (x^2 + y^2)^2 + 16 z^2$. -/
def koranyiNormFourth (q : ConfigSpace) : ℝ := planarRadiusSq q ^ 2 + 16 * q 2 ^ 2

/-- Unfolding `koranyiNormFourth`. -/
theorem koranyiNormFourth_def (q : ConfigSpace) :
    koranyiNormFourth q = planarRadiusSq q ^ 2 + 16 * q 2 ^ 2 := rfl

/-- `koranyiNormFourth` is nonnegative. -/
theorem koranyiNormFourth_nonneg (q : ConfigSpace) : 0 ≤ koranyiNormFourth q := by
  rw [koranyiNormFourth_def]; positivity

/-- `koranyiNormFourth q = 0` iff `q = 0`. -/
theorem koranyiNormFourth_eq_zero_iff (q : ConfigSpace) :
    koranyiNormFourth q = 0 ↔ q = 0 := by
  rw [koranyiNormFourth_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity),
    sq_eq_zero_iff, planarRadiusSq_eq_zero_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    have h2' : q 2 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [h0, h1, h2']
  · rintro rfl; simp

/-- `koranyiNormFourth q` is strictly positive iff `q ≠ 0`. -/
theorem koranyiNormFourth_pos_iff (q : ConfigSpace) :
    0 < koranyiNormFourth q ↔ q ≠ 0 := by
  simp only [lt_iff_le_and_ne, ne_eq, eq_comm (a := (0 : ℝ)), koranyiNormFourth_eq_zero_iff]
  exact and_iff_right (koranyiNormFourth_nonneg q)

private lemma contDiff_planarRadiusSq : ContDiff ℝ ∞ planarRadiusSq := by
  rw [show planarRadiusSq = fun q : ConfigSpace ↦ q 0 ^ 2 + q 1 ^ 2 from funext planarRadiusSq_def]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff.pow 2)

/-- Punctured phase space `{(q, p) | q ≠ 0}` away from collision with the sun. -/
def puncturedDomain : Set PhaseSpace := {z | z.1 ≠ 0}

/-- `puncturedDomain` is open in `PhaseSpace`. -/
theorem isOpen_puncturedDomain : IsOpen puncturedDomain := isOpen_ne.preimage continuous_fst

/-- Membership characterization of `puncturedDomain`. -/
theorem mem_puncturedDomain_iff (z : PhaseSpace) : z ∈ puncturedDomain ↔ z.1 ≠ 0 := Iff.rfl

/-- `puncturedDomain` bundled as an open subset of `PhaseSpace`. -/
def puncturedOpen : TopologicalSpace.Opens PhaseSpace :=
  ⟨puncturedDomain, isOpen_puncturedDomain⟩

@[simp] theorem coe_puncturedOpen : (puncturedOpen : Set PhaseSpace) = puncturedDomain := rfl
@[simp] theorem mem_puncturedOpen_iff (z : PhaseSpace) :
    z ∈ puncturedOpen ↔ z ∈ puncturedDomain := Iff.rfl

/-- Phase space away from the $z$-axis, `{(q, p) | planarRadiusSq q ≠ 0}`. -/
def offZAxisDomain : Set PhaseSpace := {z | planarRadiusSq z.1 ≠ 0}

/-- `offZAxisDomain` is open in `PhaseSpace`. -/
theorem isOpen_offZAxisDomain : IsOpen offZAxisDomain :=
  isOpen_ne.preimage (contDiff_planarRadiusSq.continuous.comp continuous_fst)

/-- Membership characterization of `offZAxisDomain`. -/
theorem mem_offZAxisDomain_iff (z : PhaseSpace) :
    z ∈ offZAxisDomain ↔ planarRadiusSq z.1 ≠ 0 := Iff.rfl

/-- Points off the $z$-axis are away from the origin. -/
theorem offZAxisDomain_subset_puncturedDomain : offZAxisDomain ⊆ puncturedDomain := by
  intro z hz h0; apply hz; rw [h0]; simp [planarRadiusSq_def]

/-- Sub-Riemannian kinetic energy $K = \frac{1}{2}(P_X^2 + P_Y^2)$. -/
def kineticEnergy (z : PhaseSpace) : ℝ := (momX z ^ 2 + momY z ^ 2) / 2

/-- Unfolding `kineticEnergy`. -/
theorem kineticEnergy_def (z : PhaseSpace) :
    kineticEnergy z = (momX z ^ 2 + momY z ^ 2) / 2 := rfl

/-- Kepler-Heisenberg gravitational potential $U(q) = -\frac{1}{8\pi \sqrt{\mu(q)}}$. -/
def keplerPotential (q : ConfigSpace) : ℝ :=
  -1 / (8 * Real.pi * Real.sqrt (koranyiNormFourth q))

/-- Unfolding `keplerPotential`. -/
theorem keplerPotential_def (q : ConfigSpace) :
    keplerPotential q = -1 / (8 * Real.pi * Real.sqrt (koranyiNormFourth q)) := rfl

/-- Total Kepler-Heisenberg Hamiltonian $H = K + U$. -/
def keplerHeisenbergH (z : PhaseSpace) : ℝ := kineticEnergy z + keplerPotential z.1

/-- Unfolding `keplerHeisenbergH`. -/
theorem keplerHeisenbergH_def (z : PhaseSpace) :
    keplerHeisenbergH z = kineticEnergy z + keplerPotential z.1 := rfl

private lemma contDiff_coord_fst (i : Fin 3) : ContDiff ℝ ∞ (fun z : PhaseSpace ↦ z.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp contDiff_fst

private lemma contDiff_coord_snd (i : Fin 3) : ContDiff ℝ ∞ (fun z : PhaseSpace ↦ z.2 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp contDiff_snd

private lemma contDiff_koranyiNormFourth : ContDiff ℝ ∞ koranyiNormFourth := by
  rw [show koranyiNormFourth = fun q : ConfigSpace ↦ planarRadiusSq q ^ 2 + 16 * q 2 ^ 2 from
    funext koranyiNormFourth_def]
  exact (contDiff_planarRadiusSq.pow 2).add
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.pow 2))

private lemma contDiff_kineticEnergy : ContDiff ℝ ∞ kineticEnergy := by
  have hmX : ContDiff ℝ ∞ momX := by
    rw [show momX = fun z : PhaseSpace ↦ z.2 0 - z.1 1 * z.2 2 / 2 from funext momX_apply]
    exact (contDiff_coord_snd 0).sub
      (((contDiff_coord_fst 1).mul (contDiff_coord_snd 2)).div_const 2)
  have hmY : ContDiff ℝ ∞ momY := by
    rw [show momY = fun z : PhaseSpace ↦ z.2 1 + z.1 0 * z.2 2 / 2 from funext momY_apply]
    exact (contDiff_coord_snd 1).add
      (((contDiff_coord_fst 0).mul (contDiff_coord_snd 2)).div_const 2)
  exact ((hmX.pow 2).add (hmY.pow 2)).div_const 2

/-- `keplerPotential` is smooth away from the origin. -/
theorem contDiffOn_keplerPotential :
    ContDiffOn ℝ ∞ keplerPotential {q : ConfigSpace | q ≠ 0} := by
  have hsqrt : ContDiffOn ℝ ∞ (fun q ↦ Real.sqrt (koranyiNormFourth q))
      {q : ConfigSpace | q ≠ 0} :=
    contDiff_koranyiNormFourth.contDiffOn.sqrt fun q hq ↦ (koranyiNormFourth_pos_iff q).2 hq |>.ne'
  refine contDiffOn_const.div (contDiffOn_const.mul hsqrt) fun q hq ↦ ?_
  have hpos : 0 < Real.sqrt (koranyiNormFourth q) :=
    Real.sqrt_pos.2 ((koranyiNormFourth_pos_iff q).2 hq)
  positivity

/-- The Kepler-Heisenberg Hamiltonian `keplerHeisenbergH` is $C^\infty$ on `puncturedDomain`. -/
theorem contDiffOn_keplerHeisenbergH :
    ContDiffOn ℝ ∞ keplerHeisenbergH puncturedDomain :=
  contDiff_kineticEnergy.contDiffOn.add
    (contDiffOn_keplerPotential.comp contDiff_fst.contDiffOn fun _ hz ↦ hz)

/-- Explicit Fréchet derivative of `keplerHeisenbergH` at any point of `puncturedDomain`. -/
theorem hasFDerivAt_keplerHeisenbergH {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    HasFDerivAt keplerHeisenbergH
      ((innerSL ℝ (configEquivProd.symm
          (momY z * z.2 2 / 2 + z.1 0 * planarRadiusSq z.1 /
              (4 * Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1)),
           -momX z * z.2 2 / 2 + z.1 1 * planarRadiusSq z.1 /
              (4 * Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1)),
           2 * z.1 2 /
              (Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1))))).coprod
        (innerSL ℝ (configEquivProd.symm
          (momX z, momY z, (z.1 0 * momY z - z.1 1 * momX z) / 2)))) z := by
  let qProj (i : Fin 3) : PhaseSpace →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
      (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)
  let pProj (i : Fin 3) : PhaseSpace →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
      (ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)
  have hmX : HasFDerivAt momX
      (pProj 0 - ((z.1 1 / 2) • pProj 2 + (z.2 2 / 2) • qProj 1)) z :=
    ((((pProj 0).hasFDerivAt (x := z)).sub
      ((((qProj 1).hasFDerivAt (x := z)).mul
        ((pProj 2).hasFDerivAt (x := z))).mul_const (2⁻¹ : ℝ))).congr_of_eventuallyEq
      (.of_forall fun w ↦ by simp [momX_apply, qProj, pProj, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [qProj, pProj, smul_eq_mul]; ring)
  have hmY : HasFDerivAt momY
      (pProj 1 + ((z.1 0 / 2) • pProj 2 + (z.2 2 / 2) • qProj 0)) z :=
    ((((pProj 1).hasFDerivAt (x := z)).add
      ((((qProj 0).hasFDerivAt (x := z)).mul
        ((pProj 2).hasFDerivAt (x := z))).mul_const (2⁻¹ : ℝ))).congr_of_eventuallyEq
      (.of_forall fun w ↦ by simp [momY_apply, qProj, pProj, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [qProj, pProj, smul_eq_mul]; ring)
  have hK : HasFDerivAt kineticEnergy
      (momX z • (pProj 0 - ((z.1 1 / 2) • pProj 2 + (z.2 2 / 2) • qProj 1)) +
       momY z • (pProj 1 + ((z.1 0 / 2) • pProj 2 + (z.2 2 / 2) • qProj 0))) z :=
    (((hmX.pow 2).add (hmY.pow 2)).mul_const (2⁻¹ : ℝ) |>.congr_of_eventuallyEq
      (.of_forall fun w ↦ by simp [kineticEnergy_def, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
  have hμ : HasFDerivAt (fun w : PhaseSpace ↦ koranyiNormFourth w.1)
      ((4 * z.1 0 * planarRadiusSq z.1) • qProj 0 +
       (4 * z.1 1 * planarRadiusSq z.1) • qProj 1 +
       (32 * z.1 2) • qProj 2) z := by
    have hR := (((qProj 0).hasFDerivAt (x := z)).pow 2).add
      (((qProj 1).hasFDerivAt (x := z)).pow 2)
    refine ((hR.pow 2).add ((((qProj 2).hasFDerivAt (x := z)).pow 2).const_mul (16 : ℝ))
      |>.congr_of_eventuallyEq (.of_forall fun w ↦ by
        simp [koranyiNormFourth_def, planarRadiusSq_def, qProj])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [planarRadiusSq_def, qProj, smul_eq_mul]; ring)
  have hμ_pos : 0 < koranyiNormFourth z.1 := (koranyiNormFourth_pos_iff z.1).2 hz
  have hsqrt_pos : 0 < Real.sqrt (koranyiNormFourth z.1) := Real.sqrt_pos.2 hμ_pos
  have hden_ne : 8 * Real.pi * Real.sqrt (koranyiNormFourth z.1) ≠ 0 := by positivity
  have hU_raw := (hasDerivAt_inv hden_ne).comp_hasFDerivAt z
    ((hμ.sqrt hμ_pos.ne').const_mul (8 * Real.pi)) |>.const_mul (-1 : ℝ)
  have hU : HasFDerivAt (fun w : PhaseSpace ↦ keplerPotential w.1)
      ((z.1 0 * planarRadiusSq z.1 /
          (4 * Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1))) • qProj 0 +
       (z.1 1 * planarRadiusSq z.1 /
          (4 * Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1))) • qProj 1 +
       (2 * z.1 2 /
          (Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1))) • qProj 2) z := by
    refine (hU_raw.congr_of_eventuallyEq
      (.of_forall fun w ↦ by simp [keplerPotential_def, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', Function.comp_apply, EuclideanSpace.coe_proj, qProj]
    have hsq : Real.sqrt (koranyiNormFourth z.1) ^ 2 = koranyiNormFourth z.1 :=
      Real.sq_sqrt hμ_pos.le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hμ_ne : koranyiNormFourth z.1 ≠ 0 := hμ_pos.ne'
    have hsqrt_ne : Real.sqrt (koranyiNormFourth z.1) ≠ 0 := hsqrt_pos.ne'
    field_simp
    rw [hsq]
    ring
  refine (hK.add hU).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, smul_eq_mul, configSpace_inner, configEquivProd_symm_apply_zero,
    configEquivProd_symm_apply_one, configEquivProd_symm_apply_two, qProj, pProj,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, EuclideanSpace.coe_proj]
  ring

/-- The Kepler-Heisenberg Hamiltonian vector field on `PhaseSpace`. -/
def hamiltonianField : PhaseSpace → PhaseSpace :=
  sympForm.hamiltonianVectorField keplerHeisenbergH

/-- Unfolding `hamiltonianField`. -/
theorem hamiltonianField_def :
    hamiltonianField = sympForm.hamiltonianVectorField keplerHeisenbergH := rfl

/-- Explicit formula for all six components of Hamilton's equations on `puncturedDomain`. -/
theorem hamiltonianField_apply {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    hamiltonianField z =
      (configEquivProd.symm (momX z, momY z, (z.1 0 * momY z - z.1 1 * momX z) / 2),
       configEquivProd.symm
         (-momY z * z.2 2 / 2 - z.1 0 * planarRadiusSq z.1 /
            (4 * Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1)),
          momX z * z.2 2 / 2 - z.1 1 * planarRadiusSq z.1 /
            (4 * Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1)),
          -(2 * z.1 2) /
            (Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1)))) := by
  rw [hamiltonianField_def, TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_keplerHeisenbergH hz)]
  refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp [PiLp.neg_apply] <;> ring

/-- Position $x$-component of `hamiltonianField`: $\dot{x} = P_X$. -/
theorem hamiltonianField_fst_zero {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    (hamiltonianField z).1 0 = momX z := by rw [hamiltonianField_apply hz]; rfl

/-- Position $y$-component of `hamiltonianField`: $\dot{y} = P_Y$. -/
theorem hamiltonianField_fst_one {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    (hamiltonianField z).1 1 = momY z := by rw [hamiltonianField_apply hz]; rfl

/-- Position $z$-component of `hamiltonianField`: $\dot{z} = \frac{1}{2}(x P_Y - y P_X)$. -/
theorem hamiltonianField_fst_two {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    (hamiltonianField z).1 2 = (z.1 0 * momY z - z.1 1 * momX z) / 2 := by
  rw [hamiltonianField_apply hz]; rfl

/-- Momentum $p_x$-component of `hamiltonianField`. -/
theorem hamiltonianField_snd_zero {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    (hamiltonianField z).2 0 =
      -momY z * z.2 2 / 2 - z.1 0 * planarRadiusSq z.1 /
        (4 * Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1)) := by
  rw [hamiltonianField_apply hz]; rfl

/-- Momentum $p_y$-component of `hamiltonianField`. -/
theorem hamiltonianField_snd_one {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    (hamiltonianField z).2 1 =
      momX z * z.2 2 / 2 - z.1 1 * planarRadiusSq z.1 /
        (4 * Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1)) := by
  rw [hamiltonianField_apply hz]; rfl

/-- Momentum $p_z$-component of `hamiltonianField`. -/
theorem hamiltonianField_snd_two {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    (hamiltonianField z).2 2 =
      -(2 * z.1 2) / (Real.pi * koranyiNormFourth z.1 * Real.sqrt (koranyiNormFourth z.1)) := by
  rw [hamiltonianField_apply hz]; rfl

/-- `hamiltonianField` is $C^\infty$ on `puncturedDomain`. -/
theorem contDiffOn_hamiltonianField :
    ContDiffOn ℝ ∞ hamiltonianField puncturedDomain := by
  rw [show hamiltonianField = sympForm.toBilinForm.toContinuousBilinearMap.inverse ∘
      fderiv ℝ keplerHeisenbergH from
    funext (sympForm.hamiltonianVectorField_def keplerHeisenbergH)]
  intro z hz
  have hH : ContDiffAt ℝ ∞ keplerHeisenbergH z :=
    contDiffOn_keplerHeisenbergH.contDiffAt (isOpen_puncturedDomain.mem_nhds hz)
  exact (sympForm.toBilinForm.toContinuousBilinearMap.inverse.contDiff.contDiffAt.comp z
    (hH.fderiv_right (m := ∞) (by simp))).contDiffWithinAt

/-! ### Symmetries: Carnot dilations and rotations about the $z$-axis -/

/-- Carnot dilation $\delta_\lambda(x, y, z, p_x, p_y, p_z) =
(\lambda x, \lambda y, \lambda^2 z, \lambda^{-1} p_x, \lambda^{-1} p_y, \lambda^{-2} p_z)$. -/
def carnotDilation (lam : ℝ) : PhaseSpace →ₗ[ℝ] PhaseSpace where
  toFun z :=
    (configEquivProd.symm (lam * z.1 0, lam * z.1 1, lam ^ 2 * z.1 2),
     configEquivProd.symm (lam⁻¹ * z.2 0, lam⁻¹ * z.2 1, (lam ^ 2)⁻¹ * z.2 2))
  map_add' _ _ := Prod.ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)
  map_smul' _ _ := Prod.ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)

/-- Unfolding `carnotDilation`. -/
theorem carnotDilation_def (lam : ℝ) (z : PhaseSpace) :
    carnotDilation lam z =
      (configEquivProd.symm (lam * z.1 0, lam * z.1 1, lam ^ 2 * z.1 2),
       configEquivProd.symm (lam⁻¹ * z.2 0, lam⁻¹ * z.2 1, (lam ^ 2)⁻¹ * z.2 2)) := rfl

@[simp] theorem carnotDilation_fst_zero (lam : ℝ) (z : PhaseSpace) :
    (carnotDilation lam z).1 0 = lam * z.1 0 := rfl
@[simp] theorem carnotDilation_fst_one (lam : ℝ) (z : PhaseSpace) :
    (carnotDilation lam z).1 1 = lam * z.1 1 := rfl
@[simp] theorem carnotDilation_fst_two (lam : ℝ) (z : PhaseSpace) :
    (carnotDilation lam z).1 2 = lam ^ 2 * z.1 2 := rfl
@[simp] theorem carnotDilation_snd_zero (lam : ℝ) (z : PhaseSpace) :
    (carnotDilation lam z).2 0 = lam⁻¹ * z.2 0 := rfl
@[simp] theorem carnotDilation_snd_one (lam : ℝ) (z : PhaseSpace) :
    (carnotDilation lam z).2 1 = lam⁻¹ * z.2 1 := rfl
@[simp] theorem carnotDilation_snd_two (lam : ℝ) (z : PhaseSpace) :
    (carnotDilation lam z).2 2 = (lam ^ 2)⁻¹ * z.2 2 := rfl

/-- Carnot dilation by a nonzero scalar as a linear automorphism of `PhaseSpace`. -/
def carnotDilationEquiv {lam : ℝ} (hlam : lam ≠ 0) : PhaseSpace ≃ₗ[ℝ] PhaseSpace where
  toLinearMap := carnotDilation lam
  invFun := carnotDilation lam⁻¹
  left_inv z := Prod.ext
    (by ext i; fin_cases i <;> simp <;> field_simp)
    (by ext i; fin_cases i <;> simp <;> field_simp)
  right_inv z := Prod.ext
    (by ext i; fin_cases i <;> simp <;> field_simp)
    (by ext i; fin_cases i <;> simp <;> field_simp)

@[simp] theorem coe_carnotDilationEquiv {lam : ℝ} (hlam : lam ≠ 0) :
    (carnotDilationEquiv hlam : PhaseSpace →ₗ[ℝ] PhaseSpace) = carnotDilation lam := rfl
theorem carnotDilationEquiv_apply {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    carnotDilationEquiv hlam z = carnotDilation lam z := rfl
@[simp] theorem carnotDilationEquiv_symm {lam : ℝ} (hlam : lam ≠ 0) :
    (carnotDilationEquiv hlam).symm = carnotDilationEquiv (inv_ne_zero hlam) :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Carnot dilation by `1` is the identity map. -/
@[simp] theorem carnotDilation_one : carnotDilation 1 = LinearMap.id :=
  LinearMap.ext fun _ ↦ Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- Composition of Carnot dilations multiplies the scaling parameters. -/
theorem carnotDilation_mul (lam₁ lam₂ : ℝ) :
    carnotDilation (lam₁ * lam₂) = (carnotDilation lam₁).comp (carnotDilation lam₂) :=
  LinearMap.ext fun _ ↦ Prod.ext
    (by ext i; fin_cases i <;> simp [mul_pow, mul_assoc])
    (by ext i; fin_cases i <;> simp [mul_pow] <;> ring)

/-- Natural-number powers of Carnot dilations correspond to powers of the scaling parameter. -/
theorem carnotDilation_pow (lam : ℝ) (n : ℕ) :
    carnotDilation (lam ^ n) = (carnotDilation lam) ^ n := by
  induction n with
  | zero => simp; rfl
  | succ n ih => rw [pow_succ', pow_succ', carnotDilation_mul, ih]; rfl

private def carnotDilationHom : ℝˣ →* (PhaseSpace ≃ₗ[ℝ] PhaseSpace) where
  toFun u := carnotDilationEquiv u.ne_zero
  map_one' := LinearEquiv.ext fun z ↦ by simp [carnotDilationEquiv_apply, carnotDilation_one]
  map_mul' u v := LinearEquiv.ext fun z ↦ LinearMap.congr_fun (carnotDilation_mul u.1 v.1) z

/-- Integer powers of `carnotDilationEquiv` agree with dilations by integer powers of `lam`. -/
theorem carnotDilation_zpow {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) :
    carnotDilationEquiv hlam ^ k = carnotDilationEquiv (zpow_ne_zero k hlam) :=
  LinearEquiv.ext fun z ↦ by
    simpa [carnotDilationHom] using (DFunLike.congr_fun
      (map_zpow carnotDilationHom (Units.mk0 lam hlam) k) z).symm

/-- Pointwise evaluation of integer powers of `carnotDilationEquiv`. -/
theorem carnotDilation_zpow_apply {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (z : PhaseSpace) :
    (carnotDilationEquiv hlam ^ k) z = carnotDilation (lam ^ k) z := by
  rw [carnotDilation_zpow hlam k, carnotDilationEquiv_apply]

/-- Rotation about the $z$-axis by angle $\varphi$, lifted to `PhaseSpace`. -/
def zAxisRotation (phi : ℝ) : PhaseSpace →ₗ[ℝ] PhaseSpace where
  toFun z :=
    (configEquivProd.symm
      (Real.cos phi * z.1 0 - Real.sin phi * z.1 1,
       Real.sin phi * z.1 0 + Real.cos phi * z.1 1, z.1 2),
     configEquivProd.symm
      (Real.cos phi * z.2 0 - Real.sin phi * z.2 1,
       Real.sin phi * z.2 0 + Real.cos phi * z.2 1, z.2 2))
  map_add' _ _ := Prod.ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)
  map_smul' _ _ := Prod.ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)

/-- Unfolding `zAxisRotation`. -/
theorem zAxisRotation_def (phi : ℝ) (z : PhaseSpace) :
    zAxisRotation phi z =
      (configEquivProd.symm
        (Real.cos phi * z.1 0 - Real.sin phi * z.1 1,
         Real.sin phi * z.1 0 + Real.cos phi * z.1 1, z.1 2),
       configEquivProd.symm
        (Real.cos phi * z.2 0 - Real.sin phi * z.2 1,
         Real.sin phi * z.2 0 + Real.cos phi * z.2 1, z.2 2)) := rfl

@[simp] theorem zAxisRotation_fst_zero (phi : ℝ) (z : PhaseSpace) :
    (zAxisRotation phi z).1 0 = Real.cos phi * z.1 0 - Real.sin phi * z.1 1 := rfl
@[simp] theorem zAxisRotation_fst_one (phi : ℝ) (z : PhaseSpace) :
    (zAxisRotation phi z).1 1 = Real.sin phi * z.1 0 + Real.cos phi * z.1 1 := rfl
@[simp] theorem zAxisRotation_fst_two (phi : ℝ) (z : PhaseSpace) :
    (zAxisRotation phi z).1 2 = z.1 2 := rfl
@[simp] theorem zAxisRotation_snd_zero (phi : ℝ) (z : PhaseSpace) :
    (zAxisRotation phi z).2 0 = Real.cos phi * z.2 0 - Real.sin phi * z.2 1 := rfl
@[simp] theorem zAxisRotation_snd_one (phi : ℝ) (z : PhaseSpace) :
    (zAxisRotation phi z).2 1 = Real.sin phi * z.2 0 + Real.cos phi * z.2 1 := rfl
@[simp] theorem zAxisRotation_snd_two (phi : ℝ) (z : PhaseSpace) :
    (zAxisRotation phi z).2 2 = z.2 2 := rfl

/-- Rotation by `0` is the identity map. -/
@[simp] theorem zAxisRotation_zero : zAxisRotation 0 = LinearMap.id :=
  LinearMap.ext fun _ ↦ Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- Composition of rotations adds their angles. -/
theorem zAxisRotation_add (phi₁ phi₂ : ℝ) :
    zAxisRotation (phi₁ + phi₂) = (zAxisRotation phi₁).comp (zAxisRotation phi₂) :=
  LinearMap.ext fun _ ↦ Prod.ext
    (by ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring)
    (by ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring)

/-- Rotation about the $z$-axis as a linear automorphism of `PhaseSpace`. -/
def zAxisRotationEquiv (phi : ℝ) : PhaseSpace ≃ₗ[ℝ] PhaseSpace where
  toLinearMap := zAxisRotation phi
  invFun := zAxisRotation (-phi)
  left_inv z := by
    simpa [zAxisRotation_zero] using (LinearMap.congr_fun (zAxisRotation_add (-phi) phi) z).symm
  right_inv z := by
    simpa [zAxisRotation_zero] using (LinearMap.congr_fun (zAxisRotation_add phi (-phi)) z).symm

@[simp] theorem coe_zAxisRotationEquiv (phi : ℝ) :
    (zAxisRotationEquiv phi : PhaseSpace →ₗ[ℝ] PhaseSpace) = zAxisRotation phi := rfl
theorem zAxisRotationEquiv_apply (phi : ℝ) (z : PhaseSpace) :
    zAxisRotationEquiv phi z = zAxisRotation phi z := rfl
@[simp] theorem zAxisRotationEquiv_symm (phi : ℝ) :
    (zAxisRotationEquiv phi).symm = zAxisRotationEquiv (-phi) := LinearEquiv.ext fun _ ↦ rfl

private def zAxisRotationHom : Multiplicative ℝ →* (PhaseSpace ≃ₗ[ℝ] PhaseSpace) where
  toFun x := zAxisRotationEquiv x.toAdd
  map_one' := LinearEquiv.ext fun z ↦ by simp [zAxisRotationEquiv_apply, zAxisRotation_zero]
  map_mul' x y := LinearEquiv.ext fun z ↦ LinearMap.congr_fun (zAxisRotation_add x.toAdd y.toAdd) z

/-- Natural-number powers of `zAxisRotation phi` rotate by `n • phi`. -/
theorem zAxisRotation_nsmul (phi : ℝ) (n : ℕ) :
    zAxisRotation (n • phi) = (zAxisRotation phi) ^ n := by
  induction n with
  | zero => simp; rfl
  | succ n ih => rw [succ_nsmul, zAxisRotation_add, pow_succ, ih]; rfl

/-- Integer powers of `zAxisRotationEquiv phi` rotate by `k • phi`. -/
theorem zAxisRotation_zsmul (phi : ℝ) (k : ℤ) :
    zAxisRotationEquiv phi ^ k = zAxisRotationEquiv (k • phi) :=
  LinearEquiv.ext fun z ↦ by
    simpa [zAxisRotationHom, toAdd_zpow] using (DFunLike.congr_fun
      (map_zpow zAxisRotationHom (Multiplicative.ofAdd phi) k) z).symm

/-- Pointwise evaluation of integer powers of `zAxisRotationEquiv phi`. -/
theorem zAxisRotation_zsmul_apply (phi : ℝ) (k : ℤ) (z : PhaseSpace) :
    (zAxisRotationEquiv phi ^ k) z = zAxisRotation (k • phi) z := by
  rw [zAxisRotation_zsmul phi k, zAxisRotationEquiv_apply]

/-- Rotations about the $z$-axis commute with Carnot dilations. -/
theorem zAxisRotation_carnotDilation (phi lam : ℝ) :
    (zAxisRotation phi).comp (carnotDilation lam) = (carnotDilation lam).comp (zAxisRotation phi) :=
  LinearMap.ext fun _ ↦ Prod.ext (by ext i; fin_cases i <;> simp <;> ring)
    (by ext i; fin_cases i <;> simp <;> ring)

/-- Pointwise commutation of `zAxisRotation` and `carnotDilation`. -/
theorem zAxisRotation_carnotDilation_apply (phi lam : ℝ) (z : PhaseSpace) :
    zAxisRotation phi (carnotDilation lam z) = carnotDilation lam (zAxisRotation phi z) :=
  LinearMap.congr_fun (zAxisRotation_carnotDilation phi lam) z

/-- `zAxisRotation` preserves `planarRadiusSq`. -/
@[simp]
theorem planarRadiusSq_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    planarRadiusSq (zAxisRotation phi z).1 = planarRadiusSq z.1 := by
  rw [planarRadiusSq_def, planarRadiusSq_def]
  simp only [zAxisRotation_fst_zero, zAxisRotation_fst_one]
  linear_combination (z.1 0 ^ 2 + z.1 1 ^ 2) * Real.cos_sq_add_sin_sq phi

/-- `zAxisRotation` preserves `koranyiNormFourth`. -/
@[simp]
theorem koranyiNormFourth_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    koranyiNormFourth (zAxisRotation phi z).1 = koranyiNormFourth z.1 := by
  simp [koranyiNormFourth_def]

/-- `carnotDilation` scales `planarRadiusSq` by $\lambda^2$. -/
theorem planarRadiusSq_carnotDilation (lam : ℝ) (z : PhaseSpace) :
    planarRadiusSq (carnotDilation lam z).1 = lam ^ 2 * planarRadiusSq z.1 := by
  simp [planarRadiusSq_def]; ring

/-- `carnotDilation` scales `koranyiNormFourth` by $\lambda^4$. -/
theorem koranyiNormFourth_carnotDilation (lam : ℝ) (z : PhaseSpace) :
    koranyiNormFourth (carnotDilation lam z).1 = lam ^ 4 * koranyiNormFourth z.1 := by
  simp [koranyiNormFourth_def, planarRadiusSq_carnotDilation]; ring

@[simp]
theorem zAxisRotation_mem_puncturedDomain_iff (phi : ℝ) (z : PhaseSpace) :
    zAxisRotation phi z ∈ puncturedDomain ↔ z ∈ puncturedDomain := by
  simp only [mem_puncturedDomain_iff, ne_eq, ← koranyiNormFourth_eq_zero_iff,
    koranyiNormFourth_zAxisRotation]

@[simp]
theorem zAxisRotation_mem_offZAxisDomain_iff (phi : ℝ) (z : PhaseSpace) :
    zAxisRotation phi z ∈ offZAxisDomain ↔ z ∈ offZAxisDomain := by
  simp [mem_offZAxisDomain_iff]

@[simp]
theorem carnotDilation_mem_puncturedDomain_iff {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    carnotDilation lam z ∈ puncturedDomain ↔ z ∈ puncturedDomain := by
  simp only [mem_puncturedDomain_iff, ne_eq, ← koranyiNormFourth_eq_zero_iff,
    koranyiNormFourth_carnotDilation, mul_eq_zero, pow_eq_zero_iff (by norm_num : 4 ≠ 0), hlam,
    false_or]

@[simp]
theorem carnotDilation_mem_offZAxisDomain_iff {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    carnotDilation lam z ∈ offZAxisDomain ↔ z ∈ offZAxisDomain := by
  simp only [mem_offZAxisDomain_iff, planarRadiusSq_carnotDilation, ne_eq, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), hlam, false_or]

/-- Rotations about the $z$-axis are linear symplectomorphisms of `(PhaseSpace, sympForm)`. -/
theorem sympForm_zAxisRotation (phi : ℝ) (u v : PhaseSpace) :
    sympForm (zAxisRotation phi u) (zAxisRotation phi v) = sympForm u v := by
  simp only [TauCeti.stdSymplecticForm_apply, configSpace_inner, zAxisRotation_fst_zero,
    zAxisRotation_fst_one, zAxisRotation_fst_two, zAxisRotation_snd_zero, zAxisRotation_snd_one,
    zAxisRotation_snd_two]
  linear_combination (u.1 0 * v.2 0 + u.1 1 * v.2 1 - u.2 0 * v.1 0 - u.2 1 * v.1 1) *
    Real.cos_sq_add_sin_sq phi

/-- Nonzero Carnot dilations are linear symplectomorphisms of `(PhaseSpace, sympForm)`. -/
theorem sympForm_carnotDilation {lam : ℝ} (hlam : lam ≠ 0) (u v : PhaseSpace) :
    sympForm (carnotDilation lam u) (carnotDilation lam v) = sympForm u v := by
  simp only [TauCeti.stdSymplecticForm_apply, configSpace_inner, carnotDilation_fst_zero,
    carnotDilation_fst_one, carnotDilation_fst_two, carnotDilation_snd_zero,
    carnotDilation_snd_one, carnotDilation_snd_two]
  field_simp

/-- Rotations preserve `kineticEnergy`. -/
theorem kineticEnergy_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    kineticEnergy (zAxisRotation phi z) = kineticEnergy z := by
  rw [kineticEnergy_def, kineticEnergy_def]
  simp only [momX_apply, momY_apply, zAxisRotation_fst_zero, zAxisRotation_fst_one,
    zAxisRotation_snd_zero, zAxisRotation_snd_one, zAxisRotation_snd_two]
  linear_combination ((z.2 0 - z.1 1 * z.2 2 / 2) ^ 2 + (z.2 1 + z.1 0 * z.2 2 / 2) ^ 2) / 2 *
    Real.cos_sq_add_sin_sq phi

/-- The Kepler-Heisenberg Hamiltonian is invariant under `zAxisRotation`. -/
theorem keplerHeisenbergH_zAxisRotation (phi : ℝ) (z : PhaseSpace) :
    keplerHeisenbergH (zAxisRotation phi z) = keplerHeisenbergH z := by
  rw [keplerHeisenbergH_def, keplerHeisenbergH_def, kineticEnergy_zAxisRotation,
    keplerPotential_def, keplerPotential_def, koranyiNormFourth_zAxisRotation]

/-- `carnotDilation` scales `momX` by $\lambda^{-1}$ for $\lambda \neq 0$. -/
theorem momX_carnotDilation {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    momX (carnotDilation lam z) = lam⁻¹ * momX z := by
  simp only [momX_apply, carnotDilation_snd_zero, carnotDilation_fst_one, carnotDilation_snd_two]
  field_simp

/-- `carnotDilation` scales `momY` by $\lambda^{-1}$ for $\lambda \neq 0$. -/
theorem momY_carnotDilation {lam : ℝ} (hlam : lam ≠ 0) (z : PhaseSpace) :
    momY (carnotDilation lam z) = lam⁻¹ * momY z := by
  simp only [momY_apply, carnotDilation_snd_one, carnotDilation_fst_zero, carnotDilation_snd_two]
  field_simp

/-- `carnotDilation` scales `keplerHeisenbergH` by $\lambda^{-2}$ for $\lambda > 0$. -/
theorem keplerHeisenbergH_carnotDilation {lam : ℝ} (hlam : 0 < lam) (z : PhaseSpace) :
    keplerHeisenbergH (carnotDilation lam z) = lam ^ (-2 : ℤ) * keplerHeisenbergH z := by
  rw [keplerHeisenbergH_def, keplerHeisenbergH_def, kineticEnergy_def, kineticEnergy_def,
    momX_carnotDilation hlam.ne', momY_carnotDilation hlam.ne', keplerPotential_def,
    keplerPotential_def, koranyiNormFourth_carnotDilation]
  have hsq : Real.sqrt (lam ^ 4 * koranyiNormFourth z.1) =
      lam ^ 2 * Real.sqrt (koranyiNormFourth z.1) := by
    rw [show lam ^ 4 = (lam ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _)]
  rw [hsq, zpow_neg, zpow_two]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp

private lemma hamiltonianField_linear_equiv_of_symp_scale
    (T : PhaseSpace ≃ₗ[ℝ] PhaseSpace) (α : ℝ) {z : PhaseSpace}
    (hz : z ∈ puncturedDomain) (hTz : T z ∈ puncturedDomain)
    (hsymp : ∀ u v, sympForm (T u) (T v) = sympForm u v)
    (hH : ∀ w, keplerHeisenbergH (T w) = α * keplerHeisenbergH w) :
    hamiltonianField (T z) = α • T (hamiltonianField z) := by
  rw [hamiltonianField_def, eq_comm, sympForm.eq_hamiltonianVectorField_iff]
  intro v
  have hd : HasFDerivAt (fun w : PhaseSpace ↦ keplerHeisenbergH (T w))
      ((fderiv ℝ keplerHeisenbergH (T z)).comp T.toLinearMap.toContinuousLinearMap) z :=
    (hasFDerivAt_keplerHeisenbergH hTz).differentiableAt.hasFDerivAt.comp z
      T.toLinearMap.toContinuousLinearMap.hasFDerivAt
  have hd' : HasFDerivAt (fun w ↦ α * keplerHeisenbergH w)
      (α • fderiv ℝ keplerHeisenbergH z) z :=
    (hasFDerivAt_keplerHeisenbergH hz).differentiableAt.hasFDerivAt.const_mul α
  rw [show (fun w ↦ keplerHeisenbergH (T w)) = fun w ↦ α * keplerHeisenbergH w from
    funext hH] at hd
  have hcomp := congrArg (fun L : PhaseSpace →L[ℝ] ℝ ↦ L (T.symm v))
    (hd.fderiv.symm.trans hd'.fderiv)
  have hcancel : T (T.symm v) = v := T.apply_symm_apply v
  calc
    sympForm (α • T (sympForm.hamiltonianVectorField keplerHeisenbergH z)) v
        = α * sympForm (T (sympForm.hamiltonianVectorField keplerHeisenbergH z))
            (T (T.symm v)) := by
          rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply,
            Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_left, hcancel]
          ring
    _ = α * sympForm (sympForm.hamiltonianVectorField keplerHeisenbergH z) (T.symm v) := by
          rw [hsymp]
    _ = α * fderiv ℝ keplerHeisenbergH z (T.symm v) := by
          rw [sympForm.apply_hamiltonianVectorField]
    _ = fderiv ℝ keplerHeisenbergH (T z) v := by
          simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
            LinearEquiv.coe_coe, hcancel] at hcomp
          simpa [smul_apply, smul_eq_mul] using hcomp.symm

/-- `hamiltonianField` is equivariant under `zAxisRotation` on `puncturedDomain`. -/
theorem hamiltonianField_zAxisRotation (phi : ℝ) {z : PhaseSpace} (hz : z ∈ puncturedDomain) :
    hamiltonianField (zAxisRotation phi z) = zAxisRotation phi (hamiltonianField z) := by
  simpa only [zAxisRotationEquiv_apply, one_smul] using
    hamiltonianField_linear_equiv_of_symp_scale (zAxisRotationEquiv phi) 1 hz
      ((zAxisRotation_mem_puncturedDomain_iff phi z).2 hz) (sympForm_zAxisRotation phi)
      (fun w ↦ by rw [zAxisRotationEquiv_apply, one_mul, keplerHeisenbergH_zAxisRotation])

/-- `hamiltonianField` is equivariant under `carnotDilation` for `0 < lam` with time-scale
factor $\lambda^{-2}$ on `puncturedDomain`. -/
theorem hamiltonianField_carnotDilation {lam : ℝ} (hlam : 0 < lam) {z : PhaseSpace}
    (hz : z ∈ puncturedDomain) :
    hamiltonianField (carnotDilation lam z) =
      lam ^ (-2 : ℤ) • carnotDilation lam (hamiltonianField z) :=
  hamiltonianField_linear_equiv_of_symp_scale (carnotDilationEquiv hlam.ne') (lam ^ (-2 : ℤ)) hz
    ((carnotDilation_mem_puncturedDomain_iff hlam.ne' z).2 hz)
    (sympForm_carnotDilation hlam.ne') (keplerHeisenbergH_carnotDilation hlam)

/-! ### Conserved quantities: $H$, angular momentum $p_\theta$, and dilational momentum $J$ -/

/-- Angular momentum $p_\theta = x p_y - y p_x$. -/
def angMom (z : PhaseSpace) : ℝ := z.1 0 * z.2 1 - z.1 1 * z.2 0

/-- Unfolding `angMom`. -/
theorem angMom_def (z : PhaseSpace) : angMom z = z.1 0 * z.2 1 - z.1 1 * z.2 0 := rfl

/-- Dilational momentum $J = x p_x + y p_y + 2 z p_z$, generating Carnot dilations. -/
def dilMom (z : PhaseSpace) : ℝ :=
  z.1 0 * z.2 0 + z.1 1 * z.2 1 + 2 * z.1 2 * z.2 2

/-- Unfolding `dilMom`. -/
theorem dilMom_def (z : PhaseSpace) :
    dilMom z = z.1 0 * z.2 0 + z.1 1 * z.2 1 + 2 * z.1 2 * z.2 2 := rfl

/-! ### Orbit predicates, conservation laws along orbits, and maximal existence -/

/-- A curve `c : ℝ → PhaseSpace` is a Kepler-Heisenberg orbit on `I : Set ℝ` if on `I` it stays in
`puncturedDomain` and solves Hamilton's equations `c'(t) = hamiltonianField (c t)`. -/
def IsKhOrbitOn (c : ℝ → PhaseSpace) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, c t ∈ puncturedDomain ∧ HasDerivAt c (hamiltonianField (c t)) t

/-- Unfolding `IsKhOrbitOn`. -/
theorem isKhOrbitOn_iff (c : ℝ → PhaseSpace) (I : Set ℝ) :
    IsKhOrbitOn c I ↔
      ∀ t ∈ I, c t ∈ puncturedDomain ∧ HasDerivAt c (hamiltonianField (c t)) t := Iff.rfl

/-- Restricting a Kepler-Heisenberg orbit to a subset gives an orbit on the subset. -/
theorem IsKhOrbitOn.mono {c : ℝ → PhaseSpace} {I J : Set ℝ}
    (hc : IsKhOrbitOn c I) (hJI : J ⊆ I) : IsKhOrbitOn c J :=
  fun t ht ↦ hc t (hJI ht)

/-- A Kepler-Heisenberg orbit on `I` is continuous on `I`. -/
theorem IsKhOrbitOn.continuousOn {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) : ContinuousOn c I :=
  fun t ht ↦ (hc t ht).2.continuousAt.continuousWithinAt

/-- Time-translation preserves Kepler-Heisenberg orbits. -/
theorem IsKhOrbitOn.comp_add {c : ℝ → PhaseSpace} {I J : Set ℝ} (hc : IsKhOrbitOn c I)
    (dt : ℝ) (hmap : Set.MapsTo (· + dt) J I) :
    IsKhOrbitOn (fun t ↦ c (t + dt)) J := by
  intro t ht
  obtain ⟨hmem, hderiv⟩ := hc (t + dt) (hmap ht)
  refine ⟨hmem, ?_⟩
  have hadd : HasDerivAt (fun s : ℝ ↦ s + dt) 1 t := by
    simpa using (hasDerivAt_id t).add_const dt
  exact (hderiv.scomp t hadd).congr_deriv (one_smul ℝ _)

/-- Rotating a Kepler-Heisenberg orbit about the $z$-axis yields a Kepler-Heisenberg orbit. -/
theorem IsKhOrbitOn.zAxisRotation (phi : ℝ) {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) :
    IsKhOrbitOn (fun t ↦ Papers.arxiv_1912_12375.zAxisRotation phi (c t)) I := by
  intro t ht
  obtain ⟨hmem, hderiv⟩ := hc t ht
  refine ⟨(zAxisRotation_mem_puncturedDomain_iff phi (c t)).2 hmem, ?_⟩
  rw [hamiltonianField_zAxisRotation phi hmem]
  exact ((Papers.arxiv_1912_12375.zAxisRotation phi).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t hderiv).congr_deriv (by simp)

/-- Rescaled Carnot dilation preserves Kepler-Heisenberg orbits for `0 < lam`. -/
theorem IsKhOrbitOn.carnotDilation {lam : ℝ} (hlam : 0 < lam) {c : ℝ → PhaseSpace} {I J : Set ℝ}
    (hc : IsKhOrbitOn c I) (t₀ : ℝ)
    (hmap : Set.MapsTo (fun t ↦ lam ^ (-2 : ℤ) * t + t₀) J I) :
    IsKhOrbitOn
      (fun t ↦ Papers.arxiv_1912_12375.carnotDilation lam (c (lam ^ (-2 : ℤ) * t + t₀))) J := by
  intro t ht
  obtain ⟨hmem, hderiv⟩ := hc (lam ^ (-2 : ℤ) * t + t₀) (hmap ht)
  refine ⟨(carnotDilation_mem_puncturedDomain_iff hlam.ne' _).2 hmem, ?_⟩
  have hg : HasDerivAt (fun s : ℝ ↦ lam ^ (-2 : ℤ) * s + t₀) (lam ^ (-2 : ℤ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (lam ^ (-2 : ℤ))).add_const t₀
  have hc' := hderiv.scomp t hg
  rw [hamiltonianField_carnotDilation hlam hmem, ← map_smul]
  exact ((Papers.arxiv_1912_12375.carnotDilation lam).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t hc').congr_deriv (by simp)

private lemma hasDerivAt_coord_fst {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    HasDerivAt (fun s ↦ (c s).1 i) ((hamiltonianField (c t)).1 i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)).hasFDerivAt.comp_hasDerivAt t
    (hc t ht).2

private lemma hasDerivAt_coord_snd {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    HasDerivAt (fun s ↦ (c s).2 i) ((hamiltonianField (c t)).2 i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
    (ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)).hasFDerivAt.comp_hasDerivAt t
    (hc t ht).2

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : ∀ t ∈ I, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f t₁ = f t₂ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) (fun t ht ↦ (hf t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) hI.convex ht₂ ht₁
  simpa [sub_eq_zero] using h

/-- Along a Kepler-Heisenberg orbit, `keplerHeisenbergH` has derivative `0`. -/
theorem hasDerivAt_keplerHeisenbergH_of_isKhOrbitOn {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ keplerHeisenbergH (c s)) 0 t := by
  obtain ⟨hmem, hderiv⟩ := hc t ht
  have hH := (hasFDerivAt_keplerHeisenbergH hmem).differentiableAt.hasFDerivAt
  have hcomp := hH.comp_hasDerivAt t hderiv
  rw [hamiltonianField_def, sympForm.fderiv_apply_hamiltonianVectorField] at hcomp
  exact hcomp

/-- **Conservation of energy**: `keplerHeisenbergH` is constant along any Kepler-Heisenberg
orbit on an order-connected interval. -/
theorem keplerHeisenbergH_eq_of_isKhOrbitOn {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    keplerHeisenbergH (c t₁) = keplerHeisenbergH (c t₂) :=
  eq_of_hasDerivAt_zero hI (fun _ ht ↦ hasDerivAt_keplerHeisenbergH_of_isKhOrbitOn hc ht) ht₁ ht₂

/-- Along a Kepler-Heisenberg orbit, angular momentum `angMom` has derivative `0`. -/
theorem hasDerivAt_angMom_of_isKhOrbitOn {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ angMom (c s)) 0 t := by
  have hmem := (hc t ht).1
  have hd := ((hasDerivAt_coord_fst hc ht 0).mul (hasDerivAt_coord_snd hc ht 1)).sub
    ((hasDerivAt_coord_fst hc ht 1).mul (hasDerivAt_coord_snd hc ht 0))
  refine hd.congr_deriv ?_
  rw [hamiltonianField_fst_zero hmem, hamiltonianField_fst_one hmem,
    hamiltonianField_snd_zero hmem, hamiltonianField_snd_one hmem]
  simp only [momX_apply, momY_apply]; ring

/-- **Conservation of angular momentum**: `angMom` is constant along any Kepler-Heisenberg orbit on
an order-connected interval. -/
theorem angMom_eq_of_isKhOrbitOn {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    angMom (c t₁) = angMom (c t₂) :=
  eq_of_hasDerivAt_zero hI (fun _ ht ↦ hasDerivAt_angMom_of_isKhOrbitOn hc ht) ht₁ ht₂

/-- Along a Kepler-Heisenberg orbit, $\dot{J} = 2 H$. -/
theorem hasDerivAt_dilMom_of_isKhOrbitOn {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ dilMom (c s)) (2 * keplerHeisenbergH (c t)) t := by
  have hmem := (hc t ht).1
  have hd := (((hasDerivAt_coord_fst hc ht 0).mul (hasDerivAt_coord_snd hc ht 0)).add
    ((hasDerivAt_coord_fst hc ht 1).mul (hasDerivAt_coord_snd hc ht 1))).add
    (((hasDerivAt_coord_fst hc ht 2).const_mul 2).mul (hasDerivAt_coord_snd hc ht 2))
  refine hd.congr_deriv ?_
  rw [hamiltonianField_fst_zero hmem, hamiltonianField_fst_one hmem,
    hamiltonianField_fst_two hmem, hamiltonianField_snd_zero hmem,
    hamiltonianField_snd_one hmem, hamiltonianField_snd_two hmem,
    keplerHeisenbergH_def, kineticEnergy_def, keplerPotential_def]
  have hμ_pos : 0 < koranyiNormFourth (c t).1 := (koranyiNormFourth_pos_iff (c t).1).2 hmem
  have hsqrt_pos : 0 < Real.sqrt (koranyiNormFourth (c t).1) := Real.sqrt_pos.2 hμ_pos
  have hμ_ne : koranyiNormFourth (c t).1 ≠ 0 := hμ_pos.ne'
  have hsqrt_ne : Real.sqrt (koranyiNormFourth (c t).1) ≠ 0 := hsqrt_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hkor : planarRadiusSq (c t).1 ^ 2 + 16 * (c t).1 2 ^ 2 = koranyiNormFourth (c t).1 :=
    (koranyiNormFourth_def _).symm
  have hR : (c t).1 0 ^ 2 + (c t).1 1 ^ 2 = planarRadiusSq (c t).1 :=
    (planarRadiusSq_def _).symm
  simp only [momX_apply, momY_apply]
  field_simp
  linear_combination -32 * (planarRadiusSq (c t).1 * hR + hkor)

/-- **Conservation of dilational momentum at zero energy**: if `H (c t) = 0` on an
order-connected interval `I`, then `dilMom (c t)` is constant on `I`. -/
theorem dilMom_eq_of_zero_energy {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsKhOrbitOn c I) (hI : I.OrdConnected) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    dilMom (c t₁) = dilMom (c t₂) :=
  eq_of_hasDerivAt_zero hI (fun t ht ↦ by
    simpa [hH t ht] using hasDerivAt_dilMom_of_isKhOrbitOn hc ht) ht₁ ht₂

/-! ### Uniqueness, maximal orbits, and finite-endpoint compact escape -/

private abbrev I_PS : ModelWithCorners ℝ PhaseSpace (ModelProd ConfigSpace ConfigSpace) :=
  ModelWithCorners.prod 𝓘(ℝ, ConfigSpace) 𝓘(ℝ, ConfigSpace)

private def puncturedField (x : puncturedOpen) : TangentSpace I_PS x :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I_PS) x).symm (hamiltonianField x.1)

private lemma cmdiff_puncturedField :
    ContMDiff I_PS I_PS.tangent 1 (fun y : puncturedOpen ↦
      (⟨y, puncturedField y⟩ : TangentBundle I_PS puncturedOpen)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hcont : ContDiffAt ℝ 1 hamiltonianField x.1 :=
    (contDiffOn_hamiltonianField.contDiffAt (isOpen_puncturedDomain.mem_nhds x.2)).of_le (by simp)
  have hid : ContMDiff I_PS 𝓘(ℝ, PhaseSpace) ∞ (id : PhaseSpace → PhaseSpace) := by
    rw [contMDiff_iff]; exact ⟨continuous_id, fun _ _ ↦ contDiffOn_id⟩
  have hamb : ContMDiffAt I_PS 𝓘(ℝ, PhaseSpace) 1
      (fun y : puncturedOpen ↦ hamiltonianField y.1) x :=
    hcont.contMDiffAt.comp x
      ((hid.contMDiffAt.of_le (by simp)).comp x
        (contMDiff_subtype_val (I := I_PS)).contMDiffAt)
  refine hamb.congr_of_eventuallyEq ?_
  let tU := trivializationAt PhaseSpace (TangentSpace I_PS : puncturedOpen → Type _) x
  let tM := trivializationAt PhaseSpace (TangentSpace I_PS : PhaseSpace → Type _) x.1
  filter_upwards [
    tU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt PhaseSpace _ x),
    continuousAt_subtype_val.eventually
      (tM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt PhaseSpace _ x.1)),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I_PS) x] with y hyU hyM hsymm
  let v : PhaseSpace := (tU ⟨y, puncturedField y⟩).2
  have hvU : tU.symmL ℝ y v = puncturedField y := by
    rw [show v = tU.continuousLinearMapAt ℝ y (puncturedField y) from
      (tU.continuousLinearMapAt_apply_of_mem (R := ℝ) hyU (puncturedField y)).symm]
    exact tU.symmL_continuousLinearMapAt hyU (puncturedField y)
  have h1 : tM.symmL ℝ y.1 v = hamiltonianField y.1 := by
    have h := hsymm v
    rw [hvU] at h
    exact h.symm.trans (ContinuousLinearEquiv.apply_symm_apply
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I_PS) y) _)
  have h2 : tM.symmL ℝ y.1 v = v := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hyM]
    change tangentCoordChange I_PS y.1 x.1 y.1 v = v
    rw [TauCeti.Manifold.tangentCoordChange_prod
      ⟨mem_extChartAt_source (I := I_PS) y.1, by simp⟩]
    simp only [tangentCoordChange_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, Function.comp_def, id_eq, range_id,
      fderivWithin_univ, fderiv_fun_id]
    rfl
  exact h2.symm.trans h1

private lemma isKhOrbitOn_of_isMIntegralCurveOn {γ : ℝ → puncturedOpen} {s : Set ℝ}
    (hs : IsOpen s) (hγ : IsMIntegralCurveOn (I := I_PS) γ puncturedField s) :
    IsKhOrbitOn (fun t ↦ (γ t).1) s := by
  intro t ht
  refine ⟨(γ t).2, ?_⟩
  have hmat := (hγ t ht).hasMFDerivAt (hs.mem_nhds ht)
  have hval : HasMFDerivAt I_PS I_PS (Subtype.val : puncturedOpen → PhaseSpace) (γ t)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I_PS) (γ t)).toContinuousLinearMap := by
    rw [← TauCeti.Manifold.mfderiv_subtype_val (I := I_PS)]
    exact ((contMDiff_subtype_val (I := I_PS)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hf := (hval.comp t hmat).2
  rw [hasDerivAt_iff_hasFDerivAt]
  simp only [writtenInExtChartAt, extChartAt_prod, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, modelWithCornersSelf_coe, Function.comp_def,
    id_eq, range_id, hasFDerivWithinAt_univ] at hf
  rw [show (fun x ↦ ((PartialEquiv.refl ConfigSpace).prod (PartialEquiv.refl ConfigSpace))
      (γ x).1) = fun t ↦ (γ t).1 from funext fun _ ↦ Prod.mk.eta] at hf
  refine hf.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
  have h2 : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I_PS) (γ t))
      (puncturedField (γ t)) = hamiltonianField (γ t).1 :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  change (tangentSpaceCastModel I_PS (γ t).1)
    ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I_PS) (γ t))
      ((1 : ℝ) • puncturedField (γ t))) = (1 : ℝ) • hamiltonianField (γ t).1
  rw [map_smul, map_smul, h2]
  rfl

private lemma isMIntegralCurveOn_of_isKhOrbitOn {c : ℝ → PhaseSpace} {s : Set ℝ}
    (hs : IsOpen s) (hc : IsKhOrbitOn c s) {γ : ℝ → puncturedOpen}
    (hγ : ∀ t ∈ s, (γ t).1 = c t) :
    IsMIntegralCurveOn (I := I_PS) γ puncturedField s := by
  intro t ht
  have heq : Subtype.val ∘ γ =ᶠ[𝓝 t] c := by
    filter_upwards [hs.mem_nhds ht] with r hr; exact hγ r hr
  have hcont : ContinuousAt γ t :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2 ((hc t ht).2.continuousAt.congr heq.symm)
  have hchart : extChartAt I_PS (γ t) ∘ γ =ᶠ[𝓝 t] c := by
    refine EventuallyEq.trans ?_ heq
    filter_upwards [hcont.eventually_mem (extChartAt_source_mem_nhds (I := I_PS) (γ t))] with r _
    change (extChartAt I_PS (γ t) (γ r)) = (γ r).1
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]; rfl
  have hd : HasFDerivAt (extChartAt I_PS (γ t) ∘ γ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (hamiltonianField (c t))) t :=
    ((hc t ht).2.hasFDerivAt.congr_of_eventuallyEq hchart).congr_fderiv
      (ContinuousLinearMap.ext_ring (by simp))
  have hder : ((1 : ℝ →L[ℝ] ℝ).smulRight (hamiltonianField (c t))) =
      ((tangentSpaceCastModel I_PS (γ t)).toContinuousLinearMap.comp
        (((1 : ℝ →L[ℝ] ℝ).smulRight (puncturedField (γ t))).comp
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm.toContinuousLinearMap)) := by
    refine ContinuousLinearMap.ext_ring ?_
    change (1 : ℝ) • hamiltonianField (c t) =
      (tangentSpaceCastModel I_PS (γ t)) ((1 : ℝ) • puncturedField (γ t))
    rw [map_smul, one_smul, one_smul]
    let w : TangentSpace I_PS (γ t).1 :=
      (tangentSpaceCastModel I_PS (γ t).1).symm (hamiltonianField (c t))
    have h2 : puncturedField (γ t) =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I_PS) (γ t)).symm w := by
      rw [puncturedField, hγ t ht]; rfl
    rw [h2, TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]; rfl
  refine ⟨hcont.continuousWithinAt, ?_⟩
  rw [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, Set.preimage_id_eq,
    Set.inter_univ, id_eq]
  exact hd.hasFDerivWithinAt.congr_fderiv hder

/-- **Uniqueness of Kepler-Heisenberg orbits**: two orbits on an order-connected interval `I`
that agree at one time `t₀ ∈ I` agree everywhere on `I`. -/
theorem eqOn_of_isKhOrbitOn {c δ : ℝ → PhaseSpace} {I : Set ℝ} {t₀ : ℝ}
    (hI : I.OrdConnected) (hc : IsKhOrbitOn c I) (hδ : IsKhOrbitOn δ I)
    (ht₀ : t₀ ∈ I) (heq : c t₀ = δ t₀) : Set.EqOn c δ I := by
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_iff_ordConnected.2 hI)
  have hopen : IsOpen {t : I | c t = δ t} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, ht⟩ (hteq : c t = δ t)
    obtain ⟨K, u, hu, hlip⟩ := ((contDiffOn_hamiltonianField.contDiffAt
      (isOpen_puncturedDomain.mem_nhds (hc t ht).1)).of_le (by simp)).exists_lipschitzOnWith
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (((hc t ht).2.continuousAt.eventually hu).and
      (((hδ t ht).2.continuousAt).eventually (by rwa [← hteq])))
    rw [nhds_subtype_eq_comap_nhdsWithin]
    refine Filter.mem_comap.mpr ⟨I ∩ Metric.ball t ε,
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε)), ?_⟩
    rintro ⟨r, hrI⟩ ⟨_, hrball⟩
    have hsub := (hI.inter (convex_ball t ε).ordConnected).uIcc_subset
      ⟨ht, Metric.mem_ball_self hε⟩ ⟨hrI, hrball⟩
    rcases le_total t r with htr | hrt
    · have hIcc := Set.uIcc_of_le htr ▸ hsub
      exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hlip)
        (hc.continuousOn.mono fun x hx ↦ (hIcc hx).1)
        (fun x hx ↦ (hc x (hIcc (Set.Ico_subset_Icc_self hx)).1).2.hasDerivWithinAt)
        (fun x hx ↦ (hball (hIcc (Set.Ico_subset_Icc_self hx)).2).1)
        (hδ.continuousOn.mono fun x hx ↦ (hIcc hx).1)
        (fun x hx ↦ (hδ x (hIcc (Set.Ico_subset_Icc_self hx)).1).2.hasDerivWithinAt)
        (fun x hx ↦ (hball (hIcc (Set.Ico_subset_Icc_self hx)).2).2) hteq ⟨htr, le_rfl⟩
    · have hIcc := Set.uIcc_of_ge hrt ▸ hsub
      exact ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hlip)
        (hc.continuousOn.mono fun x hx ↦ (hIcc hx).1)
        (fun x hx ↦ (hc x (hIcc (Set.Ioc_subset_Icc_self hx)).1).2.hasDerivWithinAt)
        (fun x hx ↦ (hball (hIcc (Set.Ioc_subset_Icc_self hx)).2).1)
        (hδ.continuousOn.mono fun x hx ↦ (hIcc hx).1)
        (fun x hx ↦ (hδ x (hIcc (Set.Ioc_subset_Icc_self hx)).1).2.hasDerivWithinAt)
        (fun x hx ↦ (hball (hIcc (Set.Ioc_subset_Icc_self hx)).2).2) hteq ⟨le_rfl, hrt⟩
  have hall := IsClopen.eq_univ (s := {t : I | c t = δ t})
    ⟨isClosed_eq hc.continuousOn.domRestrict hδ.continuousOn.domRestrict, hopen⟩ ⟨⟨t₀, ht₀⟩, heq⟩
  exact fun t ht ↦ Set.eq_univ_iff_forall.mp hall ⟨t, ht⟩

/-- Predicate for a maximal Kepler-Heisenberg orbit `c` on an open interval `I`. -/
def IsMaximalKhOrbit (c : ℝ → PhaseSpace) (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧ IsKhOrbitOn c I ∧
    ∀ (J : Set ℝ) (δ : ℝ → PhaseSpace), IsOpen J → J.OrdConnected → IsKhOrbitOn δ J →
      (∃ t ∈ I ∩ J, δ t = c t) → J ⊆ I

/-- Unfolding `IsMaximalKhOrbit`. -/
theorem isMaximalKhOrbit_iff (c : ℝ → PhaseSpace) (I : Set ℝ) :
    IsMaximalKhOrbit c I ↔
      IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧ IsKhOrbitOn c I ∧
        ∀ (J : Set ℝ) (δ : ℝ → PhaseSpace), IsOpen J → J.OrdConnected → IsKhOrbitOn δ J →
          (∃ t ∈ I ∩ J, δ t = c t) → J ⊆ I := Iff.rfl

private theorem isMaximalKhOrbit_of_maximalIntegralCurve (t₀ : ℝ) {z₀ : PhaseSpace}
    (hz₀ : z₀ ∈ puncturedDomain) :
    let x₀ : puncturedOpen := ⟨z₀, hz₀⟩
    let I : Set ℝ := {t : ℝ | t - t₀ ∈ maximalIntegralCurveInterval (I := I_PS) puncturedField x₀}
    let c : ℝ → PhaseSpace :=
      fun t ↦ (maximalIntegralCurve (I := I_PS) puncturedField x₀ (t - t₀)).1
    IsMaximalKhOrbit c I ∧ t₀ ∈ I ∧ c t₀ = z₀ := by
  intro x₀ I c
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval (I := I_PS) puncturedField x₀ :=
    zero_mem_maximalIntegralCurveInterval cmdiff_puncturedField.contMDiffAt
  have hIopen : IsOpen I :=
    (isOpen_maximalIntegralCurveInterval (I := I_PS)).preimage (continuous_sub_right t₀)
  have hIord : I.OrdConnected := ⟨fun p hp q hq u hu ↦ by
    change u - t₀ ∈ maximalIntegralCurveInterval (I := I_PS) puncturedField x₀
    exact ordConnected_maximalIntegralCurveInterval.out hp hq
      ⟨sub_le_sub_right hu.1 t₀, sub_le_sub_right hu.2 t₀⟩⟩
  have ht₀ : t₀ ∈ I := by simp [I, h0]
  have hc0 : c t₀ = z₀ := by simp [c, x₀]
  have hm : IsMIntegralCurveOn (I := I_PS)
      (fun t ↦ maximalIntegralCurve (I := I_PS) puncturedField x₀ (t - t₀)) puncturedField I :=
    ((isMIntegralCurveOn_maximalIntegralCurve (I := I_PS) (x := x₀)
      cmdiff_puncturedField).comp_add (-t₀)).mono fun t ht ↦ by
        dsimp only [I] at ht
        simpa only [Set.mem_ofPred_eq, ← sub_eq_add_neg] using ht
  have hc_orb : IsKhOrbitOn c I := isKhOrbitOn_of_isMIntegralCurveOn hIopen hm
  refine ⟨⟨hIopen, hIord, ⟨t₀, ht₀⟩, hc_orb, fun J δ hJopen hJord hδ ⟨s, hsIJ, hseq⟩ ↦ ?_⟩,
    ht₀, hc0⟩
  have hagree : Set.EqOn c δ (I ∩ J) :=
    eqOn_of_isKhOrbitOn (hIord.inter hJord) (hc_orb.mono Set.inter_subset_left)
      (hδ.mono Set.inter_subset_right) hsIJ hseq.symm
  classical
  let η : ℝ → PhaseSpace := fun t ↦ if t ∈ I then c t else δ t
  have hIJord : (I ∪ J).OrdConnected := isPreconnected_iff_ordConnected.1
    ((isPreconnected_iff_ordConnected.2 hIord).union' ⟨s, hsIJ⟩
      (isPreconnected_iff_ordConnected.2 hJord))
  have hIJopen : IsOpen (I ∪ J) := hIopen.union hJopen
  have hη : IsKhOrbitOn η (I ∪ J) := by
    rintro t (htI | htJ)
    · refine ⟨by simp [η, htI, (hc_orb t htI).1], ?_⟩
      simpa [η, htI] using (hc_orb t htI).2.congr_of_eventuallyEq
        (by filter_upwards [hIopen.mem_nhds htI] with r hr; simp [hr])
    · have hηt : η t = δ t := by
        by_cases htI : t ∈ I
        · simp [η, htI, hagree ⟨htI, htJ⟩]
        · simp [η, htI]
      refine ⟨by rw [hηt]; exact (hδ t htJ).1, ?_⟩
      have hev : η =ᶠ[𝓝 t] δ := by
        filter_upwards [hJopen.mem_nhds htJ] with r hr
        by_cases hrI : r ∈ I
        · simp [η, hrI, hagree ⟨hrI, hr⟩]
        · simp [η, hrI]
      simpa [hηt] using (hδ t htJ).2.congr_of_eventuallyEq hev
  intro t htJ
  have hmin : min t₀ t ∈ I ∪ J := by rcases le_total t₀ t with h | h <;> simp [h, ht₀, htJ]
  have hmax : max t₀ t ∈ I ∪ J := by rcases le_total t₀ t with h | h <;> simp [h, ht₀, htJ]
  obtain ⟨a, ha, haI⟩ := Metric.isOpen_iff.mp hIJopen (min t₀ t) hmin
  obtain ⟨b, hb, hbI⟩ := Metric.isOpen_iff.mp hIJopen (max t₀ t) hmax
  let lo : ℝ := min t₀ t - a / 2
  let hi : ℝ := max t₀ t + b / 2
  have hsub : Set.Ioo lo hi ⊆ I ∪ J := fun r hr ↦ by
    dsimp only [lo, hi] at hr
    rcases lt_or_ge r (min t₀ t) with hr1 | hr1
    · exact haI (Metric.mem_ball.mpr
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1]))
    · rcases le_or_gt r (max t₀ t) with hr2 | hr2
      · exact hIJord.out hmin hmax ⟨hr1, hr2⟩
      · exact hbI (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2]))
  have hη_shift : IsKhOrbitOn (fun r ↦ η (r + t₀)) (Set.Ioo (lo - t₀) (hi - t₀)) :=
    (hη.mono hsub).comp_add t₀ fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let γ : ℝ → puncturedOpen := fun r ↦
    if hr : η (r + t₀) ∈ puncturedDomain then ⟨η (r + t₀), hr⟩ else x₀
  have hγ_int := isMIntegralCurveOn_of_isKhOrbitOn isOpen_Ioo hη_shift (γ := γ)
    fun r hr ↦ by simp only [γ, dite_eq_left (hη_shift r hr).1]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (lo - t₀) (hi - t₀) := by
    dsimp only [lo, hi]
    exact ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
  have ht_mem : t - t₀ ∈ Set.Ioo (lo - t₀) (hi - t₀) := by
    dsimp only [lo, hi]
    exact ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  have hγ0 : γ 0 = x₀ := by
    have hη0 : η (0 + t₀) = z₀ := by simp [η, ht₀, hc0]
    simp only [γ, hη0, dite_eq_left hz₀, x₀]
  exact hγ_int.subset_maximalIntegralCurveInterval h0_mem hγ0 ht_mem

/-- **Existence of maximal Kepler-Heisenberg orbits**: for every initial time `t₀` and
point `z₀ ∈ puncturedDomain`, there exists a maximal orbit `(c, I)` with `t₀ ∈ I` and
`c t₀ = z₀`. -/
theorem exists_isMaximalKhOrbit (t₀ : ℝ) {z₀ : PhaseSpace} (hz₀ : z₀ ∈ puncturedDomain) :
    ∃ (I : Set ℝ) (c : ℝ → PhaseSpace), IsMaximalKhOrbit c I ∧ t₀ ∈ I ∧ c t₀ = z₀ :=
  ⟨_, _, isMaximalKhOrbit_of_maximalIntegralCurve t₀ hz₀⟩

private lemma isMaximalKhOrbit_eqOn_maximalIntegralCurve {c : ℝ → PhaseSpace} {I : Set ℝ}
    (hc : IsMaximalKhOrbit c I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    let x₀ : puncturedOpen := ⟨c t₀, (hc.2.2.2.1 t₀ ht₀).1⟩
    I = {t : ℝ | t - t₀ ∈ maximalIntegralCurveInterval (I := I_PS) puncturedField x₀} ∧
      Set.EqOn c (fun t ↦ (maximalIntegralCurve (I := I_PS) puncturedField x₀ (t - t₀)).1) I := by
  intro x₀
  obtain ⟨hmax, hmt₀, hmc0⟩ := isMaximalKhOrbit_of_maximalIntegralCurve t₀ (hc.2.2.2.1 t₀ ht₀).1
  let J := {t : ℝ | t - t₀ ∈ maximalIntegralCurveInterval (I := I_PS) puncturedField x₀}
  let δ := fun t ↦ (maximalIntegralCurve (I := I_PS) puncturedField x₀ (t - t₀)).1
  have heq : I = J := Set.Subset.antisymm
    (hmax.2.2.2.2 I c hc.1 hc.2.1 hc.2.2.2.1 ⟨t₀, ⟨hmt₀, ht₀⟩, hmc0.symm⟩)
    (hc.2.2.2.2 J δ hmax.1 hmax.2.1 hmax.2.2.2.1 ⟨t₀, ⟨ht₀, hmt₀⟩, hmc0⟩)
  exact ⟨heq, eqOn_of_isKhOrbitOn hc.2.1 hc.2.2.2.1 (heq ▸ hmax.2.2.2.1) ht₀ hmc0.symm⟩

private lemma isCompact_preimage_puncturedOpen {K : Set PhaseSpace}
    (hK : IsCompact K) (hKp : K ⊆ puncturedDomain) :
    IsCompact ((Subtype.val : puncturedOpen → PhaseSpace) ⁻¹' K) :=
  (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by
    rw [Subtype.range_coe, coe_puncturedOpen]; exact hKp)).2 hK

private lemma tendsto_sub_nhdsLT (t₀ b : ℝ) :
    Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[<] b) (𝓝[<] (b - t₀)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_sub_right t₀).continuousAt (x := b)).tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_lt_sub_right (Set.mem_Iio.mp ht) t₀)

private lemma tendsto_sub_nhdsGT (t₀ a : ℝ) :
    Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[>] a) (𝓝[>] (a - t₀)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_sub_right t₀).continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_lt_sub_right (Set.mem_Ioi.mp ht) t₀)

/-- **Compact escape at a finite right endpoint**: if a maximal Kepler-Heisenberg orbit `c` on `I`
has finite supremum `b`, then `c t` eventually leaves every compact subset `K ⊆ puncturedDomain` as
`t → b⁻`. -/
theorem eventually_notMem_nhdsLT_of_isMaximalKhOrbit {c : ℝ → PhaseSpace} {I : Set ℝ} {b : ℝ}
    (hc : IsMaximalKhOrbit c I) (hb : IsLUB I b)
    {K : Set PhaseSpace} (hK : IsCompact K) (hKp : K ⊆ puncturedDomain) :
    ∀ᶠ t in 𝓝[<] b, c t ∉ K := by
  obtain ⟨t₀, ht₀⟩ := hc.2.2.1
  obtain ⟨hIeq, heq⟩ := isMaximalKhOrbit_eqOn_maximalIntegralCurve hc ht₀
  let x₀ : puncturedOpen := ⟨c t₀, (hc.2.2.2.1 t₀ ht₀).1⟩
  let J₀ := maximalIntegralCurveInterval (I := I_PS) puncturedField x₀
  have hJ₀_lub : IsLUB J₀ (b - t₀) := by
    refine ⟨fun s hs ↦ ?_, fun u hu ↦ ?_⟩
    · have hsI : s + t₀ ∈ I := by rw [hIeq]; simpa [J₀] using hs
      linarith [hb.1 hsI]
    · have hbt : b ≤ u + t₀ := hb.2 fun t ht ↦ by rw [hIeq] at ht; linarith [hu ht]
      linarith
  have hesc := eventually_notMem_nhdsLT_maximalIntegralCurve (I := I_PS)
    cmdiff_puncturedField hJ₀_lub (isCompact_preimage_puncturedOpen hK hKp)
  obtain ⟨a, _, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hJ₀_lub
  have hI_nhds : ∀ᶠ t in 𝓝[<] b, t ∈ I :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith)) fun t ht ↦ by
      rw [hIeq]; exact hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [hI_nhds, (tendsto_sub_nhdsLT t₀ b).eventually hesc] with t htI htK hmem
  have heqt : c t = (maximalIntegralCurve (I := I_PS) puncturedField x₀ (t - t₀)).1 := heq htI
  exact htK (by rw [Set.mem_preimage, ← heqt]; exact hmem)

/-- **Compact escape at a finite left endpoint**: if a maximal Kepler-Heisenberg orbit `c` on `I`
has finite infimum `a`, then `c t` eventually leaves every compact subset `K ⊆ puncturedDomain` as
`t → a⁺`. -/
theorem eventually_notMem_nhdsGT_of_isMaximalKhOrbit {c : ℝ → PhaseSpace} {I : Set ℝ} {a : ℝ}
    (hc : IsMaximalKhOrbit c I) (ha : IsGLB I a)
    {K : Set PhaseSpace} (hK : IsCompact K) (hKp : K ⊆ puncturedDomain) :
    ∀ᶠ t in 𝓝[>] a, c t ∉ K := by
  obtain ⟨t₀, ht₀⟩ := hc.2.2.1
  obtain ⟨hIeq, heq⟩ := isMaximalKhOrbit_eqOn_maximalIntegralCurve hc ht₀
  let x₀ : puncturedOpen := ⟨c t₀, (hc.2.2.2.1 t₀ ht₀).1⟩
  let J₀ := maximalIntegralCurveInterval (I := I_PS) puncturedField x₀
  have hJ₀_glb : IsGLB J₀ (a - t₀) := by
    refine ⟨fun s hs ↦ ?_, fun l hl ↦ ?_⟩
    · have hsI : s + t₀ ∈ I := by rw [hIeq]; simpa [J₀] using hs
      linarith [ha.1 hsI]
    · have hat : l + t₀ ≤ a := ha.2 fun t ht ↦ by rw [hIeq] at ht; linarith [hl ht]
      linarith
  have hesc := eventually_notMem_nhdsGT_maximalIntegralCurve (I := I_PS)
    cmdiff_puncturedField hJ₀_glb (isCompact_preimage_puncturedOpen hK hKp)
  obtain ⟨b, _, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hJ₀_glb
  have hI_nhds : ∀ᶠ t in 𝓝[>] a, t ∈ I :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith)) fun t ht ↦ by
      rw [hIeq]; exact hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [hI_nhds, (tendsto_sub_nhdsGT t₀ a).eventually hesc] with t htI htK hmem
  have heqt : c t = (maximalIntegralCurve (I := I_PS) puncturedField x₀ (t - t₀)).1 := heq htI
  exact htK (by rw [Set.mem_preimage, ← heqt]; exact hmem)

/-! ### A-orbits and consecutive zeros -/

/-- A Kepler-Heisenberg **A-orbit** (`(A1)` zero energy $H = 0$, `(A2)` avoids the $z$-axis,
`(A3)` $z(t)$ has at least three distinct zeros on its maximal domain `I`). -/
def IsAOrbit (c : ℝ → PhaseSpace) (I : Set ℝ) : Prop :=
  IsMaximalKhOrbit c I ∧
    (∀ t ∈ I, keplerHeisenbergH (c t) = 0) ∧
    (∀ t ∈ I, c t ∈ offZAxisDomain) ∧
    (∃ t₀ ∈ I, ∃ t₁ ∈ I, ∃ t₂ ∈ I, t₀ < t₁ ∧ t₁ < t₂ ∧
      (c t₀).1 2 = 0 ∧ (c t₁).1 2 = 0 ∧ (c t₂).1 2 = 0)

/-- Unfolding `IsAOrbit`. -/
theorem isAOrbit_iff (c : ℝ → PhaseSpace) (I : Set ℝ) :
    IsAOrbit c I ↔
      IsMaximalKhOrbit c I ∧
        (∀ t ∈ I, keplerHeisenbergH (c t) = 0) ∧
        (∀ t ∈ I, c t ∈ offZAxisDomain) ∧
        (∃ t₀ ∈ I, ∃ t₁ ∈ I, ∃ t₂ ∈ I, t₀ < t₁ ∧ t₁ < t₂ ∧
          (c t₀).1 2 = 0 ∧ (c t₁).1 2 = 0 ∧ (c t₂).1 2 = 0) := Iff.rfl

/-- Predicate expressing that `t₀ < t₁ < t₂` are three consecutive zeros of the $z$-coordinate of
`c` on `I` (with no zeros of `z` in `(t₀, t₁)` or `(t₁, t₂)`). -/
def IsConsecutiveZeros (c : ℝ → PhaseSpace) (I : Set ℝ) (t₀ t₁ t₂ : ℝ) : Prop :=
  t₀ ∈ I ∧ t₁ ∈ I ∧ t₂ ∈ I ∧ t₀ < t₁ ∧ t₁ < t₂ ∧
    (c t₀).1 2 = 0 ∧ (c t₁).1 2 = 0 ∧ (c t₂).1 2 = 0 ∧
    (∀ t ∈ Set.Ioo t₀ t₁, (c t).1 2 ≠ 0) ∧ (∀ t ∈ Set.Ioo t₁ t₂, (c t).1 2 ≠ 0)

/-- Unfolding `IsConsecutiveZeros`. -/
theorem isConsecutiveZeros_iff (c : ℝ → PhaseSpace) (I : Set ℝ) (t₀ t₁ t₂ : ℝ) :
    IsConsecutiveZeros c I t₀ t₁ t₂ ↔
      t₀ ∈ I ∧ t₁ ∈ I ∧ t₂ ∈ I ∧ t₀ < t₁ ∧ t₁ < t₂ ∧
        (c t₀).1 2 = 0 ∧ (c t₁).1 2 = 0 ∧ (c t₂).1 2 = 0 ∧
        (∀ t ∈ Set.Ioo t₀ t₁, (c t).1 2 ≠ 0) ∧ (∀ t ∈ Set.Ioo t₁ t₂, (c t).1 2 ≠ 0) := Iff.rfl

/-- A maximal zero-energy Kepler-Heisenberg orbit avoiding the $z$-axis with three consecutive
zeros of $z(t)$ is an A-orbit. -/
theorem isAOrbit_of_isConsecutiveZeros {c : ℝ → PhaseSpace} {I : Set ℝ} {t₀ t₁ t₂ : ℝ}
    (hmax : IsMaximalKhOrbit c I) (hH : ∀ t ∈ I, keplerHeisenbergH (c t) = 0)
    (hoff : ∀ t ∈ I, c t ∈ offZAxisDomain)
    (hzeros : IsConsecutiveZeros c I t₀ t₁ t₂) :
    IsAOrbit c I :=
  ⟨hmax, hH, hoff, t₀, hzeros.1, t₁, hzeros.2.1, t₂, hzeros.2.2.1, hzeros.2.2.2.1,
    hzeros.2.2.2.2.1, hzeros.2.2.2.2.2.1, hzeros.2.2.2.2.2.2.1, hzeros.2.2.2.2.2.2.2.1⟩

end Papers.arxiv_1912_12375

end
