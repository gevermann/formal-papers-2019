module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Noii, Fadi Aldakheel, Thomas Wick,
   Peter Wriggers, "An Adaptive Global-Local Approach for Phase-Field Modeling of Anisotropic
   Brittle Fracture", arXiv:1905.07519, https://arxiv.org/abs/1905.07519, DOI:
   https://doi.org/10.1016/j.cma.2019.112744. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robin-Type Global-Local Interface Coupling, Steklov–Poincaré Condensation, and Convergence

Mathematical formalization of the Robin-type Global-Local coupling system, discrete static
condensation (Schur-complement / Steklov–Poincaré Dirichlet-to-Neumann operator), exact convergence
characterization (Proposition 1), optimal Robin stiffness operators derived directly from block
equilibrium systems, linearized global Schur condensation, one-step exactness in the linear elastic
regime, and limiting Dirichlet/Neumann boundary conditions.

## Main declarations

- **Discrete Steklov–Poincaré / Schur complement & static condensation**:
  `Papers.arxiv_1905_07519.steklovPoincare`, `Papers.arxiv_1905_07519.static_condensation_eq`,
  `Papers.arxiv_1905_07519.static_condensation_iff`,
  `Papers.arxiv_1905_07519.isSymm_steklovPoincare`,
  `Papers.arxiv_1905_07519.posDef_steklovPoincare`,
  `Papers.arxiv_1905_07519.isUnit_steklovPoincare`,
  `Papers.arxiv_1905_07519.optimal_local_robin_increment`,
  `Papers.arxiv_1905_07519.optimal_global_robin_increment`,
  `Papers.arxiv_1905_07519.linearized_global_schur_condensed`.
- **Robin-type Global-Local interface coupling & Proposition 1 (on any real inner product space,
  instantiated on `L²(Γ)` and SPD matrix operators)**:
  `Papers.arxiv_1905_07519.robinRhsL`, `Papers.arxiv_1905_07519.robinRhsG`,
  `Papers.arxiv_1905_07519.IsRobinStep`, `Papers.arxiv_1905_07519.IsCoupledState`,
  `Papers.arxiv_1905_07519.isCoupledState_of_interface_eq`,
  `Papers.arxiv_1905_07519.interface_eq_iff_robinRhsL_eq`,
  `Papers.arxiv_1905_07519.interface_eq_iff_robinRhsL_eq_of_posDef`,
  `Papers.arxiv_1905_07519.interface_eq_of_robinRhsL_eq`,
  `Papers.arxiv_1905_07519.robinRhsL_eq_of_interface_eq`,
  `Papers.arxiv_1905_07519.not_interface_eq_of_robinRhsL_eq_zero_stiffness`,
  and `Papers.arxiv_1905_07519.interface_eq_iff_robinRhsL_eq_L2` instantiated directly on
  `MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 μ`.
- **Limiting Dirichlet–Neumann family**:
  `Papers.arxiv_1905_07519.robin_neumann_limit_zero`,
  `Papers.arxiv_1905_07519.robin_dirichlet_limit_atTop`.
- **One-step exactness of Schur-complement Robin iteration & concrete SPD witness**:
  `Papers.arxiv_1905_07519.robin_one_step_exact_of_schur_stiffness`,
  `Papers.arxiv_1905_07519.exists_spd_robin_witness`,
  `Papers.arxiv_1905_07519.exists_spd_robin_one_step_witness`.

## Source correspondence

Formalizes the Robin-type coupling theory and Appendix B from `arXiv:1905.07519`:
- `sec3.tex` Section 3.5 (`\label{Coupl7nL}`–`\label{eq_aug_stiff}`, Remark
  `\label{diff_scheme_from_robin}`, `\label{GlobalN1}`–`\label{lambdaFN1}`): local and global
  Robin boundary conditions, interface right-hand sides `Λ_L^{k-1}`, `Λ_G^k`, optimal augmented
  stiffness matrices `A_L = S_C` and `A_G = L_Lᵀ T_L^{-T} S_L`, linearized fictitious Schur
  condensation `(G̃₁)`–`(G̃₂)`, and limiting Dirichlet/Neumann boundary condition family.
- `appendixB.tex` (`\label{eqdefA2}`–`\label{eqdefA51}`, Proposition `\label{theorem1}`,
  `\label{proofa11}`–`\label{proofb9}`): block linearization, static condensation via the
  Steklov–Poincaré Schur complement `S(K) = K_bb - K_ba K_aa⁻¹ K_ab`, Proposition 1
  (equivalence of `u_Γ^{k,1/2} = u_Γ^k`, Global-Local coupling convergence, and `ΔΛ_L = 0`),
  and optimal Robin parameters.

## Formalization notes

Proposition 1 (`\label{theorem1}`, `appendixB.tex:106-157`) states that `ΔΛ_L = 0` suffices for
`u_Γ^{k,1/2} = u_Γ^k` without explicitly recording an injectivity hypothesis on `A_G`. When
`A_G = 0`, `not_interface_eq_of_robinRhsL_eq_zero_stiffness` constructs an explicit counterexample;
adding `Function.Injective A_G` (or `A_G.PosDef`) yields `interface_eq_iff_robinRhsL_eq`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_1905_07519

/-! ### 1. Discrete Static Condensation and Steklov–Poincaré (Schur Complement) Operator -/

section SteklovPoincare

variable {ιa ιb ιlam : Type*} [Fintype ιa] [DecidableEq ιa]

/-- Discrete Steklov–Poincaré (Dirichlet-to-Neumann) operator given by the Schur complement
`S(K) = K_bb - K_ba K_aa⁻¹ K_ab` of a block stiffness matrix partitioned into interior nodes `ιa`
and interface nodes `ιb`. -/
def steklovPoincare (Kaa : Matrix ιa ιa ℝ) (Kab : Matrix ιa ιb ℝ)
    (Kba : Matrix ιb ιa ℝ) (Kbb : Matrix ιb ιb ℝ) : Matrix ιb ιb ℝ :=
  Kbb - Kba * Kaa⁻¹ * Kab

theorem steklovPoincare_def (Kaa : Matrix ιa ιa ℝ) (Kab : Matrix ιa ιb ℝ)
    (Kba : Matrix ιb ιa ℝ) (Kbb : Matrix ιb ιb ℝ) :
    steklovPoincare Kaa Kab Kba Kbb = Kbb - Kba * Kaa⁻¹ * Kab := by rfl

/-- Static condensation: when the interior stiffness block `K_aa` is invertible, any equilibrium
increment `(Δu_a, Δu_b, Δλ)` solving the linearized block system satisfies
`Δu_a = -(K_aa⁻¹ K_ab) Δu_b` and `S(K) Δu_b = Lᵀ Δλ`. -/
theorem static_condensation_eq [Fintype ιb] [Fintype ιlam]
    {Kaa : Matrix ιa ιa ℝ} (hKaa : IsUnit Kaa)
    (Kab : Matrix ιa ιb ℝ) (Kba : Matrix ιb ιa ℝ) (Kbb : Matrix ιb ιb ℝ)
    (L : Matrix ιlam ιb ℝ) {duA : ιa → ℝ} {duB : ιb → ℝ} {dlam : ιlam → ℝ}
    (hInner : Kaa.mulVec duA + Kab.mulVec duB = 0)
    (hInter : Kba.mulVec duA + Kbb.mulVec duB - Lᵀ.mulVec dlam = 0) :
    duA = -((Kaa⁻¹ * Kab).mulVec duB) ∧
      (steklovPoincare Kaa Kab Kba Kbb).mulVec duB = Lᵀ.mulVec dlam := by
  have hInv : Kaa⁻¹ * Kaa = 1 := nonsing_inv_mul Kaa ((isUnit_iff_isUnit_det Kaa).mp hKaa)
  have hduA : duA = -((Kaa⁻¹ * Kab).mulVec duB) := by
    have h1 : Kaa.mulVec duA = -(Kab.mulVec duB) := eq_neg_of_add_eq_zero_left hInner
    calc duA = (1 : Matrix ιa ιa ℝ).mulVec duA := (one_mulVec duA).symm
      _ = (Kaa⁻¹ * Kaa).mulVec duA := by rw [hInv]
      _ = Kaa⁻¹.mulVec (Kaa.mulVec duA) := (mulVec_mulVec duA Kaa⁻¹ Kaa).symm
      _ = Kaa⁻¹.mulVec (-(Kab.mulVec duB)) := by rw [h1]
      _ = -(Kaa⁻¹.mulVec (Kab.mulVec duB)) := mulVec_neg (Kab.mulVec duB) Kaa⁻¹
      _ = -((Kaa⁻¹ * Kab).mulVec duB) := by rw [mulVec_mulVec]
  refine ⟨hduA, ?_⟩
  rw [steklovPoincare, sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec]
  have h2 : Kba.mulVec duA + Kbb.mulVec duB = Lᵀ.mulVec dlam := sub_eq_zero.mp hInter
  rw [hduA, mulVec_neg] at h2
  calc Kbb.mulVec duB - Kba.mulVec ((Kaa⁻¹ * Kab).mulVec duB)
      = -(Kba.mulVec ((Kaa⁻¹ * Kab).mulVec duB)) + Kbb.mulVec duB := by abel
    _ = Lᵀ.mulVec dlam := h2

/-- Equivalence between the full block tangent system and the statically condensed Steklov–Poincaré
interface relation when `K_aa` is invertible. -/
theorem static_condensation_iff [Fintype ιb] [Fintype ιlam]
    {Kaa : Matrix ιa ιa ℝ} (hKaa : IsUnit Kaa)
    (Kab : Matrix ιa ιb ℝ) (Kba : Matrix ιb ιa ℝ) (Kbb : Matrix ιb ιb ℝ)
    (L : Matrix ιlam ιb ℝ) (duA : ιa → ℝ) (duB : ιb → ℝ) (dlam : ιlam → ℝ) :
    (Kaa.mulVec duA + Kab.mulVec duB = 0 ∧
        Kba.mulVec duA + Kbb.mulVec duB - Lᵀ.mulVec dlam = 0) ↔
      (duA = -((Kaa⁻¹ * Kab).mulVec duB) ∧
        (steklovPoincare Kaa Kab Kba Kbb).mulVec duB = Lᵀ.mulVec dlam) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ static_condensation_eq hKaa Kab Kba Kbb L h1 h2, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hMulInv : Kaa * Kaa⁻¹ = 1 := mul_nonsing_inv Kaa ((isUnit_iff_isUnit_det Kaa).mp hKaa)
  constructor
  · rw [h1, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul, neg_add_cancel]
  · rw [h1, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc]
    rw [steklovPoincare, sub_mulVec] at h2
    calc -((Kba * Kaa⁻¹ * Kab).mulVec duB) + Kbb.mulVec duB - Lᵀ.mulVec dlam
        = (Kbb.mulVec duB - (Kba * Kaa⁻¹ * Kab).mulVec duB) - Lᵀ.mulVec dlam := by abel
      _ = 0 := sub_eq_zero.mpr h2

/-- Symmetry of the Steklov–Poincaré operator for a symmetric block stiffness matrix. -/
theorem isSymm_steklovPoincare {Kaa : Matrix ιa ιa ℝ} {Kab : Matrix ιa ιb ℝ}
    {Kbb : Matrix ιb ιb ℝ} (hKaa : Kaa.IsSymm) (hKbb : Kbb.IsSymm) :
    (steklovPoincare Kaa Kab Kabᵀ Kbb).IsSymm := by
  rw [steklovPoincare, IsSymm, transpose_sub, hKbb.eq, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hKaa.eq, Matrix.mul_assoc]

/-- Positive definiteness of the Steklov–Poincaré Schur complement for an SPD block stiffness
matrix `fromBlocks K_aa K_ab K_abᵀ K_bb`. -/
theorem posDef_steklovPoincare [Finite ιb]
    {Kaa : Matrix ιa ιa ℝ} {Kab : Matrix ιa ιb ℝ}
    {Kbb : Matrix ιb ιb ℝ} (hK : (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).PosDef) :
    (steklovPoincare Kaa Kab Kabᵀ Kbb).PosDef := by
  have := Fintype.ofFinite ιb
  have hKaaSub : (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).submatrix Sum.inl Sum.inl = Kaa := by
    ext i j; rfl
  have hKbbSub : (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).submatrix Sum.inr Sum.inr = Kbb := by
    ext i j; rfl
  have hKaa : Kaa.PosDef := hKaaSub ▸ hK.submatrix Sum.inl_injective
  have hKbb : Kbb.PosDef := hKbbSub ▸ hK.submatrix Sum.inr_injective
  have hKaaUnit : IsUnit Kaa := hKaa.isUnit
  have hSymm : (steklovPoincare Kaa Kab Kabᵀ Kbb).IsSymm :=
    isSymm_steklovPoincare (isHermitian_iff_isSymm.mp hKaa.isHermitian)
      (isHermitian_iff_isSymm.mp hKbb.isHermitian)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr hSymm, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  let u : ιa → ℝ := -((Kaa⁻¹ * Kab).mulVec v)
  let w : ιa ⊕ ιb → ℝ := Sum.elim u v
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hv
    ext j
    have hj := congrFun hw (Sum.inr j)
    simpa [w] using hj
  have hMulInv : Kaa * Kaa⁻¹ = 1 :=
    mul_nonsing_inv Kaa ((isUnit_iff_isUnit_det Kaa).mp hKaaUnit)
  have huEq : Kaa.mulVec u + Kab.mulVec v = 0 := by
    simp only [u, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul,
      neg_add_cancel]
  have hQuad : dotProduct w ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).mulVec w) =
      dotProduct v ((steklovPoincare Kaa Kab Kabᵀ Kbb).mulVec v) := by
    have hblk : (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).mulVec w =
        Sum.elim (Kaa.mulVec u + Kab.mulVec v) (Kabᵀ.mulVec u + Kbb.mulVec v) := by
      rw [fromBlocks_mulVec]
      rfl
    have hsum : dotProduct (Sum.elim u v)
        (Sum.elim (Kaa.mulVec u + Kab.mulVec v) (Kabᵀ.mulVec u + Kbb.mulVec v)) =
        dotProduct u (Kaa.mulVec u + Kab.mulVec v) +
          dotProduct v (Kabᵀ.mulVec u + Kbb.mulVec v) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hblk, hsum, huEq, dotProduct_zero, zero_add]
    congr 1
    simp only [u, steklovPoincare, sub_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc]
    abel
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hK).2 hw_ne
  simpa only [star_trivial, hQuad] using hpos

/-- Invertibility of the Steklov–Poincaré operator for an SPD block stiffness matrix. -/
theorem isUnit_steklovPoincare [Fintype ιb] [DecidableEq ιb]
    {Kaa : Matrix ιa ιa ℝ} {Kab : Matrix ιa ιb ℝ}
    {Kbb : Matrix ιb ιb ℝ} (hK : (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).PosDef) :
    IsUnit (steklovPoincare Kaa Kab Kabᵀ Kbb) :=
  (posDef_steklovPoincare hK).isUnit

end SteklovPoincare

section OptimalRobinParameters

/-- Optimal local Robin stiffness choice `A_L = S_C`
(Appendix B, `\label{proofa11}`–`\label{proofa12}`):
from the linearized complementary block equilibrium system `(K_aa, K_ab, K_ba, K_bb)` with
invertible interior block `K_aa` and Boolean interface restriction `J_G Δu_G = Δu_{C,b}`, static
condensation yields `(S_C J_G) Δu_G - L_Gᵀ Δλ_C = 0`, annihilating the local Robin increment. -/
theorem optimal_local_robin_increment {ιa ιb ιG ιlam : Type*}
    [Fintype ιa] [DecidableEq ιa] [Fintype ιb] [Fintype ιG] [Fintype ιlam]
    {Kaa : Matrix ιa ιa ℝ} (hKaa : IsUnit Kaa)
    (Kab : Matrix ιa ιb ℝ) (Kba : Matrix ιb ιa ℝ) (Kbb : Matrix ιb ιb ℝ)
    (JG : Matrix ιb ιG ℝ) (LG : Matrix ιlam ιb ℝ)
    {duA : ιa → ℝ} {duB : ιb → ℝ} {duG : ιG → ℝ} {dlamC : ιlam → ℝ}
    (hInner : Kaa.mulVec duA + Kab.mulVec duB = 0)
    (hInter : Kba.mulVec duA + Kbb.mulVec duB - LGᵀ.mulVec dlamC = 0)
    (hProj : JG.mulVec duG = duB) :
    (steklovPoincare Kaa Kab Kba Kbb * JG).mulVec duG - LGᵀ.mulVec dlamC = 0 := by
  have hCond := (static_condensation_eq hKaa Kab Kba Kbb LG hInner hInter).2
  rw [← mulVec_mulVec, hProj, hCond, sub_self]

/-- Optimal global Robin stiffness choice `A_G = L_Lᵀ (T_Lᵀ)⁻¹ S_L` (Appendix B, `\label{proofb9}`):
from the linearized local block equilibrium system `(K_aa, K_ab, K_ba, K_bb)` with invertible `K_aa`
and `T_L` and Boolean restriction `J_L Δu_L = Δu_{L,b}`, static condensation yields
`(A_G J_L) Δu_L - L_Lᵀ Δλ_L = 0`, annihilating the global Robin increment. -/
theorem optimal_global_robin_increment {ιa ιb ιL : Type*}
    [Fintype ιa] [DecidableEq ιa] [Fintype ιb] [DecidableEq ιb] [Fintype ιL]
    {Kaa : Matrix ιa ιa ℝ} (hKaa : IsUnit Kaa)
    (Kab : Matrix ιa ιb ℝ) (Kba : Matrix ιb ιa ℝ) (Kbb : Matrix ιb ιb ℝ)
    (JL : Matrix ιb ιL ℝ) (LL TL : Matrix ιb ιb ℝ) (hTL : IsUnit TL)
    {duA : ιa → ℝ} {duB : ιb → ℝ} {duL : ιL → ℝ} {dlamL : ιb → ℝ}
    (hInner : Kaa.mulVec duA + Kab.mulVec duB = 0)
    (hInter : Kba.mulVec duA + Kbb.mulVec duB - TLᵀ.mulVec dlamL = 0)
    (hProj : JL.mulVec duL = duB) :
    ((LLᵀ * (TLᵀ)⁻¹ * steklovPoincare Kaa Kab Kba Kbb) * JL).mulVec duL -
        LLᵀ.mulVec dlamL = 0 := by
  have hCond := (static_condensation_eq hKaa Kab Kba Kbb TL hInner hInter).2
  have hTLt : IsUnit TLᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact (isUnit_iff_isUnit_det TL).mp hTL
  have hInv : (TLᵀ)⁻¹ * TLᵀ = 1 :=
    nonsing_inv_mul TLᵀ ((isUnit_iff_isUnit_det TLᵀ).mp hTLt)
  rw [← mulVec_mulVec, hProj, ← mulVec_mulVec duB (LLᵀ * (TLᵀ)⁻¹) (steklovPoincare Kaa Kab Kba Kbb),
    hCond, mulVec_mulVec, Matrix.mul_assoc, hInv, Matrix.mul_one, sub_self]

/-- Linearized global Schur condensation for the fictitious domain (Section 3.5, Eqs. `(G̃₁)`–
`(G̃₂)` and Appendix B, Eq. `(B.5)`): eliminating the fictitious Lagrange multiplier increment
`Δλ_F` via the fictitious Steklov–Poincaré operator `S_F = S(K_F)` replaces `-L_Gᵀ Δλ_F` in the
linearized global balance by `-S_F Δu_{F,b}`. -/
theorem linearized_global_schur_condensed {ιa ιb ιlam : Type*}
    [Fintype ιa] [DecidableEq ιa] [Fintype ιb] [Fintype ιlam]
    {Kaa : Matrix ιa ιa ℝ} (hKaa : IsUnit Kaa)
    (Kab : Matrix ιa ιb ℝ) (Kba : Matrix ιb ιa ℝ) (Kbb : Matrix ιb ιb ℝ)
    (LG : Matrix ιlam ιb ℝ) {duFa : ιa → ℝ} {duFb : ιb → ℝ} {dlamF : ιlam → ℝ}
    (hFictInner : Kaa.mulVec duFa + Kab.mulVec duFb = 0)
    (hFictInter : Kba.mulVec duFa + Kbb.mulVec duFb - LGᵀ.mulVec dlamF = 0)
    {globalLHS extLoad dlamC : ιb → ℝ}
    (hG1 : globalLHS - LGᵀ.mulVec dlamF - dlamC - extLoad = 0) :
    globalLHS - (steklovPoincare Kaa Kab Kba Kbb).mulVec duFb - dlamC - extLoad = 0 := by
  have hCond := (static_condensation_eq hKaa Kab Kba Kbb LG hFictInner hFictInter).2
  rwa [← hCond] at hG1

end OptimalRobinParameters

/-! ### 2. Robin-Type Global-Local Coupling and Convergence Characterization -/

section RobinProposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local Robin right-hand side `Λ_L(λ_C, u_G; A_L) = A_L u_G - λ_C` in the interface inner product
space `H` (e.g. `L²(Γ)`). -/
def robinRhsL (AL : H →ₗ[ℝ] H) (lamC uG : H) : H :=
  AL uG - lamC

/-- Global Robin right-hand side `Λ_G(λ_L, u_L; A_G) = A_G u_L - λ_L` in `H`. -/
def robinRhsG (AG : H →ₗ[ℝ] H) (lamL uL : H) : H :=
  AG uL - lamL

theorem robinRhsL_def (AL : H →ₗ[ℝ] H) (lamC uG : H) : robinRhsL AL lamC uG = AL uG - lamC := by rfl
theorem robinRhsG_def (AG : H →ₗ[ℝ] H) (lamL uL : H) : robinRhsG AG lamL uL = AG uL - lamL := by rfl

/-- The four weak Robin-type interface equations `(C̃₁)`–`(C̃₄)` at Global-Local iteration `k`
for previous-step global interface state `(uGPrev, lamCPrev)` and current-step iterate
`(uG, uL, uGammaHalf, uGamma, lamC, lamL)` in a real inner product space `H`. -/
def IsRobinStep (AL AG : H →ₗ[ℝ] H) (uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H) :
    Prop :=
  (∀ v : H, ⟪lamL, v⟫_ℝ + ⟪AL uGammaHalf, v⟫_ℝ = ⟪robinRhsL AL lamCPrev uGPrev, v⟫_ℝ) ∧
  (∀ v : H, ⟪uGammaHalf - uL, v⟫_ℝ = 0) ∧
  (∀ v : H, ⟪lamC, v⟫_ℝ + ⟪AG uGamma, v⟫_ℝ = ⟪robinRhsG AG lamL uL, v⟫_ℝ) ∧
  (∀ v : H, ⟪uGammaHalf - uG, v⟫_ℝ = 0)

/-- The three converged Global-Local coupling conditions `(C₁)` (weak traction continuity),
`(C₂)` (global–interface displacement continuity), and `(C₃)` (local–interface displacement
continuity) at iteration `k`. -/
def IsCoupledState (uG uL uGamma lamC lamL : H) : Prop :=
  (∀ v : H, ⟪lamC + lamL, v⟫_ℝ = 0) ∧
  (∀ v : H, ⟪uGamma - uG, v⟫_ℝ = 0) ∧
  (∀ v : H, ⟪uGamma - uL, v⟫_ℝ = 0)

theorem isRobinStep_def (AL AG : H →ₗ[ℝ] H)
    (uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H) :
    IsRobinStep AL AG uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL ↔
      (∀ v : H, ⟪lamL, v⟫_ℝ + ⟪AL uGammaHalf, v⟫_ℝ = ⟪robinRhsL AL lamCPrev uGPrev, v⟫_ℝ) ∧
      (∀ v : H, ⟪uGammaHalf - uL, v⟫_ℝ = 0) ∧
      (∀ v : H, ⟪lamC, v⟫_ℝ + ⟪AG uGamma, v⟫_ℝ = ⟪robinRhsG AG lamL uL, v⟫_ℝ) ∧
      (∀ v : H, ⟪uGammaHalf - uG, v⟫_ℝ = 0) := by rfl

theorem isCoupledState_def (uG uL uGamma lamC lamL : H) :
    IsCoupledState uG uL uGamma lamC lamL ↔
      (∀ v : H, ⟪lamC + lamL, v⟫_ℝ = 0) ∧
      (∀ v : H, ⟪uGamma - uG, v⟫_ℝ = 0) ∧
      (∀ v : H, ⟪uGamma - uL, v⟫_ℝ = 0) := by rfl

private lemma eq_of_forall_inner_sub_eq_zero {x y : H} (h : ∀ v : H, ⟪x - y, v⟫_ℝ = 0) :
    x = y :=
  sub_eq_zero.mp (inner_self_eq_zero.mp (h (x - y)))

private lemma eq_zero_of_forall_inner_eq_zero {x : H} (h : ∀ v : H, ⟪x, v⟫_ℝ = 0) :
    x = 0 :=
  inner_self_eq_zero.mp (h x)

/-- Equivalent strong operator form of `IsRobinStep` in the inner product space `H`. -/
theorem isRobinStep_iff_eq (AL AG : H →ₗ[ℝ] H)
    (uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H) :
    IsRobinStep AL AG uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL ↔
      lamL + AL uGammaHalf = robinRhsL AL lamCPrev uGPrev ∧
      uGammaHalf = uL ∧
      lamC + AG uGamma = robinRhsG AG lamL uL ∧
      uGammaHalf = uG := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, eq_of_forall_inner_sub_eq_zero h2, ?_, eq_of_forall_inner_sub_eq_zero h4⟩
    · apply eq_of_forall_inner_sub_eq_zero
      intro v; rw [inner_sub_left, inner_add_left, h1 v, sub_self]
    · apply eq_of_forall_inner_sub_eq_zero
      intro v; rw [inner_sub_left, inner_add_left, h3 v, sub_self]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [← inner_add_left, h1]
    · rw [h2, sub_self, inner_zero_left]
    · rw [← inner_add_left, h3]
    · rw [h4, sub_self, inner_zero_left]

/-- Equivalent strong form of the coupled state `(C₁)`–`(C₃)` in `H`. -/
theorem isCoupledState_iff_eq (uG uL uGamma lamC lamL : H) :
    IsCoupledState uG uL uGamma lamC lamL ↔
      lamC + lamL = 0 ∧ uGamma = uG ∧ uGamma = uL := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨eq_zero_of_forall_inner_eq_zero h1, eq_of_forall_inner_sub_eq_zero h2,
      eq_of_forall_inner_sub_eq_zero h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun v ↦ by rw [h1, inner_zero_left],
      fun v ↦ by rw [h2, sub_self, inner_zero_left],
      fun v ↦ by rw [h3, sub_self, inner_zero_left]⟩

/-- Convergence sufficiency: if a Global-Local Robin iterate satisfies `(C̃₁)`–`(C̃₄)` and the
half-step and full-step interface displacements agree (`u_Γ^{k,1/2} = u_Γ^k`), then all three
Global-Local coupling conditions `(C₁)`, `(C₂)`, `(C₃)` hold simultaneously. -/
theorem isCoupledState_of_interface_eq {AL AG : H →ₗ[ℝ] H}
    {uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H}
    (hStep : IsRobinStep AL AG uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL)
    (hEq : uGammaHalf = uGamma) :
    IsCoupledState uG uL uGamma lamC lamL := by
  obtain ⟨_, h2, h3, h4⟩ := (isRobinStep_iff_eq ..).mp hStep
  rw [isCoupledState_iff_eq]
  have huL : uGamma = uL := hEq.symm.trans h2
  have huG : uGamma = uG := hEq.symm.trans h4
  refine ⟨?_, huG, huL⟩
  rw [robinRhsG, huL] at h3
  have h0 : lamC + AG uL - (AG uL - lamL) = 0 := sub_eq_zero.mpr h3
  calc lamC + lamL = lamC + AG uL - (AG uL - lamL) := by abel
    _ = 0 := h0

/-- If a Robin Global-Local iterate satisfies `u_Γ^{k,1/2} = u_Γ^k`, then the local Robin
right-hand side increment vanishes: `ΔΛ_L = Λ_L^k - Λ_L^{k-1} = 0`. -/
theorem robinRhsL_eq_of_interface_eq {AL AG : H →ₗ[ℝ] H}
    {uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H}
    (hStep : IsRobinStep AL AG uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL)
    (hEq : uGammaHalf = uGamma) :
    robinRhsL AL lamC uG - robinRhsL AL lamCPrev uGPrev = 0 := by
  have hCoup := isCoupledState_of_interface_eq hStep hEq
  obtain ⟨h1, _, _, h4⟩ := (isRobinStep_iff_eq ..).mp hStep
  obtain ⟨hTr, _, _⟩ := (isCoupledState_iff_eq ..).mp hCoup
  rw [add_comm] at hTr
  have hlamC : -lamC = lamL := neg_eq_of_add_eq_zero_left hTr
  rw [sub_eq_zero, robinRhsL, ← h4, sub_eq_add_neg, hlamC, add_comm, h1]

/-- Under injective global Robin stiffness `A_G`, vanishing local Robin increment
`ΔΛ_L = Λ_L^k - Λ_L^{k-1} = 0` implies `u_Γ^{k,1/2} = u_Γ^k`. -/
theorem interface_eq_of_robinRhsL_eq {AL AG : H →ₗ[ℝ] H} (hAG : Function.Injective AG)
    {uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H}
    (hStep : IsRobinStep AL AG uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL)
    (hDelta : robinRhsL AL lamC uG - robinRhsL AL lamCPrev uGPrev = 0) :
    uGammaHalf = uGamma := by
  obtain ⟨h1, h2, h3, h4⟩ := (isRobinStep_iff_eq ..).mp hStep
  have hLambdaEq : robinRhsL AL lamCPrev uGPrev = robinRhsL AL lamC uG :=
    (sub_eq_zero.mp hDelta).symm
  rw [hLambdaEq, robinRhsL, ← h4] at h1
  have hTr : lamC + lamL = 0 := by
    have h0 : lamL + AL uGammaHalf - (AL uGammaHalf - lamC) = 0 := sub_eq_zero.mpr h1
    calc lamC + lamL = lamL + AL uGammaHalf - (AL uGammaHalf - lamC) := by abel
      _ = 0 := h0
  rw [robinRhsG] at h3
  have hAG_eq : AG uGamma = AG uL := by
    have h0 : lamC + lamL + AG uGamma = AG uL := by
      calc lamC + lamL + AG uGamma = (lamC + AG uGamma) + lamL := by abel
        _ = (AG uL - lamL) + lamL := by rw [h3]
        _ = AG uL := sub_add_cancel _ _
    rwa [hTr, zero_add] at h0
  exact h2.trans (hAG hAG_eq).symm

/-- Full convergence equivalence: for injective global Robin stiffness `A_G`,
`u_Γ^{k,1/2} = u_Γ^k` holds if and only if `ΔΛ_L = Λ_L^k - Λ_L^{k-1} = 0`, and either condition
implies all three coupling conditions `(C₁)`–`(C₃)`. -/
theorem interface_eq_iff_robinRhsL_eq {AL AG : H →ₗ[ℝ] H} (hAG : Function.Injective AG)
    {uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H}
    (hStep : IsRobinStep AL AG uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL) :
    uGammaHalf = uGamma ↔ robinRhsL AL lamC uG - robinRhsL AL lamCPrev uGPrev = 0 :=
  ⟨robinRhsL_eq_of_interface_eq hStep, interface_eq_of_robinRhsL_eq hAG hStep⟩

/-- Sharpness of injectivity of `A_G`: when `A_G = 0` on a nontrivial space `H`, `ΔΛ_L = 0` and
`IsRobinStep` can hold simultaneously while `u_Γ^{k,1/2} ≠ u_Γ^k`. -/
theorem not_interface_eq_of_robinRhsL_eq_zero_stiffness [Nontrivial H] (AL : H →ₗ[ℝ] H) :
    ∃ uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H,
      IsRobinStep AL 0 uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL ∧
      robinRhsL AL lamC uG - robinRhsL AL lamCPrev uGPrev = 0 ∧
      uGammaHalf ≠ uGamma := by
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  refine ⟨0, 0, 0, 0, 0, e, 0, 0, ?_, ?_, he.symm⟩
  · rw [isRobinStep_iff_eq]; simp [robinRhsL, robinRhsG]
  · simp [robinRhsL]

/-- Direct instantiation of the Robin convergence equivalence on the canonical Bochner space
`L²(Γ) = MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 2 μ` for an interface measure `μ`. -/
theorem interface_eq_iff_robinRhsL_eq_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {AL AG : Lp (EuclideanSpace ℝ (Fin d)) 2 μ →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ}
    (hAG : Function.Injective AG)
    {uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : Lp (EuclideanSpace ℝ (Fin d)) 2 μ}
    (hStep : IsRobinStep AL AG uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL) :
    (uGammaHalf = uGamma ↔ robinRhsL AL lamC uG - robinRhsL AL lamCPrev uGPrev = 0) ∧
      (uGammaHalf = uGamma → IsCoupledState uG uL uGamma lamC lamL) :=
  ⟨interface_eq_iff_robinRhsL_eq hAG hStep, isCoupledState_of_interface_eq hStep⟩

end RobinProposition

/-! ### 3. Limiting Family of Boundary Conditions and SPD Matrix Specialization -/

section LimitingBC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pure Neumann limit (`A_G = 0`): `(C̃₃)` enforces weak traction continuity `λ_C^k + λ_L^k = 0`.
-/
theorem robin_neumann_limit_zero {AL : H →ₗ[ℝ] H}
    {uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H}
    (hStep : IsRobinStep AL 0 uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL) :
    lamC + lamL = 0 := by
  obtain ⟨_, _, h3, _⟩ := (isRobinStep_iff_eq ..).mp hStep
  simp only [robinRhsG, LinearMap.zero_apply, add_zero, zero_sub] at h3
  rw [h3, neg_add_cancel]

/-- Pure Dirichlet limit (`a_L → +∞`): if `λ_L + a_L • u_Γ^{k,1/2} = a_L • u_G^{k-1} - λ_C^{k-1}`
along a sequence `a_L(m) → +∞` with bounded traction sum `‖λ_L(m) + λ_C^{k-1}(m)‖ ≤ C`, then the
interface displacement mismatch `u_Γ^{k,1/2}(m) - u_G^{k-1}(m)` converges to `0`. -/
theorem robin_dirichlet_limit_atTop {aL : ℕ → ℝ} (haL : Tendsto aL atTop atTop)
    {lamL lamCPrev uGammaHalf uGPrev : ℕ → H} {C : ℝ}
    (hBound : ∀ m, ‖lamL m + lamCPrev m‖ ≤ C)
    (hRobin : ∀ m, lamL m + aL m • uGammaHalf m = aL m • uGPrev m - lamCPrev m) :
    Tendsto (fun m ↦ uGammaHalf m - uGPrev m) atTop (𝓝 0) := by
  have hNormLe : ∀ᶠ m in atTop, ‖uGammaHalf m - uGPrev m‖ ≤ C * (aL m)⁻¹ := by
    filter_upwards [haL.eventually_gt_atTop 0] with m hm
    have h1 : aL m • (uGammaHalf m - uGPrev m) = -(lamL m + lamCPrev m) := by
      rw [smul_sub]
      have h0 := hRobin m
      calc aL m • uGammaHalf m - aL m • uGPrev m
          = (lamL m + aL m • uGammaHalf m) - (aL m • uGPrev m - lamCPrev m) -
              (lamL m + lamCPrev m) := by abel
        _ = -(lamL m + lamCPrev m) := by rw [h0, sub_self, zero_sub]
    have hEq : uGammaHalf m - uGPrev m = -((aL m)⁻¹ • (lamL m + lamCPrev m)) := by
      calc uGammaHalf m - uGPrev m
          = (aL m)⁻¹ • (aL m • (uGammaHalf m - uGPrev m)) := by
              rw [smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
        _ = -((aL m)⁻¹ • (lamL m + lamCPrev m)) := by rw [h1, smul_neg]
    rw [hEq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (hBound m) (inv_nonneg.mpr hm.le)
  have hLim : Tendsto (fun m ↦ C * (aL m)⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m ↦ (aL m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp haL
    simpa only [mul_zero] using hinv.const_mul C
  exact squeeze_zero_norm' hNormLe hLim

end LimitingBC

/-! ### 4. One-Step Exactness of Schur-Complement Robin Iteration and Concrete SPD Witness -/

section LinearOneStepExactness

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- SPD matrix specialization of Proposition 1 on `EuclideanSpace ℝ m`: any positive-definite
global Robin stiffness matrix `A_G : Matrix m m ℝ` yields an injective linear map, so
`u_Γ^{k,1/2} = u_Γ^k ↔ ΔΛ_L = 0`. -/
theorem interface_eq_iff_robinRhsL_eq_of_posDef {AL AG : Matrix m m ℝ} (hAG : AG.PosDef)
    {uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : EuclideanSpace ℝ m}
    (hStep : IsRobinStep (toEuclideanLin AL) (toEuclideanLin AG)
      uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL) :
    uGammaHalf = uGamma ↔
      robinRhsL (toEuclideanLin AL) lamC uG -
        robinRhsL (toEuclideanLin AL) lamCPrev uGPrev = 0 := by
  have hInj : Function.Injective (toEuclideanLin AG) := by
    intro x y hxy
    have hmv : AG.mulVec x.ofLp = AG.mulVec y.ofLp := by
      have hx := congrArg WithLp.ofLp hxy
      simpa only [Matrix.toLpLin_apply] using hx
    exact WithLp.ofLp_injective 2 (hAG.mulVec_injective hmv)
  exact interface_eq_iff_robinRhsL_eq hInj hStep

/-- One-step exactness for a linear 2-subdomain condensed interface system: consider complementary
and local SPD Steklov–Poincaré operators `S_C, S_L : Matrix m m ℝ` with right-hand side `f_C`
(local domain unloaded, `S_L u_L = λ_L`, `S_C u_G = f_C + λ_C`). Starting from ANY previous global
state `(u_G^0, λ_C^0)` satisfying `S_C u_G^0 = f_C + λ_C^0`, setting the local Robin stiffness to
the exact complementary Steklov–Poincaré operator `A_L = S_C` causes the first Robin Global-Local
sweep (for ANY invertible global Robin stiffness `A_G`) to achieve `u_Γ^{1,1/2} = u_Γ^1`,
`ΔΛ_L = 0`, and the exact monolithic coupled interface displacement `(S_C + S_L) u = f_C`. -/
theorem robin_one_step_exact_of_schur_stiffness
    {SC SL AG : Matrix m m ℝ} (hAG : IsUnit AG)
    {fC uG0 lamC0 uL1 lamL1 uG1 lamC1 uGammaHalf uGamma1 : m → ℝ}
    (hPrevEquil : SC.mulVec uG0 = fC + lamC0)
    (hLocalEquil : SL.mulVec uL1 = lamL1)
    (hGlobalEquil : SC.mulVec uG1 = fC + lamC1)
    (hC1 : lamL1 + SC.mulVec uGammaHalf = SC.mulVec uG0 - lamC0)
    (hC2 : uGammaHalf = uL1)
    (hC3 : lamC1 + AG.mulVec uGamma1 = AG.mulVec uL1 - lamL1)
    (hC4 : uGammaHalf = uG1) :
    uGammaHalf = uGamma1 ∧
      lamC1 + lamL1 = 0 ∧
      (SC + SL).mulVec uGamma1 = fC := by
  have hfC : SC.mulVec uG0 - lamC0 = fC := by
    rw [hPrevEquil, add_sub_cancel_right]
  have hC1' : lamL1 + SC.mulVec uGammaHalf = fC := hC1.trans hfC
  have hSC_SL : (SC + SL).mulVec uGammaHalf = fC := by
    rw [add_mulVec, hC2, hLocalEquil, add_comm]
    rw [← hC2]
    exact hC1'
  have hTr : lamC1 + lamL1 = 0 := by
    have hlamC1 : lamC1 = SC.mulVec uGammaHalf - fC := by
      rw [hC4, hGlobalEquil, add_sub_cancel_left]
    have hlamL1 : lamL1 = fC - SC.mulVec uGammaHalf := eq_sub_of_add_eq hC1'
    rw [hlamC1, hlamL1]
    abel
  have hAG_eq : AG.mulVec uGamma1 = AG.mulVec uL1 := by
    have h0 : (lamC1 + lamL1) + AG.mulVec uGamma1 = AG.mulVec uL1 := by
      calc (lamC1 + lamL1) + AG.mulVec uGamma1
          = (lamC1 + AG.mulVec uGamma1) + lamL1 := by abel
        _ = (AG.mulVec uL1 - lamL1) + lamL1 := by rw [hC3]
        _ = AG.mulVec uL1 := sub_add_cancel _ _
    rwa [hTr, zero_add] at h0
  have huEq : uGammaHalf = uGamma1 := by
    have hInj := mulVec_injective_iff_isUnit.mpr hAG
    exact hC2.trans (hInj hAG_eq).symm
  refine ⟨huEq, hTr, ?_⟩
  rwa [← huEq]

/-- Concrete SPD `Fin 2 ⊕ Fin 2` witness: builds an explicit symmetric positive-definite block
stiffness matrix `K` (2 interior DOFs + 2 interface DOFs) and proves its Steklov–Poincaré Schur
complement `S(K)` is positive definite and invertible. -/
theorem exists_spd_robin_witness :
    ∃ (Kaa Kab Kbb : Matrix (Fin 2) (Fin 2) ℝ),
      (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).PosDef ∧
      (steklovPoincare Kaa Kab Kabᵀ Kbb).PosDef ∧
      IsUnit (steklovPoincare Kaa Kab Kabᵀ Kbb) := by
  let Kaa : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Kab : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Kbb : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hSymm : (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).IsSymm := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [Kaa, Kab, Kbb]
  have hPosDef : (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hSymm, fun v hv ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hv' : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 ∨ v (Sum.inr 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext x
      rcases x with i | i <;> fin_cases i <;> simp [hall]
    have hcalc :
        v (Sum.inl 0) * ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inl 0) (Sum.inl 0) *
            v (Sum.inl 0) + (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inl 0) (Sum.inl 1) *
            v (Sum.inl 1) + ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inl 0) (Sum.inr 0) *
            v (Sum.inr 0) + (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inl 0) (Sum.inr 1) *
            v (Sum.inr 1))) +
        v (Sum.inl 1) * ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inl 1) (Sum.inl 0) *
            v (Sum.inl 0) + (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inl 1) (Sum.inl 1) *
            v (Sum.inl 1) + ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inl 1) (Sum.inr 0) *
            v (Sum.inr 0) + (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inl 1) (Sum.inr 1) *
            v (Sum.inr 1))) +
        (v (Sum.inr 0) * ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inr 0) (Sum.inl 0) *
            v (Sum.inl 0) + (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inr 0) (Sum.inl 1) *
            v (Sum.inl 1) + ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inr 0) (Sum.inr 0) *
            v (Sum.inr 0) + (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inr 0) (Sum.inr 1) *
            v (Sum.inr 1))) +
        v (Sum.inr 1) * ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inr 1) (Sum.inl 0) *
            v (Sum.inl 0) + (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inr 1) (Sum.inl 1) *
            v (Sum.inl 1) + ((Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inr 1) (Sum.inr 0) *
            v (Sum.inr 0) + (Matrix.fromBlocks Kaa Kab Kabᵀ Kbb) (Sum.inr 1) (Sum.inr 1) *
            v (Sum.inr 1)))) =
          3 * v (Sum.inl 0) ^ 2 + 3 * v (Sum.inl 1) ^ 2 +
            3 * v (Sum.inr 0) ^ 2 + 3 * v (Sum.inr 1) ^ 2 +
            (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 + (v (Sum.inl 1) + v (Sum.inr 1)) ^ 2 := by
      simp [Kaa, Kab, Kbb]
      ring
    rw [hcalc]
    rcases hv' with h | h | h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1)),
        sq_nonneg (v (Sum.inr 0)), sq_nonneg (v (Sum.inr 1)),
        sq_nonneg (v (Sum.inl 0) + v (Sum.inr 0)), sq_nonneg (v (Sum.inl 1) + v (Sum.inr 1))]
  exact ⟨Kaa, Kab, Kbb, hPosDef, posDef_steklovPoincare hPosDef, isUnit_steklovPoincare hPosDef⟩

/-- Concrete SPD one-step Robin convergence witness: instantiates Proposition 1 and
`robin_one_step_exact_of_schur_stiffness` on explicit SPD `2 × 2` Steklov–Poincaré matrices
`S_C = (15 / 4) I`, `S_L = 2 I`, `A_L = S_C`, and `A_G = I` with external interface load `f_C`. -/
theorem exists_spd_robin_one_step_witness :
    let SC : Matrix (Fin 2) (Fin 2) ℝ := (15 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let SL : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let AG : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let fC : Fin 2 → ℝ := ![23, 0]
    let uG0 : Fin 2 → ℝ := 0
    let lamC0 : Fin 2 → ℝ := -fC
    let uGamma : Fin 2 → ℝ := ![4, 0]
    let lamL1 : Fin 2 → ℝ := SL.mulVec uGamma
    let lamC1 : Fin 2 → ℝ := SC.mulVec uGamma - fC
    ∃ (uL1 uG1 uGammaHalf uGamma1 : Fin 2 → ℝ),
      uGammaHalf = uGamma ∧ uGamma1 = uGamma ∧
      IsRobinStep (toEuclideanLin SC) (toEuclideanLin AG)
        (WithLp.toLp 2 uG0) (WithLp.toLp 2 lamC0)
        (WithLp.toLp 2 uG1) (WithLp.toLp 2 uL1)
        (WithLp.toLp 2 uGammaHalf) (WithLp.toLp 2 uGamma1)
        (WithLp.toLp 2 lamC1) (WithLp.toLp 2 lamL1) ∧
      (SC + SL).mulVec uGamma1 = fC := by
  dsimp only
  refine ⟨![4, 0], ![4, 0], ![4, 0], ![4, 0], rfl, rfl, ?_, ?_⟩
  · rw [isRobinStep_iff_eq]
    refine ⟨?_, rfl, ?_, rfl⟩
    · apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [robinRhsL, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · apply WithLp.ofLp_injective 2
      ext i
      simp only [robinRhsG, Matrix.ofLp_toLpLin, Matrix.toLin'_apply', WithLp.ofLp_add,
        WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, smul_mulVec, one_mulVec, Pi.smul_apply,
        smul_eq_mul]
      fin_cases i <;> norm_num
  · ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

end LinearOneStepExactness

end Papers.arxiv_1905_07519
