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

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1905_07519.Constitutive
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Phase-Field PDE, Maximum Principle, and Irreversibility

Sobolev-space (`TauCeti.W1p volume Ω 2 = H¹(Ω)`) analysis of the anisotropic phase-field brittle
fracture variational problem:

1. **Admissible irreversibility set `W_in ⊆ H¹(Ω)` (Section 2.1, Eq. (11))**: nonemptiness,
   convexity, closedness in the `H¹(Ω)` norm, and non-linearity (failure of closure under negation)
   on open sets `Ω ⊆ EuclideanSpace ℝ (Fin d)`.
2. **Anisotropic phase-field bilinear form, Lax–Milgram well-posedness, variational equivalence,
   and nonlinear `d_+` equivalence (Section 2.5, Formulations 2.4–2.5 & Section 3.3, Eq. (L))**:
   symmetric continuous coercive bilinear form on `H¹(Ω)`, unique weak solution via Lax–Milgram,
   global minimization equivalence, and equivalence with the nonlinear `d_+` Formulation 2.5.
3. **Weak maximum principle `0 ≤ d ≤ 1` a.e. and monotonicity/irreversibility `d₂ ≤ d₁` a.e.
   (Section 2.2 Remark 2.1 & Section 2.5)**: exact `H¹(Ω)` truncation proofs using
   `TauCeti.W1p.posPartAbove`, proving both physical bounds `0 ≤ d ≤ 1` a.e. and that monotone
   history `H₁ ≤ H₂` enforces crack irreversibility `d₂ ≤ d₁` a.e.
4. **History variable monotonicity & KKT complementarity (Section 2.5, Eqs. (20)–(24))**.
5. **Concrete planar `(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)` non-vacuity witness**.

## Main declarations

- **Admissible irreversibility set**: `Papers.arxiv_1905_07519.admissiblePhaseFieldSet`,
  `Papers.arxiv_1905_07519.admissiblePhaseFieldSet_nonempty`,
  `Papers.arxiv_1905_07519.convex_admissiblePhaseFieldSet`,
  `Papers.arxiv_1905_07519.isClosed_admissiblePhaseFieldSet`,
  `Papers.arxiv_1905_07519.admissiblePhaseFieldSet_not_neg_closed`.
- **Anisotropic phase-field PDE, Lax–Milgram & nonlinear `d_+` equivalence**:
  `Papers.arxiv_1905_07519.phaseFieldBilin`, `Papers.arxiv_1905_07519.phaseFieldRhs`,
  `Papers.arxiv_1905_07519.phaseFieldEnergy`,
  `Papers.arxiv_1905_07519.phaseFieldResidualPos`,
  `Papers.arxiv_1905_07519.phaseFieldBilinFun_symm`,
  `Papers.arxiv_1905_07519.isCoercive_phaseFieldBilin`,
  `Papers.arxiv_1905_07519.existsUnique_phaseField_solution`,
  `Papers.arxiv_1905_07519.phaseField_solution_iff_isMin`,
  `Papers.arxiv_1905_07519.phaseField_solution_nonneg_ae`,
  `Papers.arxiv_1905_07519.phaseField_solution_le_one_ae`,
  `Papers.arxiv_1905_07519.phaseField_solution_comparison_ae`,
  `Papers.arxiv_1905_07519.existsUnique_phaseField_solution_bounds`,
  `Papers.arxiv_1905_07519.phaseFieldResidualPos_nonneg_ae`,
  `Papers.arxiv_1905_07519.phaseFieldResidualPos_iff_bilin`,
  `Papers.arxiv_1905_07519.existsUnique_phaseFieldResidualPos`.
- **History field & KKT**: `Papers.arxiv_1905_07519.historyMax`,
  `Papers.arxiv_1905_07519.historyMax_mono`, `Papers.arxiv_1905_07519.le_historyMax`,
  `Papers.arxiv_1905_07519.historyMax_succ`,
  `Papers.arxiv_1905_07519.kkt_complementarity_iff`.
- **Concrete `(0, 1)²` witness**: `Papers.arxiv_1905_07519.unitSquare2D`,
  `Papers.arxiv_1905_07519.volume_unitSquare2D_lt_top`,
  `Papers.arxiv_1905_07519.exists_unitSquare_phaseField_witness`.

## Source correspondence

Formalizes the Sobolev-space, variational, and irreversibility results from `arXiv:1905.07519`
(`sec2.tex`):
- Section 2.1 (`\label{space1}`, lines 180–190): admissible set `W_in ⊆ H¹(Ω)`.
- Section 2.2 Remark `\label{Rem_phi_pos}`: physical phase-field bounds `0 ≤ d ≤ 1` a.e.
- Section 2.5 (`\label{7_irreversible_response}`, `\label{eq31}`, `\label{form_3_final}`):
  history variable `H`, KKT complementarity, nonlinear `d_+` weak form equivalence,
  Lax–Milgram well-posedness, and history-driven irreversibility `d^n ≤ d^{n-1}` a.e.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_07519

private lemma gradient_neg_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.W1p volume Ω 2) :
    ⇑(TauCeti.W1p.gradient (-u)) =ᵐ[volume.restrict Ω] -⇑(TauCeti.W1p.gradient u) := by
  rw [TauCeti.W1p.gradient_neg]
  exact Lp.coeFn_neg (TauCeti.W1p.gradient u)

private lemma gradient_smul_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : TauCeti.W1p volume Ω 2) :
    ⇑(TauCeti.W1p.gradient (c • u)) =ᵐ[volume.restrict Ω] c • ⇑(TauCeti.W1p.gradient u) := by
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  exact Lp.coeFn_smul c (TauCeti.W1p.gradient u)

private lemma gradient_add_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : TauCeti.W1p volume Ω 2) :
    ⇑(TauCeti.W1p.gradient (u + v)) =ᵐ[volume.restrict Ω]
      ⇑(TauCeti.W1p.gradient u) + ⇑(TauCeti.W1p.gradient v) := by
  rw [TauCeti.W1p.gradient_add]
  exact Lp.coeFn_add (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)

private lemma gradient_sub_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : TauCeti.W1p volume Ω 2) :
    ⇑(TauCeti.W1p.gradient (u - v)) =ᵐ[volume.restrict Ω]
      ⇑(TauCeti.W1p.gradient u) - ⇑(TauCeti.W1p.gradient v) := by
  rw [TauCeti.W1p.gradient_sub]
  exact Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)

/-! ### 1. Admissible Irreversibility Set `W_in ⊆ H¹(Ω)` -/

section AdmissibleSet

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The constrained admissible phase-field subset `W_in = {d ∈ H¹(Ω) | 0 ≤ d ≤ d_old a.e.}` of
the Sobolev Hilbert space `TauCeti.W1p volume Ω 2`. -/
def admissiblePhaseFieldSet (dOld : TauCeti.W1p volume Ω 2) :
    Set (TauCeti.W1p volume Ω 2) :=
  {u | (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value u x) ∧
       (∀ᵐ x ∂(volume.restrict Ω), TauCeti.W1p.value u x ≤ TauCeti.W1p.value dOld x)}

theorem mem_admissiblePhaseFieldSet_iff (dOld u : TauCeti.W1p volume Ω 2) :
    u ∈ admissiblePhaseFieldSet dOld ↔
      (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value u x) ∧
      (∀ᵐ x ∂(volume.restrict Ω), TauCeti.W1p.value u x ≤ TauCeti.W1p.value dOld x) := by rfl

/-- If `0 ≤ d_old` a.e., then `0 ∈ W_in` and `d_old ∈ W_in`, so `W_in` is nonempty. -/
theorem admissiblePhaseFieldSet_nonempty {dOld : TauCeti.W1p volume Ω 2}
    (hOld : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value dOld x) :
    (admissiblePhaseFieldSet dOld).Nonempty :=
  ⟨dOld, hOld, ae_of_all _ fun _ ↦ le_rfl⟩

/-- `W_in` is a convex subset of `H¹(Ω)`. -/
theorem convex_admissiblePhaseFieldSet (dOld : TauCeti.W1p volume Ω 2) :
    Convex ℝ (admissiblePhaseFieldSet dOld) := by
  intro u hu v hv a b ha hb hab
  have hval : ⇑(TauCeti.W1p.value (a • u + b • v)) =ᵐ[volume.restrict Ω]
      fun x ↦ a * TauCeti.W1p.value u x + b * TauCeti.W1p.value v x := by
    have hadd := TauCeti.W1p.value_add_ae (a • u) (b • v)
    have ha' := TauCeti.W1p.value_smul_ae a u
    have hb' := TauCeti.W1p.value_smul_ae b v
    filter_upwards [hadd, ha', hb'] with x h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨?_, ?_⟩
  · filter_upwards [hval, hu.1, hv.1] with x hx hu0 hv0
    rw [hx]
    positivity
  · filter_upwards [hval, hu.2, hv.2] with x hx hu1 hv1
    rw [hx]
    calc a * TauCeti.W1p.value u x + b * TauCeti.W1p.value v x
        ≤ a * TauCeti.W1p.value dOld x + b * TauCeti.W1p.value dOld x :=
          add_le_add (mul_le_mul_of_nonneg_left hu1 ha) (mul_le_mul_of_nonneg_left hv1 hb)
      _ = (a + b) * TauCeti.W1p.value dOld x := (add_mul a b _).symm
      _ = TauCeti.W1p.value dOld x := by rw [hab, one_mul]

/-- `W_in` is a closed subset of `H¹(Ω)`. -/
theorem isClosed_admissiblePhaseFieldSet (dOld : TauCeti.W1p volume Ω 2) :
    IsClosed (admissiblePhaseFieldSet dOld) := by
  rw [← isSeqClosed_iff_isClosed]
  intro useq u hmem hlim
  have hvlim : Tendsto (fun n ↦ TauCeti.W1p.value (useq n)) atTop (𝓝 (TauCeti.W1p.value u)) :=
    (TauCeti.W1p.tendsto_iff_value_gradient.mp hlim).1
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hvlim).exists_seq_tendsto_ae
  have hge0 : ∀ᵐ x ∂(volume.restrict Ω), ∀ k, 0 ≤ TauCeti.W1p.value (useq (ns k)) x :=
    ae_all_iff.mpr fun k ↦ (hmem (ns k)).1
  have hleOld : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ k, TauCeti.W1p.value (useq (ns k)) x ≤ TauCeti.W1p.value dOld x :=
    ae_all_iff.mpr fun k ↦ (hmem (ns k)).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hae, hge0] with x hx h0
    exact ge_of_tendsto hx (Eventually.of_forall h0)
  · filter_upwards [hae, hleOld] with x hx h1
    exact le_of_tendsto hx (Eventually.of_forall h1)

/-- Non-linearity of `W_in`: if `d_old ≥ 0` a.e. and `d_old ≠ 0`, then `d_old ∈ W_in` while
`-d_old ∉ W_in`, so `W_in` is not a linear subspace of `H¹(Ω)`. -/
theorem admissiblePhaseFieldSet_not_neg_closed {dOld : TauCeti.W1p volume Ω 2}
    (hOld : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value dOld x) (hne : dOld ≠ 0) :
    dOld ∈ admissiblePhaseFieldSet dOld ∧ -dOld ∉ admissiblePhaseFieldSet dOld := by
  refine ⟨⟨hOld, ae_of_all _ fun _ ↦ le_rfl⟩, fun hneg ↦ hne ?_⟩
  have hzero : TauCeti.W1p.value dOld = 0 := by
    apply Lp.ext
    filter_upwards [hOld, hneg.1, TauCeti.W1p.value_neg_ae dOld,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x h0 h1 h2 h3
    simp only [Pi.neg_apply, Pi.zero_apply] at h2 h3
    rw [h2] at h1
    rw [h3]
    linarith
  exact TauCeti.W1p.ext_value (hzero.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero]))

end AdmissibleSet

/-! ### 2. Anisotropic Phase-Field Weak Form, Lax–Milgram Well-Posedness, Maximum Principle,
and Irreversibility Comparison -/

section PhaseFieldPDE

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma inner_aniso_nonneg {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {alpha : ℝ} (halpha : 0 ≤ alpha) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, v⟫_ℝ + alpha * ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have h1 : 0 ≤ ⟪v, v⟫_ℝ := real_inner_self_nonneg
  have h2 : 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
    have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v.ofLp
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial,
      dotProduct_comm] using hdot
  nlinarith

private lemma norm_toEuclideanLin_le (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d), ‖M.toEuclideanLin v‖ ≤ C * ‖v‖ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    M.toEuclideanLin.toContinuousLinearMap
  exact ⟨‖L‖, norm_nonneg L, fun v ↦ L.le_opNorm v⟩

private lemma integrable_weight_mul_value {H : EuclideanSpace ℝ (Fin d) → ℝ} {Hmax : ℝ}
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (kappa : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ (1 + 2 * (1 - kappa) * H x) *
      (TauCeti.W1p.value u x * TauCeti.W1p.value v x)) (volume.restrict Ω) := by
  have hprod : Integrable (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x)
      (volume.restrict Ω) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_mul (Lp.memLp (TauCeti.W1p.value v))
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value v x))
      (volume.restrict Ω) :=
    (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul hHm)).mul
      hprod.aestronglyMeasurable
  let C : ℝ := 1 + 2 * |1 - kappa| * max Hmax 0
  refine (hprod.norm.const_mul C).mono' hmeas ?_
  filter_upwards [hH0, hHle] with x hx0 hxle
  rw [Real.norm_eq_abs, abs_mul]
  have hw : |1 + 2 * (1 - kappa) * H x| ≤ C := by
    calc |1 + 2 * (1 - kappa) * H x|
        ≤ |1| + |2 * (1 - kappa) * H x| := abs_add_le _ _
      _ = 1 + 2 * |1 - kappa| * H x := by
          rw [abs_one, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hx0]
      _ ≤ 1 + 2 * |1 - kappa| * max Hmax 0 := by
          have h1 : H x ≤ max Hmax 0 := hxle.trans (le_max_left Hmax 0)
          nlinarith [abs_nonneg (1 - kappa)]
  have hmul : |1 + 2 * (1 - kappa) * H x| * |TauCeti.W1p.value u x * TauCeti.W1p.value v x| ≤
      C * |TauCeti.W1p.value u x * TauCeti.W1p.value v x| :=
    mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  simpa [Real.norm_eq_abs] using hmul

private lemma integrable_grad_aniso (l alpha : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
      alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ))
      (volume.restrict Ω) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    M.toEuclideanLin.toContinuousLinearMap
  have h1 : Integrable (fun x ↦ ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict Ω) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).integrable_inner (Lp.memLp (TauCeti.W1p.gradient v))
  have hLv : MemLp (fun x ↦ L (TauCeti.W1p.gradient v x)) 2 (volume.restrict Ω) :=
    L.comp_memLp (TauCeti.W1p.gradient v)
  have h2 : Integrable
      (fun x ↦ ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)
      (volume.restrict Ω) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).integrable_inner hLv
  exact (h1.add (h2.const_mul alpha)).const_mul (l ^ 2)

/-- Raw bilinear pairing for the weak anisotropic phase-field PDE on `H¹(Ω)`:
`a_pf(u, v) = ∫_Ω ((1 + 2 (1 - κ) H(x)) u v + l² ⟨∇u, (I + α M) ∇v⟩) dx`. -/
def phaseFieldBilinFun (l alpha kappa : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (u v : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in Ω, ((1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value v x) +
    l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
      alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)) ∂volume

/-- Symmetry of the anisotropic phase-field bilinear form when `M` is symmetric. -/
theorem phaseFieldBilinFun_symm {l alpha kappa : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (H : EuclideanSpace ℝ (Fin d) → ℝ) (u v : TauCeti.W1p volume Ω 2) :
    phaseFieldBilinFun l alpha kappa M H u v = phaseFieldBilinFun l alpha kappa M H v u := by
  unfold phaseFieldBilinFun
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  have hMinner : ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ =
      ⟪TauCeti.W1p.gradient v x, M.toEuclideanLin (TauCeti.W1p.gradient u x)⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM.eq]
  rw [mul_comm (TauCeti.W1p.value u x), real_inner_comm (TauCeti.W1p.gradient u x), hMinner]

/-- Continuity bound `|a_pf(u, v)| ≤ C ‖u‖_{H¹} ‖v‖_{H¹}` for bounded measurable `H ≥ 0`. -/
theorem abs_phaseFieldBilinFun_le {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : TauCeti.W1p volume Ω 2,
      |phaseFieldBilinFun l alpha kappa M H u v| ≤ C * ‖u‖ * ‖v‖ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    M.toEuclideanLin.toContinuousLinearMap
  let C1 : ℝ := 1 + 2 * |1 - kappa| * max Hmax 0
  let C2 : ℝ := l ^ 2 * (1 + |alpha| * ‖L‖)
  refine ⟨C1 + C2, by positivity, fun u v ↦ ?_⟩
  have hInt1 := integrable_weight_mul_value hHm hH0 hHle kappa u v
  have hInt2 := integrable_grad_aniso l alpha M u v
  have hval_le : ∫ x in Ω, |TauCeti.W1p.value u x * TauCeti.W1p.value v x| ∂volume ≤
      ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value v‖ := by
    have hu : MemLp (fun x ↦ TauCeti.W1p.value u x) (ENNReal.ofReal (2 : ℝ))
        (volume.restrict Ω) := by simpa using Lp.memLp (TauCeti.W1p.value u)
    have hv : MemLp (fun x ↦ TauCeti.W1p.value v x) (ENNReal.ofReal (2 : ℝ))
        (volume.restrict Ω) := by simpa using Lp.memLp (TauCeti.W1p.value v)
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hu hv
    have hnormu : (∫ x in Ω, ‖TauCeti.W1p.value u x‖ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) =
        ‖TauCeti.W1p.value u‖ := by
      have hsq := Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value u)
      simp only [Real.rpow_two, hsq, one_div]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hnormv : (∫ x in Ω, ‖TauCeti.W1p.value v x‖ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) =
        ‖TauCeti.W1p.value v‖ := by
      have hsq := Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value v)
      simp only [Real.rpow_two, hsq, one_div]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [hnormu, hnormv] at hcs
    refine (integral_mono_ae ?_ ?_ ?_).trans hcs
    · exact ((Lp.memLp (TauCeti.W1p.value u)).integrable_mul (Lp.memLp (TauCeti.W1p.value v))).abs
    · exact (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_mul
        (Lp.memLp (TauCeti.W1p.value v)).norm
    · exact ae_of_all _ fun x ↦ by simp [abs_mul, Real.norm_eq_abs]
  have hgrad_le : ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖ ∂volume ≤
      ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient v‖ := by
    have hu : MemLp (fun x ↦ TauCeti.W1p.gradient u x) (ENNReal.ofReal (2 : ℝ))
        (volume.restrict Ω) := by simpa using Lp.memLp (TauCeti.W1p.gradient u)
    have hv : MemLp (fun x ↦ TauCeti.W1p.gradient v x) (ENNReal.ofReal (2 : ℝ))
        (volume.restrict Ω) := by simpa using Lp.memLp (TauCeti.W1p.gradient v)
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hu hv
    have hnormu : (∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) =
        ‖TauCeti.W1p.gradient u‖ := by
      have hsq := Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient u)
      simp only [Real.rpow_two, hsq, one_div]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hnormv : (∫ x in Ω, ‖TauCeti.W1p.gradient v x‖ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) =
        ‖TauCeti.W1p.gradient v‖ := by
      have hsq := Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient v)
      simp only [Real.rpow_two, hsq, one_div]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rwa [hnormu, hnormv] at hcs
  have hDom : ∀ᵐ x ∂(volume.restrict Ω),
      |(1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value v x) +
        l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
          alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)| ≤
        C1 * |TauCeti.W1p.value u x * TauCeti.W1p.value v x| +
          C2 * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by
    filter_upwards [hH0, hHle] with x hx0 hxle
    have hw : |1 + 2 * (1 - kappa) * H x| ≤ C1 := by
      calc |1 + 2 * (1 - kappa) * H x|
          ≤ |1| + |2 * (1 - kappa) * H x| := abs_add_le _ _
        _ = 1 + 2 * |1 - kappa| * H x := by
            rw [abs_one, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg hx0]
        _ ≤ C1 := by
            have h1 : H x ≤ max Hmax 0 := hxle.trans (le_max_left Hmax 0)
            dsimp only [C1]; nlinarith [abs_nonneg (1 - kappa)]
    have hg1 : |⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ| ≤
        ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖ :=
      abs_real_inner_le_norm _ _
    have hg2 : |⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ| ≤
        ‖L‖ * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by
      calc |⟪TauCeti.W1p.gradient u x, L (TauCeti.W1p.gradient v x)⟫_ℝ|
          ≤ ‖TauCeti.W1p.gradient u x‖ * ‖L (TauCeti.W1p.gradient v x)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖TauCeti.W1p.gradient u x‖ * (‖L‖ * ‖TauCeti.W1p.gradient v x‖) :=
            mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
        _ = ‖L‖ * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by ring
    have hg : |l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
        alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)| ≤
        C2 * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg l)]
      have htri : |⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
          alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ| ≤
          (1 + |alpha| * ‖L‖) * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by
        calc |⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
              alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ|
            ≤ |⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ| +
              |alpha| * |⟪TauCeti.W1p.gradient u x,
                M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖ +
              |alpha| * (‖L‖ * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖)) :=
              add_le_add hg1 (mul_le_mul_of_nonneg_left hg2 (abs_nonneg alpha))
          _ = (1 + |alpha| * ‖L‖) * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by
              ring
      calc l ^ 2 * |⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
            alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ|
          ≤ l ^ 2 * ((1 + |alpha| * ‖L‖) *
              (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖)) :=
            mul_le_mul_of_nonneg_left htri (sq_nonneg l)
        _ = C2 * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by
            dsimp only [C2]; ring
    calc |(1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value v x) +
          l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
            alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)|
        ≤ |(1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value v x)| +
          |l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
            alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)| :=
          abs_add_le _ _
      _ ≤ C1 * |TauCeti.W1p.value u x * TauCeti.W1p.value v x| +
          C2 * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖) := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) hg
  have hDom1 : Integrable (fun x ↦ C1 * |TauCeti.W1p.value u x * TauCeti.W1p.value v x|)
      (volume.restrict Ω) :=
    ((Lp.memLp (TauCeti.W1p.value u)).integrable_mul
      (Lp.memLp (TauCeti.W1p.value v))).abs.const_mul C1
  have hDom2 : Integrable (fun x ↦ C2 * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖))
      (volume.restrict Ω) :=
    ((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient v)).norm).const_mul C2
  have hDomInt : Integrable (fun x ↦ C1 * |TauCeti.W1p.value u x * TauCeti.W1p.value v x| +
      C2 * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖)) (volume.restrict Ω) :=
    hDom1.add hDom2
  have hNormB : |phaseFieldBilinFun l alpha kappa M H u v| ≤
      ∫ x in Ω, |(1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value v x) +
        l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
          alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)|
        ∂volume := by
    rw [phaseFieldBilinFun]
    simp_rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  calc |phaseFieldBilinFun l alpha kappa M H u v|
      ≤ ∫ x in Ω, |(1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value v x) +
          l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
            alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)|
          ∂volume := hNormB
    _ ≤ ∫ x in Ω, (C1 * |TauCeti.W1p.value u x * TauCeti.W1p.value v x| +
          C2 * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖)) ∂volume :=
        integral_mono_ae (hInt1.add hInt2).abs hDomInt hDom
    _ = C1 * (∫ x in Ω, |TauCeti.W1p.value u x * TauCeti.W1p.value v x| ∂volume) +
          C2 * (∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.gradient v x‖ ∂volume) := by
        rw [integral_add hDom1 hDom2, integral_const_mul, integral_const_mul]
    _ ≤ C1 * (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value v‖) +
          C2 * (‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient v‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hval_le (by positivity))
          (mul_le_mul_of_nonneg_left hgrad_le (by positivity))
    _ ≤ C1 * (‖u‖ * ‖v‖) + C2 * (‖u‖ * ‖v‖) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (TauCeti.W1p.norm_value_le u) (TauCeti.W1p.norm_value_le v)
              (norm_nonneg _) (norm_nonneg _)) (by positivity))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (TauCeti.W1p.norm_gradient_le u) (TauCeti.W1p.norm_gradient_le v)
              (norm_nonneg _) (norm_nonneg _)) (by positivity))
    _ = (C1 + C2) * ‖u‖ * ‖v‖ := by ring

private lemma integrable_phaseFieldBilinFun {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u v : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ (1 + 2 * (1 - kappa) * H x) *
      (TauCeti.W1p.value u x * TauCeti.W1p.value v x) +
      l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
        alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ))
      (volume.restrict Ω) :=
  (integrable_weight_mul_value hHm hH0 hHle kappa u v).add (integrable_grad_aniso l alpha M u v)

private lemma phaseFieldBilinFun_add_right {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u v₁ v₂ : TauCeti.W1p volume Ω 2) :
    phaseFieldBilinFun l alpha kappa M H u (v₁ + v₂) =
      phaseFieldBilinFun l alpha kappa M H u v₁ +
        phaseFieldBilinFun l alpha kappa M H u v₂ := by
  unfold phaseFieldBilinFun
  rw [← integral_add (integrable_phaseFieldBilinFun hHm hH0 hHle u v₁)
    (integrable_phaseFieldBilinFun hHm hH0 hHle u v₂)]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_add_ae v₁ v₂, gradient_add_ae v₁ v₂] with x hv hg
  simp only [Pi.add_apply] at hv hg
  rw [hv, hg, map_add, inner_add_right, inner_add_right]
  ring

private lemma phaseFieldBilinFun_smul_right {l alpha kappa : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    phaseFieldBilinFun l alpha kappa M H u (c • v) =
      c * phaseFieldBilinFun l alpha kappa M H u v := by
  unfold phaseFieldBilinFun
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_smul_ae c v, gradient_smul_ae c v] with x hv hg
  simp only [Pi.smul_apply, smul_eq_mul] at hv
  simp only [Pi.smul_apply] at hg
  rw [hv, hg, map_smul, inner_smul_right, inner_smul_right]
  ring

private lemma phaseFieldBilinFun_add_left {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u₁ u₂ v : TauCeti.W1p volume Ω 2) :
    phaseFieldBilinFun l alpha kappa M H (u₁ + u₂) v =
      phaseFieldBilinFun l alpha kappa M H u₁ v +
        phaseFieldBilinFun l alpha kappa M H u₂ v := by
  unfold phaseFieldBilinFun
  rw [← integral_add (integrable_phaseFieldBilinFun hHm hH0 hHle u₁ v)
    (integrable_phaseFieldBilinFun hHm hH0 hHle u₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_add_ae u₁ u₂, gradient_add_ae u₁ u₂] with x hu hg
  simp only [Pi.add_apply] at hu hg
  rw [hu, hg, inner_add_left, inner_add_left]
  ring

private lemma phaseFieldBilinFun_smul_left {l alpha kappa : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    phaseFieldBilinFun l alpha kappa M H (c • u) v =
      c * phaseFieldBilinFun l alpha kappa M H u v := by
  unfold phaseFieldBilinFun
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_smul_ae c u, gradient_smul_ae c u] with x hu hg
  simp only [Pi.smul_apply, smul_eq_mul] at hu
  simp only [Pi.smul_apply] at hg
  rw [hu, hg, real_inner_smul_left, real_inner_smul_left]
  ring

/-- The anisotropic phase-field bilinear form as a bounded continuous bilinear map
`H¹(Ω) →L[ℝ] H¹(Ω) →L[ℝ] ℝ`. -/
def phaseFieldBilin {l alpha kappa Hmax : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  let hBnd := abs_phaseFieldBilinFun_le (l := l) (alpha := alpha) (kappa := kappa) (M := M)
    hHm hH0 hHle
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ phaseFieldBilinFun l alpha kappa M H u v
          map_add' := phaseFieldBilinFun_add_right hHm hH0 hHle u
          map_smul' := fun c v ↦ by
            simpa only [RingHom.id_apply, smul_eq_mul] using
              phaseFieldBilinFun_smul_right (l := l) (alpha := alpha) (kappa := kappa)
                (M := M) (H := H) c u v }
      map_add' := fun u₁ u₂ ↦ by
        ext v; exact phaseFieldBilinFun_add_left hHm hH0 hHle u₁ u₂ v
      map_smul' := fun c u ↦ by
        ext v
        simpa only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          smul_eq_mul] using
          phaseFieldBilinFun_smul_left (l := l) (alpha := alpha) (kappa := kappa)
            (M := M) (H := H) c u v }
    hBnd.choose (fun u v ↦ by
      simpa only [Real.norm_eq_abs, LinearMap.coe_mk, AddHom.coe_mk] using hBnd.choose_spec.2 u v)

@[simp]
theorem phaseFieldBilin_apply {l alpha kappa Hmax : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u v : TauCeti.W1p volume Ω 2) :
    phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u v =
      phaseFieldBilinFun l alpha kappa M H u v := by rfl

/-- Coercivity of the anisotropic phase-field bilinear form on `H¹(Ω)` with explicit coercivity
constant `min 1 l² > 0` whenever `l > 0`, `α ≥ 0`, `κ ≤ 1`, `M ⪰ 0`, and `0 ≤ H ≤ H_max`. -/
theorem isCoercive_phaseFieldBilin {l alpha kappa Hmax : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax) :
    IsCoercive (phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M)
      hHm hH0 hHle) := by
  refine ⟨min 1 (l ^ 2), lt_min one_pos (sq_pos_of_pos hl), fun u ↦ ?_⟩
  rw [phaseFieldBilin_apply, phaseFieldBilinFun]
  have hInt1 := integrable_weight_mul_value hHm hH0 hHle kappa u u
  have hInt2 := integrable_grad_aniso l alpha M u u
  have hLowerInt : Integrable
      (fun x ↦ (TauCeti.W1p.value u x) ^ 2 + l ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2)
      (volume.restrict Ω) :=
    ((Lp.memLp (TauCeti.W1p.value u)).integrable_sq).add
      (((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq).const_mul (l ^ 2))
  have hAe : ∀ᵐ x ∂(volume.restrict Ω),
      (TauCeti.W1p.value u x) ^ 2 + l ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
        (1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value u x) +
          l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient u x⟫_ℝ +
            alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient u x)⟫_ℝ) := by
    filter_upwards [hH0] with x hx0
    have hval : (TauCeti.W1p.value u x) ^ 2 ≤
        (1 + 2 * (1 - kappa) * H x) * (TauCeti.W1p.value u x * TauCeti.W1p.value u x) := by
      have h1 : 1 ≤ 1 + 2 * (1 - kappa) * H x := by nlinarith
      rw [← sq]
      nlinarith [sq_nonneg (TauCeti.W1p.value u x)]
    have hgrad : l ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
        l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient u x⟫_ℝ +
          alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient u x)⟫_ℝ) := by
      have hMnn : 0 ≤ ⟪TauCeti.W1p.gradient u x,
          M.toEuclideanLin (TauCeti.W1p.gradient u x)⟫_ℝ := by
        have hdot :=
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (TauCeti.W1p.gradient u x).ofLp
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial,
          dotProduct_comm] using hdot
      rw [real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg halpha hMnn)) (sq_nonneg l)
    exact add_le_add hval hgrad
  have hIntLe := integral_mono_ae hLowerInt (hInt1.add hInt2) hAe
  rw [integral_add ((Lp.memLp (TauCeti.W1p.value u)).integrable_sq)
      (((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq).const_mul (l ^ 2)),
    integral_const_mul, TauCeti.W1p.integral_value_sq_eq_norm_value_sq u,
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u] at hIntLe
  have hNormSq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hMin : min 1 (l ^ 2) * ‖u‖ * ‖u‖ ≤
      ‖TauCeti.W1p.value u‖ ^ 2 + l ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [mul_assoc, ← sq, hNormSq, mul_add]
    exact add_le_add
      (by have := min_le_left 1 (l ^ 2); nlinarith [sq_nonneg ‖TauCeti.W1p.value u‖])
      (by have := min_le_right 1 (l ^ 2); nlinarith [sq_nonneg ‖TauCeti.W1p.gradient u‖])
  exact hMin.trans hIntLe

/-- Continuous right-hand side functional `ℓ_pf(v) = ∫_Ω v dx` on `H¹(Ω)` for finite-measure `Ω`. -/
def phaseFieldRhs (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    TauCeti.W1p volume Ω 2 →L[ℝ] ℝ := by
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) := ⟨hΩ⟩
  let c1 : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const 1
  exact (innerSL ℝ (TauCeti.W1p.value c1)).comp TauCeti.W1p.valueL

/-- Integral evaluation of `phaseFieldRhs`: `ℓ_pf(v) = ∫_Ω v dx`. -/
theorem phaseFieldRhs_apply (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : TauCeti.W1p volume Ω 2) :
    phaseFieldRhs hΩ v = ∫ x in Ω, TauCeti.W1p.value v x ∂volume := by
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) := ⟨hΩ⟩
  rw [phaseFieldRhs]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.W1p.valueL_apply]
  rw [TauCeti.W1p.inner_value_eq_setIntegral]
  rw [TauCeti.W1p.value_const]
  refine integral_congr_ae ?_
  filter_upwards
    [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)]
    with x hx
  rw [hx, Function.const_apply, one_mul]

/-- Quadratic anisotropic phase-field energy functional
`J_pf(u) = (1 / 2) a_pf(u, u) - ∫_Ω u dx` on `H¹(Ω)` (equal up to the constant `(1 / 2) |Ω|` to
`∫_Ω ((1 - κ) H u² + (1 / 2)(1 - u)² + (l² / 2) ⟨∇u, (I + α M) ∇u⟩) dx`). -/
def phaseFieldEnergy {l alpha kappa Hmax : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u : TauCeti.W1p volume Ω 2) : ℝ :=
  (1 / 2) * phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u u -
    phaseFieldRhs hΩ u

/-- **Lax–Milgram well-posedness of the weak anisotropic phase-field PDE on `H¹(Ω)`**:
for `l > 0`, `α ≥ 0`, `κ ≤ 1`, `M ⪰ 0`, bounded measurable `0 ≤ H ≤ H_max`, and finite-measure `Ω`,
there exists a unique `d ∈ H¹(Ω)` solving `a_pf(d, δd) = ∫_Ω δd dx` for all `δd ∈ H¹(Ω)`. -/
theorem existsUnique_phaseField_solution {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax) :
    ∃! u : TauCeti.W1p volume Ω 2, ∀ v : TauCeti.W1p volume Ω 2,
      phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u v =
        phaseFieldRhs hΩ v := by
  let B := phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle
  have hCoerc : IsCoercive B := isCoercive_phaseFieldBilin hl halpha hkappa hM hHm hH0 hHle
  let f : TauCeti.W1p volume Ω 2 := (InnerProductSpace.toDual ℝ _).symm (phaseFieldRhs hΩ)
  let u₀ : TauCeti.W1p volume Ω 2 := hCoerc.continuousLinearEquivOfBilin.symm f
  refine ⟨u₀, fun v ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 := hCoerc.continuousLinearEquivOfBilin_apply u₀ v
    simp only [u₀, ContinuousLinearEquiv.apply_symm_apply, f,
      InnerProductSpace.toDual_symm_apply] at h1
    exact h1.symm
  · have hEq : hCoerc.continuousLinearEquivOfBilin u = f := by
      apply ext_inner_right ℝ
      intro v
      rw [hCoerc.continuousLinearEquivOfBilin_apply u v, hu v,
        InnerProductSpace.toDual_symm_apply]
    simpa [u₀] using congrArg hCoerc.continuousLinearEquivOfBilin.symm hEq

private lemma phaseFieldEnergy_add (l alpha kappa : ℝ) {Hmax : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hM : M.IsSymm)
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u v : TauCeti.W1p volume Ω 2) :
    phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M) hΩ hHm hH0 hHle (u + v) -
      phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M) hΩ hHm hH0 hHle u =
      (phaseFieldBilinFun l alpha kappa M H u v - phaseFieldRhs hΩ v) +
        (1 / 2) * phaseFieldBilinFun l alpha kappa M H v v := by
  simp only [phaseFieldEnergy, phaseFieldBilin_apply]
  rw [phaseFieldBilinFun_add_left hHm hH0 hHle, phaseFieldBilinFun_add_right hHm hH0 hHle,
    phaseFieldBilinFun_add_right hHm hH0 hHle, phaseFieldBilinFun_symm hM H v u,
    map_add (phaseFieldRhs hΩ) u v]
  ring

private lemma phaseFieldEnergy_add_smul (l alpha kappa : ℝ) {Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ} (hM : M.IsSymm)
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u v : TauCeti.W1p volume Ω 2) (s : ℝ) :
    phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M) hΩ hHm hH0 hHle
        (u + s • v) -
      phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M) hΩ hHm hH0 hHle u =
      s * (phaseFieldBilinFun l alpha kappa M H u v - phaseFieldRhs hΩ v) +
        (1 / 2) * s ^ 2 * phaseFieldBilinFun l alpha kappa M H v v := by
  have h1 : phaseFieldBilinFun l alpha kappa M H u (s • v) - phaseFieldRhs hΩ (s • v) =
      s * (phaseFieldBilinFun l alpha kappa M H u v - phaseFieldRhs hΩ v) := by
    rw [phaseFieldBilinFun_smul_right, map_smul, smul_eq_mul]; ring
  have h2 : phaseFieldBilinFun l alpha kappa M H (s • v) (s • v) =
      s ^ 2 * phaseFieldBilinFun l alpha kappa M H v v := by
    rw [phaseFieldBilinFun_smul_left, phaseFieldBilinFun_smul_right]; ring
  exact (phaseFieldEnergy_add l alpha kappa hM hΩ hHm hH0 hHle u (s • v)).trans
    (by rw [h1, h2]; ring)

private lemma real_quad_nonneg_contradiction {a b : ℝ} (hb : 0 ≤ b)
    (hmin : ∀ s : ℝ, 0 ≤ s * a + (1 / 2) * s ^ 2 * b) : a = 0 := by
  by_contra ha
  rcases eq_or_ne b 0 with rfl | hbne
  · have h := hmin (-a)
    nlinarith [sq_pos_of_ne_zero ha]
  · have hbpos : 0 < b := lt_of_le_of_ne hb hbne.symm
    have h := hmin (-(a / b))
    have hneg : -(a / b) * a + (1 / 2) * (-(a / b)) ^ 2 * b = -(a ^ 2 / (2 * b)) := by
      field_simp [hbpos.ne']; ring
    have hpos : 0 < a ^ 2 / (2 * b) := div_pos (sq_pos_of_ne_zero ha) (by linarith)
    linarith

/-- **Variational equivalence (Formulation 2.2 ↔ Formulation 2.5)**: for symmetric positive
semidefinite `M`, `u ∈ H¹(Ω)` solves the weak anisotropic phase-field Euler–Lagrange equation if
and only if `u` minimizes `phaseFieldEnergy` globally over `H¹(Ω)`. -/
theorem phaseField_solution_iff_isMin {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u : TauCeti.W1p volume Ω 2) :
    (∀ v : TauCeti.W1p volume Ω 2,
        phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u v =
          phaseFieldRhs hΩ v) ↔
      (∀ w : TauCeti.W1p volume Ω 2,
        phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M) hΩ hHm hH0 hHle u ≤
          phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M)
            hΩ hHm hH0 hHle w) := by
  have hSymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  have hCoerc : IsCoercive
      (phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle) :=
    isCoercive_phaseFieldBilin hl halpha hkappa hM hHm hH0 hHle
  have hBnn : ∀ v : TauCeti.W1p volume Ω 2, 0 ≤ phaseFieldBilinFun l alpha kappa M H v v := by
    intro v
    obtain ⟨c, hc, hcv⟩ := hCoerc
    have hv : 0 ≤ c * ‖v‖ * ‖v‖ := by positivity
    rw [← phaseFieldBilin_apply hHm hH0 hHle]
    exact hv.trans (hcv v)
  constructor
  · intro hSol w
    have hwu : u + (w - u) = w := by abel
    have hdiff := phaseFieldEnergy_add l alpha kappa hSymm hΩ hHm hH0 hHle u (w - u)
    have hEq : phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M)
          hΩ hHm hH0 hHle w -
        phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M)
          hΩ hHm hH0 hHle u =
        (phaseFieldBilinFun l alpha kappa M H u (w - u) - phaseFieldRhs hΩ (w - u)) +
          (1 / 2) * phaseFieldBilinFun l alpha kappa M H (w - u) (w - u) :=
      (congrArg (fun z ↦ phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M)
        hΩ hHm hH0 hHle z - phaseFieldEnergy (l := l) (alpha := alpha) (kappa := kappa) (M := M)
        hΩ hHm hH0 hHle u) hwu.symm).trans hdiff
    have hSol' : phaseFieldBilinFun l alpha kappa M H u (w - u) = phaseFieldRhs hΩ (w - u) := by
      rw [← phaseFieldBilin_apply hHm hH0 hHle]
      exact hSol (w - u)
    rw [hSol', sub_self, zero_add] at hEq
    exact sub_nonneg.mp (hEq.symm ▸ mul_nonneg (by norm_num) (hBnn (w - u)))
  · intro hMin v
    have hq : ∀ s : ℝ, 0 ≤ s * (phaseFieldBilinFun l alpha kappa M H u v - phaseFieldRhs hΩ v) +
        (1 / 2) * s ^ 2 * phaseFieldBilinFun l alpha kappa M H v v := fun s ↦
      (sub_nonneg.mpr (hMin (u + s • v))).trans_eq
        (phaseFieldEnergy_add_smul l alpha kappa hSymm hΩ hHm hH0 hHle u v s)
    rw [phaseFieldBilin_apply]
    exact sub_eq_zero.mp (real_quad_nonneg_contradiction (hBnn v) hq)

/-- **Weak maximum principle — lower bound `0 ≤ d` a.e. (Remark 2.1)**:
every weak solution `u ∈ H¹(Ω)` of the anisotropic phase-field PDE satisfies `0 ≤ u` almost
everywhere on `Ω`. Consequently, `u_+ = u` a.e. -/
theorem phaseField_solution_nonneg_ae {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    {u : TauCeti.W1p volume Ω 2}
    (hSol : ∀ v : TauCeti.W1p volume Ω 2,
      phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u v =
        phaseFieldRhs hΩ v) :
    ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value u x := by
  let B := phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle
  have hCoerc : IsCoercive B := isCoercive_phaseFieldBilin hl halpha hkappa hM hHm hH0 hHle
  have h2ne : (2 : ENNReal) ≠ ∞ := by norm_num
  let w : TauCeti.W1p volume Ω 2 := TauCeti.W1p.posPartAbove h2ne le_rfl (-u)
  -- `w = (-u)⁺`: value is `max (-u) 0 ≥ 0`, gradient is `1_{-u > 0} (-∇u)`.
  have hBw_nonpos : B w w ≤ 0 := by
    have hEq : B u w = phaseFieldRhs hΩ w := hSol w
    have hRhs_nn : 0 ≤ phaseFieldRhs hΩ w := by
      rw [phaseFieldRhs_apply]
      refine integral_nonneg_of_ae ?_
      filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (-u)] with x hx
      rw [hx]; exact le_max_right _ _
    have hB_eq : B w w = -(B u w) := by
      rw [← neg_eq_iff_eq_neg]
      change -(phaseFieldBilinFun l alpha kappa M H w w) = phaseFieldBilinFun l alpha kappa M H u w
      unfold phaseFieldBilinFun
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (-u),
        TauCeti.W1p.gradient_posPartAbove_ae h2ne le_rfl (-u),
        TauCeti.W1p.value_neg_ae u, gradient_neg_ae u] with x hvw hgw hnu hgnu
      simp only [Pi.neg_apply, sub_zero] at hvw hgw hnu hgnu
      rw [hvw, hgw, hnu]
      by_cases hneg : 0 < -TauCeti.W1p.value u x
      · have hmax : max (-TauCeti.W1p.value u x) 0 = -TauCeti.W1p.value u x := max_eq_left hneg.le
        have hind : Set.indicator {y | 0 < TauCeti.W1p.value (-u) y}
            (⇑(TauCeti.W1p.gradient (-u))) x = -TauCeti.W1p.gradient u x := by
          rw [Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hnu]; exact hneg), hgnu]
        rw [hmax, hind, map_neg, inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right,
          neg_neg, neg_neg]
        ring
      · have hle : -TauCeti.W1p.value u x ≤ 0 := le_of_not_gt hneg
        have hmax : max (-TauCeti.W1p.value u x) 0 = 0 := max_eq_right hle
        have hind : Set.indicator {y | 0 < TauCeti.W1p.value (-u) y}
            (⇑(TauCeti.W1p.gradient (-u))) x = 0 :=
          Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hnu]; exact hneg) _
        rw [hmax, hind, map_zero, inner_zero_right, inner_zero_right]
        ring
    linarith
  obtain ⟨c, hc, hcv⟩ := hCoerc
  have hw0 : w = 0 := by
    have hnorm0 : ‖w‖ = 0 := by
      have hsq : c * (‖w‖ * ‖w‖) ≤ 0 := by rw [← mul_assoc]; exact (hcv w).trans hBw_nonpos
      have hww : ‖w‖ * ‖w‖ ≤ 0 := nonpos_of_mul_nonpos_right hsq hc
      exact mul_self_eq_zero.mp (le_antisymm hww (mul_self_nonneg _))
    exact norm_eq_zero.mp hnorm0
  have hval0 : TauCeti.W1p.value w = 0 := by rw [← TauCeti.W1p.valueL_apply, hw0, map_zero]
  filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (-u),
    TauCeti.W1p.value_neg_ae u,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hvw hnu hz
  rw [hval0] at hvw
  simp only [Pi.neg_apply] at hnu
  have hmax0 : max (-TauCeti.W1p.value u x - 0) 0 = 0 := by
    rw [← hnu]; exact hvw.symm.trans hz
  have hle0 : -TauCeti.W1p.value u x ≤ 0 := by
    have := le_max_left (-TauCeti.W1p.value u x - 0) 0
    linarith
  linarith

/-- **Weak maximum principle — upper bound `d ≤ 1` a.e. (Remark 2.1)**:
every weak solution `u ∈ H¹(Ω)` of the anisotropic phase-field PDE satisfies `u ≤ 1` almost
everywhere on `Ω`. -/
theorem phaseField_solution_le_one_ae {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    {u : TauCeti.W1p volume Ω 2}
    (hSol : ∀ v : TauCeti.W1p volume Ω 2,
      phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u v =
        phaseFieldRhs hΩ v) :
    ∀ᵐ x ∂(volume.restrict Ω), TauCeti.W1p.value u x ≤ 1 := by
  let B := phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle
  have hCoerc : IsCoercive B := isCoercive_phaseFieldBilin hl halpha hkappa hM hHm hH0 hHle
  have h2ne : (2 : ENNReal) ≠ ∞ := by norm_num
  let w : TauCeti.W1p volume Ω 2 := TauCeti.W1p.posPartAbove h2ne zero_le_one u
  -- `w = (u - 1)⁺`: test `a_pf(u, w) = ∫ w` and note `a_pf(w, w) ≤ a_pf(u, w) - ∫ w = 0`.
  have hBw_le : B w w ≤ 0 := by
    have hEq : B u w = phaseFieldRhs hΩ w := hSol w
    have hInt1 := integrable_phaseFieldBilinFun (l := l) (alpha := alpha) (kappa := kappa)
      (M := M) hHm hH0 hHle w w
    have hInt2 := integrable_phaseFieldBilinFun (l := l) (alpha := alpha) (kappa := kappa)
      (M := M) hHm hH0 hHle u w
    have hRhsInt : Integrable (fun x ↦ TauCeti.W1p.value w x) (volume.restrict Ω) := by
      have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) := ⟨hΩ⟩
      have h1 : Integrable (fun x ↦ (1 : ℝ) * TauCeti.W1p.value w x) (volume.restrict Ω) := by
        have hmem1 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict Ω) :=
          memLp_const 1
        exact hmem1.integrable_mul (Lp.memLp (TauCeti.W1p.value w))
      simpa using h1
    have hDiff : B w w ≤ B u w - phaseFieldRhs hΩ w := by
      rw [phaseFieldBilin_apply, phaseFieldBilin_apply, phaseFieldRhs_apply]
      unfold phaseFieldBilinFun
      rw [← integral_sub hInt2 hRhsInt]
      refine integral_mono_ae hInt1 (hInt2.sub hRhsInt) ?_
      filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne zero_le_one u,
        TauCeti.W1p.gradient_posPartAbove_ae h2ne zero_le_one u, hH0] with x hvw hgw hxH
      rw [hvw, hgw]
      by_cases hgt : 1 < TauCeti.W1p.value u x
      · have hmax : max (TauCeti.W1p.value u x - 1) 0 = TauCeti.W1p.value u x - 1 :=
          max_eq_left (sub_nonneg.mpr hgt.le)
        have hind : Set.indicator {y | 1 < TauCeti.W1p.value u y}
            (⇑(TauCeti.W1p.gradient u)) x = TauCeti.W1p.gradient u x :=
          Set.indicator_of_mem hgt _
        rw [hmax, hind]
        have hHw : 0 ≤ 2 * (1 - kappa) * H x * (TauCeti.W1p.value u x - 1) :=
          mul_nonneg (mul_nonneg (by linarith) hxH) (sub_nonneg.mpr hgt.le)
        linarith
      · have hle : TauCeti.W1p.value u x - 1 ≤ 0 := sub_nonpos.mpr (le_of_not_gt hgt)
        have hmax : max (TauCeti.W1p.value u x - 1) 0 = 0 := max_eq_right hle
        have hind : Set.indicator {y | 1 < TauCeti.W1p.value u y}
            (⇑(TauCeti.W1p.gradient u)) x = 0 :=
          Set.indicator_of_notMem hgt _
        rw [hmax, hind, map_zero, inner_zero_right, inner_zero_right]
        simp
    linarith
  obtain ⟨c, hc, hcv⟩ := hCoerc
  have hw0 : w = 0 := by
    have hnorm0 : ‖w‖ = 0 := by
      have hsq : c * (‖w‖ * ‖w‖) ≤ 0 := by rw [← mul_assoc]; exact (hcv w).trans hBw_le
      have hww : ‖w‖ * ‖w‖ ≤ 0 := nonpos_of_mul_nonpos_right hsq hc
      exact mul_self_eq_zero.mp (le_antisymm hww (mul_self_nonneg _))
    exact norm_eq_zero.mp hnorm0
  have hval0 : TauCeti.W1p.value w = 0 := by rw [← TauCeti.W1p.valueL_apply, hw0, map_zero]
  filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne zero_le_one u,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hvw hz
  rw [hval0] at hvw
  have hmax0 : max (TauCeti.W1p.value u x - 1) 0 = 0 := hvw.symm.trans hz
  have hle0 : TauCeti.W1p.value u x - 1 ≤ 0 := by
    have := le_max_left (TauCeti.W1p.value u x - 1) 0
    linarith
  linarith

/-- **Comparison principle & crack irreversibility (`d₂ ≤ d₁` a.e. whenever `H₁ ≤ H₂` a.e.)**:
if `u₁, u₂ ∈ H¹(Ω)` solve the anisotropic phase-field PDE for bounded nonnegative history fields
`H₁ ≤ H₂` a.e., then `u₂ ≤ u₁` almost everywhere on `Ω`. Thus a non-decreasing history field
`H(t_n) ≥ H(t_{n-1})` rigorously guarantees `d^n ≤ d^{n-1}` a.e. -/
theorem phaseField_solution_comparison_ae {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H₁ H₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hH1m : AEStronglyMeasurable H₁ (volume.restrict Ω))
    (hH10 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H₁ x)
    (hH1le : ∀ᵐ x ∂(volume.restrict Ω), H₁ x ≤ Hmax)
    (hH2m : AEStronglyMeasurable H₂ (volume.restrict Ω))
    (hH20 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H₂ x)
    (hH2le : ∀ᵐ x ∂(volume.restrict Ω), H₂ x ≤ Hmax)
    (hHmono : ∀ᵐ x ∂(volume.restrict Ω), H₁ x ≤ H₂ x)
    {u₁ u₂ : TauCeti.W1p volume Ω 2}
    (hSol₁ : ∀ v : TauCeti.W1p volume Ω 2,
      phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hH1m hH10 hH1le u₁ v =
        phaseFieldRhs hΩ v)
    (hSol₂ : ∀ v : TauCeti.W1p volume Ω 2,
      phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hH2m hH20 hH2le u₂ v =
        phaseFieldRhs hΩ v) :
    ∀ᵐ x ∂(volume.restrict Ω), TauCeti.W1p.value u₂ x ≤ TauCeti.W1p.value u₁ x := by
  have hCoerc₁ : IsCoercive
      (phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hH1m hH10 hH1le) :=
    isCoercive_phaseFieldBilin hl halpha hkappa hM hH1m hH10 hH1le
  have hu2_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value u₂ x :=
    phaseField_solution_nonneg_ae hΩ hl halpha hkappa hM hH2m hH20 hH2le hSol₂
  have h2ne : (2 : ENNReal) ≠ ∞ := by norm_num
  let w : TauCeti.W1p volume Ω 2 := TauCeti.W1p.posPartAbove h2ne le_rfl (u₂ - u₁)
  -- Subtract weak forms: `B₂(u₂, w) - B₁(u₁, w) = 0`, and `B₁(w, w) ≤ B₂(u₂, w) - B₁(u₁, w)`.
  have hBw_le : phaseFieldBilinFun l alpha kappa M H₁ w w ≤ 0 := by
    have hDiff0 : phaseFieldBilinFun l alpha kappa M H₂ u₂ w -
        phaseFieldBilinFun l alpha kappa M H₁ u₁ w = 0 := by
      rw [← phaseFieldBilin_apply hH2m hH20 hH2le, ← phaseFieldBilin_apply hH1m hH10 hH1le,
        hSol₂ w, hSol₁ w, sub_self]
    have hIntW := integrable_phaseFieldBilinFun (l := l) (alpha := alpha) (kappa := kappa)
      (M := M) hH1m hH10 hH1le w w
    have hInt2 := integrable_phaseFieldBilinFun (l := l) (alpha := alpha) (kappa := kappa)
      (M := M) hH2m hH20 hH2le u₂ w
    have hInt1 := integrable_phaseFieldBilinFun (l := l) (alpha := alpha) (kappa := kappa)
      (M := M) hH1m hH10 hH1le u₁ w
    have hLe : phaseFieldBilinFun l alpha kappa M H₁ w w ≤
        phaseFieldBilinFun l alpha kappa M H₂ u₂ w -
          phaseFieldBilinFun l alpha kappa M H₁ u₁ w := by
      unfold phaseFieldBilinFun
      rw [← integral_sub hInt2 hInt1]
      refine integral_mono_ae hIntW (hInt2.sub hInt1) ?_
      filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (u₂ - u₁),
        TauCeti.W1p.gradient_posPartAbove_ae h2ne le_rfl (u₂ - u₁),
        TauCeti.W1p.value_sub_ae u₂ u₁, gradient_sub_ae u₂ u₁,
        hHmono, hu2_nn] with x hvw hgw hsubv hsubg hH12 hu2x
      simp only [Pi.sub_apply, sub_zero] at hvw hgw hsubv hsubg
      change (1 + 2 * (1 - kappa) * H₁ x) * (TauCeti.W1p.value w x * TauCeti.W1p.value w x) +
          l ^ 2 * (⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫_ℝ +
            alpha * ⟪TauCeti.W1p.gradient w x,
              M.toEuclideanLin (TauCeti.W1p.gradient w x)⟫_ℝ) ≤
          ((1 + 2 * (1 - kappa) * H₂ x) * (TauCeti.W1p.value u₂ x * TauCeti.W1p.value w x) +
            l ^ 2 * (⟪TauCeti.W1p.gradient u₂ x, TauCeti.W1p.gradient w x⟫_ℝ +
              alpha * ⟪TauCeti.W1p.gradient u₂ x,
                M.toEuclideanLin (TauCeti.W1p.gradient w x)⟫_ℝ)) -
          ((1 + 2 * (1 - kappa) * H₁ x) * (TauCeti.W1p.value u₁ x * TauCeti.W1p.value w x) +
            l ^ 2 * (⟪TauCeti.W1p.gradient u₁ x, TauCeti.W1p.gradient w x⟫_ℝ +
              alpha * ⟪TauCeti.W1p.gradient u₁ x,
                M.toEuclideanLin (TauCeti.W1p.gradient w x)⟫_ℝ))
      by_cases hgt : 0 < TauCeti.W1p.value u₂ x - TauCeti.W1p.value u₁ x
      · have hwv : TauCeti.W1p.value w x = TauCeti.W1p.value u₂ x - TauCeti.W1p.value u₁ x := by
          rw [hvw, hsubv, max_eq_left hgt.le]
        have hwg : TauCeti.W1p.gradient w x =
            TauCeti.W1p.gradient u₂ x - TauCeti.W1p.gradient u₁ x := by
          rw [hgw, Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hsubv]; exact hgt), hsubg]
        rw [hwv, hwg, inner_sub_left, inner_sub_left]
        have hExtra : 0 ≤ 2 * (1 - kappa) * (H₂ x - H₁ x) * TauCeti.W1p.value u₂ x *
            (TauCeti.W1p.value u₂ x - TauCeti.W1p.value u₁ x) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hkappa))
            (sub_nonneg.mpr hH12)) hu2x) hgt.le
        linarith
      · have hle : TauCeti.W1p.value u₂ x - TauCeti.W1p.value u₁ x ≤ 0 := le_of_not_gt hgt
        have hwv : TauCeti.W1p.value w x = 0 := by rw [hvw, hsubv, max_eq_right hle]
        have hwg : TauCeti.W1p.gradient w x = 0 := by
          rw [hgw, Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hsubv]; exact hgt)]
        rw [hwv, hwg, map_zero, inner_zero_right, inner_zero_right]
        simp
    linarith
  obtain ⟨c, hc, hcv⟩ := hCoerc₁
  have hw0 : w = 0 := by
    have hnorm0 : ‖w‖ = 0 := by
      have hsq : c * (‖w‖ * ‖w‖) ≤ 0 := by
        rw [← mul_assoc]
        exact (hcv w).trans (by simpa only [phaseFieldBilin_apply] using hBw_le)
      have hww : ‖w‖ * ‖w‖ ≤ 0 := nonpos_of_mul_nonpos_right hsq hc
      exact mul_self_eq_zero.mp (le_antisymm hww (mul_self_nonneg _))
    exact norm_eq_zero.mp hnorm0
  have hval0 : TauCeti.W1p.value w = 0 := by rw [← TauCeti.W1p.valueL_apply, hw0, map_zero]
  filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (u₂ - u₁),
    TauCeti.W1p.value_sub_ae u₂ u₁,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hvw hsubv hz
  rw [hval0] at hvw
  simp only [Pi.sub_apply] at hsubv
  have hmax0 : max (TauCeti.W1p.value u₂ x - TauCeti.W1p.value u₁ x) 0 = 0 := by
    simp only [sub_zero] at hvw
    rw [← hsubv]
    exact hvw.symm.trans hz
  have hle0 : TauCeti.W1p.value u₂ x - TauCeti.W1p.value u₁ x ≤ 0 := by
    have := le_max_left (TauCeti.W1p.value u₂ x - TauCeti.W1p.value u₁ x) 0
    linarith
  linarith

/-- Combined existence, uniqueness, and physical maximum-principle bounds `0 ≤ d ≤ 1` a.e. for
the weak anisotropic phase-field PDE. -/
theorem existsUnique_phaseField_solution_bounds {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax) :
    ∃! u : TauCeti.W1p volume Ω 2,
      (∀ v : TauCeti.W1p volume Ω 2,
        phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u v =
          phaseFieldRhs hΩ v) ∧
      (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value u x) ∧
      (∀ᵐ x ∂(volume.restrict Ω), TauCeti.W1p.value u x ≤ 1) := by
  obtain ⟨u, huSol, huUniq⟩ := existsUnique_phaseField_solution hΩ hl halpha hkappa hM hHm hH0 hHle
  exact ⟨u, ⟨huSol,
    phaseField_solution_nonneg_ae hΩ hl halpha hkappa hM hHm hH0 hHle huSol,
    phaseField_solution_le_one_ae hΩ hl halpha hkappa hM hHm hH0 hHle huSol⟩,
    fun u' ⟨hSol', _, _⟩ ↦ huUniq u' hSol'⟩

/-- Nonlinear weak phase-field residual using `d_+ = ⟨d⟩_+` in the driving-force term
(Section 2.5, Formulation 2.5):
`E_d(u, d; δd) = 2 (1 - κ) ∫_Ω d_+ H δd dx + ∫_Ω ((d - 1) δd + l² ⟨∇d, (I + α M) ∇δd⟩) dx`. -/
def phaseFieldResidualPos (l alpha kappa : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (u v : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in Ω, ((2 * (1 - kappa) * H x * macaulayPos (TauCeti.W1p.value u x) +
    (TauCeti.W1p.value u x - 1)) * TauCeti.W1p.value v x +
    l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
      alpha * ⟪TauCeti.W1p.gradient u x, M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)) ∂volume

theorem phaseFieldResidualPos_def (l alpha kappa : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (u v : TauCeti.W1p volume Ω 2) :
    phaseFieldResidualPos l alpha kappa M H u v =
      ∫ x in Ω, ((2 * (1 - kappa) * H x * macaulayPos (TauCeti.W1p.value u x) +
        (TauCeti.W1p.value u x - 1)) * TauCeti.W1p.value v x +
        l ^ 2 * (⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
          alpha * ⟪TauCeti.W1p.gradient u x,
            M.toEuclideanLin (TauCeti.W1p.gradient v x)⟫_ℝ)) ∂volume := by rfl

/-- Nonnegativity of any weak solution of the nonlinear `d_+` phase-field residual: testing
against `w = (-u)⁺` annihilates `d_+ (-u)⁺ = 0` pointwise, so coercivity of the linear part
forces `0 ≤ u` a.e. -/
theorem phaseFieldResidualPos_nonneg_ae {l alpha kappa : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    {u : TauCeti.W1p volume Ω 2}
    (hSol : ∀ v : TauCeti.W1p volume Ω 2, phaseFieldResidualPos l alpha kappa M H u v = 0) :
    ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value u x := by
  let H₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
  have h0m : AEStronglyMeasurable H₀ (volume.restrict Ω) := aestronglyMeasurable_const
  have h00 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H₀ x := ae_of_all _ fun _ ↦ le_rfl
  have h0le : ∀ᵐ x ∂(volume.restrict Ω), H₀ x ≤ 0 := ae_of_all _ fun _ ↦ le_rfl
  have hCoerc := isCoercive_phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M)
    hl halpha hkappa hM h0m h00 h0le
  have h2ne : (2 : ENNReal) ≠ ∞ := by norm_num
  let w : TauCeti.W1p volume Ω 2 := TauCeti.W1p.posPartAbove h2ne le_rfl (-u)
  have hRhsInt : Integrable (fun x ↦ TauCeti.W1p.value w x) (volume.restrict Ω) := by
    have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) := ⟨hΩ⟩
    have hmem1 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict Ω) :=
      memLp_const 1
    have h1 : Integrable (fun x ↦ (1 : ℝ) * TauCeti.W1p.value w x) (volume.restrict Ω) :=
      hmem1.integrable_mul (Lp.memLp (TauCeti.W1p.value w))
    simpa only [one_mul] using h1
  have hInt0 := integrable_phaseFieldBilinFun (l := l) (alpha := alpha) (kappa := kappa)
    (M := M) h0m h00 h0le u w
  have hB0uw : phaseFieldBilinFun l alpha kappa M H₀ u w = phaseFieldRhs hΩ w := by
    have hRes := hSol w
    have hDiff : phaseFieldBilinFun l alpha kappa M H₀ u w - phaseFieldRhs hΩ w =
        phaseFieldResidualPos l alpha kappa M H u w := by
      rw [phaseFieldBilinFun, phaseFieldRhs_apply, ← integral_sub hInt0 hRhsInt,
        phaseFieldResidualPos]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (-u),
        TauCeti.W1p.value_neg_ae u] with x hvw hnu
      simp only [Pi.neg_apply, sub_zero] at hvw hnu
      have hkill : macaulayPos (TauCeti.W1p.value u x) * TauCeti.W1p.value w x = 0 := by
        rw [hvw, hnu, macaulayPos_eq_max]
        rcases le_total (TauCeti.W1p.value u x) 0 with hu_le | hu_ge
        · rw [max_eq_right hu_le, zero_mul]
        · have hneg_le : -TauCeti.W1p.value u x ≤ 0 := by linarith
          rw [max_eq_right hneg_le, mul_zero]
      have hkill' : 2 * (1 - kappa) * H x *
          (macaulayPos (TauCeti.W1p.value u x) * TauCeti.W1p.value w x) = 0 := by
        rw [hkill, mul_zero]
      dsimp only [H₀]
      linarith
    linarith
  have hRhs_nn : 0 ≤ phaseFieldRhs hΩ w := by
    rw [phaseFieldRhs_apply]
    refine integral_nonneg_of_ae ?_
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (-u)] with x hx
    rw [hx]; exact le_max_right _ _
  have hB_eq : phaseFieldBilinFun l alpha kappa M H₀ w w =
      -(phaseFieldBilinFun l alpha kappa M H₀ u w) := by
    rw [← neg_eq_iff_eq_neg, phaseFieldBilinFun, phaseFieldBilinFun, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (-u),
      TauCeti.W1p.gradient_posPartAbove_ae h2ne le_rfl (-u),
      TauCeti.W1p.value_neg_ae u, gradient_neg_ae u] with x hvw hgw hnu hgnu
    simp only [Pi.neg_apply, sub_zero] at hvw hgw hnu hgnu
    rw [hvw, hgw, hnu]
    by_cases hneg : 0 < -TauCeti.W1p.value u x
    · have hmax : max (-TauCeti.W1p.value u x) 0 = -TauCeti.W1p.value u x := max_eq_left hneg.le
      have hind : Set.indicator {y | 0 < TauCeti.W1p.value (-u) y}
          (⇑(TauCeti.W1p.gradient (-u))) x = -TauCeti.W1p.gradient u x := by
        rw [Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hnu]; exact hneg), hgnu]
      rw [hmax, hind, map_neg, inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right,
        neg_neg, neg_neg]
      dsimp only [H₀]; ring
    · have hle : -TauCeti.W1p.value u x ≤ 0 := le_of_not_gt hneg
      have hmax : max (-TauCeti.W1p.value u x) 0 = 0 := max_eq_right hle
      have hind : Set.indicator {y | 0 < TauCeti.W1p.value (-u) y}
          (⇑(TauCeti.W1p.gradient (-u))) x = 0 :=
        Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hnu]; exact hneg) _
      rw [hmax, hind, map_zero, inner_zero_right, inner_zero_right]
      dsimp only [H₀]; ring
  obtain ⟨c, hc, hcv⟩ := hCoerc
  have hw0 : w = 0 := by
    have hnorm0 : ‖w‖ = 0 := by
      have hsq : c * (‖w‖ * ‖w‖) ≤ 0 := by
        rw [← mul_assoc]
        exact (hcv w).trans (by rw [phaseFieldBilin_apply, hB_eq, hB0uw]; linarith)
      have hww : ‖w‖ * ‖w‖ ≤ 0 := nonpos_of_mul_nonpos_right hsq hc
      exact mul_self_eq_zero.mp (le_antisymm hww (mul_self_nonneg _))
    exact norm_eq_zero.mp hnorm0
  have hval0 : TauCeti.W1p.value w = 0 := by rw [← TauCeti.W1p.valueL_apply, hw0, map_zero]
  filter_upwards [TauCeti.W1p.value_posPartAbove_ae h2ne le_rfl (-u),
    TauCeti.W1p.value_neg_ae u,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hvw hnu hz
  rw [hval0] at hvw
  simp only [Pi.neg_apply] at hnu
  have hmax0 : max (-TauCeti.W1p.value u x - 0) 0 = 0 := by rw [← hnu]; exact hvw.symm.trans hz
  have hle0 : -TauCeti.W1p.value u x ≤ 0 := by
    have := (le_max_left (-TauCeti.W1p.value u x - 0) 0).trans_eq hmax0
    linarith
  linarith

/-- Equivalence between the nonlinear `d_+` weak residual (`phaseFieldResidualPos`) and the linear
anisotropic phase-field weak form (Formulation 2.5) for `l > 0`, `α ≥ 0`, `κ ≤ 1`, `M ⪰ 0`,
and bounded nonnegative `H`. -/
theorem phaseFieldResidualPos_iff_bilin {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax)
    (u : TauCeti.W1p volume Ω 2) :
    (∀ v : TauCeti.W1p volume Ω 2, phaseFieldResidualPos l alpha kappa M H u v = 0) ↔
      (∀ v : TauCeti.W1p volume Ω 2,
        phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u v =
          phaseFieldRhs hΩ v) := by
  have hEqOfNonneg : (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ TauCeti.W1p.value u x) →
      ∀ v : TauCeti.W1p volume Ω 2,
        phaseFieldResidualPos l alpha kappa M H u v =
          phaseFieldBilin (l := l) (alpha := alpha) (kappa := kappa) (M := M) hHm hH0 hHle u v -
            phaseFieldRhs hΩ v := by
    intro hu0 v
    have hIntB := integrable_phaseFieldBilinFun (l := l) (alpha := alpha) (kappa := kappa)
      (M := M) hHm hH0 hHle u v
    have hRhsInt : Integrable (fun x ↦ TauCeti.W1p.value v x) (volume.restrict Ω) := by
      have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) := ⟨hΩ⟩
      have hmem1 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict Ω) :=
        memLp_const 1
      have h1 : Integrable (fun x ↦ (1 : ℝ) * TauCeti.W1p.value v x) (volume.restrict Ω) :=
        hmem1.integrable_mul (Lp.memLp (TauCeti.W1p.value v))
      simpa only [one_mul] using h1
    rw [phaseFieldBilin_apply, phaseFieldBilinFun, phaseFieldRhs_apply,
      ← integral_sub hIntB hRhsInt, phaseFieldResidualPos]
    refine integral_congr_ae ?_
    filter_upwards [hu0] with x hx0
    rw [macaulayPos_eq_max, max_eq_left hx0]
    ring
  refine ⟨fun h v ↦ sub_eq_zero.mp ?_, fun h v ↦ ?_⟩
  · rw [← hEqOfNonneg (phaseFieldResidualPos_nonneg_ae hΩ hl halpha hkappa hM h) v]
    exact h v
  · rw [hEqOfNonneg (phaseField_solution_nonneg_ae hΩ hl halpha hkappa hM hHm hH0 hHle h) v,
      h v, sub_self]

/-- Existence and uniqueness for the nonlinear `d_+` anisotropic phase-field weak formulation
(Section 2.5, Formulation 2.5). -/
theorem existsUnique_phaseFieldResidualPos {l alpha kappa Hmax : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hl : 0 < l) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1) (hM : M.PosSemidef)
    (hHm : AEStronglyMeasurable H (volume.restrict Ω))
    (hH0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ H x)
    (hHle : ∀ᵐ x ∂(volume.restrict Ω), H x ≤ Hmax) :
    ∃! u : TauCeti.W1p volume Ω 2, ∀ v : TauCeti.W1p volume Ω 2,
      phaseFieldResidualPos l alpha kappa M H u v = 0 := by
  obtain ⟨u, hu, huUniq⟩ := existsUnique_phaseField_solution hΩ hl halpha hkappa hM hHm hH0 hHle
  exact ⟨u, (phaseFieldResidualPos_iff_bilin hΩ hl halpha hkappa hM hHm hH0 hHle u).mpr hu,
    fun u' hu' ↦ huUniq u'
      ((phaseFieldResidualPos_iff_bilin hΩ hl halpha hkappa hM hHm hH0 hHle u').mp hu')⟩

end PhaseFieldPDE

/-! ### 3. Discrete History Functional and Karush–Kuhn–Tucker Complementarity -/

section HistoryAndKKT

/-- Discrete history functional `H_n = max_{0 ≤ k ≤ n} D_k` enforcing non-decreasing crack driving
force over loading increments `0, 1, ..., n`. -/
def historyMax (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ D

/-- Every past driving value `D k` (`k ≤ n`) is bounded above by `historyMax D n`. -/
theorem le_historyMax (D : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) : D k ≤ historyMax D n :=
  Finset.le_sup' D (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))

/-- Monotonicity of the discrete history functional: `m ≤ n → H_m ≤ H_n`. -/
theorem historyMax_mono (D : ℕ → ℝ) : Monotone (historyMax D) := by
  intro m n hmn
  unfold historyMax
  exact Finset.sup'_le _ _ fun k hk ↦
    Finset.le_sup' D (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk)
      (Nat.add_le_add_right hmn 1)))

/-- Recursive update formula `H_{n+1} = max H_n (D (n + 1))`. -/
theorem historyMax_succ (D : ℕ → ℝ) (n : ℕ) :
    historyMax D (n + 1) = max (historyMax D n) (D (n + 1)) := by
  apply le_antisymm
  · unfold historyMax
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (Finset.le_sup' D (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le (historyMax_mono D (Nat.le_succ n)) (le_historyMax D le_rfl)

/-- Pointwise Karush–Kuhn–Tucker complementarity equivalence:
`ḋ ≤ 0 ∧ 0 ≤ (-δ_d w) ∧ ḋ · (-δ_d w) = 0` holds iff `ḋ ≤ 0`, `0 ≤ (-δ_d w)`, and strict crack
growth (`ḋ < 0`) forces the equilibrium equality `-δ_d w = 0`. -/
theorem kkt_complementarity_iff (dDot negDeltaW : ℝ) :
    (dDot ≤ 0 ∧ 0 ≤ negDeltaW ∧ dDot * negDeltaW = 0) ↔
      (dDot ≤ 0 ∧ 0 ≤ negDeltaW ∧ (dDot < 0 → negDeltaW = 0)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun hlt ↦ (mul_eq_zero.mp h3).resolve_left hlt.ne⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rcases lt_or_eq_of_le h1 with hlt | heq
    · rw [h3 hlt, mul_zero]
    · rw [heq, zero_mul]

end HistoryAndKKT

/-! ### 4. Concrete Planar `(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)` Non-Vacuity Witness -/

section PlanarUnitSquareWitness

/-- The open unit square `(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare2D : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
  is_open' := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt h0 continuous_const).inter
        ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

/-- The open unit square `(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)` has finite Lebesgue measure. -/
theorem volume_unitSquare2D_lt_top :
    volume (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
  have hSub : (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hle : (x 0) ^ 2 + (x 1) ^ 2 ≤ 4 := by
      rcases hx with ⟨h0l, h0u, h1l, h1u⟩
      nlinarith
    nlinarith [norm_nonneg x]
  exact (measure_mono hSub).trans_lt measure_closedBall_lt_top

/-- Concrete intended-domain witness on `(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)` with the benchmark
parameters `l = 1 / 20`, `α = 50`, `κ = 10⁻¹⁰`, fiber tensor `M = a ⊗ a` (`a = (1, 0)`), and
constant positive history `H ≡ 1`: proves existence and uniqueness of the weak anisotropic
phase-field solution `d ∈ H¹((0, 1)²)` satisfying `0 ≤ d ≤ 1` a.e. -/
theorem exists_unitSquare_phaseField_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 0] ![1, 0]
    let kappa : ℝ := 1 / (10 : ℝ) ^ 10
    ∃! u : TauCeti.W1p volume unitSquare2D 2,
      (∀ v : TauCeti.W1p volume unitSquare2D 2,
        phaseFieldBilin (l := 1 / 20) (alpha := 50) (kappa := kappa) (M := M) (Hmax := 1)
          (H := fun _ ↦ 1) aestronglyMeasurable_const (ae_of_all _ fun _ ↦ zero_le_one)
          (ae_of_all _ fun _ ↦ le_rfl) u v =
          phaseFieldRhs volume_unitSquare2D_lt_top v) ∧
      (∀ᵐ x ∂(volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))),
        0 ≤ TauCeti.W1p.value u x) ∧
      (∀ᵐ x ∂(volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))),
        TauCeti.W1p.value u x ≤ 1) := by
  intro M kappa
  have hM : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, M, Matrix.vecMulVec_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0)]
  have hkappa : kappa ≤ 1 := by dsimp [kappa]; norm_num
  exact existsUnique_phaseField_solution_bounds
    (Ω := unitSquare2D) (l := 1 / 20) (alpha := 50) (kappa := kappa) (Hmax := 1) (M := M)
    (H := fun _ ↦ 1) volume_unitSquare2D_lt_top (by norm_num) (by norm_num) hkappa hM
    aestronglyMeasurable_const (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ le_rfl)

end PlanarUnitSquareWitness

end Papers.arxiv_1905_07519
