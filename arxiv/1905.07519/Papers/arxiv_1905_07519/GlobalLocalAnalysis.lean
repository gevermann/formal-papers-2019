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

public import Papers.arxiv_1905_07519.Constitutive
public import Papers.arxiv_1905_07519.EulerLagrange
public import Papers.arxiv_1905_07519.GlobalLocal
public import Papers.arxiv_1905_07519.Nucleation
public import Papers.arxiv_1905_07519.PhaseFieldErrata
public import Papers.arxiv_1905_07519.RobinCoupling
public import Papers.arxiv_1905_07519.StrongFormPDE
public import Papers.arxiv_1905_07519.Variational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Global-Local Phase-Field Analysis, Remark B.1 Equivalence, Section 3 Errata, and Witness

Formalization of the homogenized global crack phase-field post-processing (Section 4.4(a)),
converged single-scale mechanical equivalence and `A_G`-independence (Appendix B, Remark B.1 and
Eq. (B.15)), concrete smooth-ball counterexamples for the two Section 3 errata, and an end-to-end
concentric-annulus Global-Local witness for `arXiv:1905.07519`:

1. **Global crack phase-field post-processing (Section 4.4(a), Eqs. `\label{global_crack1}`–
   `\label{global_crack2}`)**: rescaled length scale `globalCrackLengthScale l_L h_G h_L :=
   l_L * (h_G / h_L)`, homogenized global phase-field residual `globalCrackPhaseFieldResidual`,
   existence and uniqueness `existsUnique_globalCrackPhaseField`, and transition-free collapse to
   `Nucleation.homogeneousPhaseField` (`globalCrack_const_eq_homogeneousPhaseField`).
2. **Appendix B recovery & `A_G`-independence (`appendixB.tex:158–167, 253`)**:
   - `remark_B1_singleScale_mech_equiv`: when `Ω = Ω_C ∪ Γ ∪ Ω_L` up to Lebesgue-null `Γ`,
     `u|_{Ω_C} = u_G|_{Ω_C}`, `u|_{Ω_L} = u_L`, `d = 1` a.e. on `Ω_C`, and `(G)` + `(L)₁` + `(C₁)`
     hold, the stitched displacement `(u, d)` solves the single-scale `eulerLagrangeMech = 0`.
   - `isCoupledState_independent_of_AG`: convergence of the Global-Local Robin step
     (`IsCoupledState` and `u_Γ^{k,1/2} = u_Γ^k ↔ ΔΛ_L = 0`) holds independently of the choice
     of injective `A_G`, including the identity `A_G = id` (`appendixB.tex:253`).
3. **Section 3 errata counterexamples (`sec3.tex:72,119,146,200,202,214,215,295,566–567`,
   `appendixB.tex:13`)**:
   - `erratum_unitGrad_energy_discrepancy`: the literal printed `w(ε, 1, 1; M)` in
     `complementaryEnergyWithUnitGrad` deviates strictly from `complementaryEnergy` (`d ≡ 1,
     ∇d = 0`), breaking `ℰ = \widehat{ℰ}` even at `u = 0` on `unitBall2D`.
   - `erratum_tableGL_missing_factor`: Algorithm 1 (`\label{TableGL}`, `sec3.tex:566–567`)
     omits the factor `2` on `(1 - κ) d_+ H` and weights the fracture terms by `G_c` instead of
     `l`; disproved on the nontrivial smooth-ball solution from
     `exists_smoothBall_strongForm_witness`.
4. **Smooth-ball Global-Local witness (`exists_smoothBall_globalLocal_witness`)**:
   instantiates `Ω_G = B(0, 2)`, `Ω_C = B(0, 2) \ \overline{B}(0, 1)`, `Ω_L = B(0, 1)`,
   nonzero axial strain `u(x) = E_0 x`, and nontrivial equilibrium `d_L ≡ c ∈ (0, 1)`, proving the
   sphere null-partition property via `Measure.addHaar_sphere` and verifying `(G)`, `(G₁)`,
   `(G₂)`, `(L)₁`, `(L)₂`, `IsCoupledState`, and `globalCrackLengthScale`.

## Main declarations

- `Papers.arxiv_1905_07519.globalCrackLengthScale`,
  `Papers.arxiv_1905_07519.globalCrackPhaseFieldResidual`,
  `Papers.arxiv_1905_07519.existsUnique_globalCrackPhaseField`,
  `Papers.arxiv_1905_07519.globalCrack_const_eq_homogeneousPhaseField`.
- `Papers.arxiv_1905_07519.remark_B1_singleScale_mech_equiv`,
  `Papers.arxiv_1905_07519.isCoupledState_independent_of_AG`.
- `Papers.arxiv_1905_07519.tableGLPhaseResidual`,
  `Papers.arxiv_1905_07519.erratum_unitGrad_energy_discrepancy`,
  `Papers.arxiv_1905_07519.erratum_tableGL_missing_factor`.
- `Papers.arxiv_1905_07519.outerBall2D`, `Papers.arxiv_1905_07519.annulus2D`,
  `Papers.arxiv_1905_07519.exists_smoothBall_globalLocal_witness`.

## Source correspondence

Formalizes Section 4.4(a) (`sec4.tex:158–168`), Appendix B Remark B.1 & `A_G`-independence
(`appendixB.tex:158–167, 253`), and Section 3 errata (`sec3.tex:72,119,146,200,202,214,215,295,
566–567`) of `arXiv:1905.07519`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_07519

/-! ### 1. Homogenized Global Crack Phase-Field Post-Processing (Section 4.4(a)) -/

section GlobalCrackPhaseField

variable {dim : ℕ}

/-- Rescaled global phase-field length parameter `l_G := l_L (h_G / h_L)` (`sec4.tex:165`,
`\label{global_crack2}`). -/
def globalCrackLengthScale (lL hG hL : ℝ) : ℝ :=
  lL * (hG / hL)

theorem globalCrackLengthScale_def (lL hG hL : ℝ) :
    globalCrackLengthScale lL hG hL = lL * (hG / hL) := by rfl

theorem globalCrackLengthScale_pos {lL hG hL : ℝ} (hlL : 0 < lL) (hhG : 0 < hG) (hhL : 0 < hL) :
    0 < globalCrackLengthScale lL hG hL := by
  rw [globalCrackLengthScale_def]; positivity

/-- Weak residual for the homogenized global crack phase-field post-processing problem
(`\label{global_crack1}`–`\label{global_crack2}`, `sec4.tex:159–167`) using the rescaled global
length scale `l_G = l_L (h_G / h_L)` and matching structural tensor `M_G = M_L`. -/
def globalCrackPhaseFieldResidual (lL hG hL alpha kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {ΩG : Opens (EuclideanSpace ℝ (Fin dim))}
    (HG : EuclideanSpace ℝ (Fin dim) → ℝ) (dG vdG : TauCeti.W1p volume ΩG 2) : ℝ :=
  phaseFieldResidualPos (globalCrackLengthScale lL hG hL) alpha kappa M HG dG vdG

theorem globalCrackPhaseFieldResidual_def (lL hG hL alpha kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {ΩG : Opens (EuclideanSpace ℝ (Fin dim))}
    (HG : EuclideanSpace ℝ (Fin dim) → ℝ) (dG vdG : TauCeti.W1p volume ΩG 2) :
    globalCrackPhaseFieldResidual lL hG hL alpha kappa M HG dG vdG =
      phaseFieldResidualPos (globalCrackLengthScale lL hG hL) alpha kappa M HG dG vdG := by rfl

/-- Existence, uniqueness, and physical maximum-principle bounds `0 ≤ d_G ≤ 1` a.e. for the
homogenized global crack phase-field post-processing problem `\label{global_crack1}`–
`\label{global_crack2}`. -/
theorem existsUnique_globalCrackPhaseField {lL hG hL alpha kappa Hmax : ℝ}
    {M : Matrix (Fin dim) (Fin dim) ℝ} {ΩG : Opens (EuclideanSpace ℝ (Fin dim))}
    {HG : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hΩG : volume (ΩG : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (hlL : 0 < lL) (hhG : 0 < hG) (hhL : 0 < hL) (halpha : 0 ≤ alpha) (hkappa : kappa ≤ 1)
    (hM : M.PosSemidef) (hHm : AEStronglyMeasurable HG (volume.restrict ΩG))
    (hH0 : ∀ᵐ x ∂(volume.restrict ΩG), 0 ≤ HG x)
    (hHle : ∀ᵐ x ∂(volume.restrict ΩG), HG x ≤ Hmax) :
    ∃! dG : TauCeti.W1p volume ΩG 2,
      (∀ vdG : TauCeti.W1p volume ΩG 2,
        globalCrackPhaseFieldResidual lL hG hL alpha kappa M HG dG vdG = 0) ∧
      (∀ᵐ x ∂(volume.restrict ΩG), 0 ≤ TauCeti.W1p.value dG x) ∧
      (∀ᵐ x ∂(volume.restrict ΩG), TauCeti.W1p.value dG x ≤ 1) := by
  have hlG := globalCrackLengthScale_pos hlL hhG hhL
  obtain ⟨dG, ⟨hdG, hd0, hd1⟩, huniq⟩ := existsUnique_phaseField_solution_bounds hΩG hlG halpha
    hkappa hM hHm hH0 hHle
  have hiff := phaseFieldResidualPos_iff_bilin hΩG hlG halpha hkappa hM hHm hH0 hHle
  refine ⟨dG, ⟨(hiff dG).mpr hdG, hd0, hd1⟩, fun d' ⟨hd', _, _⟩ ↦ ?_⟩
  exact huniq d' ⟨(hiff d').mp hd',
    phaseField_solution_nonneg_ae hΩG hlG halpha hkappa hM hHm hH0 hHle ((hiff d').mp hd'),
    phaseField_solution_le_one_ae hΩG hlG halpha hkappa hM hHm hH0 hHle ((hiff d').mp hd')⟩

/-- When `H_G ≡ H₀ ≥ 0` is spatially constant, the homogenized global crack phase field equals
`d_G ≡ homogeneousPhaseField κ H₀ = 1 / (1 + 2 (1 - κ) H₀)` (`\label{homo_phf_sol}`), unifying
Sections 4.4(a) and 4.4(b) and holding independently of `l_G = l_L (h_G / h_L)`, `α`, and `M`. -/
theorem globalCrack_const_eq_homogeneousPhaseField {lL hG hL alpha kappa H0 : ℝ}
    {M : Matrix (Fin dim) (Fin dim) ℝ} {ΩG : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩG : volume (ΩG : Set (EuclideanSpace ℝ (Fin dim))) < ⊤)
    (hkappa : kappa ≤ 1) (hH0 : 0 ≤ H0) :
    have : Fact (volume (ΩG : Set (EuclideanSpace ℝ (Fin dim))) < ⊤) := ⟨hΩG⟩
    ∀ vdG : TauCeti.W1p volume ΩG 2,
      globalCrackPhaseFieldResidual lL hG hL alpha kappa M (fun _ ↦ H0)
        (TauCeti.W1p.const (homogeneousPhaseField kappa H0)) vdG = 0 := by
  intro _ vdG
  rw [globalCrackPhaseFieldResidual_def, phaseFieldResidualPos_def]
  have hc_pos : 0 ≤ homogeneousPhaseField kappa H0 :=
    (homogeneousPhaseField_bounds hkappa hH0).1.le
  have hst : 2 * (1 - kappa) * homogeneousPhaseField kappa H0 * H0 +
      (homogeneousPhaseField kappa H0 - 1) = 0 :=
    (homogeneousPhaseField_iff_stationary hkappa hH0).mpr rfl
  have hval : TauCeti.W1p.value (TauCeti.W1p.const (homogeneousPhaseField kappa H0) :
      TauCeti.W1p volume ΩG 2) =ᵐ[volume.restrict (ΩG : Set _)]
      fun _ ↦ homogeneousPhaseField kappa H0 := by
    rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have hgrad : TauCeti.W1p.gradient (TauCeti.W1p.const (homogeneousPhaseField kappa H0) :
      TauCeti.W1p volume ΩG 2) =ᵐ[volume.restrict (ΩG : Set _)] 0 := by
    rw [TauCeti.W1p.gradient_const]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin dim)) 2 _
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hval, hgrad] with x hv hg
  rw [hv]
  simp only [hg, Pi.zero_apply, inner_zero_left, add_zero, mul_zero,
    macaulayPos_eq_max, max_eq_left hc_pos]
  have hEq : 2 * (1 - kappa) * H0 * homogeneousPhaseField kappa H0 +
      (homogeneousPhaseField kappa H0 - 1) = 0 := by linarith
  rw [hEq, zero_mul]

end GlobalCrackPhaseField

/-! ### 2. Appendix B Converged Equivalence (Remark B.1) and `A_G`-Independence -/

section AppendixBAnalysis

variable {dim : ℕ}

private lemma symGrad_eqOn_of_eqOn'
    {u v : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)}
    {V : Opens (EuclideanSpace ℝ (Fin dim))} (huv : Set.EqOn u v (V : Set _)) :
    Set.EqOn (symGrad u) (symGrad v) (V : Set _) := by
  intro x hx
  have hev : u =ᶠ[𝓝 x] v := eventually_of_mem (V.isOpen.mem_nhds hx) huv
  have hfd : fderiv ℝ u x = fderiv ℝ v x := hev.fderiv_eq
  rw [symGrad_def, symGrad_def, Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, hfd]

private lemma setIntegral_partition_open' {Ω Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin dim))}
    (h₁ : Ω₁ ≤ Ω) (h₂ : Ω₂ ≤ Ω)
    (hDisj : Disjoint (Ω₁ : Set (EuclideanSpace ℝ (Fin dim)))
      (Ω₂ : Set (EuclideanSpace ℝ (Fin dim))))
    (hNull : volume ((Ω : Set (EuclideanSpace ℝ (Fin dim))) \
      ((Ω₁ : Set (EuclideanSpace ℝ (Fin dim))) ∪ (Ω₂ : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    {f : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hf₁ : IntegrableOn f (Ω₁ : Set _) volume) (hf₂ : IntegrableOn f (Ω₂ : Set _) volume) :
    ∫ x in (Ω : Set _), f x ∂volume =
      (∫ x in (Ω₁ : Set _), f x ∂volume) + ∫ x in (Ω₂ : Set _), f x ∂volume := by
  have hAe : (Ω : Set (EuclideanSpace ℝ (Fin dim))) =ᵐ[volume]
      (Ω₁ : Set (EuclideanSpace ℝ (Fin dim))) ∪ (Ω₂ : Set (EuclideanSpace ℝ (Fin dim))) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨hNull, ?_⟩
    rw [Set.sdiff_eq_empty.mpr (Set.union_subset h₁ h₂), measure_empty]
  rw [setIntegral_congr_set hAe, setIntegral_union hDisj Ω₂.isOpen.measurableSet hf₁ hf₂]

/-- **Appendix B, Remark B.1 (`\label{indentical_gl_ref}`, `appendixB.tex:158–167`)**:
when the Global-Local partition matches a single-scale decomposition `Ω = Ω_C ∪ Γ ∪ Ω_L`
(`Ω_G = Ω_C ∪ Γ_F ∪ Ω_F`) up to null sets, with `u` coinciding with `u_G` on `Ω_C` (and on `μ_N`),
`u_L` on `Ω_L`, `d = 1` a.e. on `Ω_C`, `d_L = d|_{Ω_L}`, and the global/local interface trace
pairings with `λ_C, λ_L` summing to `0` (`(C₁)`), solving `(G)` and `(L)₁` recovers the
single-scale mechanical weak equilibrium `eulerLagrangeMech ... = 0`. -/
theorem remark_B1_singleScale_mech_equiv (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω ΩG ΩC ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩCG : ΩC ≤ ΩG) (hΩFG : ΩF ≤ ΩG)
    (hDisjCF : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩF : Set (EuclideanSpace ℝ (Fin dim))))
    (hNullCF : volume ((ΩG : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩF : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (hΩC : ΩC ≤ Ω) (hΩL : ΩL ≤ Ω)
    (hDisjCL : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩL : Set (EuclideanSpace ℝ (Fin dim))))
    (hNullCL : volume ((Ω : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩL : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (μΓG μΓL μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau lamC lamL u uG uL du duG duL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (huC : Set.EqOn u uG (ΩC : Set _)) (hduC : Set.EqOn du duG (ΩC : Set _))
    (huL : Set.EqOn u uL (ΩL : Set _)) (hduL : Set.EqOn du duL (ΩL : Set _))
    (hduN : du =ᵐ[μN] duG)
    (d : TauCeti.W1p volume Ω 2)
    (hdIntact : ∀ᵐ x ∂(volume.restrict (ΩC : Set _)), TauCeti.W1p.value d x = 1)
    (hGlob : globalWeakForm lam mu chi xi kappa M ΩG ΩF μΓG μN tau lamC uG duG = 0)
    (hLoc : localMechWeakForm lam mu chi xi kappa M ΩL μΓL lamL uL duL
      (TauCeti.W1p.restrictL hΩL d) = 0)
    (hTracCancel : (∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓG) + ∫ x, ⟪lamL x, duL x⟫_ℝ ∂μΓL = 0)
    (hIntC : IntegrableOn (fun x ↦ (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace) (ΩC : Set _) volume)
    (hIntF : IntegrableOn (fun x ↦ (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace) (ΩF : Set _) volume)
    (hPosC : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩC : Set _) volume)
    (hPosL : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩL : Set _) volume)
    (hNegC : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩC : Set _) volume)
    (hNegL : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩL : Set _) volume)
    (hAnisoC : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) (ΩC : Set _) volume)
    (hAnisoL : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) (ΩL : Set _) volume) :
    eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d = 0 := by
  let dL : TauCeti.W1p volume ΩL 2 := TauCeti.W1p.restrictL hΩL d
  have hAeΩ : (Ω : Set (EuclideanSpace ℝ (Fin dim))) =ᵐ[volume]
      (ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪ (ΩL : Set (EuclideanSpace ℝ (Fin dim))) := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hNullCL, by rw [Set.sdiff_eq_empty.mpr (Set.union_subset hΩC hΩL), measure_empty]⟩
  have hPos : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace)
      (Ω : Set _) volume := by
    rw [integrableOn_congr_set_ae hAeΩ]
    exact hPosC.union hPosL
  have hNeg : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace)
      (Ω : Set _) volume := by
    rw [integrableOn_congr_set_ae hAeΩ]
    exact hNegC.union hNegL
  have hAniso : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace)
      (Ω : Set _) volume := by
    rw [integrableOn_congr_set_ae hAeΩ]
    exact hAnisoC.union hAnisoL
  rw [eulerLagrangeMech_eq_sigmaTotal lam mu chi xi kappa M Ω μN tau u du d hPos hNeg hAniso]
  have hCtot : IntegrableOn (fun x ↦ (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_symGrad u x) M * symGrad du x).trace) (ΩC : Set _) volume := by
    refine ((hPosC.add hNegC).add hAnisoC).congr_fun (fun x _ ↦ ?_) ΩC.isOpen.measurableSet
    dsimp only [Pi.add_apply]
    rw [sigmaTotal_def, add_mul, smul_mul_assoc, add_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul]
    ring
  have hLtot : IntegrableOn (fun x ↦ (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value d x)
      (isHermitian_symGrad u x) M * symGrad du x).trace) (ΩL : Set _) volume := by
    refine ((hPosL.add hNegL).add hAnisoL).congr_fun (fun x _ ↦ ?_) ΩL.isOpen.measurableSet
    dsimp only [Pi.add_apply]
    rw [sigmaTotal_def, add_mul, smul_mul_assoc, add_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul]
    ring
  have hSplit := setIntegral_partition_open' hΩC hΩL hDisjCL hNullCL hCtot hLtot
  have hGSplit := setIntegral_partition_open' hΩCG hΩFG hDisjCF hNullCF hIntC hIntF
  have hC_eq : (∫ x in (ΩC : Set _), (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value d x)
        (isHermitian_symGrad u x) M * symGrad du x).trace ∂volume) =
      ∫ x in (ΩC : Set _), (sigmaTotal lam mu chi xi kappa 1
        (isHermitian_symGrad uG x) M * symGrad duG x).trace ∂volume := by
    refine setIntegral_congr_ae ΩC.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' ΩC.isOpen.measurableSet).mp hdIntact] with x hx hxC
    have hu_eq : symGrad u x = symGrad uG x := symGrad_eqOn_of_eqOn' huC hxC
    have hdu_eq : symGrad du x = symGrad duG x := symGrad_eqOn_of_eqOn' hduC hxC
    rw [hx hxC]
    simp only [sigmaTotal_def, sigmaIsoPos_def, sigmaIsoNeg_def, sigmaAniso_def,
      inv1Pos_def, inv1Neg_def, inv1_def, inv4_def, hdu_eq]
    have hcfc : strainPos (isHermitian_symGrad u x) = strainPos (isHermitian_symGrad uG x) := by
      simp only [strainPos_def, Matrix.IsHermitian.posSemidefPart_eq_cfc, hu_eq]
    have hcfcn : strainNeg (isHermitian_symGrad u x) = strainNeg (isHermitian_symGrad uG x) := by
      have h1 : strainPos (isHermitian_symGrad uG x) + strainNeg (isHermitian_symGrad u x) =
          symGrad uG x := by
        rw [← hcfc, strainPos_add_strainNeg, hu_eq]
      exact add_left_cancel (h1.trans (strainPos_add_strainNeg (isHermitian_symGrad uG x)).symm)
    rw [hcfc, hcfcn, hu_eq]
  have hL_eq : (∫ x in (ΩL : Set _), (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value d x)
        (isHermitian_symGrad u x) M * symGrad du x).trace ∂volume) =
      ∫ x in (ΩL : Set _), (sigmaTotal lam mu chi xi kappa (TauCeti.W1p.value dL x)
        (isHermitian_symGrad uL x) M * symGrad duL x).trace ∂volume := by
    refine setIntegral_congr_ae ΩL.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' ΩL.isOpen.measurableSet).mp
      (TauCeti.W1p.value_restrictL_ae hΩL d)] with x hx hxL
    have hu_eq : symGrad u x = symGrad uL x := symGrad_eqOn_of_eqOn' huL hxL
    have hdu_eq : symGrad du x = symGrad duL x := symGrad_eqOn_of_eqOn' hduL hxL
    rw [← hx hxL]
    simp only [sigmaTotal_def, sigmaIsoPos_def, sigmaIsoNeg_def, sigmaAniso_def,
      inv1Pos_def, inv1Neg_def, inv1_def, inv4_def, hdu_eq]
    have hcfc : strainPos (isHermitian_symGrad u x) = strainPos (isHermitian_symGrad uL x) := by
      simp only [strainPos_def, Matrix.IsHermitian.posSemidefPart_eq_cfc, hu_eq]
    have hcfcn : strainNeg (isHermitian_symGrad u x) = strainNeg (isHermitian_symGrad uL x) := by
      have h1 : strainPos (isHermitian_symGrad uL x) + strainNeg (isHermitian_symGrad u x) =
          symGrad uL x := by
        rw [← hcfc, strainPos_add_strainNeg, hu_eq]
      exact add_left_cancel (h1.trans (strainPos_add_strainNeg (isHermitian_symGrad uL x)).symm)
    rw [hcfc, hcfcn, hu_eq]
  have hLoad : ∫ x, ⟪tau x, du x⟫_ℝ ∂μN = ∫ x, ⟪tau x, duG x⟫_ℝ ∂μN := by
    refine integral_congr_ae ?_
    filter_upwards [hduN] with x hx
    rw [hx]
  rw [globalWeakForm_def] at hGlob
  rw [localMechWeakForm_def] at hLoc
  linarith

/-- **Remark B.1 from `IsCoupledState` in `L²(Γ)`**: when
`(u_{G,Γ}, u_{L,Γ}, u_Γ, λ_{C,Γ}, λ_{L,Γ})` satisfies `IsCoupledState` in
`Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ` (`(C₁)`–`(C₃)`), the interface traction pairings against any
conforming `L²(Γ)` test trace `du_Γ` cancel automatically, so `(G)` and `(L)₁` recover
`eulerLagrangeMech = 0`. -/
theorem remark_B1_singleScale_mech_equiv_of_isCoupledState (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω ΩG ΩC ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩCG : ΩC ≤ ΩG) (hΩFG : ΩF ≤ ΩG)
    (hDisjCF : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩF : Set (EuclideanSpace ℝ (Fin dim))))
    (hNullCF : volume ((ΩG : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩF : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (hΩC : ΩC ≤ Ω) (hΩL : ΩL ≤ Ω)
    (hDisjCL : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩL : Set (EuclideanSpace ℝ (Fin dim))))
    (hNullCL : volume ((Ω : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩL : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (μΓ μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (tau lamC lamL u uG uL du duG duL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    {uGΓ uLΓ uΓ lamC_lp lamL_lp duΓ : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ}
    (hCoup : IsCoupledState uGΓ uLΓ uΓ lamC_lp lamL_lp)
    (hlamC : (lamC_lp : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] lamC)
    (hlamL : (lamL_lp : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] lamL)
    (hduGΓ : (duΓ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] duG)
    (hduLΓ : (duΓ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] duL)
    (huC : Set.EqOn u uG (ΩC : Set _)) (hduC : Set.EqOn du duG (ΩC : Set _))
    (huL : Set.EqOn u uL (ΩL : Set _)) (hduL : Set.EqOn du duL (ΩL : Set _))
    (hduN : du =ᵐ[μN] duG)
    (d : TauCeti.W1p volume Ω 2)
    (hdIntact : ∀ᵐ x ∂(volume.restrict (ΩC : Set _)), TauCeti.W1p.value d x = 1)
    (hGlob : globalWeakForm lam mu chi xi kappa M ΩG ΩF μΓ μN tau lamC uG duG = 0)
    (hLoc : localMechWeakForm lam mu chi xi kappa M ΩL μΓ lamL uL duL
      (TauCeti.W1p.restrictL hΩL d) = 0)
    (hIntC : IntegrableOn (fun x ↦ (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace) (ΩC : Set _) volume)
    (hIntF : IntegrableOn (fun x ↦ (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace) (ΩF : Set _) volume)
    (hPosC : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩC : Set _) volume)
    (hPosL : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩL : Set _) volume)
    (hNegC : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩC : Set _) volume)
    (hNegL : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩL : Set _) volume)
    (hAnisoC : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) (ΩC : Set _) volume)
    (hAnisoL : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) (ΩL : Set _) volume) :
    eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d = 0 := by
  obtain ⟨hTr, _, _⟩ := (isCoupledState_iff_eq ..).mp hCoup
  have hlamSum : ∀ᵐ x ∂μΓ, lamC x + lamL x = 0 := by
    filter_upwards [Lp.coeFn_add lamC_lp lamL_lp,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin dim)) 2 μΓ, hlamC, hlamL] with x hadd hz hc hl
    have h0 : (lamC_lp + lamL_lp : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ) x = 0 := by
      rw [hTr, hz]; rfl
    rw [← hc, ← hl, ← Pi.add_apply, ← hadd, h0]
  have hInt1 : Integrable (fun x ↦ ⟪lamC x, duG x⟫_ℝ) μΓ := by
    refine ((Lp.memLp lamC_lp).integrable_inner (Lp.memLp duΓ)).congr ?_
    filter_upwards [hlamC, hduGΓ] with x hc hd; rw [hc, hd]
  have hInt2 : Integrable (fun x ↦ ⟪lamL x, duL x⟫_ℝ) μΓ := by
    refine ((Lp.memLp lamL_lp).integrable_inner (Lp.memLp duΓ)).congr ?_
    filter_upwards [hlamL, hduLΓ] with x hl hd; rw [hl, hd]
  have hTracCancel : (∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓ) + ∫ x, ⟪lamL x, duL x⟫_ℝ ∂μΓ = 0 := by
    rw [← integral_add hInt1 hInt2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hlamSum, hduGΓ, hduLΓ] with x hsum hg hl
    rw [← hg, ← hl, ← inner_add_left, hsum, inner_zero_left]; rfl
  exact remark_B1_singleScale_mech_equiv lam mu chi xi kappa M hΩCG hΩFG hDisjCF hNullCF
    hΩC hΩL hDisjCL hNullCL μΓ μΓ μN tau lamC lamL u uG uL du duG duL huC hduC huL hduL hduN
    d hdIntact hGlob hLoc hTracCancel hIntC hIntF hPosC hPosL hNegC hNegL hAnisoC hAnisoL

/-- **Remark B.1 from a converged Robin Global-Local step (`u_Γ^{k,1/2} = u_Γ^k`)**: combines
`isCoupledState_of_interface_eq` with `remark_B1_singleScale_mech_equiv_of_isCoupledState`. -/
theorem remark_B1_singleScale_mech_equiv_of_isRobinStep (lam mu chi xi kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ)
    {Ω ΩG ΩC ΩF ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (hΩCG : ΩC ≤ ΩG) (hΩFG : ΩF ≤ ΩG)
    (hDisjCF : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩF : Set (EuclideanSpace ℝ (Fin dim))))
    (hNullCF : volume ((ΩG : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩF : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (hΩC : ΩC ≤ Ω) (hΩL : ΩL ≤ Ω)
    (hDisjCL : Disjoint (ΩC : Set (EuclideanSpace ℝ (Fin dim)))
      (ΩL : Set (EuclideanSpace ℝ (Fin dim))))
    (hNullCL : volume ((Ω : Set (EuclideanSpace ℝ (Fin dim))) \
      ((ΩC : Set (EuclideanSpace ℝ (Fin dim))) ∪
        (ΩL : Set (EuclideanSpace ℝ (Fin dim))))) = 0)
    (μΓ μN : Measure (EuclideanSpace ℝ (Fin dim)))
    (AL AG : Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ)
    {uGPrev lamCPrev uG_lp uL_lp uGammaHalf uΓ_lp lamC_lp lamL_lp duΓ :
      Lp (EuclideanSpace ℝ (Fin dim)) 2 μΓ}
    (hStep : IsRobinStep AL AG uGPrev lamCPrev uG_lp uL_lp uGammaHalf uΓ_lp lamC_lp lamL_lp)
    (hConv : uGammaHalf = uΓ_lp)
    (tau lamC lamL u uG uL du duG duL : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim))
    (hlamC : (lamC_lp : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] lamC)
    (hlamL : (lamL_lp : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] lamL)
    (hduGΓ : (duΓ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] duG)
    (hduLΓ : (duΓ : EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim)) =ᵐ[μΓ] duL)
    (huC : Set.EqOn u uG (ΩC : Set _)) (hduC : Set.EqOn du duG (ΩC : Set _))
    (huL : Set.EqOn u uL (ΩL : Set _)) (hduL : Set.EqOn du duL (ΩL : Set _))
    (hduN : du =ᵐ[μN] duG)
    (d : TauCeti.W1p volume Ω 2)
    (hdIntact : ∀ᵐ x ∂(volume.restrict (ΩC : Set _)), TauCeti.W1p.value d x = 1)
    (hGlob : globalWeakForm lam mu chi xi kappa M ΩG ΩF μΓ μN tau lamC uG duG = 0)
    (hLoc : localMechWeakForm lam mu chi xi kappa M ΩL μΓ lamL uL duL
      (TauCeti.W1p.restrictL hΩL d) = 0)
    (hIntC : IntegrableOn (fun x ↦ (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace) (ΩC : Set _) volume)
    (hIntF : IntegrableOn (fun x ↦ (sigmaTotal lam mu chi xi kappa 1
      (isHermitian_symGrad uG x) M * symGrad duG x).trace) (ΩF : Set _) volume)
    (hPosC : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩC : Set _) volume)
    (hPosL : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaIsoPos lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩL : Set _) volume)
    (hNegC : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩC : Set _) volume)
    (hNegL : IntegrableOn (fun x ↦
      (sigmaIsoNeg lam mu (isHermitian_symGrad u x) * symGrad du x).trace) (ΩL : Set _) volume)
    (hAnisoC : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) (ΩC : Set _) volume)
    (hAnisoL : IntegrableOn (fun x ↦ degradation kappa (TauCeti.W1p.value d x) *
      (sigmaAniso chi xi (symGrad u x) M * symGrad du x).trace) (ΩL : Set _) volume) :
    eulerLagrangeMech lam mu chi xi kappa M Ω μN tau u du d = 0 :=
  remark_B1_singleScale_mech_equiv_of_isCoupledState lam mu chi xi kappa M hΩCG hΩFG hDisjCF
    hNullCF hΩC hΩL hDisjCL hNullCL μΓ μN tau lamC lamL u uG uL du duG duL
    (isCoupledState_of_interface_eq hStep hConv) hlamC hlamL hduGΓ hduLΓ huC hduC huL hduL hduN
    d hdIntact hGlob hLoc hIntC hIntF hPosC hPosL hNegC hNegL hAnisoC hAnisoL

/-- **`A_G`-independence of the converged Global-Local state (`appendixB.tex:253`)**:
for any two injective global Robin stiffness operators `A_{G,1}, A_{G,2}` (in particular including
the identity `LinearMap.id`), convergence (`u_Γ^{k,1/2} = u_Γ^k`) implies `IsCoupledState` and
is equivalent to `ΔΛ_L = 0` independently of `A_G`, and specializing `A_G = id` avoids accessing
`S_L` at the global level. -/
theorem isCoupledState_independent_of_AG {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (AL : H →ₗ[ℝ] H) {AG₁ AG₂ : H →ₗ[ℝ] H}
    (hAG₁ : Function.Injective AG₁) (hAG₂ : Function.Injective AG₂)
    {uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL : H} :
    (IsRobinStep AL AG₁ uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL ∧
        uGammaHalf = uGamma → IsCoupledState uG uL uGamma lamC lamL) ∧
    (IsRobinStep AL AG₂ uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL ∧
        uGammaHalf = uGamma → IsCoupledState uG uL uGamma lamC lamL) ∧
    (IsRobinStep AL AG₁ uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL →
        (uGammaHalf = uGamma ↔ robinRhsL AL lamC uG - robinRhsL AL lamCPrev uGPrev = 0)) ∧
    (IsRobinStep AL AG₂ uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL →
        (uGammaHalf = uGamma ↔ robinRhsL AL lamC uG - robinRhsL AL lamCPrev uGPrev = 0)) ∧
    (IsRobinStep AL (LinearMap.id : H →ₗ[ℝ] H) uGPrev lamCPrev uG uL uGammaHalf uGamma lamC lamL →
        (uGammaHalf = uGamma ↔ robinRhsL AL lamC uG - robinRhsL AL lamCPrev uGPrev = 0) ∧
          (uGammaHalf = uGamma → IsCoupledState uG uL uGamma lamC lamL)) :=
  ⟨fun ⟨h1, h2⟩ ↦ isCoupledState_of_interface_eq h1 h2,
   fun ⟨h1, h2⟩ ↦ isCoupledState_of_interface_eq h1 h2,
   fun h1 ↦ interface_eq_iff_robinRhsL_eq hAG₁ h1,
   fun h2 ↦ interface_eq_iff_robinRhsL_eq hAG₂ h2,
   fun hid ↦ ⟨interface_eq_iff_robinRhsL_eq Function.injective_id hid,
     isCoupledState_of_interface_eq hid⟩⟩

end AppendixBAnalysis

/-! ### 3. Section 3 Errata Counterexamples -/

section Section3Errata

/-- Exact discrepancy formula for `complementaryEnergyWithUnitGrad` vs `complementaryEnergy` at
`u = 0` on `unitBall2D`. -/
private lemma gammaTotal_one_unitGrad_eq {dim : ℕ} (alpha l : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) :
    gammaTotal alpha l 1 (fun _ ↦ 1) M =
      (l / 2) * (↑dim + alpha * ∑ i : Fin dim, ∑ j : Fin dim, M i j) := by
  rw [gammaTotal_def, gammaIso_def, gammaAniso_def]
  simp [dotProduct, mulVec]
  ring

/-- **Erratum 4 counterexample (`sec3.tex:72,119,146,200,202,214,215,295`, `appendixB.tex:13`)**:
Evaluating the intact energy density `w(ε, 1, 1; M)` with `∇d = 1` instead of `∇d = 0` introduces a
strictly positive spurious fracture energy even when the body is completely unloaded (`u = 0`) and
unfractured (`d ≡ 1`), violating the domain-decomposition energy identity
`ℰ(0, 1; M) = \widehat{ℰ}_C(0; M)` on `unitBall2D`. -/
theorem erratum_unitGrad_energy_discrepancy :
    let u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    have : Fact (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) :=
      ⟨by rw [unitBall2D_coe]; exact measure_ball_lt_top⟩
    let d1 : TauCeti.W1p volume unitBall2D 2 := TauCeti.W1p.const 1
    complementaryEnergy benchLam benchMu benchChi benchXi benchKappa benchM unitBall2D 0 0 u0 =
      coupledEnergy benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM unitBall2D 0 0 u0 d1 ∧
    complementaryEnergyWithUnitGrad benchLam benchMu benchChi benchXi benchKappa benchAlpha
        benchL benchGc benchM unitBall2D 0 0 u0 -
      complementaryEnergy benchLam benchMu benchChi benchXi benchKappa benchM unitBall2D 0 0 u0 =
      benchGc * ((benchL / 2) * (2 + benchAlpha * ∑ i : Fin 2, ∑ j : Fin 2, benchM i j)) *
        (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal ∧
    0 < complementaryEnergyWithUnitGrad benchLam benchMu benchChi benchXi benchKappa benchAlpha
        benchL benchGc benchM unitBall2D 0 0 u0 -
      coupledEnergy benchLam benchMu benchChi benchXi benchKappa benchAlpha benchL benchGc
        benchM unitBall2D 0 0 u0 d1 := by
  intro u0 hBall d1
  have h1 := complementaryEnergy_eq_coupledEnergy_const_one benchLam benchMu benchChi benchXi
    benchKappa benchAlpha benchL benchGc benchM unitBall2D hBall.elim 0 0 u0
  have hC0 : complementaryEnergy benchLam benchMu benchChi benchXi benchKappa benchM unitBall2D
      0 0 u0 = 0 := by
    rw [complementaryEnergy_def]
    have h0 : ∀ x ∈ (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
        wBulk benchLam benchMu benchChi benchXi benchKappa 1 (isHermitian_symGrad u0 x) benchM =
          0 := by
      intro x _
      have hsym : symGrad u0 x = 0 := by
        ext i j
        rw [symGrad_def, Matrix.infinitesimalStrain_apply]
        have hdm : ∀ a b : Fin 2, Matrix.deformationMatrix u0 x a b = 0 := fun a b ↦ by
          have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp a)
            (Matrix.deformationMatrix_mulVec u0 x (EuclideanSpace.single b (1 : ℝ)))
          rw [(hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x).fderiv] at hm
          simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm
        rw [hdm j i, hdm i j]; norm_num
      have hsp : strainPos (isHermitian_symGrad u0 x) = 0 := by
        have hz := Matrix.IsHermitian.posSemidefPart_zero (𝕜 := ℝ) (n := Fin 2)
        rw [strainPos_def, Matrix.IsHermitian.posSemidefPart_eq_cfc, hsym]
        simpa only [Matrix.IsHermitian.posSemidefPart_eq_cfc] using hz
      have hsn : strainNeg (isHermitian_symGrad u0 x) = 0 := by
        have hsum := strainPos_add_strainNeg (isHermitian_symGrad u0 x)
        rw [hsp, zero_add] at hsum
        exact hsum.trans hsym
      rw [wBulk_def, psiIsoPos_def, psiIsoNeg_def, inv1Pos_def, inv1Neg_def, inv2Pos_def,
        inv2Neg_def, inv1_def, inv2_def, hsp, hsn, hsym, Matrix.trace_zero, Matrix.zero_mul,
        Matrix.trace_zero, psiAniso_zero]
      simp [macaulayPos_eq_max]
    rw [setIntegral_eq_zero_of_forall_eq_zero h0, integral_zero_measure, sub_zero]
  have hUG : complementaryEnergyWithUnitGrad benchLam benchMu benchChi benchXi benchKappa
      benchAlpha benchL benchGc benchM unitBall2D 0 0 u0 =
      benchGc * ((benchL / 2) * (2 + benchAlpha * ∑ i : Fin 2, ∑ j : Fin 2, benchM i j)) *
        (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    rw [complementaryEnergyWithUnitGrad_def, integral_zero_measure, sub_zero]
    have hconst : ∀ x ∈ (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))),
        totalPseudoEnergyDensity benchLam benchMu benchChi benchXi benchKappa benchAlpha
          benchL benchGc benchM (symGrad u0 x) (isHermitian_symGrad u0 x) 1 (fun _ ↦ 1) =
          benchGc * ((benchL / 2) * (2 + benchAlpha *
            ∑ i : Fin 2, ∑ j : Fin 2, benchM i j)) := by
      intro x hx
      have hsym : symGrad u0 x = 0 := by
        ext i j
        rw [symGrad_def, Matrix.infinitesimalStrain_apply]
        have hdm : ∀ a b : Fin 2, Matrix.deformationMatrix u0 x a b = 0 := fun a b ↦ by
          have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp a)
            (Matrix.deformationMatrix_mulVec u0 x (EuclideanSpace.single b (1 : ℝ)))
          rw [(hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x).fderiv] at hm
          simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm
        rw [hdm j i, hdm i j]; norm_num
      have hsp : strainPos (isHermitian_symGrad u0 x) = 0 := by
        have hz := Matrix.IsHermitian.posSemidefPart_zero (𝕜 := ℝ) (n := Fin 2)
        rw [strainPos_def, Matrix.IsHermitian.posSemidefPart_eq_cfc, hsym]
        simpa only [Matrix.IsHermitian.posSemidefPart_eq_cfc] using hz
      have hsn : strainNeg (isHermitian_symGrad u0 x) = 0 := by
        have hsum := strainPos_add_strainNeg (isHermitian_symGrad u0 x)
        rw [hsp, zero_add] at hsum
        exact hsum.trans hsym
      have hw0 : wBulk benchLam benchMu benchChi benchXi benchKappa 1
          (isHermitian_symGrad u0 x) benchM = 0 := by
        rw [wBulk_def, psiIsoPos_def, psiIsoNeg_def, inv1Pos_def, inv1Neg_def, inv2Pos_def,
          inv2Neg_def, inv1_def, inv2_def, hsp, hsn, hsym, Matrix.trace_zero, Matrix.zero_mul,
          Matrix.trace_zero, psiAniso_zero]
        simp [macaulayPos_eq_max]
      rw [totalPseudoEnergyDensity_def, hw0, zero_add, gammaTotal_one_unitGrad_eq]
      norm_num
    rw [setIntegral_congr_fun unitBall2D.isOpen.measurableSet hconst, setIntegral_const,
      smul_eq_mul, Measure.real_def]
    ring
  have hSumM : ∑ i : Fin 2, ∑ j : Fin 2, benchM i j = 1 := by
    rw [benchM_def, structuralTensor_def]
    norm_num [Fin.sum_univ_two, Matrix.vecMulVec_apply]
  have hvol : 0 < (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    rw [unitBall2D_coe]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hpos : 0 < benchGc * ((benchL / 2) *
      (2 + benchAlpha * ∑ i : Fin 2, ∑ j : Fin 2, benchM i j)) *
      (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    rw [hSumM, benchGc_def, benchL_def, benchAlpha_def]
    positivity
  refine ⟨h1, by rw [hUG, hC0, sub_zero], ?_⟩
  rw [← h1, hUG, hC0, sub_zero]
  exact hpos

/-- The literal phase-field weak residual printed inside Algorithm 1 (`\label{TableGL}`,
`sec3.tex:566–567`), which drops the factor `2` on `(1 - κ) d_{L+} H` and multiplies the three
fracture terms by `G_c` instead of `l` (deviating from `(L)₂` `\label{alLoc}` and
`\label{form_3_final}`):
`(1 - κ) ∫ d_{L+} H δd_L + G_c ∫ (1/l)(d_L - 1) δd_L + G_c ∫ l ∇d_L·∇δd_L +
G_c ∫ α l ∇d_L·M∇δd_L`. -/
def tableGLPhaseResidual {dim : ℕ} (l Gc alpha kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (H : EuclideanSpace ℝ (Fin dim) → ℝ) (dL vdL : TauCeti.W1p volume ΩL 2) : ℝ :=
  (1 - kappa) * ∫ x in (ΩL : Set _),
      macaulayPos (TauCeti.W1p.value dL x) * H x * TauCeti.W1p.value vdL x ∂volume +
    Gc * ∫ x in (ΩL : Set _), (1 / l) * (TauCeti.W1p.value dL x - 1) *
      TauCeti.W1p.value vdL x ∂volume +
    Gc * ∫ x in (ΩL : Set _), l * ⟪TauCeti.W1p.gradient dL x,
      TauCeti.W1p.gradient vdL x⟫_ℝ ∂volume +
    Gc * ∫ x in (ΩL : Set _), alpha * l * ⟪TauCeti.W1p.gradient dL x,
      M.toEuclideanLin (TauCeti.W1p.gradient vdL x)⟫_ℝ ∂volume

theorem tableGLPhaseResidual_def {dim : ℕ} (l Gc alpha kappa : ℝ)
    (M : Matrix (Fin dim) (Fin dim) ℝ) {ΩL : Opens (EuclideanSpace ℝ (Fin dim))}
    (H : EuclideanSpace ℝ (Fin dim) → ℝ) (dL vdL : TauCeti.W1p volume ΩL 2) :
    tableGLPhaseResidual l Gc alpha kappa M H dL vdL =
      (1 - kappa) * ∫ x in (ΩL : Set _),
          macaulayPos (TauCeti.W1p.value dL x) * H x * TauCeti.W1p.value vdL x ∂volume +
        Gc * ∫ x in (ΩL : Set _), (1 / l) * (TauCeti.W1p.value dL x - 1) *
          TauCeti.W1p.value vdL x ∂volume +
        Gc * ∫ x in (ΩL : Set _), l * ⟪TauCeti.W1p.gradient dL x,
          TauCeti.W1p.gradient vdL x⟫_ℝ ∂volume +
        Gc * ∫ x in (ΩL : Set _), alpha * l * ⟪TauCeti.W1p.gradient dL x,
          M.toEuclideanLin (TauCeti.W1p.gradient vdL x)⟫_ℝ ∂volume := by rfl

/-- **Erratum 5 counterexample (`sec3.tex:566–567`, `\label{TableGL}`)**:
On the nontrivial smooth-ball equilibrium `(u, d, H)` from `exists_smoothBall_strongForm_witness`
(`u(x) = (x₀, 0)`, `d ≡ c ∈ (0, 1)`, `H ≡ D₀ > 0`), the local weak form `localPhaseWeakForm` `(L)₂`
vanishes for all test functions `vd_L ∈ H¹(B₁)`, whereas `tableGLPhaseResidual` tested against
`vd_L ≡ 1` is strictly positive: `(1 - κ) c D₀ (1 - 2 G_c / l) |B₁| > 0`. -/
theorem erratum_tableGL_missing_factor :
    let E0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ E0.toEuclideanLin x
    let D0 : ℝ := crackDrivingForce benchLam benchMu benchChi benchXi benchL benchGc benchM u 0
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ D0
    let c : ℝ := 1 / (1 + 2 * (1 - benchKappa) * D0)
    have : Fact (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) :=
      ⟨by rw [unitBall2D_coe]; exact measure_ball_lt_top⟩
    let d : TauCeti.W1p volume unitBall2D 2 := TauCeti.W1p.const c
    let vd : TauCeti.W1p volume unitBall2D 2 := TauCeti.W1p.const 1
    (∀ vdL : TauCeti.W1p volume unitBall2D 2,
      localPhaseWeakForm benchL benchAlpha benchKappa benchM H d vdL = 0) ∧
    tableGLPhaseResidual benchL benchGc benchAlpha benchKappa benchM H d vd =
      (1 - benchKappa) * c * D0 * (1 - 2 * benchGc / benchL) *
        (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal ∧
    0 < tableGLPhaseResidual benchL benchGc benchAlpha benchKappa benchM H d vd := by
  intro E0 u D0 H c hBall d vd
  obtain ⟨hD0_pos, hc_pos, _, _, _, hweakP, _⟩ := exists_smoothBall_strongForm_witness
  have hloc : ∀ vdL : TauCeti.W1p volume unitBall2D 2,
      localPhaseWeakForm benchL benchAlpha benchKappa benchM H d vdL = 0 := by
    intro vdL
    have hHle : ∀ᵐ x ∂(volume.restrict (unitBall2D : Set _)), |H x| ≤ D0 :=
      ae_of_all _ fun _ ↦ by dsimp only [H]; rw [abs_of_pos hD0_pos]
    rw [localPhaseWeakForm_eq_phaseFieldResidualPos benchL benchAlpha benchKappa D0 benchM
      hBall.elim aestronglyMeasurable_const hHle d vdL]
    exact hweakP vdL
  have hd_val : TauCeti.W1p.value d =ᵐ[volume.restrict (unitBall2D : Set _)] fun _ ↦ c := by
    dsimp only [d]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have hd_grad : TauCeti.W1p.gradient d =ᵐ[volume.restrict (unitBall2D : Set _)] 0 := by
    dsimp only [d]; rw [TauCeti.W1p.gradient_const]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 _
  have hvd_val : TauCeti.W1p.value vd =ᵐ[volume.restrict (unitBall2D : Set _)] fun _ ↦ 1 := by
    dsimp only [vd]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
  have hmpos : macaulayPos c = c := by rw [macaulayPos_eq_max]; exact max_eq_left hc_pos.le
  have hT1 : (∫ x in (unitBall2D : Set _),
        macaulayPos (TauCeti.W1p.value d x) * H x * TauCeti.W1p.value vd x ∂volume) =
      c * D0 * (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    have hae : (fun x ↦ macaulayPos (TauCeti.W1p.value d x) * H x * TauCeti.W1p.value vd x) =ᵐ[
        volume.restrict (unitBall2D : Set _)] fun _ ↦ c * D0 := by
      filter_upwards [hd_val, hvd_val] with x hdx hvx
      rw [hdx, hvx, hmpos]
      dsimp only [H]
      ring
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def]
    ring
  have hT2 : (∫ x in (unitBall2D : Set _),
        (1 / benchL) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x ∂volume) =
      ((1 / benchL) * (c - 1)) *
        (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    have hae : (fun x ↦ (1 / benchL) * (TauCeti.W1p.value d x - 1) * TauCeti.W1p.value vd x) =ᵐ[
        volume.restrict (unitBall2D : Set _)] fun _ ↦ (1 / benchL) * (c - 1) := by
      filter_upwards [hd_val, hvd_val] with x hdx hvx
      rw [hdx, hvx]; ring
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def]
    ring
  have hT3 : (∫ x in (unitBall2D : Set _), benchL * ⟪TauCeti.W1p.gradient d x,
        TauCeti.W1p.gradient vd x⟫_ℝ ∂volume) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hd_grad] with x hg
    simp only [hg, Pi.zero_apply, inner_zero_left, mul_zero]
  have hT4 : (∫ x in (unitBall2D : Set _), benchAlpha * benchL * ⟪TauCeti.W1p.gradient d x,
        benchM.toEuclideanLin (TauCeti.W1p.gradient vd x)⟫_ℝ ∂volume) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hd_grad] with x hg
    simp only [hg, Pi.zero_apply, inner_zero_left, mul_zero]
  have hcm1 : c - 1 = -(2 * (1 - benchKappa) * D0 * c) := by
    dsimp only [c]
    have hden : 1 + 2 * (1 - benchKappa) * D0 ≠ 0 := by
      have hk : 0 < 1 - benchKappa := by rw [benchKappa_def]; norm_num
      positivity
    field_simp [hden]
    ring
  have hEq : tableGLPhaseResidual benchL benchGc benchAlpha benchKappa benchM H d vd =
      (1 - benchKappa) * c * D0 * (1 - 2 * benchGc / benchL) *
        (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    rw [tableGLPhaseResidual_def, hT1, hT2, hT3, hT4, hcm1]
    have hl_ne : benchL ≠ 0 := by rw [benchL_def]; norm_num
    field_simp [hl_ne]
    ring
  have hvol : 0 < (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    rw [unitBall2D_coe]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hfac : 0 < 1 - 2 * benchGc / benchL := by
    rw [benchGc_def, benchL_def]; norm_num
  have hk : 0 < 1 - benchKappa := by rw [benchKappa_def]; norm_num
  refine ⟨hloc, hEq, ?_⟩
  rw [hEq]
  positivity

end Section3Errata

/-! ### 4. End-to-End Concentric Smooth-Ball Global-Local Witness -/

section GlobalLocalWitness

/-- Outer smooth disk `B(0, 2) ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def outerBall2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 2, Metric.isOpen_ball⟩

theorem outerBall2D_coe :
    (outerBall2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 2 := by rfl

/-- Open complementary annulus `B(0, 2) \ \overline{B}(0, 1) ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def annulus2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 2 \ Metric.closedBall 0 1,
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall⟩

theorem annulus2D_coe :
    (annulus2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 2 \ Metric.closedBall 0 1 := by
  rfl

/-- Smooth global defining function `ρ₂(x) = (4 - ‖x‖²) / 4` for `outerBall2D` (`B(0, 2)`), with
outward unit normal `n = -∇ρ₂ = x / 2` on `∂B(0, 2)`. -/
def outerBallDefiningFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 - ‖x‖ ^ 2) / 4

theorem outerBallDefiningFn_def (x : EuclideanSpace ℝ (Fin 2)) :
    outerBallDefiningFn x = (4 - ‖x‖ ^ 2) / 4 := by rfl

private lemma isSmoothBoundedDomain_outerBall2D :
    TauCeti.PDE.IsSmoothBoundedDomain (outerBall2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  TauCeti.PDE.isSmoothBoundedDomain_ball 0 (by norm_num)

private lemma contDiff_outerBallDefiningFn : ContDiff ℝ ∞ outerBallDefiningFn := by
  have hfn : outerBallDefiningFn = fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 - ⟪x, x⟫_ℝ) / 4 := by
    ext x; rw [outerBallDefiningFn_def, real_inner_self_eq_norm_sq]
  rw [hfn]
  exact (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).div_const 4

private lemma outerBallDefiningFn_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (outerBall2D : Set (EuclideanSpace ℝ (Fin 2)))) : 0 < outerBallDefiningFn x := by
  have hlt : ‖x‖ < 2 := by simpa [outerBall2D_coe, Metric.mem_ball, dist_zero_right] using hx
  have hsq : ‖x‖ ^ 2 < 4 := by nlinarith [norm_nonneg x]
  rw [outerBallDefiningFn_def]
  linarith

private lemma norm_eq_two_of_mem_frontier_outerBall2D {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (outerBall2D : Set (EuclideanSpace ℝ (Fin 2)))) : ‖x‖ = 2 := by
  have hcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
    Metric.closure_ball_subset_closedBall hx.1
  have hno : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    simpa [outerBall2D_coe, Metric.isOpen_ball.interior_eq] using hx.2
  have hle : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl
  have hge : 2 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hno
  exact le_antisymm hle hge

private lemma outerBallDefiningFn_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (outerBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :
    outerBallDefiningFn x = 0 := by
  rw [outerBallDefiningFn_def, norm_eq_two_of_mem_frontier_outerBall2D hx]
  ring

private lemma gradient_outerBallDefiningFn (x : EuclideanSpace ℝ (Fin 2)) :
    gradient outerBallDefiningFn x = -(1 / 2 : ℝ) • x := by
  have hfn : outerBallDefiningFn =
      (1 / 4 : ℝ) • ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (4 : ℝ)) - fun y ↦ ⟪y, y⟫_ℝ) := by
    ext y
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, outerBallDefiningFn_def,
      real_inner_self_eq_norm_sq]
    ring
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
    ext y; simp [smul_eq_mul, real_inner_comm]; ring
  have hfd : HasFDerivAt outerBallDefiningFn
      (-(1 / 2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    rw [hfn]
    refine (((hasFDerivAt_const (4 : ℝ) x).sub hd).const_smul (1 / 4 : ℝ)).congr_fderiv ?_
    ext y; simp; ring
  rw [gradient, hfd.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply]

private lemma norm_gradient_outerBallDefiningFn_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (outerBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖gradient outerBallDefiningFn x‖ = 1 := by
  rw [gradient_outerBallDefiningFn, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by norm_num), norm_eq_two_of_mem_frontier_outerBall2D hx]
  norm_num

/-- **End-to-end concentric smooth-ball Global-Local witness**:
instantiates `Ω_G = B(0, 2)`, `Ω_C = B(0, 2) \ \overline{B}(0, 1)`, `Ω_F = B(0, 1)`, `Ω_L = B(0, 1)`
with transverse fiber `M_⊥ = e₂ ⊗ e₂`, uniaxial compressive strain `u(x) = (-x₀, 0)`, local
history `H ≡ 1`, nontrivial local phase field `d_L ≡ c ∈ (0, 1)`, interface multipliers
`λ_F = λ_L = -λ_C` on `∂B(0, 1)`, and outer boundary traction `τ̄ = σ₀ · (x / 2)` on `∂B(0, 2)`,
simultaneously verifying:
1. the unit-sphere partition null condition `vol(B(0, 2) \ (Ω_C ∪ B(0, 1))) = 0` via
   `Measure.addHaar_sphere`,
2. genuine simultaneous vanishing of `(G₂)` (`fictitiousMultiplierWeakForm = 0`), `(G)`
   (`globalWeakForm = 0`), and `(G₁)` (`globalPartitionedWeakForm = 0`) for every `C¹` test
   displacement `du_G` against the nonzero boundary traction `τ̄` on `∂B(0, 2)`,
3. `(L)₁` and `(L)₂` (`localMechWeakForm = 0`, `localPhaseWeakForm = 0`),
4. positive rescaled `globalCrackLengthScale` and nontrivial `L²(Γ)` coupling (`uΓ ≠ 0`,
   `lamL_lp ≠ 0`, `IsCoupledState uΓ uΓ uΓ lamC_lp lamL_lp` on `∂B(0, 1)`), and
5. Appendix B Remark B.1 recovery (`eulerLagrangeMech = 0` on `B(0, 2)` via
   `remark_B1_singleScale_mech_equiv_of_isCoupledState`). -/
theorem exists_smoothBall_globalLocal_witness :
    let E0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
    let Mperp : Matrix (Fin 2) (Fin 2) ℝ := structuralTensor ![0, 1]
    let uG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ E0.toEuclideanLin x
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let c : ℝ := homogeneousPhaseField benchKappa 1
    have : Fact (volume (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) :=
      ⟨by rw [unitBall2D_coe]; exact measure_ball_lt_top⟩
    have : Fact (volume (outerBall2D : Set (EuclideanSpace ℝ (Fin 2))) < ⊤) :=
      ⟨by rw [outerBall2D_coe]; exact measure_ball_lt_top⟩
    let dL : TauCeti.W1p volume unitBall2D 2 := TauCeti.W1p.const c
    let μΓ : Measure (EuclideanSpace ℝ (Fin 2)) := TauCeti.PDE.surfaceMeasure (unitBall2D : Set _)
    let μNG : Measure (EuclideanSpace ℝ (Fin 2)) :=
      TauCeti.PDE.surfaceMeasure (outerBall2D : Set _)
    let σ0 : Matrix (Fin 2) (Fin 2) ℝ :=
      sigmaTotal benchLam benchMu benchChi benchXi benchKappa 1 (isHermitian_symGrad uG 0) Mperp
    let τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      σ0.toEuclideanLin (-gradient outerBallDefiningFn x)
    let lamF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      σ0.toEuclideanLin (-gradient ballDefiningFn x)
    let lamL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := lamF
    let lamC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -lamL x
    0 < c ∧ c < 1 ∧
    volume ((outerBall2D : Set (EuclideanSpace ℝ (Fin 2))) \
      ((annulus2D : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) = 0 ∧
    (∀ duG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 1 duG →
      fictitiousMultiplierWeakForm benchLam benchMu benchChi benchXi benchKappa Mperp
        unitBall2D μΓ lamF uG duG = 0 ∧
      globalWeakForm benchLam benchMu benchChi benchXi benchKappa Mperp outerBall2D unitBall2D
        μΓ μNG τ lamC uG duG = 0 ∧
      globalPartitionedWeakForm benchLam benchMu benchChi benchXi benchKappa Mperp outerBall2D
        μΓ μNG τ lamF lamC uG duG = 0) ∧
    (∀ duL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 1 duL →
      localMechWeakForm benchLam benchMu benchChi benchXi benchKappa Mperp unitBall2D
        μΓ lamL uG duL dL = 0) ∧
    (∀ vdL : TauCeti.W1p volume unitBall2D 2,
      localPhaseWeakForm benchL benchAlpha benchKappa Mperp H dL vdL = 0) ∧
    (0 < globalCrackLengthScale benchL (2 * (1 / 20)) (1 / 20)) ∧
    ∃ uΓ lamC_lp lamL_lp : Lp (EuclideanSpace ℝ (Fin 2)) 2 μΓ,
      uΓ ≠ 0 ∧ lamL_lp ≠ 0 ∧
      (uΓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μΓ] uG ∧
      (lamL_lp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μΓ] lamL ∧
      (lamC_lp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μΓ] lamC ∧
      IsCoupledState uΓ uΓ uΓ lamC_lp lamL_lp ∧
      (∀ du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 1 du →
        eulerLagrangeMech benchLam benchMu benchChi benchXi benchKappa Mperp outerBall2D μNG τ
          uG du (TauCeti.W1p.const 1) = 0) := by
  intro E0 Mperp uG H c hBall hOuter dL μΓ μNG σ0 τ lamF lamL lamC
  have hc_pos : 0 < c := (homogeneousPhaseField_bounds (kappa := benchKappa) (H := 1)
    (by rw [benchKappa_def]; norm_num) zero_le_one).1
  have hc_lt : c < 1 := by
    dsimp only [c]; rw [homogeneousPhaseField_def, benchKappa_def]; norm_num
  have hNull : volume ((outerBall2D : Set (EuclideanSpace ℝ (Fin 2))) \
      ((annulus2D : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))))) = 0 := by
    have hsub : (outerBall2D : Set (EuclideanSpace ℝ (Fin 2))) \
        ((annulus2D : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro x hx
      rcases hx with ⟨hxG, hxnot⟩
      have hx_notA : x ∉ (annulus2D : Set _) := fun h ↦ hxnot (Or.inl h)
      have hx_notB : x ∉ (unitBall2D : Set _) := fun h ↦ hxnot (Or.inr h)
      rw [annulus2D_coe, Set.mem_sdiff] at hx_notA
      rw [outerBall2D_coe] at hxG
      have hcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        by_contra hnc; exact hx_notA ⟨hxG, hnc⟩
      rw [unitBall2D_coe, Metric.mem_ball] at hx_notB
      rw [Metric.mem_closedBall] at hcl
      rw [Metric.mem_sphere]
      exact le_antisymm hcl (le_of_not_gt hx_notB)
    exact measure_mono_null hsub (MeasureTheory.Measure.addHaar_sphere volume 0 1)
  have hsym0 : symGrad uG 0 = E0 := by
    have hu_aff : uG = fun y ↦ E0.toEuclideanLin y + 0 := funext fun y ↦ (add_zero _).symm
    rw [symGrad_def, hu_aff, Matrix.deformationMatrix_affine E0 0 0]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.infinitesimalStrain_apply, E0]
  have hsym_eq : ∀ x, symGrad uG x = E0 := fun x ↦ by
    have hu_aff : uG = fun y ↦ E0.toEuclideanLin y + 0 := funext fun y ↦ (add_zero _).symm
    have hdm : ∀ y, Matrix.deformationMatrix uG y = E0 := fun y ↦ by
      rw [hu_aff]; exact Matrix.deformationMatrix_affine E0 0 y
    rw [symGrad_def, hdm x]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.infinitesimalStrain_apply, E0]
  have hneg0 : strainNeg (isHermitian_symGrad uG 0) = E0 := by
    have hH : (Matrix.diagonal ![-1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
      rw [isHermitian_iff_isSymm]; exact Matrix.isSymm_diagonal _
    have hpos : strainPos (isHermitian_symGrad uG 0) = 0 := by
      have heq : (isHermitian_symGrad uG 0).posSemidefPart = hH.posSemidefPart := by
        simp only [Matrix.IsHermitian.posSemidefPart_eq_cfc, hsym0, E0]
      rw [strainPos_def, heq, hH.posSemidefPart_diagonal ![-1, 0]]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have hsum := strainPos_add_strainNeg (isHermitian_symGrad uG 0)
    rw [hpos, zero_add] at hsum
    exact hsum.trans hsym0
  have hpos_all : ∀ x, strainPos (isHermitian_symGrad uG x) = 0 := fun x ↦ by
    have hpos0 : strainPos (isHermitian_symGrad uG 0) = 0 := by
      have hsum := strainPos_add_strainNeg (isHermitian_symGrad uG 0)
      rw [hneg0] at hsum; exact add_right_cancel (hsum.trans (hsym0.trans (zero_add E0).symm))
    simp only [strainPos_def, Matrix.IsHermitian.posSemidefPart_eq_cfc, hsym_eq x, ← hsym0]
      at hpos0 ⊢
    exact hpos0
  have hneg_all : ∀ x, strainNeg (isHermitian_symGrad uG x) = E0 := fun x ↦ by
    have hsum := strainPos_add_strainNeg (isHermitian_symGrad uG x)
    rw [hpos_all x, zero_add] at hsum
    exact hsum.trans (hsym_eq x)
  have hσ_eq : ∀ dv x, sigmaTotal benchLam benchMu benchChi benchXi benchKappa dv
      (isHermitian_symGrad uG x) Mperp = σ0 := fun dv x ↦ by
    have h1 : ∀ dv' y, sigmaTotal benchLam benchMu benchChi benchXi benchKappa dv'
        (isHermitian_symGrad uG y) Mperp =
        sigmaIsoNeg benchLam benchMu (isHermitian_symGrad uG 0) := fun dv' y ↦ by
      rw [sigmaTotal_def, sigmaIsoPos_def, sigmaAniso_def, hpos_all y]
      simp only [hsym_eq y, inv1Pos_def, inv1_def, inv4_def]
      have htr0 : (E0 * Mperp).trace = 0 := by
        simp [E0, Mperp, structuralTensor_def, Matrix.trace, Fin.sum_univ_two]
      have hE0M : E0 * Mperp + Mperp * E0 = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E0, Mperp, structuralTensor_def, Matrix.mul_apply, Fin.sum_univ_two]
      have htrp : E0.trace = -1 := by simp [E0, Matrix.trace, Fin.sum_univ_two]
      rw [htrp, htr0, hE0M]
      simp only [macaulayPos_eq_max, mul_zero, zero_smul, add_zero, smul_zero]
      norm_num
      rw [sigmaIsoNeg_def, sigmaIsoNeg_def, inv1Neg_def, inv1Neg_def, inv1_def, inv1_def,
        hneg_all y, hneg0, hsym_eq y, hsym0]
    dsimp only [σ0]
    rw [h1 dv x, h1 1 0]
  have hMperp_symm : Mperp.IsSymm := isSymm_structuralTensor ![0, 1]
  have hσ0_symm : σ0.IsSymm :=
    isSymm_sigmaTotal benchLam benchMu benchChi benchXi benchKappa 1
      (isHermitian_symGrad uG 0) hMperp_symm
  have hσ0_cd : ∀ i j, ContDiff ℝ 1 fun _ : EuclideanSpace ℝ (Fin 2) ↦ σ0 i j :=
    fun _ _ ↦ contDiff_const
  have hdiv0 : ∀ x : EuclideanSpace ℝ (Fin 2), -divSigma (fun _ ↦ σ0) x = 0 := fun x ↦ by
    apply WithLp.ofLp_injective 2; ext i
    have hrow_const : stressRow (fun _ ↦ σ0) i = fun _ ↦ stressRow (fun _ ↦ σ0) i 0 := by
      ext y j; simp [stressRow_apply]
    rw [PiLp.neg_apply, PiLp.zero_apply, divSigma_apply, hrow_const,
      TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const _)]
    refine neg_eq_zero.mpr (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [(hasFDerivAt_const _ x).fderiv]; rfl
  have hgg_unit : ∀ du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 1 du →
      (∫ x in (unitBall2D : Set _), (σ0 * symGrad du x).trace ∂volume) =
        ∫ x, ⟪lamF x, du x⟫_ℝ ∂μΓ := by
    intro du hdu
    have hgg := gaussGreen_stress_symGrad (by decide) isSmoothBoundedDomain_unitBall2D
      contDiff_ballDefiningFn (fun _ hx ↦ ballDefiningFn_pos hx)
      (fun _ hx ↦ ballDefiningFn_zero hx)
      (fun _ hx ↦ norm_gradient_ballDefiningFn_frontier hx) hσ0_cd (fun _ ↦ hσ0_symm) hdu
    have hv0 : (∫ x in (unitBall2D : Set _), ⟪-divSigma (fun _ ↦ σ0) x, du x⟫_ℝ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by rw [hdiv0 x, inner_zero_left]
    rw [hv0, zero_add] at hgg
    exact hgg
  have hgg_outer : ∀ du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 1 du →
      (∫ x in (outerBall2D : Set _), (σ0 * symGrad du x).trace ∂volume) =
        ∫ x, ⟪τ x, du x⟫_ℝ ∂μNG := by
    intro du hdu
    have hgg := gaussGreen_stress_symGrad (by decide) isSmoothBoundedDomain_outerBall2D
      contDiff_outerBallDefiningFn (fun _ hx ↦ outerBallDefiningFn_pos hx)
      (fun _ hx ↦ outerBallDefiningFn_zero hx)
      (fun _ hx ↦ norm_gradient_outerBallDefiningFn_frontier hx) hσ0_cd (fun _ ↦ hσ0_symm) hdu
    have hv0 : (∫ x in (outerBall2D : Set _), ⟪-divSigma (fun _ ↦ σ0) x, du x⟫_ℝ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by rw [hdiv0 x, inner_zero_left]
    rw [hv0, zero_add] at hgg
    exact hgg
  refine ⟨hc_pos, hc_lt, hNull, fun duG hduG ↦ ?_, fun duL hduL ↦ ?_, fun vdL ↦ ?_,
    globalCrackLengthScale_pos (by rw [benchL_def]; norm_num) (by norm_num) (by norm_num), ?_⟩
  · have hG2 : fictitiousMultiplierWeakForm benchLam benchMu benchChi benchXi benchKappa Mperp
        unitBall2D μΓ lamF uG duG = 0 := by
      rw [fictitiousMultiplierWeakForm_def]
      have hvol : (∫ x in (unitBall2D : Set _), (sigmaTotal benchLam benchMu benchChi benchXi
          benchKappa 1 (isHermitian_symGrad uG x) Mperp * symGrad duG x).trace ∂volume) =
          ∫ x in (unitBall2D : Set _), (σ0 * symGrad duG x).trace ∂volume :=
        setIntegral_congr_fun unitBall2D.isOpen.measurableSet fun x _ ↦ by rw [hσ_eq 1 x]
      rw [hvol, hgg_unit duG hduG, sub_self]
    have hG : globalWeakForm benchLam benchMu benchChi benchXi benchKappa Mperp outerBall2D
        unitBall2D μΓ μNG τ lamC uG duG = 0 := by
      rw [globalWeakForm_def]
      have hvG : (∫ x in (outerBall2D : Set _), (sigmaTotal benchLam benchMu benchChi benchXi
          benchKappa 1 (isHermitian_symGrad uG x) Mperp * symGrad duG x).trace ∂volume) =
          ∫ x in (outerBall2D : Set _), (σ0 * symGrad duG x).trace ∂volume :=
        setIntegral_congr_fun outerBall2D.isOpen.measurableSet fun x _ ↦ by rw [hσ_eq 1 x]
      have hvF : (∫ x in (unitBall2D : Set _), (sigmaTotal benchLam benchMu benchChi benchXi
          benchKappa 1 (isHermitian_symGrad uG x) Mperp * symGrad duG x).trace ∂volume) =
          ∫ x in (unitBall2D : Set _), (σ0 * symGrad duG x).trace ∂volume :=
        setIntegral_congr_fun unitBall2D.isOpen.measurableSet fun x _ ↦ by rw [hσ_eq 1 x]
      have hlamC_int : ∫ x, ⟪lamC x, duG x⟫_ℝ ∂μΓ = -∫ x, ⟪lamF x, duG x⟫_ℝ ∂μΓ := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [lamC, lamL]; rw [inner_neg_left]
      rw [hvG, hvF, hgg_outer duG hduG, hgg_unit duG hduG, hlamC_int]
      ring
    exact ⟨hG2, hG, (globalWeakForm_iff_globalPartitionedWeakForm benchLam benchMu benchChi benchXi
      benchKappa Mperp outerBall2D unitBall2D μΓ μNG τ lamF lamC uG duG hG2).mp hG⟩
  · rw [localMechWeakForm_def]
    have hd_val : TauCeti.W1p.value dL =ᵐ[volume.restrict (unitBall2D : Set _)] fun _ ↦ c := by
      dsimp only [dL]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
    have hvol : (∫ x in (unitBall2D : Set _), (sigmaTotal benchLam benchMu benchChi benchXi
        benchKappa (TauCeti.W1p.value dL x) (isHermitian_symGrad uG x) Mperp *
        symGrad duL x).trace ∂volume) =
        ∫ x in (unitBall2D : Set _), (σ0 * symGrad duL x).trace ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hd_val] with x hx; rw [hx, hσ_eq c x]
    rw [hvol, hgg_unit duL hduL, sub_self]
  · have hHle : ∀ᵐ x ∂(volume.restrict (unitBall2D : Set _)), |H x| ≤ 1 :=
      ae_of_all _ fun _ ↦ by simp [H]
    rw [localPhaseWeakForm_eq_phaseFieldResidualPos benchL benchAlpha benchKappa 1 Mperp
      (H := H) hBall.elim aestronglyMeasurable_const hHle dL vdL]
    have h1 := globalCrack_const_eq_homogeneousPhaseField (lL := benchL) (hG := 1) (hL := 1)
      (alpha := benchAlpha) (M := Mperp) (kappa := benchKappa) (H0 := 1) hBall.elim
      (by rw [benchKappa_def]; norm_num) zero_le_one vdL
    rw [globalCrackPhaseFieldResidual_def, globalCrackLengthScale_def] at h1
    simpa only [div_one, mul_one] using h1
  · have hfin : IsFiniteMeasure μΓ :=
      TauCeti.PDE.isFiniteMeasure_surfaceMeasure (by decide) isSmoothBoundedDomain_unitBall2D
    have hcpt : IsCompact (frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isSmoothBoundedDomain_unitBall2D.isCompact_closure.of_isClosed_subset isClosed_frontier
        frontier_subset_closure
    have hfr := TauCeti.PDE.ae_surfaceMeasure_frontier
      (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))
    have huCont : Continuous uG := (E0.toEuclideanLin.toContinuousLinearMap).continuous
    have hMemU : MemLp uG 2 μΓ := by
      obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn huCont.continuousOn
      refine MemLp.of_bound huCont.aestronglyMeasurable C ?_
      filter_upwards [hfr] with x hx; exact hC x hx
    have hgradρ : Continuous (gradient ballDefiningFn) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (contDiff_ballDefiningFn.continuous_fderiv (by simp))
    have hlamLCont : Continuous lamL :=
      σ0.toEuclideanLin.toContinuousLinearMap.continuous.comp hgradρ.neg
    have hMemL : MemLp lamL 2 μΓ := by
      obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hlamLCont.continuousOn
      refine MemLp.of_bound hlamLCont.aestronglyMeasurable C ?_
      filter_upwards [hfr] with x hx; exact hC x hx
    let uΓ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μΓ := hMemU.toLp uG
    let lamL_lp : Lp (EuclideanSpace ℝ (Fin 2)) 2 μΓ := hMemL.toLp lamL
    let lamC_lp : Lp (EuclideanSpace ℝ (Fin 2)) 2 μΓ := -lamL_lp
    have hx0_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [unitBall2D_coe, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num),
        Metric.mem_sphere, dist_zero_right]
      simp
    have hx0_ne : ∀ y ∈ Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 2 : ℝ),
        uG y ≠ 0 ∧ lamL y ≠ 0 := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy0_lt : y.ofLp 0 < -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) < y.ofLp 0 := by
        have hcomp : |y.ofLp 0 - 1| ≤ ‖y - EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := by
          simpa [PiLp.sub_apply, PiLp.ofLp_single] using
            PiLp.norm_apply_le (p := 2) (y - EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
        exact Or.inr (by linarith [(abs_lt.mp (hcomp.trans_lt hy)).1])
      have hy0_pos : (1 / 2 : ℝ) < y.ofLp 0 := hy0_lt.resolve_left (by
        have hcomp : |y.ofLp 0 - 1| ≤ ‖y - EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := by
          simpa [PiLp.sub_apply, PiLp.ofLp_single] using
            PiLp.norm_apply_le (p := 2) (y - EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
        linarith [(abs_lt.mp (hcomp.trans_lt hy)).1])
      have hu_ne : uG y ≠ 0 := by
        intro hu0
        have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hu0
        simp [uG, E0, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two] at h0
        linarith
      have hlam_ne : lamL y ≠ 0 := by
        intro hl0
        have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hl0
        simp only [lamL, lamF, gradient_ballDefiningFn, neg_neg, σ0, sigmaTotal_def,
          sigmaIsoPos_def, sigmaIsoNeg_def, sigmaAniso_def, hneg0, hsym0, inv1Pos_def,
          inv1Neg_def, inv1_def, inv4_def, Matrix.toLpLin_apply, mulVec, dotProduct,
          Fin.sum_univ_two, PiLp.zero_apply] at h0
        have hpos0' : strainPos (isHermitian_symGrad uG 0) = 0 := hpos_all 0
        rw [hpos0'] at h0
        simp only [E0, Mperp, structuralTensor_def, Matrix.trace, Fin.sum_univ_two,
          macaulayPos_eq_max, macaulayNeg_eq_min, benchLam_def, benchMu_def, benchChi_def,
          benchXi_def] at h0
        norm_num at h0
        linarith
      exact ⟨hu_ne, hlam_ne⟩
    have hball_pos : 0 < μΓ (Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 2 : ℝ)) :=
      TauCeti.PDE.surfaceMeasure_ball_pos (by decide) isSmoothBoundedDomain_unitBall2D hx0_mem
        (by norm_num)
    have hCoup : IsCoupledState uΓ uΓ uΓ lamC_lp lamL_lp := by
      rw [isCoupledState_iff_eq]; exact ⟨neg_add_cancel _, rfl, rfl⟩
    have hlamC_ae :
        (lamC_lp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μΓ] lamC := by
      filter_upwards [Lp.coeFn_neg lamL_lp, hMemL.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.neg_apply, hx2]
    refine ⟨uΓ, lamC_lp, lamL_lp, ?_, ?_, hMemU.coeFn_toLp, hMemL.coeFn_toLp, hlamC_ae, hCoup,
      fun du hdu ↦ ?_⟩
    · intro h0
      have hz : (uΓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μΓ] 0 := by
        rw [h0]; exact Lp.coeFn_zero _ 2 μΓ
      exact hball_pos.ne' (measure_mono_null (fun y hy ↦ (hx0_ne y hy).1)
        (ae_iff.mp (hMemU.coeFn_toLp.symm.trans hz)))
    · intro h0
      have hz : (lamL_lp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μΓ] 0 := by
        rw [h0]; exact Lp.coeFn_zero _ 2 μΓ
      exact hball_pos.ne' (measure_mono_null (fun y hy ↦ (hx0_ne y hy).2)
        (ae_iff.mp (hMemL.coeFn_toLp.symm.trans hz)))
    · have hMemDu : MemLp du 2 μΓ := by
        obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hdu.continuous.continuousOn
        refine MemLp.of_bound hdu.continuous.aestronglyMeasurable C ?_
        filter_upwards [hfr] with x hx; exact hC x hx
      let duΓ : Lp (EuclideanSpace ℝ (Fin 2)) 2 μΓ := hMemDu.toLp du
      have hΩAG : annulus2D ≤ outerBall2D := fun _ hx ↦ hx.1
      have hΩBG : unitBall2D ≤ outerBall2D := fun x hx ↦ by
        change x ∈ (unitBall2D : Set _) at hx
        rw [unitBall2D_coe, Metric.mem_ball] at hx
        change x ∈ (outerBall2D : Set _)
        rw [outerBall2D_coe, Metric.mem_ball]; linarith
      have hDisjAB : Disjoint (annulus2D : Set (EuclideanSpace ℝ (Fin 2)))
          (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) :=
        Set.disjoint_left.mpr fun x hxA hxB ↦
          hxA.2 (Metric.ball_subset_closedBall (by simpa [unitBall2D_coe] using hxB))
      have hGlob0 : globalWeakForm benchLam benchMu benchChi benchXi benchKappa Mperp outerBall2D
          unitBall2D μΓ μNG τ lamC uG du = 0 := by
        rw [globalWeakForm_def]
        have hvG : (∫ x in (outerBall2D : Set _), (sigmaTotal benchLam benchMu benchChi benchXi
            benchKappa 1 (isHermitian_symGrad uG x) Mperp * symGrad du x).trace ∂volume) =
            ∫ x in (outerBall2D : Set _), (σ0 * symGrad du x).trace ∂volume :=
          setIntegral_congr_fun outerBall2D.isOpen.measurableSet fun x _ ↦ by rw [hσ_eq 1 x]
        have hvF : (∫ x in (unitBall2D : Set _), (sigmaTotal benchLam benchMu benchChi benchXi
            benchKappa 1 (isHermitian_symGrad uG x) Mperp * symGrad du x).trace ∂volume) =
            ∫ x in (unitBall2D : Set _), (σ0 * symGrad du x).trace ∂volume :=
          setIntegral_congr_fun unitBall2D.isOpen.measurableSet fun x _ ↦ by rw [hσ_eq 1 x]
        have hlamC_int : ∫ x, ⟪lamC x, du x⟫_ℝ ∂μΓ = -∫ x, ⟪lamF x, du x⟫_ℝ ∂μΓ := by
          rw [← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only [lamC, lamL]; rw [inner_neg_left]
        rw [hvG, hvF, hgg_outer du hdu, hgg_unit du hdu, hlamC_int]; ring
      have hLoc0 : localMechWeakForm benchLam benchMu benchChi benchXi benchKappa Mperp unitBall2D
          μΓ lamL uG du (TauCeti.W1p.restrictL hΩBG
            (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume outerBall2D 2)) = 0 := by
        rw [localMechWeakForm_def]
        have hvol : (∫ x in (unitBall2D : Set _), (sigmaTotal benchLam benchMu benchChi benchXi
            benchKappa (TauCeti.W1p.value (TauCeti.W1p.restrictL hΩBG
              (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume outerBall2D 2)) x)
            (isHermitian_symGrad uG x) Mperp * symGrad du x).trace ∂volume) =
            ∫ x in (unitBall2D : Set _), (σ0 * symGrad du x).trace ∂volume := by
          refine setIntegral_congr_fun unitBall2D.isOpen.measurableSet fun x _ ↦ ?_
          rw [hσ_eq _ x]
        rw [hvol, hgg_unit du hdu, sub_self]
      have hInt : ∀ V : Opens (EuclideanSpace ℝ (Fin 2)), IsCompact (closure (V : Set _)) →
          ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f → IntegrableOn f (V : Set _) volume :=
        fun _ hV _ hf ↦ (hf.continuousOn.integrableOn_compact hV).mono_set subset_closure
      have hdu_sym : Continuous (symGrad du) := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        have hdm : ∀ a b : Fin 2, Continuous (fun x ↦ Matrix.deformationMatrix du x a b) :=
          fun a b ↦ by
            have heq : (fun x ↦ Matrix.deformationMatrix du x a b) = fun x ↦
                (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
                  (fderiv ℝ du x (EuclideanSpace.single b (1 : ℝ))) := by
              ext x
              have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp a)
                (Matrix.deformationMatrix_mulVec du x (EuclideanSpace.single b (1 : ℝ)))
              simpa [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.ofLp_single] using hm
            rw [heq]
            exact (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
              ((hdu.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        simp_rw [symGrad_def, Matrix.infinitesimalStrain_apply]
        exact continuous_const.mul ((hdm i j).add (hdm j i))
      have htr_cont : ∀ S : Matrix (Fin 2) (Fin 2) ℝ,
          Continuous fun x ↦ (S * symGrad du x).trace := fun S ↦ by
        simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((continuous_apply i).comp ((continuous_apply j).comp hdu_sym))
      let dG1 : TauCeti.W1p volume outerBall2D 2 := TauCeti.W1p.const 1
      have hd1_val : TauCeti.W1p.value dG1 =ᵐ[volume.restrict (outerBall2D : Set _)]
          fun _ ↦ (1 : ℝ) := by
        dsimp only [dG1]; rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ _
      have hd1_ann : ∀ᵐ x ∂(volume.restrict (annulus2D : Set _)),
          TauCeti.W1p.value dG1 x = 1 := ae_restrict_of_ae_restrict_of_subset hΩAG hd1_val
      have hNegInt : ∀ V : Opens (EuclideanSpace ℝ (Fin 2)), V ≤ outerBall2D →
          IntegrableOn (fun x ↦
            (sigmaIsoNeg benchLam benchMu (isHermitian_symGrad uG x) * symGrad du x).trace)
            (V : Set _) volume := by
        intro V hV
        have hEq : (fun x ↦ (sigmaIsoNeg benchLam benchMu (isHermitian_symGrad uG x) *
            symGrad du x).trace) =
            fun x ↦ (sigmaIsoNeg benchLam benchMu (isHermitian_symGrad uG 0) *
              symGrad du x).trace := by
          ext x
          rw [sigmaIsoNeg_def, sigmaIsoNeg_def, inv1Neg_def, inv1Neg_def, inv1_def, inv1_def,
            hneg_all x, hneg0, hsym_eq x, hsym0]
        rw [hEq]
        exact hInt V (isSmoothBoundedDomain_outerBall2D.isCompact_closure.of_isClosed_subset
          isClosed_closure (closure_mono hV)) _ (htr_cont _)
      have hPosZero : ∀ V : Opens (EuclideanSpace ℝ (Fin 2)),
          IntegrableOn (fun x ↦ degradation benchKappa
            (TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume outerBall2D 2) x) *
            (sigmaIsoPos benchLam benchMu (isHermitian_symGrad uG x) * symGrad du x).trace)
            (V : Set _) volume := by
        intro V
        have h0 : (fun x ↦ degradation benchKappa
            (TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume outerBall2D 2) x) *
            (sigmaIsoPos benchLam benchMu (isHermitian_symGrad uG x) * symGrad du x).trace) =
            fun _ ↦ 0 := by
          ext x; rw [sigmaIsoPos_def, hpos_all x, inv1Pos_def, inv1_def, hsym_eq x]
          have htr_le : E0.trace ≤ 0 := by simp [E0, Matrix.trace, Fin.sum_univ_two]
          simp [macaulayPos_eq_max, max_eq_right htr_le]
        rw [h0]; exact integrableOn_zero
      have hAnisoZero : ∀ V : Opens (EuclideanSpace ℝ (Fin 2)),
          IntegrableOn (fun x ↦ degradation benchKappa
            (TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume outerBall2D 2) x) *
            (sigmaAniso benchChi benchXi (symGrad uG x) Mperp * symGrad du x).trace)
            (V : Set _) volume := by
        intro V
        have h0 : (fun x ↦ degradation benchKappa
            (TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume outerBall2D 2) x) *
            (sigmaAniso benchChi benchXi (symGrad uG x) Mperp * symGrad du x).trace) =
            fun _ ↦ 0 := by
          ext x; rw [sigmaAniso_def, hsym_eq x, inv4_def]
          have htr0 : (E0 * Mperp).trace = 0 := by
            simp [E0, Mperp, structuralTensor_def, Matrix.trace, Fin.sum_univ_two]
          have hE0M : E0 * Mperp + Mperp * E0 = 0 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [E0, Mperp, structuralTensor_def, Matrix.mul_apply, Fin.sum_univ_two]
          rw [htr0, hE0M]; simp
        rw [h0]; exact integrableOn_zero
      exact remark_B1_singleScale_mech_equiv_of_isCoupledState benchLam benchMu benchChi benchXi
        benchKappa Mperp hΩAG hΩBG hDisjAB hNull hΩAG hΩBG hDisjAB hNull μΓ μNG τ lamC lamL
        uG uG uG du du du (duΓ := duΓ) hCoup hlamC_ae hMemL.coeFn_toLp hMemDu.coeFn_toLp
        hMemDu.coeFn_toLp (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (ae_of_all _ fun _ ↦ rfl) (TauCeti.W1p.const 1) hd1_ann hGlob0 hLoc0
        (hInt annulus2D (isSmoothBoundedDomain_outerBall2D.isCompact_closure.of_isClosed_subset
          isClosed_closure (closure_mono hΩAG)) _ (by
            have : (fun x ↦ (sigmaTotal benchLam benchMu benchChi benchXi benchKappa 1
                (isHermitian_symGrad uG x) Mperp * symGrad du x).trace) =
                fun x ↦ (σ0 * symGrad du x).trace := funext fun x ↦ by rw [hσ_eq 1 x]
            rw [this]; exact htr_cont σ0))
        (hInt unitBall2D isSmoothBoundedDomain_unitBall2D.isCompact_closure _ (by
          have : (fun x ↦ (sigmaTotal benchLam benchMu benchChi benchXi benchKappa 1
              (isHermitian_symGrad uG x) Mperp * symGrad du x).trace) =
              fun x ↦ (σ0 * symGrad du x).trace := funext fun x ↦ by rw [hσ_eq 1 x]
          rw [this]; exact htr_cont σ0))
        (hPosZero annulus2D) (hPosZero unitBall2D)
        (hNegInt annulus2D hΩAG) (hNegInt unitBall2D hΩBG)
        (hAnisoZero annulus2D) (hAnisoZero unitBall2D)

end GlobalLocalWitness

end Papers.arxiv_1905_07519
