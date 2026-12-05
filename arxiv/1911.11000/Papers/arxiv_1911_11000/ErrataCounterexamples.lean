module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Rodríguez-Gálvez, Ragnar Thobaben,
   Mikael Skoglund, "The Convex Information Bottleneck Lagrangian", arXiv:1911.11000 (v2),
   https://arxiv.org/abs/1911.11000, DOI: https://doi.org/10.3390/e22010098. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_11000.Defs
public import Papers.arxiv_1911_11000.SupervisedLearning
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Formalization Notes: Counterexamples and Amended Statements for `arXiv:1911.11000v2`

Genuine-carrier Lean 4 counterexamples and sharp amended statements for the three source
discrepancies identified in Borja Rodríguez-Gálvez, Ragnar Thobaben, and Mikael Skoglund,
*The Convex Information Bottleneck Lagrangian* (`arXiv:1911.11000v2`):

1. **Definition 7 (`main.tex` line 202, `def:cross_entropy_cost`) — omitted `\log` in instantaneous
   cross-entropy cost**:
   Line 202 defines $\mathscr{j}_{\mathrm{CE}}(x, y; \theta) =
   -\mathbb{E}_{t \sim q_{T \mid X=x}}[q_{\hat{Y} \mid T=t}(y \mid t; \theta)]$ without $\log$,
   whereas line 198 and Appendix A line 447 (`eq:prop1_kldiv_pos`) use
   $-\mathbb{E}_{t \sim q_{T \mid X=x}}[\log q_{\hat{Y} \mid T=t}(y \mid t; \theta)]$. On the
   correlated binary source `diagonalBoolMeasure` with identity encoder and optimal decoder, the
   un-logged formula yields $J_{\mathrm{CE}}^{\mathrm{lit}} = -1$ and
   $H(Y) - J_{\mathrm{CE}}^{\mathrm{lit}} = \log 2 + 1 > \log 2 = I(T; Y)$, violating
   Proposition 1 (`prop:min_jce_max_ity`); restoring `Real.log` yields $J_{\mathrm{CE}} = 0$ and
   restores Proposition 1 with equality (and holds generally on standard-Borel and finite spaces).
2. **Remark after Proposition 3 (`main.tex` line 315) — calling $f_{\mathrm{IB}}$ "strictly
   convex"**:
   Line 315 asserts that $\beta = df_{\mathrm{IB}}(I(X; T)) / dI(X; T)$ gives a bijection only if
   $f_{\mathrm{IB}}$ is "strictly convex". In fact $f_{\mathrm{IB}} = F_{\mathrm{IB},\max}$ is
   concave on $[0, \infty)$ (`concaveOn_ibFunctional`), and on `diagonalBoolMeasure` midpoint
   concavity at $(0, \log 2)$ directly refutes strict convexity on $[0, \infty)$. The bijection
   $\beta = f'_{\mathrm{IB}}(r)$ instead requires $f_{\mathrm{IB}}$ to be **strictly concave**.
3. **Appendix G Theorem 3 (`main.tex` lines 661–665) — quantifying $\forall r \in [0, \infty)$
   instead of $\forall r \in [0, r_{\max}]$**:
   Theorem 3 states $\forall r \in [0, \infty)\,\exists i$ such that
   $(r, F_{\mathrm{IB},\max}(r)) = (F_{\mathrm{IB},\min}(i), i)$. On `diagonalBoolMeasure`
   ($r_{\max} = \log 2$), at $r = 2 \log 2 \in [0, \infty)$ we have
   $F_{\mathrm{IB},\max}(2 \log 2) = \log 2$, which forces $i = \log 2$, yet
   $F_{\mathrm{IB},\min}(\log 2) = \log 2 < 2 \log 2$. Restricting $r$ to $[0, r_{\max}]$
   restores IB curve duality.

## Main declarations

* `Papers.arxiv_1911_11000.literalInstantCrossEntropyCost`,
  `Papers.arxiv_1911_11000.literalRepCrossEntropyCost`,
  `Papers.arxiv_1911_11000.repairedInstantCrossEntropyCost`,
  `Papers.arxiv_1911_11000.repairedRepCrossEntropyCost`,
  `Papers.arxiv_1911_11000.erratum1_literal_crossEntropyCost_violates_prop1`,
  `Papers.arxiv_1911_11000.erratum1_repaired_crossEntropyCost_restores_prop1`,
  `Papers.arxiv_1911_11000.repaired_prop1_lower_bound`,
  `Papers.arxiv_1911_11000.repaired_prop1_general_lower_bound`,
  `Papers.arxiv_1911_11000.repaired_prop1_discreteTarget_lower_bound`.
* `Papers.arxiv_1911_11000.erratum2_ibFunctional_diagonalBool_concave_not_strictConvex`,
  `Papers.arxiv_1911_11000.erratum2_not_strictConvexOn_of_concaveOn`,
  `Papers.arxiv_1911_11000.erratum2_repaired_strictConcave_deriv_injOn`.
* `Papers.arxiv_1911_11000.erratum3_appendixG_thm3_counterexample_at_two_log_two`,
  `Papers.arxiv_1911_11000.erratum3_not_forall_nonneg_ibCurve_duality`,
  `Papers.arxiv_1911_11000.erratum3_repaired_diagonalBool_duality_iff`,
  `Papers.arxiv_1911_11000.erratum3_repaired_ibCurve_duality_of_strictMonoOn`.

## Source correspondence

In `main.tex` (`arXiv:1911.11000v2`):
* Section 2.2, Definition 7 (`def:cross_entropy_cost`, L202) and Appendix A (L447–453):
  `literalInstantCrossEntropyCost`, `literalRepCrossEntropyCost`,
  `repairedInstantCrossEntropyCost`, `repairedRepCrossEntropyCost`,
  `erratum1_literal_crossEntropyCost_violates_prop1`,
  `erratum1_repaired_crossEntropyCost_restores_prop1`, `repaired_prop1_lower_bound`,
  `repaired_prop1_general_lower_bound`, `repaired_prop1_discreteTarget_lower_bound`.
* Section 4.2, Remark after Proposition 3 (`prop:bijective_mapping_beta_ixt`, L315):
  `erratum2_ibFunctional_diagonalBool_concave_not_strictConvex`,
  `erratum2_not_strictConvexOn_of_concaveOn`,
  `erratum2_repaired_strictConcave_deriv_injOn`.
* Appendix G, Theorem 3 (`app:alternatives_to_convex_ib_lagrangians`, L661–665):
  `erratum3_appendixG_thm3_counterexample_at_two_log_two`,
  `erratum3_not_forall_nonneg_ibCurve_duality`,
  `erratum3_repaired_diagonalBool_duality_iff`,
  `erratum3_repaired_ibCurve_duality_of_strictMonoOn`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_1911_11000

section BinaryWitnessHelpers

private lemma mutualInfo_diagonalBoolMeasure_ne_top :
    mutualInfo diagonalBoolMeasure ≠ ⊤ := by
  rw [mutualInfo_diagonalBoolMeasure]
  exact ENNReal.ofReal_ne_top

private lemma diagonalBoolMeasure_real_singleton (p : Bool × Bool) :
    diagonalBoolMeasure.real {p} = if p.1 = p.2 then (2 : ℝ)⁻¹ else 0 := by
  rw [Measure.real, diagonalBoolMeasure_singleton]
  split_ifs <;> simp

private lemma shannonEntropyReal_snd_diagonalBoolMeasure :
    shannonEntropyReal diagonalBoolMeasure.snd = Real.log 2 := by
  rw [snd_diagonalBoolMeasure, shannonEntropyReal_def, Fintype.sum_bool]
  have hhalf : ∀ b : Bool, uniformBoolMeasure.real {b} = (2 : ℝ)⁻¹ := fun b ↦ by
    rw [Measure.real, uniformBoolMeasure_singleton]
    simp
  simp only [hhalf, Real.negMulLog, Real.log_inv]
  ring

private lemma ibRelevance_idEncoder_diagonalBool :
    ibRelevance diagonalBoolMeasure (idEncoder.{0, 0}) = Real.log 2 := by
  rw [ibRelevance_idEncoder, binaryChannelPairLaw_nondegenerate.2.2.1]

private lemma isFeasibleEncoder_idEncoder_diagonalBool :
    IsFeasibleEncoder diagonalBoolMeasure (idEncoder.{0, 0}) := by
  let P := ibJointMeasure (β := Bool) diagonalBoolMeasure (idEncoder.{0, 0})
  have : IsProbabilityMeasure P := inferInstance
  rw [isFeasibleEncoder_def, ibCompressionE_def]
  exact mutualInfoRV_ne_top_of_fintype (α := Bool) (β := ULift.{0, 0} Bool) _ _ P

private lemma ibCompression_idEncoder_diagonalBool :
    ibCompression diagonalBoolMeasure (idEncoder.{0, 0}) = Real.log 2 := by
  have hcompE : ibCompressionE diagonalBoolMeasure (idEncoder.{0, 0}) =
      ENNReal.ofReal (Real.log 2) := by
    rw [ibCompressionE_def, mutualInfoRV_def]
    have hm1 : Measurable (fun ω : (Bool × Bool) × (idEncoder.{0, 0} (α := Bool)).Rep ↦
        (ibX (β := Bool) (idEncoder.{0, 0}) ω, ibT (β := Bool) (idEncoder.{0, 0}) ω)) :=
      (measurable_ibX (β := Bool) (idEncoder.{0, 0} (α := Bool))).prodMk
        (measurable_ibT (β := Bool) (idEncoder.{0, 0} (α := Bool)))
    let fup : Bool × Bool → Bool × (idEncoder.{0, 0} (α := Bool)).Rep :=
      fun p ↦ (p.1, ULift.up.{0, 0} p.1)
    have hm2 : Measurable fup := measurable_fst.prodMk (measurable_up.comp measurable_fst)
    have hmap : (ibJointMeasure (β := Bool) diagonalBoolMeasure (idEncoder.{0, 0})).map
        (fun ω ↦ (ibX (β := Bool) (idEncoder.{0, 0}) ω,
          ibT (β := Bool) (idEncoder.{0, 0}) ω)) =
        diagonalBoolMeasure.map fup := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs, ibJointMeasure_def,
        Measure.compProd_apply (hm1 hs), ← lintegral_indicator_one (hm2 hs)]
      refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
      rw [Kernel.comap_apply]
      change (Kernel.deterministic ULift.up measurable_up) x _ = _
      rw [Kernel.deterministic_apply]
      let ux : (idEncoder.{0, 0} (α := Bool)).Rep := ULift.up.{0, 0} x
      change (@Measure.dirac (idEncoder.{0, 0} (α := Bool)).Rep
        (idEncoder.{0, 0} (α := Bool)).instMeas ux) _ = _
      rw [Measure.dirac_apply]
      by_cases hxy : (x, ux) ∈ s
      · rw [Set.indicator_of_mem (show (x, y) ∈ fup ⁻¹' s from hxy),
          Set.indicator_of_mem (show ux ∈ _ from hxy), Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem (show (x, y) ∉ fup ⁻¹' s from hxy),
          Set.indicator_of_notMem (show ux ∉ _ from hxy)]
    have hdiag_fup : diagonalBoolMeasure.map fup =
        diagonalBoolMeasure.map (Prod.map (id : Bool → Bool) (ULift.up.{0, 0} : Bool →
          (idEncoder.{0, 0} (α := Bool)).Rep)) := by
      rw [diagonalBoolMeasure_def, Measure.map_map hm2 (by fun_prop),
        Measure.map_map (measurable_id.prodMap measurable_up) (by fun_prop)]
      rfl
    rw [hmap, hdiag_fup]
    refine le_antisymm ?_ ?_
    · rw [← mutualInfo_diagonalBoolMeasure]
      exact mutualInfo_map_prodMap_le diagonalBoolMeasure measurable_id measurable_up
    · have hback : diagonalBoolMeasure =
          (diagonalBoolMeasure.map (Prod.map (id : Bool → Bool)
            (ULift.up.{0, 0} : Bool → (idEncoder.{0, 0} (α := Bool)).Rep))).map
            (Prod.map (id : Bool → Bool)
              (ULift.down.{0, 0} : (idEncoder.{0, 0} (α := Bool)).Rep → Bool)) := by
        rw [Measure.map_map (measurable_id.prodMap measurable_down)
          (measurable_id.prodMap measurable_up)]
        have hid : Prod.map (id : Bool → Bool)
            (ULift.down.{0, 0} : (idEncoder.{0, 0} (α := Bool)).Rep → Bool) ∘
            Prod.map (id : Bool → Bool)
              (ULift.up.{0, 0} : Bool → (idEncoder.{0, 0} (α := Bool)).Rep) = id := by
          ext ⟨x, y⟩ <;> rfl
        rw [hid]
        exact Measure.map_id.symm
      rw [← mutualInfo_diagonalBoolMeasure]
      conv_lhs => rw [hback]
      exact mutualInfo_map_prodMap_le _ measurable_id measurable_down
  rw [ibCompression_def, ← ibCompressionE_def, hcompE,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]

end BinaryWitnessHelpers

/-! ### Erratum 1: Omitted `\log` in Definition 7 (`main.tex` line 202) -/

section Erratum1CrossEntropy

/-- **Literal instantaneous representation cross-entropy cost** from `main.tex` line 202
(`def:cross_entropy_cost`), which omits `\log`:
$\mathscr{j}_{\mathrm{CE}}^{\mathrm{lit}}(x, y; \theta) =
-\mathbb{E}_{t \sim q_{T \mid X=x}}[q_{\hat{Y} \mid T=t}(y \mid t; \theta)]$. -/
def literalInstantCrossEntropyCost {α β γ : Type*} [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (qT : Kernel α γ) (qYhat : Kernel γ β) (x : α) (y : β) : ℝ :=
  -∑ t : γ, (qT x).real {t} * (qYhat t).real {y}

lemma literalInstantCrossEntropyCost_def {α β γ : Type*} [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (qT : Kernel α γ) (qYhat : Kernel γ β) (x : α) (y : β) :
    literalInstantCrossEntropyCost qT qYhat x y =
      -∑ t : γ, (qT x).real {t} * (qYhat t).real {y} := rfl

/-- **Literal expected representation cross-entropy cost**
$J_{\mathrm{CE}}^{\mathrm{lit}}(p_{(X,Y)}; \theta) =
\mathbb{E}_{(x, y) \sim p_{(X,Y)}}[\mathscr{j}_{\mathrm{CE}}^{\mathrm{lit}}(x, y; \theta)]$
induced by the un-logged Definition 7 formula (`main.tex` line 202). -/
def literalRepCrossEntropyCost {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ρ : Measure (α × β)) (qT : Kernel α γ) (qYhat : Kernel γ β) : ℝ :=
  ∑ p : α × β, ρ.real {p} * literalInstantCrossEntropyCost qT qYhat p.1 p.2

lemma literalRepCrossEntropyCost_def {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ρ : Measure (α × β)) (qT : Kernel α γ) (qYhat : Kernel γ β) :
    literalRepCrossEntropyCost ρ qT qYhat =
      ∑ p : α × β, ρ.real {p} * literalInstantCrossEntropyCost qT qYhat p.1 p.2 := rfl

/-- **Repaired instantaneous representation cross-entropy cost** with `Real.log` restored,
matching `main.tex` line 198 and Appendix A line 447 (`eq:prop1_kldiv_pos`):
$\mathscr{j}_{\mathrm{CE}}(x, y; \theta) =
-\mathbb{E}_{t \sim q_{T \mid X=x}}[\log q_{\hat{Y} \mid T=t}(y \mid t; \theta)]$. -/
def repairedInstantCrossEntropyCost {α β γ : Type*} [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (qT : Kernel α γ) (qYhat : Kernel γ β) (x : α) (y : β) : ℝ :=
  -∑ t : γ, (qT x).real {t} * Real.log ((qYhat t).real {y})

lemma repairedInstantCrossEntropyCost_def {α β γ : Type*} [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (qT : Kernel α γ) (qYhat : Kernel γ β) (x : α) (y : β) :
    repairedInstantCrossEntropyCost qT qYhat x y =
      -∑ t : γ, (qT x).real {t} * Real.log ((qYhat t).real {y}) := rfl

/-- **Repaired expected representation cross-entropy cost**
$J_{\mathrm{CE}}(p_{(X,Y)}; \theta) =
\mathbb{E}_{(x, y) \sim p_{(X,Y)}}[\mathscr{j}_{\mathrm{CE}}(x, y; \theta)]$. -/
def repairedRepCrossEntropyCost {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ρ : Measure (α × β)) (qT : Kernel α γ) (qYhat : Kernel γ β) : ℝ :=
  ∑ p : α × β, ρ.real {p} * repairedInstantCrossEntropyCost qT qYhat p.1 p.2

lemma repairedRepCrossEntropyCost_def {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ρ : Measure (α × β)) (qT : Kernel α γ) (qYhat : Kernel γ β) :
    repairedRepCrossEntropyCost ρ qT qYhat =
      ∑ p : α × β, ρ.real {p} * repairedInstantCrossEntropyCost qT qYhat p.1 p.2 := rfl

/-- Identity Markov kernel on `Bool` serving as both lossless encoder $q_{T \mid X} = \delta_X$ and
Bayes-optimal decoder $q_{\hat{Y} \mid T} = \delta_T$ for `diagonalBoolMeasure`. -/
def boolIdKernel : Kernel Bool Bool :=
  Kernel.deterministic id measurable_id

lemma boolIdKernel_def : boolIdKernel = Kernel.deterministic id measurable_id := rfl

private lemma boolIdKernel_real_singleton (b c : Bool) :
    (boolIdKernel b).real {c} = if c = b then 1 else 0 := by
  rw [boolIdKernel_def, Kernel.deterministic_apply, Measure.real,
    Measure.dirac_apply' _ (measurableSet_singleton c)]
  by_cases hcb : c = b <;> simp [hcb]

/-- Evaluation of the literal (un-logged) Definition 7 cross-entropy cost on `diagonalBoolMeasure`
with identity encoder and optimal decoder: $J_{\mathrm{CE}}^{\mathrm{lit}} = -1$. -/
theorem literalRepCrossEntropyCost_diagonalBool_eq :
    literalRepCrossEntropyCost diagonalBoolMeasure boolIdKernel boolIdKernel = -1 := by
  rw [literalRepCrossEntropyCost_def, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, literalInstantCrossEntropyCost_def,
    diagonalBoolMeasure_real_singleton, boolIdKernel_real_singleton]
  norm_num

/-- **Counterexample to Definition 7 (`main.tex` line 202)**: on `diagonalBoolMeasure` with
identity encoder ($I(T; Y) = \log 2$) and optimal decoder, the un-logged Definition 7 cost gives
$H(Y) - J_{\mathrm{CE}}^{\mathrm{lit}} = \log 2 + 1 > \log 2 = I(T; Y)$, violating Proposition 1's
lower bound $I(T; Y) \ge H(Y) - J_{\mathrm{CE}}$. -/
theorem erratum1_literal_crossEntropyCost_violates_prop1 :
    ¬ (shannonEntropyReal diagonalBoolMeasure.snd -
        literalRepCrossEntropyCost diagonalBoolMeasure boolIdKernel boolIdKernel ≤
      ibRelevance diagonalBoolMeasure (idEncoder.{0, 0})) := by
  rw [shannonEntropyReal_snd_diagonalBoolMeasure, literalRepCrossEntropyCost_diagonalBool_eq,
    ibRelevance_idEncoder_diagonalBool]
  linarith

/-- Evaluation of the repaired logarithmic cross-entropy cost on `diagonalBoolMeasure` with
identity encoder and optimal decoder: $J_{\mathrm{CE}} = 0$. -/
theorem repairedRepCrossEntropyCost_diagonalBool_eq :
    repairedRepCrossEntropyCost diagonalBoolMeasure boolIdKernel boolIdKernel = 0 := by
  rw [repairedRepCrossEntropyCost_def, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, repairedInstantCrossEntropyCost_def,
    diagonalBoolMeasure_real_singleton, boolIdKernel_real_singleton]
  norm_num

/-- **Sharp repair on the binary witness**: with `Real.log` restored in Definition 7,
$H(Y) - J_{\mathrm{CE}} = \log 2 = I(T; Y)$, recovering Proposition 1 with equality. -/
theorem erratum1_repaired_crossEntropyCost_restores_prop1 :
    shannonEntropyReal diagonalBoolMeasure.snd -
        repairedRepCrossEntropyCost diagonalBoolMeasure boolIdKernel boolIdKernel =
      ibRelevance diagonalBoolMeasure (idEncoder.{0, 0}) := by
  rw [shannonEntropyReal_snd_diagonalBoolMeasure, repairedRepCrossEntropyCost_diagonalBool_eq,
    ibRelevance_idEncoder_diagonalBool, sub_zero]

/-- **Repaired Proposition 1 (`prop:min_jce_max_ity`, Appendix A line 448)** on finite alphabets:
for any joint source law $\rho$, encoder kernel $q_{T \mid X}$, and decoder kernel
$q_{\hat{Y} \mid T}$ covering the induced support of $(Y, T)$,
$I(T; Y) \ge H(Y) - J_{\mathrm{CE}}(p_{(X, Y)}; \theta)$. -/
theorem repaired_prop1_lower_bound {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (qT : Kernel α γ) [IsMarkovKernel qT] (qYhat : Kernel γ β) [IsMarkovKernel qYhat]
    (hsupp : ∀ (y : β) (t : γ),
      (∑ x : α, ρ.real {(x, y)} * (qT x).real {t}) ≠ 0 → (qYhat t).real {y} ≠ 0) :
    shannonEntropyReal ρ.snd - repairedRepCrossEntropyCost ρ qT qYhat ≤
      (mutualInfoRV (fun ω : (α × β) × γ ↦ ω.2) (fun ω : (α × β) × γ ↦ ω.1.2)
        (ρ ⊗ₘ Kernel.comap qT Prod.fst measurable_fst)).toReal := by
  let κ : Kernel (α × β) γ := Kernel.comap qT Prod.fst measurable_fst
  let P := ρ ⊗ₘ κ
  let Trv : (α × β) × γ → γ := fun ω ↦ ω.2
  let Yrv : (α × β) × γ → β := fun ω ↦ ω.1.2
  have hPprob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
  have hTmeas : Measurable Trv := measurable_snd
  have hYmeas : Measurable Yrv := measurable_fst.snd
  have hmapY : P.map Yrv = ρ.snd := by
    have hcomp : Yrv = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_fst]
    change P.fst.snd = ρ.snd
    rw [Measure.fst_compProd]
  rw [mutualInfoRV_comm hTmeas.aemeasurable hYmeas.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hYmeas.aemeasurable hTmeas.aemeasurable,
    shannonEntropyRVReal_def, hmapY, sub_le_sub_iff_left]
  let μ := P.map fun ω ↦ (Yrv ω, Trv ω)
  have hμprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (hYmeas.prodMk hTmeas) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμsing : ∀ (y : β) (t : γ),
      μ.real {(y, t)} = ∑ x : α, ρ.real {(x, y)} * (qT x).real {t} := by
    intro y t
    rw [Measure.real, Measure.map_apply (hYmeas.prodMk hTmeas) (measurableSet_singleton _),
      Measure.compProd_apply ((hYmeas.prodMk hTmeas) (measurableSet_singleton _)),
      lintegral_fintype,
      ENNReal.toReal_sum (fun p _ ↦ ENNReal.mul_ne_top (measure_ne_top (κ p) _)
        (measure_ne_top ρ _)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single y]
    · have hslice : Prod.mk (x, y) ⁻¹' ((fun ω ↦ (Yrv ω, Trv ω)) ⁻¹' {(y, t)}) = {t} := by
        ext t'; simp [Yrv, Trv]
      have hκ : κ (x, y) {t} = qT x {t} := by
        rw [show κ (x, y) = qT x from Kernel.comap_apply qT measurable_fst (x, y)]
      rw [hslice, hκ, ENNReal.toReal_mul, mul_comm]
      rfl
    · intro y' _ hy'
      have hslice : Prod.mk (x, y') ⁻¹' ((fun ω ↦ (Yrv ω, Trv ω)) ⁻¹' {(y, t)}) = ∅ := by
        ext t'
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false,
          iff_false, not_and, Yrv, Trv]
        intro h
        exact absurd h hy'
      rw [hslice, measure_empty, zero_mul, ENNReal.toReal_zero]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hcost : repairedRepCrossEntropyCost ρ qT qYhat =
      ∑ t : γ, ∑ y : β, μ.real {(y, t)} * (-Real.log ((qYhat t).real {y})) := by
    rw [repairedRepCrossEntropyCost_def, Fintype.sum_prod_type]
    simp_rw [repairedInstantCrossEntropyCost_def, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hswap : (∑ y : β, ∑ x : α, ∑ t : γ,
        -(ρ.real {(x, y)} * ((qT x).real {t} * Real.log ((qYhat t).real {y})))) =
        ∑ t : γ, ∑ y : β, ∑ x : α,
          -(ρ.real {(x, y)} * ((qT x).real {t} * Real.log ((qYhat t).real {y}))) :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hμsing y t, Finset.sum_mul]
    simp only [Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ ↦ by ring)
  change condEntropyReal μ ≤ repairedRepCrossEntropyCost ρ qT qYhat
  rw [condEntropyReal_def, hcost, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  by_cases ht : μ.snd.real {t} = 0
  · have hzero : ∀ y : β, μ.real {(y, t)} = 0 := fun y ↦ by
      have hle : μ.real {(y, t)} ≤ μ.snd.real {t} := by
        rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton t)]
        exact ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono (fun q hq ↦ by simp only [Set.mem_singleton_iff] at hq; simp [hq]))
      exact le_antisymm (hle.trans_eq ht) measureReal_nonneg
    simp [hzero]
  · have ht_pos : 0 < μ.snd.real {t} := lt_of_le_of_ne measureReal_nonneg (Ne.symm ht)
    have hsum_y : ∑ y : β, μ.real {(y, t)} = μ.snd.real {t} := by
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton t),
        show (Prod.snd ⁻¹' ({t} : Set γ) : Set (β × γ)) =
          ((Finset.univ ×ˢ ({t} : Finset γ) : Finset (β × γ)) : Set (β × γ)) by
          ext ⟨y', t'⟩; simp [eq_comm],
        ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _),
        Finset.sum_product_right, Finset.sum_singleton]
      rfl
    have hsum_q : ∑ y : β, (qYhat t).real {y} = 1 := by
      rw [← probReal_univ (μ := qYhat t),
        show (Set.univ : Set β) = ((Finset.univ : Finset β) : Set β) by simp,
        Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top (qYhat t) _)]
      rfl
    have hterm_ge : ∀ y : β,
        μ.real {(y, t)} - μ.snd.real {t} * (qYhat t).real {y} ≤
          μ.real {(y, t)} * (-Real.log ((qYhat t).real {y})) -
            μ.real {(y, t)} * Real.log (μ.snd.real {t} / μ.real {(y, t)}) := fun y ↦ by
      by_cases hyt : μ.real {(y, t)} = 0
      · simp only [hyt, zero_sub, zero_mul, sub_zero]
        exact neg_nonpos.2 (mul_nonneg ht_pos.le measureReal_nonneg)
      · have hyt_pos : 0 < μ.real {(y, t)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hyt)
        have hq_ne : (qYhat t).real {y} ≠ 0 := hsupp y t (by rwa [← hμsing y t])
        have hq_pos : 0 < (qYhat t).real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq_ne)
        have hratio_pos : 0 < μ.snd.real {t} * (qYhat t).real {y} / μ.real {(y, t)} :=
          div_pos (mul_pos ht_pos hq_pos) hyt_pos
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hmul := mul_le_mul_of_nonneg_left hlog hyt_pos.le
        have hdiv_cancel : μ.real {(y, t)} *
            (μ.snd.real {t} * (qYhat t).real {y} / μ.real {(y, t)} - 1) =
            μ.snd.real {t} * (qYhat t).real {y} - μ.real {(y, t)} := by
          field_simp
        rw [hdiv_cancel] at hmul
        have hlog_eq : Real.log (μ.snd.real {t} * (qYhat t).real {y} / μ.real {(y, t)}) =
            Real.log (μ.snd.real {t} / μ.real {(y, t)}) + Real.log ((qYhat t).real {y}) := by
          rw [mul_div_right_comm, Real.log_mul (div_pos ht_pos hyt_pos).ne' hq_pos.ne']
        rw [hlog_eq] at hmul
        linarith
    rw [← Finset.sum_sub_distrib]
    calc (0 : ℝ) = ∑ y : β, μ.real {(y, t)} - μ.snd.real {t} * ∑ y : β, (qYhat t).real {y} := by
          rw [hsum_y, hsum_q, mul_one, sub_self]
      _ = ∑ y : β, (μ.real {(y, t)} - μ.snd.real {t} * (qYhat t).real {y}) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ ∑ y : β, (μ.real {(y, t)} * (-Real.log ((qYhat t).real {y})) -
            μ.real {(y, t)} * Real.log (μ.snd.real {t} / μ.real {(y, t)})) :=
          Finset.sum_le_sum fun y _ ↦ hterm_ge y

/-- **Repaired Proposition 1 (`prop:min_jce_max_ity`, Appendix A `L447–453`, Footnote 2 `L451`)**
for arbitrary measurable input `α`, standard Borel target `β`, σ-finite reference measure `νY`
(discrete counting measure or continuous Lebesgue measure), and `T : MarkovEncoder.{u, v} α` with
zero `[Fintype]` or countability restriction on `α`, `β`, or `T.Rep`:
$I(T; Y) \ge H_{\nu_Y}(Y) - J_{\mathrm{CE}}(p_{(X,Y)}; \theta)$, with equality at
`ibPosteriorKernel ρ T`. -/
theorem repaired_prop1_general_lower_bound {α : Type*} {β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (νY : Measure β) [SigmaFinite νY]
    (T : MarkovEncoder α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hY_ac : ρ.snd ≪ νY)
    (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hY_int : Integrable (fun y ↦ Real.log ((ρ.snd.rnDeriv νY y).toReal)) ρ.snd)
    (hloss_int : Integrable (fun ω ↦ -Real.log
      ((kernelRnDeriv νY qYhat (ibT T ω) (ibY T ω)).toReal)) (ibJointMeasure ρ T))
    (hMI_fin : mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) ≠ ⊤) :
    refEntropy νY ρ.snd - kernelRepCrossEntropyCost ρ νY T qYhat ≤ ibRelevance ρ T ∧
      refEntropy νY ρ.snd - kernelRepCrossEntropyCost ρ νY T (ibPosteriorKernel ρ T) =
        ibRelevance ρ T :=
  ⟨refEntropy_sub_kernelRepCrossEntropyCost_le_ibRelevance ρ νY T qYhat hY_ac hpost_ac hY_int
      hloss_int hMI_fin,
    by linarith [kernelRepCrossEntropyCost_ibPosteriorKernel ρ νY T hY_ac hY_int hMI_fin]⟩

/-- **Repaired Proposition 1 (`prop:min_jce_max_ity`)** for discrete classification (`[Fintype β]`)
with completely arbitrary measurable input `α` and standard Borel representation `T.Rep`:
$I(T; Y) \ge H(Y) - J_{\mathrm{CE}}(p_{(X,Y)}; \theta)$, with equality at `ibPosteriorKernel ρ T`.
-/
theorem repaired_prop1_discreteTarget_lower_bound {α : Type*} {β : Type*}
    [MeasurableSpace α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder α) (qYhat : Kernel T.Rep β) [IsMarkovKernel qYhat]
    (hpost_ac : ∀ᵐ t ∂(ibTMarginal ρ T), ibPosteriorKernel ρ T t ≪ qYhat t)
    (hloss_int : Integrable (fun ω ↦ -Real.log ((qYhat (ibT T ω)).real {ibY T ω}))
      (ibJointMeasure ρ T)) :
    shannonEntropyReal ρ.snd - discreteTargetCrossEntropyCost ρ T qYhat ≤ ibRelevance ρ T ∧
      shannonEntropyReal ρ.snd - discreteTargetCrossEntropyCost ρ T (ibPosteriorKernel ρ T) =
        ibRelevance ρ T :=
  ⟨shannonEntropy_sub_discreteTargetCrossEntropyCost_le_ibRelevance ρ T qYhat hpost_ac hloss_int,
    by linarith [discreteTargetCrossEntropyCost_ibPosteriorKernel ρ T]⟩

end Erratum1CrossEntropy

/-! ### Erratum 2: Concavity vs. strict convexity in the Remark after Proposition 3 (`main.tex`) -/

section Erratum2StrictConcavity

/-- Any concave real function on a set containing two distinct points cannot be strictly convex on
that set. -/
theorem erratum2_not_strictConvexOn_of_concaveOn {S : Set ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ S f) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ¬ StrictConvexOn ℝ S f := by
  intro hsc
  have ha : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have hab : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = (1 : ℝ) := by norm_num
  have hlt := hsc.2 hx hy hxy ha ha hab
  have hle := hconc.2 hx hy ha.le ha.le hab
  simp only [smul_eq_mul] at hlt hle
  linarith

/-- **Counterexample to the Remark after Proposition 3 (`main.tex` line 315)**: on the correlated
binary source `diagonalBoolMeasure` ($I(X; Y) = \log 2 > 0$), $f_{\mathrm{IB}} =
F_{\mathrm{IB},\max}$ is concave on $[0, \infty)$ (`concaveOn_ibFunctional`), and midpoint
concavity between $r_1 = 0$ and $r_2 = \log 2$ refutes strict convexity on $[0, \infty)$. -/
theorem erratum2_ibFunctional_diagonalBool_concave_not_strictConvex :
    ConcaveOn ℝ (Ici (0 : ℝ)) (ibFunctional diagonalBoolMeasure) ∧
      ¬ StrictConvexOn ℝ (Ici (0 : ℝ)) (ibFunctional diagonalBoolMeasure) := by
  have hconc := concaveOn_ibFunctional diagonalBoolMeasure mutualInfo_diagonalBoolMeasure_ne_top
  refine ⟨hconc, erratum2_not_strictConvexOn_of_concaveOn hconc (mem_Ici.2 le_rfl)
    (mem_Ici.2 (Real.log_nonneg one_le_two)) ?_⟩
  exact (Real.log_pos one_lt_two).ne

/-- **Repaired Remark after Proposition 3 (`main.tex` line 315)**: if $f_{\mathrm{IB}}$ is
differentiable and **strictly concave** on an interval $I$, then its derivative $f'_{\mathrm{IB}}$
is strictly decreasing and hence injective on $I$, giving a bijection between $r \in I$ and
$\beta = f'_{\mathrm{IB}}(r) \in f'_{\mathrm{IB}} '' I$. -/
theorem erratum2_repaired_strictConcave_deriv_injOn {I : Set ℝ} {f f' : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ I f) (hderiv : ∀ r ∈ I, HasDerivAt f (f' r) r) :
    InjOn f' I := by
  have hanti : StrictAntiOn f' I := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    have hne : r₁ ≠ r₂ := hr₁₂.ne
    have ha : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
    have hab : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = (1 : ℝ) := by norm_num
    let m : ℝ := (2 : ℝ)⁻¹ * r₁ + (2 : ℝ)⁻¹ * r₂
    have hm_mem : m ∈ I := hconc.1 hr₁ hr₂ ha.le ha.le hab
    have hstrict : (2 : ℝ)⁻¹ * f r₁ + (2 : ℝ)⁻¹ * f r₂ < f m := by
      have h := hconc.2 hr₁ hr₂ hne ha ha hab
      simpa only [smul_eq_mul] using h
    have hsecant : ∀ {a b : ℝ}, a ∈ I → b ∈ I → f b - f a ≤ f' a * (b - a) := by
      intro a b haI hbI
      rcases eq_or_ne b a with rfl | hba
      · simp
      · by_contra hlt
        push Not at hlt
        have hba_sub : b - a ≠ 0 := sub_ne_zero.2 hba
        have habs_pos : 0 < |b - a| := abs_pos.2 hba_sub
        let δ : ℝ := (f b - f a - f' a * (b - a)) / (2 * |b - a|)
        have hδ : 0 < δ := div_pos (sub_pos.2 hlt) (mul_pos two_pos habs_pos)
        have ht_tendsto : Filter.Tendsto (fun t : ℝ ↦ t * (b - a))
            (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcont : Continuous (fun t : ℝ ↦ t * (b - a)) := continuous_id.mul continuous_const
            have ht0 : Filter.Tendsto (fun t : ℝ ↦ t * (b - a))
                (nhds (0 : ℝ)) (nhds ((0 : ℝ) * (b - a))) := hcont.continuousAt.tendsto
            rw [zero_mul] at ht0
            exact ht0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            exact mul_ne_zero ht.ne' hba_sub
        have hlim := ((hderiv a haI).tendsto_slope_zero.comp ht_tendsto).eventually
          (Metric.ball_mem_nhds (f' a) hδ)
        have hsmall : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
            t < 1 ∧ (t * (b - a))⁻¹ • (f (a + t * (b - a)) - f a) ∈ Metric.ball (f' a) δ := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlim] with t ht1 ht2
          exact ⟨ht1.2, ht2⟩
        obtain ⟨t, ⟨ht1, htball⟩, ht0⟩ := (hsmall.and self_mem_nhdsWithin).exists
        have ht_pos : 0 < t := ht0
        have h1t_pos : 0 < 1 - t := sub_pos.2 ht1
        have hpt_eq : a + t * (b - a) = (1 - t) * a + t * b := by ring
        have hconv_ineq := hconc.concaveOn.2 haI hbI h1t_pos.le ht_pos.le (sub_add_cancel 1 t)
        simp only [smul_eq_mul, ← hpt_eq] at hconv_ineq
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at htball
        have hslope_eq : (t * (b - a))⁻¹ • (f (a + t * (b - a)) - f a) =
            ((f (a + t * (b - a)) - f a) / t) * (b - a)⁻¹ := by
          rw [smul_eq_mul, inv_mul_eq_div, div_mul_eq_div_div, div_eq_mul_inv]
        have hdiv_ge : f b - f a ≤ (f (a + t * (b - a)) - f a) / t :=
          (le_div_iff₀ ht_pos).2 (by linarith)
        have hupper : (f (a + t * (b - a)) - f a) / t - f' a * (b - a) <
            (f b - f a - f' a * (b - a)) / 2 := by
          have h1 : |((f (a + t * (b - a)) - f a) / t) * (b - a)⁻¹ - f' a| < δ := by
            rw [← hslope_eq, abs_lt]
            exact htball
          have h2 : |(((f (a + t * (b - a)) - f a) / t) - f' a * (b - a)) * (b - a)⁻¹| < δ := by
            rwa [sub_mul, mul_assoc, mul_inv_cancel₀ hba_sub, mul_one]
          rw [abs_mul, abs_inv, ← div_eq_mul_inv, div_lt_iff₀ habs_pos] at h2
          have h3 : δ * |b - a| = (f b - f a - f' a * (b - a)) / 2 := by
            dsimp only [δ]
            have habs_ne : |b - a| ≠ 0 := habs_pos.ne'
            field_simp
          linarith [le_abs_self ((f (a + t * (b - a)) - f a) / t - f' a * (b - a))]
        linarith
    have hs1 := hsecant hr₁ hm_mem
    have hs2 := hsecant hr₂ hm_mem
    have hm_sub1 : m - r₁ = (r₂ - r₁) / 2 := by dsimp [m]; ring
    have hm_sub2 : m - r₂ = -((r₂ - r₁) / 2) := by dsimp [m]; ring
    rw [hm_sub1] at hs1
    rw [hm_sub2] at hs2
    have hpos_half : 0 < (r₂ - r₁) / 2 := half_pos (sub_pos.2 hr₁₂)
    nlinarith
  exact hanti.injOn

end Erratum2StrictConcavity

/-! ### Erratum 3: Unbounded $r \in [0, \infty)$ in Appendix G Theorem 3 (`main.tex` L661–665) -/

section Erratum3DualRange

/-- On `diagonalBoolMeasure`, the IB primal functional satisfies
$F_{\mathrm{IB},\max}(r) = r$ for all $r \in [0, \log 2]$. -/
theorem ibFunctional_diagonalBool_eq_of_le_log_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.log 2) :
    ibFunctional diagonalBoolMeasure r = r := by
  refine le_antisymm (ibFunctional_le_self diagonalBoolMeasure hr0) ?_
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let b : ℝ := r / Real.log 2
  let a : ℝ := 1 - b
  have hb0 : 0 ≤ b := div_nonneg hr0 hlog.le
  have hb1 : b ≤ 1 := (div_le_one hlog).2 hr
  have ha0 : 0 ≤ a := sub_nonneg.2 hb1
  have hab : a + b = 1 := sub_add_cancel 1 b
  have hconc := (concaveOn_ibFunctional diagonalBoolMeasure
    mutualInfo_diagonalBoolMeasure_ne_top).2 (mem_Ici.2 le_rfl) (mem_Ici.2 hlog.le) ha0 hb0 hab
  simp only [smul_eq_mul, binaryChannelPairLaw_nondegenerate.2.2.2.1,
    binaryChannelPairLaw_nondegenerate.2.2.2.2, mul_zero, zero_add] at hconc
  have hval : b * Real.log 2 = r := div_mul_cancel₀ r hlog.ne'
  rw [hval] at hconc
  exact hconc

/-- On `diagonalBoolMeasure`, the IB primal functional plateaus at
$F_{\mathrm{IB},\max}(r) = \log 2$ for all $r \ge \log 2$. -/
theorem ibFunctional_diagonalBool_eq_of_log_two_le {r : ℝ} (hr : Real.log 2 ≤ r) :
    ibFunctional diagonalBoolMeasure r = Real.log 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hfin := mutualInfo_diagonalBoolMeasure_ne_top
  refine le_antisymm ?_ ?_
  · exact (ibFunctional_le_ibTargetInfo diagonalBoolMeasure hfin (hlog.trans hr)).trans_eq
      binaryChannelPairLaw_nondegenerate.2.2.1
  · exact binaryChannelPairLaw_nondegenerate.2.2.2.2.symm.trans_le
      ((monotoneOn_ibFunctional diagonalBoolMeasure hfin) (mem_Ici.2 hlog)
        (mem_Ici.2 (hlog.trans hr)) hr)

/-- On `diagonalBoolMeasure`, the IB dual functional satisfies
$F_{\mathrm{IB},\min}(i) = i$ for all $i \in [0, \log 2]$. -/
theorem ibDualFunctional_diagonalBool_eq_of_le_log_two {i : ℝ} (hi0 : 0 ≤ i) (hi : i ≤ Real.log 2) :
    ibDualFunctional diagonalBoolMeasure i = i := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfin := mutualInfo_diagonalBoolMeasure_ne_top
  rw [ibDualFunctional_def]
  have hne : ({r : ℝ | ∃ T : MarkovEncoder.{0, 0} Bool,
      IsFeasibleEncoder diagonalBoolMeasure T ∧
        i ≤ ibRelevance diagonalBoolMeasure T ∧
        ibCompression diagonalBoolMeasure T = r}).Nonempty :=
    ⟨Real.log 2, idEncoder.{0, 0}, isFeasibleEncoder_idEncoder_diagonalBool,
      hi.trans_eq ibRelevance_idEncoder_diagonalBool.symm, ibCompression_idEncoder_diagonalBool⟩
  have hbdd : BddBelow {r : ℝ | ∃ T : MarkovEncoder.{0, 0} Bool,
      IsFeasibleEncoder diagonalBoolMeasure T ∧
        i ≤ ibRelevance diagonalBoolMeasure T ∧
        ibCompression diagonalBoolMeasure T = r} :=
    ⟨0, by rintro r ⟨T, _, _, rfl⟩; exact ibCompression_nonneg diagonalBoolMeasure T⟩
  refine le_antisymm ?_ ?_
  · let b : ℝ≥0 := ⟨i / Real.log 2, div_nonneg hi0 hlog.le⟩
    let a : ℝ≥0 := ⟨1 - i / Real.log 2, sub_nonneg.2 ((div_le_one hlog).2 hi)⟩
    have hab : a + b = 1 := Subtype.ext (sub_add_cancel _ _)
    let T0 : MarkovEncoder.{0, 0} Bool := constEncoder (ULift.{0, 0} Bool) ⟨false⟩
    let Ti := mixEncoder hab T0 (idEncoder.{0, 0})
    obtain ⟨hfeas_i, hcomp_eq⟩ := ibCompression_mixEncoder diagonalBoolMeasure hab
      (isFeasibleEncoder_constEncoder diagonalBoolMeasure (ULift.{0, 0} Bool) ⟨false⟩)
      isFeasibleEncoder_idEncoder_diagonalBool
    have hrel_eq := ibRelevance_mixEncoder diagonalBoolMeasure hab hfin T0 (idEncoder.{0, 0})
    have hcomp_i : ibCompression diagonalBoolMeasure Ti = i := by
      dsimp only [Ti]
      rw [hcomp_eq, ibCompression_constEncoder, ibCompression_idEncoder_diagonalBool]
      dsimp only [a, b]
      simp only [mul_zero, zero_add]
      exact div_mul_cancel₀ i hlog.ne'
    have hrel_i : ibRelevance diagonalBoolMeasure Ti = i := by
      dsimp only [Ti]
      rw [hrel_eq, ibRelevance_constEncoder, ibRelevance_idEncoder_diagonalBool]
      dsimp only [a, b]
      simp only [mul_zero, zero_add]
      exact div_mul_cancel₀ i hlog.ne'
    exact csInf_le hbdd ⟨Ti, hfeas_i, hrel_i.ge, hcomp_i⟩
  · refine le_csInf hne ?_
    rintro r ⟨T, hT, hrel, rfl⟩
    exact hrel.trans (ibRelevance_le_ibCompression hT)

/-- **Counterexample to Appendix G Theorem 3 (`main.tex` lines 661–665)**: on
`diagonalBoolMeasure` ($r_{\max} = \log 2$), taking $r = 2 \log 2 \in [0, \infty)$ gives
$F_{\mathrm{IB},\max}(2 \log 2) = \log 2$, so no $i \in \mathbb{R}$ can satisfy
$(2 \log 2, F_{\mathrm{IB},\max}(2 \log 2)) = (F_{\mathrm{IB},\min}(i), i)$ (which forces
$i = \log 2$ and $F_{\mathrm{IB},\min}(\log 2) = \log 2 < 2 \log 2$). -/
theorem erratum3_appendixG_thm3_counterexample_at_two_log_two :
    2 * Real.log 2 ∈ Ici (0 : ℝ) ∧
      ibFunctional diagonalBoolMeasure (2 * Real.log 2) = Real.log 2 ∧
      ∀ i : ℝ, (2 * Real.log 2, ibFunctional diagonalBoolMeasure (2 * Real.log 2)) ≠
        (ibDualFunctional diagonalBoolMeasure i, i) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr_mem : 2 * Real.log 2 ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
  have hf_val : ibFunctional diagonalBoolMeasure (2 * Real.log 2) = Real.log 2 :=
    ibFunctional_diagonalBool_eq_of_log_two_le (by linarith)
  refine ⟨hr_mem, hf_val, fun i heq ↦ ?_⟩
  rw [hf_val, Prod.mk.injEq] at heq
  obtain ⟨hdual, rfl⟩ := heq
  rw [ibDualFunctional_diagonalBool_eq_of_le_log_two hlog.le le_rfl] at hdual
  linarith

/-- Negation of the unqualified $\forall r \in [0, \infty)$ IB curve duality claim in Appendix G
Theorem 3 (`main.tex` lines 661–665). -/
theorem erratum3_not_forall_nonneg_ibCurve_duality :
    ¬ (∀ r ∈ Ici (0 : ℝ), ∃ i : ℝ,
      (r, ibFunctional diagonalBoolMeasure r) = (ibDualFunctional diagonalBoolMeasure i, i)) := by
  intro hall
  obtain ⟨hr_mem, _, hne⟩ := erratum3_appendixG_thm3_counterexample_at_two_log_two
  obtain ⟨i, hi⟩ := hall (2 * Real.log 2) hr_mem
  exact hne i hi

/-- **Exact IB curve duality domain on `diagonalBoolMeasure`**: $(r, F_{\mathrm{IB},\max}(r)) =
(F_{\mathrm{IB},\min}(i), i)$ admits a solution $i \in \mathbb{R}$ if and only if
$r \in [0, \log 2] = [0, r_{\max}]$. -/
theorem erratum3_repaired_diagonalBool_duality_iff {r : ℝ} (hr0 : 0 ≤ r) :
    (∃ i : ℝ, (r, ibFunctional diagonalBoolMeasure r) =
      (ibDualFunctional diagonalBoolMeasure i, i)) ↔ r ∈ Icc (0 : ℝ) (Real.log 2) := by
  constructor
  · rintro ⟨i, heq⟩
    rw [Prod.mk.injEq] at heq
    obtain ⟨hdual, rfl⟩ := heq
    have hi0 : 0 ≤ ibFunctional diagonalBoolMeasure r :=
      ibFunctional_nonneg diagonalBoolMeasure mutualInfo_diagonalBoolMeasure_ne_top hr0
    have hi_le : ibFunctional diagonalBoolMeasure r ≤ Real.log 2 :=
      (ibFunctional_le_ibTargetInfo diagonalBoolMeasure
        mutualInfo_diagonalBoolMeasure_ne_top hr0).trans_eq
        binaryChannelPairLaw_nondegenerate.2.2.1
    rw [ibDualFunctional_diagonalBool_eq_of_le_log_two hi0 hi_le] at hdual
    exact ⟨hr0, hdual ▸ hi_le⟩
  · rintro ⟨hr0', hr_le⟩
    refine ⟨r, ?_⟩
    rw [ibFunctional_diagonalBool_eq_of_le_log_two hr0' hr_le,
      ibDualFunctional_diagonalBool_eq_of_le_log_two hr0' hr_le]

/-- **Repaired Appendix G Theorem 3 (`main.tex` lines 661–665)**: when $F_{\mathrm{IB},\max}$ is
strictly increasing and attained on $[0, r_{\max}]$, every point $(r, F_{\mathrm{IB},\max}(r))$
with $r \in [0, r_{\max}]$ satisfies $(r, F_{\mathrm{IB},\max}(r)) =
(F_{\mathrm{IB},\min}(i), i)$ for $i = F_{\mathrm{IB},\max}(r)$. -/
theorem erratum3_repaired_ibCurve_duality_of_strictMonoOn.{u, v} {α : Type u} {β : Type v}
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤)
    {rMax : ℝ} (hmono : StrictMonoOn (ibFunctional ρ) (Icc 0 rMax))
    (hattain : ∀ r ∈ Icc 0 rMax, ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T ≤ r ∧ ibRelevance ρ T = ibFunctional ρ r)
    {r : ℝ} (hr : r ∈ Icc 0 rMax) :
    ∃ i : ℝ, (r, ibFunctional ρ r) = (ibDualFunctional ρ i, i) := by
  let i := ibFunctional ρ r
  refine ⟨i, ?_⟩
  rw [Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  rw [ibDualFunctional_def]
  obtain ⟨Tstar, hTstar_feas, hTstar_comp, hTstar_rel⟩ := hattain r hr
  have hne : ({r' : ℝ | ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T ∧ ibCompression ρ T = r'}).Nonempty :=
    ⟨ibCompression ρ Tstar, Tstar, hTstar_feas, hTstar_rel.ge, rfl⟩
  have hbdd : BddBelow {r' : ℝ | ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T ∧ ibCompression ρ T = r'} :=
    ⟨0, by rintro r' ⟨T, _, _, rfl⟩; exact ibCompression_nonneg ρ T⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r' ⟨T, hT_feas, hT_rel, rfl⟩
    by_contra hlt
    push Not at hlt
    have hr'_mem : ibCompression ρ T ∈ Icc 0 rMax :=
      ⟨ibCompression_nonneg ρ T, hlt.le.trans hr.2⟩
    have hf_lt : ibFunctional ρ (ibCompression ρ T) < i := hmono hr'_mem hr hlt
    have hle_sup : ibRelevance ρ T ≤ ibFunctional ρ (ibCompression ρ T) :=
      le_csSup
        ⟨ibTargetInfo ρ, by rintro y ⟨T', _, _, rfl⟩; exact ibRelevance_le_ibTargetInfo hρ T'⟩
        ⟨T, hT_feas, le_rfl, rfl⟩
    linarith
  · exact (csInf_le hbdd ⟨Tstar, hTstar_feas, hTstar_rel.ge, rfl⟩).trans hTstar_comp

end Erratum3DualRange

end Papers.arxiv_1911_11000

end
