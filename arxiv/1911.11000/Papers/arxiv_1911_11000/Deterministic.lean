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
public import Mathlib.Analysis.Convex.Deriv

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The Information Bottleneck in Deterministic Scenarios

Piecewise-linear geometry of the Information Bottleneck (IB) functional and non-explorability of the
IB curve via the standard linear IB Lagrangian $\mathcal{L}_{\mathrm{IB}}(T; \beta) =
I(T; Y) - \beta I(X; T)$ when $Y = f(X)$ is a deterministic measurable function of $X$
(`arXiv:1911.11000v2`, Section 3 and Appendix B):

1. **Deterministic target relation and canonical target encoder**: `IsDeterministicPair ρ f` and
   `detTargetEncoder`, achieving $(I(X; T), I(T; Y)) = (I(X; Y), I(X; Y))$ whenever
   $I(X; Y) < \infty$, together with reverse Markov chain vanishing $I(Y; X \mid T) = 0$ for
   sufficient representations and affine time-sharing achievability across $[0, I(X; Y)]$.
2. **Piecewise-linear IB curve**: $F_{\mathrm{IB},\max}(r) = \min(r, I(X; Y))$ for all $r \ge 0$,
   characterization of optimal encoders on `ibCurve`, and derivative / corner kink structure at
   $r = I(X; Y)$.
3. **Non-explorability via the IB Lagrangian**: exact characterization of maximizers at $\beta = 1$,
   $\beta = 0$ (both over feasible encoders and over unconstrained Markov encoders), and all
   $\beta \in (0, 1)$, establishing the upper bound chain
   $\mathcal{L}_{\mathrm{IB}}(T; \beta) \le (1 - \beta) I(T; Y) \le (1 - \beta) I(X; Y)$ and showing
   that every $\beta \in (0, 1)$ collapses to the single corner $(I(X; Y), I(X; Y))$.
4. **Concrete non-degenerate witnesses**: instantiation on `diagonalBoolMeasure` and on the
   two-bit-to-one-bit law `redundantBoolPairMeasure`.

## Main declarations

* `Papers.arxiv_1911_11000.IsDeterministicPair`,
  `Papers.arxiv_1911_11000.detTargetEncoder`,
  `Papers.arxiv_1911_11000.exists_feasibleEncoder_compression_eq_relevance`.
* `Papers.arxiv_1911_11000.ibFunctional_eq_self_of_isDeterministicPair`,
  `Papers.arxiv_1911_11000.ibFunctional_eq_ibTargetInfo_of_isDeterministicPair`,
  `Papers.arxiv_1911_11000.ibFunctional_eq_min_of_isDeterministicPair`,
  `Papers.arxiv_1911_11000.ibCurve_eq_of_isDeterministicPair`.
* `Papers.arxiv_1911_11000.IsIBLagrangianMaximizer`,
  `Papers.arxiv_1911_11000.IsIBLagrangianSupAchiever`,
  `Papers.arxiv_1911_11000.exists_isIBLagrangianMaximizer_one`,
  `Papers.arxiv_1911_11000.isIBLagrangianMaximizer_eq_zero_iff_of_gt_ibTargetInfo`,
  `Papers.arxiv_1911_11000.ibLagrangian_le_one_sub_mul_ibRelevance`,
  `Papers.arxiv_1911_11000.ibLagrangian_eq_one_sub_mul_ibTargetInfo_iff`,
  `Papers.arxiv_1911_11000.isIBLagrangianMaximizer_iff_of_mem_Ioo`,
  `Papers.arxiv_1911_11000.det_ibCurve_not_explorable`.
* `Papers.arxiv_1911_11000.diagonalBoolMeasure_deterministic_witness`,
  `Papers.arxiv_1911_11000.redundantBoolPairMeasure_part_two_witness`.

## Source correspondence

In `main.tex` (`arXiv:1911.11000v2`):
* Section 3 (`sec:ib_deterministic`, `prop:ib_curve_linear`, `th:ib_curve_piecewise_linear`,
  `eq:ib_curve_det_1`): `IsDeterministicPair`, `ibFunctional_eq_self_of_isDeterministicPair`,
  `ibFunctional_eq_ibTargetInfo_of_isDeterministicPair`,
  `ibFunctional_eq_min_of_isDeterministicPair`, `ibCurve_eq_of_isDeterministicPair`,
  `ibRelevance_eq_ibCompression_of_mem_ibCurve`, `ibRelevance_eq_ibTargetInfo_of_mem_ibCurve`.
* Section 3 (`th:det_ib_curve_not_explorable`): `IsIBLagrangianMaximizer`,
  `IsIBLagrangianSupAchiever`, `isIBLagrangianMaximizer_one_iff`,
  `exists_isIBLagrangianMaximizer_one`, `isIBLagrangianMaximizer_zero_iff`,
  `isIBLagrangianSupAchiever_iff_ibRelevance_eq`,
  `isIBLagrangianMaximizer_eq_zero_iff_of_gt_ibTargetInfo`,
  `isIBLagrangianMaximizer_iff_of_mem_Ioo`, `det_ibCurve_not_explorable`.
* Appendix B (`app:det_ib_curve_not_explorable`, `eq:upper_bound_lagr_for_th`):
  `ibCompression_le_of_isIBLagrangianMaximizer_of_lt`,
  `hasDerivAt_ibFunctional_one_of_isDeterministicPair`,
  `hasDerivAt_ibFunctional_zero_of_isDeterministicPair`,
  `not_differentiableAt_ibFunctional_ibTargetInfo`,
  `ibLagrangian_le_one_sub_mul_ibRelevance`, `one_sub_mul_ibRelevance_le_ibTargetInfo`,
  `ibLagrangian_eq_one_sub_mul_ibTargetInfo_iff`,
  `ibFunctional_sub_mul_le_one_sub_mul_ibTargetInfo`.

## Formalization notes

In `main.tex` (`arXiv:1911.11000v2`), Appendix B (`app:det_ib_curve_not_explorable`, line 468),
the second occurrence of $\beta = 1$ for points on the IB curve with
$I(X; T) \ge \lim_{\epsilon \to 0^+} \{I(X; Y) + \epsilon\}$ is a typographical slip for
$\beta = 0$ (matching item 2 on line 464). With $\beta = 0$ on $(I(X; Y), \infty)$, the concave
slope-monotonicity argument and all conclusions of Theorem 1 hold as stated.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_1911_11000

/-! ### Deterministic pair relation and IB Lagrangian optimality predicates -/

section DeterministicDefs

universe u v

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- Deterministic functional dependence $Y = f(X)$ almost everywhere under a joint measure $\rho$ on
$\alpha \times \beta$. -/
def IsDeterministicPair (ρ : Measure (α × β)) (f : α → β) : Prop :=
  Measurable f ∧ (fun p : α × β ↦ p.2) =ᵐ[ρ] (fun p : α × β ↦ f p.1)

lemma isDeterministicPair_def (ρ : Measure (α × β)) (f : α → β) :
    IsDeterministicPair ρ f =
      (Measurable f ∧ (fun p : α × β ↦ p.2) =ᵐ[ρ] (fun p : α × β ↦ f p.1)) := rfl

lemma isDeterministicPair_iff (ρ : Measure (α × β)) (f : α → β) :
    IsDeterministicPair ρ f ↔
      Measurable f ∧ (fun p : α × β ↦ p.2) =ᵐ[ρ] (fun p : α × β ↦ f p.1) := Iff.rfl

/-- Under `IsDeterministicPair ρ f`, the target coordinate `ibY T` agrees almost everywhere with
`f ∘ ibX T` under `ibJointMeasure ρ T`. -/
theorem ibY_ae_eq_comp_ibX {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {f : α → β}
    (hdet : IsDeterministicPair ρ f) (T : MarkovEncoder.{u, v} α) :
    ibY T =ᵐ[ibJointMeasure ρ T] (f ∘ ibX T) := by
  let S : Set (α × β) := {p | p.2 ≠ f p.1}
  let N : Set (α × β) := toMeasurable ρ S
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable ρ S
  have hS_zero : ρ S = 0 := by
    have hae := hdet.2
    rwa [Filter.EventuallyEq, ae_iff] at hae
  have hN_zero : ρ N = 0 := by rw [measure_toMeasurable, hS_zero]
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {ω : (α × β) × T.Rep | ¬ibY T ω = (f ∘ ibX T) ω} ⊆ Prod.fst ⁻¹' N :=
    fun ω hω ↦ subset_toMeasurable ρ S hω
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply measurable_fst hN_meas, ← Measure.fst, fst_ibJointMeasure, hN_zero]

/-- A feasible Markov encoder $T \in \Delta$ maximizes the IB Lagrangian
$\mathcal{L}_{\mathrm{IB}}(\cdot; \beta)$ over all feasible Markov encoders. -/
def IsIBLagrangianMaximizer (ρ : Measure (α × β)) (beta : ℝ) (T : MarkovEncoder.{u, v} α) : Prop :=
  IsFeasibleEncoder ρ T ∧
    ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
      ibLagrangian ρ T' beta ≤ ibLagrangian ρ T beta

lemma isIBLagrangianMaximizer_def (ρ : Measure (α × β)) (beta : ℝ)
    (T : MarkovEncoder.{u, v} α) :
    IsIBLagrangianMaximizer ρ beta T =
      (IsFeasibleEncoder ρ T ∧
        ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
          ibLagrangian ρ T' beta ≤ ibLagrangian ρ T beta) := rfl

lemma isIBLagrangianMaximizer_iff (ρ : Measure (α × β)) (beta : ℝ)
    (T : MarkovEncoder.{u, v} α) :
    IsIBLagrangianMaximizer ρ beta T ↔
      IsFeasibleEncoder ρ T ∧
        ∀ T' : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T' →
          ibLagrangian ρ T' beta ≤ ibLagrangian ρ T beta := Iff.rfl

/-- A Markov encoder $T$ (with finite or infinite compression $I(X; T) \in [0, \infty]$) achieves
the unconstrained $\beta = 0$ supremum $\sup_{T'} I(T'; Y)$ over all Markov encoders
$Y \leftrightarrow X \leftrightarrow T'$. -/
def IsIBLagrangianSupAchiever (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) : Prop :=
  ∀ T' : MarkovEncoder.{u, v} α, ibRelevance ρ T' ≤ ibRelevance ρ T

lemma isIBLagrangianSupAchiever_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    IsIBLagrangianSupAchiever ρ T =
      (∀ T' : MarkovEncoder.{u, v} α, ibRelevance ρ T' ≤ ibRelevance ρ T) := rfl

lemma isIBLagrangianSupAchiever_iff (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    IsIBLagrangianSupAchiever ρ T ↔
      ∀ T' : MarkovEncoder.{u, v} α, ibRelevance ρ T' ≤ ibRelevance ρ T := Iff.rfl

/-- Monotonicity of optimal compression rates with respect to the Lagrange multiplier: if
$\beta_1 < \beta_2$ and $T_1, T_2$ maximize $\mathcal{L}_{\mathrm{IB}}(\cdot; \beta_1)$ and
$\mathcal{L}_{\mathrm{IB}}(\cdot; \beta_2)$ respectively, then $I(X; T_2) \le I(X; T_1)$. -/
theorem ibCompression_le_of_isIBLagrangianMaximizer_of_lt {ρ : Measure (α × β)}
    {beta₁ beta₂ : ℝ} {T₁ T₂ : MarkovEncoder.{u, v} α} (hβ : beta₁ < beta₂)
    (h₁ : IsIBLagrangianMaximizer ρ beta₁ T₁) (h₂ : IsIBLagrangianMaximizer ρ beta₂ T₂) :
    ibCompression ρ T₂ ≤ ibCompression ρ T₁ := by
  have hle₁ := h₁.2 T₂ h₂.1
  have hle₂ := h₂.2 T₁ h₁.1
  rw [ibLagrangian_def, ibLagrangian_def] at hle₁ hle₂
  have hmul : 0 ≤ (beta₂ - beta₁) * (ibCompression ρ T₁ - ibCompression ρ T₂) := by linarith
  have hpos : 0 < beta₂ - beta₁ := sub_pos.2 hβ
  nlinarith

private lemma ibJointMeasure_eq_map_of_deterministic (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) {g : α → T.Rep} (hg : Measurable g)
    (hker : T.kernel = Kernel.deterministic g hg) :
    ibJointMeasure ρ T = ρ.map (fun p : α × β ↦ (p, g p.1)) := by
  refine Measure.ext fun s hs ↦ ?_
  have hm : Measurable (fun p : α × β ↦ (p, g p.1)) := measurable_id.prodMk (hg.comp measurable_fst)
  rw [ibJointMeasure_def, Measure.compProd_apply hs, Measure.map_apply hm hs,
    ← lintegral_indicator_one (hm hs)]
  refine lintegral_congr fun p ↦ ?_
  rw [Kernel.comap_apply, hker, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  by_cases hp : (p, g p.1) ∈ s <;> simp [hp]

private lemma mutualInfo_map_prodMap_right_inv {γ : Type*} [MeasurableSpace γ]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] {u : β → γ} {d : γ → β}
    (hu : Measurable u) (hd : Measurable d) (hinv : ∀ y, d (u y) = y) :
    mutualInfo (ρ.map (Prod.map id u)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ measurable_id hu) ?_
  have hback : ρ = (ρ.map (Prod.map (id : α → α) u)).map (Prod.map (id : α → α) d) := by
    rw [Measure.map_map (measurable_id.prodMap hd) (measurable_id.prodMap hu)]
    have hid : Prod.map (id : α → α) d ∘ Prod.map (id : α → α) u = id :=
      funext fun ⟨_, y⟩ ↦ Prod.ext rfl (hinv y)
    rw [hid]
    exact Measure.map_id.symm
  conv_lhs => rw [hback]
  exact mutualInfo_map_prodMap_le _ measurable_id hd

end DeterministicDefs

/-! ### Deterministic target encoder and DPI Lagrangian bounds -/

section TargetEncoderCompression

universe u v

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- Deterministic Markov encoder $T = f(X)$ (lifted to `ULift.{u, v} β`), mapping each input $x$
deterministically to its target label $f(x)$. -/
def detTargetEncoder {f : α → β} (hf : Measurable f) : MarkovEncoder.{u, v} α where
  Rep := ULift.{u, v} β
  instBorel := standardBorelSpace_ulift
  kernel := Kernel.deterministic (fun x ↦ ULift.up.{u, v} (f x)) (measurable_up.comp hf)

/-- Under `IsDeterministicPair ρ f`, the deterministic target encoder $T = f(X)$ has extended-real
compression $I_{\infty}(X; T) = I_{\infty}(X; Y)$. -/
theorem ibCompressionE_detTargetEncoder {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) :
    ibCompressionE ρ (detTargetEncoder hdet.1) = mutualInfo ρ := by
  let T := detTargetEncoder (α := α) hdet.1
  let upRep : β → T.Rep := ULift.up.{u, v}
  have hup : Measurable upRep := measurable_up
  have hjoint : ibJointMeasure ρ T = ρ.map (fun p : α × β ↦ (p, upRep (f p.1))) :=
    ibJointMeasure_eq_map_of_deterministic ρ T (hup.comp hdet.1) rfl
  have hmXT : Measurable (fun ω : (α × β) × T.Rep ↦ (ibX T ω, ibT T ω)) :=
    (measurable_ibX T).prodMk (measurable_ibT T)
  have hm1 : Measurable (fun p : α × β ↦ (p, upRep (f p.1))) :=
    measurable_id.prodMk (hup.comp (hdet.1.comp measurable_fst))
  have hmap : (ibJointMeasure ρ T).map (fun ω ↦ (ibX T ω, ibT T ω)) =
      ρ.map (Prod.map id upRep) := by
    rw [hjoint, Measure.map_map hmXT hm1]
    refine Measure.map_congr ?_
    filter_upwards [hdet.2] with ⟨x, y⟩ hp
    dsimp only [Function.comp_apply, ibX_apply, ibT_apply, Prod.map_apply, id_eq] at hp ⊢
    rw [hp]
  rw [ibCompressionE_def, mutualInfoRV_def, hmap]
  exact mutualInfo_map_prodMap_right_inv ρ hup
    (measurable_down : Measurable (ULift.down : T.Rep → β)) fun _ ↦ rfl

/-- Whenever `mutualInfo ρ ≠ ⊤`, the deterministic target encoder $T = f(X)$ is feasible
($I(X; T) < \infty$), even if $X$ itself has infinite entropy. -/
theorem isFeasibleEncoder_detTargetEncoder {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤) :
    IsFeasibleEncoder ρ (detTargetEncoder hdet.1) := by
  rw [isFeasibleEncoder_iff, ibCompressionE_detTargetEncoder hdet]
  exact hρ

/-- Under `IsDeterministicPair ρ f`, the deterministic target encoder $T = f(X)$ has real-valued
compression $I(X; T) = I(X; Y)$. -/
theorem ibCompression_detTargetEncoder {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) :
    ibCompression ρ (detTargetEncoder hdet.1) = ibTargetInfo ρ := by
  rw [ibCompression_def, ← ibCompressionE_def, ibCompressionE_detTargetEncoder hdet,
    ibTargetInfo_def]

end TargetEncoderCompression

section GeneralStandardBorelBounds

universe u v

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [StandardBorelSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

private lemma ibFeasibleRelSet_bddAbove (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) (r : ℝ) :
    BddAbove {y : ℝ | ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T ≤ r ∧ ibRelevance ρ T = y} :=
  ⟨ibTargetInfo ρ, by rintro y ⟨T, _, _, rfl⟩; exact ibRelevance_le_ibTargetInfo hρ T⟩

/-- At $\beta = 1$, a Markov encoder maximizes $\mathcal{L}_{\mathrm{IB}}(\cdot; 1)$ over all
feasible encoders if and only if it is feasible and achieves $I(T; Y) = I(X; T)$, with optimal
Lagrangian value $0$. -/
theorem isIBLagrangianMaximizer_one_iff {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {T : MarkovEncoder.{u, v} α} :
    IsIBLagrangianMaximizer ρ 1 T ↔
      IsFeasibleEncoder ρ T ∧ ibRelevance ρ T = ibCompression ρ T := by
  constructor
  · rintro ⟨hT, hmax⟩
    have h0 : 0 ≤ ibLagrangian ρ T 1 := by
      let u0 : ULift.{max u v, 0} Unit := ⟨()⟩
      have hconst := hmax (constEncoder (ULift.{max u v, 0} Unit) u0)
        (isFeasibleEncoder_constEncoder ρ (ULift.{max u v, 0} Unit) u0)
      rwa [ibLagrangian_def, ibRelevance_constEncoder, ibCompression_constEncoder, mul_zero,
        sub_zero] at hconst
    rw [ibLagrangian_def, one_mul, sub_nonneg] at h0
    exact ⟨hT, le_antisymm (ibRelevance_le_ibCompression hT) h0⟩
  · rintro ⟨hT, heq⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    rw [ibLagrangian_def, ibLagrangian_def, one_mul, one_mul, heq, sub_self]
    exact sub_nonpos.2 (ibRelevance_le_ibCompression hT')

/-- Every $\beta = 1$ maximizer has vanishing IB Lagrangian $\mathcal{L}_{\mathrm{IB}}(T; 1) = 0$
and compression rate in $[0, I(X; Y)]$. -/
theorem ibLagrangian_one_and_mem_Icc_of_maximizer {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {T : MarkovEncoder.{u, v} α}
    (hmax : IsIBLagrangianMaximizer ρ 1 T) :
    ibLagrangian ρ T 1 = 0 ∧ ibCompression ρ T ∈ Icc 0 (ibTargetInfo ρ) := by
  obtain ⟨_, heq⟩ := isIBLagrangianMaximizer_one_iff.1 hmax
  refine ⟨by rw [ibLagrangian_def, one_mul, heq, sub_self], ibCompression_nonneg ρ T, ?_⟩
  rw [← heq]
  exact ibRelevance_le_ibTargetInfo hρ T

/-- First DPI Lagrangian bound: for $\beta \ge 0$ and any feasible encoder $T$,
$\mathcal{L}_{\mathrm{IB}}(T; \beta) \le (1 - \beta) I(T; Y)$. -/
theorem ibLagrangian_le_one_sub_mul_ibRelevance {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T) {beta : ℝ} (hbeta : 0 ≤ beta) :
    ibLagrangian ρ T beta ≤ (1 - beta) * ibRelevance ρ T := by
  rw [ibLagrangian_def]
  have hdpi := ibRelevance_le_ibCompression hT
  nlinarith

/-- Second DPI Lagrangian bound: for $\beta \le 1$ and `mutualInfo ρ ≠ ⊤`,
$(1 - \beta) I(T; Y) \le (1 - \beta) I(X; Y)$. -/
theorem one_sub_mul_ibRelevance_le_ibTargetInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) (T : MarkovEncoder.{u, v} α) {beta : ℝ} (hbeta : beta ≤ 1) :
    (1 - beta) * ibRelevance ρ T ≤ (1 - beta) * ibTargetInfo ρ :=
  mul_le_mul_of_nonneg_left (ibRelevance_le_ibTargetInfo hρ T) (sub_nonneg.2 hbeta)

/-- For $\beta \in (0, 1)$ and any feasible encoder $T$, the upper bound
$\mathcal{L}_{\mathrm{IB}}(T; \beta) \le (1 - \beta) I(X; Y)$ holds with equality if and only if
$I(X; T) = I(X; Y)$ and $I(T; Y) = I(X; Y)$. -/
theorem ibLagrangian_eq_one_sub_mul_ibTargetInfo_iff {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T)
    {beta : ℝ} (hbeta : beta ∈ Ioo 0 1) :
    ibLagrangian ρ T beta = (1 - beta) * ibTargetInfo ρ ↔
      ibCompression ρ T = ibTargetInfo ρ ∧ ibRelevance ρ T = ibTargetInfo ρ := by
  rw [ibLagrangian_def]
  have h1 := ibRelevance_le_ibCompression hT
  have h2 := ibRelevance_le_ibTargetInfo hρ T
  have hb0 := hbeta.1
  have hb1 := hbeta.2
  constructor
  · intro heq
    constructor <;> nlinarith
  · rintro ⟨hc, hr⟩
    rw [hc, hr]
    ring

/-- Supporting-line bound on the IB functional: for every $\beta \in [0, 1]$ and $r \ge 0$,
$F_{\mathrm{IB},\max}(r) - \beta r \le (1 - \beta) I(X; Y)$. -/
theorem ibFunctional_sub_mul_le_one_sub_mul_ibTargetInfo {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] (hρ : mutualInfo ρ ≠ ⊤) {beta : ℝ} (hbeta : beta ∈ Icc 0 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ibFunctional ρ r - beta * r ≤ (1 - beta) * ibTargetInfo ρ := by
  have h1 := ibFunctional_le_self ρ hr
  have h2 := ibFunctional_le_ibTargetInfo ρ hρ hr
  have hb0 := hbeta.1
  have hb1 := hbeta.2
  nlinarith

end GeneralStandardBorelBounds

/-! ### Piecewise-linear IB curve and non-explorability in deterministic scenarios -/

section SufficientEncoderAndCurve

universe u v

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- If the target $Y$ is almost everywhere a measurable function $g(T)$ of a Markov encoder $T$,
then the reverse Markov chain $X \leftrightarrow T \leftrightarrow Y$ holds
(`condMutualInfoRV (ibY T) (ibX T) (ibT T) = 0`) and $T$ retains all target information
$I(T; Y) = I(X; Y)$. -/
theorem condMutualInfoRV_and_ibRelevance_of_ae_eq_comp {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {T : MarkovEncoder.{u, v} α} {g : T.Rep → β} (hg : Measurable g)
    (hae : ibY T =ᵐ[ibJointMeasure ρ T] (g ∘ ibT T)) :
    condMutualInfoRV (ibY T) (ibX T) (ibT T) (ibJointMeasure ρ T) = 0 ∧
      mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T) = mutualInfo ρ ∧
      ibRelevance ρ T = ibTargetInfo ρ := by
  let P := ibJointMeasure ρ T
  have hX := (measurable_ibX (β := β) T).aemeasurable (μ := P)
  have hY := (measurable_ibY (β := β) T).aemeasurable (μ := P)
  have hT := (measurable_ibT (β := β) T).aemeasurable (μ := P)
  have hmap_cmi : (P.map fun ω ↦ (ibT (β := β) T ω, (ibY T ω, ibX T ω))) =
      P.map fun ω ↦ (ibT (β := β) T ω, ((g ∘ ibT T) ω, ibX T ω)) := by
    refine Measure.map_congr ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  have hcongr : ∀ {μ₁ μ₂ : Measure (T.Rep × (β × α))} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      μ₁ = μ₂ → ∫⁻ z, mutualInfo (μ₁.condKernel z) ∂μ₁.fst =
        ∫⁻ z, mutualInfo (μ₂.condKernel z) ∂μ₂.fst := by
    rintro μ _ _ _ rfl; rfl
  have hcmi : condMutualInfoRV (ibY T) (ibX T) (ibT T) P = 0 := by
    rw [condMutualInfoRV_def]
    exact (hcongr hmap_cmi).trans (condMutualInfoRV_comp_eq_zero hT hg hX)
  have hXY : mutualInfoRV (ibX (β := β) T) (ibY T) P = mutualInfo ρ := by
    rw [mutualInfoRV_def]
    change mutualInfo P.fst = mutualInfo ρ
    rw [fst_ibJointMeasure]
  have hge : mutualInfo ρ ≤ mutualInfoRV (ibT T) (ibY T) P := by
    rw [← hXY]
    exact mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero hT hY hX hcmi
  have heq : mutualInfoRV (ibT T) (ibY T) P = mutualInfo ρ :=
    le_antisymm (mutualInfoRV_ibT_ibY_le_mutualInfo ρ T) hge
  refine ⟨hcmi, heq, ?_⟩
  rw [ibRelevance_def, heq, ibTargetInfo_def]

/-- Under `IsDeterministicPair ρ f`, the deterministic target encoder $T = f(X)$ achieves full
target relevance $I(T; Y) = I(X; Y)$. -/
theorem ibRelevance_detTargetEncoder {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) :
    ibRelevance ρ (detTargetEncoder hdet.1) = ibTargetInfo ρ := by
  let T := detTargetEncoder (α := α) hdet.1
  let upRep : β → T.Rep := ULift.up.{u, v}
  let downRep : T.Rep → β := ULift.down.{u, v}
  have hup : Measurable upRep := measurable_up
  have hdown : Measurable downRep := measurable_down
  have hjoint : ibJointMeasure ρ T = ρ.map (fun p : α × β ↦ (p, upRep (f p.1))) :=
    ibJointMeasure_eq_map_of_deterministic ρ T (hup.comp hdet.1) rfl
  have hm1 : Measurable (fun p : α × β ↦ (p, upRep (f p.1))) :=
    measurable_id.prodMk (hup.comp (hdet.1.comp measurable_fst))
  have haeT : (downRep ∘ ibT (β := β) T) =ᵐ[ibJointMeasure ρ T] (f ∘ ibX T) := by
    rw [Filter.EventuallyEq, ae_iff, hjoint]
    change (ρ.map fun p : α × β ↦ (p, upRep (f p.1)))
        {ω : (α × β) × T.Rep | (downRep ∘ ibT T) ω = (f ∘ ibX T) ω}ᶜ = 0
    rw [Measure.map_apply hm1 ((measurableSet_eq_fun (hdown.comp (measurable_ibT T))
          (hdet.1.comp (measurable_ibX T))).compl)]
    have hemp : (fun p : α × β ↦ (p, upRep (f p.1))) ⁻¹'
        {ω : (α × β) × T.Rep | (downRep ∘ ibT T) ω = (f ∘ ibX T) ω}ᶜ = ∅ := by
      ext p; exact iff_of_false (fun h ↦ h rfl) False.elim
    rw [hemp, measure_empty]
  exact (condMutualInfoRV_and_ibRelevance_of_ae_eq_comp hdown
    ((ibY_ae_eq_comp_ibX hdet T).trans haeT.symm)).2.2

/-- Under `IsDeterministicPair ρ f` with `mutualInfo ρ ≠ ⊤`, every rate $r \in [0, I(X; Y)]$ is
simultaneously achieved as $(I(X; T), I(T; Y)) = (r, r)$ by a feasible time-sharing encoder. -/
theorem exists_feasibleEncoder_compression_eq_relevance {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {f : α → β} (hdet : IsDeterministicPair ρ f)
    (hρ : mutualInfo ρ ≠ ⊤) {r : ℝ} (hr : r ∈ Icc 0 (ibTargetInfo ρ)) :
    ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T = r ∧ ibRelevance ρ T = r := by
  let u0 : ULift.{max u v, 0} Unit := ⟨()⟩
  let T₀ : MarkovEncoder.{u, v} α := constEncoder (ULift.{max u v, 0} Unit) u0
  rcases eq_or_lt_of_le (ibTargetInfo_nonneg ρ) with hzero | hpos
  · have hr0 : r = 0 := le_antisymm (hr.2.trans hzero.symm.le) hr.1
    subst hr0
    exact ⟨T₀, isFeasibleEncoder_constEncoder ρ _ u0,
      ibCompression_constEncoder ρ _ u0, ibRelevance_constEncoder ρ _ u0⟩
  · have hb_nonneg : 0 ≤ r / ibTargetInfo ρ := div_nonneg hr.1 hpos.le
    have hb_le_one : r / ibTargetInfo ρ ≤ 1 := (div_le_one hpos).2 hr.2
    let a : ℝ≥0 := ⟨1 - r / ibTargetInfo ρ, sub_nonneg.2 hb_le_one⟩
    let b : ℝ≥0 := ⟨r / ibTargetInfo ρ, hb_nonneg⟩
    have hab : a + b = 1 := Subtype.ext (sub_add_cancel 1 (r / ibTargetInfo ρ))
    let T₁ : MarkovEncoder.{u, v} α := detTargetEncoder hdet.1
    obtain ⟨hfeas, hcomp⟩ := ibCompression_mixEncoder ρ hab
      (isFeasibleEncoder_constEncoder ρ _ u0) (isFeasibleEncoder_detTargetEncoder hdet hρ)
    have hrel := ibRelevance_mixEncoder ρ hab hρ T₀ T₁
    have hcalc : (a : ℝ) * 0 + (b : ℝ) * ibTargetInfo ρ = r := by
      change (1 - r / ibTargetInfo ρ) * 0 + (r / ibTargetInfo ρ) * ibTargetInfo ρ = r
      rw [mul_zero, zero_add, div_mul_cancel₀ r hpos.ne']
    refine ⟨mixEncoder hab T₀ T₁, hfeas, ?_, ?_⟩
    · rw [hcomp, ibCompression_constEncoder ρ (ULift.{max u v, 0} Unit) u0,
        ibCompression_detTargetEncoder hdet, hcalc]
    · rw [hrel, ibRelevance_constEncoder ρ (ULift.{max u v, 0} Unit) u0,
        ibRelevance_detTargetEncoder hdet, hcalc]

/-- On $[0, I(X; Y)]$, the deterministic IB functional equals the identity $F_{\mathrm{IB},\max}(r)
= r$. -/
theorem ibFunctional_eq_self_of_isDeterministicPair {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {r : ℝ} (hr : r ∈ Icc 0 (ibTargetInfo ρ)) :
    ibFunctional ρ r = r := by
  refine le_antisymm (ibFunctional_le_self ρ hr.1) ?_
  obtain ⟨T, hT, hcomp, hrel⟩ := exists_feasibleEncoder_compression_eq_relevance hdet hρ hr
  rw [ibFunctional_def]
  exact le_csSup (ibFeasibleRelSet_bddAbove ρ hρ r) ⟨T, hT, hcomp.le, hrel⟩

/-- For $r \ge I(X; Y)$, the deterministic IB functional saturates at
$F_{\mathrm{IB},\max}(r) = I(X; Y)$. -/
theorem ibFunctional_eq_ibTargetInfo_of_isDeterministicPair {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {r : ℝ} (hr : ibTargetInfo ρ ≤ r) :
    ibFunctional ρ r = ibTargetInfo ρ := by
  have hr0 : 0 ≤ r := (ibTargetInfo_nonneg ρ).trans hr
  refine le_antisymm (ibFunctional_le_ibTargetInfo ρ hρ hr0) ?_
  rw [ibFunctional_def]
  exact le_csSup (ibFeasibleRelSet_bddAbove ρ hρ r)
    ⟨detTargetEncoder hdet.1, isFeasibleEncoder_detTargetEncoder hdet hρ,
      (ibCompression_detTargetEncoder hdet).le.trans hr, ibRelevance_detTargetEncoder hdet⟩

/-- **Piecewise-linear deterministic IB functional**: under $Y = f(X)$ with $I(X; Y) < \infty$,
$F_{\mathrm{IB},\max}(r) = \min(r, I(X; Y))$ for all $r \ge 0$. -/
theorem ibFunctional_eq_min_of_isDeterministicPair {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {r : ℝ} (hr : 0 ≤ r) :
    ibFunctional ρ r = min r (ibTargetInfo ρ) := by
  rcases le_total r (ibTargetInfo ρ) with hle | hge
  · rw [min_eq_left hle]
    exact ibFunctional_eq_self_of_isDeterministicPair hdet hρ ⟨hr, hle⟩
  · rw [min_eq_right hge]
    exact ibFunctional_eq_ibTargetInfo_of_isDeterministicPair hdet hρ hge

/-- Explicit two-branch piecewise representation of the deterministic IB curve `ibCurve ρ`. -/
theorem ibCurve_eq_of_isDeterministicPair {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤) :
    ibCurve ρ = {p : ℝ × ℝ |
      (p.1 ∈ Ico 0 (ibTargetInfo ρ) ∧ p.2 = p.1) ∨
        (ibTargetInfo ρ ≤ p.1 ∧ p.2 = ibTargetInfo ρ)} := by
  ext ⟨r, y⟩
  rw [ibCurve_def]
  simp only [mem_ofPred_eq, mem_Ico]
  constructor
  · rintro ⟨hr, rfl⟩
    rw [ibFunctional_eq_min_of_isDeterministicPair hdet hρ hr]
    rcases lt_or_ge r (ibTargetInfo ρ) with hlt | hge
    · exact Or.inl ⟨⟨hr, hlt⟩, min_eq_left hlt.le⟩
    · exact Or.inr ⟨hge, min_eq_right hge⟩
  · rintro (⟨⟨hr, hlt⟩, rfl⟩ | ⟨hge, rfl⟩)
    · exact ⟨hr, (ibFunctional_eq_self_of_isDeterministicPair hdet hρ ⟨hr, hlt.le⟩).symm⟩
    · have hr : 0 ≤ r := (ibTargetInfo_nonneg ρ).trans hge
      exact ⟨hr, (ibFunctional_eq_ibTargetInfo_of_isDeterministicPair hdet hρ hge).symm⟩

/-- On the ascending regime $I(X; T) \le I(X; Y)$, any encoder lying on the deterministic IB curve
satisfies $I(T; Y) = I(X; T)$. -/
theorem ibRelevance_eq_ibCompression_of_mem_ibCurve {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {T : MarkovEncoder.{u, v} α} (hmem : ibInfoPoint ρ T ∈ ibCurve ρ)
    (hle : ibCompression ρ T ≤ ibTargetInfo ρ) :
    ibRelevance ρ T = ibCompression ρ T := by
  rw [ibCurve_def, ibInfoPoint_def] at hmem
  exact hmem.2.trans (ibFunctional_eq_self_of_isDeterministicPair hdet hρ ⟨hmem.1, hle⟩)

/-- On the saturated regime $I(X; T) \ge I(X; Y)$, any encoder lying on the deterministic IB curve
satisfies $I(T; Y) = I(X; Y)$. -/
theorem ibRelevance_eq_ibTargetInfo_of_mem_ibCurve {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {T : MarkovEncoder.{u, v} α} (hmem : ibInfoPoint ρ T ∈ ibCurve ρ)
    (hge : ibTargetInfo ρ ≤ ibCompression ρ T) :
    ibRelevance ρ T = ibTargetInfo ρ := by
  rw [ibCurve_def, ibInfoPoint_def] at hmem
  exact hmem.2.trans (ibFunctional_eq_ibTargetInfo_of_isDeterministicPair hdet hρ hge)

/-- On $(0, I(X; Y))$, the deterministic IB functional has derivative $1$. -/
theorem hasDerivAt_ibFunctional_one_of_isDeterministicPair {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {r : ℝ} (hr : r ∈ Ioo 0 (ibTargetInfo ρ)) :
    HasDerivAt (ibFunctional ρ) 1 r := by
  refine (hasDerivAt_id r).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact ibFunctional_eq_self_of_isDeterministicPair hdet hρ ⟨hx.1.le, hx.2.le⟩

/-- On $(I(X; Y), \infty)$, the deterministic IB functional has derivative $0$. -/
theorem hasDerivAt_ibFunctional_zero_of_isDeterministicPair {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {r : ℝ} (hr : ibTargetInfo ρ < r) :
    HasDerivAt (ibFunctional ρ) 0 r := by
  refine (hasDerivAt_const r (ibTargetInfo ρ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact ibFunctional_eq_ibTargetInfo_of_isDeterministicPair hdet hρ hx.le

/-- When $I(X; Y) > 0$, the deterministic IB functional has a non-differentiable corner kink at
$r = I(X; Y)$ (left derivative $1$ on $[0, I(X; Y)]$ and right derivative $0$ on $[I(X; Y),
\infty)$). -/
theorem not_differentiableAt_ibFunctional_ibTargetInfo {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    (hpos : 0 < ibTargetInfo ρ) :
    ¬DifferentiableAt ℝ (ibFunctional ρ) (ibTargetInfo ρ) := by
  intro hdiff
  let I₀ := ibTargetInfo ρ
  have hleft : HasDerivWithinAt (ibFunctional ρ) 1 (Icc 0 I₀) I₀ :=
    ((hasDerivAt_id I₀).hasDerivWithinAt).congr
      (fun x hx ↦ ibFunctional_eq_self_of_isDeterministicPair hdet hρ hx)
      (ibFunctional_eq_self_of_isDeterministicPair hdet hρ ⟨hpos.le, le_rfl⟩)
  have hright : HasDerivWithinAt (ibFunctional ρ) 0 (Ici I₀) I₀ :=
    ((hasDerivAt_const I₀ I₀).hasDerivWithinAt).congr
      (fun x hx ↦ ibFunctional_eq_ibTargetInfo_of_isDeterministicPair hdet hρ hx)
      (ibFunctional_eq_ibTargetInfo_of_isDeterministicPair hdet hρ le_rfl)
  have hd1 := (uniqueDiffOn_Icc hpos I₀ ⟨hpos.le, le_rfl⟩).eq_deriv _
    hdiff.hasDerivAt.hasDerivWithinAt hleft
  have hd0 := (uniqueDiffOn_Ici I₀ I₀ le_rfl).eq_deriv _
    hdiff.hasDerivAt.hasDerivWithinAt hright
  linarith

/-- **Non-explorability at $\beta = 1$**: under `IsDeterministicPair ρ f` and `mutualInfo ρ ≠ ⊤`,
every compression rate $r \in [0, I(X; Y))$ is achieved by a $\beta = 1$ IB Lagrangian maximizer
with $(I(X; T), I(T; Y)) = (r, r)$. -/
theorem exists_isIBLagrangianMaximizer_one {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {r : ℝ} (hr : r ∈ Ico 0 (ibTargetInfo ρ)) :
    ∃ T : MarkovEncoder.{u, v} α,
      IsIBLagrangianMaximizer ρ 1 T ∧
        ibCompression ρ T = r ∧ ibRelevance ρ T = r ∧ ibLagrangian ρ T 1 = 0 := by
  obtain ⟨T, hT, hcomp, hrel⟩ :=
    exists_feasibleEncoder_compression_eq_relevance hdet hρ ⟨hr.1, hr.2.le⟩
  have hmax : IsIBLagrangianMaximizer ρ 1 T :=
    isIBLagrangianMaximizer_one_iff.2 ⟨hT, hrel.trans hcomp.symm⟩
  exact ⟨T, hmax, hcomp, hrel, (ibLagrangian_one_and_mem_Icc_of_maximizer hρ hmax).1⟩

/-- Under `IsDeterministicPair ρ f` and `mutualInfo ρ ≠ ⊤`, a Markov encoder maximizes
$\mathcal{L}_{\mathrm{IB}}(\cdot; 0)$ over feasible encoders if and only if it is feasible and
achieves $I(T; Y) = I(X; Y)$. -/
theorem isIBLagrangianMaximizer_zero_iff {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {T : MarkovEncoder.{u, v} α} :
    IsIBLagrangianMaximizer ρ 0 T ↔
      IsFeasibleEncoder ρ T ∧ ibRelevance ρ T = ibTargetInfo ρ := by
  constructor
  · rintro ⟨hT, hmax⟩
    have hge := hmax (detTargetEncoder hdet.1) (isFeasibleEncoder_detTargetEncoder hdet hρ)
    rw [ibLagrangian_def, ibLagrangian_def, zero_mul, zero_mul, sub_zero, sub_zero,
      ibRelevance_detTargetEncoder hdet] at hge
    exact ⟨hT, le_antisymm (ibRelevance_le_ibTargetInfo hρ T) hge⟩
  · rintro ⟨hT, hrel⟩
    refine ⟨hT, fun T' _ ↦ ?_⟩
    rw [ibLagrangian_def, ibLagrangian_def, zero_mul, zero_mul, sub_zero, sub_zero, hrel]
    exact ibRelevance_le_ibTargetInfo hρ T'

/-- Under `IsDeterministicPair ρ f` and `mutualInfo ρ ≠ ⊤`, an encoder achieves the unconstrained
$\beta = 0$ supremum $\sup_{T'} I(T'; Y)$ over all Markov encoders (including those with
$I(X; T') = \infty$) if and only if $I(T; Y) = I(X; Y)$. -/
theorem isIBLagrangianSupAchiever_iff_ibRelevance_eq {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {T : MarkovEncoder.{u, v} α} :
    IsIBLagrangianSupAchiever ρ T ↔ ibRelevance ρ T = ibTargetInfo ρ := by
  constructor
  · intro hsup
    have hge := hsup (detTargetEncoder hdet.1)
    rw [ibRelevance_detTargetEncoder hdet] at hge
    exact le_antisymm (ibRelevance_le_ibTargetInfo hρ T) hge
  · intro hrel T'
    rw [hrel]
    exact ibRelevance_le_ibTargetInfo hρ T'

/-- **Non-explorability at $\beta = 0$**: any feasible encoder $T$ in the strictly over-allocated
regime $I(X; T) > I(X; Y)$ with $I(T; Y) = I(X; Y)$ achieves the unconstrained $\beta = 0$ supremum
and maximizes $\mathcal{L}_{\mathrm{IB}}(\cdot; \beta)$ for $\beta \ge 0$ if and only if
$\beta = 0$. -/
theorem isIBLagrangianMaximizer_eq_zero_iff_of_gt_ibTargetInfo {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T)
    (hgt : ibTargetInfo ρ < ibCompression ρ T) (hrel : ibRelevance ρ T = ibTargetInfo ρ) :
    IsIBLagrangianSupAchiever ρ T ∧
      ∀ {beta : ℝ}, 0 ≤ beta → (IsIBLagrangianMaximizer ρ beta T ↔ beta = 0) := by
  refine ⟨(isIBLagrangianSupAchiever_iff_ibRelevance_eq hdet hρ).2 hrel, fun {beta} hbeta ↦ ?_⟩
  constructor
  · intro hmax
    have hcmp := hmax.2 (detTargetEncoder hdet.1) (isFeasibleEncoder_detTargetEncoder hdet hρ)
    rw [ibLagrangian_def, ibLagrangian_def, ibRelevance_detTargetEncoder hdet,
      ibCompression_detTargetEncoder hdet, hrel] at hcmp
    nlinarith
  · rintro rfl
    exact (isIBLagrangianMaximizer_zero_iff hdet hρ).2 ⟨hT, hrel⟩

/-- Whenever a feasible encoder $T_{\mathrm{hi}}$ achieves $I(T_{\mathrm{hi}}; Y) = I(X; Y)$ with
strictly redundant compression $I(X; T_{\mathrm{hi}}) > I(X; Y)$, every intermediate compression
level $r \in (I(X; Y), I(X; T_{\mathrm{hi}})]$ is achieved by a $\beta = 0$ maximizer. -/
theorem exists_isIBLagrangianMaximizer_zero_of_gt_ibTargetInfo {ρ : Measure (α × β)}
    [IsProbabilityMeasure ρ] {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {T_hi : MarkovEncoder.{u, v} α} (hT_hi : IsFeasibleEncoder ρ T_hi)
    (hgt : ibTargetInfo ρ < ibCompression ρ T_hi) (hrel_hi : ibRelevance ρ T_hi = ibTargetInfo ρ)
    {r : ℝ} (hr : r ∈ Ioc (ibTargetInfo ρ) (ibCompression ρ T_hi)) :
    ∃ T : MarkovEncoder.{u, v} α,
      IsIBLagrangianMaximizer ρ 0 T ∧ IsIBLagrangianSupAchiever ρ T ∧
        ibCompression ρ T = r ∧ ibRelevance ρ T = ibTargetInfo ρ := by
  have hden : 0 < ibCompression ρ T_hi - ibTargetInfo ρ := sub_pos.2 hgt
  have hb0 : 0 ≤ (r - ibTargetInfo ρ) / (ibCompression ρ T_hi - ibTargetInfo ρ) :=
    div_nonneg (sub_nonneg.2 hr.1.le) hden.le
  have hb1 : (r - ibTargetInfo ρ) / (ibCompression ρ T_hi - ibTargetInfo ρ) ≤ 1 :=
    (div_le_one hden).2 (sub_le_sub_right hr.2 _)
  let b : ℝ≥0 := ⟨(r - ibTargetInfo ρ) / (ibCompression ρ T_hi - ibTargetInfo ρ), hb0⟩
  let a : ℝ≥0 := ⟨1 - b, sub_nonneg.2 hb1⟩
  have hab : a + b = 1 := Subtype.ext (sub_add_cancel 1 (b : ℝ))
  obtain ⟨hfeas, hcomp⟩ := ibCompression_mixEncoder ρ hab
    (isFeasibleEncoder_detTargetEncoder hdet hρ) hT_hi
  have hrel := ibRelevance_mixEncoder ρ hab hρ (detTargetEncoder hdet.1) T_hi
  let Tmix := mixEncoder hab (detTargetEncoder hdet.1) T_hi
  have hcomp_eq : ibCompression ρ Tmix = r := by
    rw [hcomp, ibCompression_detTargetEncoder hdet]
    change (1 - (r - ibTargetInfo ρ) / (ibCompression ρ T_hi - ibTargetInfo ρ)) *
        ibTargetInfo ρ +
      ((r - ibTargetInfo ρ) / (ibCompression ρ T_hi - ibTargetInfo ρ)) *
        ibCompression ρ T_hi = r
    have hne : ibCompression ρ T_hi - ibTargetInfo ρ ≠ 0 := hden.ne'
    field_simp [hne]
    ring
  have hrel_eq : ibRelevance ρ Tmix = ibTargetInfo ρ := by
    rw [hrel, ibRelevance_detTargetEncoder hdet, hrel_hi]
    change (1 - (b : ℝ)) * ibTargetInfo ρ + (b : ℝ) * ibTargetInfo ρ = ibTargetInfo ρ
    ring
  exact ⟨Tmix, (isIBLagrangianMaximizer_zero_iff hdet hρ).2 ⟨hfeas, hrel_eq⟩,
    (isIBLagrangianSupAchiever_iff_ibRelevance_eq hdet hρ).2 hrel_eq, hcomp_eq, hrel_eq⟩

/-- For every $\beta \in [0, 1]$, `detTargetEncoder` maximizes $\mathcal{L}_{\mathrm{IB}}(\cdot;
\beta)$ with optimal value $(1 - \beta) I(X; Y)$. -/
theorem isIBLagrangianMaximizer_detTargetEncoder {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {beta : ℝ} (hbeta : beta ∈ Icc 0 1) :
    IsIBLagrangianMaximizer ρ beta (detTargetEncoder hdet.1) := by
  refine ⟨isFeasibleEncoder_detTargetEncoder hdet hρ, fun T' hT' ↦ ?_⟩
  have hval : ibLagrangian ρ (detTargetEncoder hdet.1) beta = (1 - beta) * ibTargetInfo ρ := by
    rw [ibLagrangian_def, ibRelevance_detTargetEncoder hdet, ibCompression_detTargetEncoder hdet]
    ring
  rw [hval]
  exact (ibLagrangian_le_one_sub_mul_ibRelevance hT' hbeta.1).trans
    (one_sub_mul_ibRelevance_le_ibTargetInfo hρ T' hbeta.2)

/-- **Non-explorability for $\beta \in (0, 1)$**: under `IsDeterministicPair ρ f` and
`mutualInfo ρ ≠ ⊤`, for every $\beta \in (0, 1)$, an encoder $T$ maximizes
$\mathcal{L}_{\mathrm{IB}}(\cdot; \beta)$ if and only if $T$ is feasible and
$I(X; T) = I(T; Y) = I(X; Y)$. -/
theorem isIBLagrangianMaximizer_iff_of_mem_Ioo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤)
    {beta : ℝ} (hbeta : beta ∈ Ioo 0 1) {T : MarkovEncoder.{u, v} α} :
    IsIBLagrangianMaximizer ρ beta T ↔
      IsFeasibleEncoder ρ T ∧
        ibCompression ρ T = ibTargetInfo ρ ∧ ibRelevance ρ T = ibTargetInfo ρ := by
  constructor
  · rintro ⟨hT, hmax⟩
    have hge := hmax (detTargetEncoder hdet.1) (isFeasibleEncoder_detTargetEncoder hdet hρ)
    have hval : ibLagrangian ρ (detTargetEncoder hdet.1) beta = (1 - beta) * ibTargetInfo ρ := by
      rw [ibLagrangian_def, ibRelevance_detTargetEncoder hdet, ibCompression_detTargetEncoder hdet]
      ring
    rw [hval] at hge
    have hle := (ibLagrangian_le_one_sub_mul_ibRelevance hT hbeta.1.le).trans
      (one_sub_mul_ibRelevance_le_ibTargetInfo hρ T hbeta.2.le)
    exact ⟨hT, (ibLagrangian_eq_one_sub_mul_ibTargetInfo_iff hρ hT hbeta).1 (le_antisymm hle hge)⟩
  · rintro ⟨hT, hc, hr⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    have hval : ibLagrangian ρ T beta = (1 - beta) * ibTargetInfo ρ :=
      (ibLagrangian_eq_one_sub_mul_ibTargetInfo_iff hρ hT hbeta).2 ⟨hc, hr⟩
    rw [hval]
    exact (ibLagrangian_le_one_sub_mul_ibRelevance hT' hbeta.1.le).trans
      (one_sub_mul_ibRelevance_le_ibTargetInfo hρ T' hbeta.2.le)

/-- **Combined non-explorability theorem for deterministic scenarios**: under $Y = f(X)$ and
$I(X; Y) < \infty$, (1) every feasible encoder with $I(X; T) \in [0, I(X; Y))$ and
$I(T; Y) = I(X; T)$ maximizes $\mathcal{L}_{\mathrm{IB}}(\cdot; 1)$, and maximizers exist at every
rate $r \in [0, I(X; Y))$, (2) any feasible encoder with $I(X; T) > I(X; Y)$ and
$I(T; Y) = I(X; Y)$ achieves the unconstrained $\beta = 0$ supremum and maximizes
$\mathcal{L}_{\mathrm{IB}}(\cdot; \beta)$ for $\beta \ge 0$ if and only if $\beta = 0$, and
(3) every $\beta \in (0, 1)$ attains its maximum exclusively at
$(I(X; T), I(T; Y)) = (I(X; Y), I(X; Y))$. -/
theorem det_ibCurve_not_explorable {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {f : α → β} (hdet : IsDeterministicPair ρ f) (hρ : mutualInfo ρ ≠ ⊤) :
    ((∀ {T : MarkovEncoder.{u, v} α}, IsFeasibleEncoder ρ T →
        ibCompression ρ T ∈ Ico 0 (ibTargetInfo ρ) →
        ibRelevance ρ T = ibCompression ρ T → IsIBLagrangianMaximizer ρ 1 T) ∧
      (∀ {r : ℝ}, r ∈ Ico 0 (ibTargetInfo ρ) →
        ∃ T : MarkovEncoder.{u, v} α,
          IsIBLagrangianMaximizer ρ 1 T ∧ ibCompression ρ T = r ∧ ibRelevance ρ T = r)) ∧
    (∀ {T : MarkovEncoder.{u, v} α}, IsFeasibleEncoder ρ T →
      ibTargetInfo ρ < ibCompression ρ T → ibRelevance ρ T = ibTargetInfo ρ →
      IsIBLagrangianSupAchiever ρ T ∧
        ∀ {beta : ℝ}, 0 ≤ beta → (IsIBLagrangianMaximizer ρ beta T ↔ beta = 0)) ∧
    (∀ {beta : ℝ}, beta ∈ Ioo 0 1 → ∀ {T : MarkovEncoder.{u, v} α},
      IsIBLagrangianMaximizer ρ beta T ↔
        IsFeasibleEncoder ρ T ∧
          ibCompression ρ T = ibTargetInfo ρ ∧ ibRelevance ρ T = ibTargetInfo ρ) :=
  ⟨⟨fun hT _ hrel ↦ isIBLagrangianMaximizer_one_iff.2 ⟨hT, hrel⟩,
    fun hr ↦ let ⟨T, hmax, hc, hr', _⟩ := exists_isIBLagrangianMaximizer_one hdet hρ hr
      ⟨T, hmax, hc, hr'⟩⟩,
   fun hT hgt hrel ↦ isIBLagrangianMaximizer_eq_zero_iff_of_gt_ibTargetInfo hdet hρ hT hgt hrel,
   fun hbeta ↦ isIBLagrangianMaximizer_iff_of_mem_Ioo hdet hρ hbeta⟩

end SufficientEncoderAndCurve

/-! ### Concrete non-degenerate deterministic witnesses -/

section NonDegenerateWitnesses

/-- `diagonalBoolMeasure` satisfies `IsDeterministicPair` with the identity map `id : Bool → Bool`.
-/
theorem isDeterministicPair_diagonalBoolMeasure :
    IsDeterministicPair diagonalBoolMeasure id := by
  refine ⟨measurable_id, ?_⟩
  rw [Filter.EventuallyEq, ae_iff, diagonalBoolMeasure_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hemp : (fun b : Bool ↦ (b, b)) ⁻¹' {p : Bool × Bool | ¬p.2 = id p.1} = ∅ := by
    ext b; simp
  rw [hemp, measure_empty]

/-- On `diagonalBoolMeasure`, the identity encoder `idEncoder.{0, 0}` is feasible and coincides
with `detTargetEncoder measurable_id`. -/
theorem isFeasibleEncoder_idEncoder_diagonalBoolMeasure :
    IsFeasibleEncoder diagonalBoolMeasure (idEncoder.{0, 0}) := by
  have hfin : mutualInfo diagonalBoolMeasure ≠ ⊤ := by
    rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top
  exact isFeasibleEncoder_detTargetEncoder isDeterministicPair_diagonalBoolMeasure hfin

/-- Concrete piecewise-linear IB functional formula on `diagonalBoolMeasure`:
$F_{\mathrm{IB},\max}(r) = \min(r, \log 2)$ for all $r \ge 0$. -/
theorem ibFunctional_diagonalBoolMeasure {r : ℝ} (hr : 0 ≤ r) :
    ibFunctional diagonalBoolMeasure r = min r (Real.log 2) := by
  have hfin : mutualInfo diagonalBoolMeasure ≠ ⊤ := by
    rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top
  rw [ibFunctional_eq_min_of_isDeterministicPair isDeterministicPair_diagonalBoolMeasure hfin hr,
    binaryChannelPairLaw_nondegenerate.2.2.1]

/-- Joint intended-domain witness on `diagonalBoolMeasure`: `id` is a deterministic target with
$I(X; Y) = \log 2 > 0$, `ibFunctional` is non-differentiable at $\log 2$, $\beta = 1$ admits
distinct maximizers at every $r \in [0, \log 2)$, and `idEncoder.{0, 0}` maximizes
$\mathcal{L}_{\mathrm{IB}}(\cdot; \beta)$ simultaneously for all $\beta \in (0, 1)$. -/
theorem diagonalBoolMeasure_deterministic_witness :
    IsDeterministicPair diagonalBoolMeasure id ∧
      IsFeasibleEncoder diagonalBoolMeasure (idEncoder.{0, 0}) ∧
      (∀ r : ℝ, 0 ≤ r → ibFunctional diagonalBoolMeasure r = min r (Real.log 2)) ∧
      ¬DifferentiableAt ℝ (ibFunctional diagonalBoolMeasure) (Real.log 2) ∧
      (∀ r ∈ Ico (0 : ℝ) (Real.log 2), ∃ T : MarkovEncoder.{0, 0} Bool,
        IsIBLagrangianMaximizer diagonalBoolMeasure 1 T ∧
          ibCompression diagonalBoolMeasure T = r ∧
          ibRelevance diagonalBoolMeasure T = r) ∧
      (∀ beta ∈ Ioo (0 : ℝ) 1,
        IsIBLagrangianMaximizer diagonalBoolMeasure beta (idEncoder.{0, 0})) := by
  have hdet := isDeterministicPair_diagonalBoolMeasure
  have hfin : mutualInfo diagonalBoolMeasure ≠ ⊤ := by
    rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top
  obtain ⟨_, hpos, hti, _, _⟩ := binaryChannelPairLaw_nondegenerate
  refine ⟨hdet, isFeasibleEncoder_idEncoder_diagonalBoolMeasure,
    fun r hr ↦ ibFunctional_diagonalBoolMeasure hr, ?_, ?_, ?_⟩
  · rw [← hti]
    exact not_differentiableAt_ibFunctional_ibTargetInfo hdet hfin hpos
  · intro r hr
    rw [← hti] at hr
    obtain ⟨T, hmax, hc, hrel, _⟩ := exists_isIBLagrangianMaximizer_one hdet hfin hr
    exact ⟨T, hmax, hc, hrel⟩
  · intro beta hbeta
    exact isIBLagrangianMaximizer_detTargetEncoder hdet hfin ⟨hbeta.1.le, hbeta.2.le⟩

/-- Two-bit-source, one-bit-target deterministic pair law on `(Bool × Bool) × Bool`: $X = (B_1,
B_2)$ is uniform on `Bool × Bool` ($H(X) = 2 \log 2$) and $Y = B_1 = \mathrm{fst}(X)$ ($I(X; Y) =
\log 2$). -/
def redundantBoolPairMeasure : Measure ((Bool × Bool) × Bool) :=
  (diagonalBoolMeasure.prod uniformBoolMeasure).map fun q ↦ ((q.1.1, q.2), q.1.2)

lemma redundantBoolPairMeasure_def :
    redundantBoolPairMeasure =
      (diagonalBoolMeasure.prod uniformBoolMeasure).map fun q ↦ ((q.1.1, q.2), q.1.2) := rfl

/-- `redundantBoolPairMeasure` is a probability measure on `(Bool × Bool) × Bool`. -/
instance instIsProbabilityMeasureRedundantBoolPairMeasure :
    IsProbabilityMeasure redundantBoolPairMeasure :=
  ⟨by rw [redundantBoolPairMeasure_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma prod_singleton_eq {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) [SigmaFinite μ₂] (a : α₁) (b : α₂) :
    (μ₁.prod μ₂) {(a, b)} = μ₁ {a} * μ₂ {b} := by
  have hs : ({(a, b)} : Set (α₁ × α₂)) = {a} ×ˢ {b} := by ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [hs, Measure.prod_prod]

/-- Non-vacuity witness for the strictly over-allocated $\beta = 0$ regime $I(X; T) > I(X; Y)$: on
`redundantBoolPairMeasure`, $Y = \mathrm{fst}(X)$ is deterministic with $I(X; Y) = \log 2$, while
`idEncoder.{0, 0}` is feasible with $I(X; \mathrm{idEncoder}) = 2 \log 2 > \log 2$ and every rate
$r \in (\log 2, 2 \log 2]$ is achieved by a $\beta = 0$ maximizer. -/
theorem redundantBoolPairMeasure_part_two_witness :
    IsDeterministicPair redundantBoolPairMeasure Prod.fst ∧
      ibTargetInfo redundantBoolPairMeasure = Real.log 2 ∧
      IsFeasibleEncoder redundantBoolPairMeasure (idEncoder.{0, 0}) ∧
      ibCompression redundantBoolPairMeasure (idEncoder.{0, 0}) = 2 * Real.log 2 ∧
      ibTargetInfo redundantBoolPairMeasure <
        ibCompression redundantBoolPairMeasure (idEncoder.{0, 0}) ∧
      (∀ r ∈ Ioc (Real.log 2) (2 * Real.log 2),
        ∃ T : MarkovEncoder.{0, 0} (Bool × Bool),
          IsIBLagrangianMaximizer redundantBoolPairMeasure 0 T ∧
            IsIBLagrangianSupAchiever redundantBoolPairMeasure T ∧
            ibCompression redundantBoolPairMeasure T = r ∧
            ibRelevance redundantBoolPairMeasure T = Real.log 2) := by
  let sw : (Bool × Bool) × Bool → (Bool × Bool) × Bool := fun q ↦ ((q.1.1, q.2), q.1.2)
  have hdet : IsDeterministicPair redundantBoolPairMeasure Prod.fst := by
    refine ⟨measurable_fst, ?_⟩
    rw [Filter.EventuallyEq, ae_iff, redundantBoolPairMeasure_def,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hpre : sw ⁻¹' {p : (Bool × Bool) × Bool | ¬p.2 = p.1.1} =
        {u : Bool × Bool | ¬u.2 = u.1} ×ˢ univ := by
      ext ⟨⟨b₁, y⟩, b₂⟩; simp [sw]
    rw [hpre, Measure.prod_prod]
    have hdiag0 : diagonalBoolMeasure {u : Bool × Bool | ¬u.2 = u.1} = 0 := by
      have hae := isDeterministicPair_diagonalBoolMeasure.2
      rwa [Filter.EventuallyEq, ae_iff] at hae
    rw [hdiag0, zero_mul]
  let ν := uniformBoolMeasure.prod uniformBoolMeasure
  have hfst : redundantBoolPairMeasure.fst = ν := by
    rw [redundantBoolPairMeasure_def, Measure.fst, Measure.map_map measurable_fst
      Measurable.of_discrete]
    have hcomp : Prod.fst ∘ sw = Prod.map (Prod.fst : Bool × Bool → Bool) (id : Bool → Bool) := rfl
    rw [hcomp, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
      ← Measure.fst, fst_diagonalBoolMeasure]
  have hsnd : redundantBoolPairMeasure.snd = uniformBoolMeasure := by
    rw [redundantBoolPairMeasure_def, Measure.snd, Measure.map_map measurable_snd
      Measurable.of_discrete]
    have hcomp : Prod.snd ∘ sw = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, ← Measure.snd, snd_diagonalBoolMeasure]
  have hprod_sw : (ν.prod uniformBoolMeasure).map sw = ν.prod uniformBoolMeasure := by
    refine Measure.ext_of_singleton fun ⟨⟨b₁, b₂⟩, b₃⟩ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hpre : sw ⁻¹' {((b₁, b₂), b₃)} = {((b₁, b₃), b₂)} := by
      ext ⟨⟨x₁, x₂⟩, x₃⟩; simp [sw, Prod.ext_iff, and_right_comm]
    rw [hpre, prod_singleton_eq, prod_singleton_eq, prod_singleton_eq, prod_singleton_eq,
      mul_right_comm]
  have hmi : mutualInfo redundantBoolPairMeasure = ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ ?_
    · rw [mutualInfo_def, hfst, hsnd, ← hprod_sw, redundantBoolPairMeasure_def]
      refine (klDiv_map_le _ _ Measurable.of_discrete).trans ?_
      rw [Measure.klDiv_prod_left, measure_univ, one_mul, ← mutualInfo_diagonalBoolMeasure,
        mutualInfo_def, fst_diagonalBoolMeasure, snd_diagonalBoolMeasure]
    · have hproj : redundantBoolPairMeasure.map (Prod.map Prod.fst id) = diagonalBoolMeasure := by
        rw [redundantBoolPairMeasure_def, Measure.map_map (measurable_fst.prodMap measurable_id)
          Measurable.of_discrete]
        have hcomp : Prod.map (Prod.fst : Bool × Bool → Bool) (id : Bool → Bool) ∘ sw =
            Prod.fst := rfl
        rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]
      rw [← mutualInfo_diagonalBoolMeasure, ← hproj]
      exact mutualInfo_map_prodMap_le _ measurable_fst measurable_id
  have hfin : mutualInfo redundantBoolPairMeasure ≠ ⊤ := by rw [hmi]; exact ENNReal.ofReal_ne_top
  have hti : ibTargetInfo redundantBoolPairMeasure = Real.log 2 := by
    rw [ibTargetInfo_def, hmi, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  let Tid : MarkovEncoder.{0, 0} (Bool × Bool) := idEncoder.{0, 0}
  let upBB : Bool × Bool → Tid.Rep := ULift.up.{0, 0}
  let downBB : Tid.Rep → Bool × Bool := ULift.down.{0, 0}
  have hupBB : Measurable upBB := measurable_up
  have hdownBB : Measurable downBB := measurable_down
  have hjoint_id : ibJointMeasure redundantBoolPairMeasure Tid =
      redundantBoolPairMeasure.map (fun p ↦ (p, upBB p.1)) :=
    ibJointMeasure_eq_map_of_deterministic redundantBoolPairMeasure Tid hupBB rfl
  have hmap_id : (ibJointMeasure redundantBoolPairMeasure Tid).map
      (fun ω ↦ (ibX Tid ω, ibT Tid ω)) = (ν.map fun x ↦ (x, x)).map (Prod.map id upBB) := by
    rw [hjoint_id, Measure.map_map ((measurable_ibX Tid).prodMk (measurable_ibT Tid))
      Measurable.of_discrete, ← hfst, Measure.fst,
      Measure.map_map (measurable_id.prodMap hupBB) Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete measurable_fst]
    rfl
  let tr : (Bool × Bool) × (Bool × Bool) → (Bool × Bool) × (Bool × Bool) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have htr_diag : (ν.map fun x ↦ (x, x)).map tr =
      diagonalBoolMeasure.prod diagonalBoolMeasure := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, diagonalBoolMeasure_def,
      Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]
    rfl
  have htr_prod : (ν.prod ν).map tr = ν.prod ν := by
    refine Measure.ext_of_singleton fun ⟨⟨a₁, a₂⟩, ⟨c₁, c₂⟩⟩ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hpre : tr ⁻¹' {((a₁, a₂), (c₁, c₂))} = {((a₁, c₁), (a₂, c₂))} := by
      ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
      simp only [mem_preimage, mem_singleton_iff, tr, Prod.ext_iff]
      tauto
    rw [hpre, prod_singleton_eq, prod_singleton_eq, prod_singleton_eq, prod_singleton_eq,
      prod_singleton_eq, prod_singleton_eq, mul_mul_mul_comm]
  have hmi_diag : mutualInfo (ν.map fun x ↦ (x, x)) =
      ENNReal.ofReal (Real.log 2) + ENNReal.ofReal (Real.log 2) := by
    have hfst_d : (ν.map fun x ↦ (x, x)).fst = ν := by
      rw [Measure.fst, Measure.map_map measurable_fst Measurable.of_discrete]; exact Measure.map_id
    have hsnd_d : (ν.map fun x ↦ (x, x)).snd = ν := by
      rw [Measure.snd, Measure.map_map measurable_snd Measurable.of_discrete]; exact Measure.map_id
    rw [mutualInfo_def, hfst_d, hsnd_d]
    have hkl : klDiv (ν.map fun x ↦ (x, x)) (ν.prod ν) =
        klDiv (diagonalBoolMeasure.prod diagonalBoolMeasure) (ν.prod ν) := by
      refine le_antisymm ?_ ?_
      · have hback : (ν.map fun x ↦ (x, x)) =
            (diagonalBoolMeasure.prod diagonalBoolMeasure).map tr := by
          rw [← htr_diag, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          have hid : tr ∘ tr = id := by ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ <;> rfl
          rw [hid, Measure.map_id]
        conv_lhs => rw [hback, ← htr_prod]
        exact klDiv_map_le _ _ Measurable.of_discrete
      · rw [← htr_diag]
        nth_rw 1 [← htr_prod]
        exact klDiv_map_le _ _ Measurable.of_discrete
    rw [hkl, TauCeti.klDiv_prod_prod]
    have hd : klDiv diagonalBoolMeasure ν = ENNReal.ofReal (Real.log 2) := by
      rw [← mutualInfo_diagonalBoolMeasure, mutualInfo_def, fst_diagonalBoolMeasure,
        snd_diagonalBoolMeasure]
    rw [hd]
  have hce_id : ibCompressionE redundantBoolPairMeasure Tid =
      ENNReal.ofReal (Real.log 2) + ENNReal.ofReal (Real.log 2) := by
    have : IsProbabilityMeasure (ν.map fun x ↦ (x, x)) :=
      ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, preimage_univ,
            measure_univ]⟩
    rw [ibCompressionE_def, mutualInfoRV_def, hmap_id,
      mutualInfo_map_prodMap_right_inv _ hupBB hdownBB (fun _ ↦ rfl), hmi_diag]
  have hfeas_id : IsFeasibleEncoder redundantBoolPairMeasure Tid := by
    rw [isFeasibleEncoder_iff, hce_id]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hcomp_id : ibCompression redundantBoolPairMeasure Tid = 2 * Real.log 2 := by
    rw [ibCompression_def, ← ibCompressionE_def, hce_id,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
    ring
  have hgt_id : ibTargetInfo redundantBoolPairMeasure <
      ibCompression redundantBoolPairMeasure Tid := by
    rw [hti, hcomp_id]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hrel_id : ibRelevance redundantBoolPairMeasure Tid =
      ibTargetInfo redundantBoolPairMeasure := ibRelevance_idEncoder redundantBoolPairMeasure
  refine ⟨hdet, hti, hfeas_id, hcomp_id, hgt_id, fun r hr ↦ ?_⟩
  rw [← hcomp_id, ← hti] at hr
  obtain ⟨T, hmax, hsup, hc, hrel⟩ := exists_isIBLagrangianMaximizer_zero_of_gt_ibTargetInfo
    hdet hfin hfeas_id hgt_id hrel_id hr
  rw [hti] at hrel
  exact ⟨T, hmax, hsup, hc, hrel⟩

end NonDegenerateWitnesses

end Papers.arxiv_1911_11000

end
