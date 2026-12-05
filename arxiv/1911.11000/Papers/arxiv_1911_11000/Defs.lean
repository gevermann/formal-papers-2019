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

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Independence.Conditional

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.SetTheory.Descriptive.LusinNovikov
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Core Definitions and Information-Plane Geometry for the Convex Information Bottleneck

Canonical measure-theoretic definitions for the Information Bottleneck (IB) problem on standard
Borel spaces (`arXiv:1911.11000v2`):

1. **Markov representation class $\Delta$ and mutual information quantities**: a Markov encoder
   kernel $\kappa : \alpha \leadsto \gamma$ inducing a joint law
   $P = \rho \otimes_m \kappa_{T \mid X}$ on $(\alpha \times \beta) \times \gamma$ where
   $(X, Y, T)$ forms the Markov chain $Y \leftrightarrow X \leftrightarrow T$ (`CondIndepFun`
   and `condMutualInfoRV = 0`), together with real-valued mutual informations $I(X; T)$ and
   $I(T; Y)$ and data processing bounds $0 \le I(T; Y) \le I(X; T)$ and $I(T; Y) \le I(X; Y)$.
2. **IB primal and dual functionals, IB curve, and Lagrangian families**: `ibFunctional`, `ibCurve`,
   `ibDualFunctional`, `ibLagrangian`, `convexIBLagrangian`, `dualIBLagrangian`,
   `concaveIBLagrangian`, `dualConcaveIBLagrangian`, and `dualConvexIBLagrangian`.
3. **Time-sharing convexity / concavity**: binary mixture coding across encoders, establishing
   concavity of `ibFunctional` and convexity of `ibDualFunctional`.

## Main declarations

* `Papers.arxiv_1911_11000.MarkovEncoder`, `Papers.arxiv_1911_11000.ibJointMeasure`,
  `Papers.arxiv_1911_11000.ibCompression`, `Papers.arxiv_1911_11000.ibRelevance`,
  `Papers.arxiv_1911_11000.ibTargetInfo`, `Papers.arxiv_1911_11000.ibInfoPoint`.
* `Papers.arxiv_1911_11000.ibFunctional`, `Papers.arxiv_1911_11000.ibCurve`,
  `Papers.arxiv_1911_11000.ibLagrangian`, `Papers.arxiv_1911_11000.convexIBLagrangian`,
  `Papers.arxiv_1911_11000.ibDualFunctional`, `Papers.arxiv_1911_11000.dualIBLagrangian`,
  `Papers.arxiv_1911_11000.concaveIBLagrangian`,
  `Papers.arxiv_1911_11000.dualConcaveIBLagrangian`,
  `Papers.arxiv_1911_11000.dualConvexIBLagrangian`.
* `Papers.arxiv_1911_11000.concaveOn_ibFunctional`,
  `Papers.arxiv_1911_11000.convexOn_ibDualFunctional_of_nonempty`,
  `Papers.arxiv_1911_11000.binaryChannelPairLaw_nondegenerate`.

## Source correspondence

In `main.tex` (`arXiv:1911.11000v2`):
* Section 1 (`def:ib_functional`, `eq:ib_functional`): `ibFunctional`, `ibFunctional_def`.
* Section 1 (`def:ib_curve`): `ibCurve`, `ibCurve_def`.
* Section 1 (Definition 3, Information plane): `ibInfoPoint`, `ibInfoPoint_def`.
* Section 1 (`def:ib_lagrangian`): `ibLagrangian`, `ibLagrangian_def`.
* Section 4.1 (`th:ib_convex_lagrangians` Lagrangian): `convexIBLagrangian`,
  `convexIBLagrangian_def`.
* Appendix G (`def:ib_dual_f`, `eq:ib_optim_min`, dual/concave Lagrangians): `ibDualFunctional`,
  `ibDualFunctional_def`, `dualIBLagrangian`, `concaveIBLagrangian`, `dualConcaveIBLagrangian`,
  `dualConvexIBLagrangian`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_1911_11000

section StandardBorelAux

lemma standardBorelSpace_ulift.{u, v} {α : Type u} [MeasurableSpace α]
    [StandardBorelSpace α] : StandardBorelSpace (ULift.{v, u} α) := by
  obtain ⟨τ, hb, hp⟩ := (inferInstance : StandardBorelSpace α).polish
  let e : ULift.{v, u} α ≃ᵐ α := MeasurableEquiv.ulift
  let τu : TopologicalSpace (ULift.{v, u} α) := τ.induced e
  have hind : @Topology.IsInducing (ULift.{v, u} α) α τu τ e := ⟨rfl⟩
  let hhomeo : @Homeomorph (ULift.{v, u} α) α τu τ := e.toHomeomorphOfIsInducing hind
  refine ⟨τu, ⟨?_⟩, hhomeo.isClosedEmbedding.polishSpace⟩
  rw [ULift.instMeasurableSpace, @BorelSpace.measurable_eq α τ _ hb]
  have hmap : MeasurableSpace.map (ULift.up : α → ULift.{v, u} α) (@borel α τ) =
      MeasurableSpace.comap hhomeo (@borel α τ) := by
    ext s
    simp only [MeasurableSpace.measurableSet_comap]
    constructor
    · intro hs
      refine ⟨(ULift.up : α → ULift.{v, u} α) ⁻¹' s, hs, ?_⟩
      ext ⟨x⟩; rfl
    · rintro ⟨u, hu, rfl⟩
      have heq : (ULift.up : α → ULift.{v, u} α) ⁻¹' (⇑hhomeo ⁻¹' u) = u := by
        ext x; rfl
      rw [← heq] at hu
      exact hu
  rw [hmap, borel, borel, MeasurableSpace.comap_generateFrom]
  congr 1

lemma standardBorelSpace_sum {γ₁ γ₂ : Type*} [MeasurableSpace γ₁] [StandardBorelSpace γ₁]
    [MeasurableSpace γ₂] [StandardBorelSpace γ₂] : StandardBorelSpace (γ₁ ⊕ γ₂) := by
  let emb : γ₁ ⊕ γ₂ → Bool × ℝ := Sum.elim (fun x ↦ (false, embeddingReal γ₁ x))
    (fun y ↦ (true, embeddingReal γ₂ y))
  have hinj : Function.Injective emb := by
    rintro (x₁ | y₁) (x₂ | y₂) h <;> simp only [emb, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and] at h
    · exact congrArg Sum.inl ((measurableEmbedding_embeddingReal γ₁).injective h.2)
    · exact congrArg Sum.inr ((measurableEmbedding_embeddingReal γ₂).injective h.2)
  have hmeas : Measurable emb :=
    (measurable_const.prodMk (measurable_embeddingReal γ₁)).sumElim
      (measurable_const.prodMk (measurable_embeddingReal γ₂))
  have hrange : ∀ s : Set (γ₁ ⊕ γ₂), MeasurableSet s → MeasurableSet (emb '' s) := by
    intro s hs
    have hsplit : emb '' s =
        ({false} ×ˢ (embeddingReal γ₁ '' (Sum.inl ⁻¹' s))) ∪
          ({true} ×ˢ (embeddingReal γ₂ '' (Sum.inr ⁻¹' s))) := by
      ext ⟨b, r⟩
      cases b <;> simp [emb]
    rw [hsplit]
    exact ((measurableSet_singleton false).prod
        ((measurableEmbedding_embeddingReal γ₁).measurableSet_image.2 (measurable_inl hs))).union
      ((measurableSet_singleton true).prod
        ((measurableEmbedding_embeddingReal γ₂).measurableSet_image.2 (measurable_inr hs)))
  exact MeasurableEmbedding.standardBorel ⟨hinj, hmeas, hrange⟩

end StandardBorelAux

/-! ### Markov encoder class $\Delta$ and joint law -/

section EncoderStructure

universe u v

/-- A bottleneck encoder representation $T \in \Delta$ for a source pair $(X, Y)$ consists of a
standard Borel representation space $\gamma$ and a Markov kernel $\kappa : \alpha \leadsto \gamma$,
inducing the Markov chain $Y \leftrightarrow X \leftrightarrow T$ on $(\alpha \times \beta) \times
\gamma$. -/
structure MarkovEncoder (α : Type u) [MeasurableSpace α] where
  /-- The representation alphabet $\mathcal{T}$ embedded in the common universe. -/
  Rep : Type (max u v)
  [instMeas : MeasurableSpace Rep]
  [instBorel : StandardBorelSpace Rep]
  [instNonempty : Nonempty Rep]
  /-- The stochastic encoding kernel $q_{T \mid X} : \alpha \leadsto \mathrm{Rep}$. -/
  kernel : Kernel α Rep
  [instMarkov : IsMarkovKernel kernel]

instance {α : Type u} [MeasurableSpace α] (T : MarkovEncoder.{u, v} α) :
    MeasurableSpace T.Rep := T.instMeas
instance {α : Type u} [MeasurableSpace α] (T : MarkovEncoder.{u, v} α) :
    StandardBorelSpace T.Rep := T.instBorel
instance {α : Type u} [MeasurableSpace α] (T : MarkovEncoder.{u, v} α) :
    Nonempty T.Rep := T.instNonempty
instance {α : Type u} [MeasurableSpace α] (T : MarkovEncoder.{u, v} α) :
    IsMarkovKernel T.kernel := T.instMarkov

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- The canonical joint probability law $P = \rho \otimes_m \kappa_{T \mid X}$ on
$(\alpha \times \beta) \times T.\mathrm{Rep}$ induced by a joint source distribution
$\rho$ on $\alpha \times \beta$ and a Markov encoder $T$. -/
def ibJointMeasure (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    Measure ((α × β) × T.Rep) :=
  ρ ⊗ₘ Kernel.comap T.kernel Prod.fst measurable_fst

/-- Definitional unfolding of `ibJointMeasure`. -/
lemma ibJointMeasure_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    ibJointMeasure ρ T = ρ ⊗ₘ Kernel.comap T.kernel Prod.fst measurable_fst := rfl

/-- The canonical joint measure `ibJointMeasure ρ T` is a probability measure whenever `ρ` is. -/
instance instIsProbabilityMeasureIbJointMeasure (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] (T : MarkovEncoder.{u, v} α) :
    IsProbabilityMeasure (ibJointMeasure ρ T) :=
  ⟨by rw [ibJointMeasure_def, Measure.compProd_apply_univ, measure_univ]⟩

/-- First-pair marginal of `ibJointMeasure ρ T` recovers the source law `ρ`. -/
@[simp, grind =]
lemma fst_ibJointMeasure (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) :
    (ibJointMeasure ρ T).fst = ρ := by
  rw [ibJointMeasure_def, Measure.fst_compProd]

/-- The source coordinate $X$ on the canonical joint space $(\alpha \times \beta) \times \gamma$. -/
def ibX {β : Type v} (T : MarkovEncoder.{u, v} α) : (α × β) × T.Rep → α := fun ω ↦ ω.1.1

/-- The target coordinate $Y$ on the canonical joint space $(\alpha \times \beta) \times \gamma$. -/
def ibY {β : Type v} (T : MarkovEncoder.{u, v} α) : (α × β) × T.Rep → β := fun ω ↦ ω.1.2

/-- The representation coordinate $T$ on $(\alpha \times \beta) \times \gamma$. -/
def ibT {β : Type v} (T : MarkovEncoder.{u, v} α) : (α × β) × T.Rep → T.Rep := fun ω ↦ ω.2

@[simp, grind =] lemma ibX_apply {β : Type v} (T : MarkovEncoder.{u, v} α) (ω : (α × β) × T.Rep) :
    ibX T ω = ω.1.1 := rfl

@[simp, grind =] lemma ibY_apply {β : Type v} (T : MarkovEncoder.{u, v} α) (ω : (α × β) × T.Rep) :
    ibY T ω = ω.1.2 := rfl

@[simp, grind =] lemma ibT_apply {β : Type v} (T : MarkovEncoder.{u, v} α) (ω : (α × β) × T.Rep) :
    ibT T ω = ω.2 := rfl

lemma measurable_ibX (T : MarkovEncoder.{u, v} α) : Measurable (ibX (β := β) T) :=
  measurable_fst.fst

lemma measurable_ibY (T : MarkovEncoder.{u, v} α) : Measurable (ibY (β := β) T) :=
  measurable_fst.snd

lemma measurable_ibT (T : MarkovEncoder.{u, v} α) : Measurable (ibT (β := β) T) :=
  measurable_snd

/-- Extended-real compression rate $I_{\infty}(X; T)$ in `ℝ≥0∞`. -/
def ibCompressionE (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) : ℝ≥0∞ :=
  mutualInfoRV (ibX T) (ibT T) (ibJointMeasure ρ T)

/-- Compression mutual information $I(X; T) \in \mathbb{R}_{\ge 0}$ (finite when
`IsFeasibleEncoder`). -/
def ibCompression (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) : ℝ :=
  (ibCompressionE ρ T).toReal

/-- Relevance mutual information $I(T; Y) \in \mathbb{R}_{\ge 0}$. -/
def ibRelevance (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) : ℝ :=
  (mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T)).toReal

/-- Intrinsic source-target mutual information $I(X; Y) \in \mathbb{R}_{\ge 0}$. -/
def ibTargetInfo (ρ : Measure (α × β)) : ℝ :=
  (mutualInfo ρ).toReal

/-- Definitional unfolding of `ibCompressionE`. -/
lemma ibCompressionE_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    ibCompressionE ρ T = mutualInfoRV (ibX T) (ibT T) (ibJointMeasure ρ T) := rfl

/-- Definitional unfolding of `ibCompression`. -/
lemma ibCompression_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    ibCompression ρ T = (mutualInfoRV (ibX T) (ibT T) (ibJointMeasure ρ T)).toReal := rfl

/-- Definitional unfolding of `ibRelevance`. -/
lemma ibRelevance_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    ibRelevance ρ T = (mutualInfoRV (ibT T) (ibY T) (ibJointMeasure ρ T)).toReal := rfl

/-- Definitional unfolding of `ibTargetInfo`. -/
lemma ibTargetInfo_def (ρ : Measure (α × β)) :
    ibTargetInfo ρ = (mutualInfo ρ).toReal := rfl

/-- Predicate characterizing finite-compression encoders $T \in \Delta$ (`I(X; T) < ∞`), matching
the feasible domain $\Delta$ used throughout `arXiv:1911.11000v2` (footnote 3). -/
def IsFeasibleEncoder (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) : Prop :=
  ibCompressionE ρ T ≠ ⊤

lemma isFeasibleEncoder_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    IsFeasibleEncoder ρ T = (ibCompressionE ρ T ≠ ⊤) := rfl

@[simp, grind =]
lemma isFeasibleEncoder_iff (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    IsFeasibleEncoder ρ T ↔ ibCompressionE ρ T ≠ ⊤ := Iff.rfl

/-- Trivial constant encoder producing a single deterministic symbol `c : γ` (with
`I(X; T) = 0` and `I(T; Y) = 0`). -/
def constEncoder (γ : Type (max u v)) [MeasurableSpace γ] [StandardBorelSpace γ]
    (c : γ) : MarkovEncoder.{u, v} α where
  Rep := γ
  instNonempty := ⟨c⟩
  kernel := Kernel.deterministic (fun _ ↦ c) measurable_const

/-- Identity (lossless copy) encoder `T = X` (lifted to `ULift` if `v > u`). -/
def idEncoder [StandardBorelSpace α] [Nonempty α] : MarkovEncoder.{u, v} α where
  Rep := ULift.{v, u} α
  instBorel := standardBorelSpace_ulift
  kernel := Kernel.deterministic ULift.up measurable_up

theorem ibRelevance_nonneg (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    0 ≤ ibRelevance ρ T := ENNReal.toReal_nonneg

theorem ibCompression_nonneg (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    0 ≤ ibCompression ρ T := ENNReal.toReal_nonneg

theorem ibTargetInfo_nonneg (ρ : Measure (α × β)) :
    0 ≤ ibTargetInfo ρ := ENNReal.toReal_nonneg

end EncoderStructure

/-! ### Markov chain property and Data Processing Inequalities -/

section MarkovAndDPI

universe u v

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [StandardBorelSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

omit [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β] in
private lemma map_ibX_ibT_eq_compProd (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) :
    (ibJointMeasure ρ T).map (fun ω ↦ (ibX T ω, ibT T ω)) = ρ.fst ⊗ₘ T.kernel := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hm : Measurable (fun ω : (α × β) × T.Rep ↦ (ibX T ω, ibT T ω)) :=
    (measurable_ibX T).prodMk (measurable_ibT T)
  have hpre : (fun ω : (α × β) × T.Rep ↦ (ibX T ω, ibT T ω)) ⁻¹' (A ×ˢ B) =
      (Prod.fst ⁻¹' A) ×ˢ B := by
    ext ⟨⟨x, y⟩, t⟩; simp [ibX, ibT]
  rw [Measure.map_apply hm (hA.prod hB), hpre, ibJointMeasure_def,
    Measure.compProd_apply ((measurable_fst hA).prod hB),
    Measure.compProd_apply (hA.prod hB), Measure.fst]
  have hrhs : ∫⁻ x : α, T.kernel x (Prod.mk x ⁻¹' (A ×ˢ B)) ∂(ρ.map Prod.fst) =
      ∫⁻ x : α, A.indicator (fun x ↦ T.kernel x B) x ∂(ρ.map Prod.fst) := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · have hs2 : Prod.mk x ⁻¹' (A ×ˢ B) = B := by ext t; simp [hx]
      simp [hx, hs2]
    · have hs2 : Prod.mk x ⁻¹' (A ×ˢ B) = ∅ := by ext t; simp [hx]
      simp [hx, hs2]
  rw [hrhs, lintegral_map ((Kernel.measurable_coe T.kernel hB).indicator hA) measurable_fst]
  refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
  by_cases hx : x ∈ A
  · have hs1 : Prod.mk (x, y) ⁻¹' ((Prod.fst ⁻¹' A) ×ˢ B) = B := by ext t; simp [hx]
    simp [hx, hs1, Kernel.comap_apply]
  · have hs1 : Prod.mk (x, y) ⁻¹' ((Prod.fst ⁻¹' A) ×ˢ B) = ∅ := by ext t; simp [hx]
    simp [hx, hs1]

/-- Under `ibJointMeasure ρ T`, the target $Y$ and representation $T$ are conditionally independent
given the source $X$ (`Y ⟂ᵢ[X; P] T`). -/
theorem ibJointMeasure_condIndepFun (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) :
    CondIndepFun (MeasurableSpace.comap (ibX (β := β) T) inferInstance)
      (measurable_ibX T).comap_le (ibY T) (ibT T) (ibJointMeasure ρ T) := by
  let P := ibJointMeasure ρ T
  have hX := measurable_ibX (β := β) T
  have hY := measurable_ibY (β := β) T
  have hT := measurable_ibT (β := β) T
  refine (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hY hT hX).2 ?_
  have hmapX : P.map (ibX (β := β) T) = ρ.fst := by
    have hcomp : (ibX (β := β) T) = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
    change P.fst.fst = ρ.fst
    rw [fst_ibJointMeasure]
  have hmapXY : P.map (fun ω ↦ (ibX (β := β) T ω, ibY T ω)) = ρ := by
    change P.fst = ρ
    rw [fst_ibJointMeasure]
  have hmapXT : P.map (fun ω ↦ (ibX (β := β) T ω, ibT T ω)) = ρ.fst ⊗ₘ T.kernel :=
    map_ibX_ibT_eq_compProd ρ T
  have haeT : ⇑(condDistrib (ibT (β := β) T) (ibX T) P) =ᵐ[ρ.fst] ⇑T.kernel := by
    rw [← hmapX]
    exact (condDistrib_ae_eq_iff_measure_eq_compProd hX.aemeasurable hT.aemeasurable
      T.kernel).2 (by rw [hmapX]; exact hmapXT)
  have haeY : ⇑(condDistrib (ibY (β := β) T) (ibX T) P) =ᵐ[ρ.fst] ⇑ρ.condKernel := by
    rw [← hmapX]
    refine (condDistrib_ae_eq_iff_measure_eq_compProd hX.aemeasurable hY.aemeasurable
      ρ.condKernel).2 ?_
    rw [hmapX, hmapXY]
    exact (ρ.disintegrate ρ.condKernel).symm
  rw [hmapX, ← Measure.compProd_eq_comp_prod]
  have hcongr : ρ.fst ⊗ₘ (condDistrib (ibY (β := β) T) (ibX T) P ×ₖ
      condDistrib (ibT (β := β) T) (ibX T) P) =
      ρ.fst ⊗ₘ (ρ.condKernel ×ₖ T.kernel) := by
    refine Measure.compProd_congr ?_
    filter_upwards [haeY, haeT] with x hxY hxT
    rw [Kernel.prod_apply, Kernel.prod_apply, hxY, hxT]
  rw [hcongr]
  refine Measure.ext_prod fun {A BC} hA hBC ↦ ?_
  have hmXYZ : Measurable (fun ω : (α × β) × T.Rep ↦ (ibX T ω, ibY T ω, ibT T ω)) :=
    hX.prodMk (hY.prodMk hT)
  rw [Measure.map_apply hmXYZ (hA.prod hBC), Measure.compProd_apply (hA.prod hBC),
    ibJointMeasure_def, Measure.compProd_apply (hmXYZ (hA.prod hBC))]
  nth_rw 1 [← ρ.disintegrate ρ.condKernel]
  rw [Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hmXYZ (hA.prod hBC)))]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · have hsliceA : Prod.mk x ⁻¹' (A ×ˢ BC) = BC := by ext q; simp [hx]
    rw [hsliceA, Kernel.prod_apply, Measure.prod_apply hBC]
    refine lintegral_congr fun y ↦ ?_
    have hslice : Prod.mk (x, y) ⁻¹'
        ((fun ω : (α × β) × T.Rep ↦ (ibX T ω, ibY T ω, ibT T ω)) ⁻¹' (A ×ˢ BC)) =
        Prod.mk y ⁻¹' BC := by
      ext t; simp [ibX, ibY, ibT, hx]
    rw [hslice, Kernel.comap_apply]
  · have hsliceA : Prod.mk x ⁻¹' (A ×ˢ BC) = ∅ := by ext q; simp [hx]
    rw [hsliceA, measure_empty]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hslice : Prod.mk (x, y) ⁻¹'
        ((fun ω : (α × β) × T.Rep ↦ (ibX T ω, ibY T ω, ibT T ω)) ⁻¹' (A ×ˢ BC)) = ∅ := by
      ext t; simp [ibX, ibY, ibT, hx]
    rw [hslice, measure_empty]; rfl

/-- Conditional mutual information $I(Y; T \mid X)$ vanishes for every Markov encoder $T$. -/
theorem condMutualInfoRV_ibJointMeasure_eq_zero (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) :
    condMutualInfoRV (ibY (β := β) T) (ibT T) (ibX T) (ibJointMeasure ρ T) = 0 :=
  condMutualInfoRV_eq_zero_of_condIndepFun (measurable_ibX T) (measurable_ibY T) (measurable_ibT T)
    (ibJointMeasure_condIndepFun ρ T)

/-- Encoder-side Data Processing Inequality: $I(T; Y) \le I(X; T)$ in `ℝ≥0∞`. -/
theorem mutualInfoRV_ibT_ibY_le_ibCompressionE (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) :
    mutualInfoRV (ibT T) (ibY (β := β) T) (ibJointMeasure ρ T) ≤ ibCompressionE ρ T :=
  mutualInfoRV_le_left_of_condIndepFun (measurable_ibX T) (measurable_ibY T) (measurable_ibT T)
    (ibJointMeasure_condIndepFun ρ T)

/-- Target-side Data Processing Inequality: $I(T; Y) \le I(X; Y)$ in `ℝ≥0∞`. -/
theorem mutualInfoRV_ibT_ibY_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (T : MarkovEncoder.{u, v} α) :
    mutualInfoRV (ibT T) (ibY (β := β) T) (ibJointMeasure ρ T) ≤ mutualInfo ρ := by
  have hle := mutualInfoRV_le_right_of_condIndepFun (measurable_ibX T) (measurable_ibY T)
    (measurable_ibT T) (ibJointMeasure_condIndepFun ρ T)
  have hXY : mutualInfoRV (ibX (β := β) T) (ibY T) (ibJointMeasure ρ T) = mutualInfo ρ := by
    rw [mutualInfoRV_def]
    change mutualInfo (ibJointMeasure ρ T).fst = mutualInfo ρ
    rw [fst_ibJointMeasure]
  rwa [hXY] at hle

/-- Real-valued DPI bounds: $0 \le I(T; Y) \le I(X; T)$ and $I(T; Y) \le I(X; Y)$ whenever
`T` is feasible (`I(X; T) < ∞`) and `mutualInfo ρ ≠ ⊤`. -/
theorem ibRelevance_le_ibCompression {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {T : MarkovEncoder.{u, v} α} (hT : IsFeasibleEncoder ρ T) :
    ibRelevance ρ T ≤ ibCompression ρ T :=
  ENNReal.toReal_mono hT (mutualInfoRV_ibT_ibY_le_ibCompressionE ρ T)

theorem ibRelevance_le_ibTargetInfo {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) (T : MarkovEncoder.{u, v} α) :
    ibRelevance ρ T ≤ ibTargetInfo ρ :=
  ENNReal.toReal_mono hρ (mutualInfoRV_ibT_ibY_le_mutualInfo ρ T)

omit [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β] in
/-- The constant encoder achieves `I(X; T) = 0` and `I(T; Y) = 0`. -/
@[simp]
theorem ibCompressionE_constEncoder (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (γ : Type (max u v)) [MeasurableSpace γ] [StandardBorelSpace γ] (c : γ) :
    ibCompressionE ρ (constEncoder.{u, v} γ c) = 0 := by
  rw [ibCompressionE_def, mutualInfoRV_eq_zero_iff_indepFun
    ((measurable_ibX (β := β) (constEncoder.{u, v} γ c)).aemeasurable
      (μ := ibJointMeasure ρ (constEncoder.{u, v} γ c)))
    ((measurable_ibT (β := β) (constEncoder.{u, v} γ c)).aemeasurable
      (μ := ibJointMeasure ρ (constEncoder.{u, v} γ c)))]
  let c' : (constEncoder.{u, v} (α := α) γ c).Rep := c
  have hae : ibT (β := β) (constEncoder.{u, v} (α := α) γ c) =ᵐ[
      ibJointMeasure ρ (constEncoder.{u, v} (α := α) γ c)]
      fun _ ↦ c' := by
    change ∀ᵐ ω ∂ibJointMeasure ρ (constEncoder.{u, v} γ c),
      ibT (β := β) (constEncoder.{u, v} γ c) ω = c'
    rw [ae_iff, ibJointMeasure_def]
    have hcompl :
        {ω : (α × β) × (constEncoder.{u, v} γ c).Rep |
          ¬ibT (β := β) (constEncoder.{u, v} γ c) ω = c'} =
        {ω : (α × β) × (constEncoder.{u, v} γ c).Rep |
          ibT (β := β) (constEncoder.{u, v} γ c) ω = c'}ᶜ := rfl
    rw [hcompl,
      Measure.compProd_apply
        (measurableSet_eq_fun (measurable_ibT (β := β) (constEncoder.{u, v} γ c))
          measurable_const).compl]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hslice : Prod.mk p ⁻¹'
        {ω : (α × β) × (constEncoder.{u, v} γ c).Rep |
          ibT (β := β) (constEncoder.{u, v} γ c) ω = c'}ᶜ =
        {t : (constEncoder.{u, v} γ c).Rep | t = c'}ᶜ := by
      ext t; simp [ibT]
    rw [hslice, Kernel.comap_apply]
    change (Kernel.deterministic (fun _ ↦ c) measurable_const) p.1 {t : γ | t = c}ᶜ = 0
    have hneq : MeasurableSet {t : γ | t = c}ᶜ :=
      (measurableSet_eq_fun (fun ⦃s⦄ h ↦ h) measurable_const).compl
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ hneq]
    simp
  exact (indepFun_const_right (ibX (β := β) (constEncoder.{u, v} γ c)) c').congr
    Filter.EventuallyEq.rfl hae.symm

omit [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β] in
theorem isFeasibleEncoder_constEncoder (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (γ : Type (max u v)) [MeasurableSpace γ] [StandardBorelSpace γ] (c : γ) :
    IsFeasibleEncoder ρ (constEncoder γ c) := by
  simp [IsFeasibleEncoder]

omit [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β] in
@[simp]
theorem ibCompression_constEncoder (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (γ : Type (max u v)) [MeasurableSpace γ] [StandardBorelSpace γ] (c : γ) :
    ibCompression ρ (constEncoder γ c) = 0 := by
  simp [ibCompression]

@[simp]
theorem ibRelevance_constEncoder (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (γ : Type (max u v)) [MeasurableSpace γ] [StandardBorelSpace γ] (c : γ) :
    ibRelevance ρ (constEncoder γ c) = 0 := by
  have hle := ibRelevance_le_ibCompression (isFeasibleEncoder_constEncoder ρ γ c)
  linarith [ibRelevance_nonneg ρ (constEncoder γ c), ibCompression_constEncoder ρ γ c]

end MarkovAndDPI

section IdentityEncoder

universe u v

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β]

/-- The identity encoder `T = X` achieves `I(T; Y) = I(X; Y)`. -/
@[simp]
theorem ibRelevance_idEncoder (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    ibRelevance ρ (idEncoder.{u, v}) = ibTargetInfo ρ := by
  rw [ibRelevance_def, ibTargetInfo_def, mutualInfoRV_def]
  congr 1
  have hm1 : Measurable (fun ω : (α × β) × (idEncoder.{u, v} (α := α)).Rep ↦
      (ibT (β := β) (idEncoder.{u, v}) ω, ibY (idEncoder.{u, v}) ω)) :=
    (measurable_ibT (β := β) _).prodMk (measurable_ibY _)
  let fup : α × β → (idEncoder.{u, v} (α := α)).Rep × β :=
    fun p ↦ (ULift.up.{v, u} p.1, p.2)
  have hm2 : Measurable fup :=
    (measurable_up (α := α)).prodMap measurable_id
  have hmap : (ibJointMeasure ρ (idEncoder.{u, v})).map
      (fun ω ↦ (ibT (β := β) (idEncoder.{u, v}) ω, ibY (idEncoder.{u, v}) ω)) =
      ρ.map fup := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs,
      ibJointMeasure_def, Measure.compProd_apply (hm1 hs), ← lintegral_indicator_one (hm2 hs)]
    refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
    rw [Kernel.comap_apply]
    change (Kernel.deterministic ULift.up measurable_up) x _ = _
    rw [Kernel.deterministic_apply]
    let ux : (idEncoder.{u, v} (α := α)).Rep := ULift.up.{v, u} x
    change (@Measure.dirac (idEncoder.{u, v} (α := α)).Rep
      (idEncoder.{u, v} (α := α)).instMeas ux) _ = _
    rw [Measure.dirac_apply]
    by_cases hxy : (ux, y) ∈ s
    · rw [Set.indicator_of_mem (show (x, y) ∈ fup ⁻¹' s from hxy),
        Set.indicator_of_mem (show ux ∈ _ from hxy), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show (x, y) ∉ fup ⁻¹' s from hxy),
        Set.indicator_of_notMem (show ux ∉ _ from hxy)]
  rw [hmap]
  refine le_antisymm (mutualInfo_map_prodMap_le ρ measurable_up measurable_id) ?_
  have hback : ρ = (ρ.map
      (Prod.map (ULift.up.{v, u} : α → ULift.{v, u} α) (id : β → β))).map
      (Prod.map (ULift.down.{v, u} : ULift.{v, u} α → α) (id : β → β)) := by
    rw [Measure.map_map (measurable_down.prodMap measurable_id)
      (measurable_up.prodMap measurable_id)]
    have hid : Prod.map (ULift.down.{v, u} : ULift.{v, u} α → α) (id : β → β) ∘
        Prod.map (ULift.up.{v, u} : α → ULift.{v, u} α) (id : β → β) = id := by
      ext ⟨x, y⟩ <;> rfl
    rw [hid]
    exact Measure.map_id.symm
  conv_lhs => rw [hback]
  exact mutualInfo_map_prodMap_le _ measurable_down measurable_id

end IdentityEncoder

/-! ### IB Functional, IB Curve, Information Plane, and Lagrangians -/

section IBDefinitions

universe u v

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- **Definition 1 (`def:ib_functional`, `eq:ib_functional`)**: the Information Bottleneck
functional $F_{\mathrm{IB},\max}(r) = \sup_{T \in \Delta, I(X;T) \le r} I(T; Y)$. -/
def ibFunctional (ρ : Measure (α × β)) (r : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ T : MarkovEncoder.{u, v} α,
    IsFeasibleEncoder ρ T ∧ ibCompression ρ T ≤ r ∧ ibRelevance ρ T = y}

lemma ibFunctional_def (ρ : Measure (α × β)) (r : ℝ) :
    ibFunctional ρ r = sSup {y : ℝ | ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ ibCompression ρ T ≤ r ∧ ibRelevance ρ T = y} := rfl

/-- **Definition 2 (`def:ib_curve`)**: the IB curve in the information plane is the graph
$\{(r, F_{\mathrm{IB},\max}(r)) : r \in [0, \infty)\}$. -/
def ibCurve (ρ : Measure (α × β)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = ibFunctional ρ p.1}

lemma ibCurve_def (ρ : Measure (α × β)) :
    ibCurve ρ = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = ibFunctional ρ p.1} := rfl

/-- **Definition 3 (Information plane)**: coordinates $(I(X; T), I(T; Y))$ of an encoder $T$. -/
def ibInfoPoint (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) : ℝ × ℝ :=
  (ibCompression ρ T, ibRelevance ρ T)

lemma ibInfoPoint_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) :
    ibInfoPoint ρ T = (ibCompression ρ T, ibRelevance ρ T) := rfl

/-- **Definition 4 (`def:ib_lagrangian`)**: the standard IB Lagrangian
$\mathcal{L}_{\mathrm{IB}}(T; \beta) = I(T; Y) - \beta I(X; T)$. -/
def ibLagrangian (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (beta : ℝ) : ℝ :=
  ibRelevance ρ T - beta * ibCompression ρ T

lemma ibLagrangian_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (beta : ℝ) :
    ibLagrangian ρ T beta = ibRelevance ρ T - beta * ibCompression ρ T := rfl

/-- **Convex IB Lagrangian (`th:ib_convex_lagrangians`)**:
$\mathcal{L}_{\mathrm{IB}, u}(T; \beta_u) = I(T; Y) - \beta_u u(I(X; T))$. -/
def convexIBLagrangian (ρ : Measure (α × β)) (u : ℝ → ℝ)
    (T : MarkovEncoder.{u, v} α) (betaU : ℝ) : ℝ :=
  ibRelevance ρ T - betaU * u (ibCompression ρ T)

lemma convexIBLagrangian_def (ρ : Measure (α × β)) (u : ℝ → ℝ)
    (T : MarkovEncoder.{u, v} α) (betaU : ℝ) :
    convexIBLagrangian ρ u T betaU = ibRelevance ρ T - betaU * u (ibCompression ρ T) := rfl

/-- **Definition 9 (`def:ib_dual_f`, `eq:ib_optim_min`)**: the IB dual functional
$F_{\mathrm{IB},\min}(i) = \inf_{T \in \Delta, I(T; Y) \ge i} I(X; T)$. -/
def ibDualFunctional (ρ : Measure (α × β)) (i : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ T : MarkovEncoder.{u, v} α,
    IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T ∧ ibCompression ρ T = r}

lemma ibDualFunctional_def (ρ : Measure (α × β)) (i : ℝ) :
    ibDualFunctional ρ i = sInf {r : ℝ | ∃ T : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T ∧ ibCompression ρ T = r} := rfl

/-- Dual IB Lagrangian $\mathcal{L}_{\mathrm{IB},\mathrm{dual}}(T; \beta_{\mathrm{dual}}) =
I(X; T) - \beta_{\mathrm{dual}} I(T; Y)$. -/
def dualIBLagrangian (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (betaDual : ℝ) : ℝ :=
  ibCompression ρ T - betaDual * ibRelevance ρ T

lemma dualIBLagrangian_def (ρ : Measure (α × β)) (T : MarkovEncoder.{u, v} α) (betaDual : ℝ) :
    dualIBLagrangian ρ T betaDual = ibCompression ρ T - betaDual * ibRelevance ρ T := rfl

/-- Concave IB Lagrangian $\mathcal{L}_{\mathrm{IB}, v}(T; \beta_v) =
I(X; T) - \beta_v v(I(T; Y))$. -/
def concaveIBLagrangian (ρ : Measure (α × β)) (v : ℝ → ℝ)
    (T : MarkovEncoder.{u, v} α) (betaV : ℝ) : ℝ :=
  ibCompression ρ T - betaV * v (ibRelevance ρ T)

lemma concaveIBLagrangian_def (ρ : Measure (α × β)) (v : ℝ → ℝ)
    (T : MarkovEncoder.{u, v} α) (betaV : ℝ) :
    concaveIBLagrangian ρ v T betaV = ibCompression ρ T - betaV * v (ibRelevance ρ T) := rfl

/-- Dual concave IB Lagrangian $\mathcal{L}_{\mathrm{IB}, v, \mathrm{dual}}(T;
\beta_{v,\mathrm{dual}}) = v(I(T; Y)) - \beta_{v,\mathrm{dual}} I(X; T)$. -/
def dualConcaveIBLagrangian (ρ : Measure (α × β)) (v : ℝ → ℝ)
    (T : MarkovEncoder.{u, v} α) (betaVDual : ℝ) : ℝ :=
  v (ibRelevance ρ T) - betaVDual * ibCompression ρ T

lemma dualConcaveIBLagrangian_def (ρ : Measure (α × β)) (v : ℝ → ℝ)
    (T : MarkovEncoder.{u, v} α) (betaVDual : ℝ) :
    dualConcaveIBLagrangian ρ v T betaVDual =
      v (ibRelevance ρ T) - betaVDual * ibCompression ρ T := rfl

/-- Dual convex IB Lagrangian $\mathcal{L}_{\mathrm{IB}, u, \mathrm{dual}}(T;
\beta_{u,\mathrm{dual}}) = u(I(X; T)) - \beta_{u,\mathrm{dual}} I(T; Y)$. -/
def dualConvexIBLagrangian (ρ : Measure (α × β)) (u : ℝ → ℝ)
    (T : MarkovEncoder.{u, v} α) (betaUDual : ℝ) : ℝ :=
  u (ibCompression ρ T) - betaUDual * ibRelevance ρ T

lemma dualConvexIBLagrangian_def (ρ : Measure (α × β)) (u : ℝ → ℝ)
    (T : MarkovEncoder.{u, v} α) (betaUDual : ℝ) :
    dualConvexIBLagrangian ρ u T betaUDual =
      u (ibCompression ρ T) - betaUDual * ibRelevance ρ T := rfl

end IBDefinitions

/-! ### Time-sharing convex combination of encoders and concavity of `ibFunctional` -/

section TimeSharing

universe u v

section MixKernel

variable {α : Type u} [MeasurableSpace α]

/-- Mixture kernel combining two transition kernels `κ₁` and `κ₂` with weights `a` and `b`
tagged by a selector bit in `Bool × (γ₁ ⊕ γ₂)`. -/
def mixKernel {γ₁ γ₂ : Type*} [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    (a b : ℝ≥0) (κ₁ : Kernel α γ₁) (κ₂ : Kernel α γ₂) :
    Kernel α (Bool × (γ₁ ⊕ γ₂)) where
  toFun x :=
    (a : ℝ≥0∞) • ((κ₁ x).map fun t₁ ↦ (false, Sum.inl t₁)) +
      (b : ℝ≥0∞) • ((κ₂ x).map fun t₂ ↦ (true, Sum.inr t₂))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm1 : Measurable (fun t₁ : γ₁ ↦ (false, (Sum.inl t₁ : γ₁ ⊕ γ₂))) :=
      measurable_const.prodMk measurable_inl
    have hm2 : Measurable (fun t₂ : γ₂ ↦ (true, (Sum.inr t₂ : γ₁ ⊕ γ₂))) :=
      measurable_const.prodMk measurable_inr
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hm1 hs, Measure.map_apply hm2 hs]
    exact ((Kernel.measurable_coe κ₁ (hm1 hs)).const_mul _).add
      ((Kernel.measurable_coe κ₂ (hm2 hs)).const_mul _)

theorem isMarkovKernel_mixKernel {γ₁ γ₂ : Type*} [MeasurableSpace γ₁]
    [MeasurableSpace γ₂] {a b : ℝ≥0} (hab : a + b = 1) (κ₁ : Kernel α γ₁) (κ₂ : Kernel α γ₂)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (mixKernel a b κ₁ κ₂) where
  isProbabilityMeasure x := ⟨by
    have hm1 : Measurable (fun t₁ : γ₁ ↦ (false, (Sum.inl t₁ : γ₁ ⊕ γ₂))) :=
      measurable_const.prodMk measurable_inl
    have hm2 : Measurable (fun t₂ : γ₂ ↦ (true, (Sum.inr t₂ : γ₁ ⊕ γ₂))) :=
      measurable_const.prodMk measurable_inr
    simp only [mixKernel, Kernel.coe_mk, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Measure.map_apply hm1 MeasurableSet.univ,
      Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩

/-- Time-sharing convex combination of two Markov encoders `T₁` and `T₂` with weights `a + b = 1`.
A Bernoulli(`b`) coin flip selects `T₁` on `false` and `T₂` on `true`, preserving the coin-flip
tag in `Bool × (T₁.Rep ⊕ T₂.Rep)` so mutual informations interpolate affinely. -/
def mixEncoder {a b : ℝ≥0} (hab : a + b = 1)
    (T₁ T₂ : MarkovEncoder.{u, v} α) : MarkovEncoder.{u, v} α where
  Rep := Bool × (T₁.Rep ⊕ T₂.Rep)
  instBorel := by
    let _ : StandardBorelSpace (T₁.Rep ⊕ T₂.Rep) := standardBorelSpace_sum
    infer_instance
  instNonempty := ⟨(false, Sum.inl (Classical.arbitrary T₁.Rep))⟩
  kernel := mixKernel a b T₁.kernel T₂.kernel
  instMarkov := isMarkovKernel_mixKernel hab T₁.kernel T₂.kernel

end MixKernel

variable {α : Type u} {β : Type v}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

private lemma mutualInfo_emb_inl {δ γ₁ γ₂ : Type*} [MeasurableSpace δ] [MeasurableSpace γ₁]
    [Nonempty γ₁] [MeasurableSpace γ₂] (μ : Measure (δ × γ₁)) [IsProbabilityMeasure μ] :
    mutualInfo (μ.map (Prod.map id (fun t₁ : γ₁ ↦ (false, (Sum.inl t₁ : γ₁ ⊕ γ₂))))) =
      mutualInfo μ := by
  let e : γ₁ → Bool × (γ₁ ⊕ γ₂) := fun t₁ ↦ (false, Sum.inl t₁)
  let g : Bool × (γ₁ ⊕ γ₂) → γ₁ := fun u ↦ Sum.elim id (fun _ ↦ Classical.arbitrary γ₁) u.2
  have he : Measurable e := measurable_const.prodMk measurable_inl
  have hg : Measurable g := measurable_id.sumElim measurable_const |>.comp measurable_snd
  refine le_antisymm (mutualInfo_map_prodMap_le μ measurable_id he) ?_
  have hback : μ = (μ.map (Prod.map id e)).map (Prod.map id g) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (measurable_id.prodMap he)]
    have hid : Prod.map (id : δ → δ) g ∘ Prod.map id e = id := by
      ext ⟨z, t₁⟩ <;> rfl
    change μ = μ.map (Prod.map (id : δ → δ) g ∘ Prod.map id e)
    rw [hid]
    exact Measure.map_id.symm
  conv_lhs => rw [hback]
  exact mutualInfo_map_prodMap_le _ measurable_id hg

private lemma mutualInfo_emb_inr {δ γ₁ γ₂ : Type*} [MeasurableSpace δ] [MeasurableSpace γ₁]
    [MeasurableSpace γ₂] [Nonempty γ₂] (μ : Measure (δ × γ₂)) [IsProbabilityMeasure μ] :
    mutualInfo (μ.map (Prod.map id (fun t₂ : γ₂ ↦ (true, (Sum.inr t₂ : γ₁ ⊕ γ₂))))) =
      mutualInfo μ := by
  let e : γ₂ → Bool × (γ₁ ⊕ γ₂) := fun t₂ ↦ (true, Sum.inr t₂)
  let g : Bool × (γ₁ ⊕ γ₂) → γ₂ := fun u ↦ Sum.elim (fun _ ↦ Classical.arbitrary γ₂) id u.2
  have he : Measurable e := measurable_const.prodMk measurable_inr
  have hg : Measurable g := measurable_const.sumElim measurable_id |>.comp measurable_snd
  refine le_antisymm (mutualInfo_map_prodMap_le μ measurable_id he) ?_
  have hback : μ = (μ.map (Prod.map id e)).map (Prod.map id g) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (measurable_id.prodMap he)]
    have hid : Prod.map (id : δ → δ) g ∘ Prod.map id e = id := by
      ext ⟨z, t₂⟩ <;> rfl
    change μ = μ.map (Prod.map (id : δ → δ) g ∘ Prod.map id e)
    rw [hid]
    exact Measure.map_id.symm
  conv_lhs => rw [hback]
  exact mutualInfo_map_prodMap_le _ measurable_id hg

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma mutualInfoRV_mixEncoder_comp (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {a b : ℝ≥0} (hab : a + b = 1) (T₁ T₂ : MarkovEncoder.{u, v} α)
    {δ : Type*} [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {f : α × β → δ} (hf : Measurable f) :
    mutualInfoRV (fun ω ↦ f ω.1) (ibT (mixEncoder hab T₁ T₂))
        (ibJointMeasure ρ (mixEncoder hab T₁ T₂)) =
      (a : ℝ≥0∞) * mutualInfoRV (fun ω ↦ f ω.1) (ibT T₁) (ibJointMeasure ρ T₁) +
        (b : ℝ≥0∞) * mutualInfoRV (fun ω ↦ f ω.1) (ibT T₂) (ibJointMeasure ρ T₂) := by
  dsimp only [mixEncoder]
  have : StandardBorelSpace (T₁.Rep ⊕ T₂.Rep) := standardBorelSpace_sum
  have : IsMarkovKernel (mixKernel a b T₁.kernel T₂.kernel) := isMarkovKernel_mixKernel hab _ _
  let T : MarkovEncoder.{u, v} α :=
    ⟨Bool × (T₁.Rep ⊕ T₂.Rep), mixKernel a b T₁.kernel T₂.kernel⟩
  let P := ibJointMeasure ρ T
  have hprobP : IsProbabilityMeasure P := by
    dsimp only [P]; exact instIsProbabilityMeasureIbJointMeasure ρ T
  let Z : (α × β) × T.Rep → δ := fun ω ↦ f ω.1
  let B : (α × β) × T.Rep → Bool := fun ω ↦ ω.2.1
  change mutualInfoRV Z (ibT (β := β) T) P =
    (a : ℝ≥0∞) * mutualInfoRV (fun ω ↦ f ω.1) (ibT T₁) (ibJointMeasure ρ T₁) +
      (b : ℝ≥0∞) * mutualInfoRV (fun ω ↦ f ω.1) (ibT T₂) (ibJointMeasure ρ T₂)
  have hZ : Measurable Z := hf.comp measurable_fst
  have hB : Measurable B :=
    (measurable_fst (α := Bool) (β := T₁.Rep ⊕ T₂.Rep)).comp
      (measurable_snd (α := α × β) (β := T.Rep))
  have hT : Measurable (ibT (β := β) T) := measurable_ibT T
  have hchain :=
    mutualInfoRV_prod_right_eq_add (P := P) hZ.aemeasurable hT.aemeasurable hB.aemeasurable
  have hTB :
      mutualInfoRV Z (fun ω ↦ (ibT (β := β) T ω, B ω)) P = mutualInfoRV Z (ibT (β := β) T) P := by
    refine le_antisymm ?_ ?_
    · exact mutualInfoRV_comp_le (P := P) hZ.aemeasurable hT.aemeasurable
        measurable_id (measurable_id.prodMk (measurable_fst (α := Bool) (β := T₁.Rep ⊕ T₂.Rep)))
    · exact mutualInfoRV_comp_le (P := P) hZ.aemeasurable (hT.prodMk hB).aemeasurable
        measurable_id measurable_fst
  rw [hTB] at hchain
  let ν₁ : Measure (δ × T.Rep) :=
    ((ibJointMeasure ρ T₁).map (fun ω ↦ (f ω.1, ibT T₁ ω))).map
      (Prod.map id (fun t₁ ↦ ((false, Sum.inl t₁) : T.Rep)))
  let ν₂ : Measure (δ × T.Rep) :=
    ((ibJointMeasure ρ T₂).map (fun ω ↦ (f ω.1, ibT T₂ ω))).map
      (Prod.map id (fun t₂ ↦ ((true, Sum.inr t₂) : T.Rep)))
  have hPmap : P.map (fun ω ↦ (Z ω, ibT (β := β) T ω)) = (a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂ := by
    dsimp only [P]
    refine Measure.ext fun s hs ↦ ?_
    have hm1 : Measurable (fun t₁ : T₁.Rep ↦ ((false, (Sum.inl t₁ : T₁.Rep ⊕ T₂.Rep)) : T.Rep)) :=
      measurable_const.prodMk measurable_inl
    have hm2 : Measurable (fun t₂ : T₂.Rep ↦ ((true, (Sum.inr t₂ : T₁.Rep ⊕ T₂.Rep)) : T.Rep)) :=
      measurable_const.prodMk measurable_inr
    have hmap1 : Measurable (Prod.map (id : δ → δ) (fun t₁ : T₁.Rep ↦
        ((false, (Sum.inl t₁ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) :=
      measurable_id.prodMap hm1
    have hmap2 : Measurable (Prod.map (id : δ → δ) (fun t₂ : T₂.Rep ↦
        ((true, (Sum.inr t₂ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) :=
      measurable_id.prodMap hm2
    have hmZ1 : Measurable (fun ω : (α × β) × T₁.Rep ↦ (f ω.1, ibT T₁ ω)) :=
      (hf.comp measurable_fst).prodMk (measurable_ibT T₁)
    have hmZ2 : Measurable (fun ω : (α × β) × T₂.Rep ↦ (f ω.1, ibT T₂ ω)) :=
      (hf.comp measurable_fst).prodMk (measurable_ibT T₂)
    rw [Measure.map_apply (hZ.prodMk hT) hs, ibJointMeasure_def,
      Measure.compProd_apply ((hZ.prodMk hT) hs), FunLike.coe_add, FunLike.coe_smul,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [ν₁, ν₂, Measure.map_apply hmap1 hs, Measure.map_apply hmap2 hs,
      Measure.map_apply hmZ1 (hmap1 hs), Measure.map_apply hmZ2 (hmap2 hs),
      ibJointMeasure_def, Measure.compProd_apply (hmZ1 (hmap1 hs)),
      Measure.compProd_apply (hmZ2 (hmap2 hs))]
    rw [← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left (hmZ1 (hmap1 hs))),
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left (hmZ2 (hmap2 hs))),
      ← lintegral_add_left ((Kernel.measurable_kernel_prodMk_left
        (hmZ1 (hmap1 hs))).const_mul _)]
    refine lintegral_congr fun p ↦ ?_
    have hslice_meas : MeasurableSet (Prod.mk p ⁻¹' ((fun a ↦ (Z a, ibT T a)) ⁻¹' s)) :=
      measurable_prodMk_left ((hZ.prodMk hT) hs)
    have hker : T.kernel p.1 =
        (a : ℝ≥0∞) • (T₁.kernel p.1).map
          (fun t₁ : T₁.Rep ↦ ((false, (Sum.inl t₁ : T₁.Rep ⊕ T₂.Rep)) : T.Rep)) +
        (b : ℝ≥0∞) • (T₂.kernel p.1).map
          (fun t₂ : T₂.Rep ↦ ((true, (Sum.inr t₂ : T₁.Rep ⊕ T₂.Rep)) : T.Rep)) := by
      dsimp only [T, mixKernel]; rfl
    rw [Kernel.comap_apply, hker, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply hm1 hslice_meas, Measure.map_apply hm2 hslice_meas]
    congr 2
  have hBmap : P.map B = (a : ℝ≥0∞) • Measure.dirac false + (b : ℝ≥0∞) • Measure.dirac true := by
    have hcomp : B = (Prod.fst ∘ Prod.snd) ∘ (fun ω ↦ (Z ω, ibT (β := β) T ω)) := rfl
    have hproj : Measurable (Prod.fst ∘ Prod.snd : δ × T.Rep → Bool) :=
      (measurable_fst (α := Bool) (β := T₁.Rep ⊕ T₂.Rep)).comp
        (measurable_snd (α := δ) (β := T.Rep))
    rw [hcomp, ← Measure.map_map (μ := P) hproj (hZ.prodMk hT),
      hPmap, Measure.map_add _ _ hproj,
      Measure.map_smul, Measure.map_smul]
    · have h1 : ν₁.map (Prod.fst ∘ Prod.snd) = Measure.dirac false := by
        dsimp only [ν₁]
        rw [Measure.map_map hproj (measurable_id.prodMap (measurable_const.prodMk measurable_inl))]
        have hconst : ((Prod.fst ∘ Prod.snd) ∘
            Prod.map (id : δ → δ) (fun t₁ : T₁.Rep ↦
              ((false, (Sum.inl t₁ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) =
            fun _ ↦ false := by ext ⟨z, t₁⟩; rfl
        rw [hconst, Measure.map_const, measure_univ, one_smul]
      have h2 : ν₂.map (Prod.fst ∘ Prod.snd) = Measure.dirac true := by
        dsimp only [ν₂]
        rw [Measure.map_map hproj (measurable_id.prodMap (measurable_const.prodMk measurable_inr))]
        have hconst : ((Prod.fst ∘ Prod.snd) ∘
            Prod.map (id : δ → δ) (fun t₂ : T₂.Rep ↦
              ((true, (Sum.inr t₂ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) =
            fun _ ↦ true := by ext ⟨z, t₂⟩; rfl
        rw [hconst, Measure.map_const, measure_univ, one_smul]
      rw [h1, h2]
    · exact hproj.aemeasurable
    · exact hproj.aemeasurable
  have hZBmap : P.map (fun ω ↦ (Z ω, B ω)) =
      (P.map Z).prod ((a : ℝ≥0∞) • Measure.dirac false + (b : ℝ≥0∞) • Measure.dirac true) := by
    have hcomp : (fun ω ↦ (Z ω, B ω)) =
        Prod.map id Prod.fst ∘ (fun ω ↦ (Z ω, ibT (β := β) T ω)) := rfl
    rw [hcomp, ← Measure.map_map (μ := P) (measurable_id.prodMap measurable_fst)
      (hZ.prodMk hT), hPmap]
    have hZ1 : ν₁.fst = ρ.map f := by
      dsimp only [ν₁]
      have hp1 : Measurable (Prod.fst ∘ Prod.map (id : δ → δ)
          (fun t₁ : T₁.Rep ↦ ((false, (Sum.inl t₁ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) :=
        measurable_fst.comp (measurable_id.prodMap (measurable_const.prodMk measurable_inl))
      have hmZ1 : Measurable (fun ω : (α × β) × T₁.Rep ↦ (f ω.1, ibT T₁ ω)) :=
        (hf.comp measurable_fst).prodMk (measurable_ibT T₁)
      rw [Measure.fst,
        Measure.map_map measurable_fst
          (measurable_id.prodMap (measurable_const.prodMk measurable_inl)),
        Measure.map_map hp1 hmZ1]
      have hf1 : ((Prod.fst ∘ Prod.map (id : δ → δ)
          (fun t₁ : T₁.Rep ↦ ((false, (Sum.inl t₁ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) ∘
          fun ω : (α × β) × T₁.Rep ↦ (f ω.1, ibT T₁ ω)) = f ∘ Prod.fst := rfl
      rw [hf1, ← Measure.map_map hf measurable_fst]
      change (ibJointMeasure ρ T₁).fst.map f = ρ.map f
      rw [fst_ibJointMeasure]
    have hZ2 : ν₂.fst = ρ.map f := by
      dsimp only [ν₂]
      have hp2 : Measurable (Prod.fst ∘ Prod.map (id : δ → δ)
          (fun t₂ : T₂.Rep ↦ ((true, (Sum.inr t₂ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) :=
        measurable_fst.comp (measurable_id.prodMap (measurable_const.prodMk measurable_inr))
      have hmZ2 : Measurable (fun ω : (α × β) × T₂.Rep ↦ (f ω.1, ibT T₂ ω)) :=
        (hf.comp measurable_fst).prodMk (measurable_ibT T₂)
      rw [Measure.fst,
        Measure.map_map measurable_fst
          (measurable_id.prodMap (measurable_const.prodMk measurable_inr)),
        Measure.map_map hp2 hmZ2]
      have hf2 : ((Prod.fst ∘ Prod.map (id : δ → δ)
          (fun t₂ : T₂.Rep ↦ ((true, (Sum.inr t₂ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) ∘
          fun ω : (α × β) × T₂.Rep ↦ (f ω.1, ibT T₂ ω)) = f ∘ Prod.fst := rfl
      rw [hf2, ← Measure.map_map hf measurable_fst]
      change (ibJointMeasure ρ T₂).fst.map f = ρ.map f
      rw [fst_ibJointMeasure]
    have hPZ : P.map Z = ρ.map f := by
      have hfP : Z = f ∘ Prod.fst := rfl
      rw [hfP, ← Measure.map_map hf measurable_fst]
      change (ibJointMeasure ρ T).fst.map f = ρ.map f
      rw [fst_ibJointMeasure]
    rw [hPZ]
    have hfin_mix : IsFiniteMeasure ((a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂) := ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩)⟩
    refine @Measure.ext_prod δ Bool _ _ _ _
      ⟨by rw [Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ];
            exact lt_top_iff_ne_top.2
              (measure_ne_top ((a : ℝ≥0∞) • ν₁ + (b : ℝ≥0∞) • ν₂) _)⟩
      fun {A S} hA hS ↦ ?_
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) (hA.prod hS),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hs1 : ν₁ ((Prod.map id Prod.fst) ⁻¹' (A ×ˢ S)) =
        (ρ.map f) A * Measure.dirac false S := by
      rw [← hZ1, Measure.fst_apply hA]
      by_cases hfS : false ∈ S
      · rw [Measure.dirac_apply' _ hS, Set.indicator_of_mem hfS, Pi.one_apply, mul_one]
        dsimp only [ν₁]
        rw [Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inl))
          ((measurable_id.prodMap measurable_fst) (hA.prod hS)),
          Measure.map_apply (measurable_id.prodMap (measurable_const.prodMk measurable_inl))
            (measurable_fst hA)]
        congr 1; refine Set.ext fun ⟨z, t₁⟩ ↦ ?_; simp [hfS]
      · rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem hfS, mul_zero]
        simp only [ν₁, Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inl))
          ((measurable_id.prodMap measurable_fst) (hA.prod hS))]
        have hemp : (Prod.map (id : δ → δ) (fun t₁ : T₁.Rep ↦
            ((false, (Sum.inl t₁ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) ⁻¹'
            (Prod.map id Prod.fst ⁻¹' (A ×ˢ S)) = ∅ := by
          ext ⟨z, t₁⟩; simp [hfS]
        rw [hemp, measure_empty]
    have hs2 : ν₂ ((Prod.map id Prod.fst) ⁻¹' (A ×ˢ S)) =
        (ρ.map f) A * Measure.dirac true S := by
      rw [← hZ2, Measure.fst_apply hA]
      by_cases htS : true ∈ S
      · rw [Measure.dirac_apply' _ hS, Set.indicator_of_mem htS, Pi.one_apply, mul_one]
        dsimp only [ν₂]
        rw [Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inr))
          ((measurable_id.prodMap measurable_fst) (hA.prod hS)),
          Measure.map_apply (measurable_id.prodMap (measurable_const.prodMk measurable_inr))
            (measurable_fst hA)]
        congr 1; refine Set.ext fun ⟨z, t₂⟩ ↦ ?_; simp [htS]
      · rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem htS, mul_zero]
        simp only [ν₂, Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inr))
          ((measurable_id.prodMap measurable_fst) (hA.prod hS))]
        have hemp : (Prod.map (id : δ → δ) (fun t₂ : T₂.Rep ↦
            ((true, (Sum.inr t₂ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) ⁻¹'
            (Prod.map id Prod.fst ⁻¹' (A ×ˢ S)) = ∅ := by
          ext ⟨z, t₂⟩; simp [htS]
        rw [hemp, measure_empty]
    rw [hs1, hs2, Measure.prod_prod, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hZB_zero : mutualInfoRV Z B P = 0 := by
    rw [mutualInfoRV_def, hZBmap, ← hBmap, mutualInfo_prod]
  rw [hZB_zero, zero_add] at hchain
  rw [hchain, condMutualInfoRV_def]
  have hprob_ν₁ : IsProbabilityMeasure ν₁ := ⟨by
    simp only [ν₁, Measure.map_apply
      (measurable_id.prodMap (measurable_const.prodMk measurable_inl)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hprob_ν₂ : IsProbabilityMeasure ν₂ := ⟨by
    simp only [ν₂, Measure.map_apply
      (measurable_id.prodMap (measurable_const.prodMk measurable_inr)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let κB : Kernel Bool (δ × T.Rep) :=
    { toFun := fun b' ↦ cond b' ν₂ ν₁
      measurable' := Measurable.of_discrete }
  have : IsMarkovKernel κB := ⟨fun b' ↦ by cases b' <;> dsimp [κB] <;> assumption⟩
  have hdisj : P.map (fun ω ↦ (B ω, (Z ω, ibT (β := β) T ω))) =
      (P.map (fun ω ↦ (B ω, (Z ω, ibT (β := β) T ω)))).fst ⊗ₘ κB := by
    have hfstB : (P.map (fun ω ↦ (B ω, (Z ω, ibT (β := β) T ω)))).fst = P.map B :=
      Measure.fst_map_prodMk₀ hB.aemeasurable (hZ.prodMk hT).aemeasurable
    rw [hfstB, hBmap]
    refine Measure.ext_prod fun {S U} hS hU ↦ ?_
    have hmBZT : Measurable (fun ω : (α × β) × T.Rep ↦
        (B ω, (Z ω, ibT (β := β) T ω))) := hB.prodMk (hZ.prodMk hT)
    rw [Measure.map_apply hmBZT (hS.prod hU), Measure.compProd_apply (hS.prod hU)]
    have hpre : (fun ω : (α × β) × T.Rep ↦ (B ω, (Z ω, ibT (β := β) T ω))) ⁻¹'
          (S ×ˢ U) =
        (fun ω : (α × β) × T.Rep ↦ (Z ω, ibT (β := β) T ω)) ⁻¹'
          {q : δ × T.Rep | q.2.1 ∈ S ∧ q ∈ U} := by
      ext ω; simp [B, ibT]
    have hset : MeasurableSet {q : δ × T.Rep | q.2.1 ∈ S ∧ q ∈ U} :=
      ((measurable_fst.comp measurable_snd) hS).inter hU
    rw [hpre, ← Measure.map_apply (hZ.prodMk hT) hset, hPmap,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    have h1 : ν₁ {q : δ × T.Rep | q.2.1 ∈ S ∧ q ∈ U} =
        S.indicator (fun b' ↦ κB b' U) false := by
      by_cases hfS : false ∈ S
      · rw [Set.indicator_of_mem hfS]; dsimp [κB, _root_.cond]
        simp only [ν₁, Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inl))
          hset, Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inl)) hU]
        congr 1; refine Set.ext fun ⟨z, t₁⟩ ↦ ?_
        change (z, false, Sum.inl t₁).2.1 ∈ S ∧ (z, false, Sum.inl t₁) ∈ U ↔
          (z, false, Sum.inl t₁) ∈ U
        simp [hfS]
      · rw [Set.indicator_of_notMem hfS]
        simp only [ν₁, Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inl))
          hset]
        have hemp : (Prod.map (id : δ → δ) (fun t₁ : T₁.Rep ↦
            ((false, (Sum.inl t₁ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) ⁻¹'
            {q : δ × T.Rep | q.2.1 ∈ S ∧ q ∈ U} = ∅ := by
          ext ⟨z, t₁⟩
          change (z, false, Sum.inl t₁).2.1 ∈ S ∧ (z, false, Sum.inl t₁) ∈ U ↔ False
          simp [hfS]
        rw [hemp, measure_empty]
    have h2 : ν₂ {q : δ × T.Rep | q.2.1 ∈ S ∧ q ∈ U} =
        S.indicator (fun b' ↦ κB b' U) true := by
      by_cases htS : true ∈ S
      · rw [Set.indicator_of_mem htS]; dsimp [κB, _root_.cond]
        simp only [ν₂, Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inr))
          hset, Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inr)) hU]
        congr 1; refine Set.ext fun ⟨z, t₂⟩ ↦ ?_
        change (z, true, Sum.inr t₂).2.1 ∈ S ∧ (z, true, Sum.inr t₂) ∈ U ↔
          (z, true, Sum.inr t₂) ∈ U
        simp [htS]
      · rw [Set.indicator_of_notMem htS]
        simp only [ν₂, Measure.map_apply
          (measurable_id.prodMap (measurable_const.prodMk measurable_inr))
          hset]
        have hemp : (Prod.map (id : δ → δ) (fun t₂ : T₂.Rep ↦
            ((true, (Sum.inr t₂ : T₁.Rep ⊕ T₂.Rep)) : T.Rep))) ⁻¹'
            {q : δ × T.Rep | q.2.1 ∈ S ∧ q ∈ U} = ∅ := by
          ext ⟨z, t₂⟩
          change (z, true, Sum.inr t₂).2.1 ∈ S ∧ (z, true, Sum.inr t₂) ∈ U ↔ False
          simp [htS]
        rw [hemp, measure_empty]
    rw [h1, h2]
    by_cases hfS : false ∈ S <;> by_cases htS : true ∈ S <;> simp [hfS, htS, κB, _root_.cond]
  have hae := eq_condKernel_of_measure_eq_compProd κB hdisj
  have hfstB : (P.map (fun ω ↦ (B ω, (Z ω, ibT (β := β) T ω)))).fst = P.map B :=
    Measure.fst_map_prodMk₀ hB.aemeasurable (hZ.prodMk hT).aemeasurable
  simp only [hfstB] at hae ⊢
  calc ∫⁻ b', mutualInfo ((P.map (fun ω ↦ (B ω, (Z ω, ibT (β := β) T ω)))).condKernel b') ∂(P.map B)
      = ∫⁻ b', mutualInfo (κB b') ∂(P.map B) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with b' hb'
          rw [hb']
    _ = (a : ℝ≥0∞) * mutualInfo ν₁ + (b : ℝ≥0∞) * mutualInfo ν₂ := by
          rw [hBmap, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
            lintegral_dirac, lintegral_dirac]
          rfl
    _ = (a : ℝ≥0∞) * mutualInfoRV (fun ω ↦ f ω.1) (ibT T₁) (ibJointMeasure ρ T₁) +
          (b : ℝ≥0∞) * mutualInfoRV (fun ω ↦ f ω.1) (ibT T₂) (ibJointMeasure ρ T₂) := by
          rw [mutualInfo_emb_inl, mutualInfo_emb_inr, ← mutualInfoRV_def, ← mutualInfoRV_def]

omit [StandardBorelSpace β] [Nonempty β] in
/-- Compression mutual information is affine under time-sharing `mixEncoder`. -/
theorem ibCompression_mixEncoder (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {a b : ℝ≥0} (hab : a + b = 1) {T₁ T₂ : MarkovEncoder.{u, v} α}
    (h₁ : IsFeasibleEncoder ρ T₁) (h₂ : IsFeasibleEncoder ρ T₂) :
    IsFeasibleEncoder ρ (mixEncoder hab T₁ T₂) ∧
      ibCompression ρ (mixEncoder hab T₁ T₂) =
        (a : ℝ) * ibCompression ρ T₁ + (b : ℝ) * ibCompression ρ T₂ := by
  have he := mutualInfoRV_mixEncoder_comp ρ hab T₁ T₂ measurable_fst
  have hce : ibCompressionE ρ (mixEncoder hab T₁ T₂) =
      (a : ℝ≥0∞) * ibCompressionE ρ T₁ + (b : ℝ≥0∞) * ibCompressionE ρ T₂ := by
    rw [ibCompressionE_def, ibCompressionE_def, ibCompressionE_def]
    exact he
  have hfin : IsFeasibleEncoder ρ (mixEncoder hab T₁ T₂) := by
    rw [isFeasibleEncoder_def, hce]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top h₁, ENNReal.mul_ne_top ENNReal.coe_ne_top h₂⟩
  refine ⟨hfin, ?_⟩
  rw [ibCompression, hce,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top h₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top h₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ibCompression, ibCompression]

omit [Nonempty α] in
/-- Relevance mutual information is affine under time-sharing `mixEncoder`. -/
theorem ibRelevance_mixEncoder (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {a b : ℝ≥0} (hab : a + b = 1) (hρ : mutualInfo ρ ≠ ⊤)
    (T₁ T₂ : MarkovEncoder.{u, v} α) :
    ibRelevance ρ (mixEncoder hab T₁ T₂) =
      (a : ℝ) * ibRelevance ρ T₁ + (b : ℝ) * ibRelevance ρ T₂ := by
  have he := mutualInfoRV_mixEncoder_comp ρ hab T₁ T₂ measurable_snd
  have hf1 : mutualInfoRV (ibT T₁) (ibY T₁) (ibJointMeasure ρ T₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hρ (mutualInfoRV_ibT_ibY_le_mutualInfo ρ T₁)
  have hf2 : mutualInfoRV (ibT T₂) (ibY T₂) (ibJointMeasure ρ T₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hρ (mutualInfoRV_ibT_ibY_le_mutualInfo ρ T₂)
  have hc1 : mutualInfoRV (fun ω : (α × β) × T₁.Rep ↦ ω.1.2) (ibT T₁) (ibJointMeasure ρ T₁) =
      mutualInfoRV (ibT T₁) (ibY T₁) (ibJointMeasure ρ T₁) :=
    mutualInfoRV_comm (measurable_ibY T₁).aemeasurable (measurable_ibT T₁).aemeasurable
  have hc2 : mutualInfoRV (fun ω : (α × β) × T₂.Rep ↦ ω.1.2) (ibT T₂) (ibJointMeasure ρ T₂) =
      mutualInfoRV (ibT T₂) (ibY T₂) (ibJointMeasure ρ T₂) :=
    mutualInfoRV_comm (measurable_ibY T₂).aemeasurable (measurable_ibT T₂).aemeasurable
  have hcM : mutualInfoRV (fun ω : (α × β) × (mixEncoder hab T₁ T₂).Rep ↦ ω.1.2)
      (ibT (mixEncoder hab T₁ T₂)) (ibJointMeasure ρ (mixEncoder hab T₁ T₂)) =
      mutualInfoRV (ibT (mixEncoder hab T₁ T₂)) (ibY (mixEncoder hab T₁ T₂))
        (ibJointMeasure ρ (mixEncoder hab T₁ T₂)) :=
    mutualInfoRV_comm (measurable_ibY _).aemeasurable (measurable_ibT _).aemeasurable
  rw [hcM, hc1, hc2] at he
  rw [ibRelevance_def, he,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hf1)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hf2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ibRelevance_def, ibRelevance_def]

private def ibFeasibleSet (ρ : Measure (α × β)) (r : ℝ) : Set ℝ :=
  {y : ℝ | ∃ T : MarkovEncoder.{u, v} α,
    IsFeasibleEncoder ρ T ∧ ibCompression ρ T ≤ r ∧ ibRelevance ρ T = y}

omit [Nonempty α] in
private lemma ibFeasibleSet_nonempty (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {r : ℝ} (hr : 0 ≤ r) : (ibFeasibleSet ρ r).Nonempty :=
  ⟨0, constEncoder (ULift Unit) ⟨()⟩, isFeasibleEncoder_constEncoder ρ _ _,
    by simpa using hr, ibRelevance_constEncoder ρ _ _⟩

omit [Nonempty α] in
private lemma ibFeasibleSet_bddAbove (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) (r : ℝ) : BddAbove (ibFeasibleSet ρ r) :=
  ⟨ibTargetInfo ρ, by rintro y ⟨T, _, _, rfl⟩; exact ibRelevance_le_ibTargetInfo hρ T⟩

omit [Nonempty α] in
/-- Basic bounds on `ibFunctional ρ r` for `r ≥ 0`: `0 ≤ F_{IB,max}(r) ≤ I(X; Y)`. -/
theorem ibFunctional_nonneg (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ibFunctional ρ r :=
  le_csSup (ibFeasibleSet_bddAbove ρ hρ r) ⟨constEncoder (ULift Unit) ⟨()⟩,
    isFeasibleEncoder_constEncoder ρ _ _, by simpa using hr, ibRelevance_constEncoder ρ _ _⟩

omit [Nonempty α] in
theorem ibFunctional_le_ibTargetInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    ibFunctional ρ r ≤ ibTargetInfo ρ := by
  refine csSup_le (ibFeasibleSet_nonempty ρ hr) ?_
  rintro y ⟨T, _, _, rfl⟩
  exact ibRelevance_le_ibTargetInfo hρ T

omit [Nonempty α] in
theorem ibFunctional_le_self (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {r : ℝ} (hr : 0 ≤ r) :
    ibFunctional ρ r ≤ r := by
  refine csSup_le (ibFeasibleSet_nonempty ρ hr) ?_
  rintro y ⟨T, hT, hcomp, rfl⟩
  exact (ibRelevance_le_ibCompression hT).trans hcomp

omit [Nonempty α] in
@[simp]
theorem ibFunctional_zero (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) :
    ibFunctional ρ 0 = 0 :=
  le_antisymm (by simpa using ibFunctional_le_self ρ le_rfl)
    (ibFunctional_nonneg ρ hρ le_rfl)

omit [Nonempty α] in
/-- Monotonicity of `ibFunctional` on `[0, ∞)`. -/
theorem monotoneOn_ibFunctional (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) :
    MonotoneOn (ibFunctional ρ) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  refine csSup_le (ibFeasibleSet_nonempty ρ hr₁) ?_
  rintro y ⟨T, hT, hcomp, rfl⟩
  exact le_csSup (ibFeasibleSet_bddAbove ρ hρ r₂) ⟨T, hT, hcomp.trans hr₁₂, rfl⟩

/-- **Concavity of the IB functional** $F_{\mathrm{IB},\max}$ on $[0, \infty)$ (Lemma 5 of
Gilad-Bachrach et al., 2003, cited in `arXiv:1911.11000v2` Section 1), proved via time-sharing
mixtures of Markov encoders. -/
theorem concaveOn_ibFunctional (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) :
    ConcaveOn ℝ (Ici 0) (ibFunctional ρ) := by
  refine ⟨convex_Ici 0, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab ⊢
    subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab ⊢
    subst hab; simp
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  have hpoint : ∀ T₁ T₂ : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T₁ → ibCompression ρ T₁ ≤ r₁ →
      IsFeasibleEncoder ρ T₂ → ibCompression ρ T₂ ≤ r₂ →
      a * ibRelevance ρ T₁ + b * ibRelevance ρ T₂ ≤ ibFunctional ρ (a * r₁ + b * r₂) := by
    intro T₁ T₂ hT₁ hc₁ hT₂ hc₂
    obtain ⟨hTmix, hcmix⟩ := ibCompression_mixEncoder ρ hab' hT₁ hT₂
    have hrmix := ibRelevance_mixEncoder ρ hab' hρ T₁ T₂
    have hcle : ibCompression ρ (mixEncoder hab' T₁ T₂) ≤ a * r₁ + b * r₂ := by
      rw [hcmix]; exact add_le_add (mul_le_mul_of_nonneg_left hc₁ ha)
        (mul_le_mul_of_nonneg_left hc₂ hb)
    have hrval : (a' : ℝ) * ibRelevance ρ T₁ + (b' : ℝ) * ibRelevance ρ T₂ =
        a * ibRelevance ρ T₁ + b * ibRelevance ρ T₂ := rfl
    rw [← hrval, ← hrmix]
    exact le_csSup (ibFeasibleSet_bddAbove ρ hρ _) ⟨mixEncoder hab' T₁ T₂, hTmix, hcle, rfl⟩
  have hstep1 : ∀ y₂ ∈ ibFeasibleSet ρ r₂,
      a * ibFunctional ρ r₁ + b * y₂ ≤ ibFunctional ρ (a * r₁ + b * r₂) := by
    rintro y₂ ⟨T₂, hT₂, hc₂, rfl⟩
    rw [mul_comm a]
    have hsup1 : ibFunctional ρ r₁ ≤
        (ibFunctional ρ (a * r₁ + b * r₂) - b * ibRelevance ρ T₂) / a := by
      refine csSup_le (ibFeasibleSet_nonempty ρ hr₁) ?_
      rintro y₁ ⟨T₁, hT₁, hc₁, rfl⟩
      rw [le_div_iff₀ ha_pos]
      linarith [hpoint T₁ T₂ hT₁ hc₁ hT₂ hc₂]
    rw [le_div_iff₀ ha_pos] at hsup1
    linarith
  rw [mul_comm b]
  have hsup2 : ibFunctional ρ r₂ ≤
      (ibFunctional ρ (a * r₁ + b * r₂) - a * ibFunctional ρ r₁) / b := by
    refine csSup_le (ibFeasibleSet_nonempty ρ hr₂) ?_
    intro y₂ hy₂
    rw [le_div_iff₀ hb_pos]
    linarith [hstep1 y₂ hy₂]
  rw [le_div_iff₀ hb_pos] at hsup2
  linarith

/-- **Convexity of the IB dual functional** $F_{\mathrm{IB},\min}$ on any convex set $S$ where
every $i \in S$ is achievable by a feasible Markov encoder. -/
theorem convexOn_ibDualFunctional_of_nonempty (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hρ : mutualInfo ρ ≠ ⊤) {S : Set ℝ} (hS : Convex ℝ S)
    (hne : ∀ i ∈ S, ∃ T : MarkovEncoder.{u, v} α, IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T) :
    ConvexOn ℝ S (ibDualFunctional ρ) := by
  let dualSet := fun i : ℝ ↦ {r : ℝ | ∃ T : MarkovEncoder.{u, v} α,
    IsFeasibleEncoder ρ T ∧ i ≤ ibRelevance ρ T ∧ ibCompression ρ T = r}
  have hdne : ∀ i ∈ S, (dualSet i).Nonempty := by
    intro i hi; obtain ⟨T, hT, hrel⟩ := hne i hi; exact ⟨ibCompression ρ T, T, hT, hrel, rfl⟩
  have hdbdd : ∀ i : ℝ, BddBelow (dualSet i) := fun _ ↦
    ⟨0, by rintro r ⟨T, _, _, rfl⟩; exact ibCompression_nonneg ρ T⟩
  refine ⟨hS, fun i₁ hi₁ i₂ hi₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab ⊢
    subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab ⊢
    subst hab; simp
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  have hpoint : ∀ T₁ T₂ : MarkovEncoder.{u, v} α,
      IsFeasibleEncoder ρ T₁ → i₁ ≤ ibRelevance ρ T₁ →
      IsFeasibleEncoder ρ T₂ → i₂ ≤ ibRelevance ρ T₂ →
      ibDualFunctional ρ (a * i₁ + b * i₂) ≤
        a * ibCompression ρ T₁ + b * ibCompression ρ T₂ := by
    intro T₁ T₂ hT₁ hr₁ hT₂ hr₂
    obtain ⟨hTmix, hcmix⟩ := ibCompression_mixEncoder ρ hab' hT₁ hT₂
    have hrmix := ibRelevance_mixEncoder ρ hab' hρ T₁ T₂
    have hrle : a * i₁ + b * i₂ ≤ ibRelevance ρ (mixEncoder hab' T₁ T₂) := by
      rw [hrmix]; exact add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
        (mul_le_mul_of_nonneg_left hr₂ hb)
    have hcval : (a' : ℝ) * ibCompression ρ T₁ + (b' : ℝ) * ibCompression ρ T₂ =
        a * ibCompression ρ T₁ + b * ibCompression ρ T₂ := rfl
    rw [← hcval, ← hcmix]
    exact csInf_le (hdbdd _) ⟨mixEncoder hab' T₁ T₂, hTmix, hrle, rfl⟩
  have hstep1 : ∀ r₂ ∈ dualSet i₂,
      ibDualFunctional ρ (a * i₁ + b * i₂) ≤ a * ibDualFunctional ρ i₁ + b * r₂ := by
    rintro r₂ ⟨T₂, hT₂, hr₂, rfl⟩
    have hinf1 : (ibDualFunctional ρ (a * i₁ + b * i₂) - b * ibCompression ρ T₂) / a ≤
        ibDualFunctional ρ i₁ := by
      refine le_csInf (hdne i₁ hi₁) ?_
      rintro r₁ ⟨T₁, hT₁, hr₁, rfl⟩
      rw [div_le_iff₀ ha_pos]
      linarith [hpoint T₁ T₂ hT₁ hr₁ hT₂ hr₂]
    rw [div_le_iff₀ ha_pos] at hinf1
    linarith
  have hinf2 : (ibDualFunctional ρ (a * i₁ + b * i₂) - a * ibDualFunctional ρ i₁) / b ≤
      ibDualFunctional ρ i₂ := by
    refine le_csInf (hdne i₂ hi₂) ?_
    intro r₂ hr₂
    rw [div_le_iff₀ hb_pos]
    linarith [hstep1 r₂ hr₂]
  rw [div_le_iff₀ hb_pos] at hinf2
  linarith

end TimeSharing

/-! ### Non-degeneracy witness for the IB framework -/

section NonDegenerateWitness

/-- **Intended-domain non-degeneracy witness**: on `Bool × Bool` with the perfectly correlated
uniform joint law `diagonalBoolMeasure`, $I(X; Y) = \log 2 > 0$, the identity encoder achieves
$F_{\mathrm{IB},\max}(\log 2) = \log 2$, and the constant encoder achieves
$F_{\mathrm{IB},\max}(0) = 0$. -/
theorem binaryChannelPairLaw_nondegenerate :
    IsProbabilityMeasure diagonalBoolMeasure ∧
      0 < ibTargetInfo diagonalBoolMeasure ∧
      ibTargetInfo diagonalBoolMeasure = Real.log 2 ∧
      ibFunctional diagonalBoolMeasure 0 = 0 ∧
      ibFunctional diagonalBoolMeasure (Real.log 2) = Real.log 2 := by
  have hprob : IsProbabilityMeasure diagonalBoolMeasure := inferInstance
  have hmi : mutualInfo diagonalBoolMeasure = ENNReal.ofReal (Real.log 2) :=
    mutualInfo_diagonalBoolMeasure
  have hfin : mutualInfo diagonalBoolMeasure ≠ ⊤ := by rw [hmi]; exact ENNReal.ofReal_ne_top
  have hti : ibTargetInfo diagonalBoolMeasure = Real.log 2 := by
    rw [ibTargetInfo_def, hmi, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hpos : 0 < ibTargetInfo diagonalBoolMeasure := by
    rw [hti]; exact Real.log_pos (by norm_num)
  have hf0 : ibFunctional diagonalBoolMeasure 0 = 0 := ibFunctional_zero diagonalBoolMeasure hfin
  have hcomp_id : ibCompressionE diagonalBoolMeasure (idEncoder.{0, 0}) =
      ENNReal.ofReal (Real.log 2) := by
    rw [ibCompressionE_def, mutualInfoRV_def, map_ibX_ibT_eq_compProd]
    have hmap : diagonalBoolMeasure.fst ⊗ₘ (idEncoder.{0, 0}).kernel =
        diagonalBoolMeasure.map (Prod.map (id : Bool → Bool) ULift.up.{0, 0}) := by
      let κup : Kernel Bool (ULift.{0, 0} Bool) :=
        Kernel.deterministic ULift.up (measurable_up (α := Bool))
      have : IsMarkovKernel κup := inferInstance
      rw [fst_diagonalBoolMeasure, diagonalBoolMeasure_def,
        Measure.map_map (measurable_id.prodMap measurable_up) (by fun_prop)]
      change uniformBoolMeasure ⊗ₘ κup =
        uniformBoolMeasure.map (fun b : Bool ↦ (b, ULift.up.{0, 0} b))
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.compProd_apply (hA.prod hB),
        Measure.map_apply (by fun_prop) (hA.prod hB),
        ← lintegral_indicator_one
          ((by fun_prop : Measurable fun b : Bool ↦ (b, ULift.up.{0, 0} b)) (hA.prod hB))]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A <;> by_cases hux : ULift.up.{0, 0} x ∈ B <;>
        simp [κup, Kernel.deterministic_apply, hx, hux]
    rw [hmap]
    refine le_antisymm ?_ ?_
    · rw [← hmi]
      exact mutualInfo_map_prodMap_le diagonalBoolMeasure measurable_id measurable_up
    · have hback : diagonalBoolMeasure =
          (diagonalBoolMeasure.map
            (Prod.map (id : Bool → Bool) (ULift.up.{0, 0} : Bool → ULift.{0, 0} Bool))).map
            (Prod.map (id : Bool → Bool) (ULift.down.{0, 0} : ULift.{0, 0} Bool → Bool)) := by
        rw [Measure.map_map (measurable_id.prodMap measurable_down)
          (measurable_id.prodMap measurable_up)]
        have hid : Prod.map (id : Bool → Bool) (ULift.down.{0, 0} : ULift.{0, 0} Bool → Bool) ∘
            Prod.map (id : Bool → Bool) (ULift.up.{0, 0} : Bool → ULift.{0, 0} Bool) = id := by
          ext ⟨x, y⟩ <;> rfl
        rw [hid]
        exact Measure.map_id.symm
      rw [← hmi]
      conv_lhs => rw [hback]
      exact mutualInfo_map_prodMap_le _ measurable_id measurable_down
  have hfeas_id : IsFeasibleEncoder diagonalBoolMeasure (idEncoder.{0, 0}) := by
    rw [isFeasibleEncoder_def, hcomp_id]; exact ENNReal.ofReal_ne_top
  have hcid : ibCompression diagonalBoolMeasure (idEncoder.{0, 0}) = Real.log 2 := by
    rw [ibCompression, hcomp_id, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hrid : ibRelevance diagonalBoolMeasure (idEncoder.{0, 0}) = Real.log 2 := by
    rw [ibRelevance_idEncoder, hti]
  have hfl2 : ibFunctional diagonalBoolMeasure (Real.log 2) = Real.log 2 := by
    refine le_antisymm ?_ ?_
    · have hle := ibFunctional_le_ibTargetInfo diagonalBoolMeasure hfin
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      rwa [hti] at hle
    · exact le_csSup (ibFeasibleSet_bddAbove diagonalBoolMeasure hfin _)
        ⟨idEncoder.{0, 0}, hfeas_id, hcid.le, hrid⟩
  exact ⟨hprob, hpos, hti, hf0, hfl2⟩

end NonDegenerateWitness

end Papers.arxiv_1911_11000

end
