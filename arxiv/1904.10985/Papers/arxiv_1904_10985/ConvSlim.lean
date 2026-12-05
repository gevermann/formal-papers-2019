module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_10985.LOCC
public import Papers.arxiv_1904_10985.Instrument
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_1904_10985.POVMExtremal
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.Pi
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Normed

/-!
# Convex decomposition into slim LOCC protocols (Theorem 4)

This module formalizes **Theorem 4 (`thm:conv-slim`)** of Leung, Winter, and Yu
(`arXiv:1904.10985`), Section 3.2:

- **General terminating fine-grained LOCC protocols** (`thm_conv_slim`,
  `thm_conv_slim_successProb`, `thm_conv_slim_instrument`): given any terminating fine-grained
  LOCC protocol `P`, independently decomposing each local POVM into sparse (`≤ d_loc^2`)
  proportional POVMs (`exists_countable_proportional_sparse_povm_decomp`) and forming the
  infinite product probability space `(Ω, μ)` (`Measure.infinitePi`) produces a family of slim
  protocols `Q ω = P.scaleKraus (c ω) (hc0 ω) (hcomp ω)` satisfying all five conditions of
  Theorem 4:
  1. `μ`-almost every `Q ω` terminates (hence defines a bona fide quantum instrument);
  2. every `Q ω` has the same tree structure as `P`;
  3. every edge CP map `(Q ω).edgeCP v k = c ω v k • P.edgeCP v k` (`0 ≤ c ω v k`);
  4. edge CP maps, cumulative CP maps, implemented instruments, and discrimination success
     probabilities average under `μ` to those of `P`;
  5. every `Q ω` is slim (`≤ d_loc^2` nonzero outgoing edge CP maps per measurement).
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal NNReal Topology
open Matrix Finset MeasureTheory

section ConvSlim

/-! ### 1. Ancestor-path decomposition of `pathScale` and `ENNReal` sum helpers -/

/-- Strict proper suffixes (ancestor vertices) of a tree node `v : List ℕ`. -/
private def ancestors : List ℕ → Finset (List ℕ)
  | [] => ∅
  | _ :: u => insert u (ancestors u)

private theorem length_lt_of_mem_ancestors {v w : List ℕ} (hw : w ∈ ancestors v) :
    w.length < v.length := by
  induction v with
  | nil => simp [ancestors] at hw
  | cons a u ih =>
    simp only [ancestors, Finset.mem_insert] at hw
    rcases hw with rfl | h
    · exact Nat.lt_succ_self _
    · exact (ih h).trans (Nat.lt_succ_self _)

private theorem not_mem_ancestors_self (u : List ℕ) : u ∉ ancestors u := fun h =>
  lt_irrefl _ (length_lt_of_mem_ancestors h)

/-- The outgoing edge index taken at ancestor `w` along the path from the root to `v`. -/
private def edgeAt : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | k :: u, w => if w = u then k else edgeAt u w

private theorem pathScale_eq_prod (c : List ℕ → ℕ → ℝ) (v : List ℕ) :
    FineGrainedLOCC.pathScale c v = ∏ w ∈ ancestors v, c w (edgeAt v w) := by
  induction v with
  | nil => rw [FineGrainedLOCC.pathScale_nil]; simp [ancestors]
  | cons k u ih =>
    rw [FineGrainedLOCC.pathScale_cons, ancestors,
      Finset.prod_insert (not_mem_ancestors_self u), ih]
    congr 1
    · simp [edgeAt]
    · refine Finset.prod_congr rfl fun w hw => ?_
      have hne : w ≠ u := fun h => not_mem_ancestors_self u (h ▸ hw)
      simp [edgeAt, hne]

private theorem edgeAt_cons_self (k : ℕ) (u : List ℕ) : edgeAt (k :: u) u = k := by
  simp [edgeAt]

private theorem edgeAt_cons_ne (k : ℕ) {u w : List ℕ} (hne : w ≠ u) :
    edgeAt (k :: u) w = edgeAt u w := by
  simp [edgeAt, hne]

private theorem kraus_ne_zero_of_cumKraus_ne_zero {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) {v : List ℕ} (hv : P.cumKraus v ≠ 0) :
    ∀ w ∈ ancestors v, P.kraus w (edgeAt v w) ≠ 0 := by
  induction v with
  | nil => intro w hw; simp [ancestors] at hw
  | cons k u ih =>
    intro w hw
    rw [FineGrainedLOCC.cumKraus_cons] at hv
    have hk_ne : P.kraus u k ≠ 0 := fun h0 =>
      hv (by rw [h0, localOp_zero, Matrix.zero_mul])
    have hu_ne : P.cumKraus u ≠ 0 := fun h0 =>
      hv (by rw [h0, Matrix.mul_zero])
    simp only [ancestors, Finset.mem_insert] at hw
    rcases hw with rfl | h
    · generalize hm : edgeAt (k :: w) w = m
      rw [edgeAt_cons_self] at hm
      subst hm
      exact hk_ne
    · have hne : w ≠ u := fun heq => not_mem_ancestors_self u (heq ▸ h)
      generalize hm : edgeAt (k :: u) w = m
      rw [edgeAt_cons_ne k hne] at hm
      subst hm
      exact ih hu_ne w h

private theorem hasSum_ennreal_ofReal {ι : Type*} {f : ι → ℝ} {a : ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : HasSum f a) :
    HasSum (fun i => ENNReal.ofReal (f i)) (ENNReal.ofReal a) := by
  have ha0 : 0 ≤ a := hf.nonneg hf0
  have hnn : HasSum (fun i => Real.toNNReal (f i)) (Real.toNNReal a) := by
    rw [← NNReal.hasSum_coe]
    simpa only [Real.coe_toNNReal _ (hf0 _), Real.coe_toNNReal _ ha0] using hf
  exact ENNReal.hasSum_coe.mpr hnn

private theorem measurable_ennreal_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑' i, f i x) := by
  have heq : (fun x => ∑' i, f i x) = fun x => ⨆ s : Finset ι, ∑ i ∈ s, f i x :=
    funext fun x => tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => hf i

private theorem integrable_tsum_of_summable_integral_norm {α ι E : Type*}
    [MeasurableSpace α] {μ : Measure α} [Countable ι]
    [NormedAddCommGroup E] [CompleteSpace E]
    {F : ι → α → E} (hF : ∀ i, Integrable (F i) μ)
    (hnorm : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ := by
  classical
  have hlint_i : ∀ i, ∫⁻ x, ‖F i x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖F i x‖ ∂μ) := fun i =>
    (ofReal_integral_norm_eq_lintegral_eNorm (hF i)).symm
  have htsum_enorm_lt : ∫⁻ x, (∑' i, ‖F i x‖ₑ) ∂μ < ⊤ := by
    rw [lintegral_tsum fun i => (hF i).1.eNorm]
    simp_rw [hlint_i]
    have hnn : ∀ i, 0 ≤ ∫ x, ‖F i x‖ ∂μ := fun i => integral_nonneg fun _ => norm_nonneg _
    rw [(hasSum_ennreal_ofReal hnn hnorm.hasSum).tsum_eq]
    exact ENNReal.ofReal_lt_top
  have htsum_ae : AEMeasurable (fun x => ∑' i, ‖F i x‖ₑ) μ := by
    have heq : (fun x => ∑' i, ‖F i x‖ₑ) = fun x => ⨆ s : Finset ι, ∑ i ∈ s, ‖F i x‖ₑ :=
      funext fun x => tsum_eq_iSup_sum
    rw [heq]
    exact AEMeasurable.iSup fun s => Finset.aemeasurable_fun_sum s fun i _ => (hF i).1.eNorm
  have hae_fin : ∀ᵐ x ∂μ, (∑' i, ‖F i x‖ₑ) < ⊤ := ae_lt_top' htsum_ae htsum_enorm_lt.ne
  have hae_sum : ∀ᵐ x ∂μ, Summable fun i => ‖F i x‖ := by
    filter_upwards [hae_fin] with x hx
    have hnn : ∀ i, 0 ≤ ‖F i x‖ := fun i => norm_nonneg _
    have hlt : ∑' i, ENNReal.ofReal ‖F i x‖ < ⊤ := by
      simpa only [ofReal_norm] using hx
    have hnn_sum : Summable fun i => Real.toNNReal ‖F i x‖ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hlt.ne
    simpa only [Real.coe_toNNReal _ (hnn _)] using NNReal.summable_coe.mpr hnn_sum
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat ι
  let s : ℕ → Finset ι := fun N =>
    (Finset.range N).preimage e (fun _ _ _ _ h => he_inj h)
  have hs_exhaust : ∀ i : ι, ∃ N : ℕ, i ∈ s N := fun i =>
    ⟨e i + 1, Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩
  have hs_mono : Monotone s := fun m n hmn i hi =>
    Finset.mem_preimage.mpr (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_preimage.mp hi)) hmn))
  have haesm : AEStronglyMeasurable (fun x => ∑' i, F i x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N => Finset.aestronglyMeasurable_sum (s N) fun i _ => (hF i).1) ?_
    filter_upwards [hae_sum] with x hx
    have hsumF : Summable fun i => F i x := Summable.of_norm hx
    have hsub : Filter.Tendsto s Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro t
      have hmax : ∃ N : ℕ, ∀ i ∈ t, i ∈ s N := by
        refine Finset.induction_on t ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_
        intro a t' _ ⟨N, hN⟩
        obtain ⟨Na, hNa⟩ := hs_exhaust a
        refine ⟨max N Na, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | ht'
        · exact hs_mono (le_max_right N Na) hNa
        · exact hs_mono (le_max_left N Na) (hN i ht')
      obtain ⟨N, hN⟩ := hmax
      exact ⟨N, fun M hM i hi => hs_mono hM (hN i hi)⟩
    exact (hsumF.hasSum.comp hsub).congr fun N => (Finset.sum_apply x (s N) F).symm
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) htsum_enorm_lt
  filter_upwards [hae_sum] with x hx
  have hle : ‖∑' i, F i x‖ ≤ ∑' i, ‖F i x‖ := norm_tsum_le_tsum_norm hx
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖∑' i, F i x‖
      ≤ ENNReal.ofReal (∑' i, ‖F i x‖) := ENNReal.ofReal_le_ofReal hle
    _ = ∑' i, ENNReal.ofReal ‖F i x‖ :=
        (hasSum_ennreal_ofReal (fun i => norm_nonneg _) hx.hasSum).tsum_eq.symm
    _ = ∑' i, ‖F i x‖ₑ := tsum_congr fun i => ofReal_norm _

/-! ### 2. Discrete probability measures on `ℕ` -/

private noncomputable def discreteProbMeasure (lam : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun i : ℕ => ENNReal.ofReal (lam i) • Measure.dirac i

private theorem isProbabilityMeasure_discreteProbMeasure {lam : ℕ → ℝ}
    (h0 : ∀ i, 0 ≤ lam i) (h1 : HasSum lam 1) :
    IsProbabilityMeasure (discreteProbMeasure lam) := by
  constructor
  rw [discreteProbMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [(hasSum_ennreal_ofReal h0 h1).tsum_eq, ENNReal.ofReal_one]

private theorem lintegral_discreteProbMeasure {lam : ℕ → ℝ} (f : ℕ → ℝ≥0∞) :
    ∫⁻ i, f i ∂(discreteProbMeasure lam) = ∑' i : ℕ, ENNReal.ofReal (lam i) * f i := by
  rw [discreteProbMeasure, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable f), smul_eq_mul]

private theorem lintegral_ofReal_discreteProbMeasure {lam f : ℕ → ℝ} {L : ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hf0 : ∀ i, 0 ≤ f i)
    (hsum : HasSum (fun i => lam i * f i) L) :
    ∫⁻ i, ENNReal.ofReal (f i) ∂(discreteProbMeasure lam) = ENNReal.ofReal L := by
  rw [lintegral_discreteProbMeasure]
  have hprod0 : ∀ i, 0 ≤ lam i * f i := fun i => mul_nonneg (hlam0 i) (hf0 i)
  have hterm : ∀ i, ENNReal.ofReal (lam i) * ENNReal.ofReal (f i) =
      ENNReal.ofReal (lam i * f i) := fun i => (ENNReal.ofReal_mul (hlam0 i)).symm
  simp_rw [hterm]
  exact (hasSum_ennreal_ofReal hprod0 hsum).tsum_eq

/-! ### 3. Theorem 4 (`thm:conv-slim`): general terminating fine-grained LOCC protocol -/

/-- Internal product-space data built from vertexwise sparse POVM decompositions of `P`. -/
private structure ConvSlimData {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) where
  lam : List ℕ → ℕ → ℝ
  supp : List ℕ → ℕ → Finset ℕ
  coeff : List ℕ → ℕ → ℕ → ℝ
  hlam0 : ∀ v i, 0 ≤ lam v i
  hlam1 : ∀ v, HasSum (lam v) 1
  hcard : ∀ v i, P.isLeaf v = false → (supp v i).card ≤ (P.dims v (P.party v)) ^ 2
  hc0 : ∀ v i k, 0 ≤ coeff v i k
  hc_out : ∀ v i k, P.isLeaf v = false → k ∉ supp v i → coeff v i k = 0
  hcomp : ∀ v, P.isLeaf v = false → ∀ i,
    HasSum (fun k => coeff v i k • ((P.kraus v k)ᴴ * P.kraus v k)) 1
  havg : ∀ v k, P.kraus v k ≠ 0 → HasSum (fun i => lam v i * coeff v i k) 1

private noncomputable def buildConvSlimData {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) : ConvSlimData P := by
  classical
  have hnode : ∀ v : List ℕ,
      ∃ (lam : ℕ → ℝ) (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ),
        (∀ i, 0 ≤ lam i) ∧
        HasSum lam 1 ∧
        (P.isLeaf v = false → ∀ i, (S i).card ≤ (P.dims v (P.party v)) ^ 2) ∧
        (∀ i k, 0 ≤ c i k) ∧
        (P.isLeaf v = false → ∀ i k, k ∉ S i → c i k = 0) ∧
        (P.isLeaf v = false → ∀ i,
          HasSum (fun k => c i k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) ∧
        (∀ k, P.kraus v k ≠ 0 → HasSum (fun i => lam i * c i k) 1) := fun v => by
    by_cases hv : P.isLeaf v = false
    · obtain ⟨lam, S, c, hlam0, hlam1, hScard, hc0, hc_out, _, hcsum, havg, _⟩ :=
        exists_countable_proportional_sparse_povm_decomp
          (E := fun k => (P.kraus v k)ᴴ * P.kraus v k)
          (fun k => posSemidef_conjTranspose_mul_self _) (P.completeness v hv)
      refine ⟨lam, S, c, hlam0, hlam1, fun _ i => by simpa [Fintype.card_fin] using hScard i,
        hc0, fun _ => hc_out, fun _ => hcsum, fun k hk => havg k fun hE0 =>
          hk (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hE0, Matrix.trace_zero]))⟩
    · refine ⟨fun i => if i = 0 then 1 else 0, fun _ => ∅, fun _ _ => 1,
        fun i => by dsimp only; split_ifs <;> norm_num,
        by simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ),
        fun h => absurd h hv, fun _ _ => zero_le_one,
        fun h => absurd h hv, fun h => absurd h hv,
        fun _ _ => by simpa [mul_one] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)⟩
  choose lam supp coeff hlam0 hlam1 hcard hc0 hc_out hcomp havg using hnode
  exact
    { lam := lam
      supp := supp
      coeff := coeff
      hlam0 := hlam0
      hlam1 := hlam1
      hcard := fun v i hv => hcard v hv i
      hc0 := hc0
      hc_out := fun v i k hv => hc_out v hv i k
      hcomp := fun v hv => hcomp v hv
      havg := havg }

private noncomputable def convSlimMeasure {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) : Measure (List ℕ → ℕ) :=
  Measure.infinitePi fun v => discreteProbMeasure (D.lam v)

private theorem isProbabilityMeasure_convSlimMeasure {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) :
    IsProbabilityMeasure (convSlimMeasure D) := by
  have : ∀ v, IsProbabilityMeasure (discreteProbMeasure (D.lam v)) :=
    fun v => isProbabilityMeasure_discreteProbMeasure (D.hlam0 v) (D.hlam1 v)
  change IsProbabilityMeasure (Measure.infinitePi fun v => discreteProbMeasure (D.lam v))
  infer_instance

private noncomputable abbrev convSlimProtocol {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) (ω : List ℕ → ℕ) :
    FineGrainedLOCC m d₀ O :=
  P.scaleKraus (fun v k => D.coeff v (ω v) k)
    (fun v k => D.hc0 v (ω v) k)
    (fun v hv => D.hcomp v hv (ω v))

private theorem convSlimProtocol_isSlim {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) (ω : List ℕ → ℕ) :
    (convSlimProtocol D ω).IsSlim := by
  rw [FineGrainedLOCC.isSlim_iff, FineGrainedLOCC.hasWidthAtMost_iff]
  intro v _ hnl
  have hsub : {k : ℕ | (convSlimProtocol D ω).kraus v k ≠ 0} ⊆ (D.supp v (ω v) : Set ℕ) := by
    intro k hk
    simp only [Set.mem_ofPred_eq, ne_eq, Finset.mem_coe] at hk ⊢
    by_contra hnot
    apply hk
    change Real.sqrt (D.coeff v (ω v) k) • P.kraus v k = 0
    rw [D.hc_out v (ω v) k hnl hnot, Real.sqrt_zero, zero_smul]
  refine ⟨(D.supp v (ω v)).finite_toSet.subset hsub, ?_⟩
  calc {k : ℕ | (convSlimProtocol D ω).kraus v k ≠ 0}.ncard
      ≤ (D.supp v (ω v) : Set ℕ).ncard := Set.ncard_le_ncard hsub (D.supp v (ω v)).finite_toSet
    _ = (D.supp v (ω v)).card := Set.ncard_coe_finset _
    _ ≤ (P.dims v (P.party v)) ^ 2 := D.hcard v (ω v) hnl

private theorem measurable_pathScale_convSlim {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) (v : List ℕ) :
    Measurable (fun ω : List ℕ → ℕ =>
      FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v) := by
  have heq : (fun ω : List ℕ → ℕ =>
      FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v) =
      fun ω => ∏ w ∈ ancestors v, D.coeff w (ω w) (edgeAt v w) :=
    funext fun ω => pathScale_eq_prod (fun u k => D.coeff u (ω u) k) v
  rw [heq]
  exact Finset.measurable_prod _ fun w _ =>
    (measurable_of_countable (fun i => D.coeff w i (edgeAt v w))).comp (measurable_pi_apply w)

private theorem lintegral_pathScale_convSlim {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) {v : List ℕ} (hv : P.cumKraus v ≠ 0) :
    ∫⁻ ω, ENNReal.ofReal (FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v)
      ∂(convSlimMeasure D) = 1 := by
  have : ∀ w, IsProbabilityMeasure (discreteProbMeasure (D.lam w)) :=
    fun w => isProbabilityMeasure_discreteProbMeasure (D.hlam0 w) (D.hlam1 w)
  let s := ancestors v
  let r : (List ℕ → ℕ) → (s → ℕ) := s.restrict
  have hr : Measurable r := measurable_pi_iff.mpr fun w => measurable_pi_apply w.1
  let g : (s → ℕ) → ℝ≥0∞ := fun x =>
    ∏ w : s, ENNReal.ofReal (D.coeff w.1 (x w) (edgeAt v w.1))
  have hg : Measurable g := Finset.measurable_prod _ fun w _ =>
    (measurable_of_countable (fun i => ENNReal.ofReal (D.coeff w.1 i (edgeAt v w.1)))).comp
      (measurable_pi_apply w)
  have hcomp : (fun ω =>
      ENNReal.ofReal (FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v)) =
      fun ω => g (r ω) := by
    funext ω
    rw [pathScale_eq_prod, ENNReal.ofReal_prod_of_nonneg fun w _ => D.hc0 w (ω w) (edgeAt v w)]
    exact (Finset.prod_attach s fun w => ENNReal.ofReal (D.coeff w (ω w) (edgeAt v w))).symm
  rw [hcomp, ← lintegral_map hg hr]
  have hmap : (convSlimMeasure D).map r = Measure.pi fun w : s => discreteProbMeasure (D.lam w.1) :=
    Measure.infinitePi_map_restrict (μ := fun w => discreteProbMeasure (D.lam w)) (I := s)
  rw [hmap]
  rw [TauCeti.lintegral_fintype_prod_eq_prod (μ := fun w : s => discreteProbMeasure (D.lam w.1))
    (f := fun w i => ENNReal.ofReal (D.coeff w.1 i (edgeAt v w.1)))
    (fun w => measurable_of_countable _)]
  refine Finset.prod_eq_one fun w _ => ?_
  have hk_ne : P.kraus w.1 (edgeAt v w.1) ≠ 0 := kraus_ne_zero_of_cumKraus_ne_zero P hv w.1 w.2
  rw [lintegral_ofReal_discreteProbMeasure (D.hlam0 w.1) (fun i => D.hc0 w.1 i (edgeAt v w.1))
    (D.havg w.1 (edgeAt v w.1) hk_ne), ENNReal.ofReal_one]

private theorem integrable_and_integral_pathScale_convSlim {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) {v : List ℕ} (hv : P.cumKraus v ≠ 0) :
    Integrable (fun ω => FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v)
        (convSlimMeasure D) ∧
      ∫ ω, FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v
        ∂(convSlimMeasure D) = 1 := by
  have hmeas := measurable_pathScale_convSlim D v
  have hnn : ∀ ω : List ℕ → ℕ, 0 ≤ FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v :=
    fun ω => FineGrainedLOCC.pathScale_nonneg (fun u k => D.hc0 u (ω u) k) v
  have hlint := lintegral_pathScale_convSlim D hv
  have hint : Integrable (fun ω => FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v)
      (convSlimMeasure D) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω : List ℕ → ℕ =>
        ‖FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v‖ₑ) =
        fun ω => ENNReal.ofReal (FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v) := by
      funext ω
      rw [Real.eNorm_eq_ofReal (hnn ω)]
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun ω : List ℕ → ℕ => FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v)
      (Filter.Eventually.of_forall hnn) hmeas.aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

private theorem integrable_and_integral_coeff_convSlim {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) {v : List ℕ} {k : ℕ}
    (hk : P.kraus v k ≠ 0) :
    Integrable (fun ω => D.coeff v (ω v) k) (convSlimMeasure D) ∧
      ∫ ω, D.coeff v (ω v) k ∂(convSlimMeasure D) = 1 := by
  have : ∀ w, IsProbabilityMeasure (discreteProbMeasure (D.lam w)) :=
    fun w => isProbabilityMeasure_discreteProbMeasure (D.hlam0 w) (D.hlam1 w)
  have hmeas : Measurable (fun ω : List ℕ → ℕ => D.coeff v (ω v) k) :=
    (measurable_of_countable (fun i => D.coeff v i k)).comp (measurable_pi_apply v)
  have hlint : ∫⁻ ω, ENNReal.ofReal (D.coeff v (ω v) k) ∂(convSlimMeasure D) = 1 := by
    rw [← lintegral_map (measurable_of_countable (fun i => ENNReal.ofReal (D.coeff v i k)))
      (measurable_pi_apply v)]
    have hmap : (convSlimMeasure D).map (fun ω : List ℕ → ℕ => ω v) =
        discreteProbMeasure (D.lam v) :=
      Measure.infinitePi_map_eval (μ := fun w => discreteProbMeasure (D.lam w)) v
    rw [hmap, lintegral_ofReal_discreteProbMeasure (D.hlam0 v) (fun i => D.hc0 v i k)
      (D.havg v k hk), ENNReal.ofReal_one]
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω : List ℕ → ℕ => ‖D.coeff v (ω v) k‖ₑ) =
        fun ω => ENNReal.ofReal (D.coeff v (ω v) k) :=
      funext fun ω => Real.eNorm_eq_ofReal (D.hc0 v (ω v) k)
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω : List ℕ → ℕ => D.coeff v (ω v) k)
      (Filter.Eventually.of_forall fun ω => D.hc0 v (ω v) k) hmeas.aestronglyMeasurable,
      hlint, ENNReal.toReal_one]

private theorem ae_terminates_convSlim {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    {P : FineGrainedLOCC m d₀ O} (D : ConvSlimData P) (hterm : P.Terminates) :
    ∀ᵐ ω ∂(convSlimMeasure D), (convSlimProtocol D ω).Terminates := by
  have : IsProbabilityMeasure (convSlimMeasure D) := isProbabilityMeasure_convSlimMeasure D
  let C : ℝ≥0∞ := ENNReal.ofReal (Fintype.card (MultiIdx d₀) : ℝ)
  let f : {v : List ℕ // P.IsLeafNode v} → (List ℕ → ℕ) → ℝ≥0∞ := fun v ω =>
    ENNReal.ofReal ((((convSlimProtocol D ω).cumKraus v.1)ᴴ *
      (convSlimProtocol D ω).cumKraus v.1).trace.re)
  have hf_eq : ∀ v ω, f v ω =
      ENNReal.ofReal (FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v.1) *
        ENNReal.ofReal (((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re) := fun v ω => by
    dsimp only [f, convSlimProtocol]
    rw [FineGrainedLOCC.scaleKraus_cumKraus_gram, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      ENNReal.ofReal_mul (FineGrainedLOCC.pathScale_nonneg (fun u k => D.hc0 u (ω u) k) v.1)]
  have hf_meas : ∀ v, Measurable (f v) := fun v => by
    have : f v = fun ω =>
        ENNReal.ofReal (FineGrainedLOCC.pathScale (fun u k => D.coeff u (ω u) k) v.1) *
          ENNReal.ofReal (((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re) := funext (hf_eq v)
    rw [this]
    exact (ENNReal.measurable_ofReal.comp (measurable_pathScale_convSlim D v.1)).mul_const _
  let T : (List ℕ → ℕ) → ℝ≥0∞ := fun ω => ∑' v : {v : List ℕ // P.IsLeafNode v}, f v ω
  have hT_meas : Measurable T := measurable_ennreal_tsum hf_meas
  have hleaf_iff : ∀ ω v, (convSlimProtocol D ω).IsLeafNode v ↔ P.IsLeafNode v := fun ω v => by
    have hact : (convSlimProtocol D ω).IsActive v ↔ P.IsActive v := by
      induction v with
      | nil => exact Iff.rfl
      | cons k u ih => exact and_congr ih Iff.rfl
    exact and_congr hact Iff.rfl
  have hT_eq_real : ∀ ω, T ω =
      ENNReal.ofReal (∑' v : {v : List ℕ // (convSlimProtocol D ω).IsLeafNode v},
        (((convSlimProtocol D ω).cumKraus v.1)ᴴ * (convSlimProtocol D ω).cumKraus v.1).trace.re) :=
    fun ω => by
      let e : {v : List ℕ // (convSlimProtocol D ω).IsLeafNode v} ≃
          {v : List ℕ // P.IsLeafNode v} :=
        Equiv.subtypeEquivRight (hleaf_iff ω)
      let trL : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℝ] ℝ :=
        { toFun := fun M => M.trace.re
          map_add' := fun X Y => by simp [Matrix.trace_add]
          map_smul' := fun c X => by simp [Matrix.trace_smul] }
      have hsum := ((convSlimProtocol D ω).summable_leaf_cumKraus_gram.map trL
        trL.continuous_of_finiteDimensional).congr fun _ => rfl
      have hnn : ∀ v : {v : List ℕ // (convSlimProtocol D ω).IsLeafNode v},
          0 ≤ (((convSlimProtocol D ω).cumKraus v.1)ᴴ *
            (convSlimProtocol D ω).cumKraus v.1).trace.re := fun v =>
        (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
      dsimp only [T]
      rw [← e.tsum_eq]
      exact (hasSum_ennreal_ofReal hnn hsum.hasSum).tsum_eq
  have hT_le_C : ∀ ω, T ω ≤ C := fun ω => by
    rw [hT_eq_real ω]
    apply ENNReal.ofReal_le_ofReal
    let trL : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M.trace.re
        map_add' := fun X Y => by simp [Matrix.trace_add]
        map_smul' := fun c X => by simp [Matrix.trace_smul] }
    have hsum := (convSlimProtocol D ω).summable_leaf_cumKraus_gram.hasSum.map trL
      trL.continuous_of_finiteDimensional
    have htsum_tr : (∑' v : {v : List ℕ // (convSlimProtocol D ω).IsLeafNode v},
        (((convSlimProtocol D ω).cumKraus v.1)ᴴ * (convSlimProtocol D ω).cumKraus v.1).trace.re) =
        (∑' v : {v : List ℕ // (convSlimProtocol D ω).IsLeafNode v},
          ((convSlimProtocol D ω).cumKraus v.1)ᴴ * (convSlimProtocol D ω).cumKraus v.1).trace.re :=
      hsum.tsum_eq
    rw [htsum_tr]
    have hle := (convSlimProtocol D ω).tsum_leaf_cumKraus_gram_le_one
    have hpsd : (1 - ∑' v : {v : List ℕ // (convSlimProtocol D ω).IsLeafNode v},
        ((convSlimProtocol D ω).cumKraus v.1)ᴴ * (convSlimProtocol D ω).cumKraus v.1).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
    have htr_nn : 0 ≤ (1 - ∑' v : {v : List ℕ // (convSlimProtocol D ω).IsLeafNode v},
        ((convSlimProtocol D ω).cumKraus v.1)ᴴ * (convSlimProtocol D ω).cumKraus v.1).trace.re :=
      (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
    simp only [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re] at htr_nn
    linarith
  have hlint_T : ∫⁻ ω, T ω ∂(convSlimMeasure D) = C := by
    dsimp only [T]
    rw [lintegral_tsum fun v => (hf_meas v).aemeasurable]
    have hf_lint : ∀ v : {v : List ℕ // P.IsLeafNode v},
        ∫⁻ ω, f v ω ∂(convSlimMeasure D) =
          ENNReal.ofReal (((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re) := fun v => by
      by_cases h0 : P.cumKraus v.1 = 0
      · have hfz : ∀ ω, f v ω = 0 := fun ω => by simp [hf_eq, h0]
        simp [hfz, h0]
      · simp_rw [hf_eq v]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_pathScale_convSlim D h0,
          one_mul]
    simp_rw [hf_lint]
    let trL : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M.trace.re
        map_add' := fun X Y => by simp [Matrix.trace_add]
        map_smul' := fun c X => by simp [Matrix.trace_smul] }
    have hsum := ((FineGrainedLOCC.terminates_iff _).mp hterm).map trL
      trL.continuous_of_finiteDimensional
    simp only [trL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_one, Complex.natCast_re] at hsum
    have hnn : ∀ v : {v : List ℕ // P.IsLeafNode v},
        0 ≤ ((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re := fun v =>
      (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    exact (hasSum_ennreal_ofReal hnn hsum).tsum_eq
  have hdiff0 : ∫⁻ ω, (C - T ω) ∂(convSlimMeasure D) = 0 := by
    rw [lintegral_sub hT_meas (by rw [hlint_T]; exact ENNReal.ofReal_ne_top)
      (Filter.Eventually.of_forall hT_le_C), lintegral_const, measure_univ, mul_one, hlint_T,
      tsub_self]
  have hae_sub : (fun ω => C - T ω) =ᵐ[convSlimMeasure D] 0 :=
    (lintegral_eq_zero_iff (measurable_const.sub hT_meas)).mp hdiff0
  filter_upwards [hae_sub] with ω hω
  have hT_eq_C : T ω = C := le_antisymm (hT_le_C ω) (tsub_eq_zero_iff_le.mp hω)
  rw [(convSlimProtocol D ω).terminates_iff_tsum_trace_eq_card]
  have hnn : 0 ≤ ∑' v : {v : List ℕ // (convSlimProtocol D ω).IsLeafNode v},
      (((convSlimProtocol D ω).cumKraus v.1)ᴴ *
        (convSlimProtocol D ω).cumKraus v.1).trace.re := tsum_nonneg fun v =>
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  rw [hT_eq_real ω] at hT_eq_C
  have htoReal := congrArg ENNReal.toReal hT_eq_C
  rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at htoReal

/-- **Theorem 4 (`thm:conv-slim`, general terminating fine-grained LOCC protocol)**:
any terminating fine-grained LOCC protocol `P` can be written as a probability mixture over a
probability space `(Ω, μ)` of slim fine-grained LOCC protocols
`Q ω = P.scaleKraus (c ω) (hc0 ω) (hcomp ω)` satisfying all five conditions of Theorem 4:
1. `μ`-almost every `Q ω` terminates;
2. every `Q ω` has the same tree structure as `P`;
3. every edge CP map `(Q ω).edgeCP v k = c ω v k • P.edgeCP v k` (`0 ≤ c ω v k`);
4. every edge CP map `(Q ω).edgeCP v k ρ` and cumulative CP map `(Q ω).cumCP v ρ` averages
   under `μ` to `P.edgeCP v k ρ` and `P.cumCP v ρ`;
5. every `Q ω` is slim (`≤ d_loc^2` nonzero outgoing edge CP maps per measurement). -/
theorem thm_conv_slim {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (hterm : P.Terminates) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (c : Ω → List ℕ → ℕ → ℝ) (hc0 : ∀ ω v k, 0 ≤ c ω v k)
      (hcomp : ∀ ω v, P.isLeaf v = false →
        HasSum (fun k => c ω v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1),
      let Q : Ω → FineGrainedLOCC m d₀ O := fun ω => P.scaleKraus (c ω) (hc0 ω) (hcomp ω)
      (∀ᵐ ω ∂μ, (Q ω).Terminates) ∧
      (∀ ω, (Q ω).HasSameTreeStructure P) ∧
      (∀ ω v k, (Q ω).edgeCP v k = c ω v k • P.edgeCP v k) ∧
      (∀ v k ρ,
        let f : Ω → Matrix (Fin (P.nextDim v k)) (Fin (P.nextDim v k)) ℂ :=
          fun ω => (P.scaleKraus (c ω) (hc0 ω) (hcomp ω)).edgeCP v k ρ
        Integrable f μ ∧ ∫ ω, f ω ∂μ = P.edgeCP v k ρ) ∧
      (∀ v ρ,
        let f : Ω → Matrix (MultiIdx (P.dims v)) (MultiIdx (P.dims v)) ℂ :=
          fun ω => (P.scaleKraus (c ω) (hc0 ω) (hcomp ω)).cumCP v ρ
        Integrable f μ ∧ ∫ ω, f ω ∂μ = P.cumCP v ρ) ∧
      (∀ ω, (Q ω).IsSlim) := by
  let D := buildConvSlimData P
  have : IsProbabilityMeasure (convSlimMeasure D) := isProbabilityMeasure_convSlimMeasure D
  refine ⟨List ℕ → ℕ, inferInstance, convSlimMeasure D, inferInstance,
    fun ω v k => D.coeff v (ω v) k, fun ω v k => D.hc0 v (ω v) k,
    fun ω v hv => D.hcomp v hv (ω v),
    ae_terminates_convSlim D hterm,
    fun ω => P.scaleKraus_hasSameTreeStructure _ _ _,
    fun ω v k => P.scaleKraus_edgeCP _ _ _ v k,
    fun v k ρ => ?_, fun v ρ => ?_, fun ω => convSlimProtocol_isSlim D ω⟩
  · dsimp only
    by_cases hk : P.kraus v k = 0
    · have h0 : (fun ω : List ℕ → ℕ =>
          ((convSlimProtocol D ω).edgeCP v k ρ :
            Matrix (Fin (P.nextDim v k)) (Fin (P.nextDim v k)) ℂ)) = fun _ => 0 :=
        funext fun ω => by
          change (P.scaleKraus (fun u j => D.coeff u (ω u) j) (fun u j => D.hc0 u (ω u) j)
            (fun u hu => D.hcomp u hu (ω u))).edgeCP v k ρ = 0
          rw [P.scaleKraus_edgeCP, (P.edgeCP_eq_zero_iff v k).mpr hk, smul_zero,
            LinearMap.zero_apply]
      have hP0 : P.edgeCP v k ρ = 0 := by
        rw [(P.edgeCP_eq_zero_iff v k).mpr hk, LinearMap.zero_apply]
      rw [h0, hP0]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · obtain ⟨hint, hval⟩ := integrable_and_integral_coeff_convSlim D hk
      have heq : (fun ω : List ℕ → ℕ =>
          ((convSlimProtocol D ω).edgeCP v k ρ :
            Matrix (Fin (P.nextDim v k)) (Fin (P.nextDim v k)) ℂ)) =
          fun ω => D.coeff v (ω v) k • P.edgeCP v k ρ :=
        funext fun ω => by
          change (P.scaleKraus (fun u j => D.coeff u (ω u) j) (fun u j => D.hc0 u (ω u) j)
            (fun u hu => D.hcomp u hu (ω u))).edgeCP v k ρ = _
          rw [P.scaleKraus_edgeCP]
          rfl
      rw [heq]
      refine ⟨hint.smul_const _, ?_⟩
      rw [integral_smul_const, hval, one_smul]
  · dsimp only
    by_cases hv : P.cumKraus v = 0
    · have h0 : (fun ω : List ℕ → ℕ =>
          ((convSlimProtocol D ω).cumCP v ρ :
            Matrix (MultiIdx (P.dims v)) (MultiIdx (P.dims v)) ℂ)) = fun _ => 0 :=
        funext fun ω => by
          change (P.scaleKraus (fun u j => D.coeff u (ω u) j) (fun u j => D.hc0 u (ω u) j)
            (fun u hu => D.hcomp u hu (ω u))).cumCP v ρ = 0
          rw [P.scaleKraus_cumCP, LinearMap.smul_apply, FineGrainedLOCC.cumCP_apply,
            hv, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
      have hP0 : P.cumCP v ρ = 0 := by
        rw [FineGrainedLOCC.cumCP_apply, hv, Matrix.zero_mul, Matrix.zero_mul]
      rw [h0, hP0]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · obtain ⟨hint, hval⟩ := integrable_and_integral_pathScale_convSlim D hv
      have heq : (fun ω : List ℕ → ℕ =>
          ((convSlimProtocol D ω).cumCP v ρ :
            Matrix (MultiIdx (P.dims v)) (MultiIdx (P.dims v)) ℂ)) =
          fun ω => FineGrainedLOCC.pathScale (fun u j => D.coeff u (ω u) j) v • P.cumCP v ρ :=
        funext fun ω => by
          change (P.scaleKraus (fun u j => D.coeff u (ω u) j) (fun u j => D.hc0 u (ω u) j)
            (fun u hu => D.hcomp u hu (ω u))).cumCP v ρ = _
          rw [P.scaleKraus_cumCP]
          rfl
      rw [heq]
      refine ⟨hint.smul_const _, ?_⟩
      rw [integral_smul_const, hval, one_smul]

/-- **Theorem 4 (`thm:conv-slim`, success-probability averaging without fixed output dims)**:
for any terminating `n`-outcome protocol `P` (with arbitrary leaf output dimensions), the
probability mixture of slim protocols `Q ω` from Theorem 4 satisfies
`∫ ω, (Q ω).successProb S ∂μ = P.successProb S` for every state ensemble `S`. -/
theorem thm_conv_slim_successProb {m n : ℕ} {d₀ : Fin m → ℕ}
    (P : FineGrainedLOCC m d₀ (Fin n)) (hterm : P.Terminates) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (c : Ω → List ℕ → ℕ → ℝ) (hc0 : ∀ ω v k, 0 ≤ c ω v k)
      (hcomp : ∀ ω v, P.isLeaf v = false →
        HasSum (fun k => c ω v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1),
      let Q : Ω → FineGrainedLOCC m d₀ (Fin n) := fun ω => P.scaleKraus (c ω) (hc0 ω) (hcomp ω)
      (∀ᵐ ω ∂μ, (Q ω).Terminates) ∧
      (∀ ω, (Q ω).HasSameTreeStructure P) ∧
      (∀ ω v k, (Q ω).edgeCP v k = c ω v k • P.edgeCP v k) ∧
      (∀ ω, (Q ω).IsSlim) ∧
      (∀ S : StateEnsemble m d₀ n,
        Integrable (fun ω => (Q ω).successProb S) μ ∧
        ∫ ω, (Q ω).successProb S ∂μ = P.successProb S) := by
  let data := buildConvSlimData P
  have : IsProbabilityMeasure (convSlimMeasure data) := isProbabilityMeasure_convSlimMeasure data
  let Q := convSlimProtocol data
  refine ⟨List ℕ → ℕ, inferInstance, convSlimMeasure data, inferInstance,
    fun ω v k => data.coeff v (ω v) k, fun ω v k => data.hc0 v (ω v) k,
    fun ω v hv => data.hcomp v hv (ω v),
    ae_terminates_convSlim data hterm,
    fun ω => P.scaleKraus_hasSameTreeStructure _ _ _,
    fun ω v k => P.scaleKraus_edgeCP _ _ _ v k,
    fun ω => convSlimProtocol_isSlim data ω, fun S => ?_⟩
  let idx := {v : List ℕ // P.IsLeafNode v}
  let F : idx → (List ℕ → ℕ) → ℝ := fun v ω =>
    FineGrainedLOCC.pathScale (fun u k => data.coeff u (ω u) k) v.1 *
      (S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re)
  have hQ_eq : ∀ ω, (Q ω).successProb S = ∑' v : idx, F v ω := fun ω => by
    let e : {v : List ℕ // (Q ω).IsLeafNode v} ≃ idx :=
      Equiv.subtypeEquivRight fun v => P.scaleKraus_isLeafNode _ _ _ v
    rw [(Q ω).successProb_eq_tsum S, ← e.tsum_eq]
    refine tsum_congr fun v => ?_
    dsimp only [Q, convSlimProtocol, F, e]
    rw [P.scaleKraus_cumCP, LinearMap.smul_apply, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    change S.prob (P.outcome v.1) *
        (FineGrainedLOCC.pathScale (fun u k => data.coeff u (ω u) k) v.1 *
          (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re) =
      FineGrainedLOCC.pathScale (fun u k => data.coeff u (ω u) k) v.1 *
        (S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re)
    ring
  have hF_int : ∀ v : idx,
      Integrable (F v) (convSlimMeasure data) ∧
      ∫ ω, F v ω ∂(convSlimMeasure data) =
        S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re ∧
      ∫ ω, ‖F v ω‖ ∂(convSlimMeasure data) =
        S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re := fun v => by
    have hterm_nn : 0 ≤ S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re :=
      P.leaf_success_term_nonneg S v.1
    by_cases hv0 : P.cumKraus v.1 = 0
    · have ht0 : S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re = 0 := by
        rw [FineGrainedLOCC.cumCP_apply, hv0, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero,
          Complex.zero_re, mul_zero]
      have hF0 : F v = 0 := funext fun ω => by simp [F, ht0]
      rw [hF0, ht0]
      exact ⟨integrable_zero _ _ _, integral_zero _ _, by simp⟩
    · obtain ⟨hint, hval⟩ := integrable_and_integral_pathScale_convSlim data hv0
      have hnorm_eq : (fun ω => ‖F v ω‖) = F v := funext fun ω =>
        Real.norm_of_nonneg (mul_nonneg
          (FineGrainedLOCC.pathScale_nonneg (fun u k => data.hc0 u (ω u) k) v.1) hterm_nn)
      refine ⟨hint.mul_const _, ?_, ?_⟩
      · rw [integral_mul_const, hval, one_mul]
      · rw [hnorm_eq, integral_mul_const, hval, one_mul]
  have hnorm_sum : Summable (fun v : idx => ∫ ω, ‖F v ω‖ ∂(convSlimMeasure data)) := by
    simp_rw [fun v => (hF_int v).2.2]
    exact P.summable_successProb S
  have hsum_int := integrable_tsum_of_summable_integral_norm (fun v => (hF_int v).1) hnorm_sum
  have htsum_eq := integral_tsum_of_summable_integral_norm (fun v => (hF_int v).1) hnorm_sum
  change Integrable (fun ω => (Q ω).successProb S) _ ∧ ∫ ω, (Q ω).successProb S ∂_ = _
  simp_rw [hQ_eq]
  refine ⟨hsum_int, ?_⟩
  rw [← htsum_eq, P.successProb_eq_tsum S]
  exact tsum_congr fun v => (hF_int v).2.1

/-- **Theorem 4 (`thm:conv-slim`, instrument and success-probability averaging)**:
extends `thm_conv_slim` for an `n`-outcome protocol `P` with output dimensions
`hD : P.HasOutputDims D` by proving that `ω ↦ (Q ω).instrumentChoi (hQD ω)` integrates under `μ`
to `P.instrumentChoi hD`, and for every ensemble `S`, `ω ↦ (Q ω).successProb S` integrates to
`P.successProb S`. -/
theorem thm_conv_slim_instrument {m n : ℕ} {d₀ : Fin m → ℕ} {D : Fin n → ℕ}
    (P : FineGrainedLOCC m d₀ (Fin n)) (hterm : P.Terminates) (hD : P.HasOutputDims D) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (c : Ω → List ℕ → ℕ → ℝ) (hc0 : ∀ ω v k, 0 ≤ c ω v k)
      (hcomp : ∀ ω v, P.isLeaf v = false →
        HasSum (fun k => c ω v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1),
      let Q : Ω → FineGrainedLOCC m d₀ (Fin n) := fun ω => P.scaleKraus (c ω) (hc0 ω) (hcomp ω)
      let hQD : ∀ ω, (Q ω).HasOutputDims D := fun ω =>
        P.scaleKraus_hasOutputDims hD (c ω) (hc0 ω) (hcomp ω)
      (∀ᵐ ω ∂μ, (Q ω).Terminates) ∧
      (∀ ω, (Q ω).HasSameTreeStructure P) ∧
      (∀ ω v k, (Q ω).edgeCP v k = c ω v k • P.edgeCP v k) ∧
      (∀ ω, (Q ω).IsSlim) ∧
      Integrable (fun ω => (Q ω).instrumentChoi (hQD ω)) μ ∧
      (∫ ω, (Q ω).instrumentChoi (hQD ω) ∂μ = P.instrumentChoi hD) ∧
      (∀ S : StateEnsemble m d₀ n,
        Integrable (fun ω => (Q ω).successProb S) μ ∧
        ∫ ω, (Q ω).successProb S ∂μ = P.successProb S) := by
  let data := buildConvSlimData P
  have : IsProbabilityMeasure (convSlimMeasure data) := isProbabilityMeasure_convSlimMeasure data
  let Q := convSlimProtocol data
  let hQD : ∀ ω, (Q ω).HasOutputDims D := fun ω =>
    P.scaleKraus_hasOutputDims hD _ _ _
  have hchoi_i : ∀ i : Fin n,
      Integrable (fun ω => (Q ω).instrumentChoi (hQD ω) i) (convSlimMeasure data) ∧
      ∫ ω, (Q ω).instrumentChoi (hQD ω) i ∂(convSlimMeasure data) = P.instrumentChoi hD i :=
    fun i => by
      let idx := {v : List ℕ // P.IsLeafNode v ∧ P.outcome v = i}
      let F : idx → (List ℕ → ℕ) → Matrix (MultiIdx d₀ × Fin (D i))
          (MultiIdx d₀ × Fin (D i)) ℂ := fun v ω =>
        FineGrainedLOCC.pathScale (fun u k => data.coeff u (ω u) k) v.1 •
          choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2))
      have hQ_eq : ∀ ω, (Q ω).instrumentChoi (hQD ω) i = ∑' v : idx, F v ω := fun ω => by
        let e : {v : List ℕ // (Q ω).IsLeafNode v ∧ (Q ω).outcome v = i} ≃ idx :=
          Equiv.subtypeEquivRight fun v =>
            and_congr (P.scaleKraus_isLeafNode _ _ _ v) Iff.rfl
        rw [(Q ω).instrumentChoi_apply (hQD ω) i, ← e.tsum_eq]
        refine tsum_congr fun v => ?_
        exact P.scaleKraus_leaf_choi hD _ _ _ v.1 ((P.scaleKraus_isLeafNode _ _ _ v.1).mp v.2.1)
          v.2.2
      have hF_int_val : ∀ v : idx,
          Integrable (F v) (convSlimMeasure data) ∧
          ∫ ω, F v ω ∂(convSlimMeasure data) =
            choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2)) ∧
          ∫ ω, ‖F v ω‖ ∂(convSlimMeasure data) =
            ‖choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2))‖ :=
        fun v => by
          by_cases hv0 : P.cumKraus v.1 = 0
          · have hlk0 : P.leafKraus hD v.1 v.2.1 v.2.2 = 0 := by
              have h1 := P.leafKraus_conjTranspose_mul_self hD v.1 v.2.1 v.2.2
              rw [hv0, Matrix.mul_zero] at h1
              exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
                (by rw [h1, Matrix.trace_zero])
            have hch0 : choiMatrix (Cslib.Quantum.densityConj
                (P.leafKraus hD v.1 v.2.1 v.2.2)) = 0 := by
              ext ⟨a, x⟩ ⟨b, y⟩
              simp [choiMatrix_densityConj, Matrix.vecMulVec_apply, hlk0]
            have hF0 : F v = 0 := funext fun ω => by simp [F, hch0]
            rw [hF0, hch0]
            exact ⟨integrable_zero _ _ _, integral_zero _ _, by simp⟩
          · obtain ⟨hint, hval⟩ := integrable_and_integral_pathScale_convSlim data hv0
            have hnorm_eq : (fun ω => ‖F v ω‖) = fun ω =>
                FineGrainedLOCC.pathScale (fun u k => data.coeff u (ω u) k) v.1 *
                  ‖choiMatrix (Cslib.Quantum.densityConj (P.leafKraus hD v.1 v.2.1 v.2.2))‖ :=
              funext fun ω => by
                dsimp only [F]
                rw [norm_smul, Real.norm_of_nonneg
                  (FineGrainedLOCC.pathScale_nonneg (fun u k => data.hc0 u (ω u) k) v.1)]
            refine ⟨hint.smul_const _, ?_, ?_⟩
            · rw [integral_smul_const, hval, one_smul]
            · rw [hnorm_eq, integral_mul_const, hval, one_mul]
      have hnorm_sum : Summable (fun v : idx => ∫ ω, ‖F v ω‖ ∂(convSlimMeasure data)) := by
        simp_rw [fun v => (hF_int_val v).2.2]
        exact (P.summable_leaf_choi hD i).norm
      have htsum_eq := integral_tsum_of_summable_integral_norm
        (fun v => (hF_int_val v).1) hnorm_sum
      have hsum_int := integrable_tsum_of_summable_integral_norm
        (fun v => (hF_int_val v).1) hnorm_sum
      refine ⟨by simpa only [hQ_eq] using hsum_int, ?_⟩
      simp_rw [hQ_eq, ← htsum_eq, fun v => (hF_int_val v).2.1]
      exact (P.instrumentChoi_apply hD i).symm
  refine ⟨List ℕ → ℕ, inferInstance, convSlimMeasure data, inferInstance,
    fun ω v k => data.coeff v (ω v) k, fun ω v k => data.hc0 v (ω v) k,
    fun ω v hv => data.hcomp v hv (ω v),
    ae_terminates_convSlim data hterm,
    fun ω => P.scaleKraus_hasSameTreeStructure _ _ _,
    fun ω v k => P.scaleKraus_edgeCP _ _ _ v k,
    fun ω => convSlimProtocol_isSlim data ω,
    integrable_pi_iff.mpr fun i => (hchoi_i i).1,
    ?_, fun S => ?_⟩
  · funext i
    change (∫ ω, (Q ω).instrumentChoi (hQD ω) ∂(convSlimMeasure data)) i = P.instrumentChoi hD i
    rw [eval_integral (fun j => (hchoi_i j).1) i]
    exact (hchoi_i i).2
  · have hsucc_eq : ∀ ω, (Q ω).successProb S =
        ∑ i : Fin n, S.prob i * ((Q ω).instrumentMap (hQD ω) i (S.state i)).trace.re :=
      fun ω => (Q ω).successProb_eq_sum_instrumentMap (hQD ω) S
    have hP_eq := P.successProb_eq_sum_instrumentMap hD S
    let L : ∀ i : Fin n, Matrix (MultiIdx d₀ × Fin (D i)) (MultiIdx d₀ × Fin (D i)) ℂ →L[ℝ] ℝ :=
      fun i =>
        ({ toFun := fun J => S.prob i * (ofChoiMatrix J (S.state i)).trace.re
           map_add' := fun J₁ J₂ => by
             rw [ofChoiMatrix_add, LinearMap.add_apply, Matrix.trace_add, Complex.add_re, mul_add]
           map_smul' := fun c J => by
             rw [ofChoiMatrix_real_smul, LinearMap.smul_apply, Matrix.trace_smul, Complex.smul_re,
               smul_eq_mul, RingHom.id_apply]
             ring } :
          Matrix (MultiIdx d₀ × Fin (D i)) (MultiIdx d₀ × Fin (D i)) ℂ →ₗ[ℝ]
            ℝ).toContinuousLinearMap
    have hterm_int : ∀ i : Fin n,
        Integrable (fun ω => L i ((Q ω).instrumentChoi (hQD ω) i)) (convSlimMeasure data) :=
      fun i => (L i).integrable_comp (hchoi_i i).1
    have hfn : (fun ω => (Q ω).successProb S) =
        fun ω => ∑ i : Fin n, L i ((Q ω).instrumentChoi (hQD ω) i) := by
      funext ω
      rw [hsucc_eq ω]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [FineGrainedLOCC.instrumentMap_eq_ofChoiMatrix]
    change Integrable (fun ω => (Q ω).successProb S) _ ∧ ∫ ω, (Q ω).successProb S ∂_ = _
    rw [hfn]
    refine ⟨integrable_finsetSum _ fun i _ => hterm_int i, ?_⟩
    rw [integral_finsetSum _ fun i _ => hterm_int i, hP_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(L i).integral_comp_comm (hchoi_i i).1, (hchoi_i i).2]
    dsimp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [FineGrainedLOCC.instrumentMap_eq_ofChoiMatrix]

end ConvSlim

end Papers.arxiv_1904_10985
