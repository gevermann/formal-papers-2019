module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, "Lebesgue Spaces and
   Inclusion Relation", arXiv:1910.00422, https://arxiv.org/abs/1910.00422v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Core Definitions and Closed-Graph Inclusion Lemmas for Lebesgue Spaces

This module formalizes the foundational definitions and convergence/closed-graph lemmas from
Sections 1–3 of C. Ganesa Moorthy, *Lebesgue Spaces and Inclusion Relation* (`arXiv:1910.00422v1`):

* `MZero μ` ($\mathscr{M}_0 = \{E \in \mathscr{M} : \mu(E) > 0\}$) and `MInfty μ`
  ($\mathscr{M}_\infty = \{E \in \mathscr{M} : \mu(E) < \infty\}$).
* `lem0_3_subseq_ae_tendsto_of_tendsto_Lp` (Lemma 0.3): any convergent (hence Cauchy) sequence in
  $L^p$ ($1 \le p \le \infty$) admits a subsequence converging pointwise almost everywhere.
* `lem0_4_ae_tendsto_of_tendsto_Linfty` (Lemma 0.4): any convergent (hence Cauchy) sequence in
  $L^\infty$ converges pointwise almost everywhere.
* `lem1_1_continuous_inclusion` (Lemma 1.1): set-theoretic inclusion $L^p \subset L^q$
  ($1 \le p, q \le \infty$) implies continuity of the inclusion map $I : L^p \to L^q$ via the
  closed graph theorem.
* `FiniteMeasureAEEq μ` ($\AC$), `linftyNullSubmodule`, the quotient Banach space `LinftyQt`
  ($L^\infty_{qt} = L^\infty / N$), the quotient norm formula `linftyQt_norm_mk_eq_iSup`, and the
  ambient quotient space `AEEqFunQt` identifying $\AC$-equivalence classes.
* `c0Submodule` and `c0AddSubgroup` (the closed Banach subspace $C_0 \subset L^\infty$ of functions
  vanishing at infinity outside sets in $\mathscr{M}_\infty$, Section 3 Definition).

## Main declarations

* `Papers.arxiv_1910_00422.MZero`
* `Papers.arxiv_1910_00422.MInfty`
* `Papers.arxiv_1910_00422.lem0_3_subseq_ae_tendsto_of_tendsto_Lp`
* `Papers.arxiv_1910_00422.lem0_4_ae_tendsto_of_tendsto_Linfty`
* `Papers.arxiv_1910_00422.lpInclusion`
* `Papers.arxiv_1910_00422.lem1_1_continuous_inclusion`
* `Papers.arxiv_1910_00422.FiniteMeasureAEEq`
* `Papers.arxiv_1910_00422.linftyRestrictIndicator`
* `Papers.arxiv_1910_00422.linftyNullSubmodule`
* `Papers.arxiv_1910_00422.LinftyQt`
* `Papers.arxiv_1910_00422.c0Submodule`
* `Papers.arxiv_1910_00422.c0AddSubgroup`

## Source correspondence

* `main.tex:27`: definitions of $\mathscr{M}_0$ and $\mathscr{M}_\infty$.
* `main.tex:49-51`: Lemma 0.3.
* `main.tex:52-54`: Lemma 0.4.
* `main.tex:59-61`: Lemma 1.1.
* `main.tex:95`: construction of $\AC$, $N$, and $(L^\infty_{qt}, \|\cdot\|_{qt\infty})$.
* `main.tex:133-137`: Definition of $C_0$ and closed subspace structure in $L^\infty$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1910_00422

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {X 𝕜 E : Type*} [MeasurableSpace X]

/-! ### Families $\mathscr{M}_0$ and $\mathscr{M}_\infty$ -/

/-- The family $\mathscr{M}_0 = \{E \in \mathscr{M} : \mu(E) > 0\}$ of measurable sets of
strictly positive measure (`main.tex:27`). -/
def MZero (μ : Measure X) : Set (Set X) :=
  {E : Set X | MeasurableSet E ∧ 0 < μ E}

theorem mZero_def (μ : Measure X) :
    MZero μ = {E : Set X | MeasurableSet E ∧ 0 < μ E} := by rfl

@[simp]
theorem mem_mZero_iff {μ : Measure X} {E : Set X} :
    E ∈ MZero μ ↔ MeasurableSet E ∧ 0 < μ E := Iff.rfl

/-- The family $\mathscr{M}_\infty = \{E \in \mathscr{M} : \mu(E) < \infty\}$ of measurable sets
of finite measure (`main.tex:27`). -/
def MInfty (μ : Measure X) : Set (Set X) :=
  {E : Set X | MeasurableSet E ∧ μ E < ∞}

theorem mInfty_def (μ : Measure X) :
    MInfty μ = {E : Set X | MeasurableSet E ∧ μ E < ∞} := by rfl

@[simp]
theorem mem_mInfty_iff {μ : Measure X} {s : Set X} :
    s ∈ MInfty μ ↔ MeasurableSet s ∧ μ s < ∞ := Iff.rfl

theorem measurableSet_of_mem_mInfty {μ : Measure X} {s : Set X} (hs : s ∈ MInfty μ) :
    MeasurableSet s := hs.1

theorem measure_lt_top_of_mem_mInfty {μ : Measure X} {s : Set X} (hs : s ∈ MInfty μ) :
    μ s < ∞ := hs.2

theorem empty_mem_mInfty (μ : Measure X) : ∅ ∈ MInfty μ :=
  ⟨MeasurableSet.empty, by simp⟩

instance instNonemptyMInfty (μ : Measure X) : Nonempty (MInfty μ) :=
  ⟨⟨∅, empty_mem_mInfty μ⟩⟩

/-! ### Lemmas 0.3, 0.4, and 1.1 -/

section ClosedGraphLemmas

variable [NormedAddCommGroup E] {μ : Measure X} {p q : ℝ≥0∞}

/-- **Lemma 0.3** (`main.tex:49-51`, ): If $1 \le p \le \infty$ and $(f_n)$ is a
sequence in $L^p$ converging to $f$ (hence a Cauchy sequence with limit $f$), then $(f_n)$ has a
subsequence converging pointwise to $f$ almost everywhere on $X$. -/
theorem lem0_3_subseq_ae_tendsto_of_tendsto_Lp [Fact (1 ≤ p)]
    {f : ℕ → Lp E p μ} {f_lim : Lp E p μ} (hlim : Tendsto f atTop (𝓝 f_lim)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (f_lim x)) :=
  (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae

/-- Companion form of Lemma 0.3 for a Cauchy sequence in $L^p$ when $L^p$ is complete. -/
theorem lem0_3_cauchySeq_subseq_ae_tendsto [CompleteSpace E] [Fact (1 ≤ p)]
    {f : ℕ → Lp E p μ} (hc : CauchySeq f) :
    ∃ f_lim : Lp E p μ, Tendsto f atTop (𝓝 f_lim) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (f_lim x)) := by
  obtain ⟨f_lim, hlim⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨f_lim, hlim, lem0_3_subseq_ae_tendsto_of_tendsto_Lp hlim⟩

/-- **Lemma 0.4** (`main.tex:52-54`, ): If $(f_n)$ is a sequence in $L^\infty$
converging to $f$ (hence a Cauchy sequence with limit $f$), then $(f_n)$ converges pointwise to
$f$ almost everywhere on $X$. -/
theorem lem0_4_ae_tendsto_of_tendsto_Linfty
    {f : ℕ → Lp E ∞ μ} {f_lim : Lp E ∞ μ} (hlim : Tendsto f atTop (𝓝 f_lim)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f_lim x)) := by
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖f n x - f_lim x‖ ≤ ‖f n - f_lim‖ := by
    intro n
    have hae_sub : ⇑(f n - f_lim) =ᵐ[μ] ⇑(f n) - ⇑f_lim := Lp.coeFn_sub (f n) f_lim
    have hae_le : ∀ᵐ x ∂μ, ‖(f n - f_lim) x‖ₑ ≤ eLpNorm (f n - f_lim) ∞ μ := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (f n - f_lim))]
      exact ae_le_eLpNormEssSup
    filter_upwards [hae_sub, hae_le] with x hx1 hx2
    have hfin : eLpNorm (f n - f_lim) ∞ μ ≠ ∞ := Lp.eLpNorm_ne_top (f n - f_lim)
    rw [Lp.norm_def]
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm, ← Pi.sub_apply, ← hx1]
    exact hx2
  rw [← ae_all_iff] at hbound
  have hnorm : Tendsto (fun n ↦ ‖f n - f_lim‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  filter_upwards [hbound] with x hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hx hnorm

/-- The canonical linear inclusion map $I : L^p \to L^q$ induced by a set-theoretic inclusion
$L^p \subset L^q$ inside the ambient space `X →ₘ[μ] E` of a.e.-equivalence classes. -/
def lpInclusion [NormedField 𝕜] [NormedSpace 𝕜 E]
    (h : Lp E p μ ≤ Lp E q μ) : Lp E p μ →ₗ[𝕜] Lp E q μ where
  toFun f := ⟨f.1, h f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lpInclusion_def [NormedField 𝕜] [NormedSpace 𝕜 E]
    (h : Lp E p μ ≤ Lp E q μ) (f : Lp E p μ) :
    lpInclusion (𝕜 := 𝕜) h f = ⟨f.1, h f.2⟩ := by rfl

@[simp]
theorem coe_lpInclusion [NormedField 𝕜] [NormedSpace 𝕜 E]
    (h : Lp E p μ ≤ Lp E q μ) (f : Lp E p μ) :
    ((lpInclusion (𝕜 := 𝕜) h f : Lp E q μ) : X →ₘ[μ] E) = (f : X →ₘ[μ] E) := by rfl

theorem coeFn_lpInclusion [NormedField 𝕜] [NormedSpace 𝕜 E]
    (h : Lp E p μ ≤ Lp E q μ) (f : Lp E p μ) :
    ((lpInclusion (𝕜 := 𝕜) h f : Lp E q μ) : X → E) = (f : X → E) := by rfl

/-- **Lemma 1.1** (`main.tex:59-61`, ): Let $p, q \in [1, \infty]$. The
set-theoretic inclusion $L^p \subset L^q$ implies that the inclusion map $I : L^p \to L^q$ is
continuous. Proved via Lemma 0.3 and the closed graph theorem. -/
theorem lem1_1_continuous_inclusion [CompleteSpace E] [NormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : Lp E p μ ≤ Lp E q μ) :
    Continuous (lpInclusion (𝕜 := 𝕜) h) := by
  have hcont : Continuous (lpInclusion (𝕜 := ℝ) h) := by
    refine LinearMap.continuous_of_seq_closed_graph (lpInclusion (𝕜 := ℝ) h)
      fun u f g huf hug ↦ ?_
    obtain ⟨φ, hφ, hφ_ae⟩ := lem0_3_subseq_ae_tendsto_of_tendsto_Lp huf
    have hug_sub : Tendsto (fun m ↦ lpInclusion (𝕜 := ℝ) h (u (φ m))) atTop (𝓝 g) :=
      hug.comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, hψ_ae⟩ := lem0_3_subseq_ae_tendsto_of_tendsto_Lp hug_sub
    apply Lp.ext
    filter_upwards [hφ_ae, hψ_ae] with x hxf hxg
    have hxf' : Tendsto (fun k ↦ u (φ (ψ k)) x) atTop (𝓝 (f x)) :=
      hxf.comp hψ.tendsto_atTop
    exact tendsto_nhds_unique hxg hxf'
  exact hcont

end ClosedGraphLemmas

/-! ### The Equivalence Relation $\AC$, Closed Subspace $N$, and Quotient Space $L^\infty_{qt}$ -/

section QuotientLinfty

variable {μ : Measure X}

/-- The equivalence relation $f \AC g$ (`main.tex:95`): $f = g$ almost everywhere on $s$ for every
$s \in \mathscr{M}_\infty$. -/
def FiniteMeasureAEEq (μ : Measure X) (f g : X → E) : Prop :=
  ∀ s ∈ MInfty μ, f =ᵐ[μ.restrict s] g

theorem finiteMeasureAEEq_def (μ : Measure X) (f g : X → E) :
    FiniteMeasureAEEq μ f g ↔ ∀ s ∈ MInfty μ, f =ᵐ[μ.restrict s] g := Iff.rfl

@[refl]
theorem FiniteMeasureAEEq.refl (f : X → E) : FiniteMeasureAEEq μ f f :=
  fun _ _ ↦ EventuallyEq.rfl

@[symm]
theorem FiniteMeasureAEEq.symm {f g : X → E} (h : FiniteMeasureAEEq μ f g) :
    FiniteMeasureAEEq μ g f :=
  fun s hs ↦ (h s hs).symm

@[trans]
theorem FiniteMeasureAEEq.trans {f g h : X → E}
    (hfg : FiniteMeasureAEEq μ f g) (hgh : FiniteMeasureAEEq μ g h) :
    FiniteMeasureAEEq μ f h :=
  fun s hs ↦ (hfg s hs).trans (hgh s hs)

theorem FiniteMeasureAEEq.of_ae_eq {f g : X → E} (h : f =ᵐ[μ] g) :
    FiniteMeasureAEEq μ f g :=
  fun _ _ ↦ ae_restrict_of_ae h

variable [NormedAddCommGroup E]

/-- As stated in `main.tex:95`, for $1 \le p < \infty$ (and more generally $0 < p < \infty$),
the equivalence relation $\AC$ agrees with usual almost everywhere equality on $X$ for elements
of $L^p$. -/
theorem finiteMeasureAEEq_iff_ae_eq_of_memLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {f g : X → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    FiniteMeasureAEEq μ f g ↔ f =ᵐ[μ] g := by
  refine ⟨fun h ↦ ?_, FiniteMeasureAEEq.of_ae_eq⟩
  have hsub : MemLp (f - g) p μ := hf.sub hg
  set h' := hsub.aestronglyMeasurable.mk (f - g)
  have hh'_ae : f - g =ᵐ[μ] h' := hsub.aestronglyMeasurable.ae_eq_mk
  have hh'_meas : Measurable (fun x ↦ ‖h' x‖ₑ) :=
    hsub.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
  have hnull : ∀ n : ℕ, μ {x | ((n + 1 : ℝ≥0∞)⁻¹) ≤ ‖h' x‖ₑ} = 0 := by
    intro n
    set En := {x | ((n + 1 : ℝ≥0∞)⁻¹) ≤ ‖h' x‖ₑ}
    have hEn_meas : MeasurableSet En := measurableSet_le measurable_const hh'_meas
    have hEn_fin : μ En < ∞ := by
      have h_markov := mul_meas_ge_le_pow_eLpNorm' μ hp0 hptop ((n + 1 : ℝ≥0∞)⁻¹) (f := f - g)
      have h_ne0 : ((n + 1 : ℝ≥0∞)⁻¹) ^ p.toReal ≠ 0 := by
        refine (ENNReal.rpow_pos ?_ ?_).ne'
        · exact ENNReal.inv_pos.mpr (by simp)
        · simp
      have h_lt : eLpNorm (f - g) p μ ^ p.toReal < ∞ :=
        ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hsub.eLpNorm_ne_top
      have h_eq_meas : μ {x | ((n + 1 : ℝ≥0∞)⁻¹) ≤ ‖(f - g) x‖ₑ} = μ En := by
        refine measure_congr (hh'_ae.mono fun x hx ↦ ?_)
        simp only [En, mem_ofPred_eq, hx]
      rcases ENNReal.mul_lt_top_iff.mp (h_markov.trans_lt h_lt) with ⟨_, hfin⟩ | h0 | h0
      · rwa [← h_eq_meas]
      · exact (h_ne0 h0).elim
      · rw [← h_eq_meas, h0]
        exact ENNReal.zero_lt_top
    have hEn_ae := h En ⟨hEn_meas, hEn_fin⟩
    have h0 : ∀ᵐ x ∂μ.restrict En, ‖h' x‖ₑ = 0 := by
      filter_upwards [hEn_ae, ae_restrict_of_ae hh'_ae] with x hx1 hx2
      have : h' x = 0 := by
        rw [← hx2, Pi.sub_apply, hx1, sub_self]
      simp [this]
    have h_not : ∀ᵐ x ∂μ, x ∉ En := by
      rw [← measure_eq_zero_iff_ae_notMem]
      by_contra hpos
      have : ∀ᵐ x ∂μ.restrict En, False := by
        filter_upwards [h0, ae_restrict_mem hEn_meas] with x hx0 hxEn
        have hpos_inv : (0 : ℝ≥0∞) < (n + 1 : ℝ≥0∞)⁻¹ :=
          ENNReal.inv_pos.mpr (by simp)
        exact (hpos_inv.trans_le (hx0 ▸ hxEn)).false
      rw [ae_iff] at this
      simp [hpos] at this
    rwa [measure_eq_zero_iff_ae_notMem]
  have h_union : μ {x | h' x ≠ 0} = 0 := by
    have h_sub : {x | h' x ≠ 0} ⊆ ⋃ n : ℕ, {x | ((n + 1 : ℝ≥0∞)⁻¹) ≤ ‖h' x‖ₑ} := by
      intro x hx
      rw [mem_ofPred_eq] at hx
      have hpos : 0 < (‖h' x‖ : ℝ) := norm_pos_iff.mpr hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine mem_iUnion.mpr ⟨n, ?_⟩
      rw [mem_ofPred_eq]
      have hn' := ENNReal.ofReal_le_ofReal hn.le
      rw [ofReal_norm] at hn'
      have h_inv : ENNReal.ofReal (1 / ((n : ℝ) + 1)) = ((n + 1 : ℝ≥0∞)⁻¹) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rwa [h_inv] at hn'
    exact measure_mono_null h_sub (measure_iUnion_null hnull)
  filter_upwards [hh'_ae, measure_eq_zero_iff_ae_notMem.mp h_union] with x hx1 hx2
  have hx0 : h' x = 0 := by
    by_contra hne
    exact hx2 hne
  exact sub_eq_zero.mp (by rw [← Pi.sub_apply, hx1, hx0])

/-- Indicator truncation $f \mapsto f \chi_s$ on $L^\infty(X, \mu)$ for a measurable set $s$. -/
noncomputable def linftyRestrictIndicator (s : Set X) (hs : MeasurableSet s)
    (f : Lp E ∞ μ) : Lp E ∞ μ :=
  (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)).toLp (s.indicator ⇑f)

theorem coeFn_linftyRestrictIndicator (s : Set X) (hs : MeasurableSet s) (f : Lp E ∞ μ) :
    ⇑(linftyRestrictIndicator s hs f) =ᵐ[μ] s.indicator ⇑f :=
  MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f))

@[simp]
theorem eLpNorm_linftyRestrictIndicator (s : Set X) (hs : MeasurableSet s) (f : Lp E ∞ μ) :
    eLpNorm (linftyRestrictIndicator s hs f) ∞ μ = eLpNorm f ∞ (μ.restrict s) := by
  rw [eLpNorm_congr_ae (coeFn_linftyRestrictIndicator s hs f),
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

@[simp]
theorem norm_linftyRestrictIndicator (s : Set X) (hs : MeasurableSet s) (f : Lp E ∞ μ) :
    ‖linftyRestrictIndicator s hs f‖ = ENNReal.toReal (eLpNorm f ∞ (μ.restrict s)) := by
  rw [Lp.norm_def, eLpNorm_linftyRestrictIndicator]

theorem norm_linftyRestrictIndicator_le (s : Set X) (hs : MeasurableSet s) (f : Lp E ∞ μ) :
    ‖linftyRestrictIndicator s hs f‖ ≤ ‖f‖ := by
  rw [norm_linftyRestrictIndicator, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure (⇑f) Measure.restrict_le_self)

theorem linftyRestrictIndicator_add (s : Set X) (hs : MeasurableSet s) (f g : Lp E ∞ μ) :
    linftyRestrictIndicator s hs (f + g) =
      linftyRestrictIndicator s hs f + linftyRestrictIndicator s hs g := by
  apply Lp.ext
  filter_upwards [coeFn_linftyRestrictIndicator s hs (f + g),
    Lp.coeFn_add (linftyRestrictIndicator s hs f) (linftyRestrictIndicator s hs g),
    coeFn_linftyRestrictIndicator s hs f,
    coeFn_linftyRestrictIndicator s hs g,
    Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, h5, Pi.add_apply]
  · simp [hx]

theorem linftyRestrictIndicator_smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    (s : Set X) (hs : MeasurableSet s) (c : 𝕜) (f : Lp E ∞ μ) :
    linftyRestrictIndicator s hs (c • f) = c • linftyRestrictIndicator s hs f := by
  apply Lp.ext
  filter_upwards [coeFn_linftyRestrictIndicator s hs (c • f),
    Lp.coeFn_smul c (linftyRestrictIndicator s hs f),
    coeFn_linftyRestrictIndicator s hs f,
    Lp.coeFn_smul c f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem hx, h4, Pi.smul_apply]
  · simp [hx]

variable (𝕜 E) in
/-- The subspace $N = \{f \in L^\infty : f \chi_s = 0 \text{ a.e. on } s \text{ for every } s \in
\mathscr{M}_\infty\}$ of $(L^\infty, \|\cdot\|_\infty)$ (`main.tex:95`). -/
def linftyNullSubmodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure X) : Submodule 𝕜 (Lp E ∞ μ) where
  carrier := {f : Lp E ∞ μ | ∀ s ∈ MInfty μ, (f : X → E) =ᵐ[μ.restrict s] 0}
  zero_mem' s _ := ae_restrict_of_ae (Lp.coeFn_zero E ∞ μ)
  add_mem' {f g} hf hg s hs := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g), hf s hs, hg s hs]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]
  smul_mem' c f hf s hs := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f), hf s hs] with x h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]

@[simp]
theorem mem_linftyNullSubmodule_iff [NormedField 𝕜] [NormedSpace 𝕜 E]
    {f : Lp E ∞ μ} :
    f ∈ linftyNullSubmodule 𝕜 E μ ↔
      ∀ s ∈ MInfty μ, (f : X → E) =ᵐ[μ.restrict s] 0 := Iff.rfl

theorem mem_linftyNullSubmodule_iff_indicator_eq_zero [NormedField 𝕜] [NormedSpace 𝕜 E]
    {f : Lp E ∞ μ} :
    f ∈ linftyNullSubmodule 𝕜 E μ ↔
      ∀ s (hs : s ∈ MInfty μ),
        linftyRestrictIndicator s (measurableSet_of_mem_mInfty hs) f = 0 := by
  rw [mem_linftyNullSubmodule_iff]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · apply Lp.ext
    filter_upwards [coeFn_linftyRestrictIndicator s (measurableSet_of_mem_mInfty hs) f,
      Lp.coeFn_zero E ∞ μ,
      (ae_restrict_iff' (measurableSet_of_mem_mInfty hs)).mp (h s hs)] with x h1 h2 h3
    rw [h1, h2, Pi.zero_apply]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, h3 hx, Pi.zero_apply]
    · simp [hx]
  · have h0 := h s hs
    have hae : s.indicator ⇑f =ᵐ[μ] (0 : X → E) :=
      (coeFn_linftyRestrictIndicator s (measurableSet_of_mem_mInfty hs) f).symm.trans
        (h0 ▸ Lp.coeFn_zero E ∞ μ)
    filter_upwards [ae_restrict_of_ae hae,
      ae_restrict_mem (measurableSet_of_mem_mInfty hs)] with x hx hxs
    simpa [hxs] using hx

/-- As proved in `main.tex:95`, $N$ is a closed subspace of $(L^\infty, \|\cdot\|_\infty)$
in view of Lemma 0.4. -/
theorem isClosed_linftyNullSubmodule [NormedField 𝕜] [NormedSpace 𝕜 E] :
    IsClosed (linftyNullSubmodule 𝕜 E μ : Set (Lp E ∞ μ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu huf s hs
  have hae := lem0_4_ae_tendsto_of_tendsto_Linfty huf
  have huE : ∀ᵐ x ∂μ.restrict s, ∀ n : ℕ, u n x = 0 :=
    ae_all_iff.mpr fun n ↦ hu n s hs
  filter_upwards [ae_restrict_of_ae hae, huE] with x hlim hx0
  have hconst : Tendsto (fun n ↦ u n x) atTop (𝓝 (0 : E)) := by
    simp_rw [hx0]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hconst

instance instIsClosedLinftyNullSubmodule [NormedField 𝕜] [NormedSpace 𝕜 E] :
    IsClosed (linftyNullSubmodule 𝕜 E μ : Set (Lp E ∞ μ)) :=
  isClosed_linftyNullSubmodule

variable (𝕜 E) in
/-- The quotient space $L^\infty_{qt} = L^\infty / N$ (`main.tex:95`), which is a Banach space
under the quotient norm. -/
abbrev LinftyQt [NormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure X) : Type _ :=
  Lp E ∞ μ ⧸ linftyNullSubmodule 𝕜 E μ

/-- The quotient projection $L^\infty \to L^\infty_{qt}$. -/
def toLinftyQt [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Lp E ∞ μ →ₗ[𝕜] LinftyQt 𝕜 E μ :=
  (linftyNullSubmodule 𝕜 E μ).mkQ

@[simp]
theorem toLinftyQt_eq_zero_iff [NormedField 𝕜] [NormedSpace 𝕜 E] {f : Lp E ∞ μ} :
    toLinftyQt (𝕜 := 𝕜) f = 0 ↔ f ∈ linftyNullSubmodule 𝕜 E μ :=
  Submodule.Quotient.mk_eq_zero (linftyNullSubmodule 𝕜 E μ)

theorem toLinftyQt_eq_iff [NormedField 𝕜] [NormedSpace 𝕜 E] {f g : Lp E ∞ μ} :
    toLinftyQt (𝕜 := 𝕜) f = toLinftyQt (𝕜 := 𝕜) g ↔
      FiniteMeasureAEEq μ (f : X → E) (g : X → E) := by
  change Submodule.Quotient.mk f = Submodule.Quotient.mk g ↔ _
  rw [Submodule.Quotient.eq, mem_linftyNullSubmodule_iff, FiniteMeasureAEEq]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · filter_upwards [h s hs, ae_restrict_of_ae (Lp.coeFn_sub f g)] with x hx1 hx2
    exact sub_eq_zero.mp (by rw [← Pi.sub_apply, ← hx2, hx1, Pi.zero_apply])
  · filter_upwards [h s hs, ae_restrict_of_ae (Lp.coeFn_sub f g)] with x hx1 hx2
    rw [hx2, Pi.sub_apply, hx1, sub_self, Pi.zero_apply]

/-- As stated in `main.tex:95`, the quotient norm on $L^\infty_{qt} = L^\infty / N$ agrees with
$\|f\|_{qt\infty} = \sup_{s \in \mathscr{M}_\infty} \|f \chi_s\|_\infty$. -/
theorem linftyQt_norm_mk_eq_iSup [NormedField 𝕜] [NormedSpace 𝕜 E] (f : Lp E ∞ μ) :
    ‖toLinftyQt (𝕜 := 𝕜) f‖ =
      ⨆ s : MInfty μ,
        ‖linftyRestrictIndicator s.1 (measurableSet_of_mem_mInfty s.2) f‖ := by
  have h_bdd : BddAbove (range fun s : MInfty μ ↦
      ‖linftyRestrictIndicator s.1 (measurableSet_of_mem_mInfty s.2) f‖) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact norm_linftyRestrictIndicator_le s.1 (measurableSet_of_mem_mInfty s.2) f
  set c := ⨆ s : MInfty μ, ‖linftyRestrictIndicator s.1 (measurableSet_of_mem_mInfty s.2) f‖
  have hc_nonneg : 0 ≤ c := by
    have : 0 ≤ ‖linftyRestrictIndicator (∅ : Set X) MeasurableSet.empty f‖ := norm_nonneg _
    exact this.trans (le_ciSup h_bdd ⟨∅, empty_mem_mInfty μ⟩)
  apply le_antisymm
  · set f' := (Lp.aestronglyMeasurable f).mk f
    have hf'_ae : (f : X → E) =ᵐ[μ] f' := (Lp.aestronglyMeasurable f).ae_eq_mk
    set S := {x : X | c < ‖f' x‖}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const
        (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.norm.measurable
    have hS_null : ∀ F ∈ MInfty μ, μ (S ∩ F) = 0 := by
      intro F hF
      have hSF : S ∩ F ∈ MInfty μ :=
        ⟨hS_meas.inter (measurableSet_of_mem_mInfty hF),
          (measure_mono inter_subset_right).trans_lt (measure_lt_top_of_mem_mInfty hF)⟩
      have hae_bound : ∀ᵐ x ∂μ.restrict (S ∩ F), ‖f x‖ ≤ c := by
        have hfin : eLpNorm f ∞ (μ.restrict (S ∩ F)) ≠ ∞ :=
          ((eLpNorm_mono_measure (⇑f) Measure.restrict_le_self).trans_lt (Lp.eLpNorm_lt_top f)).ne
        have h_ess : ∀ᵐ x ∂μ.restrict (S ∩ F), ‖f x‖ₑ ≤ eLpNorm f ∞ (μ.restrict (S ∩ F)) := by
          rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f).restrict]
          exact ae_le_eLpNormEssSup
        filter_upwards [h_ess] with x hx
        have h_toReal : ‖f x‖ ≤ ENNReal.toReal (eLpNorm f ∞ (μ.restrict (S ∩ F))) := by
          rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm]
          exact hx
        rw [← norm_linftyRestrictIndicator (S ∩ F) (measurableSet_of_mem_mInfty hSF) f]
          at h_toReal
        exact h_toReal.trans (le_ciSup h_bdd ⟨S ∩ F, hSF⟩)
      by_contra hpos
      have : ∀ᵐ x ∂μ.restrict (S ∩ F), False := by
        filter_upwards [hae_bound, ae_restrict_of_ae hf'_ae,
          ae_restrict_mem (measurableSet_of_mem_mInfty hSF)]
          with x hx1 hx2 hxSF
        have hgt : c < ‖f' x‖ := hxSF.1
        rw [← hx2] at hgt
        exact (hx1.trans_lt hgt).false
      rw [ae_iff] at this
      simp [hpos] at this
    let n : Lp E ∞ μ := -linftyRestrictIndicator S hS_meas f
    have hn_mem : n ∈ linftyNullSubmodule 𝕜 E μ := by
      rw [mem_linftyNullSubmodule_iff]
      intro F hF
      have h_not : ∀ᵐ x ∂μ.restrict F, x ∉ S := by
        rw [ae_restrict_iff' (measurableSet_of_mem_mInfty hF)]
        have h0 : μ (S ∩ F) = 0 := hS_null F hF
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx hxF hxS
        exact hx ⟨hxS, hxF⟩
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg (linftyRestrictIndicator S hS_meas f)),
        ae_restrict_of_ae (coeFn_linftyRestrictIndicator S hS_meas f), h_not]
        with x h1 h2 h3
      change n x = 0
      rw [h1, Pi.neg_apply, h2, indicator_of_notMem h3, neg_zero]
    have hmk_eq : toLinftyQt (𝕜 := 𝕜) f = toLinftyQt (𝕜 := 𝕜) (f + n) := by
      rw [map_add, (toLinftyQt_eq_zero_iff (𝕜 := 𝕜)).mpr hn_mem, add_zero]
    calc ‖toLinftyQt (𝕜 := 𝕜) f‖
        = ‖toLinftyQt (𝕜 := 𝕜) (f + n)‖ := by rw [hmk_eq]
      _ ≤ ‖f + n‖ := Submodule.Quotient.norm_mk_le (linftyNullSubmodule 𝕜 E μ) (f + n)
      _ = ‖linftyRestrictIndicator Sᶜ hS_meas.compl f‖ := by
        congr 1
        apply Lp.ext
        filter_upwards [Lp.coeFn_add f n, Lp.coeFn_neg (linftyRestrictIndicator S hS_meas f),
          coeFn_linftyRestrictIndicator S hS_meas f,
          coeFn_linftyRestrictIndicator Sᶜ hS_meas.compl f] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3, h4]
        by_cases hx : x ∈ S <;> simp [hx]
      _ ≤ c := by
        rw [Lp.norm_def]
        refine ENNReal.toReal_le_of_le_ofReal hc_nonneg ?_
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
        refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        filter_upwards [coeFn_linftyRestrictIndicator Sᶜ hS_meas.compl f, hf'_ae] with x h1 h2
        rw [h1, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hx : x ∈ Sᶜ
        · rw [indicator_of_mem hx, h2]
          exact not_lt.mp hx
        · rw [indicator_of_notMem hx, norm_zero]
          exact hc_nonneg
  · refine ciSup_le fun s ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨m, hm_eq, hm_lt⟩ := Submodule.Quotient.norm_mk_lt (toLinftyQt (𝕜 := 𝕜) f) hε
    have hsub : m - f ∈ linftyNullSubmodule 𝕜 E μ :=
      (Submodule.Quotient.eq (linftyNullSubmodule 𝕜 E μ)).mp hm_eq
    have h0 : linftyRestrictIndicator s.1 (measurableSet_of_mem_mInfty s.2) (m - f) = 0 :=
      (mem_linftyNullSubmodule_iff_indicator_eq_zero.mp hsub) s.1 s.2
    have h_eq : linftyRestrictIndicator s.1 (measurableSet_of_mem_mInfty s.2) m =
        linftyRestrictIndicator s.1 (measurableSet_of_mem_mInfty s.2) f := by
      have : m = (m - f) + f := (sub_add_cancel m f).symm
      conv_lhs => rw [this, linftyRestrictIndicator_add, h0, zero_add]
    rw [← h_eq]
    exact (norm_linftyRestrictIndicator_le s.1 (measurableSet_of_mem_mInfty s.2) m).trans_lt hm_lt

variable (𝕜 E) in
/-- The submodule of `X →ₘ[μ] E` consisting of functions vanishing almost everywhere on every
$s \in \mathscr{M}_\infty$. -/
def aeEqFunNullSubmodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure X) : Submodule 𝕜 (X →ₘ[μ] E) where
  carrier := {f : X →ₘ[μ] E | ∀ s ∈ MInfty μ, (f : X → E) =ᵐ[μ.restrict s] 0}
  zero_mem' _ _ := ae_restrict_of_ae AEEqFun.coeFn_zero
  add_mem' {f g} hf hg s hs := by
    filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_add f g), hf s hs, hg s hs]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]
  smul_mem' c f hf s hs := by
    filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_smul c f), hf s hs] with x h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]

variable (𝕜 E) in
/-- The ambient vector space of $\AC$-equivalence classes of measurable functions on $X$. -/
abbrev AEEqFunQt [NormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure X) : Type _ :=
  (X →ₘ[μ] E) ⧸ aeEqFunNullSubmodule 𝕜 E μ

/-- Canonical linear map from $L^p(X, \mu)$ into the ambient space of $\AC$-equivalence classes. -/
def lpToAEEqFunQt [NormedField 𝕜] [NormedSpace 𝕜 E] (p : ℝ≥0∞) :
    Lp E p μ →ₗ[𝕜] AEEqFunQt 𝕜 E μ where
  toFun f := (aeEqFunNullSubmodule 𝕜 E μ).mkQ (f : X →ₘ[μ] E)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- As stated in `main.tex:95`, for $1 \le p < \infty$, the $\AC$-equivalence classes of $L^p$
functions are identified injectively with the usual a.e.-equivalence classes in $L^p$. -/
theorem lpToAEEqFunQt_injective [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    Function.Injective (lpToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ) p) := by
  intro f g hfg
  apply Lp.ext
  rw [← finiteMeasureAEEq_iff_ae_eq_of_memLp hp0 hptop (Lp.memLp f) (Lp.memLp g)]
  have hsub : (f : X →ₘ[μ] E) - (g : X →ₘ[μ] E) ∈ aeEqFunNullSubmodule 𝕜 E μ :=
    (Submodule.Quotient.eq (aeEqFunNullSubmodule 𝕜 E μ)).mp hfg
  intro s hs
  filter_upwards [hsub s hs, ae_restrict_of_ae (AEEqFun.coeFn_sub (f : X →ₘ[μ] E) g)]
    with x hx1 hx2
  exact sub_eq_zero.mp (by rw [← Pi.sub_apply, ← hx2, hx1, Pi.zero_apply])

/-- Canonical injective linear map from $L^\infty_{qt}$ into the ambient space of
$\AC$-equivalence classes. -/
def linftyQtToAEEqFunQt [NormedField 𝕜] [NormedSpace 𝕜 E] :
    LinftyQt 𝕜 E μ →ₗ[𝕜] AEEqFunQt 𝕜 E μ :=
  Submodule.liftQ (linftyNullSubmodule 𝕜 E μ)
    (lpToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ) ∞)
    (fun _ hf ↦ (Submodule.Quotient.mk_eq_zero _).mpr hf)

@[simp]
theorem linftyQtToAEEqFunQt_mk [NormedField 𝕜] [NormedSpace 𝕜 E] (f : Lp E ∞ μ) :
    linftyQtToAEEqFunQt (toLinftyQt (𝕜 := 𝕜) f) = lpToAEEqFunQt ∞ f := by rfl

theorem linftyQtToAEEqFunQt_injective [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Function.Injective (linftyQtToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ)) := by
  intro q1 q2 hq
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q2
  change toLinftyQt (𝕜 := 𝕜) f = toLinftyQt (𝕜 := 𝕜) g
  rw [toLinftyQt_eq_iff]
  have hsub : (f : X →ₘ[μ] E) - (g : X →ₘ[μ] E) ∈ aeEqFunNullSubmodule 𝕜 E μ :=
    (Submodule.Quotient.eq (aeEqFunNullSubmodule 𝕜 E μ)).mp hq
  intro s hs
  filter_upwards [hsub s hs, ae_restrict_of_ae (AEEqFun.coeFn_sub (f : X →ₘ[μ] E) g)]
    with x hx1 hx2
  exact sub_eq_zero.mp (by rw [← Pi.sub_apply, ← hx2, hx1, Pi.zero_apply])

variable (𝕜 E) in
/-- Set-theoretic inclusion $L^p \subset L^\infty_{qt}$ inside the space of $\AC$-equivalence
classes (`main.tex:102, 119-126`). -/
def LpSubLinftyQt [NormedField 𝕜] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) (μ : Measure X) : Prop :=
  LinearMap.range (lpToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ) p) ≤
    LinearMap.range (linftyQtToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ))

theorem lpSubLinftyQt_def [NormedField 𝕜] [NormedSpace 𝕜 E] (p : ℝ≥0∞) :
    LpSubLinftyQt 𝕜 E p μ ↔
      LinearMap.range (lpToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ) p) ≤
        LinearMap.range (linftyQtToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ)) := Iff.rfl

variable (𝕜 E) in
/-- Set-theoretic inclusion $L^\infty_{qt} \subset L^p$ inside the space of $\AC$-equivalence
classes (`main.tex:103, 108-115`). -/
def LinftyQtSubLp [NormedField 𝕜] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) (μ : Measure X) : Prop :=
  LinearMap.range (linftyQtToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ)) ≤
    LinearMap.range (lpToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ) p)

theorem linftyQtSubLp_def [NormedField 𝕜] [NormedSpace 𝕜 E] (p : ℝ≥0∞) :
    LinftyQtSubLp 𝕜 E p μ ↔
      LinearMap.range (linftyQtToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ)) ≤
        LinearMap.range (lpToAEEqFunQt (𝕜 := 𝕜) (E := E) (μ := μ) p) := Iff.rfl

end QuotientLinfty

/-! ### The Space $C_0$ (Section 3 Definition) -/

section SpaceC0

variable [NormedAddCommGroup E] {μ : Measure X}

/-- Predicate stating that an element $f \in L^\infty(X, \mu)$ belongs to $C_0$
(`main.tex:133-135`): for every $\epsilon > 0$, there is a set $s \in \mathscr{M}_\infty$ such
that $\|f \chi_{X \setminus s}\|_\infty < \epsilon$. -/
def MemC0 (μ : Measure X) (f : Lp E ∞ μ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Set X, ∃ hs : s ∈ MInfty μ,
    ‖linftyRestrictIndicator sᶜ (measurableSet_of_mem_mInfty hs).compl f‖ < ε

theorem memC0_def (f : Lp E ∞ μ) :
    MemC0 μ f ↔ ∀ ε : ℝ, 0 < ε → ∃ s : Set X, ∃ hs : s ∈ MInfty μ,
      ‖linftyRestrictIndicator sᶜ (measurableSet_of_mem_mInfty hs).compl f‖ < ε := Iff.rfl

variable (𝕜 E) in
/-- **Section 3 Definition** (`main.tex:133-135`):
$C_0 = \{f \in L^\infty : \forall \epsilon > 0, \exists s \in \mathscr{M}_\infty,
\|f \chi_{X \setminus s}\|_\infty < \epsilon\}$ as a submodule of $L^\infty(X, \mu)$. -/
def c0Submodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure X) : Submodule 𝕜 (Lp E ∞ μ) where
  carrier := {f : Lp E ∞ μ | MemC0 μ f}
  zero_mem' ε hε := by
    refine ⟨∅, empty_mem_mInfty μ, ?_⟩
    have h0 :
        linftyRestrictIndicator (∅ : Set X)ᶜ MeasurableSet.empty.compl (0 : Lp E ∞ μ) = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_linftyRestrictIndicator (∅ : Set X)ᶜ
          MeasurableSet.empty.compl (0 : Lp E ∞ μ),
        Lp.coeFn_zero E ∞ μ] with x h1 h2
      rw [h1]
      by_cases hx : x ∈ (∅ : Set X)ᶜ
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, h2, Pi.zero_apply]
    rwa [h0, norm_zero]
  add_mem' {f g} hf hg ε hε := by
    obtain ⟨E1, hE1, hf1⟩ := hf (ε / 2) (half_pos hε)
    obtain ⟨E2, hE2, hg2⟩ := hg (ε / 2) (half_pos hε)
    have hE12 : E1 ∪ E2 ∈ MInfty μ :=
      ⟨(measurableSet_of_mem_mInfty hE1).union (measurableSet_of_mem_mInfty hE2),
        (measure_union_le E1 E2).trans_lt
          (ENNReal.add_lt_top.mpr
            ⟨measure_lt_top_of_mem_mInfty hE1, measure_lt_top_of_mem_mInfty hE2⟩)⟩
    refine ⟨E1 ∪ E2, hE12, ?_⟩
    rw [linftyRestrictIndicator_add]
    have hle1 :
        ‖linftyRestrictIndicator (E1 ∪ E2)ᶜ (measurableSet_of_mem_mInfty hE12).compl f‖ ≤
          ‖linftyRestrictIndicator E1ᶜ (measurableSet_of_mem_mInfty hE1).compl f‖ := by
      rw [norm_linftyRestrictIndicator, norm_linftyRestrictIndicator]
      exact ENNReal.toReal_mono
        (((eLpNorm_mono_measure (⇑f) Measure.restrict_le_self).trans_lt
          (Lp.eLpNorm_lt_top f)).ne)
        (eLpNorm_mono_measure (⇑f)
          (Measure.restrict_mono (compl_subset_compl.mpr subset_union_left) le_rfl))
    have hle2 :
        ‖linftyRestrictIndicator (E1 ∪ E2)ᶜ (measurableSet_of_mem_mInfty hE12).compl g‖ ≤
          ‖linftyRestrictIndicator E2ᶜ (measurableSet_of_mem_mInfty hE2).compl g‖ := by
      rw [norm_linftyRestrictIndicator, norm_linftyRestrictIndicator]
      exact ENNReal.toReal_mono
        (((eLpNorm_mono_measure (⇑g) Measure.restrict_le_self).trans_lt
          (Lp.eLpNorm_lt_top g)).ne)
        (eLpNorm_mono_measure (⇑g)
          (Measure.restrict_mono (compl_subset_compl.mpr subset_union_right) le_rfl))
    calc ‖linftyRestrictIndicator (E1 ∪ E2)ᶜ (measurableSet_of_mem_mInfty hE12).compl f +
            linftyRestrictIndicator (E1 ∪ E2)ᶜ (measurableSet_of_mem_mInfty hE12).compl g‖
        ≤ ‖linftyRestrictIndicator (E1 ∪ E2)ᶜ (measurableSet_of_mem_mInfty hE12).compl f‖ +
            ‖linftyRestrictIndicator (E1 ∪ E2)ᶜ (measurableSet_of_mem_mInfty hE12).compl g‖ :=
          norm_add_le _ _
      _ ≤ ‖linftyRestrictIndicator E1ᶜ (measurableSet_of_mem_mInfty hE1).compl f‖ +
            ‖linftyRestrictIndicator E2ᶜ (measurableSet_of_mem_mInfty hE2).compl g‖ :=
          add_le_add hle1 hle2
      _ < ε / 2 + ε / 2 := add_lt_add hf1 hg2
      _ = ε := add_halves ε
  smul_mem' c f hf ε hε := by
    by_cases hc : ‖c‖ = 0
    · refine ⟨∅, empty_mem_mInfty μ, ?_⟩
      rw [linftyRestrictIndicator_smul, norm_smul, hc, zero_mul]
      exact hε
    · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
      obtain ⟨s, hs, hfs⟩ := hf (ε / ‖c‖) (div_pos hε hc_pos)
      refine ⟨s, hs, ?_⟩
      rw [linftyRestrictIndicator_smul, norm_smul]
      exact (lt_div_iff₀' hc_pos).mp hfs

@[simp]
theorem mem_c0Submodule_iff [NormedField 𝕜] [NormedSpace 𝕜 E] {f : Lp E ∞ μ} :
    f ∈ c0Submodule 𝕜 E μ ↔ MemC0 μ f := Iff.rfl

/-- As stated in `main.tex:137`, $C_0$ is a closed subspace of $(L^\infty, \|\cdot\|_\infty)$, so
$(C_0, \|\cdot\|_\infty)$ is a Banach space. -/
theorem isClosed_c0Submodule [NormedField 𝕜] [NormedSpace 𝕜 E] :
    IsClosed (c0Submodule 𝕜 E μ : Set (Lp E ∞ μ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu huf ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huf (ε / 2) (half_pos hε)
  have hfN : ‖f - u N‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hN N le_rfl
  obtain ⟨s, hs, hgs⟩ := hu N (ε / 2) (half_pos hε)
  refine ⟨s, hs, ?_⟩
  have hsplit : f = (f - u N) + u N := (sub_add_cancel f (u N)).symm
  rw [hsplit, linftyRestrictIndicator_add]
  have h1 :
      ‖linftyRestrictIndicator sᶜ (measurableSet_of_mem_mInfty hs).compl (f - u N)‖ < ε / 2 :=
    (norm_linftyRestrictIndicator_le sᶜ (measurableSet_of_mem_mInfty hs).compl (f - u N)).trans_lt
      hfN
  calc ‖linftyRestrictIndicator sᶜ (measurableSet_of_mem_mInfty hs).compl (f - u N) +
          linftyRestrictIndicator sᶜ (measurableSet_of_mem_mInfty hs).compl (u N)‖
      ≤ ‖linftyRestrictIndicator sᶜ (measurableSet_of_mem_mInfty hs).compl (f - u N)‖ +
          ‖linftyRestrictIndicator sᶜ (measurableSet_of_mem_mInfty hs).compl (u N)‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 hgs
    _ = ε := add_halves ε

instance instIsClosedC0Submodule [NormedField 𝕜] [NormedSpace 𝕜 E] :
    IsClosed (c0Submodule 𝕜 E μ : Set (Lp E ∞ μ)) :=
  isClosed_c0Submodule

variable (E) in
/-- $C_0$ viewed as an `AddSubgroup (X →ₘ[μ] E)` inside the ambient space of a.e.-equivalence
classes on $X$, parallel to `MeasureTheory.Lp E p μ : AddSubgroup (X →ₘ[μ] E)` (`main.tex:129,
137`). -/
noncomputable def c0AddSubgroup [NormedSpace ℝ E] (μ : Measure X) :
    AddSubgroup (X →ₘ[μ] E) :=
  (c0Submodule ℝ E μ).toAddSubgroup.map (Lp E ∞ μ).subtype

@[simp]
theorem mem_c0AddSubgroup_iff [NormedSpace ℝ E] {f : X →ₘ[μ] E} :
    f ∈ c0AddSubgroup E μ ↔ ∃ hf : f ∈ Lp E ∞ μ, MemC0 μ ⟨f, hf⟩ := by
  change f ∈ (c0Submodule ℝ E μ).toAddSubgroup.map (Lp E ∞ μ).subtype ↔ _
  simp

theorem c0AddSubgroup_le_lp_top [NormedSpace ℝ E] : c0AddSubgroup E μ ≤ Lp E ∞ μ := by
  intro f hf
  obtain ⟨hf_lp, _⟩ := (mem_c0AddSubgroup_iff (E := E) (μ := μ)).mp hf
  exact hf_lp

end SpaceC0

end Papers.arxiv_1910_00422
