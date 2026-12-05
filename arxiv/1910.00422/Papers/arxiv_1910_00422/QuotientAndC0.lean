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

public import Papers.arxiv_1910_00422.Defs
import all Papers.arxiv_1910_00422.Defs

/-!
# Quotient Space $L^\infty_{qt}$ and $C_0$ Inclusion Theorems

This module formalizes the second half of Section 3 (`L^\infty` case, `main.tex:95-129`) and all of
Section 4 (`The space C_0`, `main.tex:131-158`) of C. Ganesa Moorthy, *Lebesgue Spaces and
Inclusion Relation* (`arXiv:1910.00422v1`):

* **Lemma 2.3** (`lem2_3a_continuous_inclusion_lp_linftyQt` and
  `lem2_3b_continuous_inclusion_linftyQt_lp`): set-theoretic inclusion $L^p \subset L^\infty_{qt}$
  or $L^\infty_{qt} \subset L^p$ ($1 \le p < \infty$) implies continuity of the corresponding
  inclusion map via the closed graph theorem.
* **Theorem 2.4** (`thm2_4_tfae` and `thm2_4_iff`): $L^p \supset L^\infty_{qt}$ holds for some
  (equivalently, all) $p \in [1, \infty)$ if and only if $\sup_{E \in \mathscr{M}_\infty} \mu(E) <
  \infty$.
* **Theorem 2.5** (`lpSubLinftyQt_iff_lp_le_linfty`, `thm2_5_tfae`, and `thm2_5_iff`):
  $L^p \subset L^\infty_{qt}$ holds for some (equivalently, all) $p \in [1, \infty)$ if and only if
  $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$.
* **Section 4 ($C_0$ inclusions)**: the isometric embedding `c0ToLinftyQt` of $C_0$ into
  $L^\infty_{qt}$, **Theorem 3.2** (`thm3_2_c0_subset_lp_tfae` and `thm3_2_c0_subset_lp_iff`)
  characterizing $L^p \supset C_0$, and **Theorem 3.3** (`thm3_3_lp_subset_c0_tfae` and
  `thm3_3_lp_subset_c0_iff`) characterizing $L^p \subset C_0$.

## Main declarations

* `Papers.arxiv_1910_00422.lpToLinftyQtInclusion`
* `Papers.arxiv_1910_00422.lem2_3a_continuous_inclusion_lp_linftyQt`
* `Papers.arxiv_1910_00422.linftyQtToLpInclusion`
* `Papers.arxiv_1910_00422.lem2_3b_continuous_inclusion_linftyQt_lp`
* `Papers.arxiv_1910_00422.thm2_4_tfae`
* `Papers.arxiv_1910_00422.thm2_4_iff`
* `Papers.arxiv_1910_00422.lpSubLinftyQt_iff_lp_le_linfty`
* `Papers.arxiv_1910_00422.thm2_5_tfae`
* `Papers.arxiv_1910_00422.thm2_5_iff`
* `Papers.arxiv_1910_00422.c0ToLinftyQt`
* `Papers.arxiv_1910_00422.thm3_2_c0_subset_lp_tfae`
* `Papers.arxiv_1910_00422.thm3_2_c0_subset_lp_iff`
* `Papers.arxiv_1910_00422.thm3_3_lp_subset_c0_tfae`
* `Papers.arxiv_1910_00422.thm3_3_lp_subset_c0_iff`

## Source correspondence

* `main.tex:99-105`: Lemma 2.3(a) and (b).
* `main.tex:108-116`: Theorem 2.4.
* `main.tex:119-126`: $L^\infty_{qt} \supset L^p \iff L^\infty \supset L^p$ and
  Theorem 2.5.
* `main.tex:139-147`: Theorem 3.2 (unlabeled theorem in Section 4).
* `main.tex:150-157`: Theorem 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1910_00422

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {X 𝕜 E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

/-! ### Measure-Theoretic and Quotient Helpers -/

/-- Almost everywhere pointwise bound $\|g(x)\| \le \|g\|_\infty$ for $g \in L^\infty(X, \mu)$. -/
theorem ae_norm_le_norm_lp_top (g : Lp E ∞ μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := by
  have hae : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact ae_le_eLpNormEssSup
  have hfin : eLpNorm g ∞ μ ≠ ∞ := Lp.eLpNorm_ne_top g
  filter_upwards [hae] with x hx
  rw [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm]
  exact hx

/-- Markov-Chebyshev finite-measure superlevel set for $f \in L^p(X, \mu)$ ($0 < p < \infty$):
for any $c > 0$, the measurable superlevel set $\{x : c \le \|f'(x)\|\}$ of the strongly measurable
representative $f'$ belongs to $\mathscr{M}_\infty$. -/
theorem superlevel_mk_mem_mInfty {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (f : Lp E p μ) {c : ℝ} (hc : 0 < c) :
    {x : X | c ≤ ‖(Lp.aestronglyMeasurable f).mk f x‖} ∈ MInfty μ := by
  set f' := (Lp.aestronglyMeasurable f).mk f
  have hf'_ae : (f : X → E) =ᵐ[μ] f' := (Lp.aestronglyMeasurable f).ae_eq_mk
  set S := {x : X | c ≤ ‖f' x‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.norm.measurable
  rw [mem_mInfty_iff]
  refine ⟨hS_meas, ?_⟩
  have h_markov :=
    mul_meas_ge_le_pow_eLpNorm' μ hp0 hptop (ENNReal.ofReal c) (f := (f : X → E))
  have hc_pos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  have h_ne0 : ENNReal.ofReal c ^ p.toReal ≠ 0 :=
    (ENNReal.rpow_pos hc_pos ENNReal.ofReal_ne_top).ne'
  have h_lt : eLpNorm (f : X → E) p μ ^ p.toReal < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (Lp.eLpNorm_ne_top f)
  have h_eq_meas : μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} = μ S := by
    refine measure_congr (hf'_ae.mono fun x hx ↦ ?_)
    simp only [S, mem_ofPred_eq, hx, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)
  rcases ENNReal.mul_lt_top_iff.mp (h_markov.trans_lt h_lt) with ⟨_, hfin⟩ | h0 | h0
  · rwa [← h_eq_meas]
  · exact (h_ne0 h0).elim
  · rw [← h_eq_meas, h0]
    exact ENNReal.zero_lt_top

/-- Union closure for $\mathscr{M}_\infty$. -/
theorem union_mem_mInfty {s t : Set X} (hs : s ∈ MInfty μ) (ht : t ∈ MInfty μ) :
    s ∪ t ∈ MInfty μ := by
  rw [mem_mInfty_iff] at hs ht ⊢
  exact ⟨hs.1.union ht.1, (measure_union_le s t).trans_lt (ENNReal.add_lt_top.mpr ⟨hs.2, ht.2⟩)⟩

/-- Subtraction compatibility for `linftyRestrictIndicator`. -/
theorem linftyRestrictIndicator_sub (s : Set X) (hs : MeasurableSet s) (f g : Lp E ∞ μ) :
    linftyRestrictIndicator s hs (f - g) =
      linftyRestrictIndicator s hs f - linftyRestrictIndicator s hs g := by
  apply eq_sub_of_add_eq
  rw [← linftyRestrictIndicator_add, sub_add_cancel]

/-- The quotient projection `toLinftyQt` is surjective. -/
theorem toLinftyQt_surjective [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Function.Surjective (toLinftyQt (𝕜 := 𝕜) (E := E) (μ := μ)) :=
  Submodule.Quotient.mk_surjective (linftyNullSubmodule 𝕜 E μ)

/-- Equality of $\AC$-equivalence classes in `AEEqFunQt` between $g \in L^\infty$ and $f \in L^p$
is equivalent to `FiniteMeasureAEEq μ g f`. -/
theorem linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} {g : Lp E ∞ μ} {f : Lp E p μ} :
    linftyQtToAEEqFunQt (toLinftyQt (𝕜 := 𝕜) g) = lpToAEEqFunQt (𝕜 := 𝕜) p f ↔
      FiniteMeasureAEEq μ (g : X → E) (f : X → E) := by
  change (aeEqFunNullSubmodule 𝕜 E μ).mkQ (g : X →ₘ[μ] E) =
    (aeEqFunNullSubmodule 𝕜 E μ).mkQ (f : X →ₘ[μ] E) ↔ _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, finiteMeasureAEEq_def]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · filter_upwards [h s hs, ae_restrict_of_ae (AEEqFun.coeFn_sub (g : X →ₘ[μ] E) f)]
      with x hx1 hx2
    exact sub_eq_zero.mp (by rw [← Pi.sub_apply, ← hx2, hx1, Pi.zero_apply])
  · filter_upwards [h s hs, ae_restrict_of_ae (AEEqFun.coeFn_sub (g : X →ₘ[μ] E) f)]
      with x hx1 hx2
    rw [hx2, Pi.sub_apply, hx1, sub_self, Pi.zero_apply]

/-- Independence of scalar field for the quotient space $L^\infty_{qt}$: changing scalars from
`𝕜₁` to `𝕜₂` preserves the quotient norm and yields an isometric equivalence. -/
private noncomputable def linftyQtIsometryEquiv (𝕜₁ 𝕜₂ : Type*)
    [NormedField 𝕜₁] [NormedSpace 𝕜₁ E] [NormedField 𝕜₂] [NormedSpace 𝕜₂ E] :
    LinftyQt 𝕜₁ E μ ≃ᵢ LinftyQt 𝕜₂ E μ where
  toFun := Quotient.map' id fun _ _ h ↦ h
  invFun := Quotient.map' id fun _ _ h ↦ h
  left_inv q := by
    obtain ⟨f, rfl⟩ := toLinftyQt_surjective q
    rfl
  right_inv q := by
    obtain ⟨f, rfl⟩ := toLinftyQt_surjective q
    rfl
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro q1 q2
    obtain ⟨f, rfl⟩ := toLinftyQt_surjective q1
    obtain ⟨g, rfl⟩ := toLinftyQt_surjective q2
    change dist (toLinftyQt (𝕜 := 𝕜₂) f) (toLinftyQt (𝕜 := 𝕜₂) g) =
      dist (toLinftyQt (𝕜 := 𝕜₁) f) (toLinftyQt (𝕜 := 𝕜₁) g)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub,
      linftyQt_norm_mk_eq_iSup, linftyQt_norm_mk_eq_iSup]

@[simp]
private theorem linftyQtIsometryEquiv_mk (𝕜₁ 𝕜₂ : Type*)
    [NormedField 𝕜₁] [NormedSpace 𝕜₁ E] [NormedField 𝕜₂] [NormedSpace 𝕜₂ E]
    (f : Lp E ∞ μ) :
    linftyQtIsometryEquiv 𝕜₁ 𝕜₂ (toLinftyQt (𝕜 := 𝕜₁) f) = toLinftyQt (𝕜 := 𝕜₂) f := rfl

/-! ### Lemma 2.3: Continuity of Inclusion Maps for $L^\infty_{qt}$ -/

private theorem exists_linftyQt_of_lpSubLinftyQt [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (h : LpSubLinftyQt 𝕜 E p μ) (f : Lp E p μ) :
    ∃ q : LinftyQt 𝕜 E μ,
      linftyQtToAEEqFunQt q = lpToAEEqFunQt (𝕜 := 𝕜) p f :=
  (lpSubLinftyQt_def p).mp h ⟨f, rfl⟩

/-- The canonical linear inclusion map $I : L^p \to L^\infty_{qt}$ induced by the set-theoretic
inclusion $L^p \subset L^\infty_{qt}$ (`main.tex:102`). -/
noncomputable def lpToLinftyQtInclusion [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (h : LpSubLinftyQt 𝕜 E p μ) : Lp E p μ →ₗ[𝕜] LinftyQt 𝕜 E μ where
  toFun f := (exists_linftyQt_of_lpSubLinftyQt h f).choose
  map_add' f g := linftyQtToAEEqFunQt_injective (by
    rw [(exists_linftyQt_of_lpSubLinftyQt h (f + g)).choose_spec, map_add, map_add,
      (exists_linftyQt_of_lpSubLinftyQt h f).choose_spec,
      (exists_linftyQt_of_lpSubLinftyQt h g).choose_spec])
  map_smul' c f := linftyQtToAEEqFunQt_injective (by
    rw [(exists_linftyQt_of_lpSubLinftyQt h (c • f)).choose_spec, map_smul, map_smul,
      (exists_linftyQt_of_lpSubLinftyQt h f).choose_spec, RingHom.id_apply])

@[simp]
theorem linftyQtToAEEqFunQt_lpToLinftyQtInclusion [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (h : LpSubLinftyQt 𝕜 E p μ) (f : Lp E p μ) :
    linftyQtToAEEqFunQt (lpToLinftyQtInclusion h f) = lpToAEEqFunQt (𝕜 := 𝕜) p f :=
  (exists_linftyQt_of_lpSubLinftyQt h f).choose_spec

private theorem exists_lp_of_linftyQtSubLp [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (h : LinftyQtSubLp 𝕜 E p μ) (q : LinftyQt 𝕜 E μ) :
    ∃ f : Lp E p μ,
      lpToAEEqFunQt (𝕜 := 𝕜) p f = linftyQtToAEEqFunQt q :=
  (linftyQtSubLp_def p).mp h ⟨q, rfl⟩

/-- The canonical linear inclusion map $I : L^\infty_{qt} \to L^p$ induced by the set-theoretic
inclusion $L^\infty_{qt} \subset L^p$ for $0 < p < \infty$ (`main.tex:103`). -/
noncomputable def linftyQtToLpInclusion [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (h : LinftyQtSubLp 𝕜 E p μ) :
    LinftyQt 𝕜 E μ →ₗ[𝕜] Lp E p μ where
  toFun q := (exists_lp_of_linftyQtSubLp h q).choose
  map_add' q1 q2 := lpToAEEqFunQt_injective (𝕜 := 𝕜) hp0 hptop (by
    rw [(exists_lp_of_linftyQtSubLp h (q1 + q2)).choose_spec, map_add, map_add,
      (exists_lp_of_linftyQtSubLp h q1).choose_spec,
      (exists_lp_of_linftyQtSubLp h q2).choose_spec])
  map_smul' c q := lpToAEEqFunQt_injective (𝕜 := 𝕜) hp0 hptop (by
    rw [(exists_lp_of_linftyQtSubLp h (c • q)).choose_spec, map_smul, map_smul,
      (exists_lp_of_linftyQtSubLp h q).choose_spec, RingHom.id_apply])

@[simp]
theorem lpToAEEqFunQt_linftyQtToLpInclusion [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (h : LinftyQtSubLp 𝕜 E p μ)
    (q : LinftyQt 𝕜 E μ) :
    lpToAEEqFunQt (𝕜 := 𝕜) p (linftyQtToLpInclusion hp0 hptop h q) =
      linftyQtToAEEqFunQt q :=
  (exists_lp_of_linftyQtSubLp h q).choose_spec

/-- Scalar-independence of `LpSubLinftyQt 𝕜 E p μ`. -/
theorem lpSubLinftyQt_iff_forall [NormedField 𝕜] [NormedSpace 𝕜 E] {p : ℝ≥0∞} :
    LpSubLinftyQt 𝕜 E p μ ↔
      ∀ f : Lp E p μ, ∃ g : Lp E ∞ μ, FiniteMeasureAEEq μ (g : X → E) (f : X → E) := by
  rw [lpSubLinftyQt_def]
  refine ⟨fun h f ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := toLinftyQt_surjective q
    exact ⟨g, (linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff (𝕜 := 𝕜)).mp hq⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := h f
    exact ⟨toLinftyQt (𝕜 := 𝕜) g,
      (linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff (𝕜 := 𝕜)).mpr hg⟩

/-- Scalar-independence of `LinftyQtSubLp 𝕜 E p μ`. -/
theorem linftyQtSubLp_iff_forall [NormedField 𝕜] [NormedSpace 𝕜 E] {p : ℝ≥0∞} :
    LinftyQtSubLp 𝕜 E p μ ↔
      ∀ g : Lp E ∞ μ, ∃ f : Lp E p μ, FiniteMeasureAEEq μ (g : X → E) (f : X → E) := by
  rw [linftyQtSubLp_def]
  refine ⟨fun h g ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h ⟨toLinftyQt (𝕜 := 𝕜) g, rfl⟩
    exact ⟨f, (linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff (𝕜 := 𝕜)).mp hf.symm⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨g, rfl⟩ := toLinftyQt_surjective q
    obtain ⟨f, hf⟩ := h g
    exact ⟨f, ((linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff (𝕜 := 𝕜)).mpr hf).symm⟩

/-- Pointwise a.e. convergence on every $s \in \mathscr{M}_\infty$ for representatives of a
convergent sequence in $L^\infty_{qt}$, obtained via `linftyQt_norm_mk_eq_iSup` and Lemma 0.4. -/
private theorem ae_restrict_tendsto_of_tendsto_linftyQt [NormedField 𝕜] [NormedSpace 𝕜 E]
    {g : ℕ → Lp E ∞ μ} {g_lim : Lp E ∞ μ}
    (hlim : Tendsto (fun n ↦ toLinftyQt (𝕜 := 𝕜) (g n)) atTop (𝓝 (toLinftyQt (𝕜 := 𝕜) g_lim)))
    {s : Set X} (hs : s ∈ MInfty μ) :
    ∀ᵐ x ∂μ.restrict s, Tendsto (fun n ↦ g n x) atTop (𝓝 (g_lim x)) := by
  have hs_meas : MeasurableSet s := measurableSet_of_mem_mInfty hs
  have h_ind_lim :
      Tendsto (fun n ↦ linftyRestrictIndicator s hs_meas (g n)) atTop
        (𝓝 (linftyRestrictIndicator s hs_meas g_lim)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_qnorm :
        Tendsto (fun n ↦ ‖toLinftyQt (𝕜 := 𝕜) (g n) - toLinftyQt (𝕜 := 𝕜) g_lim‖)
          atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_qnorm
    rw [← linftyRestrictIndicator_sub, ← map_sub, linftyQt_norm_mk_eq_iSup]
    have h_bdd : BddAbove (range fun t : MInfty μ ↦
        ‖linftyRestrictIndicator t.1 (measurableSet_of_mem_mInfty t.2) (g n - g_lim)‖) := by
      refine ⟨‖g n - g_lim‖, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact norm_linftyRestrictIndicator_le t.1 (measurableSet_of_mem_mInfty t.2) (g n - g_lim)
    exact le_ciSup h_bdd ⟨s, hs⟩
  have hae := lem0_4_ae_tendsto_of_tendsto_Linfty h_ind_lim
  have hae_n : ∀ᵐ x ∂μ.restrict s, ∀ n : ℕ,
      linftyRestrictIndicator s hs_meas (g n) x = g n x := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_restrict_of_ae (coeFn_linftyRestrictIndicator s hs_meas (g n)),
      ae_restrict_mem hs_meas] with x hx1 hxs
    rw [hx1, indicator_of_mem hxs]
  filter_upwards [ae_restrict_of_ae hae, hae_n,
    ae_restrict_of_ae (coeFn_linftyRestrictIndicator s hs_meas g_lim),
    ae_restrict_mem hs_meas] with x h1 h2 h3 hxs
  simpa only [h2, h3, indicator_of_mem hxs] using h1

/-- **Lemma 2.3(a)** (`main.tex:99-102`, ): For $p \in [1, \infty)$, the
set-theoretic inclusion $L^p \subset L^\infty_{qt}$ implies that the inclusion map
$I : L^p \to L^\infty_{qt}$ is continuous. -/
theorem lem2_3a_continuous_inclusion_lp_linftyQt [CompleteSpace E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : LpSubLinftyQt 𝕜 E p μ) :
    Continuous (lpToLinftyQtInclusion h) := by
  have hR : LpSubLinftyQt ℝ E p μ :=
    (lpSubLinftyQt_iff_forall (𝕜 := ℝ)).mpr ((lpSubLinftyQt_iff_forall (𝕜 := 𝕜)).mp h)
  have hcontR : Continuous (lpToLinftyQtInclusion hR) := by
    refine LinearMap.continuous_of_seq_closed_graph (lpToLinftyQtInclusion hR)
      fun u f q huf huq ↦ ?_
    obtain ⟨g_lim, rfl⟩ := toLinftyQt_surjective q
    have h_surj : ∀ n : ℕ, ∃ g : Lp E ∞ μ,
        toLinftyQt (𝕜 := ℝ) g = lpToLinftyQtInclusion hR (u n) :=
      fun n ↦ toLinftyQt_surjective (lpToLinftyQtInclusion hR (u n))
    choose g hg using h_surj
    have huq' : Tendsto (fun n ↦ toLinftyQt (𝕜 := ℝ) (g n)) atTop
        (𝓝 (toLinftyQt (𝕜 := ℝ) g_lim)) := by
      simpa only [Function.comp_def, hg] using huq
    obtain ⟨φ, hφ, hφ_ae⟩ := lem0_3_subseq_ae_tendsto_of_tendsto_Lp huf
    apply linftyQtToAEEqFunQt_injective
    rw [linftyQtToAEEqFunQt_lpToLinftyQtInclusion,
      linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff, finiteMeasureAEEq_def]
    intro s hs
    have hg_ae := ae_restrict_tendsto_of_tendsto_linftyQt huq' hs
    have hgu_ae : ∀ᵐ x ∂μ.restrict s, ∀ n : ℕ, g n x = u n x := by
      rw [ae_all_iff]
      intro n
      have h_eq := linftyQtToAEEqFunQt_lpToLinftyQtInclusion hR (u n)
      rw [← hg n, linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff] at h_eq
      exact h_eq s hs
    filter_upwards [ae_restrict_of_ae hφ_ae, hg_ae, hgu_ae] with x hxf hxg hxgu
    have hxg_sub : Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (g_lim x)) := by
      simpa only [Function.comp_def, hxgu] using hxg.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique hxg_sub hxf
  have h_eq : (lpToLinftyQtInclusion h : Lp E p μ → LinftyQt 𝕜 E μ) =
      (linftyQtIsometryEquiv ℝ 𝕜) ∘ (lpToLinftyQtInclusion hR) := by
    ext f
    obtain ⟨g, hg⟩ := toLinftyQt_surjective (lpToLinftyQtInclusion hR f)
    have h1 : lpToLinftyQtInclusion hR f = toLinftyQt (𝕜 := ℝ) g := hg.symm
    rw [Function.comp_apply, h1, linftyQtIsometryEquiv_mk]
    apply linftyQtToAEEqFunQt_injective
    rw [linftyQtToAEEqFunQt_lpToLinftyQtInclusion]
    symm
    rw [linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff]
    have h2 := linftyQtToAEEqFunQt_lpToLinftyQtInclusion hR f
    rw [h1, linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff] at h2
    exact h2
  rw [h_eq]
  exact (linftyQtIsometryEquiv ℝ 𝕜).continuous.comp hcontR

/-- **Lemma 2.3(b)** (`main.tex:99-105`, ): For $p \in [1, \infty)$, the
set-theoretic inclusion $L^\infty_{qt} \subset L^p$ implies that the inclusion map
$I : L^\infty_{qt} \to L^p$ is continuous. -/
theorem lem2_3b_continuous_inclusion_linftyQt_lp [CompleteSpace E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (h : LinftyQtSubLp 𝕜 E p μ) :
    Continuous (linftyQtToLpInclusion hp0 hptop h) := by
  have hR : LinftyQtSubLp ℝ E p μ :=
    (linftyQtSubLp_iff_forall (𝕜 := ℝ)).mpr ((linftyQtSubLp_iff_forall (𝕜 := 𝕜)).mp h)
  have hcontR : Continuous (linftyQtToLpInclusion hp0 hptop hR) := by
    refine LinearMap.continuous_of_seq_closed_graph (linftyQtToLpInclusion hp0 hptop hR)
      fun u q f huq huf ↦ ?_
    obtain ⟨g_lim, rfl⟩ := toLinftyQt_surjective q
    have h_surj : ∀ n : ℕ, ∃ g : Lp E ∞ μ, toLinftyQt (𝕜 := ℝ) g = u n :=
      fun n ↦ toLinftyQt_surjective (u n)
    choose g hg using h_surj
    have huq' : Tendsto (fun n ↦ toLinftyQt (𝕜 := ℝ) (g n)) atTop
        (𝓝 (toLinftyQt (𝕜 := ℝ) g_lim)) := by
      simpa only [hg] using huq
    obtain ⟨φ, hφ, hφ_ae⟩ := lem0_3_subseq_ae_tendsto_of_tendsto_Lp huf
    apply lpToAEEqFunQt_injective (𝕜 := ℝ) hp0 hptop
    rw [lpToAEEqFunQt_linftyQtToLpInclusion]
    symm
    rw [linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff, finiteMeasureAEEq_def]
    intro s hs
    have hg_ae := ae_restrict_tendsto_of_tendsto_linftyQt huq' hs
    have hgu_ae : ∀ᵐ x ∂μ.restrict s, ∀ n : ℕ,
        g n x = linftyQtToLpInclusion hp0 hptop hR (u n) x := by
      rw [ae_all_iff]
      intro n
      have h_eq :=
        (lpToAEEqFunQt_linftyQtToLpInclusion hp0 hptop hR (toLinftyQt (𝕜 := ℝ) (g n))).symm
      rw [linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff] at h_eq
      rw [← hg n]
      exact h_eq s hs
    filter_upwards [ae_restrict_of_ae hφ_ae, hg_ae, hgu_ae] with x hxf hxg hxgu
    have hxg_sub :
        Tendsto (fun k ↦ linftyQtToLpInclusion hp0 hptop hR (u (φ k)) x)
          atTop (𝓝 (g_lim x)) := by
      simpa only [Function.comp_def, hxgu] using hxg.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique hxg_sub hxf
  have h_eq : (linftyQtToLpInclusion hp0 hptop h : LinftyQt 𝕜 E μ → Lp E p μ) =
      (linftyQtToLpInclusion hp0 hptop hR) ∘ (linftyQtIsometryEquiv 𝕜 ℝ) := by
    funext q
    obtain ⟨g, rfl⟩ := toLinftyQt_surjective q
    rw [Function.comp_apply, linftyQtIsometryEquiv_mk]
    apply lpToAEEqFunQt_injective (𝕜 := ℝ) hp0 hptop
    rw [lpToAEEqFunQt_linftyQtToLpInclusion]
    symm
    rw [linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff]
    have h2 := (lpToAEEqFunQt_linftyQtToLpInclusion hp0 hptop h
      (toLinftyQt (𝕜 := 𝕜) g)).symm
    rw [linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff] at h2
    exact h2
  rw [h_eq]
  exact hcontR.comp (linftyQtIsometryEquiv 𝕜 ℝ).continuous

/-! ### Theorem 2.4: Equivalence for $L^p \supset L^\infty_{qt}$ -/

/-- Helper deducing $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$ from a uniform $L^p$ norm
bound $\|v \chi_s\|_p \le \|v\| k$ on finite-measure indicators (`main.tex:116, 147`). -/
private theorem iSup_mInfty_lt_top_of_indicator_norm_bound
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {v : E} (hv : v ≠ 0) {k : ℝ}
    (h_ind : ∀ (s : Set X) (hs_meas : MeasurableSet s) (hs_fin : μ s ≠ ∞),
      μ s ≠ 0 → ‖indicatorConstLp p hs_meas hs_fin v‖ ≤ ‖v‖ * k) :
    (⨆ s ∈ MInfty μ, μ s) < ∞ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h_bound : (⨆ s ∈ MInfty μ, μ s) ≤ ENNReal.ofReal (k ^ p.toReal) := by
    refine iSup₂_le fun s hs ↦ ?_
    have hs_meas : MeasurableSet s := measurableSet_of_mem_mInfty hs
    have hs_fin : μ s ≠ ∞ := (measure_lt_top_of_mem_mInfty hs).ne
    by_cases hμ0 : μ s = 0
    · simp [hμ0]
    · have h_ineq := h_ind s hs_meas hs_fin hμ0
      rw [norm_indicatorConstLp hp0 hptop] at h_ineq
      have h_rpow : (μ.real s) ^ (1 / p.toReal) ≤ k :=
        le_of_mul_le_mul_left h_ineq hv_pos
      have h_real : μ.real s ≤ k ^ p.toReal := by
        have h1 := Real.rpow_le_rpow (by positivity) h_rpow hp_pos.le
        rwa [← Real.rpow_mul (by positivity : 0 ≤ μ.real s), one_div_mul_cancel hp_pos.ne',
          Real.rpow_one] at h1
      rw [← ENNReal.ofReal_toReal hs_fin]
      exact ENNReal.ofReal_le_ofReal h_real
  exact h_bound.trans_lt ENNReal.ofReal_lt_top

/-- **Theorem 2.4, $(i) \Rightarrow (ii)$** (`main.tex:116`): If $L^p \supset L^\infty_{qt}$ for
some $p \in [1, \infty)$ (on a nontrivial Banach space $E$), then
$\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$. -/
theorem thm2_4_i_imp_ii [CompleteSpace E] [Nontrivial E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞) (h : LinftyQtSubLp 𝕜 E p μ) :
    (⨆ s ∈ MInfty μ, μ s) < ∞ := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  have hR : LinftyQtSubLp ℝ E p μ :=
    (linftyQtSubLp_iff_forall (𝕜 := ℝ)).mpr ((linftyQtSubLp_iff_forall (𝕜 := 𝕜)).mp h)
  let L : LinftyQt ℝ E μ →L[ℝ] Lp E p μ :=
    { toLinearMap := linftyQtToLpInclusion hp0 hptop hR
      cont := lem2_3b_continuous_inclusion_linftyQt_lp hp0 hptop hR }
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine iSup_mInfty_lt_top_of_indicator_norm_bound hp0 hptop hv (k := max ‖L‖ 1)
    fun s hs_meas hs_fin hμ0 ↦ ?_
  let ind_top := indicatorConstLp ∞ hs_meas hs_fin v
  let ind_p := indicatorConstLp p hs_meas hs_fin v
  have hL_ind : L (toLinftyQt (𝕜 := ℝ) ind_top) = ind_p := by
    apply lpToAEEqFunQt_injective (𝕜 := ℝ) hp0 hptop
    change lpToAEEqFunQt (𝕜 := ℝ) p (linftyQtToLpInclusion hp0 hptop hR
      (toLinftyQt (𝕜 := ℝ) ind_top)) = lpToAEEqFunQt (𝕜 := ℝ) p ind_p
    rw [lpToAEEqFunQt_linftyQtToLpInclusion,
      linftyQtToAEEqFunQt_mk_eq_lpToAEEqFunQt_iff]
    exact FiniteMeasureAEEq.of_ae_eq (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)
  calc ‖ind_p‖
      = ‖L (toLinftyQt (𝕜 := ℝ) ind_top)‖ := by rw [hL_ind]
    _ ≤ ‖L‖ * ‖toLinftyQt (𝕜 := ℝ) ind_top‖ := L.le_opNorm _
    _ ≤ max ‖L‖ 1 * ‖ind_top‖ :=
        mul_le_mul (le_max_left _ _) (Submodule.Quotient.norm_mk_le _ ind_top)
          (norm_nonneg _) (by positivity)
    _ = ‖v‖ * max ‖L‖ 1 := by rw [norm_indicatorConstLp_top hμ0, mul_comm]

/-- Maximizing union construction from `main.tex:116`: when
$M = \sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$, there exists $E_{max} \in \mathscr{M}_\infty$
with $\mu(E_{max}) = M$ such that $\mu((X \setminus E_{max}) \cap F) = 0$ for every
$F \in \mathscr{M}_\infty$. -/
theorem exists_max_mInfty_of_iSup_lt_top (hM : (⨆ s ∈ MInfty μ, μ s) < ∞) :
    ∃ Emax ∈ MInfty μ,
      μ Emax = (⨆ s ∈ MInfty μ, μ s) ∧ ∀ F ∈ MInfty μ, μ (Emaxᶜ ∩ F) = 0 := by
  set M := ⨆ s ∈ MInfty μ, μ s
  have h_approx : ∀ n : ℕ, ∃ t ∈ MInfty μ, M ≤ μ t + ((n + 1 : ℝ≥0∞)⁻¹) := by
    intro n
    by_cases hM0 : M = 0
    · exact ⟨∅, empty_mem_mInfty μ, by simp [hM0]⟩
    · have h_sub_lt : M - ((n + 1 : ℝ≥0∞)⁻¹) < M :=
        ENNReal.sub_lt_self hM.ne hM0 (ENNReal.inv_ne_zero.mpr (by simp))
      obtain ⟨t, ht1⟩ := lt_iSup_iff.mp h_sub_lt
      obtain ⟨ht, hlt⟩ := lt_iSup_iff.mp ht1
      exact ⟨t, ht, tsub_le_iff_right.mp hlt.le⟩
  choose t ht ht_ge using h_approx
  let s : ℕ → Set X := fun n ↦ Nat.rec (t 0) (fun k sk ↦ sk ∪ t (k + 1)) n
  have hs_mem : ∀ n : ℕ, s n ∈ MInfty μ := by
    intro n
    induction n with
    | zero => exact ht 0
    | succ k ih => exact union_mem_mInfty ih (ht (k + 1))
  have hs_mono : Monotone s :=
    monotone_nat_of_le_succ fun _ ↦ subset_union_left
  have ht_sub : ∀ n : ℕ, t n ⊆ s n := by
    intro n
    cases n with
    | zero => exact Subset.rfl
    | succ k => exact subset_union_right
  set Emax := ⋃ n : ℕ, s n
  have hE_meas : MeasurableSet Emax :=
    MeasurableSet.iUnion fun n ↦ measurableSet_of_mem_mInfty (hs_mem n)
  have hE_le : μ Emax ≤ M := by
    rw [hs_mono.measure_iUnion]
    exact iSup_le fun n ↦ le_iSup₂_of_le (s n) (hs_mem n) le_rfl
  have hE_mem : Emax ∈ MInfty μ :=
    (mem_mInfty_iff).mpr ⟨hE_meas, hE_le.trans_lt hM⟩
  have hM_le : M ≤ μ Emax := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by exact_mod_cast hε : (0 : ℝ) < ε)
    have h_inv_le : ((n + 1 : ℝ≥0∞)⁻¹) ≤ (ε : ℝ≥0∞) := by
      have hn' := ENNReal.ofReal_le_ofReal hn.le
      have h_lhs : ENNReal.ofReal (1 / ((n : ℝ) + 1)) = ((n + 1 : ℝ≥0∞)⁻¹) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [h_lhs, ENNReal.ofReal_coe_nnreal] at hn'
      exact hn'
    have ht_E : μ (t n) ≤ μ Emax :=
      measure_mono ((ht_sub n).trans (subset_iUnion s n))
    exact (ht_ge n).trans (add_le_add ht_E h_inv_le)
  have hE_eq : μ Emax = M := le_antisymm hE_le hM_le
  refine ⟨Emax, hE_mem, hE_eq, fun F hF ↦ ?_⟩
  have hEF : Emax ∪ F ∈ MInfty μ := union_mem_mInfty hE_mem hF
  have h_union_eq : Emax ∪ (Emaxᶜ ∩ F) = Emax ∪ F := by
    ext x
    by_cases hx : x ∈ Emax <;> simp [hx]
  have h_disj : Disjoint Emax (Emaxᶜ ∩ F) :=
    disjoint_compl_right.mono_right inter_subset_left
  have h_meas_inter : MeasurableSet (Emaxᶜ ∩ F) :=
    hE_meas.compl.inter (measurableSet_of_mem_mInfty hF)
  have h_add : μ Emax + μ (Emaxᶜ ∩ F) ≤ μ Emax + 0 := by
    rw [add_zero, ← measure_union h_disj h_meas_inter, h_union_eq, hE_eq]
    exact le_iSup₂_of_le (Emax ∪ F) hEF le_rfl
  exact nonpos_iff_eq_zero.mp
    ((ENNReal.add_le_add_iff_left (measure_lt_top_of_mem_mInfty hE_mem).ne).mp h_add)

/-- **Theorem 2.4, $(ii) \Rightarrow (iii)$** (`main.tex:116`): If
$\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$, then $L^p \supset L^\infty_{qt}$ for every
$p \in [1, \infty)$. -/
theorem thm2_4_ii_imp_iii [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hM : (⨆ s ∈ MInfty μ, μ s) < ∞) {p : ℝ≥0∞} :
    LinftyQtSubLp 𝕜 E p μ := by
  obtain ⟨Emax, hEmax, _, h_null⟩ := exists_max_mInfty_of_iSup_lt_top hM
  have hE_meas : MeasurableSet Emax := measurableSet_of_mem_mInfty hEmax
  have : Fact (μ Emax < ∞) := ⟨measure_lt_top_of_mem_mInfty hEmax⟩
  rw [linftyQtSubLp_iff_forall]
  intro f
  have hg_memLp : MemLp (Emax.indicator ⇑f) p μ :=
    (memLp_indicator_iff_restrict hE_meas.nullMeasurableSet).mpr
      (((Lp.memLp f).restrict Emax).mono_exponent le_top)
  refine ⟨hg_memLp.toLp (Emax.indicator ⇑f), fun F hF ↦ ?_⟩
  have h_not : ∀ᵐ x ∂μ.restrict F, x ∈ Emax := by
    rw [ae_restrict_iff' (measurableSet_of_mem_mInfty hF)]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h_null F hF)] with x hx hxF
    by_contra hxE
    exact hx ⟨hxE, hxF⟩
  filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp hg_memLp), h_not] with x hx1 hxE
  rw [hx1, indicator_of_mem hxE]

/-- **Theorem 2.4** (`main.tex:108-115`, , `List.TFAE` formulation):
The following are equivalent:
* (i) $L^p \supset L^\infty_{qt}$ for some $p \in [1, \infty)$;
* (ii) $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$;
* (iii) $L^p \supset L^\infty_{qt}$ for all $p \in [1, \infty)$. -/
theorem thm2_4_tfae [CompleteSpace E] [Nontrivial E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E] :
    List.TFAE
      [∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ LinftyQtSubLp 𝕜 E p μ,
       (⨆ s ∈ MInfty μ, μ s) < ∞,
       ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → LinftyQtSubLp 𝕜 E p μ] := by
  tfae_have 1 → 2
  | ⟨p, hp1, hptop, h⟩ =>
    have : Fact (1 ≤ p) := ⟨hp1⟩
    thm2_4_i_imp_ii hptop.ne h
  tfae_have 2 → 3
  | hM, p, _, _ => thm2_4_ii_imp_iii hM
  tfae_have 3 → 1
  | h => ⟨1, le_rfl, ENNReal.one_lt_top, h 1 le_rfl ENNReal.one_lt_top⟩
  tfae_finish

/-- **Theorem 2.4** (`main.tex:108-115`, , `Iff` formulation). -/
theorem thm2_4_iff [CompleteSpace E] [Nontrivial E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E] :
    (∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ LinftyQtSubLp 𝕜 E p μ) ↔
      (⨆ s ∈ MInfty μ, μ s) < ∞ ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → LinftyQtSubLp 𝕜 E p μ) := by
  refine ⟨fun ⟨p, hp1, hptop, h⟩ ↦ ?_, fun ⟨hM, _⟩ ↦ ?_⟩
  · have : Fact (1 ≤ p) := ⟨hp1⟩
    have hM : (⨆ s ∈ MInfty μ, μ s) < ∞ := thm2_4_i_imp_ii hptop.ne h
    exact ⟨hM, fun q _ _ ↦ thm2_4_ii_imp_iii hM⟩
  · exact ⟨1, le_rfl, ENNReal.one_lt_top, thm2_4_ii_imp_iii hM⟩

/-! ### Line 119 Equivalence and Theorem 2.5: Equivalence for $L^p \subset L^\infty_{qt}$ -/

/-- **Section 3 Equivalence** (`main.tex:119`): $L^\infty_{qt} \supset L^p$ if and only if
$L^\infty \supset L^p$, for any fixed $p \in [1, \infty)$ (and more generally $0 < p < \infty$). -/
theorem lpSubLinftyQt_iff_lp_le_linfty [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    LpSubLinftyQt 𝕜 E p μ ↔ Lp E p μ ≤ Lp E ∞ μ := by
  rw [lpSubLinftyQt_iff_forall]
  refine ⟨fun h f_ae hf_ae ↦ ?_, fun h f ↦ ?_⟩
  · let f : Lp E p μ := ⟨f_ae, hf_ae⟩
    obtain ⟨g, hfg⟩ := h f
    set f' := (Lp.aestronglyMeasurable f).mk f
    have hf'_ae : (f : X → E) =ᵐ[μ] f' := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hc : 0 < ‖g‖ + 1 := by
      have : 0 ≤ ‖g‖ := norm_nonneg g
      linarith
    have hS : {x : X | ‖g‖ + 1 ≤ ‖f' x‖} ∈ MInfty μ :=
      superlevel_mk_mem_mInfty hp0 hptop f hc
    have hS_meas : MeasurableSet {x : X | ‖g‖ + 1 ≤ ‖f' x‖} :=
      measurableSet_of_mem_mInfty hS
    have h_ae_bound : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g‖ + 1 := by
      filter_upwards [(ae_restrict_iff' hS_meas).mp (hfg _ hS),
        ae_norm_le_norm_lp_top g, hf'_ae] with x hxS hxg hxf'
      by_cases hx : x ∈ {x : X | ‖g‖ + 1 ≤ ‖f' x‖}
      · rw [← hxS hx]
        exact hxg.trans (by linarith)
      · rw [hxf']
        exact (not_le.mp hx).le
    rw [Lp.mem_Lp_iff_memLp]
    exact memLp_top_of_bound (Lp.aestronglyMeasurable f) (‖g‖ + 1) h_ae_bound
  · exact ⟨⟨f.1, h f.2⟩, FiniteMeasureAEEq.refl _⟩

/-- If $L^p \subset L^\infty$ for some $p \in [1, \infty)$ on a nontrivial Banach space $E$, then
$\inf_{E \in \mathscr{M}_0} \mu(E) > 0$ (`main.tex:67` Case (b), `main.tex:119, 129`). -/
theorem pos_iInf_mZero_of_lp_le_linfty [CompleteSpace E] [Nontrivial E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞) (h : Lp E p μ ≤ Lp E ∞ μ) :
    0 < ⨅ s ∈ MZero μ, μ s := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp1)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let L : Lp E p μ →L[ℝ] Lp E ∞ μ :=
    { toLinearMap := lpInclusion (𝕜 := ℝ) h
      cont := lem1_1_continuous_inclusion h }
  let k : ℝ := max ‖L‖ 1
  have hk_pos : 0 < k := lt_max_of_lt_right zero_lt_one
  have hL_le : ‖L‖ ≤ k := le_max_left _ _
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((k⁻¹) ^ p.toReal) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hk_pos) _)
  refine h_pos.trans_le (le_iInf₂ fun s hs ↦ ?_)
  rw [mem_mZero_iff] at hs
  by_cases hfin : μ s = ∞
  · simp [hfin]
  · let ind_p := indicatorConstLp p hs.1 hfin v
    let ind_top := indicatorConstLp ∞ hs.1 hfin v
    have hL_ind : L ind_p = ind_top := by
      apply Lp.ext
      exact (indicatorConstLp_coeFn (p := p) (hs := hs.1) (hμs := hfin) (c := v)).trans
        (indicatorConstLp_coeFn (p := ∞) (hs := hs.1) (hμs := hfin) (c := v)).symm
    have h_ineq : ‖v‖ * 1 ≤ ‖v‖ * (k * (μ.real s) ^ (1 / p.toReal)) := by
      calc ‖v‖ * 1
          = ‖ind_top‖ := by rw [mul_one, norm_indicatorConstLp_top hs.2.ne']
        _ = ‖L ind_p‖ := by rw [← hL_ind]
        _ ≤ ‖L‖ * ‖ind_p‖ := L.le_opNorm _
        _ ≤ k * ‖ind_p‖ := mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
        _ = ‖v‖ * (k * (μ.real s) ^ (1 / p.toReal)) := by
            rw [norm_indicatorConstLp hp0 hptop]
            ring
    have h1 : 1 ≤ k * (μ.real s) ^ (1 / p.toReal) :=
      le_of_mul_le_mul_left h_ineq hv_pos
    have h_inv : k⁻¹ ≤ (μ.real s) ^ (1 / p.toReal) :=
      (inv_le_iff_one_le_mul₀' hk_pos).mpr h1
    have h_real : (k⁻¹) ^ p.toReal ≤ μ.real s := by
      have h2 := Real.rpow_le_rpow (by positivity) h_inv hp_pos.le
      rwa [← Real.rpow_mul (by positivity : 0 ≤ μ.real s), one_div_mul_cancel hp_pos.ne',
        Real.rpow_one] at h2
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal h_real

/-- If $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$, then $L^p \subset L^\infty$ for every
$p \in [1, \infty)$ (and more generally $0 < p < \infty$, `main.tex:68`). -/
theorem lp_le_linfty_of_pos_iInf_mZero (hinf : 0 < ⨅ s ∈ MZero μ, μ s)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    Lp E p μ ≤ Lp E ∞ μ := by
  intro f_ae hf_ae
  let f : Lp E p μ := ⟨f_ae, hf_ae⟩
  set f' := (Lp.aestronglyMeasurable f).mk f
  have hf'_ae : (f : X → E) =ᵐ[μ] f' := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  set δ := min (⨅ s ∈ MZero μ, μ s) 1
  have hδ_pos : 0 < δ := lt_min hinf zero_lt_one
  have hδ_ne_top : δ ≠ ∞ := ((min_le_right _ 1).trans_lt ENNReal.one_lt_top).ne
  have hδ_real_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top
  set M := (eLpNorm (f : X → E) p μ ^ p.toReal).toReal
  let c : ℝ := max ((M + 1) / δ.toReal) 1 ^ (1 / p.toReal)
  have hc_ge_one : 1 ≤ c :=
    Real.one_le_rpow (le_max_right _ _) (by positivity)
  have hc_pow : (M + 1) / δ.toReal ≤ c ^ p.toReal := by
    have h1 : (max ((M + 1) / δ.toReal) 1) ^ (1 : ℝ) ≤ c ^ p.toReal := by
      dsimp [c]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne']
    rw [Real.rpow_one] at h1
    exact (le_max_left _ _).trans h1
  set S := {x : X | c ≤ ‖f' x‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.norm.measurable
  have hS_null : μ S = 0 := by
    by_contra hS_pos
    have hS_mZero : S ∈ MZero μ :=
      (mem_mZero_iff).mpr ⟨hS_meas, pos_iff_ne_zero.mpr hS_pos⟩
    have hδ_le : δ ≤ μ S := (min_le_left _ 1).trans (iInf₂_le S hS_mZero)
    have h_markov :=
      mul_meas_ge_le_pow_eLpNorm' μ hp0 hptop (ENNReal.ofReal c) (f := (f : X → E))
    have h_eq_meas : μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} = μ S := by
      refine measure_congr (hf'_ae.mono fun x hx ↦ ?_)
      simp only [S, mem_ofPred_eq, hx, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)
    rw [h_eq_meas] at h_markov
    have h_pow_fin : eLpNorm (f : X → E) p μ ^ p.toReal ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (Lp.eLpNorm_ne_top f)).ne
    have h_c_pow : ENNReal.ofReal (c ^ p.toReal) = ENNReal.ofReal c ^ p.toReal :=
      (ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hc_ge_one)).symm
    have h_lt : eLpNorm (f : X → E) p μ ^ p.toReal <
        ENNReal.ofReal c ^ p.toReal * μ S := by
      calc eLpNorm (f : X → E) p μ ^ p.toReal
          = ENNReal.ofReal M := (ENNReal.ofReal_toReal h_pow_fin).symm
        _ < ENNReal.ofReal (M + 1) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one M)
        _ = ENNReal.ofReal (((M + 1) / δ.toReal) * δ.toReal) := by
            rw [div_mul_cancel₀ _ hδ_real_pos.ne']
        _ ≤ ENNReal.ofReal (c ^ p.toReal * δ.toReal) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc_pow hδ_real_pos.le)
        _ = ENNReal.ofReal c ^ p.toReal * δ := by
            rw [ENNReal.ofReal_mul (by positivity), h_c_pow,
              ENNReal.ofReal_toReal hδ_ne_top]
        _ ≤ ENNReal.ofReal c ^ p.toReal * μ S :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
    exact (h_markov.trans_lt h_lt).false
  rw [Lp.mem_Lp_iff_memLp]
  refine memLp_top_of_bound (Lp.aestronglyMeasurable f) c ?_
  filter_upwards [hf'_ae, measure_eq_zero_iff_ae_notMem.mp hS_null] with x hx1 hx2
  rw [hx1]
  exact (not_le.mp hx2).le

/-- **Theorem 2.5** (`main.tex:120-126`, , `List.TFAE` formulation):
The following are equivalent:
* (i) $L^p \subset L^\infty_{qt}$ for some $p \in [1, \infty)$;
* (ii) $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$;
* (iii) $L^p \subset L^\infty_{qt}$ for all $p \in [1, \infty)$. -/
theorem thm2_5_tfae [CompleteSpace E] [Nontrivial E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E] :
    List.TFAE
      [∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ LpSubLinftyQt 𝕜 E p μ,
       0 < ⨅ s ∈ MZero μ, μ s,
       ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → LpSubLinftyQt 𝕜 E p μ] := by
  tfae_have 1 → 2
  | ⟨p, hp1, hptop, h⟩ => by
    have : Fact (1 ≤ p) := ⟨hp1⟩
    have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp1)
    exact pos_iInf_mZero_of_lp_le_linfty hptop.ne
      ((lpSubLinftyQt_iff_lp_le_linfty (𝕜 := 𝕜) hp0 hptop.ne).mp h)
  tfae_have 2 → 3
  | hinf, p, hp1, hptop => by
    have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp1)
    exact (lpSubLinftyQt_iff_lp_le_linfty (𝕜 := 𝕜) hp0 hptop.ne).mpr
      (lp_le_linfty_of_pos_iInf_mZero hinf hp0 hptop.ne)
  tfae_have 3 → 1
  | h => ⟨1, le_rfl, ENNReal.one_lt_top, h 1 le_rfl ENNReal.one_lt_top⟩
  tfae_finish

/-- **Theorem 2.5** (`main.tex:120-126`, , `Iff` formulation). -/
theorem thm2_5_iff [CompleteSpace E] [Nontrivial E]
    [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E] :
    (∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ LpSubLinftyQt 𝕜 E p μ) ↔
      0 < ⨅ s ∈ MZero μ, μ s ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → LpSubLinftyQt 𝕜 E p μ) := by
  refine ⟨fun ⟨p, hp1, hptop, h⟩ ↦ ?_, fun ⟨hinf, _⟩ ↦ ?_⟩
  · have : Fact (1 ≤ p) := ⟨hp1⟩
    have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp1)
    have hinf : 0 < ⨅ s ∈ MZero μ, μ s :=
      pos_iInf_mZero_of_lp_le_linfty hptop.ne
        ((lpSubLinftyQt_iff_lp_le_linfty (𝕜 := 𝕜) hp0 hptop.ne).mp h)
    refine ⟨hinf, fun q hq1 hqtop ↦ ?_⟩
    have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq1)
    exact (lpSubLinftyQt_iff_lp_le_linfty (𝕜 := 𝕜) hq0 hqtop.ne).mpr
      (lp_le_linfty_of_pos_iInf_mZero hinf hq0 hqtop.ne)
  · exact ⟨1, le_rfl, ENNReal.one_lt_top,
      (lpSubLinftyQt_iff_lp_le_linfty (𝕜 := 𝕜) one_ne_zero ENNReal.one_ne_top).mpr
        (lp_le_linfty_of_pos_iInf_mZero hinf one_ne_zero ENNReal.one_ne_top)⟩

/-! ### Section 4: The Space $C_0$, Isometric Embedding into $L^\infty_{qt}$, and Inclusions -/

/-- Complementary indicator decomposition $f = f \chi_s + f \chi_{X \setminus s}$ in
$L^\infty(X, \mu)$. -/
theorem linftyRestrictIndicator_add_compl (s : Set X) (hs : MeasurableSet s)
    (f : Lp E ∞ μ) :
    linftyRestrictIndicator s hs f + linftyRestrictIndicator sᶜ hs.compl f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (linftyRestrictIndicator s hs f)
      (linftyRestrictIndicator sᶜ hs.compl f),
    coeFn_linftyRestrictIndicator s hs f,
    coeFn_linftyRestrictIndicator sᶜ hs.compl f] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  by_cases hx : x ∈ s <;> simp [hx]

/-- As stated in `main.tex:147, 157`, $C_0$ embeds isometrically into $L^\infty_{qt}$: for every
$f \in C_0$, $\|toLinftyQt(f)\|_{qt\infty} = \|f\|_\infty$. -/
theorem norm_toLinftyQt_of_memC0 [NormedField 𝕜] [NormedSpace 𝕜 E]
    {f : Lp E ∞ μ} (hf : MemC0 μ f) :
    ‖toLinftyQt (𝕜 := 𝕜) f‖ = ‖f‖ := by
  apply le_antisymm (Submodule.Quotient.norm_mk_le _ f)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs, hfs⟩ := (memC0_def f).mp hf ε hε
  have hs_meas : MeasurableSet s := measurableSet_of_mem_mInfty hs
  have h_bdd : BddAbove (range fun t : MInfty μ ↦
      ‖linftyRestrictIndicator t.1 (measurableSet_of_mem_mInfty t.2) f‖) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact norm_linftyRestrictIndicator_le t.1 (measurableSet_of_mem_mInfty t.2) f
  have h_le_qt : ‖linftyRestrictIndicator s hs_meas f‖ ≤ ‖toLinftyQt (𝕜 := 𝕜) f‖ := by
    rw [linftyQt_norm_mk_eq_iSup]
    exact le_ciSup h_bdd ⟨s, hs⟩
  calc ‖f‖
      = ‖linftyRestrictIndicator s hs_meas f +
          linftyRestrictIndicator sᶜ hs_meas.compl f‖ := by
        rw [linftyRestrictIndicator_add_compl]
    _ ≤ ‖linftyRestrictIndicator s hs_meas f‖ +
          ‖linftyRestrictIndicator sᶜ hs_meas.compl f‖ := norm_add_le _ _
    _ ≤ ‖toLinftyQt (𝕜 := 𝕜) f‖ + ε := add_le_add h_le_qt hfs.le

/-- Canonical linear isometric embedding of $C_0$ into $L^\infty_{qt}$ (`main.tex:147, 157`). -/
noncomputable def c0ToLinftyQt [NormedField 𝕜] [NormedSpace 𝕜 E] :
    c0Submodule 𝕜 E μ →ₗᵢ[𝕜] LinftyQt 𝕜 E μ where
  toLinearMap := (toLinftyQt (𝕜 := 𝕜)).comp (c0Submodule 𝕜 E μ).subtype
  norm_map' f := norm_toLinftyQt_of_memC0 ((mem_c0Submodule_iff (𝕜 := 𝕜)).mp f.2)

@[simp]
theorem c0ToLinftyQt_apply [NormedField 𝕜] [NormedSpace 𝕜 E] (f : c0Submodule 𝕜 E μ) :
    c0ToLinftyQt f = toLinftyQt (𝕜 := 𝕜) f.1 := by rfl

/-- For every $s \in \mathscr{M}_\infty$ and $v \in E$, the indicator function
`indicatorConstLp ∞ hs.1 hs.2.ne v` belongs to $C_0$. -/
theorem indicatorConstLp_top_memC0 {s : Set X} (hs : s ∈ MInfty μ) (v : E) :
    MemC0 μ (indicatorConstLp ∞ (measurableSet_of_mem_mInfty hs)
      (measure_lt_top_of_mem_mInfty hs).ne v) := by
  rw [memC0_def]
  intro ε hε
  refine ⟨s, hs, ?_⟩
  have hs_meas : MeasurableSet s := measurableSet_of_mem_mInfty hs
  have hs_fin : μ s ≠ ∞ := (measure_lt_top_of_mem_mInfty hs).ne
  have h0 :
      linftyRestrictIndicator sᶜ hs_meas.compl
        (indicatorConstLp ∞ hs_meas hs_fin v) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_linftyRestrictIndicator sᶜ hs_meas.compl
        (indicatorConstLp ∞ hs_meas hs_fin v),
      indicatorConstLp_coeFn (p := ∞) (hs := hs_meas) (hμs := hs_fin) (c := v),
      Lp.coeFn_zero E ∞ μ] with x h1 h2 h3
    rw [h1, h3, Pi.zero_apply]
    by_cases hx : x ∈ sᶜ
    · rw [indicator_of_mem hx, h2, indicator_of_notMem hx]
    · rw [indicator_of_notMem hx]
  rw [h0, norm_zero]
  exact hε

theorem indicatorConstLp_top_mem_c0Submodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    {s : Set X} (hs : s ∈ MInfty μ) (v : E) :
    indicatorConstLp ∞ (measurableSet_of_mem_mInfty hs)
      (measure_lt_top_of_mem_mInfty hs).ne v ∈ c0Submodule 𝕜 E μ :=
  (mem_c0Submodule_iff (𝕜 := 𝕜) (E := E)).mpr (indicatorConstLp_top_memC0 hs v)

theorem indicatorConstLp_top_mem_c0AddSubgroup [NormedSpace ℝ E]
    {s : Set X} (hs : s ∈ MInfty μ) (v : E) :
    ((indicatorConstLp ∞ (measurableSet_of_mem_mInfty hs)
      (measure_lt_top_of_mem_mInfty hs).ne v : Lp E ∞ μ) : X →ₘ[μ] E) ∈ c0AddSubgroup E μ := by
  let ind := indicatorConstLp ∞ (measurableSet_of_mem_mInfty hs)
    (measure_lt_top_of_mem_mInfty hs).ne v
  exact (mem_c0AddSubgroup_iff).mpr ⟨ind.2, indicatorConstLp_top_memC0 hs v⟩

/-- Canonical linear inclusion map $I : C_0 \to L^p$ induced by the set-theoretic inclusion
$C_0 \subset L^p$. -/
noncomputable def c0ToLpInclusion [NormedSpace ℝ E] {p : ℝ≥0∞}
    (h : c0AddSubgroup E μ ≤ Lp E p μ) : c0Submodule ℝ E μ →ₗ[ℝ] Lp E p μ where
  toFun f := ⟨f.1.1, h ((mem_c0AddSubgroup_iff).mpr ⟨f.1.2, (mem_c0Submodule_iff).mp f.2⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coeFn_c0ToLpInclusion [NormedSpace ℝ E] {p : ℝ≥0∞}
    (h : c0AddSubgroup E μ ≤ Lp E p μ) (f : c0Submodule ℝ E μ) :
    (c0ToLpInclusion h f : X → E) = (f.1 : X → E) := by rfl

/-- Closed-graph continuity of the inclusion $C_0 \to L^p$ (`main.tex:147`). -/
theorem continuous_c0ToLpInclusion [CompleteSpace E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : c0AddSubgroup E μ ≤ Lp E p μ) :
    Continuous (c0ToLpInclusion h) := by
  refine LinearMap.continuous_of_seq_closed_graph (c0ToLpInclusion h)
    fun u f g huf hug ↦ ?_
  have huf_top : Tendsto (fun n ↦ (u n).1) atTop (𝓝 f.1) :=
    continuous_subtype_val.tendsto f |>.comp huf
  have hae_top := lem0_4_ae_tendsto_of_tendsto_Linfty huf_top
  obtain ⟨φ, hφ, hφ_ae⟩ := lem0_3_subseq_ae_tendsto_of_tendsto_Lp hug
  apply Lp.ext
  filter_upwards [hae_top, hφ_ae] with x hxf hxg
  have hxf_sub : Tendsto (fun k ↦ (u (φ k)).1 x) atTop (𝓝 (f.1 x)) :=
    hxf.comp hφ.tendsto_atTop
  exact tendsto_nhds_unique hxg hxf_sub

/-- If $f \in C_0$ and $g \in L^p$ ($0 < p < \infty$) satisfy $f \AC g$, then $f = g$ almost
everywhere on all of $X$ (`main.tex:147, 157`: "$C_0$ can be identified as a subspace of
$L^\infty_{qt}$"). -/
theorem ae_eq_of_memC0_of_finiteMeasureAEEq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {f : Lp E ∞ μ} (hf : MemC0 μ f) {g : Lp E p μ}
    (hfg : FiniteMeasureAEEq μ (f : X → E) (g : X → E)) :
    (f : X → E) =ᵐ[μ] (g : X → E) := by
  have h_bound_n : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    let ε : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨s, hs, hfs⟩ := (memC0_def f).mp hf ε hε
    have hs_meas : MeasurableSet s := measurableSet_of_mem_mInfty hs
    set g' := (Lp.aestronglyMeasurable g).mk g
    have hg'_ae : (g : X → E) =ᵐ[μ] g' := (Lp.aestronglyMeasurable g).ae_eq_mk
    set t := {x : X | ε ≤ ‖g' x‖}
    have ht : t ∈ MInfty μ := superlevel_mk_mem_mInfty hp0 hptop g hε
    have hst : s ∪ t ∈ MInfty μ := union_mem_mInfty hs ht
    have hst_meas : MeasurableSet (s ∪ t) := measurableSet_of_mem_mInfty hst
    have hf_compl : ∀ᵐ x ∂μ, x ∉ s → ‖f x‖ ≤ ε := by
      filter_upwards [ae_norm_le_norm_lp_top (linftyRestrictIndicator sᶜ hs_meas.compl f),
        coeFn_linftyRestrictIndicator sᶜ hs_meas.compl f] with x hx1 hx2 hxs
      rw [hx2, indicator_of_mem hxs] at hx1
      exact hx1.trans hfs.le
    filter_upwards [(ae_restrict_iff' hst_meas).mp (hfg (s ∪ t) hst),
      hf_compl, hg'_ae] with x hx_eq hxf hxg'
    by_cases hx : x ∈ s ∪ t
    · rw [hx_eq hx, sub_self, norm_zero]
      positivity
    · rw [mem_union, not_or] at hx
      have h1 : ‖f x‖ ≤ ε := hxf hx.1
      have h2 : ‖g x‖ ≤ ε := by
        rw [hxg']
        exact (not_le.mp hx.2).le
      have h_two_eps : ε + ε = 1 / ((n : ℝ) + 1) := by
        dsimp [ε]
        have : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      calc ‖f x - g x‖
          ≤ ‖f x‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ ε + ε := add_le_add h1 h2
        _ = 1 / ((n : ℝ) + 1) := h_two_eps
  rw [← ae_all_iff] at h_bound_n
  filter_upwards [h_bound_n] with x hx
  apply sub_eq_zero.mp
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact ((hx n).trans_lt hn).false

/-- **Theorem 3.2, $(i) \Rightarrow (ii)$** (`main.tex:147`): If $L^p \supset C_0$ for some
$p \in [1, \infty)$ on a nontrivial Banach space $E$, then
$\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$. -/
theorem thm3_2_i_imp_ii [CompleteSpace E] [Nontrivial E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞) (h : c0AddSubgroup E μ ≤ Lp E p μ) :
    (⨆ s ∈ MInfty μ, μ s) < ∞ := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  let L : c0Submodule ℝ E μ →L[ℝ] Lp E p μ :=
    { toLinearMap := c0ToLpInclusion h
      cont := continuous_c0ToLpInclusion h }
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine iSup_mInfty_lt_top_of_indicator_norm_bound hp0 hptop hv (k := max ‖L‖ 1)
    fun s hs_meas hs_fin hμ0 ↦ ?_
  have hs : s ∈ MInfty μ := (mem_mInfty_iff).mpr ⟨hs_meas, hs_fin.lt_top⟩
  let ind_c0 : c0Submodule ℝ E μ :=
    ⟨indicatorConstLp ∞ hs_meas hs_fin v, indicatorConstLp_top_mem_c0Submodule hs v⟩
  let ind_p := indicatorConstLp p hs_meas hs_fin v
  have hL_ind : L ind_c0 = ind_p := by
    apply Lp.ext
    exact (indicatorConstLp_coeFn (p := ∞) (hs := hs_meas) (hμs := hs_fin) (c := v)).trans
      (indicatorConstLp_coeFn (p := p) (hs := hs_meas) (hμs := hs_fin) (c := v)).symm
  calc ‖ind_p‖
      = ‖L ind_c0‖ := by rw [hL_ind]
    _ ≤ ‖L‖ * ‖ind_c0‖ := L.le_opNorm _
    _ ≤ max ‖L‖ 1 * ‖ind_c0.1‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = ‖v‖ * max ‖L‖ 1 := by rw [norm_indicatorConstLp_top hμ0, mul_comm]

/-- **Theorem 3.2, $(ii) \Rightarrow (iii)$** (`main.tex:147`): Since $C_0$ embeds as a subspace of
$L^\infty_{qt}$, Theorem 2.4 implies that if $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$, then
$C_0 \subset L^p$ for every $p \in [1, \infty)$ (and more generally $0 < p < \infty$). -/
theorem thm3_2_ii_imp_iii [NormedSpace ℝ E]
    (hM : (⨆ s ∈ MInfty μ, μ s) < ∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    c0AddSubgroup E μ ≤ Lp E p μ := by
  have h_qt : LinftyQtSubLp ℝ E p μ := thm2_4_ii_imp_iii hM
  rw [linftyQtSubLp_iff_forall] at h_qt
  intro f_ae hf_c0
  obtain ⟨hf_top, hf_memC0⟩ := (mem_c0AddSubgroup_iff).mp hf_c0
  let f : Lp E ∞ μ := ⟨f_ae, hf_top⟩
  obtain ⟨g, hfg⟩ := h_qt f
  have hae : (f : X → E) =ᵐ[μ] (g : X → E) :=
    ae_eq_of_memC0_of_finiteMeasureAEEq hp0 hptop hf_memC0 hfg
  have h_eq : f_ae = (g : X →ₘ[μ] E) := AEEqFun.ext hae
  rw [h_eq]
  exact g.2

/-- **Theorem 3.2** (`main.tex:139-146`, `List.TFAE` formulation):
The following are equivalent:
* (i) $L^p \supset C_0$ for some $p \in [1, \infty)$;
* (ii) $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$;
* (iii) $L^p \supset C_0$ for all $p \in [1, \infty)$. -/
theorem thm3_2_c0_subset_lp_tfae [CompleteSpace E] [Nontrivial E] [NormedSpace ℝ E] :
    List.TFAE
      [∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ c0AddSubgroup E μ ≤ Lp E p μ,
       (⨆ s ∈ MInfty μ, μ s) < ∞,
       ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → c0AddSubgroup E μ ≤ Lp E p μ] := by
  tfae_have 1 → 2
  | ⟨p, hp1, hptop, h⟩ =>
    have : Fact (1 ≤ p) := ⟨hp1⟩
    thm3_2_i_imp_ii hptop.ne h
  tfae_have 2 → 3
  | hM, p, hp1, hptop =>
    thm3_2_ii_imp_iii hM (ne_of_gt (zero_lt_one.trans_le hp1)) hptop.ne
  tfae_have 3 → 1
  | h => ⟨1, le_rfl, ENNReal.one_lt_top, h 1 le_rfl ENNReal.one_lt_top⟩
  tfae_finish

/-- **Theorem 3.2** (`main.tex:139-146`, `Iff` formulation). -/
theorem thm3_2_c0_subset_lp_iff [CompleteSpace E] [Nontrivial E] [NormedSpace ℝ E] :
    (∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ c0AddSubgroup E μ ≤ Lp E p μ) ↔
      (⨆ s ∈ MInfty μ, μ s) < ∞ ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → c0AddSubgroup E μ ≤ Lp E p μ) := by
  refine ⟨fun ⟨p, hp1, hptop, h⟩ ↦ ?_, fun ⟨hM, _⟩ ↦ ?_⟩
  · have : Fact (1 ≤ p) := ⟨hp1⟩
    have hM : (⨆ s ∈ MInfty μ, μ s) < ∞ := thm3_2_i_imp_ii hptop.ne h
    exact ⟨hM, fun q hq1 hqtop ↦
      thm3_2_ii_imp_iii hM (ne_of_gt (zero_lt_one.trans_le hq1)) hqtop.ne⟩
  · exact ⟨1, le_rfl, ENNReal.one_lt_top,
      thm3_2_ii_imp_iii hM one_ne_zero ENNReal.one_ne_top⟩

/-- Any element $f \in L^p \cap L^\infty$ ($0 < p < \infty$) belongs to $C_0$ (`main.tex:157`):
for any $\epsilon > 0$, the superlevel set $\{x : \epsilon/2 \le \|f'(x)\|\}$ belongs to
$\mathscr{M}_\infty$, and outside it $\|f \chi_{X \setminus E}\|_\infty \le \epsilon / 2 <
\epsilon$. -/
theorem memC0_of_memLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (f : Lp E ∞ μ) (hfp : (f : X →ₘ[μ] E) ∈ Lp E p μ) :
    MemC0 μ f := by
  rw [memC0_def]
  intro ε hε
  let fp : Lp E p μ := ⟨(f : X →ₘ[μ] E), hfp⟩
  set f' := (Lp.aestronglyMeasurable fp).mk fp
  have hf'_ae : (f : X → E) =ᵐ[μ] f' := (Lp.aestronglyMeasurable fp).ae_eq_mk
  set s := {x : X | ε / 2 ≤ ‖f' x‖}
  have hs : s ∈ MInfty μ := superlevel_mk_mem_mInfty hp0 hptop fp (half_pos hε)
  have hs_meas : MeasurableSet s := measurableSet_of_mem_mInfty hs
  refine ⟨s, hs, ?_⟩
  have h_le : ‖linftyRestrictIndicator sᶜ hs_meas.compl f‖ ≤ ε / 2 := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (half_pos hε).le ?_
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [coeFn_linftyRestrictIndicator sᶜ hs_meas.compl f, hf'_ae] with x h1 h2
    rw [h1, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : x ∈ sᶜ
    · rw [indicator_of_mem hx, h2]
      exact (not_le.mp hx).le
    · rw [indicator_of_notMem hx, norm_zero]
      exact (half_pos hε).le
  exact h_le.trans_lt (half_lt_self hε)

/-- **Theorem 3.3, $(i) \Rightarrow (ii)$** (`main.tex:157`): Since $C_0 \subset L^\infty_{qt}$,
if $L^p \subset C_0$ for some $p \in [1, \infty)$ on a nontrivial Banach space $E$, then Theorem
2.5 yields $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$. -/
theorem thm3_3_i_imp_ii [CompleteSpace E] [Nontrivial E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞) (h : Lp E p μ ≤ c0AddSubgroup E μ) :
    0 < ⨅ s ∈ MZero μ, μ s := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp1)
  have h_qt : LpSubLinftyQt ℝ E p μ := by
    rw [lpSubLinftyQt_iff_forall]
    intro f
    obtain ⟨hf_top, _⟩ := (mem_c0AddSubgroup_iff).mp (h f.2)
    exact ⟨⟨f.1, hf_top⟩, FiniteMeasureAEEq.refl _⟩
  exact ((thm2_5_iff (𝕜 := ℝ) (E := E) (μ := μ)).mp ⟨p, hp1, hptop.lt_top, h_qt⟩).1

/-- **Theorem 3.3, $(ii) \Rightarrow (iii)$** (`main.tex:157`): If
$\inf_{E \in \mathscr{M}_0} \mu(E) > 0$, then $L^p \subset C_0$ for every $p \in [1, \infty)$
(and more generally $0 < p < \infty$). -/
theorem thm3_3_ii_imp_iii [NormedSpace ℝ E] (hinf : 0 < ⨅ s ∈ MZero μ, μ s)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    Lp E p μ ≤ c0AddSubgroup E μ := by
  intro f_ae hf_p
  have hf_top : f_ae ∈ Lp E ∞ μ := lp_le_linfty_of_pos_iInf_mZero hinf hp0 hptop hf_p
  exact (mem_c0AddSubgroup_iff).mpr ⟨hf_top, memC0_of_memLp hp0 hptop ⟨f_ae, hf_top⟩ hf_p⟩

/-- **Theorem 3.3** (`main.tex:150-156`, , `List.TFAE` formulation):
The following are equivalent:
* (i) $L^p \subset C_0$ for some $p \in [1, \infty)$;
* (ii) $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$;
* (iii) $L^p \subset C_0$ for all $p \in [1, \infty)$. -/
theorem thm3_3_lp_subset_c0_tfae [CompleteSpace E] [Nontrivial E] [NormedSpace ℝ E] :
    List.TFAE
      [∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ Lp E p μ ≤ c0AddSubgroup E μ,
       0 < ⨅ s ∈ MZero μ, μ s,
       ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → Lp E p μ ≤ c0AddSubgroup E μ] := by
  tfae_have 1 → 2
  | ⟨p, hp1, hptop, h⟩ =>
    have : Fact (1 ≤ p) := ⟨hp1⟩
    thm3_3_i_imp_ii hptop.ne h
  tfae_have 2 → 3
  | hinf, p, hp1, hptop =>
    thm3_3_ii_imp_iii hinf (ne_of_gt (zero_lt_one.trans_le hp1)) hptop.ne
  tfae_have 3 → 1
  | h => ⟨1, le_rfl, ENNReal.one_lt_top, h 1 le_rfl ENNReal.one_lt_top⟩
  tfae_finish

/-- **Theorem 3.3** (`main.tex:150-156`, , `Iff` formulation). -/
theorem thm3_3_lp_subset_c0_iff [CompleteSpace E] [Nontrivial E] [NormedSpace ℝ E] :
    (∃ p : ℝ≥0∞, 1 ≤ p ∧ p < ∞ ∧ Lp E p μ ≤ c0AddSubgroup E μ) ↔
      0 < ⨅ s ∈ MZero μ, μ s ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → Lp E p μ ≤ c0AddSubgroup E μ) := by
  refine ⟨fun ⟨p, hp1, hptop, h⟩ ↦ ?_, fun ⟨hinf, _⟩ ↦ ?_⟩
  · have : Fact (1 ≤ p) := ⟨hp1⟩
    have hinf : 0 < ⨅ s ∈ MZero μ, μ s := thm3_3_i_imp_ii hptop.ne h
    exact ⟨hinf, fun q hq1 hqtop ↦
      thm3_3_ii_imp_iii hinf (ne_of_gt (zero_lt_one.trans_le hq1)) hqtop.ne⟩
  · exact ⟨1, le_rfl, ENNReal.one_lt_top,
      thm3_3_ii_imp_iii hinf one_ne_zero ENNReal.one_ne_top⟩

end Papers.arxiv_1910_00422
