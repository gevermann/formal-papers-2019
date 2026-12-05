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

public import Papers.arxiv_1910_00422.Duality
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-!
# Measure Decomposition and the Dual of $L^1$

This module formalizes the second half of compiled Section 5 ("Dual and Predual of $L^1$",
`main.tex:185-200`, whose Lean names use the source's 0-indexed `obs4_2_*`/`thm4_2_*` convention;
distinct from compiled Theorem 4.2 at `main.tex:139-146` in Section 4) of C. Ganesa Moorthy,
*Lebesgue Spaces and Inclusion Relation* (`arXiv:1910.00422v1`):

* `IsPurelyInfiniteOrNull` and `IsInfiniteMeasureAtom` (`main.tex:187`): predicates formalizing
  the infinite-measure atom condition ("$\mu(E_2) = 0$ or $E_2$ is an atom of infinite measure"
  under the standard subset-measure definition $\mu(F) = 0 \lor \mu(F) = \mu(E_2)$ for every
  measurable $F \subseteq E_2$).
* `thm4_2_repaired_single_set_reduction_iff` (`main.tex:192-200`): $\sup_{E \in \mathscr{M}_\infty}
  \mu(E) < \infty$ if and only if there exists a single finite-measure set
  $E_1 \in \mathscr{M}_\infty$ capturing every $F \in \mathscr{M}_\infty$ up to measure zero
  ($\mu(F \setminus E_1) = 0$).
* `obs4_2_decomposition_iff_iSup_lt_top` (`main.tex:185-190`): $\sup_{E \in \mathscr{M}_\infty}
  \mu(E) < \infty$ if and only if $X = E_1 \cup E_2$ is a measurable partition with
  $E_1 \in \mathscr{M}_\infty$ and every measurable subset of $E_2$ having measure $0$ or $\infty$.
* `linftyQtToL1Dual`, `thm4_2_l1_dual_isomorphic_linftyQt_of_iSup_lt_top`, and
  `l1DualEquivLinftyQtOfSupLtTop` (`main.tex:192-200`, compiled Theorem 5.2): the canonical linear
  isometry $L^\infty_{qt}(X, \mu) \to (L^1(X, \mu))^*$ and its surjectivity when
  $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$.
* `counterexample_thm4_2_converse_nat_count`, `thm4_2_converse_disproof`, and
  `thm4_2_standing_hypotheses_nonvacuous` (`main.tex:194-200`, `README.md`
  `## Formalization Notes`): on $(\mathbb{N}, \text{Measure.count})$,
  $\sup_{E \in \mathscr{M}_\infty} \mu(E) = \infty$ while `linftyQtToL1Dual` is a surjective linear
  isometry, refuting the converse $(i) \Rightarrow (ii)$ of compiled Theorem 5.2 under both
  canonical and abstract Banach-space isomorphism readings.
-/

public section

namespace Papers.arxiv_1910_00422

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {X 𝕜 : Type*} [MeasurableSpace X]

/-! ### Section 5 Decomposition Observation and Dual of $L^1$ (`main.tex:185-200`) -/

section Theorem4_2

variable {μ : Measure X}

/-- Predicate stating that every measurable subset of $E_2$ has measure $0$ or $\infty$
(`main.tex:187`). -/
def IsPurelyInfiniteOrNull (μ : Measure X) (E2 : Set X) : Prop :=
  ∀ F : Set X, MeasurableSet F → F ⊆ E2 → μ F = 0 ∨ μ F = ∞

/-- An atom of infinite measure in the subset-measure sense (`main.tex:187`): $E_2$ is measurable
with $\mu(E_2) = \infty$ and every measurable $F \subseteq E_2$ has $\mu(F) = 0$ or
$\mu(F) = \mu(E_2)$. -/
def IsInfiniteMeasureAtom (μ : Measure X) (E2 : Set X) : Prop :=
  MeasurableSet E2 ∧ μ E2 = ∞ ∧ ∀ F : Set X, MeasurableSet F → F ⊆ E2 → μ F = 0 ∨ μ F = μ E2

/-- For a measurable set $E_2$, the condition `IsPurelyInfiniteOrNull μ E2` coincides with
"$\mu(E_2) = 0$ or $E_2$ is an atom of infinite measure" (`main.tex:187`). -/
theorem isPurelyInfiniteOrNull_iff_zero_or_isInfiniteMeasureAtom {E2 : Set X}
    (hE2 : MeasurableSet E2) :
    IsPurelyInfiniteOrNull μ E2 ↔ μ E2 = 0 ∨ IsInfiniteMeasureAtom μ E2 := by
  refine ⟨fun h ↦ ?_, fun h F hF hFE2 ↦ ?_⟩
  · rcases h E2 hE2 Subset.rfl with h0 | htop
    · exact Or.inl h0
    · refine Or.inr ⟨hE2, htop, fun F hF hFE2 ↦ ?_⟩
      simpa [htop] using h F hF hFE2
  · rcases h with h0 | ⟨_, htop, hatom⟩
    · exact Or.inl (measure_mono_null hFE2 h0)
    · simpa [htop] using hatom F hF hFE2

/-- **Section 5, Repaired Single-Set Reduction Equivalence** (`main.tex:192-200`):
$\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$ if and only if there exists a single
finite-measure set $E_1 \in \mathscr{M}_\infty$ capturing every $F \in \mathscr{M}_\infty$ up to
measure zero ($\mu(F \setminus E_1) = 0$). -/
theorem thm4_2_repaired_single_set_reduction_iff (μ : Measure X) :
    (⨆ s ∈ MInfty μ, μ s) < ∞ ↔ ∃ E1 ∈ MInfty μ, ∀ F ∈ MInfty μ, μ (F \ E1) = 0 := by
  refine ⟨fun h_sup ↦ ?_, fun ⟨E1, hE1, h_null⟩ ↦ ?_⟩
  · have h_bdd : BddAbove (range fun s : MInfty μ ↦ (μ s.1).toReal) := by
      refine ⟨(⨆ s ∈ MInfty μ, μ s).toReal, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact ENNReal.toReal_mono h_sup.ne
        (le_iSup₂ (f := fun s (_ : s ∈ MInfty μ) ↦ μ s) s.1 s.2)
    set M' : ℝ := ⨆ s : MInfty μ, (μ s.1).toReal
    have ha_ex : ∀ n : ℕ, ∃ a : MInfty μ, M' - ((n : ℝ) + 1)⁻¹ < (μ a.1).toReal := fun n ↦
      exists_lt_of_lt_ciSup (sub_lt_self M' (by positivity))
    choose a ha using ha_ex
    let S : ℕ → MInfty μ := fun n ↦
      Nat.recOn n (a 0) fun k ih ↦
        ⟨ih.1 ∪ (a (k + 1)).1, union_mem_mInfty_duality ih.2 (a (k + 1)).2⟩
    have hS_mono : Monotone fun n ↦ (S n).1 :=
      monotone_nat_of_le_succ fun _ ↦ subset_union_left
    have ha_sub_S : ∀ n : ℕ, (a n).1 ⊆ (S n).1 := fun n ↦ by
      cases n with
      | zero => exact Subset.rfl
      | succ k => exact subset_union_right
    set E1 : Set X := ⋃ n : ℕ, (S n).1
    have hE1_meas : MeasurableSet E1 :=
      MeasurableSet.iUnion fun n ↦ measurableSet_of_mem_mInfty (S n).2
    have hE1_le : μ E1 ≤ ⨆ s ∈ MInfty μ, μ s := by
      rw [hS_mono.measure_iUnion]
      exact iSup_le fun n ↦
        le_iSup₂ (f := fun s (_ : s ∈ MInfty μ) ↦ μ s) (S n).1 (S n).2
    have hE1 : E1 ∈ MInfty μ := mem_mInfty_iff.mpr ⟨hE1_meas, hE1_le.trans_lt h_sup⟩
    have hE1_toReal : (μ E1).toReal = M' := by
      apply le_antisymm (le_ciSup h_bdd ⟨E1, hE1⟩)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have hN' : ((N : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hN
      have h_le1 : (μ (a N).1).toReal ≤ (μ E1).toReal :=
        ENNReal.toReal_mono (measure_lt_top_of_mem_mInfty hE1).ne
          (measure_mono ((ha_sub_S N).trans (subset_iUnion (fun n ↦ (S n).1) N)))
      have h_gt := ha N
      linarith
    refine ⟨E1, hE1, fun F hF ↦ ?_⟩
    have hFE1 : F \ E1 ∈ MInfty μ := diff_mem_mInfty_duality hF hE1
    have hU : E1 ∪ (F \ E1) ∈ MInfty μ := union_mem_mInfty_duality hE1 hFE1
    have hU_le : (μ (E1 ∪ (F \ E1))).toReal ≤ M' := le_ciSup h_bdd ⟨E1 ∪ (F \ E1), hU⟩
    have hU_add : (μ (E1 ∪ (F \ E1))).toReal = (μ E1).toReal + (μ (F \ E1)).toReal := by
      rw [measure_union disjoint_sdiff_self_right (measurableSet_of_mem_mInfty hFE1),
        ENNReal.toReal_add (measure_lt_top_of_mem_mInfty hE1).ne
          (measure_lt_top_of_mem_mInfty hFE1).ne]
    have h_toReal_zero : (μ (F \ E1)).toReal = 0 :=
      le_antisymm (by linarith) ENNReal.toReal_nonneg
    by_contra! h_pos
    exact (ENNReal.toReal_pos h_pos (measure_lt_top_of_mem_mInfty hFE1).ne).ne' h_toReal_zero
  · have h_le : (⨆ s ∈ MInfty μ, μ s) ≤ μ E1 := by
      refine iSup₂_le fun F hF ↦ ?_
      have h_sub : F ⊆ E1 ∪ (F \ E1) := fun x hx ↦ by
        by_cases hx1 : x ∈ E1
        · exact Or.inl hx1
        · exact Or.inr ⟨hx, hx1⟩
      calc μ F ≤ μ (E1 ∪ (F \ E1)) := measure_mono h_sub
        _ ≤ μ E1 + μ (F \ E1) := measure_union_le _ _
        _ = μ E1 := by rw [h_null F hF, add_zero]
    exact h_le.trans_lt (measure_lt_top_of_mem_mInfty hE1)

/-- **Section 5 Decomposition Observation** (`main.tex:185-190`):
$\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$ if and only if $X$ admits a measurable
partition $X = E_1 \cup E_2$ with $E_1 \cap E_2 = \emptyset$, $E_1 \in \mathscr{M}_\infty$, and
every measurable subset of $E_2$ having measure $0$ or $\infty$. -/
theorem obs4_2_decomposition_iff_iSup_lt_top (μ : Measure X) :
    (⨆ s ∈ MInfty μ, μ s) < ∞ ↔
      ∃ E1 E2 : Set X, MeasurableSet E1 ∧ MeasurableSet E2 ∧
        E1 ∪ E2 = univ ∧ Disjoint E1 E2 ∧ E1 ∈ MInfty μ ∧ IsPurelyInfiniteOrNull μ E2 := by
  rw [thm4_2_repaired_single_set_reduction_iff]
  refine ⟨fun ⟨E1, hE1, h_null⟩ ↦ ?_, fun ⟨E1, E2, _, _, h_univ, _, hE1, hE2⟩ ↦ ⟨E1, hE1, ?_⟩⟩
  · have hE1_meas : MeasurableSet E1 := measurableSet_of_mem_mInfty hE1
    refine ⟨E1, E1ᶜ, hE1_meas, hE1_meas.compl, union_compl_self E1, disjoint_compl_right,
      hE1, fun F hF_meas hF_sub ↦ ?_⟩
    by_cases hF_top : μ F = ∞
    · exact Or.inr hF_top
    · left
      have hF_in : F ∈ MInfty μ := mem_mInfty_iff.mpr ⟨hF_meas, lt_top_iff_ne_top.mpr hF_top⟩
      have h_eq : F \ E1 = F :=
        sdiff_eq_left.mpr (disjoint_compl_right.symm.mono_left hF_sub)
      rw [← h_eq]
      exact h_null F hF_in
  · intro F hF
    have hFE1 : F \ E1 ∈ MInfty μ := diff_mem_mInfty_duality hF hE1
    have h_sub : F \ E1 ⊆ E2 := fun x ⟨_, hxE1⟩ ↦ by
      have hx : x ∈ E1 ∪ E2 := h_univ.symm ▸ mem_univ x
      exact hx.resolve_left hxE1
    exact (hE2 (F \ E1) (measurableSet_of_mem_mInfty hFE1) h_sub).resolve_right
      (measure_lt_top_of_mem_mInfty hFE1).ne

private theorem integrable_linfty_mul_l1 [RCLike 𝕜] (g : Lp 𝕜 ∞ μ) (f : Lp 𝕜 1 μ) :
    Integrable (fun x ↦ g x * f x) μ :=
  (Lp.memLp g).integrable_mul (Lp.memLp f)

private theorem norm_integral_linfty_mul_l1_le [RCLike 𝕜] (g : Lp 𝕜 ∞ μ) (f : Lp 𝕜 1 μ) :
    ‖∫ x, g x * f x ∂μ‖ ≤ ‖g‖ * ‖f‖ := by
  have hle : ‖∫ x, g x * f x ∂μ‖ₑ ≤ eLpNorm g ∞ μ * eLpNorm f 1 μ :=
    TauCeti.enorm_integral_mul_le (p := ∞) (q := 1)
  have hfin : eLpNorm g ∞ μ * eLpNorm f 1 μ ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g) (Lp.eLpNorm_ne_top f)
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul, ← ENNReal.ofReal_le_iff_le_toReal hfin,
    ofReal_norm]
  exact hle

private noncomputable def linftyToL1DualLM (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) :
    Lp 𝕜 ∞ μ →ₗ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ) where
  toFun g :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x, g x * f x ∂μ
        map_add' := fun f₁ f₂ ↦ by
          have h_ae : (fun x ↦ g x * (f₁ + f₂) x) =ᵐ[μ]
              fun x ↦ g x * f₁ x + g x * f₂ x := by
            filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
            rw [hx, Pi.add_apply, mul_add]
          rw [integral_congr_ae h_ae,
            integral_add (integrable_linfty_mul_l1 g f₁) (integrable_linfty_mul_l1 g f₂)]
        map_smul' := fun c f ↦ by
          have h_ae : (fun x ↦ g x * (c • f) x) =ᵐ[μ]
              fun x ↦ c • (g x * f x) := by
            filter_upwards [Lp.coeFn_smul c f] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
          rw [integral_congr_ae h_ae, integral_smul, RingHom.id_apply] }
      ‖g‖
      (fun f ↦ norm_integral_linfty_mul_l1_le g f)
  map_add' g₁ g₂ := by
    ext f
    change ∫ x, (g₁ + g₂) x * f x ∂μ = ∫ x, g₁ x * f x ∂μ + ∫ x, g₂ x * f x ∂μ
    have h_ae : (fun x ↦ (g₁ + g₂) x * f x) =ᵐ[μ]
        fun x ↦ g₁ x * f x + g₂ x * f x := by
      filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
      rw [hx, Pi.add_apply, add_mul]
    rw [integral_congr_ae h_ae,
      integral_add (integrable_linfty_mul_l1 g₁ f) (integrable_linfty_mul_l1 g₂ f)]
  map_smul' c g := by
    ext f
    change ∫ x, (c • g) x * f x ∂μ = c • ∫ x, g x * f x ∂μ
    have h_ae : (fun x ↦ (c • g) x * f x) =ᵐ[μ] fun x ↦ c • (g x * f x) := by
      filter_upwards [Lp.coeFn_smul c g] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae h_ae, integral_smul]

private theorem linftyToL1DualLM_eq_zero_of_mem_null [RCLike 𝕜] {g : Lp 𝕜 ∞ μ}
    (hg : g ∈ linftyNullSubmodule 𝕜 𝕜 μ) :
    linftyToL1DualLM 𝕜 μ g = 0 := by
  ext f
  change ∫ x, g x * f x ∂μ = 0
  have h_fin_ae : FiniteMeasureAEEq μ (fun x ↦ g x * f x) (0 : X → 𝕜) := by
    rw [finiteMeasureAEEq_def]
    intro s hs
    filter_upwards [mem_linftyNullSubmodule_iff.mp hg s hs] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have h_ae : (fun x ↦ g x * f x) =ᵐ[μ] (0 : X → 𝕜) :=
    (finiteMeasureAEEq_iff_ae_eq_of_memLp one_ne_zero ENNReal.coe_ne_top
      (memLp_one_iff_integrable.mpr (integrable_linfty_mul_l1 g f)) (MemLp.zero)).mp h_fin_ae
  rw [integral_congr_ae h_ae, Pi.zero_def, integral_zero]

private theorem norm_quotient_mk_le_of_forall_mInfty [RCLike 𝕜] (g : Lp 𝕜 ∞ μ) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ s : MInfty μ,
      ‖linftyRestrictIndicator s.1 (measurableSet_of_mem_mInfty s.2) g‖ ≤ c) :
    ‖(Submodule.Quotient.mk g : LinftyQt 𝕜 𝕜 μ)‖ ≤ c := by
  set g' := (Lp.aestronglyMeasurable g).mk g
  have hg'_ae : (g : X → 𝕜) =ᵐ[μ] g' := (Lp.aestronglyMeasurable g).ae_eq_mk
  set S := {x : X | c < ‖g' x‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const
      (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.norm.measurable
  have h_sub : g - linftyRestrictIndicator Sᶜ hS_meas.compl g ∈ linftyNullSubmodule 𝕜 𝕜 μ := by
    rw [mem_linftyNullSubmodule_iff]
    intro F hF
    have hSF : S ∩ F ∈ MInfty μ := mem_mInfty_iff.mpr
      ⟨hS_meas.inter (measurableSet_of_mem_mInfty hF),
        (measure_mono inter_subset_right).trans_lt (measure_lt_top_of_mem_mInfty hF)⟩
    have hSF_meas := measurableSet_of_mem_mInfty hSF
    have h_ae_le : ∀ᵐ x ∂μ.restrict (S ∩ F), ‖g x‖ ≤ c := by
      have h_ess : ∀ᵐ x ∂μ.restrict (S ∩ F), ‖g x‖ₑ ≤ eLpNorm g ∞ (μ.restrict (S ∩ F)) := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g).restrict]
        exact ae_le_eLpNormEssSup
      have hfin : eLpNorm g ∞ (μ.restrict (S ∩ F)) ≠ ∞ :=
        ((eLpNorm_mono_measure (⇑g) Measure.restrict_le_self).trans_lt (Lp.eLpNorm_lt_top g)).ne
      filter_upwards [h_ess] with x hx
      have h1 : ‖g x‖ ≤ (eLpNorm g ∞ (μ.restrict (S ∩ F))).toReal := by
        rwa [← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm]
      rw [← norm_linftyRestrictIndicator (S ∩ F) hSF_meas g] at h1
      exact h1.trans (h ⟨S ∩ F, hSF⟩)
    have h_null : μ (S ∩ F) = 0 := by
      by_contra hpos
      have h_false : ∀ᵐ x ∂μ.restrict (S ∩ F), False := by
        filter_upwards [h_ae_le, ae_restrict_of_ae hg'_ae, ae_restrict_mem hSF_meas]
          with x hx1 hx2 hxSF
        exact (hx1.trans_lt (hx2.symm ▸ hxSF.1)).false
      have h0 := ae_iff.mp h_false
      simp [hpos] at h0
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub g _),
      ae_restrict_of_ae (coeFn_linftyRestrictIndicator Sᶜ hS_meas.compl g),
      (ae_restrict_iff' (measurableSet_of_mem_mInfty hF)).mpr
        ((measure_eq_zero_iff_ae_notMem.mp h_null).mono fun x hx hxF hxS ↦ hx ⟨hxS, hxF⟩)]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, indicator_of_mem h3, sub_self, Pi.zero_apply]
  have h_mk : (Submodule.Quotient.mk g : LinftyQt 𝕜 𝕜 μ) =
      Submodule.Quotient.mk (linftyRestrictIndicator Sᶜ hS_meas.compl g) :=
    (Submodule.Quotient.eq _).mpr h_sub
  rw [h_mk]
  refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [coeFn_linftyRestrictIndicator Sᶜ hS_meas.compl g, hg'_ae] with x h1 h2
  rw [h1, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hx : x ∈ Sᶜ
  · rw [indicator_of_mem hx, h2]; exact not_lt.mp hx
  · rw [indicator_of_notMem hx, norm_zero]; exact hc

private theorem norm_linftyToL1DualLM [RCLike 𝕜] (g : Lp 𝕜 ∞ μ) :
    ‖linftyToL1DualLM 𝕜 μ g‖ = ‖(Submodule.Quotient.mk g : LinftyQt 𝕜 𝕜 μ)‖ := by
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨m, hm_eq, hm_lt⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk g : LinftyQt 𝕜 𝕜 μ) hε
    have hsub : m - g ∈ linftyNullSubmodule 𝕜 𝕜 μ :=
      (Submodule.Quotient.eq (linftyNullSubmodule 𝕜 𝕜 μ)).mp hm_eq
    have h_eq : linftyToL1DualLM 𝕜 μ m = linftyToL1DualLM 𝕜 μ g := by
      rw [← sub_eq_zero, ← map_sub]
      exact linftyToL1DualLM_eq_zero_of_mem_null hsub
    have h_le : ‖linftyToL1DualLM 𝕜 μ m‖ ≤ ‖m‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg m) (fun f ↦ norm_integral_linfty_mul_l1_le m f)
    rw [← h_eq]
    exact h_le.trans_lt hm_lt
  · refine norm_quotient_mk_le_of_forall_mInfty g (norm_nonneg _) fun s ↦ ?_
    have hs_meas : MeasurableSet s.1 := measurableSet_of_mem_mInfty s.2
    set ν := μ.restrict s.1
    have : IsFiniteMeasure ν :=
      isFiniteMeasure_restrict.mpr (measure_lt_top_of_mem_mInfty s.2).ne
    rw [norm_linftyRestrictIndicator]
    have h_eLp : eLpNorm (⇑g) ∞ ν ≤ ‖linftyToL1DualLM 𝕜 μ g‖ₑ := by
      refine (Lp.aestronglyMeasurable g).restrict.eLpNorm_top_le_of_forall_enorm_integral_mul_le
        fun u hu ↦ ?_
      have hu_ind : MemLp (s.1.indicator ⇑u) 1 μ :=
        (memLp_indicator_iff_restrict hs_meas.nullMeasurableSet).mpr hu
      let f : Lp 𝕜 1 μ := hu_ind.toLp (s.1.indicator ⇑u)
      have h_ae : (fun x ↦ g x * f x) =ᵐ[μ] s.1.indicator (fun x ↦ g x * u x) := by
        filter_upwards [hu_ind.coeFn_toLp] with x hx
        rw [hx]
        by_cases hxs : x ∈ s.1 <;> simp [hxs]
      have h_int : ∫ x, g x * u x ∂ν = linftyToL1DualLM 𝕜 μ g f := by
        change ∫ x in s.1, g x * u x ∂μ = ∫ x, g x * f x ∂μ
        rw [integral_congr_ae h_ae, integral_indicator hs_meas]
      have hf_enorm : ‖f‖ₑ = eLpNorm (⇑u) 1 ν := by
        rw [Lp.eNorm_def, eLpNorm_congr_ae hu_ind.coeFn_toLp,
          eLpNorm_indicator_eq_eLpNorm_restrict hs_meas.nullMeasurableSet]
      rw [h_int, ← hf_enorm]
      exact ContinuousLinearMap.le_opENorm (linftyToL1DualLM 𝕜 μ g) f
    simpa using ENNReal.toReal_mono eNorm_ne_top h_eLp

/-- The canonical linear isometry $L^\infty_{qt}(X, \mu) \to (L^1(X, \mu))^*$ sending
$[g]_{\AC} \in L^\infty_{qt}(X, \mu)$ to the continuous linear functional
$\Lambda_g(f) = \int_X g f \, d\mu$ (`main.tex:192-200`). -/
noncomputable def linftyQtToL1Dual (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) :
    LinftyQt 𝕜 𝕜 μ →ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ) where
  toLinearMap :=
    Submodule.liftQ (linftyNullSubmodule 𝕜 𝕜 μ) (linftyToL1DualLM 𝕜 μ)
      fun _ hg ↦ linftyToL1DualLM_eq_zero_of_mem_null hg
  norm_map' q := by
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact norm_linftyToL1DualLM g

@[simp]
theorem linftyQtToL1Dual_mk_apply [RCLike 𝕜] (g : Lp 𝕜 ∞ μ) (f : Lp 𝕜 1 μ) :
    linftyQtToL1Dual 𝕜 μ (Submodule.Quotient.mk g) f = ∫ x, g x * f x ∂μ := by rfl

/-- **Section 5, Theorem 5.2 (Valid Direction `(ii) → (i)`)** (`main.tex:192-200`):
If $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$, then the canonical linear isometry
`linftyQtToL1Dual 𝕜 μ` is surjective, so $(L^1(X, \mu))^*$ is canonically isometrically
isomorphic to $L^\infty_{qt}(X, \mu)$. -/
theorem thm4_2_l1_dual_isomorphic_linftyQt_of_iSup_lt_top (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X)
    (h_sup : (⨆ s ∈ MInfty μ, μ s) < ∞) :
    Function.Surjective (linftyQtToL1Dual 𝕜 μ) := by
  intro Λ
  obtain ⟨E1, hE1, h_null⟩ := (thm4_2_repaired_single_set_reduction_iff μ).mp h_sup
  have hE1_meas : MeasurableSet E1 := measurableSet_of_mem_mInfty hE1
  let ν := μ.restrict E1
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (measure_lt_top_of_mem_mInfty hE1).ne
  let extL1_fn (u : Lp 𝕜 1 ν) : Lp 𝕜 1 μ :=
    ((memLp_indicator_iff_restrict hE1_meas.nullMeasurableSet).mpr (Lp.memLp u)).toLp
      (E1.indicator ⇑u)
  let extL1 : Lp 𝕜 1 ν →L[𝕜] Lp 𝕜 1 μ :=
    LinearMap.mkContinuous
      { toFun := extL1_fn
        map_add' := fun u₁ u₂ ↦ by
          apply Lp.ext
          have h1 := ((memLp_indicator_iff_restrict hE1_meas.nullMeasurableSet).mpr
            (Lp.memLp (u₁ + u₂))).coeFn_toLp
          have h2 := ((memLp_indicator_iff_restrict hE1_meas.nullMeasurableSet).mpr
            (Lp.memLp u₁)).coeFn_toLp
          have h3 := ((memLp_indicator_iff_restrict hE1_meas.nullMeasurableSet).mpr
            (Lp.memLp u₂)).coeFn_toLp
          filter_upwards [h1, Lp.coeFn_add (extL1_fn u₁) (extL1_fn u₂), h2, h3,
            (ae_restrict_iff' hE1_meas).mp (Lp.coeFn_add u₁ u₂)]
            with x hx1 hx_add hx2 hx3 hx4
          change (extL1_fn (u₁ + u₂)) x = (extL1_fn u₁ + extL1_fn u₂) x
          rw [hx1, hx_add, Pi.add_apply, hx2, hx3]
          by_cases hxE1 : x ∈ E1
          · rw [indicator_of_mem hxE1, indicator_of_mem hxE1, indicator_of_mem hxE1]
            exact hx4 hxE1
          · simp [hxE1]
        map_smul' := fun c u ↦ by
          apply Lp.ext
          have h1 := ((memLp_indicator_iff_restrict hE1_meas.nullMeasurableSet).mpr
            (Lp.memLp (c • u))).coeFn_toLp
          have h2 := ((memLp_indicator_iff_restrict hE1_meas.nullMeasurableSet).mpr
            (Lp.memLp u)).coeFn_toLp
          filter_upwards [h1, Lp.coeFn_smul c (extL1_fn u), h2,
            (ae_restrict_iff' hE1_meas).mp (Lp.coeFn_smul c u)]
            with x hx1 hx_smul hx2 hx3
          simp only [RingHom.id_apply]
          change (extL1_fn (c • u)) x = (c • extL1_fn u) x
          rw [hx1, hx_smul, Pi.smul_apply, hx2]
          by_cases hxE1 : x ∈ E1 <;> simp [hxE1, hx3] }
      1
      (fun u ↦ by
        rw [one_mul]
        change ‖extL1_fn u‖ ≤ ‖u‖
        rw [Lp.norm_toLp, Lp.norm_def,
          eLpNorm_indicator_eq_eLpNorm_restrict hE1_meas.nullMeasurableSet])
  let Λ₁ : StrongDual 𝕜 (Lp 𝕜 1 ν) := Λ.comp extL1
  let toL1 : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 1 ν :=
    Lp.ofExponentLEL 𝕜 𝕜 (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  let Λ₂ : StrongDual 𝕜 (Lp 𝕜 2 ν) := Λ₁.comp toL1
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let h₂ : Lp 𝕜 2 ν := (Lp.dualEquiv 𝕜 ν 2 2 h12 h2_top).symm Λ₂
  have hh₂_top : eLpNorm (⇑h₂) ∞ ν ≤ ‖Λ₁‖ₑ := by
    refine (Lp.aestronglyMeasurable h₂).eLpNorm_top_le_of_forall_enorm_integral_mul_le
      fun φ hφ₁ ↦ ?_
    have hφ₂ : MemLp (⇑φ) 2 ν := by
      simpa using φ.memLp_indicator (p := 2) (μ := ν) MeasurableSet.univ (measure_ne_top ν univ)
    have h_toL1 : toL1 (hφ₂.toLp ⇑φ) = hφ₁.toLp ⇑φ := by
      apply Lp.ext
      rw [Lp.coeFn_ofExponentLEL]
      exact hφ₂.coeFn_toLp.trans hφ₁.coeFn_toLp.symm
    have h_int_eq : Λ₁ (hφ₁.toLp ⇑φ) = ∫ x, h₂ x * (hφ₁.toLp ⇑φ) x ∂ν := by
      have h_eq1 : Λ₁ (hφ₁.toLp ⇑φ) = Λ₂ (hφ₂.toLp ⇑φ) := by rw [← h_toL1]; rfl
      have h_eq2 := Lp.integral_dualEquiv_symm_mul (p := 2) (q := 2) h12 h2_top Λ₂ (hφ₂.toLp ⇑φ)
      rw [h_eq1, ← h_eq2]
      refine integral_congr_ae ?_
      filter_upwards [hφ₂.coeFn_toLp, hφ₁.coeFn_toLp] with x hx2 hx1
      change h₂ x * _ = h₂ x * _
      rw [hx2, hx1]
    exact Lp.enorm_integral_mul_le_of_apply_eq Λ₁ hφ₁ h_int_eq
  have hh₂_mem_top : MemLp (⇑h₂) ∞ ν := hh₂_top.trans_lt eNorm_lt_top
  have hg_mem : MemLp (E1.indicator ⇑h₂) ∞ μ :=
    (memLp_indicator_iff_restrict hE1_meas.nullMeasurableSet).mpr hh₂_mem_top
  let g : Lp 𝕜 ∞ μ := hg_mem.toLp (E1.indicator ⇑h₂)
  refine ⟨Submodule.Quotient.mk g, ContinuousLinearMap.ext fun f ↦ ?_⟩
  refine Lp.induction (p := 1) ENNReal.coe_ne_top
    (fun f ↦ linftyQtToL1Dual 𝕜 μ (Submodule.Quotient.mk g) f = Λ f) ?_ ?_
    (isClosed_eq (linftyQtToL1Dual 𝕜 μ (Submodule.Quotient.mk g)).continuous Λ.continuous) f
  · intro c s hs hμs
    have hs_in : s ∈ MInfty μ := mem_mInfty_iff.mpr ⟨hs, hμs⟩
    have hs_diff0 : μ (s \ E1) = 0 := h_null s hs_in
    let v₂ : Lp 𝕜 2 ν := indicatorConstLp (μ := ν) 2 hs (measure_ne_top ν s) c
    let v₁ : Lp 𝕜 1 ν := indicatorConstLp (μ := ν) 1 hs (measure_ne_top ν s) c
    have hv₂_coe : ⇑v₂ =ᵐ[ν] s.indicator fun _ ↦ c := indicatorConstLp_coeFn
    have hv₁_coe : ⇑v₁ =ᵐ[ν] s.indicator fun _ ↦ c := indicatorConstLp_coeFn
    have h_ind_coe : ⇑(indicatorConstLp (μ := μ) 1 hs hμs.ne c) =ᵐ[μ] s.indicator fun _ ↦ c :=
      indicatorConstLp_coeFn
    have hv_toL1 : toL1 v₂ = v₁ := by
      apply Lp.ext
      rw [Lp.coeFn_ofExponentLEL]
      exact hv₂_coe.trans hv₁_coe.symm
    have hv_ext : extL1 v₁ = indicatorConstLp (μ := μ) 1 hs hμs.ne c := by
      apply Lp.ext
      have h1 := ((memLp_indicator_iff_restrict hE1_meas.nullMeasurableSet).mpr
        (Lp.memLp v₁)).coeFn_toLp
      filter_upwards [h1, (ae_restrict_iff' hE1_meas).mp hv₁_coe,
        h_ind_coe, measure_eq_zero_iff_ae_notMem.mp hs_diff0]
        with x hx1 hx2 hx3 hx_not_diff
      change (extL1_fn v₁) x = _
      rw [hx1, hx3]
      by_cases hxs : x ∈ s
      · have hxE1 : x ∈ E1 := by by_contra hxE1; exact hx_not_diff ⟨hxs, hxE1⟩
        rw [indicator_of_mem hxE1, hx2 hxE1, indicator_of_mem hxs]
      · by_cases hxE1 : x ∈ E1
        · rw [indicator_of_mem hxE1, hx2 hxE1, indicator_of_notMem hxs]
        · rw [indicator_of_notMem hxE1, indicator_of_notMem hxs]
    have h_rhs : Λ (indicatorConstLp (μ := μ) 1 hs hμs.ne c) =
        ∫ x, h₂ x * s.indicator (fun _ ↦ c) x ∂ν := by
      have h_eq1 : Λ (indicatorConstLp (μ := μ) 1 hs hμs.ne c) = Λ₂ v₂ := by
        rw [← hv_ext]; change Λ₁ v₁ = _; rw [← hv_toL1]; rfl
      have h_eq2 := Lp.integral_dualEquiv_symm_mul (p := 2) (q := 2) h12 h2_top Λ₂ v₂
      rw [h_eq1, ← h_eq2]
      refine integral_congr_ae ?_
      filter_upwards [hv₂_coe] with x hx
      change h₂ x * _ = _
      rw [hx]
    have h_lhs : linftyQtToL1Dual 𝕜 μ (Submodule.Quotient.mk g)
        (indicatorConstLp (μ := μ) 1 hs hμs.ne c) =
        ∫ x, h₂ x * s.indicator (fun _ ↦ c) x ∂ν := by
      rw [linftyQtToL1Dual_mk_apply]
      have h_ae : (fun x ↦ g x * indicatorConstLp (μ := μ) 1 hs hμs.ne c x) =ᵐ[μ]
          E1.indicator (fun x ↦ h₂ x * s.indicator (fun _ ↦ c) x) := by
        filter_upwards [hg_mem.coeFn_toLp, h_ind_coe] with x hx1 hx2
        rw [hx1, hx2]
        by_cases hxE1 : x ∈ E1 <;> simp [hxE1]
      rw [integral_congr_ae h_ae, integral_indicator hE1_meas]
    change linftyQtToL1Dual 𝕜 μ (Submodule.Quotient.mk g)
        (indicatorConstLp (μ := μ) 1 hs hμs.ne c) =
      Λ (indicatorConstLp (μ := μ) 1 hs hμs.ne c)
    rw [h_lhs, h_rhs]
  · intro u₁ u₂ hu₁ hu₂ _ h1 h2
    rw [map_add, map_add, h1, h2]

/-- The canonical isometric isomorphism $L^\infty_{qt}(X, \mu) \simeq (L^1(X, \mu))^*$ when
$\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$ (`main.tex:192-200`). -/
noncomputable def l1DualEquivLinftyQtOfSupLtTop (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X)
    (h_sup : (⨆ s ∈ MInfty μ, μ s) < ∞) :
    LinftyQt 𝕜 𝕜 μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ) :=
  LinearIsometryEquiv.ofSurjective (linftyQtToL1Dual 𝕜 μ)
    (thm4_2_l1_dual_isomorphic_linftyQt_of_iSup_lt_top 𝕜 μ h_sup)

/-- **Counterexample to the unproved converse `(i) → (ii)` of Theorem 5.2 (final theorem of
Section 5)** (`main.tex:192-200`, `README.md` `## Formalization Notes`):
On $(X, \mu) = (\mathbb{N}, \text{Measure.count})$,
$\sup_{E \in \mathscr{M}_\infty} \mu(E) = \infty$ (so condition (ii) fails), yet
`linftyQtToL1Dual 𝕜 (Measure.count : Measure ℕ)` is surjective (giving the canonical isometric
isomorphism $L^\infty_{qt}(\mathbb{N}, \mu) \simeq (L^1(\mathbb{N}, \mu))^*$, so condition (i)
holds). -/
theorem counterexample_thm4_2_converse_nat_count (𝕜 : Type*) [RCLike 𝕜] :
    (⨆ s ∈ MInfty (Measure.count : Measure ℕ), (Measure.count : Measure ℕ) s) = ∞ ∧
      Function.Surjective (linftyQtToL1Dual 𝕜 (Measure.count : Measure ℕ)) := by
  refine ⟨?_, ?_⟩
  · rw [eq_top_iff]
    refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
    let s : Set ℕ := ↑(Finset.range n)
    have hs_meas : MeasurableSet s := (Finset.range n).measurableSet
    have hs_count : (Measure.count : Measure ℕ) s = n := by
      rw [Measure.count_apply_finset, Finset.card_range]
    have hs_mem : s ∈ MInfty (Measure.count : Measure ℕ) :=
      mem_mInfty_iff.mpr ⟨hs_meas, hs_count ▸ ENNReal.natCast_lt_top n⟩
    exact hn.trans_le (hs_count ▸
      le_iSup₂ (f := fun s (_ : s ∈ MInfty (Measure.count : Measure ℕ)) ↦
        (Measure.count : Measure ℕ) s) s hs_mem)
  · intro Λ
    let ν : Measure ℕ := Measure.count
    let g_fn : ℕ → 𝕜 := fun n ↦
      Λ (indicatorConstLp (μ := ν) 1 (measurableSet_singleton n) (by simp [ν]) 1)
    have hg_mem : MemLp g_fn ∞ ν := by
      refine memLp_top_of_bound continuous_of_discreteTopology.aestronglyMeasurable ‖Λ‖
        (Eventually.of_forall fun n ↦ ?_)
      have h_norm1 :
          ‖indicatorConstLp (μ := ν) 1 (measurableSet_singleton n) (by simp [ν]) (1 : 𝕜)‖ = 1 := by
        rw [norm_indicatorConstLp (by simp) (by simp)]
        simp [ν, Measure.real]
      calc ‖g_fn n‖
          ≤ ‖Λ‖ * ‖indicatorConstLp (μ := ν) 1 (measurableSet_singleton n)
              (by simp [ν]) (1 : 𝕜)‖ := ContinuousLinearMap.le_opNorm Λ _
        _ = ‖Λ‖ := by rw [h_norm1, mul_one]
    let g : Lp 𝕜 ∞ ν := hg_mem.toLp g_fn
    refine ⟨Submodule.Quotient.mk g, ?_⟩
    rw [← sub_eq_zero]
    refine ContinuousLinearMap.eq_zero_of_apply_indicatorConstLp_singleton (p := 1)
      ENNReal.coe_ne_top (linftyQtToL1Dual 𝕜 ν (Submodule.Quotient.mk g) - Λ) fun n c ↦ ?_
    rw [sub_apply, sub_eq_zero, linftyQtToL1Dual_mk_apply]
    have h_ind_coe :
        ⇑(indicatorConstLp (μ := ν) 1 (measurableSet_singleton n) (by simp [ν]) c) =ᵐ[ν]
          ({n} : Set ℕ).indicator (fun _ ↦ c) := indicatorConstLp_coeFn
    have h_mul : (fun x ↦ g x *
        indicatorConstLp (μ := ν) 1 (measurableSet_singleton n) (by simp [ν]) c x) =ᵐ[ν]
        ({n} : Set ℕ).indicator (fun _ ↦ g_fn n * c) := by
      filter_upwards [hg_mem.coeFn_toLp, h_ind_coe] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxn : x = n <;> simp [hxn]
    rw [integral_congr_ae h_mul, integral_indicator (measurableSet_singleton n), setIntegral_const]
    have h_meas_real : ν.real {n} = 1 := by simp [ν, Measure.real]
    have hc : indicatorConstLp (μ := ν) 1 (measurableSet_singleton n) (by simp [ν]) c =
        c • indicatorConstLp (μ := ν) 1 (measurableSet_singleton n) (by simp [ν]) (1 : 𝕜) := by
      simpa using TauCeti.indicatorConstLp_smul (measurableSet_singleton n) (by simp [ν]) c (1 : 𝕜)
    rw [h_meas_real, one_smul, hc, map_smul, smul_eq_mul, mul_comm]

/-- **Explicit disproof of the claimed equivalence in Theorem 5.2 (final theorem of Section 5)**
(`main.tex:194-200`, `arXiv:1910.00422v1`, `README.md` `## Formalization Notes`): under the paper's
standing assumption of a positive measure space $(X, \mathscr{M}, \mu)$, the converse
$(i) \Rightarrow (ii)$ is false under both the canonical integral-pairing isomorphism reading and
the abstract continuous linear isomorphism reading, witnessed by
$(\mathbb{N}, \text{Measure.count})$. -/
theorem thm4_2_converse_disproof (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (∀ (X : Type) [MeasurableSpace X] (μ : Measure X),
        Function.Surjective (linftyQtToL1Dual 𝕜 μ) ↔ (⨆ s ∈ MInfty μ, μ s) < ∞) ∧
    ¬ (∀ (X : Type) [MeasurableSpace X] (μ : Measure X),
        Nonempty (LinftyQt 𝕜 𝕜 μ ≃L[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ)) ↔
          (⨆ s ∈ MInfty μ, μ s) < ∞) := by
  obtain ⟨h_top, h_surj⟩ := counterexample_thm4_2_converse_nat_count 𝕜
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h_lt := (h ℕ (Measure.count : Measure ℕ)).mp h_surj
    exact h_lt.ne h_top
  · let e : LinftyQt 𝕜 𝕜 (Measure.count : Measure ℕ) ≃L[𝕜]
        StrongDual 𝕜 (Lp 𝕜 1 (Measure.count : Measure ℕ)) :=
      (LinearIsometryEquiv.ofSurjective (linftyQtToL1Dual 𝕜 (Measure.count : Measure ℕ))
        h_surj).toContinuousLinearEquiv
    have h_lt := (h ℕ (Measure.count : Measure ℕ)).mp ⟨e⟩
    exact h_lt.ne h_top

/-- **Standing-hypothesis non-vacuity for Section 5 (Theorem 5.2)** (`main.tex:27, 194-200`): the
paper's standing assumptions (positive measure spaces) are inhabited both by finite-measure spaces
where both $(i)$ and $(ii)$ hold (e.g. a Dirac point mass) and by $\sigma$-finite infinite-measure
spaces where $(i)$ holds while $(ii)$ fails (namely $(\mathbb{N}, \text{Measure.count})$). -/
theorem thm4_2_standing_hypotheses_nonvacuous (𝕜 : Type*) [RCLike 𝕜] :
    (∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X),
        (⨆ s ∈ MInfty μ, μ s) < ∞ ∧ Function.Surjective (linftyQtToL1Dual 𝕜 μ)) ∧
    (∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X),
        (⨆ s ∈ MInfty μ, μ s) = ∞ ∧ Function.Surjective (linftyQtToL1Dual 𝕜 μ)) := by
  refine ⟨⟨Unit, inferInstance, Measure.dirac (), ?_, ?_⟩,
    ⟨ℕ, inferInstance, Measure.count, counterexample_thm4_2_converse_nat_count 𝕜⟩⟩
  · have h_le : (⨆ s ∈ MInfty (Measure.dirac ()), (Measure.dirac () : Measure Unit) s) ≤ 1 := by
      refine iSup₂_le fun s _ ↦ ?_
      calc (Measure.dirac () : Measure Unit) s
          ≤ Measure.dirac () univ := measure_mono (subset_univ s)
        _ = 1 := by simp
    exact h_le.trans_lt ENNReal.one_lt_top
  · refine thm4_2_l1_dual_isomorphic_linftyQt_of_iSup_lt_top 𝕜 (Measure.dirac ()) ?_
    have h_le : (⨆ s ∈ MInfty (Measure.dirac ()), (Measure.dirac () : Measure Unit) s) ≤ 1 := by
      refine iSup₂_le fun s _ ↦ ?_
      calc (Measure.dirac () : Measure Unit) s
          ≤ Measure.dirac () univ := measure_mono (subset_univ s)
        _ = 1 := by simp
    exact h_le.trans_lt ENNReal.one_lt_top

end Theorem4_2

end Papers.arxiv_1910_00422
