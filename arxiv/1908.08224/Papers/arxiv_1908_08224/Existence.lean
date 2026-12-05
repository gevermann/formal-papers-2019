module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pallavi U. Shikhare, Kishor D. Kucche, J.
   Vanterler da C. Sousa, "Analysis of Volterra Integrodifferential Equations with Nonlocal and
   Boundary Conditions via Picard Operator", arXiv:1908.08224v1, https://arxiv.org/abs/1908.08224.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_08224.Preliminaries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Existence and Uniqueness for Volterra Integrodifferential Equations (Section 3)

Formalizes Section 3 of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa,
*Analysis of Volterra Integrodifferential Equations with Nonlocal and Boundary Conditions via
Picard Operator* (`arXiv:1908.08224v1`):

- `IsVIDNBCSolution`: classical `C^2([0, T], ℝ)` solution to the second-order Volterra
  integrodifferential equation with nonlocal and boundary conditions (1.1)–(1.3)
  (`Definition 3.1`).
- `vidnbcIntegralOp` and `isVIDNBCSolution_iff_integral`: equivalence between `C^2([0, T], ℝ)`
  solutions of (1.1)–(1.3) and `C^1([0, T], ℝ)` fixed points of the Volterra integral operator
  (`Lemma 3.1`, Eq. (3.1)).
- `existsUnique_vidnbcSolution` and `existsUnique_vidnbcSolution_of_nonneg`: existence and
  uniqueness via Banach's contraction principle in the weighted Bielecki space
  (`Theorem 3.2`), using the corrected `∑ k, |c k|` weight bound (which coincides with the
  paper's formula whenever `0 ≤ c k`).
- `counterexample_thm1_mixed_sign`: explicit linear constant-coefficient counterexample showing
  that the paper's unguarded mixed-sign bound using `|∑ k, c k|` in `(H2)` can fail when
  coefficients have mixed signs.

## Source correspondence

- `main.tex` (`arXiv:1908.08224v1`):
  - Section 1, Eqs. (1.1)–(1.3) (`main.tex:82-89`) and Section 3, Definition 3.1
    (`main.tex:118-120`): `vidnbcFirstDeriv`, `vidnbcSecondDeriv`, `vidnbcRHS`,
    `IsVIDNBCSolution`.
  - Section 3, Lemma 3.1 and Eq. (3.1) (`main.tex:121-248`):
    `vidnbcIntegralOp`, `IsVIDNBCIntegralSolution`, `isVIDNBCSolution_iff_integral`.
  - Section 3, Theorem 3.2 (`main.tex:249-347`):
    `vidnbcContractionConst`, `vidnbcPaperContractionConst`, `picardOperator`,
    `contractingWith_picardOperator`, `existsUnique_vidnbcSolution`,
    `existsUnique_vidnbcSolution_of_nonneg`, `counterexample_thm1_mixed_sign`.

## Formalization Notes

- In Theorem 3.2 (`(H2)`, `main.tex:263` and `main.tex:284`), the triangle inequality applied to
  the nonlocal sum `∑_{k=1}^p c_k [...]` requires `∑_{k=1}^p |c_k|` rather than
  `|∑_{k=1}^p c_k|` whenever the weights `c_k` take mixed signs. See
  `counterexample_thm1_mixed_sign` and `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1908_08224

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

public section

/-! ### Problem Setup and Integral Equivalence (Definition 3.1 & Lemma 3.1) -/

/-- First derivative of `w : ℝ → ℝ` restricted to `Icc 0 T`. -/
@[expose] noncomputable def vidnbcFirstDeriv (T : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin w (Icc 0 T) t

theorem vidnbcFirstDeriv_apply (T : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    vidnbcFirstDeriv T w t = derivWithin w (Icc 0 T) t := rfl

/-- Second derivative of `w : ℝ → ℝ` restricted to `Icc 0 T`. -/
@[expose] noncomputable def vidnbcSecondDeriv (T : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin (derivWithin w (Icc 0 T)) (Icc 0 T) t

theorem vidnbcSecondDeriv_apply (T : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    vidnbcSecondDeriv T w t = derivWithin (derivWithin w (Icc 0 T)) (Icc 0 T) t := rfl

/-- Right-hand side `\mathscr{F}(s, w(s), w'(s), \int_0^s \mathscr{G}(s, \sigma, w(\sigma),
w'(\sigma))\,d\sigma)` evaluated at `s` for `w : ℝ → ℝ` on `Icc 0 T`. -/
@[expose] noncomputable def vidnbcRHS (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  F s (w s) (vidnbcFirstDeriv T w s)
    (∫ σ in (0 : ℝ)..s, G s σ (w σ) (vidnbcFirstDeriv T w σ))

theorem vidnbcRHS_apply (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ) (s : ℝ) :
    vidnbcRHS F G T w s = F s (w s) (vidnbcFirstDeriv T w s)
      (∫ σ in (0 : ℝ)..s, G s σ (w σ) (vidnbcFirstDeriv T w σ)) := rfl

/-- A function `w : ℝ → ℝ` is a classical `C^2([0, T], ℝ)` solution of the second-order Volterra
integrodifferential equation with nonlocal and boundary conditions (1.1)–(1.3)
(`Definition 3.1`). -/
@[expose] def IsVIDNBCSolution (T β w₀ : ℝ) {p : ℕ} (tNode c : Fin p → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 w (Icc 0 T) ∧
    (∀ t ∈ Icc (0 : ℝ) T, vidnbcSecondDeriv T w t = vidnbcRHS F G T w t) ∧
    (w 0 + ∑ k : Fin p, c k * w (tNode k) = w₀) ∧
    (vidnbcFirstDeriv T w T = β * vidnbcFirstDeriv T w 0)

theorem isVIDNBCSolution_iff (T β w₀ : ℝ) {p : ℕ} (tNode c : Fin p → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ) :
    IsVIDNBCSolution T β w₀ tNode c F G w ↔
      ContDiffOn ℝ 2 w (Icc 0 T) ∧
        (∀ t ∈ Icc (0 : ℝ) T, vidnbcSecondDeriv T w t = vidnbcRHS F G T w t) ∧
        (w 0 + ∑ k : Fin p, c k * w (tNode k) = w₀) ∧
        (vidnbcFirstDeriv T w T = β * vidnbcFirstDeriv T w 0) := Iff.rfl

/-- The equivalent Volterra integral operator `\mathcal{P}` from Eq. (3.1) (`main.tex:124-129`). -/
@[expose] noncomputable def vidnbcIntegralOp (T β w₀ : ℝ) {p : ℕ} (tNode c : Fin p → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  let Φ := vidnbcRHS F G T w
  let c0 := (w₀ - ∑ k : Fin p, c k *
    (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) +
      ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * Φ s)) / (1 + ∑ k : Fin p, c k)
  c0 + t / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) +
    ∫ s in (0 : ℝ)..t, (t - s) * Φ s

theorem vidnbcIntegralOp_apply (T β w₀ : ℝ) {p : ℕ} (tNode c : Fin p → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ) (t : ℝ) :
    vidnbcIntegralOp T β w₀ tNode c F G w t =
      (w₀ - ∑ k : Fin p, c k *
        (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
          ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T w s)) /
        (1 + ∑ k : Fin p, c k) +
      t / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
      ∫ s in (0 : ℝ)..t, (t - s) * vidnbcRHS F G T w s := rfl

/-- A function `w ∈ C^1([0, T], ℝ)` solves the equivalent integral equation (3.1) on `Icc 0 T`. -/
def IsVIDNBCIntegralSolution (T β w₀ : ℝ) {p : ℕ} (tNode c : Fin p → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 w (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T, w t = vidnbcIntegralOp T β w₀ tNode c F G w t

/-! ### Calculus Helpers for Volterra Kernels -/

private lemma integral_exp_mul {γ a : ℝ} (hγ : γ ≠ 0) :
    (∫ s in (0 : ℝ)..a, Real.exp (γ * s)) = (Real.exp (γ * a) - 1) / γ := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun x ↦ Real.exp (γ * x) / γ) (Real.exp (γ * s)) s := by
    intro s _
    have h1 := ((Real.hasDerivAt_exp (γ * s)).comp s ((hasDerivAt_id s).const_mul γ)).div_const γ
    simpa [Function.comp_def] using h1.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 a)]
  simp [sub_div]

private lemma continuousOn_volterra_inner {T : ℝ} (hT : 0 ≤ T) {ψ : ℝ → ℝ → ℝ}
    (hψ : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (Icc 0 T ×ˢ Icc 0 T)) :
    ContinuousOn (fun s ↦ ∫ σ in (0 : ℝ)..s, ψ s σ) (Icc 0 T) := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have huc : UniformContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (Icc 0 T ×ˢ Icc 0 T) :=
    hK.uniformContinuousOn_of_continuous hψ
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, huc₁⟩ := huc (ε / (2 * (T + 1))) (div_pos hε (by linarith))
  refine ⟨min δ₁ (ε / (2 * M')), lt_min hδ₁ (div_pos hε (by positivity)), fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hdist1 : |s - s₀| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : |s - s₀| < ε / (2 * M') := lt_of_lt_of_le hdist (min_le_right _ _)
  have hint_s : IntervalIntegrable (fun σ ↦ ψ s σ) volume 0 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.1]
    exact hψ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun σ hσ ↦ ⟨hs, hσ.1, hσ.2.trans hs.2⟩)
  have hint_s₀ : IntervalIntegrable (fun σ ↦ ψ s σ) volume 0 s₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs₀.1]
    exact hψ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun σ hσ ↦ ⟨hs, hσ.1, hσ.2.trans hs₀.2⟩)
  have hint_s₀' : IntervalIntegrable (fun σ ↦ ψ s₀ σ) volume 0 s₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs₀.1]
    exact hψ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun σ hσ ↦ ⟨hs₀, hσ.1, hσ.2.trans hs₀.2⟩)
  have hsplit : (∫ σ in (0 : ℝ)..s, ψ s σ) - (∫ σ in (0 : ℝ)..s₀, ψ s₀ σ) =
      (∫ σ in (0 : ℝ)..s₀, (ψ s σ - ψ s₀ σ)) + (∫ σ in s₀..s, ψ s σ) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_s₀
      (hint_s₀.symm.trans hint_s)
    rw [← hadd, intervalIntegral.integral_sub hint_s₀ hint_s₀']
    ring
  rw [hsplit]
  have hterm1 : |∫ σ in (0 : ℝ)..s₀, (ψ s σ - ψ s₀ σ)| ≤ (ε / (2 * (T + 1))) * s₀ := by
    have hb : ‖∫ σ in (0 : ℝ)..s₀, (ψ s σ - ψ s₀ σ)‖ ≤ (ε / (2 * (T + 1))) * |s₀ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_
      rw [uIoc_of_le hs₀.1] at hσ
      have hσ_mem : σ ∈ Icc (0 : ℝ) T := ⟨hσ.1.le, hσ.2.trans hs₀.2⟩
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (huc₁ (s, σ) ⟨hs, hσ_mem⟩ (s₀, σ) ⟨hs₀, hσ_mem⟩ ?_).le
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hdist1, by simpa using hδ₁⟩
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs₀.1] at hb
  have hterm2 : |∫ σ in s₀..s, ψ s σ| ≤ M' * |s - s₀| := by
    have hb : ‖∫ σ in s₀..s, ψ s σ‖ ≤ M' * |s - s₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_
      have hσ_mem : σ ∈ Icc (0 : ℝ) T := by
        rcases le_total s₀ s with hle | hle
        · rw [uIoc_of_le hle] at hσ
          exact ⟨hs₀.1.trans hσ.1.le, hσ.2.trans hs.2⟩
        · rw [uIoc_of_ge hle] at hσ
          exact ⟨hs.1.trans hσ.1.le, hσ.2.trans hs₀.2⟩
      exact le_trans (hM (s, σ) ⟨hs, hσ_mem⟩) (le_max_left M 1)
    rwa [Real.norm_eq_abs] at hb
  have h1_lt : (ε / (2 * (T + 1))) * s₀ < ε / 2 := by
    calc
      (ε / (2 * (T + 1))) * s₀ ≤ (ε / (2 * (T + 1))) * T :=
        mul_le_mul_of_nonneg_left hs₀.2 (by positivity)
      _ < (ε / (2 * (T + 1))) * (T + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      _ = ε / 2 := by field_simp
  have h2_lt : M' * |s - s₀| < ε / 2 := by
    calc
      M' * |s - s₀| < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left hdist2 hM'_pos
      _ = ε / 2 := by field_simp
  calc
    |(∫ σ in (0 : ℝ)..s₀, (ψ s σ - ψ s₀ σ)) + (∫ σ in s₀..s, ψ s σ)|
        ≤ |∫ σ in (0 : ℝ)..s₀, (ψ s σ - ψ s₀ σ)| + |∫ σ in s₀..s, ψ s σ| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hterm1 h1_lt) (lt_of_le_of_lt hterm2 h2_lt)
    _ = ε := add_halves ε

/-- Continuity of `vidnbcRHS F G T w` on `Icc 0 T` when `w ∈ C^1([0, T], ℝ)` and `F, G` are
continuous. -/
theorem continuousOn_vidnbcRHS {T : ℝ} (hT : 0 < T) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 T)) :
    ContinuousOn (vidnbcRHS F G T w) (Icc 0 T) := by
  have hw0 : ContinuousOn w (Icc 0 T) := hw.continuousOn
  have hw1 : ContinuousOn (vidnbcFirstDeriv T w) (Icc 0 T) :=
    (hw.derivWithin (uniqueDiffOn_Icc hT) (m := 0) le_rfl).continuousOn
  have hψ : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2 (w q.2) (vidnbcFirstDeriv T w q.2))
      (Icc 0 T ×ˢ Icc 0 T) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ w q.2) (Icc 0 T ×ˢ Icc 0 T) :=
      hw0.comp continuousOn_snd fun _ hq ↦ hq.2
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ vidnbcFirstDeriv T w q.2) (Icc 0 T ×ˢ Icc 0 T) :=
      hw1.comp continuousOn_snd fun _ hq ↦ hq.2
    refine hG.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk (h1.prodMk h2))) ?_
    intro q hq
    exact ⟨hq.1, hq.2, trivial⟩
  have hinner : ContinuousOn (fun s ↦ ∫ σ in (0 : ℝ)..s, G s σ (w σ) (vidnbcFirstDeriv T w σ))
      (Icc 0 T) :=
    continuousOn_volterra_inner hT.le hψ
  refine hF.comp (continuousOn_id.prodMk (hw0.prodMk (hw1.prodMk hinner))) ?_
  intro s hs
  exact ⟨hs, trivial⟩

private lemma volterra_kernel_eq_sub {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, (t - s) * φ s) =
      t * (∫ s in (0 : ℝ)..t, φ s) - ∫ s in (0 : ℝ)..t, s * φ s := by
  have h1 : IntervalIntegrable (fun s ↦ t * φ s) volume 0 t :=
    (continuous_const.mul hφ).intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s ↦ s * φ s) volume 0 t :=
    (continuous_id.mul hφ).intervalIntegrable 0 t
  have hfun : (fun s ↦ (t - s) * φ s) = (fun s ↦ t * φ s - s * φ s) := by
    ext s; ring
  rw [hfun, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]

private lemma hasDerivAt_volterra_kernel {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, (x - s) * φ s) (∫ s in (0 : ℝ)..t, φ s) t := by
  have hI1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, φ s) (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 t)
      (hφ.stronglyMeasurableAtFilter volume (nhds t)) hφ.continuousAt
  have hI2 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, s * φ s) (t * φ t) t :=
    intervalIntegral.integral_hasDerivAt_right ((continuous_id.mul hφ).intervalIntegrable 0 t)
      ((continuous_id.mul hφ).stronglyMeasurableAtFilter volume (nhds t))
      (continuous_id.mul hφ).continuousAt
  have hprod : HasDerivAt (fun x ↦ x * ∫ s in (0 : ℝ)..x, φ s)
      (1 * (∫ s in (0 : ℝ)..t, φ s) + t * φ t) t :=
    (hasDerivAt_id t).mul hI1
  have hsub := hprod.sub hI2
  have hval : 1 * (∫ s in (0 : ℝ)..t, φ s) + t * φ t - t * φ t = ∫ s in (0 : ℝ)..t, φ s := by
    ring
  rw [hval] at hsub
  have heq : (fun x ↦ ∫ s in (0 : ℝ)..x, (x - s) * φ s) =
      (fun x ↦ x * (∫ s in (0 : ℝ)..x, φ s) - ∫ s in (0 : ℝ)..x, s * φ s) := by
    ext x
    exact volterra_kernel_eq_sub hφ x
  rwa [heq]

private lemma integral_integral_eq_volterra_kernel {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, ∫ σ in (0 : ℝ)..s, φ σ) = ∫ s in (0 : ℝ)..t, (t - s) * φ s := by
  let g1 : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, ∫ σ in (0 : ℝ)..s, φ σ
  let g2 : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, (x - s) * φ s
  have hI1_cont : Continuous (fun s ↦ ∫ σ in (0 : ℝ)..s, φ σ) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφ.intervalIntegrable a b) 0
  have hg1 : ∀ x : ℝ, HasDerivAt g1 (∫ σ in (0 : ℝ)..x, φ σ) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hI1_cont.intervalIntegrable 0 x)
      (hI1_cont.stronglyMeasurableAtFilter volume (nhds x)) hI1_cont.continuousAt
  have hg2 : ∀ x : ℝ, HasDerivAt g2 (∫ σ in (0 : ℝ)..x, φ σ) x := fun x ↦
    hasDerivAt_volterra_kernel hφ x
  have hdiff_deriv : ∀ x : ℝ, HasDerivAt (g1 - g2) 0 x := fun x ↦ by
    have hsub := (hg1 x).sub (hg2 x)
    rwa [sub_self] at hsub
  have hconst : (g1 - g2) t = (g1 - g2) 0 :=
    is_const_of_deriv_eq_zero (fun x ↦ (hdiff_deriv x).differentiableAt)
      (fun x ↦ (hdiff_deriv x).deriv) t 0
  have h0 : g1 0 - g2 0 = 0 := by
    simp [g1, g2]
  have ht_sub : g1 t - g2 t = (g1 - g2) t := rfl
  have h0_sub : g1 0 - g2 0 = (g1 - g2) 0 := rfl
  linarith

/-! ### Equivalence Lemma (Lemma 3.1, Eq. (3.1)) -/

/-- **Integral equivalence lemma** (`Lemma 3.1`, Eq. (3.1)): a function `w ∈ C^2([0, T], ℝ)`
is a solution of VIDNBC (1.1)–(1.3) if and only if `w ∈ C^1([0, T], ℝ)` solves the Volterra
integral equation (3.1). -/
theorem isVIDNBCSolution_iff_integral {T β w₀ : ℝ} (hT : 0 < T) (hβ : 1 < β) {p : ℕ}
    {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc : 1 + ∑ k : Fin p, c k ≠ 0) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {w : ℝ → ℝ} :
    IsVIDNBCSolution T β w₀ tNode c F G w ↔
      IsVIDNBCIntegralSolution T β w₀ tNode c F G w := by
  have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
  constructor
  · rintro ⟨hw2, hode, hnonloc, hbdry⟩
    have hw1 : ContDiffOn ℝ 1 w (Icc 0 T) := hw2.of_le (by norm_num)
    refine ⟨hw1, ?_⟩
    have hΦ_contOn : ContinuousOn (vidnbcRHS F G T w) (Icc 0 T) :=
      continuousOn_vidnbcRHS hT hF hG hw1
    let φ : ℝ → ℝ := fun s ↦ vidnbcRHS F G T w (clampIcc hT.le s).1
    have hφ_cont : Continuous φ :=
      hΦ_contOn.comp_continuous (continuous_subtype_val.comp (continuous_clampIcc hT.le))
        (fun s ↦ (clampIcc hT.le s).2)
    have hφ_eq : ∀ s ∈ Icc (0 : ℝ) T, φ s = vidnbcRHS F G T w s := fun s hs ↦ by
      simp [φ, clampIcc_of_mem hT.le hs]
    have hw'_cd : ContDiffOn ℝ 1 (vidnbcFirstDeriv T w) (Icc 0 T) :=
      hw2.derivWithin (uniqueDiffOn_Icc hT) (m := 1) (by norm_num)
    have hw''_cont : ContinuousOn (vidnbcSecondDeriv T w) (Icc 0 T) :=
      (hw'_cd.derivWithin (uniqueDiffOn_Icc hT) (m := 0) le_rfl).continuousOn
    have hw'_eq : ∀ t ∈ Icc (0 : ℝ) T,
        vidnbcFirstDeriv T w t = vidnbcFirstDeriv T w 0 + ∫ s in (0 : ℝ)..t, φ s := by
      intro t ht
      have hftc : (∫ s in (0 : ℝ)..t, vidnbcSecondDeriv T w s) =
          vidnbcFirstDeriv T w t - vidnbcFirstDeriv T w 0 := by
        rcases eq_or_lt_of_le ht.1 with ht0 | ht0
        · rw [← ht0, intervalIntegral.integral_same, sub_self]
        · have hint_w'' : IntervalIntegrable (vidnbcSecondDeriv T w) volume 0 t := by
            have hc' : ContinuousOn (vidnbcSecondDeriv T w) (uIcc 0 t) := by
              rw [uIcc_of_le ht.1]
              exact hw''_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
            exact hc'.intervalIntegrable
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
            (hw'_cd.continuousOn.mono fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
            (fun s hs ↦ ?_) hint_w''
          have hnhds : Icc (0 : ℝ) T ∈ nhds s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
          have hd_at : HasDerivAt (vidnbcFirstDeriv T w) (deriv (vidnbcFirstDeriv T w) s) s :=
            (hw'_cd.differentiableOn one_ne_zero).hasDerivAt hnhds
          have hd_eq : deriv (vidnbcFirstDeriv T w) s = vidnbcSecondDeriv T w s := by
            rw [vidnbcSecondDeriv_apply, derivWithin_of_mem_nhds hnhds]
            rfl
          exact hd_eq ▸ hd_at
      have hint_congr : (∫ s in (0 : ℝ)..t, vidnbcSecondDeriv T w s) = ∫ s in (0 : ℝ)..t, φ s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [hode s hs_mem, hφ_eq s hs_mem]
      linarith
    have hw'0 : vidnbcFirstDeriv T w 0 = (1 / (β - 1)) * ∫ s in (0 : ℝ)..T, φ s := by
      have hT_mem : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
      have hT_eq := hw'_eq T hT_mem
      rw [hbdry] at hT_eq
      field_simp at hT_eq ⊢
      linarith
    have hw_eq : ∀ t ∈ Icc (0 : ℝ) T,
        w t = w 0 + t / (β - 1) * (∫ s in (0 : ℝ)..T, φ s) +
          ∫ s in (0 : ℝ)..t, (t - s) * φ s := by
      intro t ht
      have hftc : (∫ s in (0 : ℝ)..t, vidnbcFirstDeriv T w s) = w t - w 0 := by
        rcases eq_or_lt_of_le ht.1 with ht0 | ht0
        · rw [← ht0, intervalIntegral.integral_same, sub_self]
        · have hint_w' : IntervalIntegrable (vidnbcFirstDeriv T w) volume 0 t := by
            have hc' : ContinuousOn (vidnbcFirstDeriv T w) (uIcc 0 t) := by
              rw [uIcc_of_le ht.1]
              exact hw'_cd.continuousOn.mono fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
            exact hc'.intervalIntegrable
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
            (hw1.continuousOn.mono fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
            (fun s hs ↦ ?_) hint_w'
          have hnhds : Icc (0 : ℝ) T ∈ nhds s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
          have hd_at : HasDerivAt w (deriv w s) s :=
            (hw1.differentiableOn one_ne_zero).hasDerivAt hnhds
          have hd_eq : deriv w s = vidnbcFirstDeriv T w s := by
            rw [vidnbcFirstDeriv, derivWithin_of_mem_nhds hnhds]
          exact hd_eq ▸ hd_at
      have hint_congr : (∫ s in (0 : ℝ)..t, vidnbcFirstDeriv T w s) =
          ∫ s in (0 : ℝ)..t, (vidnbcFirstDeriv T w 0 + ∫ σ in (0 : ℝ)..s, φ σ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        exact hw'_eq s ⟨hs.1, hs.2.trans ht.2⟩
      have hI1_cont : Continuous (fun s ↦ ∫ σ in (0 : ℝ)..s, φ σ) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hφ_cont.intervalIntegrable a b) 0
      rw [hint_congr, intervalIntegral.integral_add
        (continuous_const.intervalIntegrable 0 t) (hI1_cont.intervalIntegrable 0 t),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        integral_integral_eq_volterra_kernel hφ_cont t, hw'0] at hftc
      have hmul : t * ((1 / (β - 1)) * ∫ s in (0 : ℝ)..T, φ s) =
          t / (β - 1) * ∫ s in (0 : ℝ)..T, φ s := by ring
      linarith
    have hw0 : w 0 = (w₀ - ∑ k : Fin p, c k *
        (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, φ s) +
          ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * φ s)) / (1 + ∑ k : Fin p, c k) := by
      have hsum : ∑ k : Fin p, c k * w (tNode k) =
          (∑ k : Fin p, c k) * w 0 + ∑ k : Fin p, c k *
            (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, φ s) +
              ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * φ s) := by
        calc
          ∑ k : Fin p, c k * w (tNode k)
              = ∑ k : Fin p, (c k * w 0 + c k *
                  (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, φ s) +
                    ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * φ s)) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hw_eq (tNode k) (htNode k)]
                ring
          _ = ∑ k : Fin p, c k * w 0 + ∑ k : Fin p, c k *
                (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, φ s) +
                  ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * φ s) :=
                Finset.sum_add_distrib
          _ = (∑ k : Fin p, c k) * w 0 + ∑ k : Fin p, c k *
                (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, φ s) +
                  ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * φ s) := by
                rw [Finset.sum_mul]
      rw [eq_div_iff hc]
      linarith
    have hint_T : (∫ s in (0 : ℝ)..T, φ s) = ∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hT.le] at hs
      exact hφ_eq s hs
    have hint_t : ∀ t ∈ Icc (0 : ℝ) T,
        (∫ s in (0 : ℝ)..t, (t - s) * φ s) = ∫ s in (0 : ℝ)..t, (t - s) * vidnbcRHS F G T w s := by
      intro t ht
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [hφ_eq s ⟨hs.1, hs.2.trans ht.2⟩]
    intro t ht
    rw [vidnbcIntegralOp_apply]
    have hsum_k : (∑ k : Fin p, c k * ((tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, φ s)) +
        ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * φ s)) =
        ∑ k : Fin p, c k * (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
          ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T w s) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hmul : tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, φ s) =
          tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) := by rw [hint_T]
      have hk := hint_t (tNode k) (htNode k)
      linarith [hmul, hk]
    have hw0' : w 0 = (w₀ - ∑ k : Fin p, c k *
        (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
          ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T w s)) /
        (1 + ∑ k : Fin p, c k) := by
      rw [hw0, hsum_k]
    have hwt := hw_eq t ht
    have hmul_t : t / (β - 1) * (∫ s in (0 : ℝ)..T, φ s) =
        t / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) := by rw [hint_T]
    have hjt := hint_t t ht
    rw [hwt, hw0', hmul_t, hjt]
  · rintro ⟨hw1, hint⟩
    have hΦ_contOn : ContinuousOn (vidnbcRHS F G T w) (Icc 0 T) :=
      continuousOn_vidnbcRHS hT hF hG hw1
    let φ : ℝ → ℝ := fun s ↦ vidnbcRHS F G T w (clampIcc hT.le s).1
    have hφ_cont : Continuous φ :=
      hΦ_contOn.comp_continuous (continuous_subtype_val.comp (continuous_clampIcc hT.le))
        (fun s ↦ (clampIcc hT.le s).2)
    have hφ_eq : ∀ s ∈ Icc (0 : ℝ) T, φ s = vidnbcRHS F G T w s := fun s hs ↦ by
      simp [φ, clampIcc_of_mem hT.le hs]
    let c0 : ℝ := (w₀ - ∑ k : Fin p, c k *
      (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
        ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T w s)) / (1 + ∑ k : Fin p, c k)
    let wTil : ℝ → ℝ := fun t ↦
      c0 + t / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
        ∫ s in (0 : ℝ)..t, (t - s) * φ s
    let wTil' : ℝ → ℝ := fun t ↦
      1 / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) + ∫ s in (0 : ℝ)..t, φ s
    have hwTil_deriv : ∀ t : ℝ, HasDerivAt wTil (wTil' t) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ c0 + x / (β - 1) * ∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s)
          (1 / (β - 1) * ∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) t := by
        simpa using (((hasDerivAt_id t).div_const (β - 1)).mul_const
          (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s)).const_add c0
      exact h1.add (hasDerivAt_volterra_kernel hφ_cont t)
    have hwTil'_deriv : ∀ t : ℝ, HasDerivAt wTil' (φ t) t := by
      intro t
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hφ_cont.intervalIntegrable 0 t) (hφ_cont.stronglyMeasurableAtFilter volume (nhds t))
        hφ_cont.continuousAt
      exact h1.const_add _
    have hwTil_cd2 : ContDiff ℝ 2 wTil := by
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
        contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hwTil_deriv t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
      have hd1 : deriv wTil = wTil' := by ext t; exact (hwTil_deriv t).deriv
      rw [hd1]
      have hcd1 : ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) wTil' := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun t ↦ (hwTil'_deriv t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
        have hd2 : deriv wTil' = φ := by ext t; exact (hwTil'_deriv t).deriv
        rw [hd2]
        exact contDiff_zero.mpr hφ_cont
      exact hcd1
    have hw_eq_wTil : EqOn w wTil (Icc 0 T) := by
      intro t ht
      rw [hint t ht, vidnbcIntegralOp_apply]
      have hcongr : (∫ s in (0 : ℝ)..t, (t - s) * vidnbcRHS F G T w s) =
          ∫ s in (0 : ℝ)..t, (t - s) * φ s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        rw [hφ_eq s ⟨hs.1, hs.2.trans ht.2⟩]
      have hc0 : (w₀ - ∑ k : Fin p, c k *
          (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
            ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T w s)) /
          (1 + ∑ k : Fin p, c k) = c0 := rfl
      rw [hcongr, hc0]
    have hw2 : ContDiffOn ℝ 2 w (Icc 0 T) := hwTil_cd2.contDiffOn.congr hw_eq_wTil
    have hw'_eq_wTil' : EqOn (vidnbcFirstDeriv T w) wTil' (Icc 0 T) := by
      intro t ht
      rw [vidnbcFirstDeriv, derivWithin_congr hw_eq_wTil (hw_eq_wTil ht),
        (hwTil_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)]
    refine ⟨hw2, ?_, ?_, ?_⟩
    · intro t ht
      change derivWithin (vidnbcFirstDeriv T w) (Icc 0 T) t = vidnbcRHS F G T w t
      rw [derivWithin_congr hw'_eq_wTil' (hw'_eq_wTil' ht),
        (hwTil'_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht), hφ_eq t ht]
    · have h0 : w 0 = c0 := by
        rw [hw_eq_wTil ⟨le_rfl, hT.le⟩]
        simp [wTil]
      have htk : ∀ k : Fin p, w (tNode k) = c0 +
          ((tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s)) +
            ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T w s) := by
        intro k
        rw [hint (tNode k) (htNode k)]
        simp only [vidnbcIntegralOp, c0, add_assoc]
      calc
        w 0 + ∑ k : Fin p, c k * w (tNode k)
            = c0 + ∑ k : Fin p, (c k * c0 + c k *
                (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
                  ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T w s)) := by
              rw [h0]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [htk k]
              ring
        _ = c0 * (1 + ∑ k : Fin p, c k) + ∑ k : Fin p, c k *
              (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s) +
                ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T w s) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              ring
        _ = w₀ := by
              dsimp [c0]
              rw [div_mul_cancel₀ _ hc]
              ring
    · rw [hw'_eq_wTil' ⟨hT.le, le_rfl⟩, hw'_eq_wTil' ⟨le_rfl, hT.le⟩]
      simp only [wTil', intervalIntegral.integral_same, add_zero]
      have hT_int : (∫ s in (0 : ℝ)..T, φ s) = ∫ s in (0 : ℝ)..T, vidnbcRHS F G T w s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hT.le] at hs
        exact hφ_eq s hs
      rw [hT_int]
      field_simp
      ring

/-! ### Contraction Constants and Picard Operator on `BieleckiC1` (Theorem 3.2) -/

/-- Corrected contraction factor `q` in Theorem 3.2, using `∑ k, |c k|` in the
nonlocal weight bound so the estimate holds for arbitrary signed weights `c k`. -/
@[expose] noncomputable def vidnbcContractionConst (T β L_F L_G γ : ℝ) {p : ℕ}
    (c : Fin p → ℝ) : ℝ :=
  (L_F / γ) * (1 + L_G / γ) *
    (1 + (1 + (T * β + T * β * ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|))) *
      (Real.exp (γ * T) / (β - 1)))

/-- Unmodified contraction expression displayed in `(H2)` of `main.tex:263`, using `|∑ k, c k|`
rather than `∑ k, |c k|`. Coincides with `vidnbcContractionConst` when `0 ≤ c k` for all `k`. -/
@[expose] noncomputable def vidnbcPaperContractionConst (T β L_F L_G γ : ℝ) {p : ℕ}
    (c : Fin p → ℝ) : ℝ :=
  (L_F / γ) * (1 + L_G / γ) *
    (1 + (1 + (T * β + T * β * |(∑ k : Fin p, c k) / (1 + ∑ k : Fin p, c k)|)) *
      (Real.exp (γ * T) / (β - 1)))

theorem vidnbcContractionConst_def (T β L_F L_G γ : ℝ) {p : ℕ} (c : Fin p → ℝ) :
    vidnbcContractionConst T β L_F L_G γ c =
      (L_F / γ) * (1 + L_G / γ) *
        (1 + (1 + (T * β + T * β * ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|))) *
          (Real.exp (γ * T) / (β - 1))) := rfl

theorem vidnbcPaperContractionConst_def (T β L_F L_G γ : ℝ) {p : ℕ} (c : Fin p → ℝ) :
    vidnbcPaperContractionConst T β L_F L_G γ c =
      (L_F / γ) * (1 + L_G / γ) *
        (1 + (1 + (T * β + T * β * |(∑ k : Fin p, c k) / (1 + ∑ k : Fin p, c k)|)) *
          (Real.exp (γ * T) / (β - 1))) := rfl

theorem vidnbcContractionConst_nonneg {T β L_F L_G γ : ℝ} (hT : 0 < T) (hβ : 1 < β)
    (hLF : 0 ≤ L_F) (hLG : 0 ≤ L_G) (hγ : 0 < γ) {p : ℕ} (c : Fin p → ℝ) :
    0 ≤ vidnbcContractionConst T β L_F L_G γ c := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  unfold vidnbcContractionConst
  positivity

theorem vidnbcContractionConst_eq_paper_of_nonneg (T β L_F L_G γ : ℝ) {p : ℕ}
    {c : Fin p → ℝ} (hc_nonneg : ∀ k : Fin p, 0 ≤ c k) :
    vidnbcContractionConst T β L_F L_G γ c =
      vidnbcPaperContractionConst T β L_F L_G γ c := by
  unfold vidnbcContractionConst vidnbcPaperContractionConst
  have habs_sum : (∑ k : Fin p, |c k|) = ∑ k : Fin p, c k :=
    Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hc_nonneg k)
  have hsum_nonneg : 0 ≤ ∑ k : Fin p, c k := Finset.sum_nonneg fun k _ ↦ hc_nonneg k
  rw [habs_sum, abs_div, abs_of_nonneg hsum_nonneg]

/-- The integral operator `\mathcal{P}` acting as a self-map on `BieleckiC1 T γ`. -/
noncomputable def picardOperator {T : ℝ} (hT : 0 < T) (β w₀ : ℝ) {p : ℕ} (tNode c : Fin p → ℝ)
    {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    (γ : ℝ) (u : BieleckiC1 T γ) : BieleckiC1 T γ :=
  let w := u.toFun hT.le
  let Φ := vidnbcRHS F G T w
  let φ : ℝ → ℝ := fun s ↦ Φ (clampIcc hT.le s).1
  have hΦ_contOn : ContinuousOn Φ (Icc 0 T) :=
    continuousOn_vidnbcRHS hT hF hG (u.contDiff_toFun hT.le).contDiffOn
  have hφ_cont : Continuous φ :=
    hΦ_contOn.comp_continuous (continuous_subtype_val.comp (continuous_clampIcc hT.le))
      (fun s ↦ (clampIcc hT.le s).2)
  let c0 := (w₀ - ∑ k : Fin p, c k *
    (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) +
      ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * Φ s)) / (1 + ∑ k : Fin p, c k)
  BieleckiC1.mkOfPair
    { toFun := fun t ↦ c0 + t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) +
        ∫ s in (0 : ℝ)..t.1, (t.1 - s) * φ s
      continuous_toFun := by
        have hker : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (t - s) * φ s) := by
          rw [continuous_iff_continuousAt]
          exact fun t ↦ (hasDerivAt_volterra_kernel hφ_cont t).continuousAt
        exact (continuous_const.add ((continuous_subtype_val.div_const (β - 1)).mul
          continuous_const)).add (hker.comp continuous_subtype_val) }
    { toFun := fun t ↦ 1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φ s) + ∫ s in (0 : ℝ)..t.1, φ s
      continuous_toFun :=
        continuous_const.add ((intervalIntegral.continuous_primitive
          (fun a b ↦ hφ_cont.intervalIntegrable a b) 0).comp continuous_subtype_val) }
    (fun hT0 t ↦ by
      have h0 : (zeroIcc hT0).1 = 0 := rfl
      simp only [ContinuousMap.coe_mk, h0, zero_div, zero_mul, add_zero,
        intervalIntegral.integral_same]
      have hI1_cont : Continuous (fun s ↦ ∫ σ in (0 : ℝ)..s, φ σ) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hφ_cont.intervalIntegrable a b) 0
      rw [add_assoc]
      congr 1
      have hcongr : (∫ s in (0 : ℝ)..t.1,
          (1 / (β - 1) * (∫ σ in (0 : ℝ)..T, Φ σ) +
            ∫ σ in (0 : ℝ)..(clampIcc hT0 s).1, φ σ)) =
          ∫ s in (0 : ℝ)..t.1,
            (1 / (β - 1) * (∫ σ in (0 : ℝ)..T, Φ σ) + ∫ σ in (0 : ℝ)..s, φ σ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le t.2.1] at hs
        simp [clampIcc_of_mem hT0 ⟨hs.1, hs.2.trans t.2.2⟩]
      rw [hcongr, intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 t.1)
        (hI1_cont.intervalIntegrable 0 t.1), intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, integral_integral_eq_volterra_kernel hφ_cont t.1]
      ring)

theorem picardOperator_val_eq_vidnbcIntegralOp {T : ℝ} (hT : 0 < T) (β w₀ : ℝ) {p : ℕ}
    (tNode c : Fin p → ℝ) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    (γ : ℝ) (u : BieleckiC1 T γ) (t : Icc (0 : ℝ) T) :
    (picardOperator hT β w₀ tNode c hF hG γ u).val t =
      vidnbcIntegralOp T β w₀ tNode c F G (u.toFun hT.le) t.1 := by
  simp only [picardOperator, BieleckiC1.mkOfPair_val, ContinuousMap.coe_mk, vidnbcIntegralOp_apply]
  have hcongr : (∫ s in (0 : ℝ)..t.1,
      (t.1 - s) * vidnbcRHS F G T (u.toFun hT.le) (clampIcc hT.le s).1) =
      ∫ s in (0 : ℝ)..t.1, (t.1 - s) * vidnbcRHS F G T (u.toFun hT.le) s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.2.1] at hs
    simp [clampIcc_of_mem hT.le ⟨hs.1, hs.2.trans t.2.2⟩]
  rw [hcongr]

theorem picardOperator_derivVal_eq {T : ℝ} (hT : 0 < T) (β w₀ : ℝ) {p : ℕ}
    (tNode c : Fin p → ℝ) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    (γ : ℝ) (u : BieleckiC1 T γ) (t : Icc (0 : ℝ) T) :
    (picardOperator hT β w₀ tNode c hF hG γ u).derivVal t =
      1 / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T (u.toFun hT.le) s) +
        ∫ s in (0 : ℝ)..t.1, vidnbcRHS F G T (u.toFun hT.le) s := by
  simp only [picardOperator, BieleckiC1.mkOfPair_derivVal, ContinuousMap.coe_mk]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.2.1] at hs
  simp [clampIcc_of_mem hT.le ⟨hs.1, hs.2.trans t.2.2⟩]

theorem norm_picardOperator_sub_le {T : ℝ} (hT : 0 < T) {β : ℝ} (hβ : 1 < β) (w₀ : ℝ) {p : ℕ}
    {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc : 1 + ∑ k : Fin p, c k ≠ 0) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {L_F L_G γ : ℝ} (hLF : 0 < L_F) (hLG : 0 < L_G) (hγ : 0 < γ)
    (hLipF : ∀ t ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ w₃ v₁ v₂ v₃,
      |F t w₁ w₂ w₃ - F t v₁ v₂ v₃| ≤ L_F * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|))
    (hLipG : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ v₁ v₂,
      |G t s w₁ w₂ - G t s v₁ v₂| ≤ L_G * (|w₁ - v₁| + |w₂ - v₂|))
    (u v : BieleckiC1 T γ) :
    ‖picardOperator hT β w₀ tNode c hF hG γ u - picardOperator hT β w₀ tNode c hF hG γ v‖ ≤
      vidnbcContractionConst T β L_F L_G γ c * ‖u - v‖ := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  let Φu := vidnbcRHS F G T (u.toFun hT.le)
  let Φv := vidnbcRHS F G T (v.toFun hT.le)
  have hΦu_cont : ContinuousOn Φu (Icc 0 T) :=
    continuousOn_vidnbcRHS hT hF hG (u.contDiff_toFun hT.le).contDiffOn
  have hΦv_cont : ContinuousOn Φv (Icc 0 T) :=
    continuousOn_vidnbcRHS hT hF hG (v.contDiff_toFun hT.le).contDiffOn
  have hΦ_diff : ∀ s ∈ Icc (0 : ℝ) T,
      |Φu s - Φv s| ≤ L_F * (1 + L_G / γ) * Real.exp (γ * s) * ‖u - v‖ := by
    intro s hs
    have hwu_val : u.toFun hT.le s = u.val ⟨s, hs⟩ := u.toFun_eq_val hT.le hs
    have hwv_val : v.toFun hT.le s = v.val ⟨s, hs⟩ := v.toFun_eq_val hT.le hs
    have hwu_der : vidnbcFirstDeriv T (u.toFun hT.le) s = u.derivVal ⟨s, hs⟩ :=
      u.derivWithin_toFun hT hs
    have hwv_der : vidnbcFirstDeriv T (v.toFun hT.le) s = v.derivVal ⟨s, hs⟩ :=
      v.derivWithin_toFun hT hs
    have hGu_cont : ContinuousOn (fun σ ↦ G s σ (u.toFun hT.le σ)
        (vidnbcFirstDeriv T (u.toFun hT.le) σ)) (Icc 0 T) := by
      refine hG.comp (continuousOn_const.prodMk (continuousOn_id.prodMk
        ((u.contDiff_toFun hT.le).continuous.continuousOn.prodMk
          ((u.contDiff_toFun hT.le).contDiffOn.derivWithin
            (uniqueDiffOn_Icc hT) (m := 0) le_rfl).continuousOn))) ?_
      intro σ hσ; exact ⟨hs, hσ, trivial⟩
    have hGv_cont : ContinuousOn (fun σ ↦ G s σ (v.toFun hT.le σ)
        (vidnbcFirstDeriv T (v.toFun hT.le) σ)) (Icc 0 T) := by
      refine hG.comp (continuousOn_const.prodMk (continuousOn_id.prodMk
        ((v.contDiff_toFun hT.le).continuous.continuousOn.prodMk
          ((v.contDiff_toFun hT.le).contDiffOn.derivWithin
            (uniqueDiffOn_Icc hT) (m := 0) le_rfl).continuousOn))) ?_
      intro σ hσ; exact ⟨hs, hσ, trivial⟩
    have hint_diff : |(∫ σ in (0 : ℝ)..s, G s σ (u.toFun hT.le σ)
        (vidnbcFirstDeriv T (u.toFun hT.le) σ)) -
        (∫ σ in (0 : ℝ)..s, G s σ (v.toFun hT.le σ)
        (vidnbcFirstDeriv T (v.toFun hT.le) σ))| ≤
        (L_G / γ) * Real.exp (γ * s) * ‖u - v‖ := by
      have hi1 : IntervalIntegrable (fun σ ↦ G s σ (u.toFun hT.le σ)
          (vidnbcFirstDeriv T (u.toFun hT.le) σ)) volume 0 s :=
        (hGu_cont.mono (uIcc_of_le hs.1 ▸ fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hs.2⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun σ ↦ G s σ (v.toFun hT.le σ)
          (vidnbcFirstDeriv T (v.toFun hT.le) σ)) volume 0 s :=
        (hGv_cont.mono (uIcc_of_le hs.1 ▸ fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hs.2⟩)).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hdom : IntervalIntegrable (fun σ ↦ L_G * ‖u - v‖ * Real.exp (γ * σ)) volume 0 s :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 s
      have hle_int : ‖∫ σ in (0 : ℝ)..s, (G s σ (u.toFun hT.le σ)
          (vidnbcFirstDeriv T (u.toFun hT.le) σ) -
          G s σ (v.toFun hT.le σ) (vidnbcFirstDeriv T (v.toFun hT.le) σ))‖ ≤
          ∫ σ in (0 : ℝ)..s, L_G * ‖u - v‖ * Real.exp (γ * σ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hdom
        refine Filter.Eventually.of_forall fun σ hσ ↦ ?_
        have hσ_mem : σ ∈ Icc (0 : ℝ) T := ⟨hσ.1.le, hσ.2.trans hs.2⟩
        simp only [vidnbcFirstDeriv]
        rw [Real.norm_eq_abs, u.toFun_eq_val hT.le hσ_mem, v.toFun_eq_val hT.le hσ_mem,
          u.derivWithin_toFun hT hσ_mem, v.derivWithin_toFun hT hσ_mem]
        calc
          |G s σ (u.val ⟨σ, hσ_mem⟩) (u.derivVal ⟨σ, hσ_mem⟩) -
              G s σ (v.val ⟨σ, hσ_mem⟩) (v.derivVal ⟨σ, hσ_mem⟩)|
              ≤ L_G * (|u.val ⟨σ, hσ_mem⟩ - v.val ⟨σ, hσ_mem⟩| +
                  |u.derivVal ⟨σ, hσ_mem⟩ - v.derivVal ⟨σ, hσ_mem⟩|) :=
                hLipG s hs σ hσ_mem _ _ _ _
          _ ≤ L_G * (Real.exp (γ * σ) * ‖u - v‖) :=
                mul_le_mul_of_nonneg_left (u.abs_val_sub_add_abs_derivVal_sub_le v ⟨σ, hσ_mem⟩)
                  hLG.le
          _ = L_G * ‖u - v‖ * Real.exp (γ * σ) := by ring
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
        integral_exp_mul hγ.ne'] at hle_int
      have hexp_bound : (Real.exp (γ * s) - 1) / γ ≤ Real.exp (γ * s) / γ :=
        div_le_div_of_nonneg_right (by linarith) hγ.le
      calc
        |∫ σ in (0 : ℝ)..s, (G s σ (u.toFun hT.le σ) (vidnbcFirstDeriv T (u.toFun hT.le) σ) -
            G s σ (v.toFun hT.le σ) (vidnbcFirstDeriv T (v.toFun hT.le) σ))|
            ≤ L_G * ‖u - v‖ * ((Real.exp (γ * s) - 1) / γ) := hle_int
        _ ≤ L_G * ‖u - v‖ * (Real.exp (γ * s) / γ) :=
            mul_le_mul_of_nonneg_left hexp_bound (by positivity)
        _ = (L_G / γ) * Real.exp (γ * s) * ‖u - v‖ := by ring
    have hpt : |u.val ⟨s, hs⟩ - v.val ⟨s, hs⟩| + |u.derivVal ⟨s, hs⟩ - v.derivVal ⟨s, hs⟩| ≤
        Real.exp (γ * s) * ‖u - v‖ :=
      u.abs_val_sub_add_abs_derivVal_sub_le v ⟨s, hs⟩
    calc
      |Φu s - Φv s|
          ≤ L_F * (|u.toFun hT.le s - v.toFun hT.le s| +
              |vidnbcFirstDeriv T (u.toFun hT.le) s - vidnbcFirstDeriv T (v.toFun hT.le) s| +
              |(∫ σ in (0 : ℝ)..s, G s σ (u.toFun hT.le σ)
                  (vidnbcFirstDeriv T (u.toFun hT.le) σ)) -
                (∫ σ in (0 : ℝ)..s, G s σ (v.toFun hT.le σ)
                  (vidnbcFirstDeriv T (v.toFun hT.le) σ))|) :=
            hLipF s hs _ _ _ _ _ _
      _ ≤ L_F * (Real.exp (γ * s) * ‖u - v‖ + (L_G / γ) * Real.exp (γ * s) * ‖u - v‖) := by
            rw [hwu_val, hwv_val, hwu_der, hwv_der]
            gcongr
      _ = L_F * (1 + L_G / γ) * Real.exp (γ * s) * ‖u - v‖ := by ring
  let Kconst := L_F * (1 + L_G / γ) * ‖u - v‖
  have hK_nonneg : 0 ≤ Kconst := by positivity
  have hint_bound : ∀ {a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T),
      |∫ s in (0 : ℝ)..a, (Φu s - Φv s)| ≤ (Kconst / γ) * Real.exp (γ * a) := by
    intro a ha0 haT
    have hdom : IntervalIntegrable (fun s ↦ Kconst * Real.exp (γ * s)) volume 0 a :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 a
    have hle : ‖∫ s in (0 : ℝ)..a, (Φu s - Φv s)‖ ≤
        ∫ s in (0 : ℝ)..a, Kconst * Real.exp (γ * s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ha0 ?_ hdom
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [Real.norm_eq_abs]
      calc
        |Φu s - Φv s| ≤ L_F * (1 + L_G / γ) * Real.exp (γ * s) * ‖u - v‖ :=
          hΦ_diff s ⟨hs.1.le, hs.2.trans haT⟩
        _ = Kconst * Real.exp (γ * s) := by dsimp [Kconst]; ring
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_exp_mul hγ.ne'] at hle
    calc
      |∫ s in (0 : ℝ)..a, (Φu s - Φv s)|
          ≤ Kconst * ((Real.exp (γ * a) - 1) / γ) := hle
      _ ≤ Kconst * (Real.exp (γ * a) / γ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hγ.le) hK_nonneg
      _ = (Kconst / γ) * Real.exp (γ * a) := by ring
  have hker_bound : ∀ {a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T),
      |∫ s in (0 : ℝ)..a, (a - s) * (Φu s - Φv s)| ≤ T * (Kconst / γ) * Real.exp (γ * T) := by
    intro a ha0 haT
    have hdom : IntervalIntegrable (fun s ↦ T * Kconst * Real.exp (γ * s)) volume 0 a :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 a
    have hle : ‖∫ s in (0 : ℝ)..a, (a - s) * (Φu s - Φv s)‖ ≤
        ∫ s in (0 : ℝ)..a, T * Kconst * Real.exp (γ * s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ha0 ?_ hdom
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      calc
        (a - s) * |Φu s - Φv s| ≤ T * (Kconst * Real.exp (γ * s)) := by
          refine mul_le_mul (by linarith [hs.1]) ?_ (abs_nonneg _) hT.le
          calc
            |Φu s - Φv s| ≤ L_F * (1 + L_G / γ) * Real.exp (γ * s) * ‖u - v‖ :=
              hΦ_diff s ⟨hs.1.le, hs.2.trans haT⟩
            _ = Kconst * Real.exp (γ * s) := by dsimp [Kconst]; ring
        _ = T * Kconst * Real.exp (γ * s) := by ring
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_exp_mul hγ.ne'] at hle
    have hexp_le : (Real.exp (γ * a) - 1) / γ ≤ Real.exp (γ * T) / γ :=
      div_le_div_of_nonneg_right
        (by linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left haT hγ.le)]) hγ.le
    calc
      |∫ s in (0 : ℝ)..a, (a - s) * (Φu s - Φv s)|
          ≤ T * Kconst * ((Real.exp (γ * a) - 1) / γ) := hle
      _ ≤ T * Kconst * (Real.exp (γ * T) / γ) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = T * (Kconst / γ) * Real.exp (γ * T) := by ring
  let Iu : ℝ → ℝ := fun a ↦
    a / (β - 1) * (∫ s in (0 : ℝ)..T, Φu s) + ∫ s in (0 : ℝ)..a, (a - s) * Φu s
  let Iv : ℝ → ℝ := fun a ↦
    a / (β - 1) * (∫ s in (0 : ℝ)..T, Φv s) + ∫ s in (0 : ℝ)..a, (a - s) * Φv s
  have hbranch : ∀ {a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T),
      |Iu a - Iv a| ≤ T * β * (Real.exp (γ * T) / (β - 1)) * (Kconst / γ) := by
    intro a ha0 haT
    dsimp only [Iu, Iv]
    have hΦT_u : IntervalIntegrable Φu volume 0 T :=
      (uIcc_of_le hT.le ▸ hΦu_cont).intervalIntegrable
    have hΦT_v : IntervalIntegrable Φv volume 0 T :=
      (uIcc_of_le hT.le ▸ hΦv_cont).intervalIntegrable
    have hker_u : IntervalIntegrable (fun s ↦ (a - s) * Φu s) volume 0 a :=
      ((continuous_const.sub continuous_id).continuousOn.mul
        (hΦu_cont.mono (uIcc_of_le ha0 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans haT⟩))).intervalIntegrable
    have hker_v : IntervalIntegrable (fun s ↦ (a - s) * Φv s) volume 0 a :=
      ((continuous_const.sub continuous_id).continuousOn.mul
        (hΦv_cont.mono (uIcc_of_le ha0 ▸ fun s hs ↦ ⟨hs.1, hs.2.trans haT⟩))).intervalIntegrable
    have hrew : a / (β - 1) * (∫ s in (0 : ℝ)..T, Φu s) + (∫ s in (0 : ℝ)..a, (a - s) * Φu s) -
        (a / (β - 1) * (∫ s in (0 : ℝ)..T, Φv s) + (∫ s in (0 : ℝ)..a, (a - s) * Φv s)) =
        a / (β - 1) * (∫ s in (0 : ℝ)..T, (Φu s - Φv s)) +
          ∫ s in (0 : ℝ)..a, (a - s) * (Φu s - Φv s) := by
      have hsub_fn : (fun s ↦ (a - s) * Φu s - (a - s) * Φv s) =
          (fun s ↦ (a - s) * (Φu s - Φv s)) := by ext s; ring
      rw [← hsub_fn, intervalIntegral.integral_sub hΦT_u hΦT_v,
        intervalIntegral.integral_sub hker_u hker_v]
      ring
    rw [hrew]
    have h1 : |a / (β - 1) * (∫ s in (0 : ℝ)..T, (Φu s - Φv s))| ≤
        T / (β - 1) * ((Kconst / γ) * Real.exp (γ * T)) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg ha0 hβ1.le)]
      exact mul_le_mul (div_le_div_of_nonneg_right haT hβ1.le)
        (hint_bound hT.le le_rfl) (abs_nonneg _) (div_nonneg hT.le hβ1.le)
    have h2 : |∫ s in (0 : ℝ)..a, (a - s) * (Φu s - Φv s)| ≤
        T * (Kconst / γ) * Real.exp (γ * T) :=
      hker_bound ha0 haT
    calc
      |a / (β - 1) * (∫ s in (0 : ℝ)..T, (Φu s - Φv s)) +
          ∫ s in (0 : ℝ)..a, (a - s) * (Φu s - Φv s)|
          ≤ |a / (β - 1) * (∫ s in (0 : ℝ)..T, (Φu s - Φv s))| +
              |∫ s in (0 : ℝ)..a, (a - s) * (Φu s - Φv s)| := abs_add_le _ _
      _ ≤ T / (β - 1) * ((Kconst / γ) * Real.exp (γ * T)) +
            T * (Kconst / γ) * Real.exp (γ * T) := add_le_add h1 h2
      _ = T * β * (Real.exp (γ * T) / (β - 1)) * (Kconst / γ) := by
            field_simp
            ring
  refine BieleckiC1.norm_le_of_forall
    (mul_nonneg (vidnbcContractionConst_nonneg hT hβ hLF.le hLG.le hγ c) (norm_nonneg _)) _
    fun t ↦ ?_
  have hval_diff : |(picardOperator hT β w₀ tNode c hF hG γ u).val t -
      (picardOperator hT β w₀ tNode c hF hG γ v).val t| ≤
      (T * β + T * β * ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|)) *
        (Real.exp (γ * T) / (β - 1)) * (Kconst / γ) := by
    rw [picardOperator_val_eq_vidnbcIntegralOp, picardOperator_val_eq_vidnbcIntegralOp,
      vidnbcIntegralOp_apply, vidnbcIntegralOp_apply]
    have hnonloc_diff : |(w₀ - ∑ k : Fin p, c k * Iu (tNode k)) / (1 + ∑ k : Fin p, c k) -
        (w₀ - ∑ k : Fin p, c k * Iv (tNode k)) / (1 + ∑ k : Fin p, c k)| ≤
        ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) *
          (T * β * (Real.exp (γ * T) / (β - 1)) * (Kconst / γ)) := by
      have hnum : (w₀ - ∑ k : Fin p, c k * Iu (tNode k)) / (1 + ∑ k : Fin p, c k) -
          (w₀ - ∑ k : Fin p, c k * Iv (tNode k)) / (1 + ∑ k : Fin p, c k) =
          -(∑ k : Fin p, c k * (Iu (tNode k) - Iv (tNode k))) / (1 + ∑ k : Fin p, c k) := by
        rw [← sub_div]
        congr 1
        have hsum_sub : (∑ k : Fin p, c k * Iu (tNode k)) - (∑ k : Fin p, c k * Iv (tNode k)) =
            ∑ k : Fin p, c k * (Iu (tNode k) - Iv (tNode k)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        linarith
      rw [hnum, abs_div, abs_neg, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      calc
        |∑ k : Fin p, c k * (Iu (tNode k) - Iv (tNode k))|
            ≤ ∑ k : Fin p, |c k| * |Iu (tNode k) - Iv (tNode k)| := by
              simpa [abs_mul] using
                Finset.abs_sum_le_sum_abs (fun k : Fin p ↦ c k * (Iu (tNode k) - Iv (tNode k)))
                  Finset.univ
        _ ≤ ∑ k : Fin p, |c k| * (T * β * (Real.exp (γ * T) / (β - 1)) * (Kconst / γ)) :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hbranch (htNode k).1 (htNode k).2) (abs_nonneg _)
        _ = (∑ k : Fin p, |c k|) * (T * β * (Real.exp (γ * T) / (β - 1)) * (Kconst / γ)) := by
              rw [← Finset.sum_mul]
    have ht_diff := hbranch t.2.1 t.2.2
    have hsum_Iu : (∑ k : Fin p, c k *
        (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T (u.toFun hT.le) s) +
          ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T (u.toFun hT.le) s)) =
        ∑ k : Fin p, c k * Iu (tNode k) := rfl
    have hsum_Iv : (∑ k : Fin p, c k *
        (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T (v.toFun hT.le) s) +
          ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T (v.toFun hT.le) s)) =
        ∑ k : Fin p, c k * Iv (tNode k) := rfl
    rw [hsum_Iu, hsum_Iv]
    let S_u : ℝ := ∑ k : Fin p, c k * Iu (tNode k)
    let S_v : ℝ := ∑ k : Fin p, c k * Iv (tNode k)
    have hsplit : ((w₀ - S_u) / (1 + ∑ k : Fin p, c k) +
          t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φu s) + ∫ s in (0 : ℝ)..t.1, (t.1 - s) * Φu s) -
        ((w₀ - S_v) / (1 + ∑ k : Fin p, c k) +
          t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φv s) + ∫ s in (0 : ℝ)..t.1, (t.1 - s) * Φv s) =
        ((w₀ - S_u) / (1 + ∑ k : Fin p, c k) - (w₀ - S_v) / (1 + ∑ k : Fin p, c k)) +
        (Iu t.1 - Iv t.1) := by
      dsimp only [Iu, Iv]
      ring
    change |((w₀ - S_u) / (1 + ∑ k : Fin p, c k) +
          t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φu s) + ∫ s in (0 : ℝ)..t.1, (t.1 - s) * Φu s) -
        ((w₀ - S_v) / (1 + ∑ k : Fin p, c k) +
          t.1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φv s) + ∫ s in (0 : ℝ)..t.1, (t.1 - s) * Φv s)| ≤ _
    rw [hsplit]
    calc
      |((w₀ - ∑ k : Fin p, c k * Iu (tNode k)) / (1 + ∑ k : Fin p, c k) -
          (w₀ - ∑ k : Fin p, c k * Iv (tNode k)) / (1 + ∑ k : Fin p, c k)) +
        (Iu t.1 - Iv t.1)|
          ≤ |(w₀ - ∑ k : Fin p, c k * Iu (tNode k)) / (1 + ∑ k : Fin p, c k) -
              (w₀ - ∑ k : Fin p, c k * Iv (tNode k)) / (1 + ∑ k : Fin p, c k)| +
            |Iu t.1 - Iv t.1| := abs_add_le _ _
      _ ≤ ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|) *
            (T * β * (Real.exp (γ * T) / (β - 1)) * (Kconst / γ)) +
            T * β * (Real.exp (γ * T) / (β - 1)) * (Kconst / γ) :=
          add_le_add hnonloc_diff ht_diff
      _ = (T * β + T * β * ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|)) *
            (Real.exp (γ * T) / (β - 1)) * (Kconst / γ) := by ring
  have hder_diff : |(picardOperator hT β w₀ tNode c hF hG γ u).derivVal t -
      (picardOperator hT β w₀ tNode c hF hG γ v).derivVal t| ≤
      (Real.exp (γ * T) / (β - 1) + Real.exp (γ * t.1)) * (Kconst / γ) := by
    simp only [picardOperator, BieleckiC1.mkOfPair_derivVal, ContinuousMap.coe_mk]
    change |1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φu s) +
        (∫ s in (0 : ℝ)..t.1, Φu (clampIcc hT.le s).1) -
        (1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φv s) +
        (∫ s in (0 : ℝ)..t.1, Φv (clampIcc hT.le s).1))| ≤ _
    have hΦT_u : IntervalIntegrable Φu volume 0 T :=
      (uIcc_of_le hT.le ▸ hΦu_cont).intervalIntegrable
    have hΦT_v : IntervalIntegrable Φv volume 0 T :=
      (uIcc_of_le hT.le ▸ hΦv_cont).intervalIntegrable
    have hφt_u : IntervalIntegrable (fun s ↦ Φu (clampIcc hT.le s).1) volume 0 t.1 :=
      ((hΦu_cont.comp_continuous (continuous_subtype_val.comp (continuous_clampIcc hT.le))
        (fun s ↦ (clampIcc hT.le s).2)).intervalIntegrable 0 t.1)
    have hφt_v : IntervalIntegrable (fun s ↦ Φv (clampIcc hT.le s).1) volume 0 t.1 :=
      ((hΦv_cont.comp_continuous (continuous_subtype_val.comp (continuous_clampIcc hT.le))
        (fun s ↦ (clampIcc hT.le s).2)).intervalIntegrable 0 t.1)
    have hrew : 1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φu s) +
        (∫ s in (0 : ℝ)..t.1, Φu (clampIcc hT.le s).1) -
        (1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φv s) +
        (∫ s in (0 : ℝ)..t.1, Φv (clampIcc hT.le s).1)) =
        1 / (β - 1) * (∫ s in (0 : ℝ)..T, (Φu s - Φv s)) +
          ∫ s in (0 : ℝ)..t.1, (Φu s - Φv s) := by
      have h1 : 1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φu s) -
          1 / (β - 1) * (∫ s in (0 : ℝ)..T, Φv s) =
          1 / (β - 1) * (∫ s in (0 : ℝ)..T, (Φu s - Φv s)) := by
        rw [← mul_sub, ← intervalIntegral.integral_sub hΦT_u hΦT_v]
      have h2 : (∫ s in (0 : ℝ)..t.1, Φu (clampIcc hT.le s).1) -
          (∫ s in (0 : ℝ)..t.1, Φv (clampIcc hT.le s).1) =
          ∫ s in (0 : ℝ)..t.1, (Φu s - Φv s) := by
        rw [← intervalIntegral.integral_sub hφt_u hφt_v]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le t.2.1] at hs
        simp [clampIcc_of_mem hT.le ⟨hs.1, hs.2.trans t.2.2⟩]
      linarith [h1, h2]
    rw [hrew]
    calc
      |1 / (β - 1) * (∫ s in (0 : ℝ)..T, (Φu s - Φv s)) +
          ∫ s in (0 : ℝ)..t.1, (Φu s - Φv s)|
          ≤ |1 / (β - 1) * (∫ s in (0 : ℝ)..T, (Φu s - Φv s))| +
              |∫ s in (0 : ℝ)..t.1, (Φu s - Φv s)| := abs_add_le _ _
      _ ≤ 1 / (β - 1) * ((Kconst / γ) * Real.exp (γ * T)) +
            (Kconst / γ) * Real.exp (γ * t.1) := by
          rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hβ1.le)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hint_bound hT.le le_rfl)
            (one_div_nonneg.mpr hβ1.le)) (hint_bound t.2.1 t.2.2)
      _ = (Real.exp (γ * T) / (β - 1) + Real.exp (γ * t.1)) * (Kconst / γ) := by ring
  have hexp_pos : 0 < Real.exp (γ * t.1) := Real.exp_pos _
  have hexp_ge1 : 1 ≤ Real.exp (γ * t.1) := Real.one_le_exp (mul_nonneg hγ.le t.2.1)
  have hsum_bound : |(picardOperator hT β w₀ tNode c hF hG γ u).val t -
      (picardOperator hT β w₀ tNode c hF hG γ v).val t| +
      |(picardOperator hT β w₀ tNode c hF hG γ u).derivVal t -
      (picardOperator hT β w₀ tNode c hF hG γ v).derivVal t| ≤
      Real.exp (γ * t.1) * (vidnbcContractionConst T β L_F L_G γ c * ‖u - v‖) := by
    have h1 : (T * β + T * β * ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|)) *
        (Real.exp (γ * T) / (β - 1)) +
        (Real.exp (γ * T) / (β - 1) + Real.exp (γ * t.1)) ≤
        Real.exp (γ * t.1) *
          (1 + (1 + (T * β + T * β * ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|))) *
            (Real.exp (γ * T) / (β - 1))) := by
      have hfactor_nonneg : 0 ≤ (1 + (T * β + T * β *
          ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|))) *
          (Real.exp (γ * T) / (β - 1)) := by
        have hsum_nn : 0 ≤ ∑ k : Fin p, |c k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
        positivity
      nlinarith
    calc
      |(picardOperator hT β w₀ tNode c hF hG γ u).val t -
          (picardOperator hT β w₀ tNode c hF hG γ v).val t| +
          |(picardOperator hT β w₀ tNode c hF hG γ u).derivVal t -
          (picardOperator hT β w₀ tNode c hF hG γ v).derivVal t|
          ≤ ((T * β + T * β * ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|)) *
              (Real.exp (γ * T) / (β - 1)) +
              (Real.exp (γ * T) / (β - 1) + Real.exp (γ * t.1))) * (Kconst / γ) := by
            linarith
      _ ≤ (Real.exp (γ * t.1) *
            (1 + (1 + (T * β + T * β * ((∑ k : Fin p, |c k|) / |1 + ∑ k : Fin p, c k|))) *
              (Real.exp (γ * T) / (β - 1)))) * (Kconst / γ) :=
            mul_le_mul_of_nonneg_right h1 (div_nonneg hK_nonneg hγ.le)
      _ = Real.exp (γ * t.1) * (vidnbcContractionConst T β L_F L_G γ c * ‖u - v‖) := by
            dsimp [vidnbcContractionConst, Kconst]
            ring
  rw [BieleckiC1.sub_val, BieleckiC1.sub_derivVal, ContinuousMap.sub_apply,
    ContinuousMap.sub_apply, div_le_iff₀ hexp_pos]
  linarith

/-- Under `vidnbcContractionConst T β L_F L_G γ c < 1`, `picardOperator` is a contraction on
`BieleckiC1 T γ`. -/
theorem contractingWith_picardOperator {T : ℝ} (hT : 0 < T) {β : ℝ} (hβ : 1 < β) (w₀ : ℝ) {p : ℕ}
    {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc : 1 + ∑ k : Fin p, c k ≠ 0) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {L_F L_G γ : ℝ} (hLF : 0 < L_F) (hLG : 0 < L_G) (hγ : 0 < γ)
    (hLipF : ∀ t ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ w₃ v₁ v₂ v₃,
      |F t w₁ w₂ w₃ - F t v₁ v₂ v₃| ≤ L_F * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|))
    (hLipG : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ v₁ v₂,
      |G t s w₁ w₂ - G t s v₁ v₂| ≤ L_G * (|w₁ - v₁| + |w₂ - v₂|))
    (hq : vidnbcContractionConst T β L_F L_G γ c < 1) :
    ContractingWith
      ⟨vidnbcContractionConst T β L_F L_G γ c,
        vidnbcContractionConst_nonneg hT hβ hLF.le hLG.le hγ c⟩
      (picardOperator hT β w₀ tNode c hF hG γ) := by
  refine ⟨hq, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_picardOperator_sub_le hT hβ w₀ htNode hc hF hG hLF hLG hγ hLipF hLipG u v

/-! ### Main Existence and Uniqueness Theorem (Theorem 3.2) -/

/-- **Existence and uniqueness for VIDNBC (1.1)–(1.3)** (`Theorem 3.2`, repaired
with `∑ k, |c k|` in the contraction factor): under `(H1)` and `vidnbcContractionConst < 1`,
the second-order Volterra integrodifferential problem (1.1)–(1.3) has a unique classical solution
in `C^2([0, T], ℝ)` (unique up to equality on `Icc 0 T`). -/
theorem existsUnique_vidnbcSolution {T : ℝ} (hT : 0 < T) {β : ℝ} (hβ : 1 < β) (w₀ : ℝ) {p : ℕ}
    {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc : 1 + ∑ k : Fin p, c k ≠ 0) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {L_F L_G γ : ℝ} (hLF : 0 < L_F) (hLG : 0 < L_G) (hγ : 0 < γ)
    (hLipF : ∀ t ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ w₃ v₁ v₂ v₃,
      |F t w₁ w₂ w₃ - F t v₁ v₂ v₃| ≤ L_F * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|))
    (hLipG : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ v₁ v₂,
      |G t s w₁ w₂ - G t s v₁ v₂| ≤ L_G * (|w₁ - v₁| + |w₂ - v₂|))
    (hq : vidnbcContractionConst T β L_F L_G γ c < 1) :
    ∃ w : ℝ → ℝ, IsVIDNBCSolution T β w₀ tNode c F G w ∧
      ∀ v : ℝ → ℝ, IsVIDNBCSolution T β w₀ tNode c F G v → ∀ t ∈ Icc (0 : ℝ) T, v t = w t := by
  have : CompleteSpace (BieleckiC1 T γ) := completeSpace_bieleckiC1 hγ
  let P := picardOperator hT β w₀ tNode c hF hG γ
  have hP := contractingWith_picardOperator hT hβ w₀ htNode hc hF hG hLF hLG hγ hLipF hLipG hq
  let uStar : BieleckiC1 T γ := hP.fixedPoint P
  have huStar_fix : P uStar = uStar := hP.fixedPoint_isFixedPt
  let wStar : ℝ → ℝ := uStar.toFun hT.le
  have hwStar_int : IsVIDNBCIntegralSolution T β w₀ tNode c F G wStar := by
    refine ⟨(uStar.contDiff_toFun hT.le).contDiffOn, fun t ht ↦ ?_⟩
    change uStar.toFun hT.le t = vidnbcIntegralOp T β w₀ tNode c F G (uStar.toFun hT.le) t
    rw [uStar.toFun_eq_val hT.le ht]
    have hval := congrFun (congrArg DFunLike.coe (congrArg BieleckiC1.val huStar_fix)) ⟨t, ht⟩
    rw [picardOperator_val_eq_vidnbcIntegralOp] at hval
    exact hval.symm
  have hwStar_sol : IsVIDNBCSolution T β w₀ tNode c F G wStar :=
    (isVIDNBCSolution_iff_integral hT hβ htNode hc hF hG).mpr hwStar_int
  refine ⟨wStar, hwStar_sol, fun v hv t ht ↦ ?_⟩
  obtain ⟨hv1, hv2⟩ := (isVIDNBCSolution_iff_integral hT hβ htNode hc hF hG).mp hv
  have hv'_cont : ContinuousOn (vidnbcFirstDeriv T v) (Icc 0 T) :=
    (hv1.derivWithin (uniqueDiffOn_Icc hT) (m := 0) le_rfl).continuousOn
  let uV : BieleckiC1 T γ := BieleckiC1.mkOfPair
    { toFun := fun s ↦ v s.1
      continuous_toFun := hv1.continuousOn.comp_continuous continuous_subtype_val
        (fun s ↦ s.2) }
    { toFun := fun s ↦ vidnbcFirstDeriv T v s.1
      continuous_toFun :=
        hv'_cont.comp_continuous continuous_subtype_val (fun s ↦ s.2) }
    (fun hT0 s ↦ by
      have h0 : (zeroIcc hT0).1 = 0 := rfl
      simp only [ContinuousMap.coe_mk, h0]
      have hftc : (∫ σ in (0 : ℝ)..s.1, vidnbcFirstDeriv T v σ) = v s.1 - v 0 := by
        rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
        · rw [← hs0, intervalIntegral.integral_same, sub_self]
        · have hint_v' : IntervalIntegrable (vidnbcFirstDeriv T v) volume 0 s.1 := by
            have hc : ContinuousOn (vidnbcFirstDeriv T v) (uIcc 0 s.1) := by
              rw [uIcc_of_le s.2.1]
              exact hv'_cont.mono fun σ hσ ↦ ⟨hσ.1, hσ.2.trans s.2.2⟩
            exact hc.intervalIntegrable
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.2.1
            (hv1.continuousOn.mono fun σ hσ ↦ ⟨hσ.1, hσ.2.trans s.2.2⟩)
            (fun σ hσ ↦ ?_) hint_v'
          have hnhds : Icc (0 : ℝ) T ∈ nhds σ := Icc_mem_nhds hσ.1 (hσ.2.trans_le s.2.2)
          have hd_at : HasDerivAt v (deriv v σ) σ :=
            (hv1.differentiableOn one_ne_zero).hasDerivAt hnhds
          have hd_eq : deriv v σ = vidnbcFirstDeriv T v σ := by
            rw [vidnbcFirstDeriv, derivWithin_of_mem_nhds hnhds]
          exact hd_eq ▸ hd_at
      have hcongr : (∫ σ in (0 : ℝ)..s.1, vidnbcFirstDeriv T v (clampIcc hT0 σ).1) =
          ∫ σ in (0 : ℝ)..s.1, vidnbcFirstDeriv T v σ := by
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le s.2.1] at hσ
        simp [clampIcc_of_mem hT0 ⟨hσ.1, hσ.2.trans s.2.2⟩]
      rw [hcongr, hftc]
      ring)
  let wV : ℝ → ℝ := uV.toFun hT.le
  have huV_toFun : EqOn wV v (Icc 0 T) := fun s hs ↦ by
    dsimp [wV]
    rw [uV.toFun_eq_val hT.le hs]
    rfl
  have hval_eq : (P uV).val = uV.val := by
    ext r
    rw [picardOperator_val_eq_vidnbcIntegralOp]
    change vidnbcIntegralOp T β w₀ tNode c F G wV r.1 = v r.1
    have hcongr_rhs : vidnbcIntegralOp T β w₀ tNode c F G wV r.1 =
        vidnbcIntegralOp T β w₀ tNode c F G v r.1 := by
      have hΦ_eq : ∀ σ ∈ Icc (0 : ℝ) T, vidnbcRHS F G T wV σ = vidnbcRHS F G T v σ := by
        intro σ hσ
        have hd_eq : vidnbcFirstDeriv T wV σ = vidnbcFirstDeriv T v σ := by
          rw [vidnbcFirstDeriv, derivWithin_congr huV_toFun (huV_toFun hσ)]
          rfl
        simp only [vidnbcRHS, huV_toFun hσ, hd_eq]
        congr 1
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hσ.1] at hτ
        have hτ_mem : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans hσ.2⟩
        have hd_τ : vidnbcFirstDeriv T wV τ = vidnbcFirstDeriv T v τ := by
          rw [vidnbcFirstDeriv, derivWithin_congr huV_toFun (huV_toFun hτ_mem)]
          rfl
        rw [huV_toFun hτ_mem, hd_τ]
      rw [vidnbcIntegralOp_apply, vidnbcIntegralOp_apply]
      have hT_eq : (∫ s in (0 : ℝ)..T, vidnbcRHS F G T wV s) =
          ∫ s in (0 : ℝ)..T, vidnbcRHS F G T v s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs; exact hΦ_eq s hs
      have ht_eq : (∫ s in (0 : ℝ)..r.1, (r.1 - s) * vidnbcRHS F G T wV s) =
          ∫ s in (0 : ℝ)..r.1, (r.1 - s) * vidnbcRHS F G T v s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le r.2.1] at hs; rw [hΦ_eq s ⟨hs.1, hs.2.trans r.2.2⟩]
      have hk_eq : ∀ k : Fin p,
          (∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T wV s) =
            ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T v s := fun k ↦
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (htNode k).1] at hs
          rw [hΦ_eq s ⟨hs.1, hs.2.trans (htNode k).2⟩]
      simp only [hk_eq, ht_eq]
      have hsum_x : (∑ k : Fin p, c k *
          (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T wV s) +
            ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T v s)) =
          ∑ k : Fin p, c k * (tNode k / (β - 1) * (∫ s in (0 : ℝ)..T, vidnbcRHS F G T v s) +
            ∫ s in (0 : ℝ)..tNode k, (tNode k - s) * vidnbcRHS F G T v s) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hT_eq]
      rw [hsum_x, hT_eq]
    rw [hcongr_rhs, ← hv2 r.1 r.2]
  have huV_fix : P uV = uV := by
    ext s
    · exact congrFun (congrArg DFunLike.coe hval_eq) s
    · change (P uV).derivVal s = uV.derivVal s
      have hfun_eq : EqOn ((P uV).toFun hT.le) (uV.toFun hT.le) (Icc 0 T) := fun r hr ↦ by
        rw [(P uV).toFun_eq_val hT.le hr, uV.toFun_eq_val hT.le hr, hval_eq]
      rw [← (P uV).derivWithin_toFun hT s.2, ← uV.derivWithin_toFun hT s.2,
        derivWithin_congr hfun_eq (hfun_eq s.2)]
  have huV_eq : uV = uStar := hP.fixedPoint_unique huV_fix
  calc
    v t = uV.val ⟨t, ht⟩ := rfl
    _ = uStar.val ⟨t, ht⟩ := by rw [huV_eq]
    _ = wStar t := (uStar.toFun_eq_val hT.le ht).symm

/-- When all nonlocal coefficients satisfy `0 ≤ c k`, the paper's verbatim contraction condition
`vidnbcPaperContractionConst < 1` (`Theorem 3.2`) implies existence and
uniqueness of a classical `C^2([0, T], ℝ)` solution. -/
theorem existsUnique_vidnbcSolution_of_nonneg {T : ℝ} (hT : 0 < T) {β : ℝ} (hβ : 1 < β)
    (w₀ : ℝ) {p : ℕ} {tNode c : Fin p → ℝ} (htNode : ∀ k : Fin p, tNode k ∈ Icc (0 : ℝ) T)
    (hc_nonneg : ∀ k : Fin p, 0 ≤ c k) {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ univ))
    (hG : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ ↦ G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 T ×ˢ Icc 0 T ×ˢ univ))
    {L_F L_G γ : ℝ} (hLF : 0 < L_F) (hLG : 0 < L_G) (hγ : 0 < γ)
    (hLipF : ∀ t ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ w₃ v₁ v₂ v₃,
      |F t w₁ w₂ w₃ - F t v₁ v₂ v₃| ≤ L_F * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|))
    (hLipG : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ w₁ w₂ v₁ v₂,
      |G t s w₁ w₂ - G t s v₁ v₂| ≤ L_G * (|w₁ - v₁| + |w₂ - v₂|))
    (hq : vidnbcPaperContractionConst T β L_F L_G γ c < 1) :
    ∃ w : ℝ → ℝ, IsVIDNBCSolution T β w₀ tNode c F G w ∧
      ∀ v : ℝ → ℝ, IsVIDNBCSolution T β w₀ tNode c F G v → ∀ t ∈ Icc (0 : ℝ) T, v t = w t := by
  have hc_ne : 1 + ∑ k : Fin p, c k ≠ 0 := by
    have hs : 0 ≤ ∑ k : Fin p, c k := Finset.sum_nonneg fun k _ ↦ hc_nonneg k
    linarith
  rw [← vidnbcContractionConst_eq_paper_of_nonneg T β L_F L_G γ hc_nonneg] at hq
  exact existsUnique_vidnbcSolution hT hβ w₀ htNode hc_ne hF hG hLF hLG hγ hLipF hLipG hq

/-! ### Counterexample to Unguarded Mixed-Sign Contraction Bound in Theorem 3.2 -/

/-- Explicit counterexample showing that the unguarded expression `vidnbcPaperContractionConst < 1`
in Theorem 3.2 (`main.tex:263`) does not guarantee existence when the weights `c k` have mixed
signs: with `T = 1`, `β = 2`, `p = 2`, `tNode = ![1/2, 1]`, `c = ![C, -C]` (so `∑ c = 0`),
`w₀ = 1`, `F t u v z = (1/30) * u`, and `G = 0`, all hypotheses of Theorem 3.2 as stated in
`main.tex` hold (with `L_F = 1/30`, `L_G = 1`, `γ = 1`, `vidnbcPaperContractionConst < 1`), yet
for a suitable `C > 0` the nonlocal boundary value problem admits no `C^2([0, 1], ℝ)` solution. -/
theorem counterexample_thm1_mixed_sign :
    ∃ (C : ℝ), 0 < C ∧
      let tNode : Fin 2 → ℝ := ![1 / 2, 1]
      let c : Fin 2 → ℝ := ![C, -C]
      let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ u _ _ ↦ (1 / 30 : ℝ) * u
      let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
      (1 + ∑ k : Fin 2, c k ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w₁ w₂ w₃ v₁ v₂ v₃,
        |F t w₁ w₂ w₃ - F t v₁ v₂ v₃| ≤ (1 / 30 : ℝ) * (|w₁ - v₁| + |w₂ - v₂| + |w₃ - v₃|)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w₁ w₂ v₁ v₂,
        |G t s w₁ w₂ - G t s v₁ v₂| ≤ (1 : ℝ) * (|w₁ - v₁| + |w₂ - v₂|)) ∧
      (vidnbcPaperContractionConst 1 2 (1 / 30) 1 1 c < 1) ∧
      ¬ ∃ w : ℝ → ℝ, IsVIDNBCSolution 1 2 1 tNode c F G w := by
  let ω : ℝ := Real.sqrt (1 / 30 : ℝ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by norm_num)
  have hω_sq : ω ^ 2 = 1 / 30 := Real.sq_sqrt (by norm_num)
  have hsinh_pos : 0 < Real.sinh ω := Real.sinh_pos_iff.mpr hω_pos
  have hcosh_lt_two : Real.cosh ω < 2 := by
    have hω_lt1 : ω < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hexp1 : Real.exp ω < 3 := by
      calc
        Real.exp ω ≤ Real.exp 1 := Real.exp_le_exp.mpr hω_lt1.le
        _ < 3 := Real.exp_one_lt_three
    have hexp2 : Real.exp (-ω) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hω_pos)
    rw [Real.cosh_eq]
    linarith
  let denom : ℝ := (2 - Real.cosh ω) * (Real.cosh ω - Real.cosh (ω / 2)) +
    Real.sinh ω * (Real.sinh ω - Real.sinh (ω / 2))
  have hcosh_diff : 0 < Real.cosh ω - Real.cosh (ω / 2) := by
    have hlt : Real.cosh (ω / 2) < Real.cosh ω := by
      rw [Real.cosh_lt_cosh]
      simp only [abs_of_pos hω_pos, abs_of_pos (half_pos hω_pos)]
      linarith
    linarith
  have hsinh_diff : 0 < Real.sinh ω - Real.sinh (ω / 2) := by
    have hlt : Real.sinh (ω / 2) < Real.sinh ω := Real.sinh_lt_sinh.mpr (by linarith)
    linarith
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    positivity
  refine ⟨(2 - Real.cosh ω) / denom, div_pos (by linarith) hdenom_pos, ?_⟩
  dsimp only
  have hsum_c :
      (∑ k : Fin 2, (![(2 - Real.cosh ω) / denom, -((2 - Real.cosh ω) / denom)] : Fin 2 → ℝ) k) =
        0 := by
    simp [Fin.sum_univ_two]
  refine ⟨by rw [hsum_c]; norm_num, ?_, ?_, ?_, ?_⟩
  · intro _ _ w₁ w₂ w₃ v₁ v₂ v₃
    have heq : |(1 / 30 : ℝ) * w₁ - (1 / 30 : ℝ) * v₁| = (1 / 30 : ℝ) * |w₁ - v₁| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 30)]
    rw [heq]
    have h2 : 0 ≤ |w₂ - v₂| := abs_nonneg _
    have h3 : 0 ≤ |w₃ - v₃| := abs_nonneg _
    linarith
  · intro _ _ _ _ w₁ w₂ v₁ v₂
    simp only [sub_self, abs_zero, one_mul]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · unfold vidnbcPaperContractionConst
    rw [hsum_c]
    simp only [abs_zero, mul_zero, add_zero, mul_one, one_mul, div_one]
    norm_num
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  · rintro ⟨w, hw2, hode, hnonloc, hbdry⟩
    have hw1 : ContDiffOn ℝ 1 w (Icc 0 1) := hw2.of_le (by norm_num)
    have hw'_cd : ContDiffOn ℝ 1 (vidnbcFirstDeriv 1 w) (Icc 0 1) :=
      hw2.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
    let W₁ : ℝ → ℝ := fun t ↦ vidnbcFirstDeriv 1 w t * Real.cosh (ω * t) -
      ω * w t * Real.sinh (ω * t)
    let W₂ : ℝ → ℝ := fun t ↦ vidnbcFirstDeriv 1 w t * Real.sinh (ω * t) -
      ω * w t * Real.cosh (ω * t)
    have hW₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W₁ 0 (Icc 0 1) t := by
      intro t ht
      have hw_d : HasDerivWithinAt w (vidnbcFirstDeriv 1 w t) (Icc 0 1) t :=
        (hw1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hw'_d : HasDerivWithinAt (vidnbcFirstDeriv 1 w) (vidnbcSecondDeriv 1 w t) (Icc 0 1) t :=
        (hw'_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hch : HasDerivAt (fun x ↦ Real.cosh (ω * x)) (Real.sinh (ω * t) * (ω * 1)) t :=
        (Real.hasDerivAt_cosh (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      have hsh : HasDerivAt (fun x ↦ Real.sinh (ω * x)) (Real.cosh (ω * t) * (ω * 1)) t :=
        (Real.hasDerivAt_sinh (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      have hcomb := (hw'_d.mul hch.hasDerivWithinAt).sub
        ((hw_d.const_mul ω).mul hsh.hasDerivWithinAt)
      have hzero : vidnbcSecondDeriv 1 w t * Real.cosh (ω * t) +
          vidnbcFirstDeriv 1 w t * (Real.sinh (ω * t) * (ω * 1)) -
          (ω * vidnbcFirstDeriv 1 w t * Real.sinh (ω * t) +
            ω * w t * (Real.cosh (ω * t) * (ω * 1))) = 0 := by
        rw [hode t ht]
        simp only [vidnbcRHS]
        have hws : ω ^ 2 = 1 / 30 := hω_sq
        linear_combination -w t * Real.cosh (ω * t) * hws
      rwa [hzero] at hcomb
    have hW₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W₂ 0 (Icc 0 1) t := by
      intro t ht
      have hw_d : HasDerivWithinAt w (vidnbcFirstDeriv 1 w t) (Icc 0 1) t :=
        (hw1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hw'_d : HasDerivWithinAt (vidnbcFirstDeriv 1 w) (vidnbcSecondDeriv 1 w t) (Icc 0 1) t :=
        (hw'_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hch : HasDerivAt (fun x ↦ Real.cosh (ω * x)) (Real.sinh (ω * t) * (ω * 1)) t :=
        (Real.hasDerivAt_cosh (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      have hsh : HasDerivAt (fun x ↦ Real.sinh (ω * x)) (Real.cosh (ω * t) * (ω * 1)) t :=
        (Real.hasDerivAt_sinh (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      have hcomb := (hw'_d.mul hsh.hasDerivWithinAt).sub
        ((hw_d.const_mul ω).mul hch.hasDerivWithinAt)
      have hzero : vidnbcSecondDeriv 1 w t * Real.sinh (ω * t) +
          vidnbcFirstDeriv 1 w t * (Real.cosh (ω * t) * (ω * 1)) -
          (ω * vidnbcFirstDeriv 1 w t * Real.cosh (ω * t) +
            ω * w t * (Real.sinh (ω * t) * (ω * 1))) = 0 := by
        rw [hode t ht]
        simp only [vidnbcRHS]
        have hws : ω ^ 2 = 1 / 30 := hω_sq
        linear_combination -w t * Real.sinh (ω * t) * hws
      rwa [hzero] at hcomb
    have hW₁_const : ∀ t ∈ Icc (0 : ℝ) 1, W₁ t = W₁ 0 := fun t ht ↦
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun x hx ↦ (hW₁_deriv x hx).differentiableWithinAt)
        (fun x hx ↦ by
          simpa using ((hW₁_deriv x hx).hasFDerivWithinAt).fderivWithin
            (uniqueDiffOn_Icc zero_lt_one x hx))
        ht ⟨le_rfl, zero_le_one⟩
    have hW₂_const : ∀ t ∈ Icc (0 : ℝ) 1, W₂ t = W₂ 0 := fun t ht ↦
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun x hx ↦ (hW₂_deriv x hx).differentiableWithinAt)
        (fun x hx ↦ by
          simpa using ((hW₂_deriv x hx).hasFDerivWithinAt).fderivWithin
            (uniqueDiffOn_Icc zero_lt_one x hx))
        ht ⟨le_rfl, zero_le_one⟩
    have hW₁_0 : W₁ 0 = vidnbcFirstDeriv 1 w 0 := by simp [W₁]
    have hW₂_0 : W₂ 0 = -(ω * w 0) := by simp [W₂]
    have hsol_form : ∀ t ∈ Icc (0 : ℝ) 1,
        ω * w t = ω * w 0 * Real.cosh (ω * t) + vidnbcFirstDeriv 1 w 0 * Real.sinh (ω * t) ∧
        vidnbcFirstDeriv 1 w t = ω * w 0 * Real.sinh (ω * t) +
          vidnbcFirstDeriv 1 w 0 * Real.cosh (ω * t) := by
      intro t ht
      have e1 : vidnbcFirstDeriv 1 w t * Real.cosh (ω * t) - ω * w t * Real.sinh (ω * t) =
          vidnbcFirstDeriv 1 w 0 := by
        simpa [W₁, hW₁_0] using hW₁_const t ht
      have e2 : vidnbcFirstDeriv 1 w t * Real.sinh (ω * t) - ω * w t * Real.cosh (ω * t) =
          -(ω * w 0) := by
        simpa [W₂, hW₂_0] using hW₂_const t ht
      have hid : Real.cosh (ω * t) ^ 2 - Real.sinh (ω * t) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq (ω * t)
      constructor
      · have hcalc : -Real.sinh (ω * t) *
            (vidnbcFirstDeriv 1 w t * Real.cosh (ω * t) - ω * w t * Real.sinh (ω * t)) +
            Real.cosh (ω * t) *
            (vidnbcFirstDeriv 1 w t * Real.sinh (ω * t) - ω * w t * Real.cosh (ω * t)) +
            (ω * w t) * (Real.cosh (ω * t) ^ 2 - Real.sinh (ω * t) ^ 2) = 0 := by ring
        rw [e1, e2, hid] at hcalc
        linarith
      · have hcalc : Real.cosh (ω * t) *
            (vidnbcFirstDeriv 1 w t * Real.cosh (ω * t) - ω * w t * Real.sinh (ω * t)) -
            Real.sinh (ω * t) *
            (vidnbcFirstDeriv 1 w t * Real.sinh (ω * t) - ω * w t * Real.cosh (ω * t)) -
            (vidnbcFirstDeriv 1 w t) * (Real.cosh (ω * t) ^ 2 - Real.sinh (ω * t) ^ 2) = 0 := by
          ring
        rw [e1, e2, hid] at hcalc
        linarith
    have h1 := hsol_form 1 ⟨zero_le_one, le_rfl⟩
    have hhalf := hsol_form (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [mul_one] at h1
    have hrel : ω * w 0 * Real.sinh ω = vidnbcFirstDeriv 1 w 0 * (2 - Real.cosh ω) := by
      linarith [h1.2, hbdry]
    have hdiff_w : ω * (w 1 - w (1 / 2)) =
        ω * w 0 * (Real.cosh ω - Real.cosh (ω / 2)) +
          vidnbcFirstDeriv 1 w 0 * (Real.sinh ω - Real.sinh (ω / 2)) := by
      have hmul2 : ω * (1 / 2 : ℝ) = ω / 2 := by ring
      rw [hmul2] at hhalf
      linarith [h1.1, hhalf.1]
    have hprod_diff : (2 - Real.cosh ω) * (ω * (w 1 - w (1 / 2))) = ω * w 0 * denom := by
      dsimp [denom]
      have hcalc : (2 - Real.cosh ω) * (ω * (w 1 - w (1 / 2)) -
          (ω * w 0 * (Real.cosh ω - Real.cosh (ω / 2)) +
            vidnbcFirstDeriv 1 w 0 * (Real.sinh ω - Real.sinh (ω / 2)))) +
          (Real.sinh ω - Real.sinh (ω / 2)) *
          (vidnbcFirstDeriv 1 w 0 * (2 - Real.cosh ω) - ω * w 0 * Real.sinh ω) =
          (2 - Real.cosh ω) * (ω * (w 1 - w (1 / 2))) -
          ω * w 0 * ((2 - Real.cosh ω) * (Real.cosh ω - Real.cosh (ω / 2)) +
            Real.sinh ω * (Real.sinh ω - Real.sinh (ω / 2))) := by ring
      rw [sub_eq_zero.mpr hdiff_w, sub_eq_zero.mpr hrel.symm] at hcalc
      linarith
    have hnonloc' : w 0 - ((2 - Real.cosh ω) / denom) * (w 1 - w (1 / 2)) = 1 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hnonloc
      linarith
    have hcontra : ω * denom * (w 0 - ((2 - Real.cosh ω) / denom) * (w 1 - w (1 / 2))) = 0 := by
      have h1' : ω * denom * (w 0 - ((2 - Real.cosh ω) / denom) * (w 1 - w (1 / 2))) =
          ω * w 0 * denom - (2 - Real.cosh ω) * (ω * (w 1 - w (1 / 2))) := by
        field_simp [hdenom_pos.ne']
      rw [h1', hprod_diff, sub_self]
    rw [hnonloc', mul_one] at hcontra
    exact (mul_pos hω_pos hdenom_pos).ne' hcontra

end

end Papers.arxiv_1908_08224
