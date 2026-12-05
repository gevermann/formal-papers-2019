module

public import Papers.arxiv_1909_06776.TauBounds

/-!
# Concentration of $p$-Norms of Random Vectors and Joint Non-Vacuity Witnesses

Formalization of the main concentration results, technical inequalities, Lipschitz display
counterexample and radial formulation, and intended-domain realizations for Krzysztof Zajkowski,
*Concentration of norms of random vectors with independent $p$-sub-exponential coordinates*
(`arXiv:1909.06776v4`):

1. **Concave power inequality (Equation (6)) & Proposition 1.3 for $p \ge 1$**:
   `abs_rpow_inv_sub_rpow_le` (`|a^{1/p} - b^{1/p}|^p ≤ |a - b|`),
   `psiOrliczNorm_vecLpNorm_sub_le`
   (explicit factor $n^{1/(2p)} (10 \tau_{\varphi_1,\psi_1})^{1/p} K_p$), and
   `exists_psiOrliczNorm_vecLpNorm_sub_le`.
2. **Lipschitz functional norm, Note 1 counterexample, and radial formulation**: canonical
   `lpLipNorm` on `PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)`, norm benchmark
   `lpLipNorm_norm`, counterexample `not_lpLipNorm_concentration_claim` for every
   $p \ge 1$, and sharp radial Lipschitz bounds `psiOrliczNorm_comp_vecLpNorm_sub_le` and
   `psiOrliczNorm_radial_sub_le`.
3. **Dimension-free Theorem 1.4 for $p \ge 2$**: technical Lemmas 3.1 and 3.2
   (`max_le_abs_rpow_sub_one` and `half_rpow_le_phiOne_max`),
   universal constant `vecConcConst` (`= 2 * √2`), and the dimension-free bound
   `psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow` (plus existential form
   `exists_psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow`).
4. **Example 3.3 (standard $p$-normal vector) & joint intended-domain witnesses**:
   `psiOrliczNorm_vecLpNorm_sub_of_hasLaw_pNormalMeasure`, concrete product
   realization `exists_pi_pNormalMeasure_vecLpNorm_sub_le`, and non-degenerate joint witnesses
   `exists_joint_mthm_witness` and `exists_joint_kwap_witness`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1909_06776`:

* `abs_rpow_inv_sub_rpow_le`, `psiOrliczNorm_vecLpNorm_sub_le`,
  `exists_psiOrliczNorm_vecLpNorm_sub_le`.
* `lpLipNorm`, `lpLipNorm_norm`, `not_lpLipNorm_concentration_claim`,
  `psiOrliczNorm_comp_vecLpNorm_sub_le`, `psiOrliczNorm_radial_sub_le`.
* `max_le_abs_rpow_sub_one`, `half_rpow_le_phiOne_max`, `vecConcConst`,
  `psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow`,
  `exists_psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow`.
* `psiOrliczNorm_vecLpNorm_sub_of_hasLaw_pNormalMeasure`,
  `exists_pi_pNormalMeasure_vecLpNorm_sub_le`, `exists_joint_mthm_witness`,
  `exists_joint_kwap_witness`.

## Source correspondence (`New-Concentration-3.tex`, `arXiv:1909.06776v4`)

* Lines 180–193, 548–583 (Proposition 1.3, Equation (6)): `abs_rpow_inv_sub_rpow_le`,
  `psiOrliczNorm_vecLpNorm_sub_le`, `exists_psiOrliczNorm_vecLpNorm_sub_le`.
* Lines 198–207, 654–712 (Theorem 1.4): `vecConcConst`,
  `psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow`,
  `exists_psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow`.
* Lines 216–222 (Section 1 Lipschitz display, Note 1): `lpLipNorm`, `lpLipNorm_norm`,
  `not_lpLipNorm_concentration_claim`, `psiOrliczNorm_comp_vecLpNorm_sub_le`,
  `psiOrliczNorm_radial_sub_le`.
* Lines 590–601 (Lemma 3.1): `max_le_abs_rpow_sub_one`.
* Lines 608–630 (Lemma 3.2): `half_rpow_le_phiOne_max`.
* Lines 714–731 (Example 3.3, standard $p$-normal vector):
  `psiOrliczNorm_vecLpNorm_sub_of_hasLaw_pNormalMeasure`,
  `exists_pi_pNormalMeasure_vecLpNorm_sub_le`, `exists_joint_mthm_witness`.

## Formalization notes

* **Note 1** (`New-Concentration-3.tex:216-222`): states
  `‖f(X) - ‖f‖_{Lip} ‖|X|_p‖_{L^p}‖_{ψ_p} ≤ ‖f‖_{Lip} ‖|X|_p - ‖|X|_p‖_{L^p}‖_{ψ_p}` for
  every Lipschitz `f` on `(ℝ^n, |·|_p)`, which does not hold at `n = 1` for Rademacher `X` and
  `f(x) = -x_1` (`|X|_p = 1` a.e. so RHS is `0`, while `f(X) - 1 = -(X + 1) ≠ 0` at `X = 1`);
  witnessed for all `p ≥ 1` in `not_lpLipNorm_concentration_claim`, and formulated for radial
  `f(x) = g(|x|_p)` in `psiOrliczNorm_comp_vecLpNorm_sub_le` and `psiOrliczNorm_radial_sub_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1909_06776

/-! ### Concave power inequality and dimension-dependent $L^p$-norm concentration -/

section ConcaveAndKwapien

private lemma rpow_add_rpow_le_add_rpow {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ p + y ^ p ≤ (x + y) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases (add_nonneg hx hy).eq_or_lt with hs0 | hs_pos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hp0.ne']
  · set s : ℝ := x + y
    have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs_pos p
    have hx_le : (x / s) ^ p ≤ x / s :=
      Real.rpow_le_self_of_le_one (div_nonneg hx hs_pos.le)
        ((div_le_one hs_pos).mpr (by dsimp [s]; linarith)) hp
    have hy_le : (y / s) ^ p ≤ y / s :=
      Real.rpow_le_self_of_le_one (div_nonneg hy hs_pos.le)
        ((div_le_one hs_pos).mpr (by dsimp [s]; linarith)) hp
    have hsum : (x / s) ^ p + (y / s) ^ p ≤ 1 := by
      refine (add_le_add hx_le hy_le).trans_eq ?_
      dsimp [s]; rw [← add_div, div_self hs_pos.ne']
    rw [Real.div_rpow hx hs_pos.le, Real.div_rpow hy hs_pos.le, ← add_div,
      div_le_one hsp] at hsum
    exact hsum

/-- Concave-root power inequality for `p ≥ 1` and `a, b ≥ 0`:
`|a ^ (1 / p) - b ^ (1 / p)| ^ p ≤ |a - b|`. -/
theorem abs_rpow_inv_sub_rpow_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ (1 / p) - b ^ (1 / p)| ^ p ≤ |a - b| := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hordered : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      |u ^ (1 / p) - v ^ (1 / p)| ^ p ≤ |u - v| := fun u v _ hv hvu ↦ by
    have hrle : v ^ (1 / p) ≤ u ^ (1 / p) :=
      Real.rpow_le_rpow hv hvu (one_div_nonneg.mpr hp0.le)
    have hdiff : 0 ≤ u ^ (1 / p) - v ^ (1 / p) := sub_nonneg.mpr hrle
    have hadd := rpow_add_rpow_le_add_rpow hp hdiff (Real.rpow_nonneg hv (1 / p))
    rw [sub_add_cancel, ← Real.rpow_mul hv, one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (hv.trans hvu), one_div_mul_cancel hp0.ne', Real.rpow_one] at hadd
    rw [abs_of_nonneg hdiff, abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith
  rcases le_total b a with hba | hab
  · exact hordered a b ha hb hba
  · rw [abs_sub_comm (a ^ (1 / p)), abs_sub_comm a]
    exact hordered b a hb ha hab

/-- Dimension-dependent $\psi_p$ concentration for `p ≥ 1` around `‖|X|_p‖_{L^p}`:
`psiOrliczNorm p (|X|_p - ‖|X|_p‖_{L^p}) μ ≤ n^(1/(2p)) * (10 * tauPhiOneConst)^(1/p) * K_p`. -/
theorem psiOrliczNorm_vecLpNorm_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi p (X i) μ) :
    MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ ∧
      psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ ≤
        (n : ℝ) ^ (1 / (2 * p)) * (10 * tauPhiOneConst) ^ (1 / p) *
          maxPsiOrliczNorm p X μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Y : Fin n → Ω → ℝ := fun i ω ↦ |X i ω| ^ p
  have hind_Y : iIndepFun Y μ :=
    hindep.comp (fun _ x ↦ |x| ^ p) fun _ ↦ continuous_abs.measurable.pow_const p
  have hY_meas : ∀ i : Fin n, AEStronglyMeasurable (Y i) μ := fun i ↦
    ((continuous_abs.measurable.comp_aemeasurable (hX i).aemeasurable).pow_const p)
      |>.aestronglyMeasurable
  have hY_mem : ∀ i : Fin n, MemOrliczPsi 1 (Y i) μ := fun i ↦
    (memOrliczPsi_rpow_abs_and_norm hp0 zero_lt_one (hX i) (by simpa using hmem i)).1
  have hY_norm : ∀ i : Fin n, psiOrliczNorm 1 (Y i) μ = psiOrliczNorm p (X i) μ ^ p := fun i ↦ by
    have hr := (memOrliczPsi_rpow_abs_and_norm hp0 zero_lt_one (hX i) (by simpa using hmem i)).2
    simpa using hr
  obtain ⟨hW_mem, hW_le⟩ := psiOrliczNorm_vecLpNorm_one_sub_le hind_Y hY_meas hY_mem
  have hmax_le : maxPsiOrliczNorm 1 Y μ ≤ maxPsiOrliczNorm p X μ ^ p := by
    rw [maxPsiOrliczNorm_def]
    have hsup : Finset.univ.sup (fun i : Fin n ↦
        (⟨psiOrliczNorm 1 (Y i) μ, psiOrliczNorm_nonneg 1 (Y i) μ⟩ : ℝ≥0)) ≤
        ⟨maxPsiOrliczNorm p X μ ^ p,
          Real.rpow_nonneg (maxPsiOrliczNorm_nonneg p X μ) p⟩ := by
      refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
      change psiOrliczNorm 1 (Y i) μ ≤ maxPsiOrliczNorm p X μ ^ p
      rw [hY_norm i]
      exact Real.rpow_le_rpow (psiOrliczNorm_nonneg p (X i) μ)
        (psiOrliczNorm_le_maxPsiOrliczNorm p X μ i) hp0.le
    exact_mod_cast hsup
  have hY_eq : ∀ ω, vecLpNorm 1 Y ω = vecLpNorm p X ω ^ p := fun ω ↦ by
    rw [vecLpNorm_eq_sum zero_lt_one, vecLpNorm_rpow_eq_sum hp0, div_one, Real.rpow_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_one]; dsimp [Y]
    exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (X i ω)) p)
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, |X i ω| ^ p) μ :=
    integrable_finsetSum _ fun i _ ↦ (hY_mem i).integrable zero_lt_one (hY_meas i)
  have hint_norm_p : Integrable (fun ω ↦ |vecLpNorm p X ω| ^ p) μ := by
    rwa [show (fun ω ↦ |vecLpNorm p X ω| ^ p) = fun ω ↦ ∑ i : Fin n, |X i ω| ^ p from
      funext fun ω ↦ by rw [abs_of_nonneg (vecLpNorm_nonneg p X ω), vecLpNorm_rpow_eq_sum hp0]]
  have hint_norm_1 : Integrable (fun ω ↦ |vecLpNorm 1 Y ω| ^ (1 : ℝ)) μ := by
    rwa [show (fun ω ↦ |vecLpNorm 1 Y ω| ^ (1 : ℝ)) = fun ω ↦ ∑ i : Fin n, |X i ω| ^ p from
      funext fun ω ↦ by
        rw [Real.rpow_one, abs_of_nonneg (vecLpNorm_nonneg 1 Y ω), hY_eq ω,
          vecLpNorm_rpow_eq_sum hp0]]
  have hlp_eq : lpNormRV 1 (vecLpNorm 1 Y) μ = lpNormRV p (vecLpNorm p X) μ ^ p := by
    rw [lpNormRV_eq_rpow_integral_abs_rpow zero_lt_one (aestronglyMeasurable_vecLpNorm zero_lt_one
        hY_meas) hint_norm_1,
      lpNormRV_rpow_eq_integral_abs_rpow hp0 (aestronglyMeasurable_vecLpNorm hp0 hX) hint_norm_p,
      div_one, Real.rpow_one]
    congr 1; funext ω
    rw [abs_of_nonneg (vecLpNorm_nonneg 1 Y ω), abs_of_nonneg (vecLpNorm_nonneg p X ω),
      Real.rpow_one, hY_eq ω]
  let Z : Ω → ℝ := fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ
  let W : Ω → ℝ := fun ω ↦ vecLpNorm 1 Y ω - lpNormRV 1 (vecLpNorm 1 Y) μ
  have hZ_meas : AEStronglyMeasurable Z μ :=
    (aestronglyMeasurable_vecLpNorm hp0 hX).sub aestronglyMeasurable_const
  have hpt : ∀ ω, |(|Z ω| ^ p)| ≤ |W ω| := fun ω ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have h1 : (vecLpNorm 1 Y ω) ^ (1 / p) = vecLpNorm p X ω := by
      rw [hY_eq ω, ← Real.rpow_mul (vecLpNorm_nonneg p X ω), mul_one_div_cancel hp0.ne',
        Real.rpow_one]
    have h2 : (lpNormRV 1 (vecLpNorm 1 Y) μ) ^ (1 / p) = lpNormRV p (vecLpNorm p X) μ := by
      rw [hlp_eq, ← Real.rpow_mul (lpNormRV_nonneg p _ μ), mul_one_div_cancel hp0.ne',
        Real.rpow_one]
    calc |Z ω| ^ p
        = |(vecLpNorm 1 Y ω) ^ (1 / p) - (lpNormRV 1 (vecLpNorm 1 Y) μ) ^ (1 / p)| ^ p := by
          dsimp [Z]; rw [h1, h2]
      _ ≤ |W ω| := abs_rpow_inv_sub_rpow_le hp (vecLpNorm_nonneg 1 Y ω) (lpNormRV_nonneg 1 _ μ)
  have he_le : eOrliczPsiNorm p Z μ ^ p ≤ eOrliczPsiNorm 1 W μ := by
    rw [← show eOrliczPsiNorm 1 (fun ω ↦ |Z ω| ^ p) μ = eOrliczPsiNorm p Z μ ^ p by
      simpa using eOrliczPsiNorm_rpow_abs hZ_meas hp0 zero_lt_one]
    exact eOrliczPsiNorm_mono_ae zero_lt_one (ae_of_all _ hpt)
  have hZ_mem : MemOrliczPsi p Z μ := by
    rw [memOrliczPsi_iff]
    intro htop; rw [htop, ENNReal.top_rpow_of_pos hp0] at he_le
    exact hW_mem (top_le_iff.mp he_le)
  refine ⟨hZ_mem, ?_⟩
  have hc0 : 0 ≤ 10 * tauPhiOneConst := mul_nonneg (by norm_num) tauPhiOneConst_pos.le
  have hpow_le : psiOrliczNorm p Z μ ^ p ≤
      ((n : ℝ) ^ (1 / (2 * p)) * (10 * tauPhiOneConst) ^ (1 / p) * maxPsiOrliczNorm p X μ) ^ p := by
    have hreal : psiOrliczNorm p Z μ ^ p ≤ psiOrliczNorm 1 W μ := by
      rw [psiOrliczNorm_def, psiOrliczNorm_def, ENNReal.toReal_rpow]
      exact ENNReal.toReal_mono hW_mem he_le
    refine hreal.trans (hW_le.trans ?_)
    have hpow_eq : ((n : ℝ) ^ (1 / (2 * p)) * (10 * tauPhiOneConst) ^ (1 / p) *
        maxPsiOrliczNorm p X μ) ^ p =
        (10 * tauPhiOneConst) * √(n : ℝ) * maxPsiOrliczNorm p X μ ^ p := by
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (Real.rpow_nonneg hc0 _)) (maxPsiOrliczNorm_nonneg p X μ),
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg hc0 _),
        ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul hc0,
        show (1 / (2 * p)) * p = 1 / 2 by field_simp [hp0.ne'],
        one_div_mul_cancel hp0.ne', Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left hmax_le (mul_nonneg hc0 (Real.sqrt_nonneg _))
  exact (Real.rpow_le_rpow_iff (psiOrliczNorm_nonneg p Z μ)
    (by positivity [tauPhiOneConst_pos, maxPsiOrliczNorm_nonneg p X μ]) hp0).mp hpow_le

/-- Existential-constant dimension-dependent $\psi_p$ concentration for `p ≥ 1` around
`‖|X|_p‖_{L^p}`: there exists a universal `C > 0` such that
`psiOrliczNorm p (|X|_p - ‖|X|_p‖_{L^p}) μ ≤ n^(1/(2p)) * C^(1/p) * maxPsiOrliczNorm p X μ`. -/
theorem exists_psiOrliczNorm_vecLpNorm_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} {p : ℝ}, 1 ≤ p → ∀ {X : Fin n → Ω → ℝ}, iIndepFun X μ →
      (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, MemOrliczPsi p (X i) μ) →
      MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ ∧
        psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ ≤
          (n : ℝ) ^ (1 / (2 * p)) * C ^ (1 / p) * maxPsiOrliczNorm p X μ := by
  refine ⟨10 * tauPhiOneConst, by positivity [tauPhiOneConst_pos], ?_⟩
  intro _ _ _ _ _ _ hp _ hindep hX hmem
  exact psiOrliczNorm_vecLpNorm_sub_le hp hindep hX hmem

end ConcaveAndKwapien

/-! ### Lipschitz functional norm on `PiLp`, Note 1 counterexample, and radial formulation -/

section LipschitzAndRadial

private lemma piLp_norm_nonneg {n : ℕ} {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (v : PiLp q (fun _ : Fin n ↦ ℝ)) : 0 ≤ ‖v‖ := by
  by_cases hq0 : q = 0
  · subst hq0; rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hq0 hq)]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Best Lipschitz constant of `f : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) → ℝ`:
`sSup {r | ∃ x ≠ y, r = |f x - f y| / ‖x - y‖}` (`0` on trivial domains `n = 0`). -/
def lpLipNorm {n : ℕ} (p : ℝ) (f : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ),
    x ≠ y ∧ r = |f x - f y| / ‖x - y‖}

lemma lpLipNorm_def {n : ℕ} (p : ℝ) (f : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) → ℝ) :
    lpLipNorm p f = sSup {r : ℝ | ∃ x y : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ),
      x ≠ y ∧ r = |f x - f y| / ‖x - y‖} := rfl

/-- Nonnegativity of `lpLipNorm p f`. -/
theorem lpLipNorm_nonneg {n : ℕ} (p : ℝ)
    (f : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) → ℝ) : 0 ≤ lpLipNorm p f := by
  rw [lpLipNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ div_nonneg (abs_nonneg _) (piLp_norm_nonneg ENNReal.ofReal_ne_top _)

/-- Constant functions have zero `lpLipNorm`. -/
@[simp]
theorem lpLipNorm_const {n : ℕ} (p c : ℝ) :
    lpLipNorm p (fun _ : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) ↦ c) = 0 :=
  le_antisymm (by
    rw [lpLipNorm_def]
    exact Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ by simp [hr]) le_rfl) (lpLipNorm_nonneg p _)

/-- Global Lipschitz bound `∀ x y, |f x - f y| ≤ L * ‖x - y‖` (`L ≥ 0`, `p ≥ 1`) implies
`lpLipNorm p f ≤ L`. -/
theorem lpLipNorm_le_of_forall {n : ℕ} {p L : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L)
    {f : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) → ℝ}
    (h : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) : lpLipNorm p f ≤ L := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  rw [lpLipNorm_def]
  refine Real.sSup_le ?_ hL
  rintro r ⟨x, y, hxy, rfl⟩
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  exact (div_le_iff₀ hpos).mpr (h x y)

/-- Evaluation bound `|f x - f y| ≤ lpLipNorm p f * ‖x - y‖` when `p ≥ 1` and the difference
quotients of `f` are bounded above. -/
theorem abs_sub_le_lpLipNorm_mul {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) → ℝ}
    (hbdd : BddAbove {r : ℝ | ∃ x y : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ),
      x ≠ y ∧ r = |f x - f y| / ‖x - y‖})
    (x y : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) :
    |f x - f y| ≤ lpLipNorm p f * ‖x - y‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [← div_le_iff₀ hpos, lpLipNorm_def]
    exact le_csSup hbdd ⟨x, y, hxy, rfl⟩

private lemma norm_toLp_single {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (u : ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) (fun i : Fin n ↦ if i = ⟨0, hn⟩ then u else 0)‖ = |u| := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp.le]; exact hp
  rw [PiLp.norm_eq_sum hp', ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  have hsum : (∑ i : Fin n, |(if i = ⟨0, hn⟩ then u else 0)| ^ p) = |u| ^ p := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro b _ hb; simp [hb, Real.zero_rpow hp.ne']
    · simp
  rw [hsum, ← Real.rpow_mul (abs_nonneg u), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Benchmark check: the `ℓ^p` norm function itself has `lpLipNorm p (fun x ↦ ‖x‖) = 1` for
`n > 0` and `p ≥ 1`. -/
@[simp]
theorem lpLipNorm_norm {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) :
    lpLipNorm p (fun x : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) ↦ ‖x‖) = 1 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine le_antisymm (lpLipNorm_le_of_forall hp zero_le_one fun x y ↦ ?_) ?_
  · rw [one_mul]; exact abs_norm_sub_norm_le x y
  · let e1 : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) :=
      WithLp.toLp (ENNReal.ofReal p) (fun i : Fin n ↦ if i = ⟨0, hn⟩ then 1 else 0)
    have he1_norm : ‖e1‖ = 1 := by simpa using norm_toLp_single hn hp0 1
    have he1_ne : e1 ≠ 0 := fun h0 ↦ by simp [h0] at he1_norm
    have hbdd : BddAbove {r : ℝ | ∃ x y : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ),
        x ≠ y ∧ r = |‖x‖ - ‖y‖| / ‖x - y‖} := ⟨1, fun r ⟨x, y, hxy, hr⟩ ↦ by
      rw [hr]; exact (div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).mpr
        (abs_norm_sub_norm_le x y)⟩
    rw [lpLipNorm_def]
    refine le_csSup hbdd ⟨e1, 0, he1_ne, ?_⟩
    simp [he1_norm]

/-- **Note 1 (Section 1 Lipschitz display, counterexample)**: for every `p ≥ 1`, the inequality
`‖f(X) - ‖f‖_{Lip} ‖|X|_p‖_{L^p}‖_{ψ_p} ≤ ‖f‖_{Lip} ‖|X|_p - ‖|X|_p‖_{L^p}‖_{ψ_p}` fails already
at `n = 1` for Rademacher `X` and the `1`-Lipschitz linear map `f(x) = -x_1` (`f(0) = 0`,
`lpLipNorm p f = 1`). -/
theorem not_lpLipNorm_concentration_claim {p : ℝ} (hp : 1 ≤ p) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n : ℕ) (X : Fin n → Ω → ℝ)
      (f : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) → ℝ),
      0 < n ∧ iIndepFun X μ ∧ (∀ i, AEStronglyMeasurable (X i) μ) ∧
      (∀ i, MemOrliczPsi p (X i) μ) ∧
      f 0 = 0 ∧ (∀ x y, |f x - f y| ≤ 1 * ‖x - y‖) ∧ lpLipNorm p f = 1 ∧
      ¬ (psiOrliczNorm p (fun ω ↦ f (vecLp p X ω) -
          lpLipNorm p f * lpNormRV p (vecLpNorm p X) μ) μ ≤
        lpLipNorm p f * psiOrliczNorm p
          (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  set μ : Measure ℝ := rademacherMeasure
  let X : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  let f : PiLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ ℝ) → ℝ := fun x ↦ -(x 0)
  have hf_diff : ∀ x y : PiLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ ℝ),
      |f x - f y| = ‖x - y‖ := fun x y ↦ by
    have hnorm : ‖x - y‖ = |x 0 - y 0| := by
      rw [PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0),
        ENNReal.toReal_ofReal hp0.le]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.sub_apply, Real.norm_eq_abs]
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [hnorm]
    dsimp [f]
    rw [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  have hlip_eq : lpLipNorm p f = 1 := by
    refine le_antisymm (lpLipNorm_le_of_forall hp zero_le_one fun x y ↦ by
      rw [one_mul, hf_diff x y]) ?_
    let e0 : PiLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ ℝ) :=
      WithLp.toLp (ENNReal.ofReal p) (fun _ ↦ 1)
    have he0_norm : ‖e0‖ = 1 := by
      have he0' : e0 = WithLp.toLp (ENNReal.ofReal p)
          (fun i : Fin 1 ↦ if i = ⟨0, zero_lt_one⟩ then (1 : ℝ) else 0) := by
        ext i; simp [e0, Fin.eq_zero i]
      rw [he0', norm_toLp_single zero_lt_one hp0 1, abs_one]
    have hbdd : BddAbove {r : ℝ | ∃ x y : PiLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ ℝ),
        x ≠ y ∧ r = |f x - f y| / ‖x - y‖} := ⟨1, fun _ ⟨x, y, hxy, hr⟩ ↦ by
      rw [hr, hf_diff x y, div_self (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).ne']⟩
    refine (le_csSup hbdd ⟨e0, 0, fun h0 ↦ by simp [h0] at he0_norm, ?_⟩).trans_eq' rfl
    rw [hf_diff e0 0, sub_zero, he0_norm, div_one]
  have hae_pm : ∀ᵐ x ∂μ, x = 1 ∨ x = -1 :=
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hae_norm : ∀ᵐ x ∂μ, vecLpNorm p X x = 1 := hae_pm.mono fun x hx ↦ by
    have hax : |x| = 1 := by rcases hx with rfl | rfl <;> norm_num
    simp [vecLpNorm_eq_sum hp0, X, hax]
  have hlp1 : lpNormRV p (vecLpNorm p X) μ = 1 := by
    rw [lpNormRV_def, eLpNorm_congr_ae (hae_norm : vecLpNorm p X =ᵐ[μ] fun _ ↦ (1 : ℝ)),
      ← lpNormRV_def, lpNormRV_eq_rpow_integral_abs_rpow hp0 aestronglyMeasurable_const
      (integrable_const _)]
    simp
  have hrhs0 : psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ = 0 := by
    have hcongr : (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) =ᵐ[μ] 0 :=
      hae_norm.mono fun ω hω ↦ by simp [hω, hlp1]
    rw [psiOrliczNorm_congr_ae hcongr, psiOrliczNorm_zero hp0]
  have hlhs_pos : 0 < psiOrliczNorm p (fun ω ↦ f (vecLp p X ω) -
      lpLipNorm p f * lpNormRV p (vecLpNorm p X) μ) μ := by
    rw [show (fun ω ↦ f (vecLp p X ω) - lpLipNorm p f * lpNormRV p (vecLpNorm p X) μ) =
        fun ω ↦ (-1 : ℝ) * ω - 1 by ext ω; simp [f, X, vecLp_apply, hlip_eq, hlp1]]
    have hae2 : ∀ᵐ ω ∂μ, |(-1 : ℝ) * ω - 1| ≤ |(2 : ℝ)| := hae_pm.mono fun ω hω ↦ by
      rcases hω with rfl | rfl <;> norm_num
    have hfin : eOrliczPsiNorm p (fun ω : ℝ ↦ (-1 : ℝ) * ω - 1) μ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((eOrliczPsiNorm_mono_ae hp0 hae2).trans_eq (eOrliczPsiNorm_const hp0 2 μ))
    have hne0 : eOrliczPsiNorm p (fun ω : ℝ ↦ (-1 : ℝ) * ω - 1) μ ≠ 0 := by
      rw [ne_eq, eOrliczPsiNorm_eq_zero_iff hp0 (by fun_prop)]
      intro hae0
      have hsub : ({1} : Set ℝ) ⊆ {ω : ℝ | (-1 : ℝ) * ω - 1 ≠ 0} := fun ω hω ↦ by
        rw [Set.mem_singleton_iff.mp hω]; norm_num
      have hle0 : (1 / 2 : ℝ≥0∞) ≤ 0 := by
        simpa [μ, rademacherMeasure_singleton] using
          (measure_mono hsub).trans (ae_iff.mp hae0).le
      norm_num at hle0
    rw [psiOrliczNorm_def]; exact ENNReal.toReal_pos hne0 hfin
  refine ⟨ℝ, inferInstance, μ, inferInstance, 1, X, f, zero_lt_one,
    iIndepFun.of_subsingleton, fun _ ↦ aestronglyMeasurable_id,
    fun _ ↦ (memOrliczPsi_id_rademacherMeasure hp0).1,
    by simp [f], fun x y ↦ by rw [one_mul, hf_diff x y], hlip_eq, ?_⟩
  rw [hlip_eq, hrhs0, mul_zero]
  rw [hlip_eq] at hlhs_pos
  exact hlhs_pos.not_ge

private lemma psiOrliczNorm_le_mul_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) {F G : Ω → ℝ} (hmem : MemOrliczPsi p G μ)
    (hae : ∀ᵐ ω ∂μ, |F ω| ≤ |L * G ω|) :
    MemOrliczPsi p F μ ∧ psiOrliczNorm p F μ ≤ L * psiOrliczNorm p G μ := by
  have he_le : eOrliczPsiNorm p F μ ≤ eOrliczPsiNorm p (fun ω ↦ L * G ω) μ :=
    eOrliczPsiNorm_mono_ae hp hae
  rw [eOrliczPsiNorm_const_mul hp, abs_of_nonneg hL] at he_le
  have hfin : ENNReal.ofReal L * eOrliczPsiNorm p G μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem
  refine ⟨by rw [memOrliczPsi_iff]; exact ne_top_of_le_ne_top hfin he_le, ?_⟩
  rw [psiOrliczNorm_def]
  exact (ENNReal.toReal_mono hfin he_le).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, psiOrliczNorm_def])

/-- **Note 1 (scalar radial Lipschitz bound)**: if `g : ℝ → ℝ` is `L`-Lipschitz (`L ≥ 0`)
and `p > 0`, then whenever `|X|_p - ‖|X|_p‖_{L^p} ∈ L^{ψ_p}(μ)`,
`g(|X|_p) - g(‖|X|_p‖_{L^p}) ∈ L^{ψ_p}(μ)` and
`psiOrliczNorm p (g(|X|_p) - g(‖|X|_p‖_{L^p})) μ ≤ L * psiOrliczNorm p (|X|_p - ‖|X|_p‖_{L^p}) μ`.
-/
theorem psiOrliczNorm_comp_vecLpNorm_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (X : Fin n → Ω → ℝ) {g : ℝ → ℝ}
    (hg : ∀ u v : ℝ, |g u - g v| ≤ L * |u - v|)
    (hmem : MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ) :
    MemOrliczPsi p (fun ω ↦ g (vecLpNorm p X ω) - g (lpNormRV p (vecLpNorm p X) μ)) μ ∧
      psiOrliczNorm p (fun ω ↦ g (vecLpNorm p X ω) - g (lpNormRV p (vecLpNorm p X) μ)) μ ≤
        L * psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ :=
  psiOrliczNorm_le_mul_of_ae_le hp hL hmem <| ae_of_all _ fun _ ↦
    (hg _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hL])

/-- **Note 1 (radial `PiLp` Lipschitz bound)**: for a radial Lipschitz function `f x = g ‖x‖`
on `(ℝ^n, |·|_p)` (`p ≥ 1`), `f(X) - g(‖|X|_p‖_{L^p}) ∈ L^{ψ_p}(μ)` and
`psiOrliczNorm p (f(X) - g(‖|X|_p‖_{L^p})) μ ≤ lpLipNorm p f * psiOrliczNorm p (|X|_p -
‖|X|_p‖_{L^p}) μ` whenever `|X|_p - ‖|X|_p‖_{L^p} ∈ L^{ψ_p}(μ)`. -/
theorem psiOrliczNorm_radial_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (X : Fin n → Ω → ℝ)
    {f : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x, f x = g ‖x‖)
    (hbdd : BddAbove {r : ℝ | ∃ x y : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ),
      x ≠ y ∧ r = |f x - f y| / ‖x - y‖})
    (hmem : MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ) :
    MemOrliczPsi p (fun ω ↦ f (vecLp p X ω) - g (lpNormRV p (vecLpNorm p X) μ)) μ ∧
      psiOrliczNorm p (fun ω ↦ f (vecLp p X ω) - g (lpNormRV p (vecLpNorm p X) μ)) μ ≤
        lpLipNorm p f *
          psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfun : (fun ω ↦ f (vecLp p X ω) - g (lpNormRV p (vecLpNorm p X) μ)) =
      fun ω ↦ g (vecLpNorm p X ω) - g (lpNormRV p (vecLpNorm p X) μ) := by
    ext ω; rw [hf, vecLpNorm_def]
  rw [hfun]
  refine psiOrliczNorm_le_mul_of_ae_le hp0 (lpLipNorm_nonneg p f) hmem <| ae_of_all _ fun ω ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hvn : vecLpNorm p X = 0 := funext fun ω' ↦ by
      simp [vecLpNorm_eq_sum hp0, Real.zero_rpow (inv_ne_zero hp0.ne')]
    have hrv : lpNormRV p (vecLpNorm p X) μ = 0 := by
      rw [hvn, lpNormRV_def, eLpNorm_zero, ENNReal.toReal_zero]
    simp [congrFun hvn ω, hrv]
  · let e : ℝ → PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) := fun r ↦
      WithLp.toLp (ENNReal.ofReal p) (fun i : Fin n ↦ if i = ⟨0, hn⟩ then r else 0)
    have hdiff : e (vecLpNorm p X ω) - e (lpNormRV p (vecLpNorm p X) μ) =
        e (vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) := by
      ext i; simp only [e, PiLp.sub_apply]; split_ifs <;> ring
    have h1 : ‖e (vecLpNorm p X ω)‖ = vecLpNorm p X ω := by
      rw [norm_toLp_single hn hp0, abs_of_nonneg (vecLpNorm_nonneg p X ω)]
    have h2 : ‖e (lpNormRV p (vecLpNorm p X) μ)‖ = lpNormRV p (vecLpNorm p X) μ := by
      rw [norm_toLp_single hn hp0, abs_of_nonneg (lpNormRV_nonneg p _ μ)]
    calc |g (vecLpNorm p X ω) - g (lpNormRV p (vecLpNorm p X) μ)|
        = |f (e (vecLpNorm p X ω)) - f (e (lpNormRV p (vecLpNorm p X) μ))| := by
          rw [hf, h1, hf, h2]
      _ ≤ lpLipNorm p f * ‖e (vecLpNorm p X ω) - e (lpNormRV p (vecLpNorm p X) μ)‖ :=
          abs_sub_le_lpLipNorm_mul hp hbdd _ _
      _ = |lpLipNorm p f * (vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ)| := by
          rw [hdiff, norm_toLp_single hn hp0, abs_mul, abs_of_nonneg (lpLipNorm_nonneg p f)]

end LipschitzAndRadial

/-! ### Technical power lemmas and dimension-free main theorem for $p \ge 2$ -/

section MainTheorem

private lemma abs_sub_one_le_abs_rpow_sub_one {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    |x - 1| ≤ |x ^ p - 1| := by
  rcases le_total 1 x with hx1 | hx1
  · have hxp : x ≤ x ^ p := Real.self_le_rpow_of_one_le hx1 hp
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have hxp : x ^ p ≤ x := Real.rpow_le_self_of_le_one hx hx1 hp
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Power deviation lower bound for `x, δ ≥ 0` and `p ≥ 1`: if `δ ≤ |x - 1|`, then
`max δ (δ ^ p) ≤ |x ^ p - 1|`. -/
theorem max_le_abs_rpow_sub_one {p x δ : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (h : δ ≤ |x - 1|) : max δ (δ ^ p) ≤ |x ^ p - 1| := by
  have h1 : δ ≤ |x ^ p - 1| := h.trans (abs_sub_one_le_abs_rpow_sub_one hp hx)
  refine max_le h1 ?_
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · exact (Real.rpow_le_self_of_le_one hδ hδ1 hp).trans h1
  · have hx1 : 1 < x := by
      by_contra! hle
      have : |x - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    have hx_ge : 1 + δ ≤ x := by
      rw [abs_of_pos (by linarith)] at h; linarith
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hpow : 1 + δ ^ p ≤ x ^ p := by
      calc 1 + δ ^ p = (1 : ℝ) ^ p + δ ^ p := by simp
        _ ≤ (1 + δ) ^ p := rpow_add_rpow_le_add_rpow hp zero_le_one hδ
        _ ≤ x ^ p := Real.rpow_le_rpow (by linarith) hx_ge hp0.le
    rw [abs_of_nonneg (by linarith [Real.rpow_nonneg hδ p])]
    linarith

/-- Lower bound on the Huber function `phiOne` at `max γ (γ ^ p)` for `p ≥ 2` and `γ ≥ 0`:
`(1 / 2) * γ ^ p ≤ phiOne (max γ (γ ^ p))`. -/
theorem half_rpow_le_phiOne_max {p γ : ℝ} (hp : 2 ≤ p) (hγ : 0 ≤ γ) :
    (1 / 2 : ℝ) * γ ^ p ≤ phiOne (max γ (γ ^ p)) := by
  have hp0 : 0 < p := by linarith
  rcases le_or_gt γ 1 with hγ1 | hγ1
  · have hgp : γ ^ p ≤ γ := Real.rpow_le_self_of_le_one hγ hγ1 (by linarith)
    have hmax : max γ (γ ^ p) = γ := max_eq_left hgp
    rw [hmax, phiOne_def, abs_of_nonneg hγ, ite_eq_left hγ1]
    have hp2 : γ ^ p ≤ γ ^ (2 : ℕ) := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge' hγ hγ1 zero_le_two hp
    linarith
  · have hgp_gt1 : 1 < γ ^ p := Real.one_lt_rpow hγ1 hp0
    have hgp_ge : γ ≤ γ ^ p := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith : (1 : ℝ) ≤ p)
      simpa using h1
    have hmax : max γ (γ ^ p) = γ ^ p := max_eq_right hgp_ge
    rw [hmax, phiOne_of_one_lt_abs (by rw [abs_of_pos (zero_lt_one.trans hgp_gt1)]; exact hgp_gt1),
      abs_of_pos (zero_lt_one.trans hgp_gt1)]
    linarith

/-- Universal constant `2 * tauPhiOneConst` (`= 2 * √2`) appearing in the dimension-free
concentration theorem. -/
def vecConcConst : ℝ := 2 * tauPhiOneConst

lemma vecConcConst_def : vecConcConst = 2 * tauPhiOneConst := rfl

/-- Positivity of `vecConcConst`. -/
theorem vecConcConst_pos : 0 < vecConcConst :=
  mul_pos zero_lt_two tauPhiOneConst_pos

/-- Strict lower bound `2 < vecConcConst`. -/
theorem two_lt_vecConcConst : 2 < vecConcConst := by
  rw [vecConcConst_def]; linarith [one_lt_tauPhiOneConst]

private lemma integrable_and_integral_abs_rpow_le_psiOrliczNorm_rpow {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p)
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi p X μ) :
    Integrable (fun ω ↦ |X ω| ^ p) μ ∧ ∫ ω, |X ω| ^ p ∂μ ≤ psiOrliczNorm p X μ ^ p := by
  rcases (psiOrliczNorm_nonneg p X μ).eq_or_lt with h0 | hpos
  · have hae0 : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff hp hX).mp
      ((ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right hmem)
    have hae_p : (fun ω ↦ |X ω| ^ p) =ᵐ[μ] 0 :=
      hae0.mono fun ω hω ↦ by simp [hω, Real.zero_rpow hp.ne']
    refine ⟨(integrable_zero _ _ _).congr hae_p.symm, ?_⟩
    rw [integral_congr_ae hae_p, show (0 : Ω → ℝ) = fun _ ↦ 0 from rfl, integral_zero]
    exact Real.rpow_nonneg (psiOrliczNorm_nonneg p X μ) p
  · set k : ℝ := psiOrliczNorm p X μ
    obtain ⟨hint_exp, hle2⟩ := integrable_exp_rpow_div_psiOrliczNorm_and_integral_le_two hX hp hmem
      hpos
    have hm_div : AEStronglyMeasurable (fun ω ↦ |X ω / k| ^ p) μ :=
      (((hX.norm.aemeasurable.div_const k).congr
        (ae_of_all _ fun ω ↦ by simp [abs_div, abs_of_pos hpos])).pow_const p).aestronglyMeasurable
    have hint_div : Integrable (fun ω ↦ |X ω / k| ^ p) μ :=
      hint_exp.mono' hm_div <| ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        linarith [Real.add_one_le_exp (|X ω / k| ^ p)]
    have hpow_eq : (fun ω ↦ |X ω| ^ p) = fun ω ↦ k ^ p * |X ω / k| ^ p := by
      ext ω; rw [abs_div, abs_of_pos hpos, Real.div_rpow (abs_nonneg _) hpos.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos p).ne']
    have hint_one_add : ∫ ω, (1 + |X ω / k| ^ p) ∂μ ≤ 2 :=
      (integral_mono ((integrable_const (1 : ℝ)).add hint_div) hint_exp fun ω ↦ by
        simpa only [Pi.add_apply] using
          le_trans (le_of_eq (add_comm _ _)) (Real.add_one_le_exp (|X ω / k| ^ p))).trans hle2
    have hdiv_le1 : ∫ ω, |X ω / k| ^ p ∂μ ≤ 1 := by
      rw [integral_add (integrable_const _) hint_div, integral_const, probReal_univ,
        one_smul] at hint_one_add
      linarith
    refine ⟨by rw [hpow_eq]; exact hint_div.const_mul _, ?_⟩
    rw [hpow_eq, integral_const_mul]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le p) hdiv_le1

private lemma tail_bound_vecLpNorm_sub_of_eq_integral_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi p (X i) μ)
    (heq : ∀ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ)
    (hμ_pos : 0 < lpNormRV p (X ⟨0, hn⟩) μ)
    (hint0 : Integrable (fun ω ↦ |X ⟨0, hn⟩ ω| ^ p) μ)
    (hint0_le : ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ ≤ psiOrliczNorm p (X ⟨0, hn⟩) μ ^ p) :
    let μ1 := lpNormRV p (X ⟨0, hn⟩) μ
    let Kp := maxPsiOrliczNorm p X μ
    let L := (2 : ℝ) ^ (1 / p) * vecConcConst * (Kp / μ1) ^ (p - 1) * Kp
    0 < L ∧ ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ |vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * μ1|} ≤
        2 * Real.exp (-((t / L) ^ p)) := by
  intro μ1 Kp L
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hμ_pow_pos : 0 < μ1 ^ p := Real.rpow_pos_of_pos hμ_pos p
  have hμ_pow_eq : μ1 ^ p = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ :=
    lpNormRV_rpow_eq_integral_abs_rpow hp0 (hX ⟨0, hn⟩) hint0
  have hKp_ge : μ1 ^ p ≤ Kp ^ p := hμ_pow_eq.trans_le <| hint0_le.trans <| Real.rpow_le_rpow
    (psiOrliczNorm_nonneg p _ _) (psiOrliczNorm_le_maxPsiOrliczNorm p X μ _) hp0.le
  have hKp_pos : 0 < Kp := by
    rcases (maxPsiOrliczNorm_nonneg p X μ).eq_or_lt with h0 | hpos
    · exfalso; rw [show Kp = 0 from h0.symm, Real.zero_rpow hp0.ne'] at hKp_ge; linarith
    · exact hpos
  let Z : Fin n → Ω → ℝ := fun i ω ↦ |X i ω| ^ p / μ1 ^ p
  have hZ_fun : ∀ i : Fin n, Z i = fun ω ↦ (1 / μ1 ^ p) * |X i ω| ^ p := fun i ↦ by
    ext ω; simp [Z, div_eq_inv_mul]
  have hind_Z : iIndepFun Z μ := hindep.comp (fun _ x ↦ |x| ^ p / μ1 ^ p) fun _ ↦
    (continuous_abs.measurable.pow_const p).div_const _
  have hZ_meas : ∀ i : Fin n, AEStronglyMeasurable (Z i) μ := fun i ↦
    (((continuous_abs.measurable.comp_aemeasurable (hX i).aemeasurable).pow_const p).div_const
      _).aestronglyMeasurable
  have hZ_mem : ∀ i : Fin n, MemOrliczPsi 1 (Z i) μ := fun i ↦ by
    rw [memOrliczPsi_iff, hZ_fun i, eOrliczPsiNorm_const_mul zero_lt_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memOrliczPsi_rpow_abs_and_norm hp0 zero_lt_one (hX i) (by simpa using hmem i)).1
  have hZ_norm : ∀ i : Fin n, psiOrliczNorm 1 (Z i) μ ≤ (Kp / μ1) ^ p := fun i ↦ by
    have hr := (memOrliczPsi_rpow_abs_and_norm hp0 zero_lt_one (hX i) (by simpa using hmem i)).2
    rw [mul_one] at hr
    rw [hZ_fun i, psiOrliczNorm_const_mul zero_lt_one, abs_of_pos (one_div_pos.mpr hμ_pow_pos), hr,
      one_div_mul_eq_div, Real.div_rpow hKp_pos.le hμ_pos.le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (psiOrliczNorm_nonneg p _ _)
      (psiOrliczNorm_le_maxPsiOrliczNorm p X μ i) hp0.le) hμ_pow_pos.le
  have hZ_mean : ∀ i : Fin n, ∫ ω, Z i ω ∂μ = 1 := fun i ↦ by
    dsimp [Z]; rw [integral_div, heq i, ← hμ_pow_eq, div_self hμ_pow_pos.ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : ℝ := (n : ℝ) ^ (1 / p) * μ1
  have hS_pos : 0 < S := mul_pos (Real.rpow_pos_of_pos hn_pos _) hμ_pos
  have hS_pow : S ^ p = (n : ℝ) * μ1 ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hμ_pos.le, ← Real.rpow_mul hn_pos.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hsum_Z_eq : ∀ ω, (1 / (n : ℝ)) * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂μ) =
      (vecLpNorm p X ω / S) ^ p - 1 := fun ω ↦ by
    simp_rw [hZ_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hnum : (∑ i : Fin n, Z i ω) = vecLpNorm p X ω ^ p / μ1 ^ p := by
      dsimp [Z]; rw [← Finset.sum_div, vecLpNorm_rpow_eq_sum hp0]
    rw [hnum, mul_sub, one_div_mul_cancel hn_pos.ne',
      Real.div_rpow (vecLpNorm_nonneg p X ω) hS_pos.le, hS_pow]
    field_simp [hn_pos.ne', hμ_pow_pos.ne']
  refine ⟨by positivity [vecConcConst_pos], fun t ht ↦ ?_⟩
  set δ : ℝ := t / S
  have hδ : 0 ≤ δ := div_nonneg ht hS_pos.le
  have hsub : {ω | t ≤ |vecLpNorm p X ω - S|} ⊆
      {ω | max δ (δ ^ p) ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂μ)|} := by
    intro ω (hω : t ≤ |vecLpNorm p X ω - S|)
    have hscaled : δ ≤ |vecLpNorm p X ω / S - 1| := by
      rw [show δ = t / S from rfl, div_le_iff₀ hS_pos]
      calc t ≤ |vecLpNorm p X ω - S| := hω
        _ = |S * (vecLpNorm p X ω / S - 1)| := by congr 1; field_simp [hS_pos.ne']
        _ = |vecLpNorm p X ω / S - 1| * S := by rw [abs_mul, abs_of_pos hS_pos, mul_comm]
    have hmax := max_le_abs_rpow_sub_one hp1 (div_nonneg (vecLpNorm_nonneg p X ω) hS_pos.le)
      hδ hscaled
    rwa [← hsum_Z_eq ω] at hmax
  refine (measureReal_mono hsub).trans ((hind_Z.measureReal_abs_mean_sub_ge_le_phiOne hn hZ_meas
    hZ_mem hZ_norm (t := max δ (δ ^ p)) (le_max_of_le_left hδ)).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  set r : ℝ := 1 / (vecConcConst * (Kp / μ1) ^ p)
  have hdenom_ge2 : 2 ≤ vecConcConst * (Kp / μ1) ^ p := by
    have h1 : 1 ≤ (Kp / μ1) ^ p := by
      rw [Real.div_rpow hKp_pos.le hμ_pos.le]; exact (one_le_div hμ_pow_pos).mpr hKp_ge
    nlinarith [two_lt_vecConcConst, h1]
  have hr_pos : 0 < r := one_div_pos.mpr (by linarith)
  have hr_le1 : r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have harg_le : max (r * δ) ((r * δ) ^ p) ≤
      max δ (δ ^ p) / (2 * tauPhiOneConst * (Kp / μ1) ^ p) := by
    rw [div_eq_mul_inv, mul_comm (max δ (δ ^ p)), ← vecConcConst_def, ← one_div]
    refine max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hr_pos.le) ?_
    rw [Real.mul_rpow hr_pos.le hδ]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one hr_pos.le hr_le1 hp1)
      (Real.rpow_nonneg hδ p)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hr_pos.le)
  have hphi_le : (1 / 2 : ℝ) * (r * δ) ^ p ≤
      phiOne (max δ (δ ^ p) / (2 * tauPhiOneConst * (Kp / μ1) ^ p)) := by
    refine (half_rpow_le_phiOne_max hp (mul_nonneg hr_pos.le hδ)).trans (phiOne_mono_abs ?_)
    rwa [abs_of_nonneg (le_max_of_le_left (mul_nonneg hr_pos.le hδ)),
      abs_of_nonneg (div_nonneg (le_max_of_le_left hδ) (by positivity [tauPhiOneConst_pos]))]
  have hL_rel : L = (2 : ℝ) ^ (1 / p) * μ1 / r := by
    have hK_rel : (Kp / μ1) ^ (p - 1) * Kp = μ1 * (Kp / μ1) ^ p := by
      conv_lhs => rhs; rw [← div_mul_cancel₀ Kp hμ_pos.ne']
      rw [← mul_assoc, ← Real.rpow_add_one (div_pos hKp_pos hμ_pos).ne', sub_add_cancel, mul_comm]
    dsimp [L, r]; rw [mul_assoc _ ((Kp / μ1) ^ (p - 1)), hK_rel, div_div_eq_mul_div, div_one]; ring
  have hexp_eq : (n : ℝ) * ((1 / 2 : ℝ) * (r * δ) ^ p) = (t / L) ^ p := by
    rw [show t / L = (n : ℝ) ^ (1 / p) * (r * δ) / (2 : ℝ) ^ (1 / p) by
      dsimp [δ, S]; rw [hL_rel]
      field_simp [hn_pos.ne', hμ_pos.ne', hr_pos.ne', (Real.rpow_pos_of_pos two_pos (1 / p)).ne'],
      Real.div_rpow (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (mul_nonneg hr_pos.le hδ))
        (Real.rpow_nonneg zero_le_two _),
      Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) (mul_nonneg hr_pos.le hδ),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul zero_le_two,
      one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
    ring
  rw [← hexp_eq, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hphi_le hn_pos.le)

/-- **Main dimension-free concentration theorem**: for `n > 0`, `p ≥ 2`, and independent
$p$-sub-exponential random variables `X : Fin n → Ω → ℝ` sharing equal `L^p` moments
`∫ |X i|^p = ∫ |X 0|^p`, `|X|_p - n^(1/p) ‖X 0‖_{L^p} ∈ L^{ψ_p}(μ)` and
`psiOrliczNorm p (|X|_p - n^(1/p) ‖X 0‖_{L^p}) μ ≤ 6^(1/p) * vecConcConst *`
`(K_p / ‖X 0‖_{L^p})^(p-1) * K_p`, with no dependence on `n`. -/
theorem psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi p (X i) μ)
    (heq : ∀ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ) :
    MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * lpNormRV p (X ⟨0, hn⟩) μ) μ ∧
      psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * lpNormRV p (X ⟨0, hn⟩) μ) μ ≤
        (6 : ℝ) ^ (1 / p) * vecConcConst *
          (maxPsiOrliczNorm p X μ / lpNormRV p (X ⟨0, hn⟩) μ) ^ (p - 1) *
          maxPsiOrliczNorm p X μ := by
  have hp0 : 0 < p := by linarith
  set μ1 : ℝ := lpNormRV p (X ⟨0, hn⟩) μ
  set Kp : ℝ := maxPsiOrliczNorm p X μ
  have hint_all : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ p) μ ∧
      ∫ ω, |X i ω| ^ p ∂μ ≤ psiOrliczNorm p (X i) μ ^ p := fun i ↦
    integrable_and_integral_abs_rpow_le_psiOrliczNorm_rpow hp0 (hX i) (hmem i)
  have hdiff_meas :
      AEStronglyMeasurable (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * μ1) μ :=
    (aestronglyMeasurable_vecLpNorm hp0 hX).sub aestronglyMeasurable_const
  rcases (lpNormRV_nonneg p (X ⟨0, hn⟩) μ).eq_or_lt with hμ0 | hμ_pos
  · have hμ0' : μ1 = 0 := hμ0.symm
    have hint0 : ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ = 0 := by
      have hpow := lpNormRV_rpow_eq_integral_abs_rpow hp0 (hX ⟨0, hn⟩) (hint_all ⟨0, hn⟩).1
      rw [show lpNormRV p (X ⟨0, hn⟩) μ = μ1 from rfl, hμ0', Real.zero_rpow hp0.ne'] at hpow
      exact hpow.symm
    have hX_ae0 : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = 0 := ae_all_iff.mpr fun i ↦ by
      have hae_p : (fun ω ↦ |X i ω| ^ p) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
          (hint_all i).1).mp ((heq i).trans hint0)
      exact hae_p.mono fun ω hω ↦ abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hω)
    have he0 : eOrliczPsiNorm p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * μ1) μ = 0 :=
      (eOrliczPsiNorm_eq_zero_iff hp0 hdiff_meas).mpr <| hX_ae0.mono fun ω hω ↦ by
        simp [vecLpNorm_eq_sum hp0, hω, Real.zero_rpow hp0.ne',
          Real.zero_rpow (inv_ne_zero hp0.ne'), hμ0']
    refine ⟨by rw [memOrliczPsi_iff, he0]; exact ENNReal.zero_ne_top, ?_⟩
    rw [psiOrliczNorm_def, he0, ENNReal.toReal_zero]
    positivity [vecConcConst_pos, maxPsiOrliczNorm_nonneg p X μ, lpNormRV_nonneg p (X ⟨0, hn⟩) μ]
  · obtain ⟨hL_pos, htail⟩ := tail_bound_vecLpNorm_sub_of_eq_integral_abs_rpow hn hp hindep hX
      hmem heq hμ_pos (hint_all ⟨0, hn⟩).1 (hint_all ⟨0, hn⟩).2
    obtain ⟨hmem_res, hnorm_res⟩ :=
      psiOrliczNorm_le_rpow_three_mul_of_tail_bound hdiff_meas hp0 hL_pos htail
    have h32 : (3 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / p) = (6 : ℝ) ^ (1 / p) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    exact ⟨hmem_res, hnorm_res.trans_eq (by
      rw [show (3 : ℝ) ^ (1 / p) * ((2 : ℝ) ^ (1 / p) * vecConcConst * (Kp / μ1) ^ (p - 1) * Kp) =
        ((3 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / p)) * vecConcConst * (Kp / μ1) ^ (p - 1) * Kp by ring,
        h32])⟩

/-- Existential-constant version of the dimension-free concentration theorem (`p ≥ 2`, `n > 0`):
there exists a universal `C > 0` independent of `n, p, X` satisfying the dimension-free bound. -/
theorem exists_psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (hn : 0 < n) {p : ℝ}, 2 ≤ p → ∀ {X : Fin n → Ω → ℝ},
      iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, MemOrliczPsi p (X i) μ) →
      (∀ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ) →
      MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * lpNormRV p (X ⟨0, hn⟩) μ) μ ∧
        psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * lpNormRV p (X ⟨0, hn⟩) μ) μ ≤
          (6 : ℝ) ^ (1 / p) * C *
            (maxPsiOrliczNorm p X μ / lpNormRV p (X ⟨0, hn⟩) μ) ^ (p - 1) *
            maxPsiOrliczNorm p X μ := by
  refine ⟨vecConcConst, vecConcConst_pos, ?_⟩
  intro _ _ _ _ _ hn _ hp _ hindep hX hmem heq
  exact psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow hn hp hindep hX hmem heq

end MainTheorem

/-! ### Standard $p$-normal vector concentration and joint intended-domain witnesses -/

section PNormalAndWitnesses

private lemma eOrliczPsiNorm_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {f : Ω → Ω'} (hf : AEMeasurable f μ) {g : Ω' → ℝ}
    (hg : AEMeasurable g (μ.map f)) (p : ℝ) :
    eOrliczPsiNorm p g (μ.map f) = eOrliczPsiNorm p (fun ω ↦ g (f ω)) μ := by
  have hm : ∀ c : ℝ≥0,
      AEMeasurable (fun y ↦ ENNReal.ofReal (psiOrlicz p (|g y| / (c : ℝ)))) (μ.map f) := fun c ↦ by
    simp_rw [psiOrlicz_def]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((((continuous_abs.measurable.comp_aemeasurable hg).div_const
        (c : ℝ)).pow_const p).exp.sub_const 1)
  rw [eOrliczPsiNorm_def, eOrliczPsiNorm_def]
  congr 1; funext c
  rw [lintegral_map' (hm c) hf]

private lemma eOrliczPsiNorm_eq_pNormal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}
    {Y : Ω → ℝ} (hlaw : HasLaw Y (pNormalMeasure p) μ) :
    eOrliczPsiNorm p Y μ = eOrliczPsiNorm p (id : ℝ → ℝ) (pNormalMeasure p) := by
  rw [← hlaw.map_eq, eOrliczPsiNorm_map hlaw.aemeasurable aemeasurable_id p]
  rfl

private lemma integral_abs_rpow_eq_one_of_hasLaw_pNormal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ} (hp : 0 < p) {Y : Ω → ℝ} (hlaw : HasLaw Y (pNormalMeasure p) μ) :
    Integrable (fun ω ↦ |Y ω| ^ p) μ ∧ ∫ ω, |Y ω| ^ p ∂μ = 1 := by
  have hm : Integrable (fun x : ℝ ↦ |x| ^ p) (μ.map Y) := by
    rw [hlaw.map_eq]; exact integrable_abs_rpow_pNormalMeasure hp
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hlaw.aemeasurable).mp hm, ?_⟩
  have heq := integral_map hlaw.aemeasurable
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable
  rw [hlaw.map_eq, integral_abs_rpow_pNormalMeasure hp] at heq
  exact heq.symm

/-- Concentration of `|g_p|_p - n^(1/p)` for independent standard $p$-normal coordinates
(`n > 0, p ≥ 2`):
`psiOrliczNorm p (|g_p|_p - n^(1/p)) μ ≤ (8 / 3) * vecConcConst * 6 ^ (1 / p)`. -/
theorem psiOrliczNorm_vecLpNorm_sub_of_hasLaw_pNormalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (pNormalMeasure p) μ) :
    MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p)) μ ∧
      psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p)) μ ≤
        (8 / 3 : ℝ) * vecConcConst * (6 : ℝ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have _ : IsProbabilityMeasure (pNormalMeasure p) := isProbabilityMeasure_pNormalMeasure hp0
  obtain ⟨hmem_p, hnorm_p⟩ := psiOrliczNorm_pNormalMeasure hp0
  have hX_meas : ∀ i : Fin n, AEStronglyMeasurable (X i) μ := fun i ↦
    (hlaw i).aemeasurable.aestronglyMeasurable
  have hmem_X : ∀ i : Fin n, MemOrliczPsi p (X i) μ := fun i ↦ by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_eq_pNormal (hlaw i), ← memOrliczPsi_iff]; exact hmem_p
  have hnorm_X : ∀ i : Fin n, psiOrliczNorm p (X i) μ = (8 / 3 : ℝ) ^ (1 / p) := fun i ↦ by
    rw [psiOrliczNorm_def, eOrliczPsiNorm_eq_pNormal (hlaw i), ← psiOrliczNorm_def]; exact hnorm_p
  have hint_eq1 : ∀ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ = 1 := fun i ↦
    (integral_abs_rpow_eq_one_of_hasLaw_pNormal hp0 (hlaw i)).2
  have hlp1 : lpNormRV p (X ⟨0, hn⟩) μ = 1 := by
    rw [lpNormRV_eq_rpow_integral_abs_rpow hp0 (hX_meas ⟨0, hn⟩)
        (integral_abs_rpow_eq_one_of_hasLaw_pNormal hp0 (hlaw ⟨0, hn⟩)).1,
      hint_eq1 ⟨0, hn⟩, Real.one_rpow]
  have hmax : maxPsiOrliczNorm p X μ = (8 / 3 : ℝ) ^ (1 / p) :=
    maxPsiOrliczNorm_eq_const_of_forall_eq p hn X μ (Real.rpow_nonneg (by norm_num) _) hnorm_X
  obtain ⟨hmem_res, hnorm_res⟩ :=
    psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow hn hp hindep hX_meas hmem_X
      fun i ↦ by rw [hint_eq1 i, hint_eq1 ⟨0, hn⟩]
  rw [hlp1, mul_one] at hmem_res hnorm_res
  rw [div_one, hmax] at hnorm_res
  have hpow : ((8 / 3 : ℝ) ^ (1 / p)) ^ (p - 1) * (8 / 3 : ℝ) ^ (1 / p) = (8 / 3 : ℝ) := by
    rw [← Real.rpow_add_one (Real.rpow_pos_of_pos (by norm_num) _).ne', sub_add_cancel,
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp0.ne', Real.rpow_one]
  refine ⟨hmem_res, hnorm_res.trans_eq ?_⟩
  rw [mul_assoc _ _ ((8 / 3 : ℝ) ^ (1 / p)), hpow]; ring

/-- Concrete product-space realization `(Fin n → ℝ, Measure.pi (fun _ ↦ pNormalMeasure p))`
for independent standard $p$-normal vectors (`n > 0`, `p ≥ 2`). -/
theorem exists_pi_pNormalMeasure_vecLpNorm_sub_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ pNormalMeasure p
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, HasLaw (X i) (pNormalMeasure p) μ) ∧
      lpNormRV p (X ⟨0, hn⟩) μ = 1 ∧
      maxPsiOrliczNorm p X μ = (8 / 3 : ℝ) ^ (1 / p) ∧
      MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p)) μ ∧
      psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p)) μ ≤
        (8 / 3 : ℝ) * vecConcConst * (6 : ℝ) ^ (1 / p) := by
  intro μ X
  have hp0 : 0 < p := by linarith
  have _ : IsProbabilityMeasure (pNormalMeasure p) := isProbabilityMeasure_pNormalMeasure hp0
  have hindep : iIndepFun X μ := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin n, HasLaw (X i) (pNormalMeasure p) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hlp1 : lpNormRV p (X ⟨0, hn⟩) μ = 1 := by
    obtain ⟨hint0, heq0⟩ := integral_abs_rpow_eq_one_of_hasLaw_pNormal hp0 (hlaw ⟨0, hn⟩)
    rw [lpNormRV_eq_rpow_integral_abs_rpow hp0 (hlaw ⟨0, hn⟩).aemeasurable.aestronglyMeasurable
      hint0, heq0, Real.one_rpow]
  have hmax : maxPsiOrliczNorm p X μ = (8 / 3 : ℝ) ^ (1 / p) :=
    maxPsiOrliczNorm_eq_const_of_forall_eq p hn X μ (Real.rpow_nonneg (by norm_num) _) fun i ↦ by
      rw [psiOrliczNorm_def, eOrliczPsiNorm_eq_pNormal (hlaw i), ← psiOrliczNorm_def]
      exact (psiOrliczNorm_pNormalMeasure hp0).2
  obtain ⟨hmem, hle⟩ := psiOrliczNorm_vecLpNorm_sub_of_hasLaw_pNormalMeasure hn hp hindep hlaw
  exact ⟨inferInstance, hindep, hlaw, hlp1, hmax, hmem, hle⟩

/-- **Joint intended-domain non-vacuity witness** for the main theorem: at `n = 4, p = 3`,
standard `3`-normal product coordinates simultaneously satisfy all hypotheses of
`psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow` with non-degenerate positive norms
`lpNormRV 3 (X 0) μ = 1 > 0` and `maxPsiOrliczNorm 3 X μ = (8 / 3)^(1/3) > 0`. -/
theorem exists_joint_mthm_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n : ℕ) (hn : 0 < n) (p : ℝ) (_ : 2 ≤ p) (X : Fin n → Ω → ℝ),
      iIndepFun X μ ∧ (∀ i, AEStronglyMeasurable (X i) μ) ∧ (∀ i, MemOrliczPsi p (X i) μ) ∧
      (∀ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ) ∧
      0 < lpNormRV p (X ⟨0, hn⟩) μ ∧ 0 < maxPsiOrliczNorm p X μ ∧
      MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * lpNormRV p (X ⟨0, hn⟩) μ) μ ∧
      psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - (n : ℝ) ^ (1 / p) * lpNormRV p (X ⟨0, hn⟩) μ) μ ≤
        (6 : ℝ) ^ (1 / p) * vecConcConst *
          (maxPsiOrliczNorm p X μ / lpNormRV p (X ⟨0, hn⟩) μ) ^ (p - 1) *
          maxPsiOrliczNorm p X μ := by
  let μ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ pNormalMeasure 3
  let X : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i ω ↦ ω i
  have _ : IsProbabilityMeasure (pNormalMeasure (3 : ℝ)) :=
    isProbabilityMeasure_pNormalMeasure (by norm_num)
  obtain ⟨hprob, hindep, hlaw, hlp1, hmax, _, _⟩ :=
    exists_pi_pNormalMeasure_vecLpNorm_sub_le (n := 4) (by decide) (p := 3) (by norm_num)
  have hmeas : ∀ i : Fin 4, AEStronglyMeasurable (X i) μ := fun i ↦
    (hlaw i).aemeasurable.aestronglyMeasurable
  have hmem : ∀ i : Fin 4, MemOrliczPsi 3 (X i) μ := fun i ↦ by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_eq_pNormal (hlaw i), ← memOrliczPsi_iff]
    exact (psiOrliczNorm_pNormalMeasure (by norm_num)).1
  have heq : ∀ i : Fin 4, ∫ ω, |X i ω| ^ (3 : ℝ) ∂μ =
      ∫ ω, |X ⟨0, by decide⟩ ω| ^ (3 : ℝ) ∂μ := fun i ↦ by
    rw [(integral_abs_rpow_eq_one_of_hasLaw_pNormal (by norm_num) (hlaw i)).2,
      (integral_abs_rpow_eq_one_of_hasLaw_pNormal (by norm_num) (hlaw ⟨0, by decide⟩)).2]
  obtain ⟨hmem_res, hnorm_res⟩ :=
    psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow (by decide) (by norm_num : (2 : ℝ) ≤ 3)
      hindep hmeas hmem heq
  exact ⟨Fin 4 → ℝ, inferInstance, μ, hprob, 4, by decide, 3, by norm_num, X, hindep, hmeas, hmem,
    heq, by rw [hlp1]; exact zero_lt_one, by rw [hmax]; positivity, hmem_res, hnorm_res⟩

/-- **Joint non-vacuity witness for $1 \le p < 2$ with unequal coordinate moments**: on `n = 2`,
`p = 3 / 2`, independent `3/2`-normal coordinates scaled by `1` and `2` satisfy every hypothesis of
`psiOrliczNorm_vecLpNorm_sub_le` while `∫ |X 0|^(3/2) ≠ ∫ |X 1|^(3/2)` and
`0 < maxPsiOrliczNorm (3/2) X μ`. -/
theorem exists_joint_kwap_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n : ℕ) (p : ℝ) (_ : 1 ≤ p) (X : Fin n → Ω → ℝ),
      1 < p ∧ p < 2 ∧ iIndepFun X μ ∧ (∀ i, AEStronglyMeasurable (X i) μ) ∧
      (∀ i, MemOrliczPsi p (X i) μ) ∧
      (∃ i j : Fin n, ∫ ω, |X i ω| ^ p ∂μ ≠ ∫ ω, |X j ω| ^ p ∂μ) ∧
      0 < maxPsiOrliczNorm p X μ ∧
      MemOrliczPsi p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ ∧
      psiOrliczNorm p (fun ω ↦ vecLpNorm p X ω - lpNormRV p (vecLpNorm p X) μ) μ ≤
        (n : ℝ) ^ (1 / (2 * p)) * (10 * tauPhiOneConst) ^ (1 / p) *
          maxPsiOrliczNorm p X μ := by
  let p : ℝ := 3 / 2
  have hp0 : 0 < p := by norm_num [p]
  have _ : IsProbabilityMeasure (pNormalMeasure p) := isProbabilityMeasure_pNormalMeasure hp0
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ pNormalMeasure p
  let scale : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ scale i * ω i
  have hindep : iIndepFun X μ :=
    (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).comp
      (fun i x ↦ scale i * x) fun i ↦ measurable_const_mul (scale i)
  have hlaw0 : ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) (pNormalMeasure p) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hmeas : ∀ i : Fin 2, AEStronglyMeasurable (X i) μ := fun i ↦
    ((hlaw0 i).aemeasurable.const_mul (scale i)).aestronglyMeasurable
  have hmem : ∀ i : Fin 2, MemOrliczPsi p (X i) μ := fun i ↦ by
    rw [memOrliczPsi_iff, show X i = fun ω ↦ scale i * (fun ω' : Fin 2 → ℝ ↦ ω' i) ω from rfl,
      eOrliczPsiNorm_const_mul hp0, eOrliczPsiNorm_eq_pNormal (hlaw0 i)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (psiOrliczNorm_pNormalMeasure hp0).1
  have hint_eq : ∀ i : Fin 2, ∫ ω, |X i ω| ^ p ∂μ = |scale i| ^ p := fun i ↦ by
    have hfun : (fun ω ↦ |X i ω| ^ p) = fun ω ↦ |scale i| ^ p * |ω i| ^ p := by
      ext ω; simp [X, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hfun, integral_const_mul,
      (integral_abs_rpow_eq_one_of_hasLaw_pNormal hp0 (hlaw0 i)).2, mul_one]
  have hne_mom : ∫ ω, |X 0 ω| ^ p ∂μ ≠ ∫ ω, |X 1 ω| ^ p ∂μ := by
    rw [hint_eq 0, hint_eq 1]
    simp only [scale, ↓reduceIte, Fin.isValue, one_ne_zero, abs_one, Real.one_rpow, Nat.abs_ofNat]
    linarith [Real.one_lt_rpow one_lt_two hp0]
  have hmax_pos : 0 < maxPsiOrliczNorm p X μ := by
    refine lt_of_lt_of_le ?_ (psiOrliczNorm_le_maxPsiOrliczNorm p X μ 0)
    rw [show X 0 = fun ω ↦ (1 : ℝ) * ω 0 by ext ω; simp [X, scale], psiOrliczNorm_const_mul hp0,
      abs_one, one_mul, psiOrliczNorm_def, eOrliczPsiNorm_eq_pNormal (hlaw0 0), ← psiOrliczNorm_def,
      (psiOrliczNorm_pNormalMeasure hp0).2]
    positivity
  obtain ⟨hmem_res, hnorm_res⟩ :=
    psiOrliczNorm_vecLpNorm_sub_le (by norm_num [p] : 1 ≤ p) hindep hmeas hmem
  exact ⟨Fin 2 → ℝ, inferInstance, μ, inferInstance, 2, p, by norm_num [p], X,
    by norm_num [p], by norm_num [p], hindep, hmeas, hmem, ⟨0, 1, hne_mom⟩, hmax_pos,
    hmem_res, hnorm_res⟩

end PNormalAndWitnesses

end Papers.arxiv_1909_06776

end
