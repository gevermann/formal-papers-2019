module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Momenzadeh, S. Norouzpoor, "Study of new
   class of q-fractional derivative and its properties", arXiv:1905.11115 (v1),
   https://arxiv.org/abs/1905.11115. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_11115.OperatorProperties

/-!
# Cauchy Problem and Existence-Uniqueness for $(p, q)$-Caputo Fractional Equations

Complete, `sorry`-free formalization under standard Lean axioms of Section 3 of M. Momenzadeh and
S. Norouzpoor, *Study of new class of q-fractional Operator and its properties*
(`arXiv:1905.11115v1`, submitted 2019-05-27; source `main.tex` `LastRevised` 2020-01-29,
lines 464–602):

1. **Volterra $q$-integral equivalence (Lemma 6, Eqs. 22–24)**: equivalence between the
   $(p, q)$-Caputo initial-value problem $({}^c D_{a^+, p, q}^\alpha u)(t) = f(t, u(t))$,
   $u(a) = \zeta$, and the Volterra $(p, q)$-fractional integral equation
   $u(t) = \zeta + J_{a^+, p, q}^\alpha f(\cdot, u)(t)$, both at $a = 0$ on $[0, T]$
   (`cauchyProblem_zero_iff_integralEq`) and on $q$-geometric grids $a = b q^N$
   (`cauchyProblem_grid_iff_integralEq`), with arbitrary $\zeta \in \mathbb{R}$.
2. **Picard successive approximations (Eq. 25)**: 1-indexed iteration `picardApprox` with
   $\varphi_0(t) = \varphi_1(t) = \zeta$ and
   $\varphi_{n+1}(t) = \zeta + J_{a^+, p, q}^\alpha f(\cdot, \varphi_n)(t)$ for $n \ge 1$.
3. **Existence and uniqueness (Theorem 7, Eq. 26)**: contraction estimates
   `picardApprox_zero_succ_sub_le` and `picardApprox_grid_succ_sub_le`, uniform convergence of the
   Picard iterates, and existence and uniqueness of solutions at $a = 0$ on $[0, T]$
   (`existsUnique_integralEq_zero`, `existsUnique_cauchyProblem_zero`) and on $q$-geometric grids
   $a = b q^N$ (`existsUnique_cauchyProblem_grid`), under explicit Picard tube (`h_tube`) and
   contraction (`h_contr`) hypotheses.

## Main declarations

* `Papers.arxiv_1905_11115.cauchyProblem_zero_iff_integralEq`,
  `Papers.arxiv_1905_11115.cauchyProblem_grid_iff_integralEq`.
* `Papers.arxiv_1905_11115.picardApprox`,
  `Papers.arxiv_1905_11115.picardApprox_zero`,
  `Papers.arxiv_1905_11115.picardApprox_one`,
  `Papers.arxiv_1905_11115.picardApprox_succ_of_pos`.
* `Papers.arxiv_1905_11115.exists_local_bound_of_continuousAt_lip`,
  `Papers.arxiv_1905_11115.picardApprox_zero_mem_ball`,
  `Papers.arxiv_1905_11115.picardApprox_zero_succ_sub_le`,
  `Papers.arxiv_1905_11115.picardApprox_zero_succ_sub_le_of_le`,
  `Papers.arxiv_1905_11115.existsUnique_integralEq_zero`,
  `Papers.arxiv_1905_11115.existsUnique_cauchyProblem_zero`,
  `Papers.arxiv_1905_11115.picardApprox_grid_mem_ball`,
  `Papers.arxiv_1905_11115.picardApprox_grid_succ_sub_le`,
  `Papers.arxiv_1905_11115.existsUnique_cauchyProblem_grid`.

## Source correspondence

* `main.tex` (`arXiv:1905.11115v1`, Section 3, lines 464–602):
  - Lemma 6, Eqs. (22)–(24) (lines 473–499): `cauchyProblem_zero_iff_integralEq`,
    `cauchyProblem_grid_iff_integralEq` (restricted to $a = 0$ or $a = b q^N$; arbitrary initial
    value $\zeta \in \mathbb{R}$, avoiding the source's typographic specialization $u(a)=0$).
  - Successive approximations, Eq. (25) (lines 507–524): `picardApprox`, `picardApprox_zero`,
    `picardApprox_one`, `picardApprox_succ_of_pos`.
  - Theorem 7, Eq. (26) (lines 527–602): `exists_local_bound_of_continuousAt_lip`,
    `picardApprox_zero_mem_ball`, `picardApprox_zero_succ_sub_le`,
    `picardApprox_zero_succ_sub_le_of_le`, `existsUnique_integralEq_zero`,
    `existsUnique_cauchyProblem_zero`, `picardApprox_grid_mem_ball`,
    `picardApprox_grid_succ_sub_le`, `existsUnique_cauchyProblem_grid` (explicit tube and
    contraction bounds `h_tube`, `h_contr`).
-/

public section

namespace Papers.arxiv_1905_11115

open Filter Finset QCalculus
open scoped Topology

/-! ### Auxiliary congruence, linearity, and uniqueness helpers -/

section Helpers

private lemma rpow_rpow_inv_eq'' {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma rpow_inv_rpow_eq'' {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) :
    (s ^ (1 / p)) ^ p = s := by
  rw [← Real.rpow_mul hs, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma pqFracInt_zero_congr_Ioc {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {g₁ g₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hfg : ∀ w ∈ Set.Ioc 0 t, g₁ w = g₂ w) :
    pqFracInt 0 p q α g₁ t = pqFracInt 0 p q α g₂ t := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp [pqFracInt_zero_at_zero p q hα.ne']
  · rw [pqFracInt_zero_eq_tsum hq0 hq1 hp hα g₁ htpos,
      pqFracInt_zero_eq_tsum hq0 hq1 hp hα g₂ htpos]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hw : t * q ^ n ∈ Set.Ioc 0 t :=
      ⟨mul_pos htpos (pow_pos hq0 n), mul_le_of_le_one_right htpos.le (pow_le_one₀ hq0.le hq1.le)⟩
    rw [hfg _ hw]

private lemma pqFracInt_zero_sub_of_continuousOn {p q α T : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    pqFracInt 0 p q α (fun w ↦ g₁ w - g₂ w) t =
      pqFracInt 0 p q α g₁ t - pqFracInt 0 p q α g₂ t := by
  rcases ht.1.eq_or_lt with ht0 | htpos
  · rw [← ht0]; simp [pqFracInt_zero_at_zero p q hα.ne']
  · obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hg₁.abs
    obtain ⟨t₂, _, ht₂⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hg₂.abs
    have h0_summ : ∀ (g : ℝ → ℝ),
        Summable fun n : ℕ ↦
          q ^ n * ((0 * q ^ n) ^ (p - 1) * g (0 * q ^ n) *
            pqSubPow p q t (0 * q ^ n * q) (α - 1)) := fun g ↦ by
      simpa only [zero_mul] using (summable_geometric_of_lt_one hq0.le hq1).mul_right
        ((0 : ℝ) ^ (p - 1) * g 0 * pqSubPow p q t 0 (α - 1))
    have ht_summ : ∀ {g : ℝ → ℝ} {M : ℝ}, (∀ w ∈ Set.Icc 0 T, |g w| ≤ M) →
        Summable fun n : ℕ ↦
          q ^ n * ((t * q ^ n) ^ (p - 1) * g (t * q ^ n) *
            pqSubPow p q t (t * q ^ n * q) (α - 1)) := fun {g M} hM ↦
      summable_pqFracInt_zero_series hq0 hq1 hp hα htpos ⟨M, fun n ↦ hM _
        ⟨mul_nonneg htpos.le (pow_nonneg hq0.le n),
          (mul_le_of_le_one_right htpos.le (pow_le_one₀ hq0.le hq1.le)).trans ht.2⟩⟩
    exact pqFracInt_sub 0 p q α t (h0_summ g₁) (h0_summ g₂) (ht_summ ht₁) (ht_summ ht₂)

private lemma caputoPQDeriv_zero_add_const (p q α c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    caputoPQDeriv 0 p q α (fun w ↦ c + g w) t = caputoPQDeriv 0 p q α g t := by
  simp only [caputoPQDeriv_def, add_sub_add_left_eq_sub]

private lemma caputoPQDeriv_zero_sub_of_continuousOn {p q α T : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hv : ContinuousOn v (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    caputoPQDeriv 0 p q α (fun w ↦ u w - v w) t =
      caputoPQDeriv 0 p q α u t - caputoPQDeriv 0 p q α v t := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hu0 : ContinuousOn (fun w ↦ u w - u 0) (Set.Icc 0 T) := hu.sub continuousOn_const
  have hv0 : ContinuousOn (fun w ↦ v w - v 0) (Set.Icc 0 T) := hv.sub continuousOn_const
  have ht_icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hqt_icc : q * t ∈ Set.Icc 0 T :=
    ⟨mul_nonneg hq0.le ht.1.le, (mul_le_of_le_one_left ht.1.le hq1.le).trans ht.2⟩
  rw [caputoPQDeriv_def, caputoPQDeriv_def, caputoPQDeriv_def,
    pqRLDeriv_of_lt_one 0 p q hα0 hα1, pqRLDeriv_of_lt_one 0 p q hα0 hα1,
    pqRLDeriv_of_lt_one 0 p q hα0 hα1,
    qDeriv_of_ne_zero ht.1.ne', qDeriv_of_ne_zero ht.1.ne', qDeriv_of_ne_zero ht.1.ne']
  have hyt := pqFracInt_zero_sub_of_continuousOn hq0 hq1 hp h1α hu0 hv0 ht_icc
  have hyqt := pqFracInt_zero_sub_of_continuousOn hq0 hq1 hp h1α hu0 hv0 hqt_icc
  have hfun : (fun w ↦ (u w - v w) - (u 0 - v 0)) =
      fun w ↦ (u w - u 0) - (v w - v 0) := by ext w; ring
  rw [hfun, hyt, hyqt]; ring

private lemma caputoPQDeriv_zero_eq_zero_iff {p q α T : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc 0 T)) (hh0 : h 0 = 0)
    (hh_deriv : ∀ t ∈ Set.Ioc 0 T, caputoPQDeriv 0 p q α h t = 0) :
    ∀ t ∈ Set.Icc 0 T, h t = 0 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  let Φ : ℝ → ℝ := pqFracInt 0 p q (1 - α) h
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) :=
    continuousOn_pqFracInt_zero hq0 hq1 hp h1α hT hh_cont
  have hΦ0 : Φ 0 = 0 := pqFracInt_zero_at_zero p q h1α.ne' h
  have hΦ_step : ∀ {t : ℝ}, t ∈ Set.Ioc 0 T → Φ (q * t) = Φ t := by
    intro t ht
    have h0 := hh_deriv t ht
    rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one 0 p q hα0 hα1,
      show (fun w ↦ h w - h 0) = h by ext w; rw [hh0, sub_zero],
      qDeriv_of_ne_zero ht.1.ne'] at h0
    have htp_ne : t ^ (1 - p) ≠ 0 := (Real.rpow_pos_of_pos ht.1 (1 - p)).ne'
    have hden_ne : (1 - q) * t ≠ 0 := mul_ne_zero (sub_pos.mpr hq1).ne' ht.1.ne'
    have hdiv0 : (Φ t - Φ (q * t)) / ((1 - q) * t) = 0 :=
      (mul_eq_zero.mp h0).resolve_left htp_ne
    linarith [(div_eq_zero_iff.mp hdiv0).resolve_right hden_ne]
  have hΦ_orb : ∀ {t : ℝ}, t ∈ Set.Ioc 0 T → ∀ n : ℕ, Φ (t * q ^ n) = Φ t := by
    intro t ht n
    induction n with
    | zero => simp
    | succ n ih =>
      have htn : t * q ^ n ∈ Set.Ioc 0 T :=
        ⟨mul_pos ht.1 (pow_pos hq0 n),
          (mul_le_of_le_one_right ht.1.le (pow_le_one₀ hq0.le hq1.le)).trans ht.2⟩
      rw [pow_succ', ← mul_assoc, mul_comm t q, mul_assoc q t, hΦ_step htn, ih]
  have hΦ_zero : ∀ t ∈ Set.Icc 0 T, Φ t = 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | htpos
    · exact hΦ0
    · have ht_ioc : t ∈ Set.Ioc 0 T := ⟨htpos, ht.2⟩
      have htend_arg : Tendsto (fun n : ℕ ↦ t * q ^ n) atTop (nhdsWithin 0 (Set.Icc 0 T)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦
          ⟨mul_nonneg htpos.le (pow_nonneg hq0.le n),
            (mul_le_of_le_one_right htpos.le (pow_le_one₀ hq0.le hq1.le)).trans ht.2⟩⟩
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
      have hlim1 : Tendsto (fun n : ℕ ↦ Φ (t * q ^ n)) atTop (nhds (Φ 0)) :=
        (hΦ_cont 0 (Set.left_mem_Icc.mpr hT.le)).tendsto.comp htend_arg
      have hlim2 : Tendsto (fun n : ℕ ↦ Φ (t * q ^ n)) atTop (nhds (Φ t)) :=
        tendsto_const_nhds.congr fun n ↦ (hΦ_orb ht_ioc n).symm
      rw [hΦ0] at hlim1
      exact tendsto_nhds_unique hlim2 hlim1
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hT.le⟩ hh_cont.abs
  have hg_bdd : ∀ {R : ℝ}, 0 ≤ R → R ≤ T ^ p →
      ∀ s ∈ Set.Icc 0 R, |h (s ^ (1 / p))| ≤ |h t₀| := by
    intro R _ hRT s hs
    have hsp : s ^ (1 / p) ≤ T :=
      (Real.rpow_le_rpow hs.1 (hs.2.trans hRT) (one_div_nonneg.mpr hp.le)).trans_eq
        (rpow_rpow_inv_eq'' hp hT.le)
    exact ht₀ ⟨Real.rpow_nonneg hs.1 _, hsp⟩
  have hq1_zero : ∀ y ∈ Set.Ioc 0 T,
      qFracInt (q ^ p) 1 (fun s ↦ h (s ^ (1 / p))) (y ^ p) = 0 := by
    intro y hy
    have hyp_pos : 0 < y ^ p := Real.rpow_pos_of_pos hy.1 p
    have hyp_le : y ^ p ≤ T ^ p := Real.rpow_le_rpow hy.1.le hy.2 hp.le
    have hcomp :
        pqFracInt 0 p q α Φ y =
          (qNumberReal q p) ^ (-1 : ℝ) *
            qFracInt (q ^ p) 1 (fun s ↦ h (s ^ (1 / p))) (y ^ p) := by
      have hinner : ∀ s ∈ Set.Icc 0 (y ^ p),
          Φ (s ^ (1 / p)) =
            (qNumberReal q p) ^ (-(1 - α)) *
              qFracInt (q ^ p) (1 - α) (fun u ↦ h (u ^ (1 / p))) s := by
        intro s hs
        rcases hs.1.eq_or_lt with rfl | hspos
        · dsimp only [Φ]
          rw [Real.zero_rpow (one_div_ne_zero hp.ne'), pqFracInt_zero_at_zero p q h1α.ne',
            qFracInt_zero h1α.ne', mul_zero]
        · dsimp only [Φ]
          rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp h1α h (Real.rpow_pos_of_pos hspos _),
            rpow_inv_rpow_eq'' hp hs.1]
      rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp hα0 Φ hy.1,
        qFracInt_congr hqp0.le hqp1.le α hyp_pos.le hinner, qFracInt_const_mul,
        qFracInt_qFracInt hqp0 hqp1 hα0 h1α hyp_pos.le ⟨|h t₀|, hg_bdd hyp_pos.le hyp_le⟩,
        add_sub_cancel, ← mul_assoc, ← Real.rpow_add hpq_pos,
        show -α + -(1 - α) = (-1 : ℝ) by ring]
    have hzero_int : pqFracInt 0 p q α Φ y = 0 := by
      rw [pqFracInt_zero_congr_Ioc hq0 hq1 hp hα0 hy.1.le
        (g₂ := fun _ ↦ 0) (fun w hw ↦ hΦ_zero w ⟨hw.1.le, hw.2.trans hy.2⟩),
        pqFracInt_zero_eq_tsum hq0 hq1 hp hα0 _ hy.1]
      simp
    rw [hzero_int] at hcomp
    exact (mul_eq_zero.mp hcomp.symm).resolve_left (Real.rpow_pos_of_pos hpq_pos _).ne'
  intro t ht
  rcases ht.1.eq_or_lt with rfl | htpos
  · exact hh0
  · have ht_ioc : t ∈ Set.Ioc 0 T := ⟨htpos, ht.2⟩
    have hqt_ioc : q * t ∈ Set.Ioc 0 T :=
      ⟨mul_pos hq0 htpos, (mul_le_of_le_one_left htpos.le hq1.le).trans ht.2⟩
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos htpos p
    have htp_le : t ^ p ≤ T ^ p := Real.rpow_le_rpow htpos.le ht.2 hp.le
    have hqd0 : qDeriv (q ^ p) (qFracInt (q ^ p) 1 (fun s ↦ h (s ^ (1 / p)))) (t ^ p) = 0 := by
      rw [qDeriv_of_ne_zero htp_pos.ne', ← Real.mul_rpow hq0.le htpos.le,
        hq1_zero t ht_ioc, hq1_zero (q * t) hqt_ioc, sub_self, zero_div]
    rw [qDeriv_qFracInt hqp0 hqp1 one_pos htp_pos ⟨|h t₀|, hg_bdd htp_pos.le htp_le⟩] at hqd0
    simp only [sub_self, Real.rpow_zero, one_mul] at hqd0
    rw [tsum_eq_single 0] at hqd0
    · simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one, one_mul,
        rpow_rpow_inv_eq'' hp htpos.le] at hqd0
      exact hqd0
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [TauCeti.qPochhammer_one_left_succ]

private lemma exists_grid_orbit_bound_of_tail_zero {q x : ℝ} (φ : ℝ → ℝ) (N : ℕ)
    (hzero : ∀ m : ℕ, N ≤ m → φ (x * q ^ m) = 0) :
    ∃ M₁, ∀ m : ℕ, |φ (x * q ^ m)| ≤ M₁ := by
  refine ⟨∑ k ∈ Finset.range N, |φ (x * q ^ k)|, fun m ↦ ?_⟩
  by_cases hlt : m < N
  · exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (φ (x * q ^ k))) (Finset.mem_range.mpr hlt)
  · rw [hzero m (Nat.not_lt.mp hlt), abs_zero]
    exact Finset.sum_nonneg fun k _ ↦ abs_nonneg (φ (x * q ^ k))

private lemma pqSubPow_grid_eq_zero_of_le {p q ν b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hb : 0 < b) {k m : ℕ} (hkm : k ≤ m) :
    pqSubPow p q (b * q ^ m) (b * q ^ k) ν = 0 := by
  set Q : ℝ := q ^ p
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 p
  have hQ1 : Q < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hQ_norm : ‖Q‖ < 1 := by rw [Real.norm_of_nonneg hQ0.le]; exact hQ1
  have hbm_pos : 0 < (b * q ^ m) ^ p := Real.rpow_pos_of_pos (mul_pos hb (pow_pos hq0 m)) p
  have hratio : (b * q ^ k) ^ p / (b * q ^ m) ^ p = (Q ^ (m - k))⁻¹ := by
    rw [Real.mul_rpow hb.le (pow_nonneg hq0.le k), Real.mul_rpow hb.le (pow_nonneg hq0.le m),
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hb p).ne', ← Real.rpow_natCast q k,
      ← Real.rpow_natCast q m, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le,
      ← Real.rpow_sub hq0]
    dsimp only [Q]
    rw [show (k : ℝ) * p - (m : ℝ) * p = -(p * ((m - k : ℕ) : ℝ)) by rw [Nat.cast_sub hkm]; ring,
      Real.rpow_neg hq0.le, Real.rpow_mul hq0.le, Real.rpow_natCast]
  rw [pqSubPow_def, qSubPow_def]
  simp only [hbm_pos.not_ge, ↓reduceIte]
  change ((b * q ^ m) ^ p) ^ ν *
      (TauCeti.qPochhammerInf ((b * q ^ k) ^ p / (b * q ^ m) ^ p) Q /
        TauCeti.qPochhammerInf (Q ^ ν * ((b * q ^ k) ^ p / (b * q ^ m) ^ p)) Q) = 0
  rw [hratio, TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ_norm ((Q ^ (m - k))⁻¹) (m - k + 1),
    qPochhammer_inv_pow_eq_zero_of_lt hQ0.ne' (Nat.lt_succ_self (m - k)), zero_mul, zero_div,
    mul_zero]

private lemma pqFracInt_grid_eq_zero_of_le {p q ν b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hν : 0 < ν) (hb : 0 < b) {g : ℝ → ℝ} {N k : ℕ} (hNk : N ≤ k)
    (hg : ∃ M, ∀ n : ℕ, |g (b * q ^ n)| ≤ M) :
    pqFracInt (b * q ^ N) p q ν g (b * q ^ k) = 0 := by
  rcases hNk.eq_or_lt with rfl | hklt
  · exact pqFracInt_self p q hν.ne' _ _
  · obtain ⟨M, hM⟩ := hg
    have hk_eq : b * q ^ k = (b * q ^ N) * q ^ (k - N) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hNk]
    have hsumm_k := summable_pqFracInt_zero_series hq0 hq1 hp hν
      (mul_pos hb (pow_pos hq0 k))
      ⟨M, fun n ↦ by rw [mul_assoc, ← pow_add]; exact hM (k + n)⟩
    have hsumm_N : Summable fun n : ℕ ↦
        q ^ n * (((b * q ^ N) * q ^ n) ^ (p - 1) * g ((b * q ^ N) * q ^ n) *
          pqSubPow p q (b * q ^ k) ((b * q ^ N) * q ^ n * q) (ν - 1)) := by
      rw [← summable_nat_add_iff (k - N)]
      refine (hsumm_k.mul_left (q ^ (k - N))).congr fun n ↦ ?_
      have harg : (b * q ^ N) * q ^ (n + (k - N)) = (b * q ^ k) * q ^ n := by
        rw [hk_eq, mul_assoc (b * q ^ N), ← pow_add]
        congr 2
        omega
      rw [harg, pow_add]
      ring
    rw [pqFracInt_of_ne_zero _ p q hν.ne', jacksonIntegralOn_def,
      jacksonIntegral_def, jacksonIntegral_def, ← hsumm_N.sum_add_tsum_nat_add (k - N)]
    have hhead0 :
        (∑ n ∈ Finset.range (k - N),
          q ^ n * (((b * q ^ N) * q ^ n) ^ (p - 1) * g ((b * q ^ N) * q ^ n) *
            pqSubPow p q (b * q ^ k) ((b * q ^ N) * q ^ n * q) (ν - 1))) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnj : n < k - N := Finset.mem_range.mp hn
      have hsub0 : pqSubPow p q (b * q ^ k) ((b * q ^ N) * q ^ n * q) (ν - 1) = 0 := by
        rw [show (b * q ^ N) * q ^ n * q = b * q ^ (N + n + 1) by
          rw [mul_assoc b (q ^ N) (q ^ n), ← pow_add, mul_assoc b, ← pow_succ]]
        exact pqSubPow_grid_eq_zero_of_le hq0 hq1 hp hb (by omega)
      rw [hsub0, mul_zero, mul_zero]
    have htail :
        (1 - q) * (b * q ^ N) *
            ∑' n : ℕ, q ^ (n + (k - N)) * (((b * q ^ N) * q ^ (n + (k - N))) ^ (p - 1) *
              g ((b * q ^ N) * q ^ (n + (k - N))) *
              pqSubPow p q (b * q ^ k) ((b * q ^ N) * q ^ (n + (k - N)) * q) (ν - 1)) =
          (1 - q) * (b * q ^ k) *
            ∑' n : ℕ, q ^ n * (((b * q ^ k) * q ^ n) ^ (p - 1) * g ((b * q ^ k) * q ^ n) *
              pqSubPow p q (b * q ^ k) ((b * q ^ k) * q ^ n * q) (ν - 1)) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have harg : (b * q ^ N) * q ^ (n + (k - N)) = (b * q ^ k) * q ^ n := by
        rw [hk_eq, mul_assoc (b * q ^ N), ← pow_add, add_comm n (k - N)]
      rw [harg, pow_add, hk_eq]; ring
    rw [hhead0, zero_add, htail, sub_self, mul_zero]

private lemma pqFracInt_grid_congr_range {p q α b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hb : 0 < b) {g₁ g₂ : ℝ → ℝ} {m N : ℕ} (hmN : m ≤ N)
    (hg₁ : ∃ M, ∀ n : ℕ, |g₁ (b * q ^ n)| ≤ M) (hg₂ : ∃ M, ∀ n : ℕ, |g₂ (b * q ^ n)| ≤ M)
    (hfg : ∀ k ∈ Finset.range N, g₁ (b * q ^ k) = g₂ (b * q ^ k)) :
    pqFracInt (b * q ^ N) p q α g₁ (b * q ^ m) = pqFracInt (b * q ^ N) p q α g₂ (b * q ^ m) := by
  rcases hmN.eq_or_lt with rfl | hlt
  · simp [pqFracInt_self p q hα.ne']
  · obtain ⟨M₁, hM₁⟩ := hg₁
    obtain ⟨M₂, hM₂⟩ := hg₂
    have hxm : 0 < b * q ^ m := mul_pos hb (pow_pos hq0 m)
    have ha_eq : b * q ^ N = (b * q ^ m) * q ^ (N - m) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    have horb₁ : ∃ M₀, ∀ n : ℕ, |g₁ ((b * q ^ m) * q ^ n)| ≤ M₀ := ⟨M₁, fun n ↦ by
      rw [mul_assoc, ← pow_add]; exact hM₁ (m + n)⟩
    have horb₂ : ∃ M₀, ∀ n : ℕ, |g₂ ((b * q ^ m) * q ^ n)| ≤ M₀ := ⟨M₂, fun n ↦ by
      rw [mul_assoc, ← pow_add]; exact hM₂ (m + n)⟩
    rw [ha_eq, pqFracInt_grid_eq_sum hq0 hq1 hp hα hxm (N - m) horb₁,
      pqFracInt_grid_eq_sum hq0 hq1 hp hα hxm (N - m) horb₂]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hmr : m + r < N := by have := Finset.mem_range.mp hr; omega
    rw [mul_assoc b, ← pow_add, hfg (m + r) (Finset.mem_range.mpr hmr)]

private lemma caputoPQDeriv_grid_congr_le {p q α b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) {u₁ u₂ : ℝ → ℝ} {m N : ℕ}
    (hmN : m < N)
    (hu₁ : ∃ M, ∀ n : ℕ, |u₁ (b * q ^ n)| ≤ M) (hu₂ : ∃ M, ∀ n : ℕ, |u₂ (b * q ^ n)| ≤ M)
    (hu : ∀ k ≤ N, u₁ (b * q ^ k) = u₂ (b * q ^ k)) :
    caputoPQDeriv (b * q ^ N) p q α u₁ (b * q ^ m) =
      caputoPQDeriv (b * q ^ N) p q α u₂ (b * q ^ m) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hxm_ne : b * q ^ m ≠ 0 := (mul_pos hb (pow_pos hq0 m)).ne'
  obtain ⟨M₁, hM₁⟩ := hu₁
  obtain ⟨M₂, hM₂⟩ := hu₂
  have hd₁ : ∃ M, ∀ n : ℕ, |u₁ (b * q ^ n) - u₁ (b * q ^ N)| ≤ M :=
    ⟨M₁ + |u₁ (b * q ^ N)|, fun n ↦ (abs_sub _ _).trans (add_le_add_left (hM₁ n) _)⟩
  have hd₂ : ∃ M, ∀ n : ℕ, |u₂ (b * q ^ n) - u₂ (b * q ^ N)| ≤ M :=
    ⟨M₂ + |u₂ (b * q ^ N)|, fun n ↦ (abs_sub _ _).trans (add_le_add_left (hM₂ n) _)⟩
  have hfg : ∀ k ∈ Finset.range N,
      u₁ (b * q ^ k) - u₁ (b * q ^ N) = u₂ (b * q ^ k) - u₂ (b * q ^ N) := fun k hk ↦ by
    rw [hu k (Finset.mem_range.mp hk).le, hu N le_rfl]
  rw [caputoPQDeriv_def, caputoPQDeriv_def,
    pqRLDeriv_of_lt_one (b * q ^ N) p q hα0 hα1, pqRLDeriv_of_lt_one (b * q ^ N) p q hα0 hα1,
    qDeriv_of_ne_zero hxm_ne, qDeriv_of_ne_zero hxm_ne,
    show q * (b * q ^ m) = b * q ^ (m + 1) by rw [pow_succ]; ring,
    pqFracInt_grid_congr_range (g₁ := fun w ↦ u₁ w - u₁ (b * q ^ N))
      (g₂ := fun w ↦ u₂ w - u₂ (b * q ^ N)) hq0 hq1 hp h1α hb hmN.le hd₁ hd₂ hfg,
    pqFracInt_grid_congr_range (g₁ := fun w ↦ u₁ w - u₁ (b * q ^ N))
      (g₂ := fun w ↦ u₂ w - u₂ (b * q ^ N)) hq0 hq1 hp h1α hb (by omega : m + 1 ≤ N) hd₁ hd₂ hfg]

private lemma pqFracInt_grid_sub_of_orbit_bound {p q α b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα : 0 < α) (hb : 0 < b) {g₁ g₂ : ℝ → ℝ} {m N : ℕ} (hmN : m ≤ N)
    (hg₁ : ∃ M, ∀ n : ℕ, |g₁ (b * q ^ n)| ≤ M) (hg₂ : ∃ M, ∀ n : ℕ, |g₂ (b * q ^ n)| ≤ M) :
    pqFracInt (b * q ^ N) p q α (fun w ↦ g₁ w - g₂ w) (b * q ^ m) =
      pqFracInt (b * q ^ N) p q α g₁ (b * q ^ m) -
        pqFracInt (b * q ^ N) p q α g₂ (b * q ^ m) := by
  obtain ⟨M₁, hM₁⟩ := hg₁
  obtain ⟨M₂, hM₂⟩ := hg₂
  have horb_a : ∀ {g : ℝ → ℝ} {M : ℝ}, (∀ n : ℕ, |g (b * q ^ n)| ≤ M) →
      Summable fun n : ℕ ↦
        q ^ n * (((b * q ^ N) * q ^ n) ^ (p - 1) * g ((b * q ^ N) * q ^ n) *
          pqSubPow p q (b * q ^ m) ((b * q ^ N) * q ^ n * q) (α - 1)) := by
    intro g M hM
    have hxm : 0 < b * q ^ m := mul_pos hb (pow_pos hq0 m)
    have ha_eq : b * q ^ N = (b * q ^ m) * q ^ (N - m) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmN]
    have hs := summable_pqFracInt_zero_series hq0 hq1 hp hα hxm ⟨M, fun n ↦ by
      rw [mul_assoc, ← pow_add]; exact hM (m + n)⟩
    rw [← summable_nat_add_iff (N - m)] at hs
    refine (hs.mul_left ((q ^ (N - m))⁻¹)).congr fun n ↦ ?_
    have hidx : (b * q ^ m) * q ^ (n + (N - m)) = (b * q ^ N) * q ^ n := by
      calc
        (b * q ^ m) * q ^ (n + (N - m))
            = (b * q ^ m) * (q ^ (N - m) * q ^ n) := by
              rw [← pow_add]
              congr 2
              omega
        _ = ((b * q ^ m) * q ^ (N - m)) * q ^ n := by ring
        _ = (b * q ^ N) * q ^ n := by rw [← ha_eq]
    rw [hidx, pow_add]
    have hcancel : ∀ z : ℝ, (q ^ (N - m))⁻¹ * (q ^ n * q ^ (N - m) * z) = q ^ n * z := fun z ↦ by
      calc
        (q ^ (N - m))⁻¹ * (q ^ n * q ^ (N - m) * z)
            = ((q ^ (N - m))⁻¹ * q ^ (N - m)) * (q ^ n * z) := by ring
        _ = q ^ n * z := by rw [inv_mul_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
    exact hcancel _
  have horb_x : ∀ {g : ℝ → ℝ} {M : ℝ}, (∀ n : ℕ, |g (b * q ^ n)| ≤ M) →
      Summable fun n : ℕ ↦
        q ^ n * (((b * q ^ m) * q ^ n) ^ (p - 1) * g ((b * q ^ m) * q ^ n) *
          pqSubPow p q (b * q ^ m) ((b * q ^ m) * q ^ n * q) (α - 1)) := fun {g M} hM ↦
    summable_pqFracInt_zero_series hq0 hq1 hp hα (mul_pos hb (pow_pos hq0 m)) ⟨M, fun n ↦ by
      rw [mul_assoc, ← pow_add]; exact hM (m + n)⟩
  exact pqFracInt_sub (b * q ^ N) p q α (b * q ^ m)
    (horb_a hM₁) (horb_a hM₂) (horb_x hM₁) (horb_x hM₂)

end Helpers

/-! ### Lemma 6 (Eqs. 22–24): Equivalence of Cauchy problem and Volterra $q$-integral equation -/

section IntegralEquivalence

/-- Equivalence between the $(p, q)$-Caputo Cauchy problem at $a = 0$ and the Volterra
$(p, q)$-fractional integral equation on $[0, T]$ (Section 3, Lemma 6, Eqs. 22–24 at $a = 0$). -/
theorem cauchyProblem_zero_iff_integralEq {p q α T ζ : ℝ} {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hfu_cont : ContinuousOn (fun w ↦ f w (u w)) (Set.Icc 0 T)) :
    (u 0 = ζ ∧ ∀ t ∈ Set.Ioc 0 T, caputoPQDeriv 0 p q α u t = f t (u t)) ↔
      (∀ t ∈ Set.Icc 0 T, u t = ζ + pqFracInt 0 p q α (fun w ↦ f w (u w)) t) := by
  have hback :
      (∀ t ∈ Set.Icc 0 T, u t = ζ + pqFracInt 0 p q α (fun w ↦ f w (u w)) t) →
        (u 0 = ζ ∧ ∀ t ∈ Set.Ioc 0 T, caputoPQDeriv 0 p q α u t = f t (u t)) := by
    intro hint
    refine ⟨?_, ?_⟩
    · have h0 := hint 0 (Set.left_mem_Icc.mpr hT.le)
      rw [pqFracInt_zero_at_zero p q hα0.ne', add_zero] at h0
      exact h0
    · intro t ht
      let v : ℝ → ℝ := fun w ↦ ζ + pqFracInt 0 p q α (fun y ↦ f y (u y)) w
      have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
        continuousOn_const.add (continuousOn_pqFracInt_zero hq0 hq1 hp hα0 hT hfu_cont)
      have hv_deriv : caputoPQDeriv 0 p q α v t = f t (u t) := by
        dsimp only [v]
        rw [caputoPQDeriv_zero_add_const,
          caputoPQDeriv_pqFracInt_zero_of_continuousOn hq0 hq1 hp hα0 hα1 ht.1
            (hfu_cont.mono (Set.Icc_subset_Icc_right ht.2))]
      have hdiff_zero : ∀ w ∈ Set.Icc 0 T, u w - v w = 0 := fun w hw ↦
        sub_eq_zero.mpr (hint w hw)
      have hdiff_deriv : caputoPQDeriv 0 p q α (fun w ↦ u w - v w) t = 0 := by
        have hcongr :
            caputoPQDeriv 0 p q α (fun w ↦ u w - v w) t =
              caputoPQDeriv 0 p q α (fun _ ↦ (0 : ℝ)) t := by
          rw [caputoPQDeriv_def, caputoPQDeriv_def,
            pqRLDeriv_of_lt_one 0 p q hα0 hα1, pqRLDeriv_of_lt_one 0 p q hα0 hα1,
            qDeriv_of_ne_zero ht.1.ne', qDeriv_of_ne_zero ht.1.ne']
          have h1α : 0 < 1 - α := sub_pos.mpr hα1
          have ht_ioc : ∀ y ∈ Set.Icc 0 T,
              pqFracInt 0 p q (1 - α) (fun w ↦ (u w - v w) - (u 0 - v 0)) y =
                pqFracInt 0 p q (1 - α) (fun w ↦ (0 : ℝ) - 0) y := fun y hy ↦
            pqFracInt_zero_congr_Ioc hq0 hq1 hp h1α hy.1 fun w hw ↦ by
              rw [hdiff_zero w ⟨hw.1.le, hw.2.trans hy.2⟩,
                hdiff_zero 0 (Set.left_mem_Icc.mpr hT.le)]
          have hqt_icc : q * t ∈ Set.Icc 0 T :=
            ⟨mul_nonneg hq0.le ht.1.le, (mul_le_of_le_one_left ht.1.le hq1.le).trans ht.2⟩
          rw [ht_ioc t ⟨ht.1.le, ht.2⟩, ht_ioc (q * t) hqt_icc]
        rw [hcongr, caputoPQDeriv_const 0 p q hα0 hα1 0 t]
      have hsub := caputoPQDeriv_zero_sub_of_continuousOn hq0 hq1 hp hα0 hα1 hu_cont hv_cont ht
      linarith
  refine ⟨?_, hback⟩
  rintro ⟨hu0, hde⟩
  let v : ℝ → ℝ := fun w ↦ ζ + pqFracInt 0 p q α (fun y ↦ f y (u y)) w
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    continuousOn_const.add (continuousOn_pqFracInt_zero hq0 hq1 hp hα0 hT hfu_cont)
  have hv0 : v 0 = ζ := by
    dsimp only [v]; rw [pqFracInt_zero_at_zero p q hα0.ne', add_zero]
  have hv_de : ∀ t ∈ Set.Ioc 0 T, caputoPQDeriv 0 p q α v t = f t (u t) := by
    intro t ht
    dsimp only [v]
    rw [caputoPQDeriv_zero_add_const,
      caputoPQDeriv_pqFracInt_zero_of_continuousOn hq0 hq1 hp hα0 hα1 ht.1
        (hfu_cont.mono (Set.Icc_subset_Icc_right ht.2))]
  have hdiff_zero := caputoPQDeriv_zero_eq_zero_iff hq0 hq1 hp hα0 hα1 hT
    (hu_cont.sub hv_cont) (by simp [hu0, hv0]) fun t ht ↦ by
      change caputoPQDeriv 0 p q α (fun w ↦ u w - v w) t = 0
      rw [caputoPQDeriv_zero_sub_of_continuousOn hq0 hq1 hp hα0 hα1 hu_cont hv_cont ht,
        hde t ht, hv_de t ht, sub_self]
  intro t ht
  exact sub_eq_zero.mp (hdiff_zero t ht)

/-- Equivalence between the $(p, q)$-Caputo Cauchy problem on the $q$-geometric grid
$a = b q^N$ and the Volterra $(p, q)$-fractional integral equation on $\{b q^m : m \le N\}$
(Section 3, Lemma 6, Eqs. 22–24 on $a = b q^N$). -/
theorem cauchyProblem_grid_iff_integralEq {p q α b ζ : ℝ} {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (N : ℕ)
    (hu_orb : ∃ M, ∀ n : ℕ, |pqDiffOp p q u (b * q ^ n)| ≤ M)
    (hfu_orb : ∃ M, ∀ n : ℕ, |f (b * q ^ n) (u (b * q ^ n))| ≤ M) :
    (u (b * q ^ N) = ζ ∧
        ∀ m ∈ Finset.range N,
          caputoPQDeriv (b * q ^ N) p q α u (b * q ^ m) = f (b * q ^ m) (u (b * q ^ m))) ↔
      (∀ m ≤ N,
        u (b * q ^ m) = ζ + pqFracInt (b * q ^ N) p q α (fun w ↦ f w (u w)) (b * q ^ m)) := by
  obtain ⟨Mu, hMu⟩ := hu_orb
  obtain ⟨Mfu, hMfu⟩ := hfu_orb
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hu_val_orb : ∃ M₀, ∀ n : ℕ, |u (b * q ^ n)| ≤ M₀ := by
    have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
    have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
    have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
    have h1qp : 0 < 1 - q ^ p := sub_pos.mpr hqp1
    have hMu0 : 0 ≤ Mu := (abs_nonneg _).trans (hMu 0)
    let C : ℝ := ((1 - q ^ p) / qNumberReal q p) * b ^ p * Mu
    have hC : 0 ≤ C := by positivity
    refine ⟨|u b| + C / (1 - q ^ p), fun n ↦ ?_⟩
    have h1q_eq : 1 - q = (1 - q ^ p) / qNumberReal q p :=
      eq_div_of_mul_eq hpq_pos.ne'
        (by rw [mul_comm, qNumberReal_def, div_mul_cancel₀ _ (sub_pos.mpr hq1).ne'])
    have hterm_le : ∀ j : ℕ,
        |(1 - q) * b * (q ^ j * qDeriv q u (b * q ^ j))| ≤ C * (q ^ p) ^ j := by
      intro j
      have hbj : 0 < b * q ^ j := mul_pos hb (pow_pos hq0 j)
      have hcoeff_nn : 0 ≤ ((1 - q ^ p) / qNumberReal q p) * b ^ p * (q ^ p) ^ j := by positivity
      have hpow_j : (b * q ^ j) ^ p = b ^ p * (q ^ p) ^ j := by
        rw [Real.mul_rpow hb.le (pow_nonneg hq0.le j), ← Real.rpow_natCast q j,
          ← Real.rpow_mul hq0.le, mul_comm (j : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
      have h1 : (b * q ^ j) ^ (p - 1) * (b * q ^ j) = (b * q ^ j) ^ p := by
        rw [← Real.rpow_add_one hbj.ne' (p - 1), sub_add_cancel]
      have h2 : (b * q ^ j) ^ (p - 1) * (b * q ^ j) ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hbj, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
      rw [show (1 - q) * b * (q ^ j * qDeriv q u (b * q ^ j)) =
            ((1 - q ^ p) / qNumberReal q p) * b ^ p * (q ^ p) ^ j *
              pqDiffOp p q u (b * q ^ j) by
          rw [pqDiffOp_def,
            show (1 - q) * b * (q ^ j * qDeriv q u (b * q ^ j)) =
              (1 - q) * ((b * q ^ j) * ((b * q ^ j) ^ (p - 1) * (b * q ^ j) ^ (1 - p))) *
                qDeriv q u (b * q ^ j) by rw [h2, mul_one]; ring,
            show (1 - q) * ((b * q ^ j) * ((b * q ^ j) ^ (p - 1) * (b * q ^ j) ^ (1 - p))) *
                qDeriv q u (b * q ^ j) =
              (1 - q) * ((b * q ^ j) ^ (p - 1) * (b * q ^ j)) *
                ((b * q ^ j) ^ (1 - p) * qDeriv q u (b * q ^ j)) by ring,
            h1, hpow_j, h1q_eq]; ring,
        abs_mul, abs_of_nonneg hcoeff_nn]
      dsimp only [C]
      exact (mul_le_mul_of_nonneg_left (hMu j) hcoeff_nn).trans_eq (by ring)
    have hsum_le : |u b - u (b * q ^ n)| ≤ C / (1 - q ^ p) := by
      rw [← sum_range_qDeriv_eq q u b n, Finset.mul_sum]
      calc
        |∑ j ∈ Finset.range n, (1 - q) * b * (q ^ j * qDeriv q u (b * q ^ j))|
            ≤ ∑ j ∈ Finset.range n, C * (q ^ p) ^ j :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_le j)
        _ = C * ∑ j ∈ Finset.range n, (q ^ p) ^ j := by rw [← Finset.mul_sum]
        _ ≤ C * (1 - q ^ p)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (((summable_geometric_of_lt_one hqp0.le hqp1).sum_le_tsum (Finset.range n)
                  fun _ _ ↦ pow_nonneg hqp0.le _).trans_eq
                  (tsum_geometric_of_lt_one hqp0.le hqp1)) hC
        _ = C / (1 - q ^ p) := (div_eq_mul_inv C (1 - q ^ p)).symm
    have htri : |u (b * q ^ n)| ≤ |u b| + |u b - u (b * q ^ n)| := by
      simpa only [sub_sub_cancel, Real.norm_eq_abs] using norm_sub_le (u b) (u b - u (b * q ^ n))
    linarith
  obtain ⟨M₀, hM₀⟩ := hu_val_orb
  constructor
  · rintro ⟨hua, hde⟩ m hmN
    rcases hmN.eq_or_lt with rfl | hlt
    · rw [hua, pqFracInt_self p q hα0.ne', add_zero]
    · have hbm : 0 < b * q ^ m := mul_pos hb (pow_pos hq0 m)
      have ha_eq : b * q ^ N = (b * q ^ m) * q ^ (N - m) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
      have hcap_orb : ∃ M₁, ∀ n : ℕ, |caputoPQDeriv (b * q ^ N) p q α u (b * q ^ n)| ≤ M₁ :=
        exists_grid_orbit_bound_of_tail_zero (caputoPQDeriv (b * q ^ N) p q α u) N fun k hk ↦ by
          have hdiff_orb : ∃ M₁, ∀ n : ℕ, |u (b * q ^ n) - u (b * q ^ N)| ≤ M₁ :=
            ⟨M₀ + |u (b * q ^ N)|, fun n ↦ (abs_sub _ _).trans (add_le_add_left (hM₀ n) _)⟩
          rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one (b * q ^ N) p q hα0 hα1,
            qDeriv_of_ne_zero (mul_pos hb (pow_pos hq0 k)).ne',
            show q * (b * q ^ k) = b * q ^ (k + 1) by rw [pow_succ]; ring,
            pqFracInt_grid_eq_zero_of_le hq0 hq1 hp h1α hb hk hdiff_orb,
            pqFracInt_grid_eq_zero_of_le hq0 hq1 hp h1α hb (by omega : N ≤ k + 1) hdiff_orb,
            sub_self, zero_div, mul_zero]
      have hftc := pqFracInt_caputoPQDeriv_grid hq0 hq1 hp hα0 hα1 hbm (N - m)
        ⟨Mu, fun n ↦ by rw [mul_assoc, ← pow_add]; exact hMu (m + n)⟩
      rw [← ha_eq, hua] at hftc
      have hcongr := pqFracInt_grid_congr_range (g₁ := caputoPQDeriv (b * q ^ N) p q α u)
        (g₂ := fun w ↦ f w (u w)) hq0 hq1 hp hα0 hb hmN hcap_orb ⟨Mfu, hMfu⟩
        fun k hk ↦ hde k hk
      linarith
  · intro hint
    refine ⟨?_, ?_⟩
    · have hN := hint N le_rfl
      rw [pqFracInt_self p q hα0.ne', add_zero] at hN
      exact hN
    · intro m hm
      have hmN : m < N := Finset.mem_range.mp hm
      let v : ℝ → ℝ := fun w ↦ ζ + pqFracInt (b * q ^ N) p q α (fun y ↦ f y (u y)) w
      have hv_orb : ∃ M₁, ∀ n : ℕ, |v (b * q ^ n)| ≤ M₁ := by
        obtain ⟨M_int, hM_int⟩ := exists_grid_orbit_bound_of_tail_zero
          (pqFracInt (b * q ^ N) p q α (fun y ↦ f y (u y))) N fun k hk ↦
            pqFracInt_grid_eq_zero_of_le hq0 hq1 hp hα0 hb hk ⟨Mfu, hMfu⟩
        refine ⟨|ζ| + M_int, fun n ↦ ?_⟩
        linarith [abs_add_le ζ (pqFracInt (b * q ^ N) p q α (fun y ↦ f y (u y)) (b * q ^ n)),
          hM_int n]
      have hbm : 0 < b * q ^ m := mul_pos hb (pow_pos hq0 m)
      have ha_eq : b * q ^ N = (b * q ^ m) * q ^ (N - m) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmN.le]
      rw [caputoPQDeriv_grid_congr_le hq0 hq1 hp hα0 hα1 hb hmN ⟨M₀, hM₀⟩ hv_orb hint]
      dsimp only [v]
      have hsub_fn :
          (fun w ↦ (ζ + pqFracInt (b * q ^ N) p q α (fun y ↦ f y (u y)) w) -
            (ζ + pqFracInt (b * q ^ N) p q α (fun y ↦ f y (u y)) (b * q ^ N))) =
            fun w ↦ pqFracInt (b * q ^ N) p q α (fun y ↦ f y (u y)) w -
              pqFracInt (b * q ^ N) p q α (fun y ↦ f y (u y)) (b * q ^ N) := by
        ext w; ring
      rw [caputoPQDeriv_def, hsub_fn, ← caputoPQDeriv_def, ha_eq,
        caputoPQDeriv_pqFracInt_grid hq0 hq1 hp hα0 hα1 hbm (by omega : 1 ≤ N - m)
          ⟨Mfu, fun n ↦ by rw [mul_assoc, ← pow_add]; exact hMfu (m + n)⟩]

end IntegralEquivalence

/-! ### Picard successive approximations (Eq. 25) -/

section PicardApprox

/-- 1-indexed Picard successive approximations $\varphi_n(t)$ for the $(p, q)$-Caputo Cauchy
problem $({}^c D_{a^+, p, q}^\alpha u)(t) = f(t, u(t))$, $u(a) = \zeta$:
$\varphi_0(t) = \varphi_1(t) = \zeta$ and
$\varphi_{n+1}(t) = \zeta + J_{a^+, p, q}^\alpha f(\cdot, \varphi_n)(t)$ for $n \ge 1$
(Section 3, Eq. 25). -/
@[expose] noncomputable def picardApprox (a p q α ζ : ℝ) (f : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => ζ
  | 1, _ => ζ
  | n + 2, t => ζ + pqFracInt a p q α (fun w ↦ f w (picardApprox a p q α ζ f (n + 1) w)) t

/-- Value of `picardApprox` at index `0`: $\varphi_0(t) = \zeta$. -/
@[simp, grind =]
theorem picardApprox_zero (a p q α ζ : ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    picardApprox a p q α ζ f 0 t = ζ := rfl

/-- Initial iterate of `picardApprox` at index `1`: $\varphi_1(t) = \zeta$ (Eq. 25). -/
@[simp, grind =]
theorem picardApprox_one (a p q α ζ : ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    picardApprox a p q α ζ f 1 t = ζ := rfl

/-- Recurrence relation for `picardApprox` at $n \ge 1$:
$\varphi_{n+1}(t) = \zeta + J_{a^+, p, q}^\alpha f(\cdot, \varphi_n)(t)$ (Eq. 25). -/
theorem picardApprox_succ_of_pos (a p q α ζ : ℝ) (f : ℝ → ℝ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    picardApprox a p q α ζ f (n + 1) t =
      ζ + pqFracInt a p q α (fun w ↦ f w (picardApprox a p q α ζ f n w)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

end PicardApprox

/-! ### Existence and uniqueness via Picard successive approximations (Eqs. 25–26) -/

section ExistenceAndUniqueness

/-- Local bound $|f(w, y)| \le |f(a, \zeta)| + A r + 1$ from the Lipschitz condition
$|f(w, \tilde y) - f(w, y)| \le A |\tilde y - y|$ for $|y - \zeta| < r$ and
$|f(w, \zeta) - f(a, \zeta)| < 1$ (Section 3, proof of Theorem 7). -/
theorem exists_local_bound_of_continuousAt_lip {a r A ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hA : 0 ≤ A)
    (hf_lip : ∀ w y₁ y₂, |y₁ - ζ| < r → |y₂ - ζ| < r → |f w y₁ - f w y₂| ≤ A * |y₁ - y₂|)
    (hf_cont : ContinuousAt (fun w ↦ f w ζ) a) :
    ∃ γ > 0, ∀ w y, |w - a| < γ → |y - ζ| < r → |f w y| ≤ |f a ζ| + A * r + 1 := by
  obtain ⟨γ, hγ, hball⟩ := Metric.continuousAt_iff.mp hf_cont 1 zero_lt_one
  refine ⟨γ, hγ, fun w y hw hy ↦ ?_⟩
  have hr : 0 < r := (abs_nonneg _).trans_lt hy
  have hζ : |ζ - ζ| < r := by simpa using hr
  have h1 : |f w y - f w ζ| ≤ A * r :=
    (hf_lip w y ζ hy hζ).trans (mul_le_mul_of_nonneg_left hy.le hA)
  have h2 : |f w ζ - f a ζ| ≤ 1 := (hball hw).le
  have htri : |f w y| ≤ |f w y - f w ζ| + |f w ζ - f a ζ| + |f a ζ| := by
    calc
      |f w y| = |(f w y - f w ζ) + (f w ζ - f a ζ) + f a ζ| := by ring_nf
      _ ≤ |(f w y - f w ζ) + (f w ζ - f a ζ)| + |f a ζ| := abs_add_le _ _
      _ ≤ |f w y - f w ζ| + |f w ζ - f a ζ| + |f a ζ| := by
        linarith [abs_add_le (f w y - f w ζ) (f w ζ - f a ζ)]
  linarith

private lemma pqZeroConst_nonneg {p q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p)
    (hα : 0 < α) : 0 ≤ (qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1) := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hΓ_pos : 0 < qGammaReal (q ^ p) (α + 1) := qGammaReal_pos hqp0 hqp1 (by linarith)
  positivity

/-- Continuity and tube invariance of the Picard iterates at $a = 0$ on $[0, T]$:
for all $n \ge 1$ and $t \in [0, T]$, $\varphi_n$ is continuous on $[0, T]$ and
$|\varphi_n(t) - \zeta| \le K \frac{([p]_q)^{-\alpha}}{\Gamma_{q^p}(\alpha + 1)} t^{p\alpha}
< r$. -/
theorem picardApprox_zero_mem_ball {p q α r T K ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα : 0 < α)
    (hT : 0 < T) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Icc 0 T ×ˢ Metric.ball ζ r))
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y, |y - ζ| < r → |f t y| ≤ K)
    (h_tube : K * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α)) < r)
    {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (picardApprox 0 p q α ζ f n) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        |picardApprox 0 p q α ζ f n t - ζ| ≤
          K * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * t ^ (p * α)) := by
  let C₀ : ℝ := (qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)
  have hC₀ : 0 ≤ C₀ := pqZeroConst_nonneg hq0 hq1 hp hα
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
    simp only [picardApprox_one, sub_self, abs_zero]
    have htp : 0 ≤ t ^ (p * α) := Real.rpow_nonneg ht.1 _
    positivity
  | succ m ih =>
    obtain ⟨hcont_m, hbound_m⟩ := ih (Nat.le_add_left 1 m)
    have hball_m : ∀ w ∈ Set.Icc 0 T, picardApprox 0 p q α ζ f (m + 1) w ∈ Metric.ball ζ r := by
      intro w hw
      rw [Metric.mem_ball, Real.dist_eq]
      have hle : C₀ * w ^ (p * α) ≤ C₀ * T ^ (p * α) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.1 hw.2 (mul_nonneg hp.le hα.le)) hC₀
      exact (hbound_m w hw).trans_lt
        ((mul_le_mul_of_nonneg_left hle hK).trans_lt h_tube)
    have hcomp_cont :
        ContinuousOn (fun w ↦ f w (picardApprox 0 p q α ζ f (m + 1) w)) (Set.Icc 0 T) :=
      hf_cont.comp (continuousOn_id.prodMk hcont_m) fun w hw ↦ ⟨hw, hball_m w hw⟩
    refine ⟨?_, ?_⟩
    · have hfn_eq :
          picardApprox 0 p q α ζ f (m + 2) =
            fun t ↦ ζ + pqFracInt 0 p q α (fun w ↦ f w (picardApprox 0 p q α ζ f (m + 1) w)) t :=
        rfl
      rw [hfn_eq]
      exact continuousOn_const.add (continuousOn_pqFracInt_zero hq0 hq1 hp hα hT hcomp_cont)
    · intro t ht
      rw [picardApprox_succ_of_pos 0 p q α ζ f (Nat.le_add_left 1 m) t, add_sub_cancel_left]
      have hle := abs_pqFracInt_zero_le hq0 hq1 hp hα ht.1
        (f := fun w ↦ f w (picardApprox 0 p q α ζ f (m + 1) w)) (M := K) fun w hw ↦
          hf_bound w ⟨hw.1, hw.2.trans ht.2⟩ _ (by
            simpa only [Metric.mem_ball, Real.dist_eq] using
              hball_m w ⟨hw.1, hw.2.trans ht.2⟩)
      exact hle.trans_eq (by ring)

/-- Pointwise contraction bound (Eq. 26) at $a = 0$ on $[0, T]$: for all $n \ge 1$ and
$t \in [0, T]$, $|\varphi_{n+1}(t) - \varphi_n(t)| \le
\left(\frac{([p]_q)^{-\alpha}}{\Gamma_{q^p}(\alpha + 1)} t^{p\alpha}\right)^n A^{n-1} K$. -/
theorem picardApprox_zero_succ_sub_le {p q α r A T K ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα : 0 < α)
    (hA : 0 < A) (hT : 0 < T) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Icc 0 T ×ˢ Metric.ball ζ r))
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y, |y - ζ| < r → |f t y| ≤ K)
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ y₁ y₂,
      |y₁ - ζ| < r → |y₂ - ζ| < r → |f t y₁ - f t y₂| ≤ A * |y₁ - y₂|)
    (h_tube : K * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α)) < r)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |picardApprox 0 p q α ζ f (n + 1) t - picardApprox 0 p q α ζ f n t| ≤
      (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * t ^ (p * α)) ^ n *
        A ^ (n - 1) * K := by
  let C₀ : ℝ := (qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)
  have hC₀ : 0 ≤ C₀ := pqZeroConst_nonneg hq0 hq1 hp hα
  have hmem : ∀ k ≥ 1,
      ContinuousOn (picardApprox 0 p q α ζ f k) (Set.Icc 0 T) ∧
        ∀ w ∈ Set.Icc 0 T, picardApprox 0 p q α ζ f k w ∈ Metric.ball ζ r := by
    intro k hk
    obtain ⟨hc, hb⟩ := picardApprox_zero_mem_ball hq0 hq1 hp hα hT hK hf_cont hf_bound h_tube hk
    refine ⟨hc, fun w hw ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hle : C₀ * w ^ (p * α) ≤ C₀ * T ^ (p * α) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.1 hw.2 (mul_nonneg hp.le hα.le)) hC₀
    exact (hb w hw).trans_lt ((mul_le_mul_of_nonneg_left hle hK).trans_lt h_tube)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m generalizing t with
  | zero =>
    obtain ⟨_, hb2⟩ :=
      picardApprox_zero_mem_ball hq0 hq1 hp hα hT hK hf_cont hf_bound h_tube (by omega : 1 ≤ 2)
    simpa only [picardApprox_one, pow_one, Nat.sub_self, pow_zero, mul_one, mul_comm K] using
      hb2 t ht
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hm2 : 1 ≤ m + 2 := Nat.le_add_left 1 (m + 1)
    obtain ⟨hc1, hb1⟩ := hmem (m + 1) hm1
    obtain ⟨hc2, hb2⟩ := hmem (m + 2) hm2
    have hcomp1 :
        ContinuousOn (fun w ↦ f w (picardApprox 0 p q α ζ f (m + 1) w)) (Set.Icc 0 T) :=
      hf_cont.comp (continuousOn_id.prodMk hc1) fun w hw ↦ ⟨hw, hb1 w hw⟩
    have hcomp2 :
        ContinuousOn (fun w ↦ f w (picardApprox 0 p q α ζ f (m + 2) w)) (Set.Icc 0 T) :=
      hf_cont.comp (continuousOn_id.prodMk hc2) fun w hw ↦ ⟨hw, hb2 w hw⟩
    rw [picardApprox_succ_of_pos 0 p q α ζ f hm2 t,
      picardApprox_succ_of_pos 0 p q α ζ f hm1 t, add_sub_add_left_eq_sub,
      ← pqFracInt_zero_sub_of_continuousOn hq0 hq1 hp hα hcomp2 hcomp1 ht]
    have hdiff_le : ∀ w ∈ Set.Icc 0 t,
        |f w (picardApprox 0 p q α ζ f (m + 2) w) -
          f w (picardApprox 0 p q α ζ f (m + 1) w)| ≤
          A * ((C₀ * t ^ (p * α)) ^ (m + 1) * A ^ m * K) := by
      intro w hw
      have hwT : w ∈ Set.Icc 0 T := ⟨hw.1, hw.2.trans ht.2⟩
      have hlip := hf_lip w hwT _ _
        (by simpa only [Metric.mem_ball, Real.dist_eq] using hb2 w hwT)
        (by simpa only [Metric.mem_ball, Real.dist_eq] using hb1 w hwT)
      have hih := ih hwT hm1
      simp only [Nat.succ_sub_one] at hih
      have hpow_le : (C₀ * w ^ (p * α)) ^ (m + 1) ≤ (C₀ * t ^ (p * α)) ^ (m + 1) :=
        pow_le_pow_left₀ (mul_nonneg hC₀ (Real.rpow_nonneg hw.1 _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.1 hw.2 (mul_nonneg hp.le hα.le)) hC₀) _
      have hih_t :
          |picardApprox 0 p q α ζ f (m + 2) w - picardApprox 0 p q α ζ f (m + 1) w| ≤
            (C₀ * t ^ (p * α)) ^ (m + 1) * A ^ m * K :=
        hih.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hA.le m)) hK)
      exact hlip.trans (mul_le_mul_of_nonneg_left hih_t hA.le)
    have habs := abs_pqFracInt_zero_le hq0 hq1 hp hα ht.1 hdiff_le
    exact habs.trans_eq (by
      dsimp only [C₀]
      rw [Nat.succ_sub_one, pow_succ' _ (m + 1), pow_succ' A m]
      ring)

/-- Uniform contraction bound on $[0, T]$ at $a = 0$: for all $n \ge 1$ and $t \in [0, T]$,
$|\varphi_{n+1}(t) - \varphi_n(t)| \le
\left(\frac{([p]_q)^{-\alpha}}{\Gamma_{q^p}(\alpha + 1)} T^{p\alpha}\right)^n A^{n-1} K$. -/
theorem picardApprox_zero_succ_sub_le_of_le {p q α r A T K ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα : 0 < α)
    (hA : 0 < A) (hT : 0 < T) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Icc 0 T ×ˢ Metric.ball ζ r))
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y, |y - ζ| < r → |f t y| ≤ K)
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ y₁ y₂,
      |y₁ - ζ| < r → |y₂ - ζ| < r → |f t y₁ - f t y₂| ≤ A * |y₁ - y₂|)
    (h_tube : K * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α)) < r)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |picardApprox 0 p q α ζ f (n + 1) t - picardApprox 0 p q α ζ f n t| ≤
      (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α)) ^ n *
        A ^ (n - 1) * K := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hΓ_pos : 0 < qGammaReal (q ^ p) (α + 1) := qGammaReal_pos hqp0 hqp1 (by linarith)
  have hC₀ : 0 ≤ (qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1) := by positivity
  have hbase :
      ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * t ^ (p * α) ≤
        ((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (mul_nonneg hp.le hα.le)) hC₀
  exact (picardApprox_zero_succ_sub_le hq0 hq1 hp hα hA hT hK hf_cont hf_bound hf_lip
    h_tube hn ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hC₀ (Real.rpow_nonneg ht.1 _)) hbase n)
        (pow_nonneg hA.le (n - 1))) hK)

/-- Existence, uniform convergence of Picard approximations, and uniqueness for the Volterra
$(p, q)$-fractional integral equation $u(t) = \zeta + J_{0^+, p, q}^\alpha f(\cdot, u)(t)$ on
$[0, T]$ (Section 3, Theorem 7, Eqs. 25–26). -/
theorem existsUnique_integralEq_zero {p q α r A T K ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα : 0 < α)
    (hA : 0 < A) (hT : 0 < T) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Icc 0 T ×ˢ Metric.ball ζ r))
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y, |y - ζ| < r → |f t y| ≤ K)
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ y₁ y₂,
      |y₁ - ζ| < r → |y₂ - ζ| < r → |f t y₁ - f t y₂| ≤ A * |y₁ - y₂|)
    (h_tube : K * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α)) < r)
    (h_contr : A * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α)) < 1) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, |u t - ζ| ≤
        K * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α))) ∧
      (∀ t ∈ Set.Icc 0 T, u t = ζ + pqFracInt 0 p q α (fun w ↦ f w (u w)) t) ∧
      TendstoUniformlyOn (picardApprox 0 p q α ζ f) u atTop (Set.Icc 0 T) ∧
      (∀ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, |v t - ζ| < r) →
        (∀ t ∈ Set.Icc 0 T, v t = ζ + pqFracInt 0 p q α (fun w ↦ f w (v w)) t) →
        ∀ t ∈ Set.Icc 0 T, v t = u t) := by
  let C₀ : ℝ := (qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)
  have hC₀ : 0 ≤ C₀ := pqZeroConst_nonneg hq0 hq1 hp hα
  let M₀ : ℝ := C₀ * T ^ (p * α)
  have hM₀ : 0 ≤ M₀ := by positivity
  let ρ : ℝ := A * M₀
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := h_contr
  let d : ℕ → ℝ → ℝ := fun k t ↦
    picardApprox 0 p q α ζ f (k + 2) t - picardApprox 0 p q α ζ f (k + 1) t
  let bound : ℕ → ℝ := fun k ↦ (K / A) * ρ ^ (k + 1)
  have hbound_summ : Summable bound :=
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (K / A)).comp_injective
      (add_left_injective 1)
  have hd_norm : ∀ k t, t ∈ Set.Icc 0 T → ‖d k t‖ ≤ bound k := by
    intro k t ht
    rw [Real.norm_eq_abs]
    have hle := picardApprox_zero_succ_sub_le_of_le hq0 hq1 hp hα hA hT hK
      hf_cont hf_bound hf_lip h_tube (Nat.le_add_left 1 k) ht
    simp only [Nat.add_sub_cancel] at hle
    refine hle.trans_eq ?_
    dsimp only [bound, ρ]
    rw [mul_pow A M₀ (k + 1), pow_succ' A k]
    dsimp only [M₀, C₀]
    field_simp [hA.ne']
  let u : ℝ → ℝ := fun t ↦ ζ + ∑' k : ℕ, d k t
  have hunif_sum :
      TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N, d k t) (fun t ↦ ∑' k : ℕ, d k t)
        atTop (Set.Icc 0 T) :=
    tendstoUniformlyOn_tsum_nat hbound_summ hd_norm
  have hpart_eq : ∀ N t, ζ + ∑ k ∈ Finset.range N, d k t = picardApprox 0 p q α ζ f (N + 1) t := by
    intro N t
    dsimp only [d]
    rw [Finset.sum_range_sub (fun k ↦ picardApprox 0 p q α ζ f (k + 1) t) N, picardApprox_one]
    ring
  have hunif_shift :
      TendstoUniformlyOn (fun N t ↦ picardApprox 0 p q α ζ f (N + 1) t) u atTop (Set.Icc 0 T) := by
    have hconst : TendstoUniformlyOn (fun _ : ℕ ↦ fun _ : ℝ ↦ ζ) (fun _ : ℝ ↦ ζ) atTop
        (Set.Icc 0 T) :=
      (_root_.tendsto_const_nhds (x := ζ)).tendstoUniformlyOn_const (Set.Icc 0 T)
    have hcongr : ∀ N : ℕ,
        Set.EqOn (fun t ↦ ζ + ∑ k ∈ Finset.range N, d k t)
          (fun t ↦ picardApprox 0 p q α ζ f (N + 1) t) (Set.Icc 0 T) :=
      fun N t _ ↦ hpart_eq N t
    exact (hconst.add hunif_sum).congr (Filter.Eventually.of_forall hcongr)
  have hunif : TendstoUniformlyOn (picardApprox 0 p q α ζ f) u atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_shift ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif_shift ε hε)
    refine eventually_atTop.mpr ⟨N₀ + 1, fun n hn t ht ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact hN₀ m (by omega) t ht
  have hcont_ev : ∀ N : ℕ,
      ContinuousOn (fun t ↦ picardApprox 0 p q α ζ f (N + 1) t) (Set.Icc 0 T) :=
    fun N ↦ (picardApprox_zero_mem_ball hq0 hq1 hp hα hT hK hf_cont hf_bound h_tube
      (Nat.le_add_left 1 N)).1
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    hunif_shift.continuousOn (Filter.Eventually.of_forall hcont_ev).frequently
  have hu_tube : ∀ t ∈ Set.Icc 0 T, |u t - ζ| ≤ K * M₀ := by
    intro t ht
    have htend :
        Tendsto (fun N : ℕ ↦ |picardApprox 0 p q α ζ f (N + 1) t - ζ|) atTop (nhds |u t - ζ|) :=
      ((hunif_shift.tendsto_at ht).sub tendsto_const_nhds).abs
    refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    have hb := (picardApprox_zero_mem_ball hq0 hq1 hp hα hT hK hf_cont hf_bound h_tube
      (Nat.le_add_left 1 N)).2 t ht
    have hle : C₀ * t ^ (p * α) ≤ M₀ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (mul_nonneg hp.le hα.le)) hC₀
    exact hb.trans (mul_le_mul_of_nonneg_left hle hK)
  have hu_ball : ∀ w ∈ Set.Icc 0 T, u w ∈ Metric.ball ζ r := fun w hw ↦ by
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hu_tube w hw).trans_lt h_tube
  have hu_comp_cont : ContinuousOn (fun w ↦ f w (u w)) (Set.Icc 0 T) :=
    hf_cont.comp (continuousOn_id.prodMk hu_cont) fun w hw ↦ ⟨hw, hu_ball w hw⟩
  have hu_eq : ∀ t ∈ Set.Icc 0 T, u t = ζ + pqFracInt 0 p q α (fun w ↦ f w (u w)) t := by
    intro t ht
    have hlim1 :
        Tendsto (fun N : ℕ ↦ picardApprox 0 p q α ζ f (N + 2) t) atTop (nhds (u t)) :=
      (hunif_shift.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
    have hlim_int :
        Tendsto
          (fun N : ℕ ↦
            pqFracInt 0 p q α (fun w ↦ f w (picardApprox 0 p q α ζ f (N + 1) w)) t)
          atTop (nhds (pqFracInt 0 p q α (fun w ↦ f w (u w)) t)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hdenom : 0 < M₀ * A + 1 := by positivity
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_shift (ε / (M₀ * A + 1)) (div_pos hε hdenom))
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      obtain ⟨hc_N, hb_N⟩ :=
        picardApprox_zero_mem_ball hq0 hq1 hp hα hT hK hf_cont hf_bound h_tube
          (Nat.le_add_left 1 N)
      have hball_N : ∀ w ∈ Set.Icc 0 T, picardApprox 0 p q α ζ f (N + 1) w ∈ Metric.ball ζ r :=
        fun w hw ↦ by
          rw [Metric.mem_ball, Real.dist_eq]
          have hle : C₀ * w ^ (p * α) ≤ M₀ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.1 hw.2 (mul_nonneg hp.le hα.le)) hC₀
          exact (hb_N w hw).trans_lt ((mul_le_mul_of_nonneg_left hle hK).trans_lt h_tube)
      have hcomp_N :
          ContinuousOn (fun w ↦ f w (picardApprox 0 p q α ζ f (N + 1) w)) (Set.Icc 0 T) :=
        hf_cont.comp (continuousOn_id.prodMk hc_N) fun w hw ↦ ⟨hw, hball_N w hw⟩
      rw [Real.dist_eq,
        ← pqFracInt_zero_sub_of_continuousOn hq0 hq1 hp hα hcomp_N hu_comp_cont ht]
      have hsub_le := abs_pqFracInt_zero_le_of_le hq0 hq1 hp hα ht.1 ht.2
        (f := fun w ↦ f w (picardApprox 0 p q α ζ f (N + 1) w) - f w (u w))
        (M := A * (ε / (M₀ * A + 1))) fun w hw ↦ by
          have hlip := hf_lip w hw _ _
            (by simpa only [Metric.mem_ball, Real.dist_eq] using hball_N w hw)
            (by simpa only [Metric.mem_ball, Real.dist_eq] using hu_ball w hw)
          have hdist : |picardApprox 0 p q α ζ f (N + 1) w - u w| ≤ ε / (M₀ * A + 1) := by
            rw [abs_sub_comm, ← Real.dist_eq]
            exact (hN₀ N hN w hw).le
          exact hlip.trans (mul_le_mul_of_nonneg_left hdist hA.le)
      calc
        |pqFracInt 0 p q α (fun w ↦ f w (picardApprox 0 p q α ζ f (N + 1) w) - f w (u w)) t|
            ≤ M₀ * (A * (ε / (M₀ * A + 1))) := hsub_le
        _ = (M₀ * A) / (M₀ * A + 1) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hdenom).mpr (by linarith)) hε
        _ = ε := one_mul ε
    have hlim2 :
        Tendsto (fun N : ℕ ↦ picardApprox 0 p q α ζ f (N + 2) t) atTop
          (nhds (ζ + pqFracInt 0 p q α (fun w ↦ f w (u w)) t)) :=
      (tendsto_const_nhds.add hlim_int).congr fun N ↦
        (picardApprox_succ_of_pos 0 p q α ζ f (Nat.le_add_left 1 N) t).symm
    exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨u, hu_cont, hu_tube, hu_eq, hunif, ?_⟩
  intro v hv_cont hv_ball hv_eq
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hT.le⟩ (hv_cont.sub hu_cont).abs
  have hv_comp_cont : ContinuousOn (fun w ↦ f w (v w)) (Set.Icc 0 T) :=
    hf_cont.comp (continuousOn_id.prodMk hv_cont) fun w hw ↦ ⟨hw, by
      rw [Metric.mem_ball, Real.dist_eq]; exact hv_ball w hw⟩
  have hmax_le : |v t₀ - u t₀| ≤ ρ * |v t₀ - u t₀| := by
    nth_rw 1 [hv_eq t₀ ht₀_mem, hu_eq t₀ ht₀_mem]
    rw [add_sub_add_left_eq_sub,
      ← pqFracInt_zero_sub_of_continuousOn hq0 hq1 hp hα hv_comp_cont hu_comp_cont ht₀_mem]
    have hsub := abs_pqFracInt_zero_le_of_le hq0 hq1 hp hα ht₀_mem.1 ht₀_mem.2
      (f := fun w ↦ f w (v w) - f w (u w)) (M := A * |v t₀ - u t₀|) fun w hw ↦
        (hf_lip w hw _ _ (hv_ball w hw) (by
          simpa only [Metric.mem_ball, Real.dist_eq] using hu_ball w hw)).trans
          (mul_le_mul_of_nonneg_left (ht₀_max hw) hA.le)
    exact hsub.trans_eq (by dsimp only [ρ, M₀, C₀]; ring)
  have hmax_zero : |v t₀ - u t₀| = 0 := by nlinarith [abs_nonneg (v t₀ - u t₀)]
  intro t ht
  have hle : |v t - u t| ≤ 0 := (ht₀_max ht).trans_eq hmax_zero
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Existence, uniform convergence of Picard approximations, and uniqueness for the $(p, q)$-Caputo
Cauchy problem $({}^c D_{0^+, p, q}^\alpha u)(t) = f(t, u(t))$, $u(0) = \zeta$ on $[0, T]$
(Section 3, Theorem 7, Eqs. 22–26 at $a = 0$). -/
theorem existsUnique_cauchyProblem_zero {p q α r A T K ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hT : 0 < T) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Icc 0 T ×ˢ Metric.ball ζ r))
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y, |y - ζ| < r → |f t y| ≤ K)
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ y₁ y₂,
      |y₁ - ζ| < r → |y₂ - ζ| < r → |f t y₁ - f t y₂| ≤ A * |y₁ - y₂|)
    (h_tube : K * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α)) < r)
    (h_contr : A * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α)) < 1) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, |u t - ζ| ≤
        K * (((qNumberReal q p) ^ (-α) / qGammaReal (q ^ p) (α + 1)) * T ^ (p * α))) ∧
      u 0 = ζ ∧
      (∀ t ∈ Set.Ioc 0 T, caputoPQDeriv 0 p q α u t = f t (u t)) ∧
      TendstoUniformlyOn (picardApprox 0 p q α ζ f) u atTop (Set.Icc 0 T) ∧
      (∀ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, |v t - ζ| < r) →
        v 0 = ζ →
        (∀ t ∈ Set.Ioc 0 T, caputoPQDeriv 0 p q α v t = f t (v t)) →
        ∀ t ∈ Set.Icc 0 T, v t = u t) := by
  obtain ⟨u, hu_cont, hu_tube, hu_int, hunif, huniq⟩ :=
    existsUnique_integralEq_zero hq0 hq1 hp hα0 hA hT hK hf_cont hf_bound hf_lip h_tube h_contr
  have hu_comp_cont : ContinuousOn (fun w ↦ f w (u w)) (Set.Icc 0 T) :=
    hf_cont.comp (continuousOn_id.prodMk hu_cont) fun w hw ↦ ⟨hw, by
      rw [Metric.mem_ball, Real.dist_eq]; exact (hu_tube w hw).trans_lt h_tube⟩
  obtain ⟨hu0, hude⟩ :=
    (cauchyProblem_zero_iff_integralEq hq0 hq1 hp hα0 hα1 hT hu_cont hu_comp_cont).mpr hu_int
  refine ⟨u, hu_cont, hu_tube, hu0, hude, hunif, ?_⟩
  intro v hv_cont hv_ball hv0 hvde
  have hv_comp_cont : ContinuousOn (fun w ↦ f w (v w)) (Set.Icc 0 T) :=
    hf_cont.comp (continuousOn_id.prodMk hv_cont) fun w hw ↦ ⟨hw, by
      rw [Metric.mem_ball, Real.dist_eq]; exact hv_ball w hw⟩
  have hv_int :=
    (cauchyProblem_zero_iff_integralEq hq0 hq1 hp hα0 hα1 hT hv_cont hv_comp_cont).mp ⟨hv0, hvde⟩
  exact huniq v hv_cont hv_ball hv_int

/-- Grid tube invariance and tail constancy of the Picard iterates on $a = b q^N > 0$:
for all $n \ge 1$, $\varphi_n(b q^k) = \zeta$ for $k \ge N$, and for $m \le N$,
$|\varphi_n(b q^m) - \zeta| \le K \frac{([p]_q)^{1-\alpha}}{[p\alpha]_q \Gamma_{q^p}(\alpha)}
(b^p - a^p)_{q^p}^{(\alpha)} < r$. -/
theorem picardApprox_grid_mem_ball {p q α r b K ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα : 0 < α)
    (hb : 0 < b) (N : ℕ) (hr : 0 < r) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Icc 0 b ×ˢ Metric.ball ζ r))
    (hf_bound : ∀ t ∈ Set.Icc (b * q ^ N) b, ∀ y, |y - ζ| < r → |f t y| ≤ K)
    (h_tube :
      K * (((qNumberReal q p) ^ (1 - α) /
        (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
        pqSubPow p q b (b * q ^ N) α) < r)
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ k : ℕ, N ≤ k → picardApprox (b * q ^ N) p q α ζ f n (b * q ^ k) = ζ) ∧
      (∀ m ≤ N,
        |picardApprox (b * q ^ N) p q α ζ f n (b * q ^ m) - ζ| ≤
          K * (((qNumberReal q p) ^ (1 - α) /
            (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
            pqSubPow p q b (b * q ^ N) α)) ∧
      ∃ M₀, ∀ k : ℕ,
        |f (b * q ^ k) (picardApprox (b * q ^ N) p q α ζ f n (b * q ^ k))| ≤ M₀ := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hpα_pos : 0 < qNumberReal q (p * α) := qNumberReal_pos hq0 hq1 (mul_pos hp hα)
  have hΓ_pos : 0 < qGammaReal (q ^ p) α := qGammaReal_pos hqp0 hqp1 hα
  let C_g : ℝ :=
    ((qNumberReal q p) ^ (1 - α) / (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
      pqSubPow p q b (b * q ^ N) α
  have hC_g : 0 ≤ C_g := by
    have hsub := pqSubPow_grid_nonneg hq0 hq1 hp hα hb N
    positivity
  have hfζ_cont : ContinuousOn (fun t : ℝ ↦ f t ζ) (Set.Icc 0 b) :=
    hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
      ⟨ht, by simpa only [Metric.mem_ball, dist_self] using hr⟩
  obtain ⟨tζ, _, htζ⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hb.le⟩ hfζ_cont.abs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    refine ⟨fun _ _ ↦ rfl, fun m _ ↦ ?_, ⟨|f tζ ζ|, fun k ↦ ?_⟩⟩
    · simp only [picardApprox_one, sub_self, abs_zero]
      exact mul_nonneg hK hC_g
    · simp only [picardApprox_one]
      exact htζ ⟨mul_nonneg hb.le (pow_nonneg hq0.le k),
        mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩
  | succ m ih =>
    obtain ⟨htail_m, hbound_m, horb_m⟩ := ih (Nat.le_add_left 1 m)
    have htail_succ :
        ∀ k : ℕ, N ≤ k → picardApprox (b * q ^ N) p q α ζ f (m + 2) (b * q ^ k) = ζ := by
      intro k hk
      rw [picardApprox_succ_of_pos (b * q ^ N) p q α ζ f (Nat.le_add_left 1 m),
        pqFracInt_grid_eq_zero_of_le hq0 hq1 hp hα hb hk horb_m, add_zero]
    have hbound_succ :
        ∀ j ≤ N, |picardApprox (b * q ^ N) p q α ζ f (m + 2) (b * q ^ j) - ζ| ≤ K * C_g := by
      intro j hj
      rw [picardApprox_succ_of_pos (b * q ^ N) p q α ζ f (Nat.le_add_left 1 m),
        add_sub_cancel_left]
      have hle := abs_pqFracInt_grid_le_of_le hq0 hq1 hp hα hb hj hK
        (f := fun w ↦ f w (picardApprox (b * q ^ N) p q α ζ f (m + 1) w)) horb_m
        fun k hk ↦ hf_bound (b * q ^ k)
          ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le
            (Finset.mem_range.mp hk).le) hb.le,
            mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩ _
          ((hbound_m k (Finset.mem_range.mp hk).le).trans_lt h_tube)
      exact hle.trans_eq (by dsimp only [C_g]; ring)
    refine ⟨htail_succ, hbound_succ, ⟨max K |f tζ ζ|, fun k ↦ ?_⟩⟩
    by_cases hkN : k ≤ N
    · refine (hf_bound (b * q ^ k)
        ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hkN) hb.le,
          mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩ _
        ((hbound_succ k hkN).trans_lt h_tube)).trans (le_max_left _ _)
    · rw [htail_succ k (by omega)]
      exact (htζ ⟨mul_nonneg hb.le (pow_nonneg hq0.le k),
        mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩).trans (le_max_right _ _)

/-- Grid contraction estimate (Eq. 26) on $a = b q^N > 0$: for all $n \ge 1$ and $m \le N$,
$|\varphi_{n+1}(b q^m) - \varphi_n(b q^m)| \le C_{\mathrm{grid}}^n A^{n-1} K$ where
$C_{\mathrm{grid}} = \frac{([p]_q)^{1-\alpha}}{[p\alpha]_q \Gamma_{q^p}(\alpha)}
(b^p - a^p)_{q^p}^{(\alpha)}$. -/
theorem picardApprox_grid_succ_sub_le {p q α r A b K ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα : 0 < α)
    (hr : 0 < r) (hA : 0 < A) (hb : 0 < b) (N : ℕ) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Icc 0 b ×ˢ Metric.ball ζ r))
    (hf_bound : ∀ t ∈ Set.Icc (b * q ^ N) b, ∀ y, |y - ζ| < r → |f t y| ≤ K)
    (hf_lip : ∀ t ∈ Set.Icc (b * q ^ N) b, ∀ y₁ y₂,
      |y₁ - ζ| < r → |y₂ - ζ| < r → |f t y₁ - f t y₂| ≤ A * |y₁ - y₂|)
    (h_tube :
      K * (((qNumberReal q p) ^ (1 - α) /
        (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
        pqSubPow p q b (b * q ^ N) α) < r)
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hmN : m ≤ N) :
    |picardApprox (b * q ^ N) p q α ζ f (n + 1) (b * q ^ m) -
        picardApprox (b * q ^ N) p q α ζ f n (b * q ^ m)| ≤
      (((qNumberReal q p) ^ (1 - α) /
        (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
        pqSubPow p q b (b * q ^ N) α) ^ n * A ^ (n - 1) * K := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hpα_pos : 0 < qNumberReal q (p * α) := qNumberReal_pos hq0 hq1 (mul_pos hp hα)
  have hΓ_pos : 0 < qGammaReal (q ^ p) α := qGammaReal_pos hqp0 hqp1 hα
  let C_g : ℝ :=
    ((qNumberReal q p) ^ (1 - α) / (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
      pqSubPow p q b (b * q ^ N) α
  have hC_g : 0 ≤ C_g := by
    have hsub := pqSubPow_grid_nonneg hq0 hq1 hp hα hb N
    positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k generalizing m with
  | zero =>
    obtain ⟨_, hb2, _⟩ := picardApprox_grid_mem_ball hq0 hq1 hp hα hb N hr hK
      hf_cont hf_bound h_tube (by omega : 1 ≤ 2)
    simpa only [picardApprox_one, pow_one, Nat.sub_self, pow_zero, mul_one, mul_comm K] using
      hb2 m hmN
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hk2 : 1 ≤ k + 2 := Nat.le_add_left 1 (k + 1)
    obtain ⟨_, hb1, horb1⟩ :=
      picardApprox_grid_mem_ball hq0 hq1 hp hα hb N hr hK hf_cont hf_bound h_tube hk1
    obtain ⟨_, hb2, horb2⟩ :=
      picardApprox_grid_mem_ball hq0 hq1 hp hα hb N hr hK hf_cont hf_bound h_tube hk2
    rw [picardApprox_succ_of_pos (b * q ^ N) p q α ζ f hk2 (b * q ^ m),
      picardApprox_succ_of_pos (b * q ^ N) p q α ζ f hk1 (b * q ^ m), add_sub_add_left_eq_sub,
      ← pqFracInt_grid_sub_of_orbit_bound hq0 hq1 hp hα hb hmN horb2 horb1]
    obtain ⟨M₁, hM₁⟩ := horb1
    obtain ⟨M₂, hM₂⟩ := horb2
    have horb_diff : ∃ M₀, ∀ j : ℕ,
        |f (b * q ^ j) (picardApprox (b * q ^ N) p q α ζ f (k + 2) (b * q ^ j)) -
          f (b * q ^ j) (picardApprox (b * q ^ N) p q α ζ f (k + 1) (b * q ^ j))| ≤ M₀ :=
      ⟨M₂ + M₁, fun j ↦ (abs_sub _ _).trans (add_le_add (hM₂ j) (hM₁ j))⟩
    have hdiff_range : ∀ j ∈ Finset.range N,
        |f (b * q ^ j) (picardApprox (b * q ^ N) p q α ζ f (k + 2) (b * q ^ j)) -
          f (b * q ^ j) (picardApprox (b * q ^ N) p q α ζ f (k + 1) (b * q ^ j))| ≤
          A * (C_g ^ (k + 1) * A ^ k * K) := by
      intro j hj
      have hjN : j ≤ N := (Finset.mem_range.mp hj).le
      have hlip := hf_lip (b * q ^ j)
        ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hjN) hb.le,
          mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩ _ _
        ((hb2 j hjN).trans_lt h_tube) ((hb1 j hjN).trans_lt h_tube)
      have hih := ih hjN hk1
      simp only [Nat.succ_sub_one] at hih
      exact hlip.trans (mul_le_mul_of_nonneg_left hih hA.le)
    have habs := abs_pqFracInt_grid_le_of_le hq0 hq1 hp hα hb hmN
      (by positivity : 0 ≤ A * (C_g ^ (k + 1) * A ^ k * K))
      (f := fun w ↦ f w (picardApprox (b * q ^ N) p q α ζ f (k + 2) w) -
        f w (picardApprox (b * q ^ N) p q α ζ f (k + 1) w))
      horb_diff hdiff_range
    exact habs.trans_eq (by
      dsimp only [C_g]
      rw [Nat.succ_sub_one, pow_succ' _ (k + 1), pow_succ' A k]
      ring)

/-- Existence, grid convergence of Picard approximations, and uniqueness for the $(p, q)$-Caputo
Cauchy problem on the $q$-geometric grid $a = b q^N > 0$:
$({}^c D_{a^+, p, q}^\alpha u)(b q^m) = f(b q^m, u(b q^m))$ for $m < N$, $u(a) = \zeta$
(Section 3, Theorem 7, Eqs. 22–26 on $a = b q^N$). -/
theorem existsUnique_cauchyProblem_grid {p q α r A b K ζ : ℝ} {f : ℝ → ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) (hA : 0 < A) (hb : 0 < b) (N : ℕ) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Set.Icc 0 b ×ˢ Metric.ball ζ r))
    (hf_bound : ∀ t ∈ Set.Icc (b * q ^ N) b, ∀ y, |y - ζ| < r → |f t y| ≤ K)
    (hf_lip : ∀ t ∈ Set.Icc (b * q ^ N) b, ∀ y₁ y₂,
      |y₁ - ζ| < r → |y₂ - ζ| < r → |f t y₁ - f t y₂| ≤ A * |y₁ - y₂|)
    (h_tube :
      K * (((qNumberReal q p) ^ (1 - α) /
        (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
        pqSubPow p q b (b * q ^ N) α) < r)
    (h_contr :
      A * (((qNumberReal q p) ^ (1 - α) /
        (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
        pqSubPow p q b (b * q ^ N) α) < 1) :
    ∃ u : ℝ → ℝ,
      (∀ m ≤ N, |u (b * q ^ m) - ζ| ≤
        K * (((qNumberReal q p) ^ (1 - α) /
          (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
          pqSubPow p q b (b * q ^ N) α)) ∧
      u (b * q ^ N) = ζ ∧
      (∀ m ∈ Finset.range N,
        caputoPQDeriv (b * q ^ N) p q α u (b * q ^ m) =
          f (b * q ^ m) (u (b * q ^ m))) ∧
      (∀ m ≤ N,
        Tendsto (fun n ↦ picardApprox (b * q ^ N) p q α ζ f n (b * q ^ m))
          atTop (nhds (u (b * q ^ m)))) ∧
      (∀ v : ℝ → ℝ,
        (∀ m ≤ N, |v (b * q ^ m) - ζ| < r) →
        (∃ M, ∀ n : ℕ, |pqDiffOp p q v (b * q ^ n)| ≤ M) →
        (∃ M, ∀ n : ℕ, |f (b * q ^ n) (v (b * q ^ n))| ≤ M) →
        v (b * q ^ N) = ζ →
        (∀ m ∈ Finset.range N,
          caputoPQDeriv (b * q ^ N) p q α v (b * q ^ m) =
            f (b * q ^ m) (v (b * q ^ m))) →
        ∀ m ≤ N, v (b * q ^ m) = u (b * q ^ m)) := by
  have hqp0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hpα_pos : 0 < qNumberReal q (p * α) := qNumberReal_pos hq0 hq1 (mul_pos hp hα0)
  have hΓ_pos : 0 < qGammaReal (q ^ p) α := qGammaReal_pos hqp0 hqp1 hα0
  let C_g : ℝ :=
    ((qNumberReal q p) ^ (1 - α) / (qNumberReal q (p * α) * qGammaReal (q ^ p) α)) *
      pqSubPow p q b (b * q ^ N) α
  have hC_g : 0 ≤ C_g := by
    have hsub := pqSubPow_grid_nonneg hq0 hq1 hp hα0 hb N
    positivity
  let ρ : ℝ := A * C_g
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := h_contr
  let d : ℕ → ℝ → ℝ := fun k t ↦
    picardApprox (b * q ^ N) p q α ζ f (k + 2) t - picardApprox (b * q ^ N) p q α ζ f (k + 1) t
  let bound : ℕ → ℝ := fun k ↦ (K / A) * ρ ^ (k + 1)
  have hbound_summ : Summable bound :=
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (K / A)).comp_injective
      (add_left_injective 1)
  have hd_norm : ∀ {m : ℕ}, m ≤ N → ∀ k : ℕ, ‖d k (b * q ^ m)‖ ≤ bound k := by
    intro m hmN k
    rw [Real.norm_eq_abs]
    have hle := picardApprox_grid_succ_sub_le hq0 hq1 hp hα0 hr hA hb N hK
      hf_cont hf_bound hf_lip h_tube (Nat.le_add_left 1 k) hmN
    simp only [Nat.add_sub_cancel] at hle
    refine hle.trans_eq ?_
    dsimp only [bound, ρ]
    rw [mul_pow A C_g (k + 1), pow_succ' A k]
    dsimp only [C_g]
    field_simp [hA.ne']
  let u : ℝ → ℝ := fun t ↦ ζ + ∑' k : ℕ, d k t
  have htend_shift : ∀ {m : ℕ}, m ≤ N →
      Tendsto (fun n ↦ picardApprox (b * q ^ N) p q α ζ f (n + 1) (b * q ^ m))
        atTop (nhds (u (b * q ^ m))) := by
    intro m hmN
    have hs : Summable fun k ↦ d k (b * q ^ m) :=
      Summable.of_norm_bounded hbound_summ (hd_norm hmN)
    have hsum_tend :
        Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d k (b * q ^ m)) atTop
          (nhds (∑' k : ℕ, d k (b * q ^ m))) :=
      hs.hasSum.tendsto_sum_nat
    refine (tendsto_const_nhds.add hsum_tend).congr fun n ↦ ?_
    dsimp only [d]
    rw [Finset.sum_range_sub (fun k ↦ picardApprox (b * q ^ N) p q α ζ f (k + 1) (b * q ^ m)) n,
      picardApprox_one]
    ring
  have htend_all : ∀ m ≤ N,
      Tendsto (fun n ↦ picardApprox (b * q ^ N) p q α ζ f n (b * q ^ m))
        atTop (nhds (u (b * q ^ m))) := by
    intro m hmN
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (htend_shift hmN) ε hε)
    refine eventually_atTop.mpr ⟨N₀ + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact hN₀ k (by omega)
  have hu_tail : ∀ k : ℕ, N ≤ k → u (b * q ^ k) = ζ := by
    intro k hk
    dsimp only [u, d]
    have h0 : ∀ j : ℕ,
        picardApprox (b * q ^ N) p q α ζ f (j + 2) (b * q ^ k) -
          picardApprox (b * q ^ N) p q α ζ f (j + 1) (b * q ^ k) = 0 := fun j ↦ by
      rw [(picardApprox_grid_mem_ball hq0 hq1 hp hα0 hb N hr hK hf_cont hf_bound h_tube
            (Nat.le_add_left 1 (j + 1))).1 k hk,
          (picardApprox_grid_mem_ball hq0 hq1 hp hα0 hb N hr hK hf_cont hf_bound h_tube
            (Nat.le_add_left 1 j)).1 k hk, sub_self]
    simp [h0]
  have hu_tube : ∀ m ≤ N, |u (b * q ^ m) - ζ| ≤ K * C_g := by
    intro m hmN
    refine le_of_tendsto ((htend_shift hmN).sub tendsto_const_nhds).abs
      (Eventually.of_forall fun n ↦ ?_)
    exact (picardApprox_grid_mem_ball hq0 hq1 hp hα0 hb N hr hK hf_cont hf_bound h_tube
      (Nat.le_add_left 1 n)).2.1 m hmN
  have hfζ_cont : ContinuousOn (fun t : ℝ ↦ f t ζ) (Set.Icc 0 b) :=
    hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
      ⟨ht, by simpa only [Metric.mem_ball, dist_self] using hr⟩
  obtain ⟨tζ, _, htζ⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hb.le⟩ hfζ_cont.abs
  have hfu_orb : ∃ M₀, ∀ k : ℕ, |f (b * q ^ k) (u (b * q ^ k))| ≤ M₀ := by
    refine ⟨max K |f tζ ζ|, fun k ↦ ?_⟩
    by_cases hkN : k ≤ N
    · exact (hf_bound (b * q ^ k)
        ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hkN) hb.le,
          mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩ _
        ((hu_tube k hkN).trans_lt h_tube)).trans (le_max_left _ _)
    · rw [hu_tail k (by omega)]
      exact (htζ ⟨mul_nonneg hb.le (pow_nonneg hq0.le k),
        mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩).trans (le_max_right _ _)
  have hu_diff_orb : ∃ M₀, ∀ k : ℕ, |pqDiffOp p q u (b * q ^ k)| ≤ M₀ :=
    exists_grid_orbit_bound_of_tail_zero (pqDiffOp p q u) N fun k hk ↦ by
      rw [pqDiffOp_def, qDeriv_of_ne_zero (mul_pos hb (pow_pos hq0 k)).ne',
        show q * (b * q ^ k) = b * q ^ (k + 1) by rw [pow_succ]; ring,
        hu_tail k hk, hu_tail (k + 1) (by omega), sub_self, zero_div, mul_zero]
  have hu_int : ∀ m ≤ N,
      u (b * q ^ m) = ζ + pqFracInt (b * q ^ N) p q α (fun w ↦ f w (u w)) (b * q ^ m) := by
    intro m hmN
    rcases hmN.eq_or_lt with rfl | hmN_lt
    · rw [hu_tail m le_rfl, pqFracInt_self p q hα0.ne', add_zero]
    · have hbm : 0 < b * q ^ m := mul_pos hb (pow_pos hq0 m)
      have ha_eq : b * q ^ N = (b * q ^ m) * q ^ (N - m) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmN_lt.le]
      let coeff : ℕ → ℝ := fun j ↦
        (TauCeti.qPochhammer ((q ^ p) ^ α) (q ^ p) j /
          TauCeti.qPochhammer (q ^ p) (q ^ p) j) * (q ^ p) ^ j
      have hsum_tend :
          Tendsto
            (fun n : ℕ ↦ ∑ j ∈ Finset.range (N - m),
              coeff j * f ((b * q ^ m) * q ^ j)
                (picardApprox (b * q ^ N) p q α ζ f (n + 1) ((b * q ^ m) * q ^ j)))
            atTop
            (nhds (∑ j ∈ Finset.range (N - m),
              coeff j * f ((b * q ^ m) * q ^ j) (u ((b * q ^ m) * q ^ j)))) := by
        suffices hgen : ∀ s : Finset ℕ, (∀ j ∈ s, m + j < N) →
            Tendsto (fun n : ℕ ↦ ∑ j ∈ s,
              coeff j * f ((b * q ^ m) * q ^ j)
                (picardApprox (b * q ^ N) p q α ζ f (n + 1) ((b * q ^ m) * q ^ j)))
              atTop
              (nhds (∑ j ∈ s, coeff j * f ((b * q ^ m) * q ^ j) (u ((b * q ^ m) * q ^ j)))) from
          hgen (Finset.range (N - m)) fun j hj ↦ by have := Finset.mem_range.mp hj; omega
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          simp only [Finset.sum_insert ha]
          refine Tendsto.add ?_ (ihs fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
          have hmj : m + a < N := hs a (Finset.mem_insert_self a s)
          have harg_eq : (b * q ^ m) * q ^ a = b * q ^ (m + a) := by rw [mul_assoc, ← pow_add]
          rw [harg_eq]
          have hslice_cont :
              ContinuousOn (fun y : ℝ ↦ f (b * q ^ (m + a)) y) (Metric.ball ζ r) :=
            hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
              ⟨⟨mul_nonneg hb.le (pow_nonneg hq0.le _),
                mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩, hy⟩
          have hy_mem : u (b * q ^ (m + a)) ∈ Metric.ball ζ r := by
            rw [Metric.mem_ball, Real.dist_eq]
            exact (hu_tube (m + a) (by omega)).trans_lt h_tube
          have hslice_at :
              ContinuousAt (fun y : ℝ ↦ f (b * q ^ (m + a)) y) (u (b * q ^ (m + a))) :=
            hslice_cont.continuousAt (Metric.isOpen_ball.mem_nhds hy_mem)
          exact (hslice_at.tendsto.comp (htend_shift (by omega : m + a ≤ N))).const_mul _
      have hlim1 :
          Tendsto (fun n : ℕ ↦ picardApprox (b * q ^ N) p q α ζ f (n + 2) (b * q ^ m))
            atTop (nhds (u (b * q ^ m))) :=
        (htend_shift hmN).comp (tendsto_add_atTop_nat 1)
      have hlim2 :
          Tendsto (fun n : ℕ ↦ picardApprox (b * q ^ N) p q α ζ f (n + 2) (b * q ^ m))
            atTop
            (nhds (ζ + pqFracInt (b * q ^ N) p q α (fun w ↦ f w (u w)) (b * q ^ m))) := by
        have hsum_g : ∀ {g : ℝ → ℝ}, (∃ M, ∀ k : ℕ, |g (b * q ^ k)| ≤ M) →
            pqFracInt (b * q ^ N) p q α g (b * q ^ m) =
              (qNumberReal q p) ^ (-α) * (1 - q ^ p) ^ α * (b * q ^ m) ^ (p * α) *
                ∑ j ∈ Finset.range (N - m), coeff j * g ((b * q ^ m) * q ^ j) :=
          fun ⟨Mg, hMg⟩ ↦ by
            rw [ha_eq]
            exact pqFracInt_grid_eq_sum hq0 hq1 hp hα0 hbm (N - m)
              ⟨Mg, fun j ↦ by rw [mul_assoc, ← pow_add]; exact hMg (m + j)⟩
        rw [hsum_g hfu_orb]
        refine ((tendsto_const_nhds (x := ζ)).add (hsum_tend.const_mul
          ((qNumberReal q p) ^ (-α) * (1 - q ^ p) ^ α * (b * q ^ m) ^ (p * α)))).congr
          fun n ↦ ?_
        obtain ⟨_, _, horb_n⟩ :=
          picardApprox_grid_mem_ball hq0 hq1 hp hα0 hb N hr hK hf_cont hf_bound h_tube
            (Nat.le_add_left 1 n)
        rw [picardApprox_succ_of_pos (b * q ^ N) p q α ζ f (Nat.le_add_left 1 n), hsum_g horb_n]
      exact tendsto_nhds_unique hlim1 hlim2
  obtain ⟨hu_init, hu_de⟩ :=
    (cauchyProblem_grid_iff_integralEq hq0 hq1 hp hα0 hα1 hb N hu_diff_orb hfu_orb).mpr hu_int
  refine ⟨u, hu_tube, hu_init, hu_de, htend_all, ?_⟩
  intro v hv_ball hv_diff_orb hfv_orb hv_init hv_de
  have hv_int :=
    (cauchyProblem_grid_iff_integralEq hq0 hq1 hp hα0 hα1 hb N hv_diff_orb hfv_orb).mp
      ⟨hv_init, hv_de⟩
  let D : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    fun m ↦ |v (b * q ^ m) - u (b * q ^ m)|
  have hD_nn : 0 ≤ D :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |v (b * q ^ m) - u (b * q ^ m)|)
      (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  have hD_le : D ≤ ρ * D := by
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hv_int m hmN, hu_int m hmN, add_sub_add_left_eq_sub,
      ← pqFracInt_grid_sub_of_orbit_bound hq0 hq1 hp hα0 hb hmN hfv_orb hfu_orb]
    obtain ⟨Mv, hMv⟩ := hfv_orb
    obtain ⟨Mu, hMu⟩ := hfu_orb
    have horb_diff : ∃ M₀, ∀ k : ℕ,
        |f (b * q ^ k) (v (b * q ^ k)) - f (b * q ^ k) (u (b * q ^ k))| ≤ M₀ :=
      ⟨Mv + Mu, fun k ↦ (abs_sub _ _).trans (add_le_add (hMv k) (hMu k))⟩
    have hsub := abs_pqFracInt_grid_le_of_le hq0 hq1 hp hα0 hb hmN
      (by positivity : 0 ≤ A * D) (f := fun w ↦ f w (v w) - f w (u w)) horb_diff
      fun k hk ↦ by
        have hkN : k ≤ N := (Finset.mem_range.mp hk).le
        have hlip := hf_lip (b * q ^ k)
          ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hkN) hb.le,
            mul_le_of_le_one_right hb.le (pow_le_one₀ hq0.le hq1.le)⟩ _ _
          (hv_ball k hkN) ((hu_tube k hkN).trans_lt h_tube)
        have hle_D : |v (b * q ^ k) - u (b * q ^ k)| ≤ D :=
          Finset.le_sup' (fun j ↦ |v (b * q ^ j) - u (b * q ^ j)|)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))
        exact hlip.trans (mul_le_mul_of_nonneg_left hle_D hA.le)
    exact hsub.trans_eq (by dsimp only [ρ, C_g]; ring)
  have hD_zero : D = 0 := by nlinarith
  intro m hmN
  have hle : |v (b * q ^ m) - u (b * q ^ m)| ≤ 0 :=
    (Finset.le_sup' (fun j ↦ |v (b * q ^ j) - u (b * q ^ j)|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN))).trans_eq hD_zero
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

end ExistenceAndUniqueness

end Papers.arxiv_1905_11115
