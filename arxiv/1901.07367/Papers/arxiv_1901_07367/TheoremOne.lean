module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahsene Altinkaya, Samaneh G. Hamidi, Jay
   M. Jahangiri, Sibel Yalcin, "Inclusion properties for bi-univalent functions of complex order
   defined by combining of Faber polynomial expansions and Fibonacci numbers", arXiv:1901.07367
   (v1), https://arxiv.org/abs/1901.07367v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1901_07367.Defs
public import Papers.arxiv_1901_07367.Fibonacci

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# General Coefficient Bounds for $\mathfrak{R}_{\Sigma,\gamma}^{\mu,\rho}(\widetilde{\mathfrak{p}})$

Formalizes Section 3, Theorem 7 (`main.tex:432-446`), equations `(8)`–`(9)`
(–, `main.tex:540-547`), and Corollaries 8–9 (`main.tex:557-579`) of
`main.tex` (`arXiv:1901.07367v1`).

## Main declarations

- `taylorCoeffZero_biUnivalentInv_eq_neg_of_lt`: if $f \in \Sigma$ has $a_m = 0$ for
  $2 \le m < n$, then $g = f^{-1}$ satisfies $b_m = 0$ ($2 \le m < n$) and $b_n = -a_n$.
- `taylorCoeffZero_subord_fibGen_of_lt`: if $F = \widetilde{\mathfrak{p}} \circ \mathfrak{u}$
  has vanishing Taylor coefficients below order $N \ge 1$, then
  $t_1 = \dots = t_{N-1} = 0$ and $c_N(F) = \tau t_N$.
- `tremblayFibClass_eq_n_of_lt`: equations `(8)` and `(9)` (`main.tex:540-547`).
- `norm_taylorCoeffZero_le_of_inTremblayFibClass`: Theorem 7 (`main.tex:432-446`).
- `norm_taylorCoeffZero_le_of_inComplexOrderFibClass`: Corollary 8 (`main.tex:557-570`).
- `norm_taylorCoeffZero_le_of_inBiUnivalentFibClass`: Corollary 9 (`main.tex:572-579`).

## Source correspondence

In `main.tex` (`arXiv:1901.07367v1`):

- Theorem 7 (`main.tex:432-446`, , ): `tremblayFibClass_eq_n_of_lt`,
  `norm_taylorCoeffZero_le_of_inTremblayFibClass`.
- Corollary 8 (`main.tex:557-570`): `norm_taylorCoeffZero_le_of_inComplexOrderFibClass`.
- Corollary 9 (`main.tex:572-579`): `norm_taylorCoeffZero_le_of_inBiUnivalentFibClass`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1901_07367

private lemma analyticAt_zero_of_diff {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) : AnalyticAt ℂ h 0 :=
  hh.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma exists_pow_mul_analyticAt_of_taylorCoeffZero_lt (n : ℕ) :
    ∀ h : ℂ → ℂ, AnalyticAt ℂ h 0 →
      (∀ m < n, Complex.taylorCoeffZero h m = 0) →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = Complex.taylorCoeffZero h n ∧
        ∀ z : ℂ, h z = z ^ n * ψ z := by
  induction n with
  | zero =>
    intro h hh _
    refine ⟨h, hh, (Complex.taylorCoeffZero_zero h).symm, fun z ↦ by simp⟩
  | succ k ih =>
    intro h hh hzero
    have hh0 : h 0 = 0 := by
      have h0 := hzero 0 (Nat.succ_pos k)
      rwa [Complex.taylorCoeffZero_zero] at h0
    let h₁ : ℂ → ℂ := dslope h 0
    have hh₁ : AnalyticAt ℂ h₁ 0 := hh.dslope 0
    have hz_mul : ∀ z : ℂ, h z = z * h₁ z := fun z ↦ by
      have hsub := sub_smul_dslope h 0 z
      rw [hh0, sub_zero, sub_zero, smul_eq_mul] at hsub
      exact hsub.symm
    have hcoeff₁ : ∀ m : ℕ, Complex.taylorCoeffZero h₁ m = Complex.taylorCoeffZero h (m + 1) :=
      fun m ↦ by
        have hid_mul := Complex.taylorCoeffZero_id_mul hh₁ m
        have heq_fun : (fun z : ℂ ↦ z * h₁ z) = h := funext fun z ↦ (hz_mul z).symm
        rw [heq_fun] at hid_mul
        exact hid_mul.symm
    obtain ⟨ψ, hψ_an, hψ0, hψ_eq⟩ := ih h₁ hh₁ fun m hm ↦ by
      rw [hcoeff₁ m]
      exact hzero (m + 1) (Nat.succ_lt_succ hm)
    refine ⟨ψ, hψ_an, hψ0.trans (hcoeff₁ k), fun z ↦ ?_⟩
    rw [hz_mul z, hψ_eq z, pow_succ', mul_assoc]

private lemma taylorCoeffZero_pow_of_map_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hh0 : h 0 = 0) :
    ∀ k : ℕ, (∀ m < k, Complex.taylorCoeffZero (fun z ↦ h z ^ k) m = 0) ∧
      Complex.taylorCoeffZero (fun z ↦ h z ^ k) k = deriv h 0 ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _), ?_⟩
    simp [Complex.taylorCoeffZero_zero]
  | succ k ih =>
    have hpow_an : AnalyticAt ℂ (fun z ↦ h z ^ k) 0 := hh.pow k
    have hmul_eq : (fun z ↦ h z ^ (k + 1)) = fun z ↦ h z ^ k * h z := by
      ext z; exact pow_succ (h z) k
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [hmul_eq, Complex.taylorCoeffZero_mul_of_analyticAt hpow_an hh m]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjk : j < k
      · rw [ih.1 j hjk, zero_mul]
      · have hm_eq_j : m - j = 0 := by omega
        rw [hm_eq_j, Complex.taylorCoeffZero_zero, hh0, mul_zero]
    · rw [hmul_eq, Complex.taylorCoeffZero_mul_of_analyticAt hpow_an hh (k + 1)]
      rw [Finset.sum_eq_single k]
      · simp only [Nat.add_sub_cancel_left, ih.2, Complex.taylorCoeffZero_one, pow_succ]
      · intro j hj hjk
        have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [ih.1 j hlt, zero_mul]
        · have hj1 : j = k + 1 := by omega
          rw [hj1, Nat.sub_self, Complex.taylorCoeffZero_zero, hh0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma taylorCoeffZero_localInv_eq_neg_of_lt {f g : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (hg : Complex.IsLocalInverseAtZero f g)
    {n : ℕ} (hn : 2 ≤ n) (hzero : ∀ m : ℕ, 2 ≤ m → m < n → Complex.taylorCoeffZero f m = 0) :
    (∀ m : ℕ, 2 ≤ m → m < n → Complex.taylorCoeffZero g m = 0) ∧
      Complex.taylorCoeffZero g n = -Complex.taylorCoeffZero f n := by
  have hg_an : AnalyticAt ℂ g 0 := by
    have hf_an := analyticAt_zero_of_diff hf.differentiableOn
    have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
    let g₀ := hf_an.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd
    have hg₀_an : AnalyticAt ℂ g₀ 0 := by
      have h := hf_an.analyticAt_localInverse hd
      rwa [hf.map_zero] at h
    have hg₀_inv : Complex.IsLocalInverseAtZero f g₀ := by
      refine Complex.isLocalInverseAtZero_iff.mpr ⟨hg₀_an.differentiableAt, ?_, ?_⟩
      · simpa [g₀, HasStrictDerivAt.localInverse, hf.map_zero] using
          HasStrictFDerivAt.localInverse_apply_image
            (hf_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
      · have h := hf_an.hasStrictDerivAt.eventually_right_inverse hd
        rwa [hf.map_zero] at h
    exact hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)
  have hg0 : g 0 = 0 := (Complex.isLocalInverseAtZero_iff.mp hg).2.1
  have hgd0 : deriv g 0 = 1 := hf.deriv_localInv_zero hg
  have hcomp_ev : (f ∘ g) =ᶠ[𝓝 (0 : ℂ)] id := (Complex.isLocalInverseAtZero_iff.mp hg).2.2
  let φ : ℂ → ℂ := fun z ↦ f z - z
  have hφ_an : AnalyticAt ℂ φ 0 :=
    (analyticAt_zero_of_diff hf.differentiableOn).sub analyticAt_id
  have hφ_lt : ∀ m < n, Complex.taylorCoeffZero φ m = 0 := by
    intro m hm
    rcases m with _ | _ | k
    · simp [φ, Complex.taylorCoeffZero_zero, hf.map_zero]
    · have hdφ : deriv φ 0 = 0 := by
        have hf1 : HasDerivAt f 1 0 :=
          (hf.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt.congr_deriv hf.deriv_zero
        exact ((hf1.fun_sub (hasDerivAt_id 0)).congr_deriv (sub_self 1)).deriv
      simpa [Complex.taylorCoeffZero_one] using hdφ
    · have hm2 : 2 ≤ k + 2 := by omega
      have hsub : φ = f - id := rfl
      rw [Complex.taylorCoeffZero_def, hsub]
      have hf_cd : ContDiffAt ℂ (k + 2) f 0 :=
        (analyticAt_zero_of_diff hf.differentiableOn).contDiffAt
      have hid_cd : ContDiffAt ℂ (k + 2) (id : ℂ → ℂ) 0 := analyticAt_id.contDiffAt
      rw [iteratedDeriv_sub hf_cd hid_cd]
      have hid0 : iteratedDeriv (k + 2) (id : ℂ → ℂ) 0 = 0 := by
        change iteratedDeriv (k + 2) (fun a : ℂ ↦ a) 0 = 0
        rw [iteratedDeriv_fun_id_zero, ite_eq_right (by omega)]
      rw [hid0, sub_zero]
      exact hzero (k + 2) hm2 hm
  have hφ_n : Complex.taylorCoeffZero φ n = Complex.taylorCoeffZero f n := by
    have hsub : φ = f - id := rfl
    rw [Complex.taylorCoeffZero_def, hsub]
    have hf_cd : ContDiffAt ℂ n f 0 := (analyticAt_zero_of_diff hf.differentiableOn).contDiffAt
    have hid_cd : ContDiffAt ℂ n (id : ℂ → ℂ) 0 := analyticAt_id.contDiffAt
    rw [iteratedDeriv_sub hf_cd hid_cd]
    have hid0 : iteratedDeriv n (id : ℂ → ℂ) 0 = 0 := by
      change iteratedDeriv n (fun a : ℂ ↦ a) 0 = 0
      rw [iteratedDeriv_fun_id_zero, ite_eq_right (by omega)]
    rw [hid0, sub_zero]
    rfl
  obtain ⟨ψ, hψ_an, hψ0, hφ_eq⟩ := exists_pow_mul_analyticAt_of_taylorCoeffZero_lt n φ hφ_an hφ_lt
  have hψg_an : AnalyticAt ℂ (fun w ↦ ψ (g w)) 0 := by
    refine hψ_an.comp_of_eq hg_an hg0
  have hpow_g := taylorCoeffZero_pow_of_map_zero hg_an hg0 n
  have hpow_g_an : AnalyticAt ℂ (fun w ↦ g w ^ n) 0 := hg_an.pow n
  have h_id_sub_ev : (fun w ↦ w - g w) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ g w ^ n * ψ (g w) := by
    filter_upwards [hcomp_ev] with w hw
    have hφw := hφ_eq (g w)
    dsimp only [φ, Function.comp_apply] at hφw hw ⊢
    rw [hw] at hφw
    exact hφw
  have h_prod_lt : ∀ m < n, Complex.taylorCoeffZero (fun w ↦ g w ^ n * ψ (g w)) m = 0 := by
    intro m hm
    rw [Complex.taylorCoeffZero_mul_of_analyticAt hpow_g_an hψg_an m]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hpow_g.1 j (hjm.trans_lt hm), zero_mul]
  have h_prod_n : Complex.taylorCoeffZero (fun w ↦ g w ^ n * ψ (g w)) n =
      Complex.taylorCoeffZero f n := by
    rw [Complex.taylorCoeffZero_mul_of_analyticAt hpow_g_an hψg_an n, Finset.sum_eq_single n]
    · simp only [Nat.sub_self, Complex.taylorCoeffZero_zero, hpow_g.2, hgd0, one_pow, one_mul,
        hg0, hψ0, hφ_n]
    · intro j hj hjn
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hpow_g.1 j (by omega), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hid_sub_coeff : ∀ m : ℕ, 2 ≤ m →
      Complex.taylorCoeffZero (fun w ↦ w - g w) m = -Complex.taylorCoeffZero g m := by
    intro m hm
    rw [Complex.taylorCoeffZero_def]
    change iteratedDeriv m (id - g) 0 / (m.factorial : ℂ) = _
    rw [iteratedDeriv_sub analyticAt_id.contDiffAt hg_an.contDiffAt]
    have hid0 : iteratedDeriv m (id : ℂ → ℂ) 0 = 0 := by
      change iteratedDeriv m (fun a : ℂ ↦ a) 0 = 0
      rw [iteratedDeriv_fun_id_zero, ite_eq_right (by omega)]
    rw [hid0, zero_sub, neg_div]
    rfl
  refine ⟨fun m hm2 hmn ↦ ?_, ?_⟩
  · have h_eq := h_id_sub_ev.iteratedDeriv_eq m
    have hc_eq : Complex.taylorCoeffZero (fun w ↦ w - g w) m =
        Complex.taylorCoeffZero (fun w ↦ g w ^ n * ψ (g w)) m := by
      simp only [Complex.taylorCoeffZero_def, h_eq]
    rw [hid_sub_coeff m hm2, h_prod_lt m hmn, neg_eq_zero] at hc_eq
    exact hc_eq
  · have h_eq := h_id_sub_ev.iteratedDeriv_eq n
    have hc_eq : Complex.taylorCoeffZero (fun w ↦ w - g w) n =
        Complex.taylorCoeffZero (fun w ↦ g w ^ n * ψ (g w)) n := by
      simp only [Complex.taylorCoeffZero_def, h_eq]
    rw [hid_sub_coeff n hn, h_prod_n] at hc_eq
    exact neg_eq_iff_eq_neg.mp hc_eq

/-- If `f ∈ Complex.IsBiUnivalent` has vanishing Taylor coefficients `a_m = 0` for `2 ≤ m < n`
(`n ≥ 2`), then its inverse `g = Complex.biUnivalentInv f` satisfies `b_m = 0` (`2 ≤ m < n`) and
`b_n = -a_n` (`main.tex:538`). -/
theorem taylorCoeffZero_biUnivalentInv_eq_neg_of_lt {f : ℂ → ℂ} (hf : Complex.IsBiUnivalent f)
    {n : ℕ} (hn : 2 ≤ n) (hzero : ∀ m : ℕ, 2 ≤ m → m < n → Complex.taylorCoeffZero f m = 0) :
    (∀ m : ℕ, 2 ≤ m → m < n → Complex.taylorCoeffZero (Complex.biUnivalentInv f) m = 0) ∧
      Complex.taylorCoeffZero (Complex.biUnivalentInv f) n = -Complex.taylorCoeffZero f n :=
  taylorCoeffZero_localInv_eq_neg_of_lt hf.isNormalizedAnalytic
    hf.isLocalInverseAtZero_biUnivalentInv hn hzero

private lemma taylorCoeffZero_prod_vanishing {p q : ℂ → ℂ} (hp : AnalyticAt ℂ p 0)
    (hq : AnalyticAt ℂ q 0) (hp0 : p 0 = 0) (hq0 : q 0 = 0) {m : ℕ}
    (hpz : ∀ k, 1 ≤ k → k < m → Complex.taylorCoeffZero p k = 0) :
    Complex.taylorCoeffZero (fun z ↦ p z * q z) m = 0 := by
  rw [Complex.taylorCoeffZero_mul_of_analyticAt hp hq m]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Complex.taylorCoeffZero_zero, hp0, zero_mul]
  · rcases eq_or_lt_of_le hkm with rfl | hlt
    · rw [Nat.sub_self, Complex.taylorCoeffZero_zero, hq0, mul_zero]
    · rw [hpz k (Nat.pos_of_ne_zero hk0) hlt, zero_mul]

/-- Subordination cancellation lemma for `fibGen ∘ u` (`main.tex:504-537`): if
`F = fibGen ∘ u` on `Metric.ball (0 : ℂ) 1` for a Schwarz map `u` and all Taylor coefficients of
`F` of order `1 ≤ m < N` vanish, then `Complex.taylorCoeffZero u m = 0` for `1 ≤ m < N` and
`Complex.taylorCoeffZero F N = (Real.goldenConj : ℂ) * Complex.taylorCoeffZero u N`. -/
theorem taylorCoeffZero_subord_fibGen_of_lt {F u : ℂ → ℂ} (hu : Complex.IsSchwarzMap u)
    (heq : Set.EqOn F (fibGen ∘ u) (Metric.ball 0 1)) {N : ℕ} (hN : 1 ≤ N)
    (hzero : ∀ m : ℕ, 1 ≤ m → m < N → Complex.taylorCoeffZero F m = 0) :
    (∀ m : ℕ, 1 ≤ m → m < N → Complex.taylorCoeffZero u m = 0) ∧
      Complex.taylorCoeffZero F N = (Real.goldenConj : ℂ) * Complex.taylorCoeffZero u N := by
  let G : ℂ → ℂ := fun z ↦ fibGen (u z) - 1
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_zero_of_diff hu.differentiableOn
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    (differentiableOn_fibGen.comp hu.differentiableOn hu.mapsTo).sub (differentiableOn_const 1)
  have hG_an : AnalyticAt ℂ G 0 := analyticAt_zero_of_diff hG_diff
  have hu0 : u 0 = 0 := hu.map_zero
  have hG0 : G 0 = 0 := by simp [G, hu0]
  have hG_coeff : ∀ k : ℕ, 1 ≤ k → Complex.taylorCoeffZero G k = Complex.taylorCoeffZero F k := by
    intro k hk
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
      (differentiableOn_fibGen.comp hu.differentiableOn hu.mapsTo).congr heq
    have hGF : Set.EqOn G (fun z ↦ F z - 1) (Metric.ball 0 1) := fun z hz ↦ by
      simp only [G]
      rw [← Function.comp_apply (f := fibGen) (g := u), ← heq hz]
    rw [Complex.taylorCoeffZero_congr_ball hGF k, Complex.taylorCoeffZero_def]
    have hcd : ContDiffAt ℂ k F 0 := (analyticAt_zero_of_diff hF_diff).contDiffAt
    change iteratedDeriv k (F - fun _ ↦ (1 : ℂ)) 0 / (k.factorial : ℂ) = _
    rw [iteratedDeriv_sub hcd analyticAt_const.contDiffAt, iteratedDeriv_const,
      ite_eq_right (fun h ↦ absurd h (by omega)), sub_zero]
    rfl
  let τ : ℂ := (Real.goldenConj : ℂ)
  have hτ_ne : τ ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenConj_ne_zero
  have hG_id : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      G z = τ * u z + 2 * τ ^ 2 * (u z ^ 2) + τ * (u z * G z) + τ ^ 2 * (u z ^ 2 * G z) := by
    intro z hz
    have hden := fibGenDenom_ne_zero (hu.mapsTo hz)
    have hfg : fibGen (u z) =
        (1 + τ ^ 2 * u z ^ 2) / (1 - τ * u z - τ ^ 2 * u z ^ 2) := fibGen_apply (u z)
    have hmul : fibGen (u z) * (1 - τ * u z - τ ^ 2 * u z ^ 2) = 1 + τ ^ 2 * u z ^ 2 := by
      rw [hfg, div_mul_cancel₀ _ hden]
    dsimp only [G]
    linear_combination hmul
  have hu2_an : AnalyticAt ℂ (fun z ↦ u z ^ 2) 0 := hu_an.pow 2
  have huG_an : AnalyticAt ℂ (fun z ↦ u z * G z) 0 := hu_an.mul hG_an
  have hu2G_an : AnalyticAt ℂ (fun z ↦ u z ^ 2 * G z) 0 := hu2_an.mul hG_an
  have hG_step : ∀ m : ℕ,
      (∀ k, 1 ≤ k → k < m → Complex.taylorCoeffZero u k = 0) →
      Complex.taylorCoeffZero G m = τ * Complex.taylorCoeffZero u m := by
    intro m hm_u
    have hev : G =ᶠ[𝓝 (0 : ℂ)] fun z ↦
        τ * u z + 2 * τ ^ 2 * (u z ^ 2) + τ * (u z * G z) + τ ^ 2 * (u z ^ 2 * G z) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hG_id
    have hc_u2 : Complex.taylorCoeffZero (fun z ↦ u z ^ 2) m = 0 := by
      have hsq : (fun z ↦ u z ^ 2) = fun z ↦ u z * u z := by ext z; exact sq (u z)
      rw [hsq]
      exact taylorCoeffZero_prod_vanishing hu_an hu_an hu0 hu0 hm_u
    have hc_uG : Complex.taylorCoeffZero (fun z ↦ u z * G z) m = 0 :=
      taylorCoeffZero_prod_vanishing hu_an hG_an hu0 hG0 hm_u
    have hc_u2G : Complex.taylorCoeffZero (fun z ↦ u z ^ 2 * G z) m = 0 := by
      refine taylorCoeffZero_prod_vanishing hu2_an hG_an (by simp [hu0]) hG0 fun k hk1 hkm ↦ ?_
      have hsq : (fun z ↦ u z ^ 2) = fun z ↦ u z * u z := by ext z; exact sq (u z)
      rw [hsq]
      exact taylorCoeffZero_prod_vanishing hu_an hu_an hu0 hu0 fun j hj1 hjk ↦
        hm_u j hj1 (hjk.trans hkm)
    have hrhs_cd1 : ContDiffAt ℂ m (fun z ↦ τ * u z) 0 := (analyticAt_const.mul hu_an).contDiffAt
    have hrhs_cd2 : ContDiffAt ℂ m (fun z ↦ 2 * τ ^ 2 * u z ^ 2) 0 :=
      (analyticAt_const.mul hu2_an).contDiffAt
    have hrhs_cd3 : ContDiffAt ℂ m (fun z ↦ τ * (u z * G z)) 0 :=
      (analyticAt_const.mul huG_an).contDiffAt
    have hrhs_cd4 : ContDiffAt ℂ m (fun z ↦ τ ^ 2 * (u z ^ 2 * G z)) 0 :=
      (analyticAt_const.mul hu2G_an).contDiffAt
    have hc_const_mul : ∀ (c : ℂ) (q : ℂ → ℂ),
        Complex.taylorCoeffZero (fun z ↦ c * q z) m = c * Complex.taylorCoeffZero q m := by
      intro c q
      rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def,
        iteratedDeriv_const_mul_field, mul_div_assoc]
    have hadd12 : iteratedDeriv m (fun z ↦ τ * u z + 2 * τ ^ 2 * (u z ^ 2)) 0 =
        iteratedDeriv m (fun z ↦ τ * u z) 0 +
          iteratedDeriv m (fun z ↦ 2 * τ ^ 2 * (u z ^ 2)) 0 :=
      iteratedDeriv_add hrhs_cd1 hrhs_cd2
    have hadd123 : iteratedDeriv m
          (fun z ↦ τ * u z + 2 * τ ^ 2 * (u z ^ 2) + τ * (u z * G z)) 0 =
        iteratedDeriv m (fun z ↦ τ * u z + 2 * τ ^ 2 * (u z ^ 2)) 0 +
          iteratedDeriv m (fun z ↦ τ * (u z * G z)) 0 :=
      iteratedDeriv_add (hrhs_cd1.add hrhs_cd2) hrhs_cd3
    have hadd1234 : iteratedDeriv m
          (fun z ↦ τ * u z + 2 * τ ^ 2 * (u z ^ 2) + τ * (u z * G z) +
            τ ^ 2 * (u z ^ 2 * G z)) 0 =
        iteratedDeriv m (fun z ↦ τ * u z + 2 * τ ^ 2 * (u z ^ 2) + τ * (u z * G z)) 0 +
          iteratedDeriv m (fun z ↦ τ ^ 2 * (u z ^ 2 * G z)) 0 :=
      iteratedDeriv_add ((hrhs_cd1.add hrhs_cd2).add hrhs_cd3) hrhs_cd4
    rw [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq m, hadd1234, hadd123, hadd12,
      add_div, add_div, add_div]
    change Complex.taylorCoeffZero (fun z ↦ τ * u z) m +
        Complex.taylorCoeffZero (fun z ↦ 2 * τ ^ 2 * u z ^ 2) m +
        Complex.taylorCoeffZero (fun z ↦ τ * (u z * G z)) m +
        Complex.taylorCoeffZero (fun z ↦ τ ^ 2 * (u z ^ 2 * G z)) m = _
    rw [hc_const_mul, hc_const_mul, hc_const_mul, hc_const_mul, hc_u2, hc_uG, hc_u2G]
    ring
  have hu_lt : ∀ m : ℕ, 1 ≤ m → m < N → Complex.taylorCoeffZero u m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro hm1 hmN
      have hG_m := hG_step m fun k hk1 hkm ↦ ihm k hkm hk1 (hkm.trans hmN)
      rw [hG_coeff m hm1, hzero m hm1 hmN] at hG_m
      exact (mul_eq_zero.mp hG_m.symm).resolve_left hτ_ne
  refine ⟨hu_lt, ?_⟩
  rw [← hG_coeff N hN]
  exact hG_step N hu_lt

/-- Equations `(8)` and `(9)` (–, `main.tex:540-547`): under the
vanishing hypotheses of Theorem 7, there exist Schwarz maps `t_map` and `s_map` realizing the
leading `n`-th coefficient identities. -/
theorem tremblayFibClass_eq_n_of_lt {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) {n : ℕ} (hn : 3 ≤ n)
    (hzero : ∀ m : ℕ, 2 ≤ m → m ≤ n - 1 → Complex.taylorCoeffZero f m = 0) :
    ∃ t_map s_map : ℂ → ℂ,
      Complex.IsSchwarzMap t_map ∧ Complex.IsSchwarzMap s_map ∧
        ((Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
            (Real.Gamma (μ + 1) * Real.Gamma (n + ρ)) : ℂ) *
            ((n : ℂ) / γ) * Complex.taylorCoeffZero f n =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map (n - 1) ∧
        -(((Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
            (Real.Gamma (μ + 1) * Real.Gamma (n + ρ)) : ℂ) *
            ((n : ℂ) / γ) * Complex.taylorCoeffZero f n) =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero s_map (n - 1) := by
  have hμ0 := hf.mu_pos
  have hμ1 := hf.mu_le_one
  have hρ0 := hf.rho_pos
  have hγ := hf.gamma_ne_zero
  have hf_bi := hf.isBiUnivalent
  have hg_bi := hf_bi.isBiUnivalent_biUnivalentInv
  obtain ⟨t_map, ht_sch, ht_eq⟩ := Complex.isSubordinate_iff.mp hf.subord_left
  obtain ⟨s_map, hs_sch, hs_eq⟩ := Complex.isSubordinate_iff.mp hf.subord_right
  have ht_sub : ∀ m : ℕ, 1 ≤ m → m < n - 1 →
      Complex.taylorCoeffZero (tremblaySubordFun μ ρ γ f) m = 0 := by
    intro m hm1 hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
    rw [Nat.add_comm 1 k,
      taylorCoeffZero_tremblaySubordFun_succ hμ0 hμ1 hρ0 γ
        hf_bi.isNormalizedAnalytic.differentiableOn]
    rw [hzero (k + 2) (by omega) (by omega), mul_zero]
  obtain ⟨bg_lt, bg_n⟩ := taylorCoeffZero_biUnivalentInv_eq_neg_of_lt hf_bi (by omega : 2 ≤ n)
    fun m hm2 hmn ↦ hzero m hm2 (by omega)
  have hs_sub : ∀ m : ℕ, 1 ≤ m → m < n - 1 →
      Complex.taylorCoeffZero
        (tremblaySubordFun μ ρ γ (Complex.biUnivalentInv f)) m = 0 := by
    intro m hm1 hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
    rw [Nat.add_comm 1 k,
      taylorCoeffZero_tremblaySubordFun_succ hμ0 hμ1 hρ0 γ
        hg_bi.isNormalizedAnalytic.differentiableOn]
    rw [bg_lt (k + 2) (by omega) (by omega), mul_zero]
  have ht_N := (taylorCoeffZero_subord_fibGen_of_lt ht_sch ht_eq (by omega : 1 ≤ n - 1) ht_sub).2
  have hs_N := (taylorCoeffZero_subord_fibGen_of_lt hs_sch hs_eq (by omega : 1 ≤ n - 1) hs_sub).2
  have hn2 : n - 1 = (n - 2) + 1 := by omega
  have hnc : (n - 2) + 2 = n := by omega
  have hcoeff_R : (n : ℝ) * (ρ / μ) * tremblayCoeff μ ρ n =
      (Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
        (Real.Gamma (μ + 1) * Real.Gamma (n + ρ)) * (n : ℝ) := by
    have hn0 : n ≠ 0 := by omega
    simp only [tremblayCoeff_def, hn0, ↓reduceIte]
    have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ0).ne'
    have hGρ : Real.Gamma ρ ≠ 0 := (Real.Gamma_pos_of_pos hρ0).ne'
    have hGnρ : Real.Gamma ((n : ℝ) + ρ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n + ρ)).ne'
    have hGμ1 : Real.Gamma (μ + 1) = μ * Real.Gamma μ := Real.Gamma_add_one hμ0.ne'
    have hGρ1 : Real.Gamma (ρ + 1) = ρ * Real.Gamma ρ := Real.Gamma_add_one hρ0.ne'
    rw [hGμ1, hGρ1]
    field_simp [hμ0.ne', hρ0.ne', hGμ, hGρ, hGnρ]
  have hcoeff_C :
      γ⁻¹ * ((n : ℂ) * ((ρ : ℂ) / (μ : ℂ)) * (tremblayCoeff μ ρ n : ℂ)) =
        ((Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
          (Real.Gamma (μ + 1) * Real.Gamma (n + ρ)) : ℂ) * ((n : ℂ) / γ) := by
    have hC : ((n : ℝ) * (ρ / μ) * tremblayCoeff μ ρ n : ℂ) =
        ((Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
          (Real.Gamma (μ + 1) * Real.Gamma (n + ρ)) * (n : ℝ) : ℂ) := by
      exact_mod_cast hcoeff_R
    push_cast at hC ⊢
    calc
      γ⁻¹ * ((n : ℂ) * ((ρ : ℂ) / (μ : ℂ)) * (tremblayCoeff μ ρ n : ℂ))
          = γ⁻¹ * (((Real.Gamma (ρ + 1) * Real.Gamma ((n : ℝ) + μ)) /
              (Real.Gamma (μ + 1) * Real.Gamma ((n : ℝ) + ρ))) * (n : ℂ)) := by
            rw [hC]
      _ = ((Real.Gamma (ρ + 1) * Real.Gamma ((n : ℝ) + μ)) /
            (Real.Gamma (μ + 1) * Real.Gamma ((n : ℝ) + ρ)) : ℂ) * ((n : ℂ) / γ) := by
          rw [div_eq_mul_inv]; ring
  nth_rw 1 [hn2] at ht_N
  rw [taylorCoeffZero_tremblaySubordFun_succ hμ0 hμ1 hρ0 γ
    hf_bi.isNormalizedAnalytic.differentiableOn, hnc, hcoeff_C] at ht_N
  nth_rw 1 [hn2] at hs_N
  rw [taylorCoeffZero_tremblaySubordFun_succ hμ0 hμ1 hρ0 γ
    hg_bi.isNormalizedAnalytic.differentiableOn, hnc, hcoeff_C, bg_n] at hs_N
  refine ⟨t_map, s_map, ht_sch, hs_sch, ht_N, ?_⟩
  simpa [mul_neg, neg_mul] using hs_N

/-- **Theorem 7** (`main.tex:432-446`): for
$f \in \mathfrak{R}_{\Sigma,\gamma}^{\mu,\rho}(\widetilde{\mathfrak{p}})$, if $a_m = 0$ for
$2 \le m \le n - 1$ ($n \ge 3$), then
$|a_n| \le \frac{|\gamma||\tau|\Gamma(\mu+1)\Gamma(n+\rho)}{n\Gamma(\rho+1)\Gamma(n+\mu)}$. -/
theorem norm_taylorCoeffZero_le_of_inTremblayFibClass {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) {n : ℕ} (hn : 3 ≤ n)
    (hzero : ∀ m : ℕ, 2 ≤ m → m ≤ n - 1 → Complex.taylorCoeffZero f m = 0) :
    ‖Complex.taylorCoeffZero f n‖ ≤
      (‖γ‖ * |Real.goldenConj| * Real.Gamma (μ + 1) * Real.Gamma (n + ρ)) /
        ((n : ℝ) * Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) := by
  obtain ⟨t_map, _, ht_sch, _, heq18, _⟩ := tremblayFibClass_eq_n_of_lt hf hn hzero
  have hnorm_eq := congrArg norm heq18
  have ht_le : ‖Complex.taylorCoeffZero t_map (n - 1)‖ ≤ 1 :=
    ht_sch.norm_taylorCoeffZero_le_one (n - 1)
  have hμ0 := hf.mu_pos
  have hρ0 := hf.rho_pos
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hf.gamma_ne_zero
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hGμ1_pos : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hGρ1_pos : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hGnμ_pos : 0 < Real.Gamma ((n : ℝ) + μ) := Real.Gamma_pos_of_pos (by positivity)
  have hGnρ_pos : 0 < Real.Gamma ((n : ℝ) + ρ) := Real.Gamma_pos_of_pos (by positivity)
  have hLHS :
      ‖(Real.Gamma (ρ + 1) * Real.Gamma ((n : ℝ) + μ) : ℂ) /
          (Real.Gamma (μ + 1) * Real.Gamma ((n : ℝ) + ρ)) *
          ((n : ℂ) / γ) * Complex.taylorCoeffZero f n‖ =
        ((Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
          (Real.Gamma (μ + 1) * Real.Gamma (n + ρ))) *
          ((n : ℝ) / ‖γ‖) * ‖Complex.taylorCoeffZero f n‖ := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hGρ1_pos.le, Real.norm_of_nonneg hGnμ_pos.le,
      Real.norm_of_nonneg hGμ1_pos.le, Real.norm_of_nonneg hGnρ_pos.le,
      norm_div, Complex.norm_natCast]
  have hRHS : ‖(Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map (n - 1)‖ =
      |Real.goldenConj| * ‖Complex.taylorCoeffZero t_map (n - 1)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hLHS, hRHS] at hnorm_eq
  have hbound :
      ((Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
        (Real.Gamma (μ + 1) * Real.Gamma (n + ρ))) *
        ((n : ℝ) / ‖γ‖) * ‖Complex.taylorCoeffZero f n‖ ≤ |Real.goldenConj| := by
    rw [hnorm_eq]
    exact mul_le_of_le_one_right (abs_nonneg _) ht_le
  have hcoeff_pos : 0 < ((Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
      (Real.Gamma (μ + 1) * Real.Gamma (n + ρ))) * ((n : ℝ) / ‖γ‖) := by positivity
  calc
    ‖Complex.taylorCoeffZero f n‖
        ≤ |Real.goldenConj| /
            (((Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) /
              (Real.Gamma (μ + 1) * Real.Gamma (n + ρ))) * ((n : ℝ) / ‖γ‖)) :=
          (le_div_iff₀' hcoeff_pos).mpr hbound
    _ = (‖γ‖ * |Real.goldenConj| * Real.Gamma (μ + 1) * Real.Gamma (n + ρ)) /
          ((n : ℝ) * Real.Gamma (ρ + 1) * Real.Gamma (n + μ)) := by
        field_simp [hγ_pos.ne', hn_pos.ne', hGμ1_pos.ne', hGρ1_pos.ne', hGnμ_pos.ne',
          hGnρ_pos.ne']

/-- **Corollary 8** (`main.tex:557-570`): for
$f \in \mathfrak{R}_{\Sigma,\gamma}(\widetilde{\mathfrak{p}})$, if $a_m = 0$ for
$2 \le m \le n - 1$ ($n \ge 3$), then $|a_n| \le \frac{|\gamma||\tau|}{n}$. -/
theorem norm_taylorCoeffZero_le_of_inComplexOrderFibClass {γ : ℂ} {f : ℂ → ℂ}
    (hf : InComplexOrderFibClass γ f) {n : ℕ} (hn : 3 ≤ n)
    (hzero : ∀ m : ℕ, 2 ≤ m → m ≤ n - 1 → Complex.taylorCoeffZero f m = 0) :
    ‖Complex.taylorCoeffZero f n‖ ≤ (‖γ‖ * |Real.goldenConj|) / (n : ℝ) := by
  have h := norm_taylorCoeffZero_le_of_inTremblayFibClass
    (inComplexOrderFibClass_iff_inTremblayFibClass.mp hf) hn hzero
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hG2 : Real.Gamma ((1 : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGn : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  refine h.trans_eq ?_
  field_simp [hn_pos.ne', hG2, hGn]

/-- **Corollary 9** (`main.tex:572-579`): for
$f \in \mathfrak{R}_{\Sigma}(\widetilde{\mathfrak{p}})$, if $a_m = 0$ for $2 \le m \le n - 1$
($n \ge 3$), then $|a_n| \le \frac{|\tau|}{n}$. -/
theorem norm_taylorCoeffZero_le_of_inBiUnivalentFibClass {f : ℂ → ℂ}
    (hf : InBiUnivalentFibClass f) {n : ℕ} (hn : 3 ≤ n)
    (hzero : ∀ m : ℕ, 2 ≤ m → m ≤ n - 1 → Complex.taylorCoeffZero f m = 0) :
    ‖Complex.taylorCoeffZero f n‖ ≤ |Real.goldenConj| / (n : ℝ) := by
  have h := norm_taylorCoeffZero_le_of_inComplexOrderFibClass
    (inBiUnivalentFibClass_iff_inComplexOrderFibClass.mp hf) hn hzero
  simpa using h

end Papers.arxiv_1901_07367
