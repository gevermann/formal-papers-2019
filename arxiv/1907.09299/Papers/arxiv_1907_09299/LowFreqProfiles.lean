module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09299.Moments
public import Papers.arxiv_1907_09299.WaveKernels

import Mathlib.Analysis.Calculus.Taylor

/-!
# Low-Frequency Auxiliary Functions and Asymptotic Profiles

Low-frequency phase correction $\phi(a)$, auxiliary kernels $L_0, L_1$, Taylor expansion terms
$\mathcal{L}_0^k, \mathcal{L}_1^k$, derivative and Lagrange Taylor remainder bounds, and
low-frequency asymptotic profiles $B_j^k, A_j^k$ (along with raw unnormalized counterparts)
from Sections 3 and 5 of `main.tex` (`arXiv:1907.09299`).

## Main declarations

* `odeIterCoeff`, `norm_iteratedDeriv_le_of_hasDerivAt`, `abs_iteratedDeriv_mul_weight_le`,
  `taylor_lagrange_zero`: ODE iterated-derivative and Lagrange Taylor remainder helpers.
* `lowFreqPhi`, `lowFreqAux₀`, `lowFreqAux₁`, `lowFreqTerm₀`, `lowFreqTerm₁`,
  `abs_waveKernel₀_sub_sum_lowFreqTerm₀_le`, `abs_waveKernel₁_sub_sum_lowFreqTerm₁_le`:
  low-frequency kernel expansions and remainder bounds (`(5.3)`).
* `lowFreqProfileB₀`, `lowFreqProfileB₁`, `lowFreqProfileA₀`, `lowFreqProfileA₁` and raw
  counterparts `lowFreqProfileBRaw₀`/`₁`, `lowFreqProfileARaw₀`/`₁`: profile identities, zero-order
  formulas (`lowFreqProfileB₀_zero_eq`, `lowFreqProfileB₁_zero_eq`, `lowFreqProfileBRaw₀_zero_eq`,
  `lowFreqProfileBRaw₁_zero_eq`), and product rearrangements (`lowFreqProfileA₀_eq_sum`,
  `sum_lowFreqTerm₀_mul_sum_momentPoly_eq`).

## Source correspondence & formalization notes

* `main.tex` (`arXiv:1907.09299v1`): Section 3 (319–431),
  Section 5 (633, 1100–1144, 1273).
* Formalization note: line 393 omits the $(2\pi)^{-n/2}$ Fourier prefactor in $m[f]^k$ relative to
  Section 2, Item 4 (line 194); we supply both normalized `lowFreqProfileB₀`/`₁`,
  `lowFreqProfileA₀`/`₁` and literal unnormalized `lowFreqProfileBRaw₀`/`₁`,
  `lowFreqProfileARaw₀`/`₁`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace Real

namespace Papers.arxiv_1907_09299

/-! ### 1. ODE-Chain, Leibniz-Compactness, and Taylor Helpers -/

section ODEChainHelpers

/-- Recursive coefficient polynomials for iterated derivatives of solutions to $f' = T g f$:
$f^{(j)} = (\sum_{p=0}^j T^p c_{j,p}) f$. -/
def odeIterCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (g : ℝ → 𝕜) : ℕ → ℕ → ℝ → 𝕜
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | j + 1, 0, x => deriv (odeIterCoeff g j 0) x
  | j + 1, p + 1, x => deriv (odeIterCoeff g j (p + 1)) x + g x * odeIterCoeff g j p x

/-- Vanishing of `odeIterCoeff g j p` above the diagonal `j < p`. -/
theorem odeIterCoeff_eq_zero_of_lt {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (g : ℝ → 𝕜) : ∀ {j p : ℕ}, j < p → odeIterCoeff g j p = 0
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => by rfl
  | j + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, p + 1, h => by
      ext x
      rw [odeIterCoeff, odeIterCoeff_eq_zero_of_lt g (by omega),
        odeIterCoeff_eq_zero_of_lt g (by omega)]
      simp

/-- Diagonal coefficient `odeIterCoeff g j j x = g x ^ j`. -/
theorem odeIterCoeff_diag {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (g : ℝ → 𝕜) (x : ℝ) : ∀ j : ℕ, odeIterCoeff g j j x = g x ^ j
  | 0 => by simp [odeIterCoeff]
  | j + 1 => by
      have h0 := odeIterCoeff_eq_zero_of_lt g (Nat.lt_succ_self j)
      simp [odeIterCoeff, h0, odeIterCoeff_diag g x j, pow_succ']

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `odeIterCoeff g j p` whenever `g` is smooth on an open set. -/
theorem contDiffOn_odeIterCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {g : ℝ → 𝕜} {s : Set ℝ} (hs : IsOpen s) (hg : ContDiffOn ℝ ⊤ g s) :
    ∀ j p : ℕ, ContDiffOn ℝ ⊤ (odeIterCoeff g j p) s
  | 0, 0 => contDiffOn_const
  | 0, _ + 1 => contDiffOn_const
  | j + 1, 0 => (contDiffOn_odeIterCoeff hs hg j 0).deriv_of_isOpen hs (by simp)
  | j + 1, p + 1 => ((contDiffOn_odeIterCoeff hs hg j (p + 1)).deriv_of_isOpen hs
      (by simp)).add (hg.mul (contDiffOn_odeIterCoeff hs hg j p))

/-- Exact polynomial expansion of `iteratedDeriv j f` for $f' = T g f$ in terms of
`odeIterCoeff`. -/
theorem iteratedDeriv_eq_sum_odeIterCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {g : ℝ → 𝕜} {s : Set ℝ} (hs : IsOpen s) (hg : ContDiffOn ℝ ⊤ g s)
    {T : 𝕜} {f : ℝ → 𝕜} (hf : ∀ x ∈ s, HasDerivAt f (T * g x * f x) x) :
    ∀ (j : ℕ) {x : ℝ}, x ∈ s →
      iteratedDeriv j f x = (∑ p ∈ Finset.range (j + 1), T ^ p * odeIterCoeff g j p x) * f x
  | 0, _, _ => by simp [odeIterCoeff]
  | j + 1, x, hx => by
      have hev : iteratedDeriv j f =ᶠ[𝓝 x]
          fun y ↦ (∑ p ∈ Finset.range (j + 1), T ^ p * odeIterCoeff g j p y) * f y := by
        filter_upwards [hs.mem_nhds hx] with y hy
        exact iteratedDeriv_eq_sum_odeIterCoeff hs hg hf j hy
      have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.range (j + 1)) ↦
        (((contDiffOn_odeIterCoeff hs hg j p).contDiffAt (hs.mem_nhds hx)).differentiableAt
          (by simp) |>.hasDerivAt).const_mul (T ^ p)
      have hprod := hsum.mul (hf x hx)
      rw [iteratedDeriv_succ, hev.deriv_eq, show (fun y ↦ (∑ p ∈ Finset.range (j + 1),
        T ^ p * odeIterCoeff g j p y) * f y) = (fun y ↦ ∑ p ∈ Finset.range (j + 1),
        T ^ p * odeIterCoeff g j p y) * f from rfl, hprod.deriv]
      have hzero : deriv (odeIterCoeff g j (j + 1)) x = 0 := by
        rw [odeIterCoeff_eq_zero_of_lt g (Nat.lt_succ_self j)]; simp
      have h1 := Finset.sum_range_succ' (fun p ↦ T ^ p * deriv (odeIterCoeff g j p) x) (j + 1)
      rw [pow_zero, one_mul, Finset.sum_range_succ, hzero, mul_zero, add_zero] at h1
      have hsplit : ∑ p ∈ Finset.range (j + 2), T ^ p * odeIterCoeff g (j + 1) p x =
          (∑ p ∈ Finset.range (j + 1), T ^ p * deriv (odeIterCoeff g j p) x) +
            (∑ p ∈ Finset.range (j + 1), T ^ p * odeIterCoeff g j p x) * (T * g x) := by
        rw [Finset.sum_range_succ' _ (j + 1)]
        simp only [odeIterCoeff, pow_zero, one_mul, mul_add, Finset.sum_add_distrib]
        rw [add_right_comm, h1, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [pow_succ]; ring
      rw [hsplit]; ring

/-- Compactness bound for iterated derivatives of solutions to $f' = T g f$ using
`odeIterCoeff`. -/
theorem norm_iteratedDeriv_le_of_hasDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {g : ℝ → 𝕜} {s K : Set ℝ} (hs : IsOpen s) (hg : ContDiffOn ℝ ⊤ g s)
    (hK : IsCompact K) (hKs : K ⊆ s) (j : ℕ) :
    ∃ C > 0, ∀ {T : 𝕜} {f : ℝ → 𝕜}, (∀ x ∈ s, HasDerivAt f (T * g x * f x) x) →
      ∀ x ∈ K, ‖iteratedDeriv j f x‖ ≤ ‖f x‖ * C * ∑ p ∈ Finset.range (j + 1), ‖T‖ ^ p := by
  choose C hC using fun p ↦ hK.exists_bound_of_continuousOn
    ((contDiffOn_odeIterCoeff hs hg j p).continuousOn.mono hKs)
  let M : ℝ := max 1 (∑ p ∈ Finset.range (j + 1), max (C p) 0)
  refine ⟨M, by positivity, fun {T f} hf x hx ↦ ?_⟩
  rw [iteratedDeriv_eq_sum_odeIterCoeff hs hg hf j (hKs hx), norm_mul]
  have hsum : ‖∑ p ∈ Finset.range (j + 1), T ^ p * odeIterCoeff g j p x‖ ≤
      M * ∑ p ∈ Finset.range (j + 1), ‖T‖ ^ p := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp ↦ ?_).trans
      (by rw [← Finset.sum_mul, mul_comm]))
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (((hC p x hx).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) hp).trans (le_max_right _ _)))
      (pow_nonneg (norm_nonneg T) p)
  exact (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)).trans_eq (by ring)

private lemma iteratedDeriv_clm_of_contDiffOn (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ⊤ f s) : ∀ (j : ℕ) {x : ℝ}, x ∈ s →
      iteratedDeriv j (fun t ↦ L (f t)) x = L (iteratedDeriv j f x)
  | 0, _, _ => by simp
  | j + 1, x, hx => by
      have hev : iteratedDeriv j (fun t ↦ L (f t)) =ᶠ[𝓝 x]
          fun t ↦ L (iteratedDeriv j f t) := by
        filter_upwards [hs.mem_nhds hx] with y hy
        exact iteratedDeriv_clm_of_contDiffOn L hs hf j hy
      have hd : DifferentiableAt ℝ (iteratedDeriv j f) x :=
        ((hf.differentiableOn_iteratedDerivWithin (m := j) (by simp)
          hs.uniqueDiffOn x hx).differentiableAt (hs.mem_nhds hx)).congr_of_eventuallyEq <| by
          filter_upwards [hs.mem_nhds hx] with y hy
          exact (iteratedDerivWithin_of_isOpen hs hy).symm
      rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
      exact (L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

/-- Leibniz-compactness bound for `iteratedDeriv j (w * h)` on a compact set `K ⊆ s`. -/
theorem abs_iteratedDeriv_mul_weight_le {w : ℝ → ℝ} {s K : Set ℝ}
    (hs : IsOpen s) (hw : ContDiffOn ℝ ⊤ w s) (hK : IsCompact K) (hKs : K ⊆ s)
    {Cfun : ℕ → ℝ} (hCpos : ∀ m, 0 < Cfun m) (j : ℕ) :
    ∃ C > 0, ∀ {h : ℝ → ℝ} {S E : ℝ}, ContDiffOn ℝ ⊤ h s → 0 ≤ S → 0 ≤ E →
      (∀ m ≤ j, ∀ x ∈ K, |iteratedDeriv m h x| ≤ Cfun m * E * ∑ p ∈ Finset.range (m + 1), S ^ p) →
      ∀ x ∈ K, |iteratedDeriv j (fun y ↦ w y * h y) x| ≤
        C * E * ∑ p ∈ Finset.range (j + 1), S ^ p := by
  choose M hM using fun m ↦ hK.exists_bound_of_continuousOn
    (((hw.continuousOn_iteratedDerivWithin (m := m) (by simp) hs.uniqueDiffOn).mono hKs).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen hs (hKs hx)).symm)
  let C : ℝ := max 1 (∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * max (M m) 0 * Cfun (j - m))
  refine ⟨C, by positivity, fun {h S E} hh hS hE hbd x hx ↦ ?_⟩
  rw [show (fun y ↦ w y * h y) = w * h from rfl,
    iteratedDeriv_mul ((hw.contDiffAt (hs.mem_nhds (hKs hx))).of_le (by simp))
      ((hh.contDiffAt (hs.mem_nhds (hKs hx))).of_le (by simp))]
  have hsum_nn : 0 ≤ E * ∑ p ∈ Finset.range (j + 1), S ^ p :=
    mul_nonneg hE (Finset.sum_nonneg fun p _ ↦ pow_nonneg hS p)
  have hterm : ∑ m ∈ Finset.range (j + 1), |(j.choose m : ℝ) * iteratedDeriv m w x *
      iteratedDeriv (j - m) h x| ≤ (∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) *
        max (M m) 0 * Cfun (j - m)) * (E * ∑ p ∈ Finset.range (j + 1), S ^ p) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_; rw [abs_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((hM m x hx).trans (le_max_left (M m) 0))
      (Nat.cast_nonneg _)) ((hbd (j - m) (Nat.sub_le _ _) x hx).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le j m))) fun p _ _ ↦ pow_nonneg hS p)
          (mul_nonneg (hCpos _).le hE))) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((hterm.trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) hsum_nn)).trans_eq (by ring))

/-- Lagrange form of the Taylor remainder around `0` on an open interval `s` containing `[0, x]`. -/
theorem taylor_lagrange_zero {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ⊤ f s) (h0 : (0 : ℝ) ∈ s) {x : ℝ} (hx0 : 0 < x)
    (hxs : Set.Icc (0 : ℝ) x ⊆ s) (k : ℕ) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f x - ∑ p ∈ Finset.range (k + 1), ((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p f 0) * x ^ p =
        ((Nat.factorial (k + 1) : ℝ)⁻¹ * iteratedDeriv (k + 1) f (θ * x)) * x ^ (k + 1) := by
  obtain ⟨y, hy, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := x) (x₀ := 0)
    (n := k) hx0.ne (by rw [Set.uIcc_of_le hx0.le]; exact (hf.mono hxs).of_le (by simp))
  have hy' : y ∈ Set.Ioo 0 x := by rwa [Set.uIoo_of_lt hx0] at hy
  have hsum : taylorWithinEval f k (Set.uIcc 0 x) 0 x = ∑ p ∈ Finset.range (k + 1),
      ((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p f 0) * x ^ p := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx0.ne)
      ((hf.contDiffAt (hs.mem_nhds h0)).of_le (by simp)) Set.left_mem_uIcc, sub_zero, smul_eq_mul]
    ring
  refine ⟨y / x, ⟨div_pos hy'.1 hx0, (div_lt_one hx0).mpr hy'.2⟩, ?_⟩
  rw [← hsum, hrem, div_mul_cancel₀ y hx0.ne', sub_zero]; ring

private lemma exists_bound_exp_quarter_sum (k : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → Real.exp (-(1 / 2 : ℝ) * x) * ∑ p ∈ Finset.range (k + 1), x ^ p ≤
      C * Real.exp (-(1 / 4 : ℝ) * x) := by
  have hpow : ∀ p : ℕ, ∃ M > 0, ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-(1 / 4 : ℝ) * x) ≤ M := by
    intro p; cases p with
    | zero => refine ⟨1, one_pos, fun x hx ↦ ?_⟩; rw [pow_zero, one_mul]
              exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hx)
    | succ m =>
        let q := m + 1; have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        refine ⟨(4 * (q : ℝ)) ^ q, by positivity, fun x hx ↦ ?_⟩
        have h2 := pow_le_pow_left₀ (div_nonneg hx (by positivity : 0 ≤ 4 * (q : ℝ)))
          (by linarith [Real.add_one_le_exp (x / (4 * (q : ℝ)))] :
            x / (4 * (q : ℝ)) ≤ Real.exp (x / (4 * (q : ℝ)))) q
        rw [← Real.exp_nat_mul, div_pow, show (q : ℝ) * (x / (4 * (q : ℝ))) = (1 / 4 : ℝ) * x by
          field_simp [hq]] at h2
        have h3 : x ^ q / (4 * (q : ℝ)) ^ q * Real.exp (-(1 / 4 : ℝ) * x) ≤ 1 :=
          (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq
            (by rw [← Real.exp_add]; simp)
        calc x ^ q * Real.exp (-(1 / 4 : ℝ) * x)
            = (4 * (q : ℝ)) ^ q * (x ^ q / (4 * (q : ℝ)) ^ q * Real.exp (-(1 / 4 : ℝ) * x)) := by
                field_simp [hq]
          _ ≤ (4 * (q : ℝ)) ^ q * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := mul_one _
  choose M hM using hpow
  refine ⟨∑ p ∈ Finset.range (k + 1), M p, Finset.sum_pos (fun p _ ↦ (hM p).1)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩, fun x hx ↦ ?_⟩
  rw [show Real.exp (-(1 / 2 : ℝ) * x) = Real.exp (-(1 / 4 : ℝ) * x) *
    Real.exp (-(1 / 4 : ℝ) * x) by rw [← Real.exp_add]; congr 1; ring, mul_assoc, Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ by
    rw [mul_comm]; exact (hM p).2 x hx) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

end ODEChainHelpers

/-! ### 2. Low-Frequency Auxiliary Functions and Taylor Expansions -/

section LowFrequencyAux

/-- Low-frequency phase correction $\phi(a) = \frac{a}{4 + 2\sqrt{4 - a^2}}$. -/
def lowFreqPhi (a : ℝ) : ℝ := a / (4 + 2 * Real.sqrt (4 - a ^ 2))

/-- Unfolding identity for `lowFreqPhi`. -/
theorem lowFreqPhi_def (a : ℝ) : lowFreqPhi a = a / (4 + 2 * Real.sqrt (4 - a ^ 2)) := by rfl

@[simp] theorem lowFreqPhi_zero : lowFreqPhi 0 = 0 := by simp [lowFreqPhi_def]

/-- Boundary value `lowFreqPhi 2 = 1 / 2`. -/
theorem lowFreqPhi_two : lowFreqPhi 2 = 1 / 2 := by rw [lowFreqPhi_def]; norm_num

private lemma four_sub_sq_pos {a : ℝ} (ha : a ∈ Set.Ioo (-2 : ℝ) 2) : 0 < 4 - a ^ 2 := by
  nlinarith [ha.1, ha.2]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `lowFreqPhi` on `(-2, 2)`. -/
theorem contDiffOn_lowFreqPhi : ContDiffOn ℝ ⊤ lowFreqPhi (Set.Ioo (-2) 2) :=
  contDiffOn_id.div (contDiffOn_const.add (contDiffOn_const.mul
    ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun _ ha ↦
      (four_sub_sq_pos ha).ne'))) fun _ _ ↦ by positivity

private lemma lowFreqPhase_eq {n : ℕ} (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ^ 6 ≤ 4) :
    t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi (‖ξ‖ ^ 3) = t * Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2 := by
  have hden : 4 + 2 * Real.sqrt (4 - (‖ξ‖ ^ 3) ^ 2) ≠ 0 := by positivity
  have hsq : Real.sqrt (4 - (‖ξ‖ ^ 3) ^ 2) ^ 2 = 4 - (‖ξ‖ ^ 3) ^ 2 :=
    Real.sq_sqrt (by nlinarith [show (‖ξ‖ ^ 3) ^ 2 = ‖ξ‖ ^ 6 by ring])
  have h1 : 1 - ‖ξ‖ ^ 3 * lowFreqPhi (‖ξ‖ ^ 3) = Real.sqrt (4 - (‖ξ‖ ^ 3) ^ 2) / 2 := by
    rw [lowFreqPhi_def, show 1 - ‖ξ‖ ^ 3 * (‖ξ‖ ^ 3 / (4 + 2 * Real.sqrt (4 - (‖ξ‖ ^ 3) ^ 2))) =
      (4 + 2 * Real.sqrt (4 - (‖ξ‖ ^ 3) ^ 2) - (‖ξ‖ ^ 3) ^ 2) /
        (4 + 2 * Real.sqrt (4 - (‖ξ‖ ^ 3) ^ 2)) by field_simp [hden],
      div_eq_div_iff hden (by norm_num)]; nlinarith
  have h2 : ‖ξ‖ * Real.sqrt (4 - (‖ξ‖ ^ 3) ^ 2) = Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq (norm_nonneg ξ)]
    rw [← Real.sqrt_mul (sq_nonneg _) _]; congr 1; ring
  calc t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi (‖ξ‖ ^ 3)
      = t * ‖ξ‖ * (1 - ‖ξ‖ ^ 3 * lowFreqPhi (‖ξ‖ ^ 3)) := by ring
    _ = t * Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2 := by rw [h1, ← h2]; ring

variable {n : ℕ}

/-- Low-frequency cosine kernel $L_0(t, \xi, a) = \cos(t\|\xi\| - t\|\xi\|^4 \phi(a))$. -/
def lowFreqAux₀ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (a : ℝ) : ℝ :=
  Real.cos (t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi a)

/-- Low-frequency sine kernel
$L_1(t, \xi, a) = \sin(t\|\xi\| - t\|\xi\|^4 \phi(a)) / (\|\xi\|\sqrt{4 - a^2}/2)$. -/
def lowFreqAux₁ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (a : ℝ) : ℝ :=
  Real.sin (t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi a) / (‖ξ‖ * Real.sqrt (4 - a ^ 2) / 2)

/-- Unfolding identity for `lowFreqAux₀`. -/
theorem lowFreqAux₀_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    lowFreqAux₀ t ξ a = Real.cos (t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi a) := by rfl

/-- Unfolding identity for `lowFreqAux₁`. -/
theorem lowFreqAux₁_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (a : ℝ) : lowFreqAux₁ t ξ a =
    Real.sin (t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi a) / (‖ξ‖ * Real.sqrt (4 - a ^ 2) / 2) := by rfl

@[simp] theorem lowFreqAux₀_zero_a (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqAux₀ t ξ 0 = Real.cos (t * ‖ξ‖) := by simp [lowFreqAux₀_def]

@[simp] theorem lowFreqAux₁_zero_a (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqAux₁ t ξ 0 = Real.sin (t * ‖ξ‖) / ‖ξ‖ := by
  simp only [lowFreqAux₁_def, lowFreqPhi_zero, mul_zero, sub_zero, sq]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; ring

/-- Representation `E₀(t, ξ) = exp(-t ‖ξ‖⁴ / 2) L₀(t, ξ, ‖ξ‖³)` for `‖ξ‖ ^ 6 ≤ 4`. -/
theorem waveKernel₀_eq_exp_mul_lowFreqAux₀ (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ^ 6 ≤ 4) :
    waveKernel₀ t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * lowFreqAux₀ t ξ (‖ξ‖ ^ 3) := by
  rw [waveKernel₀_of_le t (by nlinarith [sq_nonneg ‖ξ‖, show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]),
    lowFreqAux₀_def, lowFreqPhase_eq t hξ]

/-- Representation `E₁(t, ξ) = exp(-t ‖ξ‖⁴ / 2) L₁(t, ξ, ‖ξ‖³)` for `ξ ≠ 0` and `‖ξ‖ ^ 6 < 4`. -/
theorem waveKernel₁_eq_exp_mul_lowFreqAux₁ (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ0 : ξ ≠ 0)
    (hξ : ‖ξ‖ ^ 6 < 4) :
    waveKernel₁ t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * lowFreqAux₁ t ξ (‖ξ‖ ^ 3) := by
  have h2pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ0)
  have hsq : ‖ξ‖ * Real.sqrt (4 - (‖ξ‖ ^ 3) ^ 2) = Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq (norm_nonneg ξ)]
    rw [← Real.sqrt_mul (sq_nonneg _) _]; congr 1; ring
  rw [waveKernel₁_of_lt t (by nlinarith [show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]),
    lowFreqAux₁_def, lowFreqPhase_eq t hξ.le, mul_div_assoc, hsq]

private lemma contDiffOn_lowFreqPhase (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (fun a : ℝ ↦ t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi a) (Set.Ioo (-2) 2) :=
  contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_lowFreqPhi)

private lemma contDiffOn_lowFreqAux₀ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (lowFreqAux₀ t ξ) (Set.Ioo (-2) 2) :=
  Real.contDiff_cos.comp_contDiffOn (contDiffOn_lowFreqPhase t ξ)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `lowFreqAux₁ t ξ` on `(-2, 2)`. -/
theorem contDiffOn_lowFreqAux₁ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (lowFreqAux₁ t ξ) (Set.Ioo (-2) 2) := by
  by_cases hξ : ξ = 0
  · subst hξ; rw [show lowFreqAux₁ t (0 : EuclideanSpace ℝ (Fin n)) = fun _ ↦ 0 by
      ext a; simp [lowFreqAux₁_def]]; exact contDiffOn_const
  · refine (Real.contDiff_sin.comp_contDiffOn (contDiffOn_lowFreqPhase t ξ)).div
      ((contDiffOn_const.mul ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun _ ha ↦
        (four_sub_sq_pos ha).ne')).div_const 2) fun a ha ↦ ?_
    have := norm_pos_iff.mpr hξ; have := Real.sqrt_pos.mpr (four_sub_sq_pos ha); positivity

/-- $k$-th low-frequency Taylor term
$\mathcal{L}_0^k(t, \xi) = e^{-\frac{1}{2}t\|\xi\|^4} \frac{1}{k!}
\partial_a^k L_0(t, \xi, 0) \|\xi\|^{3k}$. -/
def lowFreqTerm₀ (k : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
    ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (lowFreqAux₀ t ξ) 0) * ‖ξ‖ ^ (3 * k)

/-- $k$-th low-frequency Taylor term
$\mathcal{L}_1^k(t, \xi) = e^{-\frac{1}{2}t\|\xi\|^4} \frac{1}{k!}
\partial_a^k L_1(t, \xi, 0) \|\xi\|^{3k}$. -/
def lowFreqTerm₁ (k : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
    ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (lowFreqAux₁ t ξ) 0) * ‖ξ‖ ^ (3 * k)

/-- Unfolding identity for `lowFreqTerm₀`. -/
@[grind =] theorem lowFreqTerm₀_def (k : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqTerm₀ k t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (lowFreqAux₀ t ξ) 0) * ‖ξ‖ ^ (3 * k) := by rfl

/-- Unfolding identity for `lowFreqTerm₁`. -/
@[grind =] theorem lowFreqTerm₁_def (k : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqTerm₁ k t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (lowFreqAux₁ t ξ) 0) * ‖ξ‖ ^ (3 * k) := by rfl

@[simp] theorem lowFreqTerm₀_zero (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqTerm₀ 0 t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) := by
  simp [lowFreqTerm₀_def]

@[simp] theorem lowFreqTerm₁_zero (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqTerm₁ 0 t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) := by
  simp [lowFreqTerm₁_def]

@[simp] theorem lowFreqTerm₀_zero_freq (k : ℕ) (t : ℝ) :
    lowFreqTerm₀ k t (0 : EuclideanSpace ℝ (Fin n)) = if k = 0 then 1 else 0 := by
  cases k <;> simp [lowFreqTerm₀_def]

@[simp] theorem lowFreqTerm₁_zero_freq (k : ℕ) (t : ℝ) :
    lowFreqTerm₁ k t (0 : EuclideanSpace ℝ (Fin n)) = 0 := by cases k <;> simp [lowFreqTerm₁_def]

private def lowFreqPhaseExp (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (a : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi a : ℝ) : ℂ))

private lemma contDiffOn_lowFreqPhaseExp (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (lowFreqPhaseExp t ξ) (Set.Ioo (-2) 2) :=
  (contDiffOn_const.mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_lowFreqPhase t ξ))).cexp

private lemma abs_iteratedDeriv_lowFreqPhaseTrig_le (j : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ (ξ : EuclideanSpace ℝ (Fin n)) {a : ℝ},
      a ∈ Set.Icc (0 : ℝ) 1 → ‖iteratedDeriv j (lowFreqPhaseExp t ξ) a‖ ≤
        C * ∑ p ∈ Finset.range (j + 1), (t * ‖ξ‖ ^ 4) ^ p := by
  have hg : ContDiffOn ℝ ⊤ (fun a : ℝ ↦ -Complex.I * ((deriv lowFreqPhi a : ℝ) : ℂ))
      (Set.Ioo (-2) 2) := contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_lowFreqPhi.deriv_of_isOpen isOpen_Ioo (by simp)))
  have hK : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-2 : ℝ) 2 :=
    fun _ ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨C, hC, hbd⟩ := norm_iteratedDeriv_le_of_hasDerivAt isOpen_Ioo hg isCompact_Icc hK j
  refine ⟨C, hC, fun {t} ht ξ {a} ha ↦ ?_⟩
  have h1 := hbd (T := ((t * ‖ξ‖ ^ 4 : ℝ) : ℂ)) (fun x hx ↦ by
    have hd1 : HasDerivAt (fun y ↦ t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi y)
        (-(t * ‖ξ‖ ^ 4) * deriv lowFreqPhi x) x := by
      simpa using (((contDiffOn_lowFreqPhi.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
        (by simp)).hasDerivAt.const_mul (t * ‖ξ‖ ^ 4)).const_sub (t * ‖ξ‖)
    have hexp := ((hd1.ofReal_comp).const_mul Complex.I).cexp
    change HasDerivAt (lowFreqPhaseExp t ξ)
      (Complex.exp (Complex.I * ↑(t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi x)) *
        (Complex.I * ↑(-(t * ‖ξ‖ ^ 4) * deriv lowFreqPhi x))) x at hexp
    convert hexp using 1; dsimp only [lowFreqPhaseExp]; push_cast; ring) a ha
  have hnorm : ‖lowFreqPhaseExp t ξ a‖ = 1 := by
    rw [lowFreqPhaseExp, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rwa [hnorm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg ht (pow_nonneg (norm_nonneg ξ) 4))] at h1

/-- Uniform iterated derivative bound for `lowFreqAux₀` on `a ∈ [0, 1]`. -/
theorem abs_iteratedDeriv_lowFreqAux₀_le (j : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ (ξ : EuclideanSpace ℝ (Fin n)) {a : ℝ},
      a ∈ Set.Icc (0 : ℝ) 1 → |iteratedDeriv j (lowFreqAux₀ t ξ) a| ≤
        C * ∑ p ∈ Finset.range (j + 1), (t * ‖ξ‖ ^ 4) ^ p := by
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_lowFreqPhaseTrig_le (n := n) j
  refine ⟨C, hC, fun {t} ht ξ {a} ha ↦ ?_⟩
  have hre : lowFreqAux₀ t ξ = fun x ↦ Complex.reCLM (lowFreqPhaseExp t ξ x) := by
    ext x; rw [Complex.reCLM_apply, lowFreqPhaseExp, mul_comm, Complex.exp_mul_I, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re,
      Complex.sin_ofReal_im, Complex.I_im]; simp [lowFreqAux₀_def]
  rw [hre, iteratedDeriv_clm_of_contDiffOn Complex.reCLM isOpen_Ioo (contDiffOn_lowFreqPhaseExp t ξ)
    j ⟨by linarith [ha.1], by linarith [ha.2]⟩, Complex.reCLM_apply]
  exact (Complex.abs_re_le_norm _).trans (hbd ht ξ ha)

/-- Uniform iterated derivative bound for `lowFreqAux₁` on `a ∈ [0, 1]`
(source equation `(5.3)`). -/
theorem abs_iteratedDeriv_lowFreqAux₁_le (j : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
      ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → |iteratedDeriv j (lowFreqAux₁ t ξ) a| ≤
        (C / ‖ξ‖) * ∑ p ∈ Finset.range (j + 1), (t * ‖ξ‖ ^ 4) ^ p := by
  have hK : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-2 : ℝ) 2 :=
    fun _ ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hw : ContDiffOn ℝ ⊤ (fun a : ℝ ↦ (Real.sqrt (4 - a ^ 2))⁻¹) (Set.Ioo (-2) 2) :=
    ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun _ ha ↦
      (four_sub_sq_pos ha).ne').inv fun _ ha ↦ (Real.sqrt_pos.mpr (four_sub_sq_pos ha)).ne'
  choose Csin hCsin_pos hCsin using fun m ↦ abs_iteratedDeriv_lowFreqPhaseTrig_le (n := n) m
  obtain ⟨C, hC, hmul⟩ := abs_iteratedDeriv_mul_weight_le isOpen_Ioo hw isCompact_Icc hK hCsin_pos j
  refine ⟨2 * C, by positivity, fun {t} ht {ξ} hξ {a} ha ↦ ?_⟩
  have hbd : ∀ m ≤ j, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv m (fun y ↦ Complex.imCLM (lowFreqPhaseExp t ξ y)) x| ≤
        Csin m * 1 * ∑ p ∈ Finset.range (m + 1), (t * ‖ξ‖ ^ 4) ^ p := fun m _ x hx ↦ by
    rw [iteratedDeriv_clm_of_contDiffOn Complex.imCLM isOpen_Ioo (contDiffOn_lowFreqPhaseExp t ξ)
      m (hK hx), Complex.imCLM_apply, mul_one]
    exact (Complex.abs_im_le_norm _).trans (hCsin m ht ξ hx)
  have hres := hmul (Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_lowFreqPhaseExp t ξ))
    (mul_nonneg ht (pow_nonneg (norm_nonneg ξ) 4)) zero_le_one hbd a ha
  rw [mul_one] at hres
  have him : ∀ x, (lowFreqPhaseExp t ξ x).im =
      Real.sin (t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi x) := fun x ↦ by
    rw [lowFreqPhaseExp, mul_comm, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, Complex.sin_ofReal_im, Complex.I_re]
    simp
  rw [show lowFreqAux₁ t ξ = fun x ↦ (2 / ‖ξ‖) * ((Real.sqrt (4 - x ^ 2))⁻¹ *
      Complex.imCLM (lowFreqPhaseExp t ξ x)) from funext fun x ↦ by
      rw [lowFreqAux₁_def, Complex.imCLM_apply, him]; ring,
    iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (div_nonneg zero_le_two (norm_nonneg ξ))]
  exact (mul_le_mul_of_nonneg_left hres (div_nonneg zero_le_two (norm_nonneg ξ))).trans_eq (by ring)

private lemma abs_lowFreqTerm_le_aux {t r d C S : ℝ} {k : ℕ} (hr : 0 ≤ r) (hd : |d| ≤ C * S) :
    |Real.exp (-(1 / 2) * t * r ^ 4) * ((Nat.factorial k : ℝ)⁻¹ * d) * r ^ (3 * k)| ≤
      C * Real.exp (-(1 / 2) * t * r ^ 4) * r ^ (3 * k) / (Nat.factorial k : ℝ) * S := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_of_nonneg (pow_nonneg hr _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (by positivity)) (Real.exp_pos _).le) (pow_nonneg hr _)).trans_eq (by ring)

/-- Pointwise bound on `lowFreqTerm₀` for `t ≥ 0`. -/
theorem abs_lowFreqTerm₀_le (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ (ξ : EuclideanSpace ℝ (Fin n)),
      |lowFreqTerm₀ k t ξ| ≤ C * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * k) *
        ∑ p ∈ Finset.range (k + 1), (t * ‖ξ‖ ^ 4) ^ p := by
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_lowFreqAux₀_le (n := n) k
  exact ⟨C / (Nat.factorial k : ℝ), by positivity, fun {t} ht ξ ↦ (abs_lowFreqTerm_le_aux
    (norm_nonneg ξ) (hbd ht ξ ⟨le_rfl, zero_le_one⟩)).trans_eq (by ring)⟩

/-- Pointwise bound on `lowFreqTerm₁` for `t ≥ 0` and `ξ ≠ 0`. -/
theorem abs_lowFreqTerm₁_le (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
      |lowFreqTerm₁ k t ξ| ≤ (C / ‖ξ‖) * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * k) *
        ∑ p ∈ Finset.range (k + 1), (t * ‖ξ‖ ^ 4) ^ p := by
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_lowFreqAux₁_le (n := n) k
  exact ⟨C / (Nat.factorial k : ℝ), by positivity, fun {t} ht {ξ} hξ ↦ (abs_lowFreqTerm_le_aux
    (norm_nonneg ξ) (hbd ht hξ ⟨le_rfl, zero_le_one⟩)).trans_eq (by ring)⟩

private lemma lowFreq_exp_quarter_absorb {t r A C₁ C₂ : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) {k m : ℕ}
    (h1 : A ≤ C₁ * Real.exp (-(1 / 2) * t * r ^ 4) * r ^ m *
      ∑ p ∈ Finset.range (k + 1), (t * r ^ 4) ^ p)
    (h2 : ∀ x : ℝ, 0 ≤ x → Real.exp (-(1 / 2 : ℝ) * x) * ∑ p ∈ Finset.range (k + 1), x ^ p ≤
      C₂ * Real.exp (-(1 / 4 : ℝ) * x)) (hC₁ : 0 ≤ C₁) :
    A ≤ C₁ * C₂ * Real.exp (-(1 / 4) * t * r ^ 4) * r ^ m := by
  have h1' : A ≤ C₁ * r ^ m * (Real.exp (-(1 / 2) * (t * r ^ 4)) *
      ∑ p ∈ Finset.range (k + 1), (t * r ^ 4) ^ p) := by
    rw [show -(1 / 2) * (t * r ^ 4) = -(1 / 2) * t * r ^ 4 by ring]; exact h1.trans_eq (by ring)
  calc A ≤ C₁ * r ^ m * (Real.exp (-(1 / 2) * (t * r ^ 4)) *
        ∑ p ∈ Finset.range (k + 1), (t * r ^ 4) ^ p) := h1'
    _ ≤ C₁ * r ^ m * (C₂ * Real.exp (-(1 / 4) * (t * r ^ 4))) :=
        mul_le_mul_of_nonneg_left (h2 _ (mul_nonneg ht (pow_nonneg hr 4)))
          (mul_nonneg hC₁ (pow_nonneg hr m))
    _ = C₁ * C₂ * Real.exp (-(1 / 4) * t * r ^ 4) * r ^ m := by
        rw [show -(1 / 4) * (t * r ^ 4) = -(1 / 4) * t * r ^ 4 by ring]; ring

/-- Absorbed exponential bound on `lowFreqTerm₀` for `t ≥ 0`. -/
theorem abs_lowFreqTerm₀_le_exp_quarter (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ (ξ : EuclideanSpace ℝ (Fin n)),
      |lowFreqTerm₀ k t ξ| ≤ C * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * k) := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_lowFreqTerm₀_le (n := n) k
  obtain ⟨C₂, hC₂, h2⟩ := exists_bound_exp_quarter_sum k
  exact ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun {t} ht ξ ↦
    lowFreq_exp_quarter_absorb ht (norm_nonneg ξ) (h1 ht ξ) h2 hC₁.le⟩

/-- Absorbed exponential bound on `lowFreqTerm₁` for `t ≥ 0` and `ξ ≠ 0`. -/
theorem abs_lowFreqTerm₁_le_exp_quarter (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
      |lowFreqTerm₁ k t ξ| ≤ (C / ‖ξ‖) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * k) := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_lowFreqTerm₁_le (n := n) k
  obtain ⟨C₂, hC₂, h2⟩ := exists_bound_exp_quarter_sum k
  exact ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun {t} ht {ξ} hξ ↦
    (lowFreq_exp_quarter_absorb (m := 3 * k) ht (norm_nonneg ξ)
      ((h1 ht hξ).trans_eq (by ring)) h2 (div_nonneg hC₁.le (norm_nonneg ξ))).trans_eq (by ring)⟩

private lemma lowFreq_taylor_sub_aux {L : ℝ → ℝ} (hL : ContDiffOn ℝ ⊤ L (Set.Ioo (-2) 2))
    (k : ℕ) (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ0 : 0 < ‖ξ‖) (hξ1 : ‖ξ‖ ≤ 1) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * L (‖ξ‖ ^ 3) -
        ∑ p ∈ Finset.range (k + 1), Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
          ((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p L 0) * ‖ξ‖ ^ (3 * p) =
        Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
          ((Nat.factorial (k + 1) : ℝ)⁻¹ * iteratedDeriv (k + 1) L (τ * ‖ξ‖ ^ 3)) *
          ‖ξ‖ ^ (3 * (k + 1)) := by
  have h3_le : ‖ξ‖ ^ 3 ≤ 1 := pow_le_one₀ hξ0.le hξ1
  obtain ⟨τ, hτ, hrem⟩ := taylor_lagrange_zero isOpen_Ioo hL (by norm_num) (pow_pos hξ0 3)
    (fun _ ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) k
  have hsum : ∑ p ∈ Finset.range (k + 1), Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
        ((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p L 0) * ‖ξ‖ ^ (3 * p) =
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * ∑ p ∈ Finset.range (k + 1),
        ((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p L 0) * (‖ξ‖ ^ 3) ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show ‖ξ‖ ^ (3 * p) = (‖ξ‖ ^ 3) ^ p by rw [← pow_mul]]; ring
  refine ⟨τ, hτ, ?_⟩
  rw [hsum, ← mul_sub, hrem, show (‖ξ‖ ^ 3) ^ (k + 1) = ‖ξ‖ ^ (3 * (k + 1)) by rw [← pow_mul]]
  ring

/-- Lagrange Taylor remainder identity for `waveKernel₀` on `0 < ‖ξ‖ ≤ 1`. -/
theorem waveKernel₀_sub_sum_lowFreqTerm₀ (k : ℕ) (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ0 : 0 < ‖ξ‖) (hξ1 : ‖ξ‖ ≤ 1) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, waveKernel₀ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₀ p t ξ =
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * ((Nat.factorial (k + 1) : ℝ)⁻¹ *
        iteratedDeriv (k + 1) (lowFreqAux₀ t ξ) (τ * ‖ξ‖ ^ 3)) * ‖ξ‖ ^ (3 * (k + 1)) := by
  rw [waveKernel₀_eq_exp_mul_lowFreqAux₀ t ((pow_le_one₀ hξ0.le hξ1).trans (by norm_num))]
  exact lowFreq_taylor_sub_aux (contDiffOn_lowFreqAux₀ t ξ) k t hξ0 hξ1

/-- Lagrange Taylor remainder identity for `waveKernel₁` on `0 < ‖ξ‖ ≤ 1`. -/
theorem waveKernel₁_sub_sum_lowFreqTerm₁ (k : ℕ) (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ0 : 0 < ‖ξ‖) (hξ1 : ‖ξ‖ ≤ 1) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, waveKernel₁ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₁ p t ξ =
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * ((Nat.factorial (k + 1) : ℝ)⁻¹ *
        iteratedDeriv (k + 1) (lowFreqAux₁ t ξ) (τ * ‖ξ‖ ^ 3)) * ‖ξ‖ ^ (3 * (k + 1)) := by
  rw [waveKernel₁_eq_exp_mul_lowFreqAux₁ t (norm_pos_iff.mp hξ0)
    ((pow_le_one₀ hξ0.le hξ1).trans_lt (by norm_num))]
  exact lowFreq_taylor_sub_aux (contDiffOn_lowFreqAux₁ t ξ) k t hξ0 hξ1

/-- Pointwise remainder bound for `waveKernel₀` on `‖ξ‖ ≤ 1` and `t ≥ 0`. -/
theorem abs_waveKernel₀_sub_sum_lowFreqTerm₀_le (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ‖ξ‖ ≤ 1 →
      |waveKernel₀ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₀ p t ξ| ≤
        C * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * (k + 1)) := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_iteratedDeriv_lowFreqAux₀_le (n := n) (k + 1)
  obtain ⟨C₂, hC₂, h2⟩ := exists_bound_exp_quarter_sum (k + 1)
  refine ⟨(C₁ / (Nat.factorial (k + 1) : ℝ)) * C₂, by positivity, fun {t} ht {ξ} hξ1 ↦ ?_⟩
  by_cases hξ0 : ξ = 0
  · subst hξ0; simp only [waveKernel₀_zero_freq, lowFreqTerm₀_zero_freq, norm_zero]
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_range, Nat.succ_pos, ↓reduceIte, sub_self,
      abs_zero]; positivity
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    obtain ⟨τ, hτ, hrem⟩ := waveKernel₀_sub_sum_lowFreqTerm₀ k t hpos hξ1
    rw [hrem]; exact lowFreq_exp_quarter_absorb (m := 3 * (k + 1)) ht hpos.le
      ((abs_lowFreqTerm_le_aux hpos.le (h1 ht ξ ⟨mul_nonneg hτ.1.le (pow_nonneg hpos.le 3),
        (mul_le_mul hτ.2.le (pow_le_one₀ hpos.le hξ1) (pow_nonneg hpos.le 3)
          zero_le_one).trans_eq (one_mul _)⟩)).trans_eq (by ring)) h2 (by positivity)

/-- Pointwise remainder bound for `waveKernel₁` on `0 < ‖ξ‖ ≤ 1` and `t ≥ 0`. -/
theorem abs_waveKernel₁_sub_sum_lowFreqTerm₁_le (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 → ‖ξ‖ ≤ 1 →
      |waveKernel₁ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₁ p t ξ| ≤
        C * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * k + 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_iteratedDeriv_lowFreqAux₁_le (n := n) (k + 1)
  obtain ⟨C₂, hC₂, h2⟩ := exists_bound_exp_quarter_sum (k + 1)
  refine ⟨(C₁ / (Nat.factorial (k + 1) : ℝ)) * C₂, by positivity, fun {t} ht {ξ} hξ hξ1 ↦ ?_⟩
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  obtain ⟨τ, hτ, hrem⟩ := waveKernel₁_sub_sum_lowFreqTerm₁ k t hpos hξ1
  have hpow : ‖ξ‖ ^ (3 * (k + 1)) / ‖ξ‖ = ‖ξ‖ ^ (3 * k + 2) := by
    rw [show 3 * (k + 1) = (3 * k + 2) + 1 by ring, pow_succ, mul_div_cancel_right₀ _ hpos.ne']
  rw [hrem]; exact lowFreq_exp_quarter_absorb (m := 3 * k + 2) ht hpos.le
    ((abs_lowFreqTerm_le_aux hpos.le (h1 ht hξ ⟨mul_nonneg hτ.1.le (pow_nonneg hpos.le 3),
      (mul_le_mul hτ.2.le (pow_le_one₀ hpos.le hξ1) (pow_nonneg hpos.le 3)
        zero_le_one).trans_eq (one_mul _)⟩)).trans_eq
      (by rw [← hpow]; ring)) h2 (by positivity)

end LowFrequencyAux

/-! ### 3. Low-Frequency Asymptotic Profiles $B_j^k$ and $A_j^k$ -/

section LowFrequencyProfiles

variable {n : ℕ}

/-- Low-frequency homogeneous term $B_0^k(t, \xi)$ using normalized `momentPoly`. -/
def lowFreqProfileB₀ (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ p ∈ Finset.range (k / 3 + 1), (lowFreqTerm₀ p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ

/-- Low-frequency homogeneous term $B_1^k(t, \xi)$ using normalized `momentPoly`. -/
def lowFreqProfileB₁ (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ p ∈ Finset.range (k / 3 + 1), (lowFreqTerm₁ p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ

/-- Low-frequency asymptotic profile $A_0^k(t, \xi) = \sum_{m=0}^k B_0^m(t, \xi)$. -/
def lowFreqProfileA₀ : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) → ℂ
  | 0, u, t, ξ => lowFreqProfileB₀ 0 u t ξ
  | k + 1, u, t, ξ => lowFreqProfileA₀ k u t ξ + lowFreqProfileB₀ (k + 1) u t ξ

/-- Low-frequency asymptotic profile $A_1^k(t, \xi) = \sum_{m=0}^k B_1^m(t, \xi)$. -/
def lowFreqProfileA₁ : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) → ℂ
  | 0, u, t, ξ => lowFreqProfileB₁ 0 u t ξ
  | k + 1, u, t, ξ => lowFreqProfileA₁ k u t ξ + lowFreqProfileB₁ (k + 1) u t ξ

/-- Raw low-frequency term $B_{0,\mathrm{raw}}^k(t, \xi)$ using `momentPolyRaw`. -/
def lowFreqProfileBRaw₀ (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ p ∈ Finset.range (k / 3 + 1), (lowFreqTerm₀ p t ξ : ℂ) * momentPolyRaw n (k - 3 * p) u ξ

/-- Raw low-frequency term $B_{1,\mathrm{raw}}^k(t, \xi)$ using `momentPolyRaw`. -/
def lowFreqProfileBRaw₁ (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ p ∈ Finset.range (k / 3 + 1), (lowFreqTerm₁ p t ξ : ℂ) * momentPolyRaw n (k - 3 * p) u ξ

/-- Raw low-frequency profile $A_{0,\mathrm{raw}}^k(t, \xi)$ using `momentPolyRaw`. -/
def lowFreqProfileARaw₀ : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) → ℂ
  | 0, u, t, ξ => lowFreqProfileBRaw₀ 0 u t ξ
  | k + 1, u, t, ξ => lowFreqProfileARaw₀ k u t ξ + lowFreqProfileBRaw₀ (k + 1) u t ξ

/-- Raw low-frequency profile $A_{1,\mathrm{raw}}^k(t, \xi)$ using `momentPolyRaw`. -/
def lowFreqProfileARaw₁ : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) → ℂ
  | 0, u, t, ξ => lowFreqProfileBRaw₁ 0 u t ξ
  | k + 1, u, t, ξ => lowFreqProfileARaw₁ k u t ξ + lowFreqProfileBRaw₁ (k + 1) u t ξ

/-- Unfolding identity for `lowFreqProfileB₀`. -/
theorem lowFreqProfileB₀_def (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileB₀ k u t ξ =
      ∑ p ∈ Finset.range (k / 3 + 1), (lowFreqTerm₀ p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ :=
  by rfl

/-- Unfolding identity for `lowFreqProfileB₁`. -/
theorem lowFreqProfileB₁_def (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileB₁ k u t ξ =
      ∑ p ∈ Finset.range (k / 3 + 1), (lowFreqTerm₁ p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ :=
  by rfl

/-- Unfolding identity for `lowFreqProfileBRaw₀`. -/
theorem lowFreqProfileBRaw₀_def (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileBRaw₀ k u t ξ = ∑ p ∈ Finset.range (k / 3 + 1),
      (lowFreqTerm₀ p t ξ : ℂ) * momentPolyRaw n (k - 3 * p) u ξ := by rfl

/-- Unfolding identity for `lowFreqProfileBRaw₁`. -/
theorem lowFreqProfileBRaw₁_def (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileBRaw₁ k u t ξ = ∑ p ∈ Finset.range (k / 3 + 1),
      (lowFreqTerm₁ p t ξ : ℂ) * momentPolyRaw n (k - 3 * p) u ξ := by rfl

@[simp] theorem lowFreqProfileA₀_zero_deg (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileA₀ 0 u t ξ = lowFreqProfileB₀ 0 u t ξ := by rfl

@[simp] theorem lowFreqProfileA₀_succ (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileA₀ (k + 1) u t ξ =
      lowFreqProfileA₀ k u t ξ + lowFreqProfileB₀ (k + 1) u t ξ := by rfl

@[simp] theorem lowFreqProfileA₁_zero_deg (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileA₁ 0 u t ξ = lowFreqProfileB₁ 0 u t ξ := by rfl

@[simp] theorem lowFreqProfileA₁_succ (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileA₁ (k + 1) u t ξ =
      lowFreqProfileA₁ k u t ξ + lowFreqProfileB₁ (k + 1) u t ξ := by rfl

@[simp] theorem lowFreqProfileARaw₀_zero_deg (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileARaw₀ 0 u t ξ = lowFreqProfileBRaw₀ 0 u t ξ := by rfl

@[simp] theorem lowFreqProfileARaw₀_succ (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileARaw₀ (k + 1) u t ξ =
      lowFreqProfileARaw₀ k u t ξ + lowFreqProfileBRaw₀ (k + 1) u t ξ := by rfl

@[simp] theorem lowFreqProfileARaw₁_zero_deg (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileARaw₁ 0 u t ξ = lowFreqProfileBRaw₁ 0 u t ξ := by rfl

@[simp] theorem lowFreqProfileARaw₁_succ (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileARaw₁ (k + 1) u t ξ =
      lowFreqProfileARaw₁ k u t ξ + lowFreqProfileBRaw₁ (k + 1) u t ξ := by rfl

private lemma sum_antidiag_three_eq (L M : ℕ → ℂ) :
    ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), ∑ p ∈ Finset.range (m / 3 + 1), L p * M (m - 3 * p) =
      ∑ p ∈ Finset.range (N / 3 + 1), L p * ∑ q ∈ Finset.range (N - 3 * p + 1), M q
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, sum_antidiag_three_eq L M N]
      have hstep : ∀ p ∈ Finset.range (N / 3 + 1),
          L p * ∑ q ∈ Finset.range (N - 3 * p + 1), M q + L p * M (N + 1 - 3 * p) =
            L p * ∑ q ∈ Finset.range (N + 1 - 3 * p + 1), M q := fun p hp ↦ by
        have := Finset.mem_range.mp hp
        rw [show N + 1 - 3 * p + 1 = (N - 3 * p + 1) + 1 by omega,
          Finset.sum_range_succ (fun q ↦ M q) (N - 3 * p + 1), mul_add,
          show N - 3 * p + 1 = N + 1 - 3 * p by omega]
      by_cases hdiv : (N + 1) / 3 = N / 3
      · rw [hdiv, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hstep
      · rw [show (N + 1) / 3 = N / 3 + 1 by omega, Finset.sum_range_succ (fun p ↦ L p *
            ∑ q ∈ Finset.range (N + 1 - 3 * p + 1), M q), Finset.sum_range_succ
            (fun p ↦ L p * M (N + 1 - 3 * p)), ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl hstep
        · simp [show 3 * (N / 3 + 1) = N + 1 by omega]

private lemma sum_range_mul_sum_eq_add_Icc (L M : ℕ → ℂ) (N : ℕ) :
    (∑ p ∈ Finset.range (N / 3 + 1), L p) * (∑ q ∈ Finset.range (N + 1), M q) =
      (∑ p ∈ Finset.range (N / 3 + 1), L p * ∑ q ∈ Finset.range (N - 3 * p + 1), M q) +
        ∑ p ∈ Finset.Icc 1 (N / 3), L p * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, M q := by
  rw [Finset.sum_mul, Finset.sum_congr rfl fun p hp ↦ by
    have := Finset.mem_range.mp hp
    rw [show Finset.range (N + 1) = Finset.range (N - 3 * p + 1) ∪ Finset.Icc (N - 3 * p + 1) N by
      ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega), mul_add],
    Finset.sum_add_distrib]; congr 1
  rw [show Finset.range (N / 3 + 1) = insert 0 (Finset.Icc 1 (N / 3)) by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]; simp

private lemma sum_rec_eq {A B : ℕ → ℂ} (h0 : A 0 = B 0) (hs : ∀ k, A (k + 1) = A k + B (k + 1)) :
    ∀ k : ℕ, A k = ∑ m ∈ Finset.range (k + 1), B m
  | 0 => by simp [h0]
  | k + 1 => by rw [hs, Finset.sum_range_succ, sum_rec_eq h0 hs k]

/-- Closed-form expansion of $A_0^k(t, \xi)$ (source lines 424–431). -/
theorem lowFreqProfileA₀_eq_sum (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileA₀ k u t ξ = ∑ p ∈ Finset.range (k / 3 + 1),
      (lowFreqTerm₀ p t ξ : ℂ) * ∑ q ∈ Finset.range (k - 3 * p + 1), momentPoly n q u ξ := by
  rw [sum_rec_eq (A := fun m ↦ lowFreqProfileA₀ m u t ξ)
    (B := fun m ↦ lowFreqProfileB₀ m u t ξ) rfl (fun _ ↦ rfl)]
  simp only [lowFreqProfileB₀_def]
  exact sum_antidiag_three_eq (fun p ↦ (lowFreqTerm₀ p t ξ : ℂ)) (fun q ↦ momentPoly n q u ξ) k

/-- Closed-form expansion of $A_1^k(t, \xi)$ (source lines 424–431). -/
theorem lowFreqProfileA₁_eq_sum (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileA₁ k u t ξ = ∑ p ∈ Finset.range (k / 3 + 1),
      (lowFreqTerm₁ p t ξ : ℂ) * ∑ q ∈ Finset.range (k - 3 * p + 1), momentPoly n q u ξ := by
  rw [sum_rec_eq (A := fun m ↦ lowFreqProfileA₁ m u t ξ)
    (B := fun m ↦ lowFreqProfileB₁ m u t ξ) rfl (fun _ ↦ rfl)]
  simp only [lowFreqProfileB₁_def]
  exact sum_antidiag_three_eq (fun p ↦ (lowFreqTerm₁ p t ξ : ℂ)) (fun q ↦ momentPoly n q u ξ) k

private lemma lowFreqProfileB_eq_smul_raw_aux {L : ℕ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ p ∈ Finset.range (k / 3 + 1), (L p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ) =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
        ∑ p ∈ Finset.range (k / 3 + 1), (L p t ξ : ℂ) * momentPolyRaw n (k - 3 * p) u ξ := by
  rw [Complex.real_smul, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [momentPoly_eq_smul_momentPolyRaw (hu.mono (by exact_mod_cast Nat.sub_le k (3 * p))) ξ,
    Complex.real_smul]; ring

private lemma lowFreqProfileA_eq_smul_raw_aux {A B AR BR : ℕ → ℂ}
    (hA0 : A 0 = B 0) (hAs : ∀ m, A (m + 1) = A m + B (m + 1))
    (hR0 : AR 0 = BR 0) (hRs : ∀ m, AR (m + 1) = AR m + BR (m + 1))
    {k : ℕ} (hB : ∀ m ≤ k, B m = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • BR m) :
    A k = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • AR k := by
  rw [sum_rec_eq hA0 hAs, sum_rec_eq hR0 hRs, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hB m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), Complex.real_smul]

/-- Scaling relation between `lowFreqProfileB₀` and `lowFreqProfileBRaw₀`. -/
theorem lowFreqProfileB₀_eq_smul_raw {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileB₀ k u t ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
      lowFreqProfileBRaw₀ k u t ξ := lowFreqProfileB_eq_smul_raw_aux hu t ξ

/-- Scaling relation between `lowFreqProfileB₁` and `lowFreqProfileBRaw₁`. -/
theorem lowFreqProfileB₁_eq_smul_raw {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileB₁ k u t ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
      lowFreqProfileBRaw₁ k u t ξ := lowFreqProfileB_eq_smul_raw_aux hu t ξ

/-- Scaling relation between `lowFreqProfileA₀` and `lowFreqProfileARaw₀`. -/
theorem lowFreqProfileA₀_eq_smul_raw {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileA₀ k u t ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
      lowFreqProfileARaw₀ k u t ξ := by
  exact lowFreqProfileA_eq_smul_raw_aux (A := fun m ↦ lowFreqProfileA₀ m u t ξ)
    (B := fun m ↦ lowFreqProfileB₀ m u t ξ) (AR := fun m ↦ lowFreqProfileARaw₀ m u t ξ)
    (BR := fun m ↦ lowFreqProfileBRaw₀ m u t ξ) rfl (fun _ ↦ rfl) rfl (fun _ ↦ rfl) fun m hm ↦
    lowFreqProfileB₀_eq_smul_raw (hu.mono (by exact_mod_cast hm)) t ξ

/-- Scaling relation between `lowFreqProfileA₁` and `lowFreqProfileARaw₁`. -/
theorem lowFreqProfileA₁_eq_smul_raw {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowFreqProfileA₁ k u t ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
      lowFreqProfileARaw₁ k u t ξ := by
  exact lowFreqProfileA_eq_smul_raw_aux (A := fun m ↦ lowFreqProfileA₁ m u t ξ)
    (B := fun m ↦ lowFreqProfileB₁ m u t ξ) (AR := fun m ↦ lowFreqProfileARaw₁ m u t ξ)
    (BR := fun m ↦ lowFreqProfileBRaw₁ m u t ξ) rfl (fun _ ↦ rfl) rfl (fun _ ↦ rfl) fun m hm ↦
    lowFreqProfileB₁_eq_smul_raw (hu.mono (by exact_mod_cast hm)) t ξ

/-- Algebraic rearrangement identity for $j = 0$ (source line 633). -/
theorem sum_lowFreqTerm₀_mul_sum_momentPoly_eq (N : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ p ∈ Finset.range (N / 3 + 1), (lowFreqTerm₀ p t ξ : ℂ)) *
        (∑ q ∈ Finset.range (N + 1), momentPoly n q u ξ) =
      lowFreqProfileA₀ N u t ξ + ∑ p ∈ Finset.Icc 1 (N / 3),
        (lowFreqTerm₀ p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ := by
  rw [lowFreqProfileA₀_eq_sum]; exact sum_range_mul_sum_eq_add_Icc _ _ N

/-- Algebraic rearrangement identity for $j = 1$ (source line 1273). -/
theorem sum_lowFreqTerm₁_mul_sum_momentPoly_eq (N : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ p ∈ Finset.range (N / 3 + 1), (lowFreqTerm₁ p t ξ : ℂ)) *
        (∑ q ∈ Finset.range (N + 1), momentPoly n q u ξ) =
      lowFreqProfileA₁ N u t ξ + ∑ p ∈ Finset.Icc 1 (N / 3),
        (lowFreqTerm₁ p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ := by
  rw [lowFreqProfileA₁_eq_sum]; exact sum_range_mul_sum_eq_add_Icc _ _ N

/-- Explicit formula for $B_0^0(t, \xi) = A_0^0(t, \xi)$. -/
theorem lowFreqProfileB₀_zero_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileB₀ 0 u t ξ =
      ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin n), u x) : ℝ) : ℂ) := by
  simp [lowFreqProfileB₀_def]

/-- Explicit formula for $B_1^0(t, \xi) = A_1^0(t, \xi)$. -/
theorem lowFreqProfileB₁_zero_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileB₁ 0 u t ξ =
      ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin n), u x) : ℝ) : ℂ) := by
  simp [lowFreqProfileB₁_def]

/-- Explicit formula for the unnormalized $B_{0,\mathrm{raw}}^0(t, \xi) = A_{0,\mathrm{raw}}^0(t,
\xi)$. -/
theorem lowFreqProfileBRaw₀_zero_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileBRaw₀ 0 u t ξ =
      ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) *
        ∫ x : EuclideanSpace ℝ (Fin n), u x : ℝ) : ℂ) := by
  simp [lowFreqProfileBRaw₀_def]

/-- Explicit formula for the unnormalized $B_{1,\mathrm{raw}}^0(t, \xi) = A_{1,\mathrm{raw}}^0(t,
\xi)$. -/
theorem lowFreqProfileBRaw₁_zero_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileBRaw₁ 0 u t ξ =
      ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) *
        ∫ x : EuclideanSpace ℝ (Fin n), u x : ℝ) : ℂ) := by
  simp [lowFreqProfileBRaw₁_def]

end LowFrequencyProfiles

end Papers.arxiv_1907_09299
