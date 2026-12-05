module

public import Papers.arxiv_1909_09838.Defs

/-!
# Counterexamples to Statement and Proof Discrepancies in `arXiv:1909.09838v1`

Formalizes seven mathematical counterexamples on the genuine functional-analytic and spectral
carriers of Fathi Hassine and Nadia Souayeh, *Stability for coupled waves with locally disturbed
Kelvin-Voigt damping* (`arXiv:1909.09838v1`, `main.tex`):

1. `erratum_447_missing_I`: missing factor `i` in the fourth component of Eq. `(3.6)`
   (`main.tex:447`), demonstrated on a nonzero `U ∈ (coupledWaveOp 1 zero_lt_one 1).domain`.
2. `erratum_558_thetaAssum_halfInt`: integer `2 * √c` (`c = 4 > 1`) satisfies `sin(2√c n π) = 0`,
   hence `sin(2√c n π) = O(n^{-1/2})`, contradicting `main.tex:558` for Eq. `(4.1)`.
3. `erratum_871_sol2_boundary`: evaluating the right-hand side of Eq. `(4.39)` (`main.tex:871`)
   at `x = -1` fails to recover `ω₂⁺(-1)` for every `c > 1` and `n ≥ 1`.
4. `erratum_888_946_singular_determinant`: exact algebraic degeneracy `1 - A_n A_n' = 0`,
   `A_n B_n' + B_n = 0`, and `A_n' B_n + B_n' = 0` (`main.tex:888–946`, Eqs. `(4.47)`–`(4.48)`)
   for all `c > 1`, `d > 0`, `n ≥ 1` (with concrete witness `c = 2, d = 1, n = 1`).
5. `erratum_997_cosine_lower_bound`: failure of the cosine lower-bound step Eq. `(4.56)`
   (`main.tex:997`) at `n = 1, θ = 2π, a = b = 1`.
6. `erratum_1091_inhomogeneous_trace`: failure of the homogeneous Gagliardo--Nirenberg trace bound
   Eq. `(5.11)` (`main.tex:1091–1095`) on a nonzero `Y ∈ (coupledWaveOp c hc d).domain` whose
   right-hand stress `T|_{(0,1)}` is the constant `1`.
7. `erratum_1170_dct_without_domination`: an explicit `L²(0, 1)`-unit sequence converging
   pointwise everywhere on `(0, 1)` to `0` without `L²(0, 1)` norm convergence
   (`main.tex:1168–1172`).

## Main declarations

* `Papers.arxiv_1909_09838.erratum_447_missing_I`
* `Papers.arxiv_1909_09838.erratum_558_thetaAssum_halfInt`
* `Papers.arxiv_1909_09838.erratum_871_sol2_boundary`
* `Papers.arxiv_1909_09838.erratum_888_946_singular_determinant`
* `Papers.arxiv_1909_09838.erratum_888_946_singular_determinant_witness`
* `Papers.arxiv_1909_09838.erratum_997_cosine_lower_bound`
* `Papers.arxiv_1909_09838.erratum_1091_inhomogeneous_trace`
* `Papers.arxiv_1909_09838.erratum_1170_dct_without_domination`

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`), lines 436–449 (Eq. `(3.6)`), 552–560 (Eq. `(4.1)`), 575,
  631–641, 675, 793–801, 865–950 (Eqs. `(4.39)`, `(4.41)`–`(4.49)`), 988–1001 (Eq. `(4.56)`),
  1085–1105 (Eq. `(5.11)`), and 1158–1175 (Eqs. `(5.21)`–`(5.22)`).

## Formalization notes

All seven declarations above document verified discrepancies in `arXiv:1909.09838v1`; see
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter _root_.MeasureTheory Set TopologicalSpace intervalIntegral TauCeti Sobolev
open scoped ENNReal NNReal Topology

private lemma lp_integral_norm_sq_eq {S : Set ℝ} (f : Lp ℂ 2 (volume.restrict S)) :
    ∫ x in S, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-! ### 1. Missing `i` in Eq. `(3.6)` (`main.tex:447`) -/

section Erratum447

/-- Counterexample to the fourth component of Eq. `(3.6)` (`main.tex:447`): for `c = 1`,
`d = 1`, `μ = 1`, there exists a nonzero `U ∈ (coupledWaveOp 1 zero_lt_one 1).domain` such that
setting `F := Complex.I • (U : CoupledWaveSpace 1 zero_lt_one) - coupledWaveOp 1 zero_lt_one 1 U`,
the printed formula `-μ g + f - g₁ = μ² v + c v_{xx} + i μ u` fails on `L²(-1, 1; ℂ)`, whereas the
corrected formula `-i μ g + f - g₁ = μ² v + c v_{xx} + i μ u` holds. -/
theorem erratum_447_missing_I :
    ∃ U : (coupledWaveOp 1 zero_lt_one 1).domain,
      (U : CoupledWaveSpace 1 zero_lt_one) ≠ 0 ∧
      let F : CoupledWaveSpace 1 zero_lt_one :=
        Complex.I • (U : CoupledWaveSpace 1 zero_lt_one) - coupledWaveOp 1 zero_lt_one 1 U
      (-(1 : ℂ) • W12Complex.value F.v1.1 + W12Complex.value F.u1.1 - F.v2 ≠
        ((1 : ℂ) ^ 2) • W12Complex.value (U : CoupledWaveSpace 1 zero_lt_one).v1.1 +
          (1 : ℂ) • W22Complex.secondDeriv (domV1W22 U) +
          ((1 : ℂ) * Complex.I) • W12Complex.value (U : CoupledWaveSpace 1 zero_lt_one).u1.1) ∧
      (-(Complex.I * (1 : ℂ)) • W12Complex.value F.v1.1 + W12Complex.value F.u1.1 - F.v2 =
        ((1 : ℂ) ^ 2) • W12Complex.value (U : CoupledWaveSpace 1 zero_lt_one).v1.1 +
          (1 : ℂ) • W22Complex.secondDeriv (domV1W22 U) +
          ((1 : ℂ) * Complex.I) • W12Complex.value (U : CoupledWaveSpace 1 zero_lt_one).u1.1) := by
  let f : ℝ → ℂ := fun _ ↦ (1 : ℂ)
  have hf_mem : MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    isInL2Interval_iff.mp (isInH1Interval_one (-1) 1).isInL2Interval
  let g : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) := hf_mem.toLp f
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hg0' : (g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (0 : ℝ → ℂ) := by
      rw [hg0]; exact Lp.coeFn_zero ℂ 2 _
    have h1 := (MemLp.coeFn_toLp hf_mem).symm.trans hg0'
    have hne : (ae (volume.restrict (Ioo (-1 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx0, _⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact one_ne_zero hx0
  obtain ⟨v1, hv1_mem, hv1_sec⟩ :=
    W22Complex.exists_lowerOrder_mem_w12ZeroSubmodule_and_secondDeriv_eq (a := -1) (b := 1)
      (by norm_num) g
  have hv1_val_ne : W12Complex.value (W22Complex.lowerOrder v1) ≠ 0 := fun hv0 ↦ by
    have hlo := W12Complex.ext_value (hv0.trans (by rw [← W12Complex.valueL_apply, map_zero]))
    have hderiv0 : W22Complex.derivW12L (-1) 1 v1 = 0 := W12Complex.ext_value (by
      rw [W22Complex.value_derivW12L, hlo, ← W12Complex.gradL_apply, ← W12Complex.valueL_apply,
        map_zero, map_zero])
    exact hg_ne (hv1_sec.symm.trans (by
      rw [← W22Complex.grad_derivW12L (-1) 1 v1, hderiv0, ← W12Complex.gradL_apply, map_zero]))
  have hstress : W12Complex.value (0 : W12Complex volume omegaFull) =
      W12Complex.grad (0 : W12Complex volume omegaFull) +
        dampingMulL 1 (W12Complex.grad (0 : W12Complex volume omegaFull)) := by
    simp [← W12Complex.valueL_apply, ← W12Complex.gradL_apply]
  let U : (coupledWaveOp 1 zero_lt_one 1).domain :=
    mkMemDomain 1 zero_lt_one 1 0 v1 hv1_mem 0 0 0 hstress
  have hU_ne : (U : CoupledWaveSpace 1 zero_lt_one) ≠ 0 := fun hU0 ↦ by
    have hv1_zero := congrArg (fun W : CoupledWaveSpace 1 zero_lt_one ↦ W.v1.1) hU0
    change W22Complex.lowerOrder v1 = 0 at hv1_zero
    exact hv1_val_ne (by rw [hv1_zero, ← W12Complex.valueL_apply, map_zero])
  refine ⟨U, hU_ne, ?_⟩
  dsimp only
  have hdom : domV1W22 U = v1 := domV1W22_mkMemDomain 0 v1 hv1_mem 0 0 0 hstress
  have hAU := coupledWaveOp_mkMemDomain 0 v1 hv1_mem 0 0 0 hstress (c := 1) (hc := zero_lt_one)
    (d := 1)
  have hu1_val : (U : CoupledWaveSpace 1 zero_lt_one).u1 = 0 := rfl
  have hv1_val : (U : CoupledWaveSpace 1 zero_lt_one).v1.1 = W22Complex.lowerOrder v1 := rfl
  have hFu1 : (Complex.I • (U : CoupledWaveSpace 1 zero_lt_one) -
      coupledWaveOp 1 zero_lt_one 1 U).u1 = 0 := by rw [u1_sub, u1_smul, hu1_val, hAU]; simp
  have hFv1 : (Complex.I • (U : CoupledWaveSpace 1 zero_lt_one) -
      coupledWaveOp 1 zero_lt_one 1 U).v1.1 = Complex.I • W22Complex.lowerOrder v1 := by
    rw [v1_sub, v1_smul, hAU]; simp [hv1_val]
  have hFv2 : (Complex.I • (U : CoupledWaveSpace 1 zero_lt_one) -
      coupledWaveOp 1 zero_lt_one 1 U).v2 = -W22Complex.secondDeriv v1 := by
    have hUv2 : (U : CoupledWaveSpace 1 zero_lt_one).v2 = 0 := by
      change W12Complex.value (0 : W12Complex volume omegaFull) = 0
      rw [← W12Complex.valueL_apply, map_zero]
    rw [v2_sub, v2_smul, hUv2, hAU]; simp [← W12Complex.valueL_apply]
  refine ⟨?_, ?_⟩
  · intro hprinted
    have hdiff : -(1 : ℂ) • (Complex.I • W12Complex.value (W22Complex.lowerOrder v1)) + 0 -
        (-W22Complex.secondDeriv v1) =
        W12Complex.value (W22Complex.lowerOrder v1) + W22Complex.secondDeriv v1 := by
      rw [hFv1, hFu1, hFv2, hdom, hu1_val, hv1_val, ZeroMemClass.coe_zero] at hprinted
      simpa only [← W12Complex.valueL_apply, map_smul, map_zero, smul_zero, add_zero, one_pow,
        one_smul] using hprinted
    rw [add_zero, sub_neg_eq_add, smul_smul] at hdiff
    have heq := add_right_cancel hdiff
    have hsc : (1 + Complex.I) • W12Complex.value (W22Complex.lowerOrder v1) = 0 := by
      rw [add_smul, one_smul]; nth_rw 1 [← heq]; rw [← add_smul]; simp
    exact hv1_val_ne ((smul_eq_zero.mp hsc).resolve_left fun hc ↦ by
      have hre := congrArg Complex.re hc; norm_num at hre)
  · rw [hFv1, hFu1, hFv2, hdom, hu1_val, hv1_val, ZeroMemClass.coe_zero,
      ← W12Complex.valueL_apply, map_smul, ← W12Complex.valueL_apply, map_zero, smul_zero,
      add_zero, sub_neg_eq_add, one_pow, one_smul, mul_one, W12Complex.valueL_apply, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, one_smul, add_zero]

end Erratum447

/-! ### 2. Half-integer / integer `2√c` assumption for Eq. `(4.1)` (`main.tex:558`) -/

section Erratum558

/-- Counterexample to `main.tex:558` for Eq. `(4.1)`: at `c = 4 > 1`, `2 √c = 4` is an
integer, yet `sin(2 √c · n π) = 0` for every `n : ℕ`, so `sin(2 √c · n π) = O(n^{-1/2})`. -/
theorem erratum_558_thetaAssum_halfInt :
    (1 : ℝ) < 4 ∧
      2 * Real.sqrt 4 = ((4 : ℤ) : ℝ) ∧
      (∀ n : ℕ, Real.sin (2 * Real.sqrt 4 * (n : ℝ) * Real.pi) = 0) ∧
      (∀ C : ℝ, 0 < C → ∀ n : ℕ, 1 ≤ n →
        ‖Real.sin (2 * Real.sqrt 4 * (n : ℝ) * Real.pi)‖ ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (fun n : ℕ ↦ Real.sin (2 * Real.sqrt 4 * (n : ℝ) * Real.pi)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsin : ∀ n : ℕ, Real.sin (2 * Real.sqrt 4 * (n : ℝ) * Real.pi) = 0 := fun n ↦ by
    rw [h4, show 2 * 2 * (n : ℝ) * Real.pi = ((4 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (4 * n)
  refine ⟨by norm_num, by rw [h4]; norm_num, hsin, ?_, ?_⟩
  · intro C hC n _; rw [hsin n, norm_zero]; positivity
  · simpa [hsin] using Asymptotics.isBigO_zero (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop

end Erratum558

/-! ### 3–4. Spectral parameters, Eq. `(4.39)` boundary error, and Eqs. `(4.47)`–`(4.48)` -/

section SpectralParameters

/-- Discriminant `Δ` in Eq. `(4.3)` (`main.tex:575`). -/
def deltaN (c : ℝ) (n : ℕ) : ℝ :=
  (8 * c * (c - 1) * Real.pi ^ 2 * (n : ℝ) ^ 2) ^ 2 +
    32 * (c + 1) * (c * Real.pi * (n : ℝ)) ^ 2 + 4 * c ^ 2

/-- Resolvent frequency `ω_n` in Eq. `(4.3)` (`main.tex:575`). -/
def omegaN (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 + 2 * c +
    Real.sqrt (deltaN c n)) / (4 * c))

/-- Imaginary-axis spectral parameter `λ = i ω_n` (`main.tex:573`). -/
def lamN (c : ℝ) (n : ℕ) : ℂ := Complex.I * (omegaN c n : ℂ)

/-- Real square-root term `√((1 - c)² + 4 c / ω_n²)` in Eqs. `(4.26)`–`(4.27)`. -/
def alphaDiscN (c : ℝ) (n : ℕ) : ℝ := Real.sqrt ((1 - c) ^ 2 + 4 * c / (omegaN c n) ^ 2)

/-- Coupling eigenvalue `α_+` (`main.tex:793`). -/
def alphaPlus (c : ℝ) (n : ℕ) : ℂ := (lamN c n / 2) * ((c - 1 + alphaDiscN c n : ℝ) : ℂ)

/-- Coupling eigenvalue `α_-` (`main.tex:797`). -/
def alphaMinus (c : ℝ) (n : ℕ) : ℂ := (lamN c n / 2) * ((c - 1 - alphaDiscN c n : ℝ) : ℂ)

/-- Left characteristic speed `μ_+` (`main.tex:801`). -/
def muPlus (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * c) / Real.sqrt (c + 1 - Real.sqrt ((c - 1) ^ 2 + 4 * c / (omegaN c n) ^ 2))

/-- Left characteristic speed `μ_-` (`main.tex:801`). -/
def muMinus (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * c) / Real.sqrt (c + 1 + Real.sqrt ((c - 1) ^ 2 + 4 * c / (omegaN c n) ^ 2))

/-- Right-hand side of Eq. `(4.39)` (`main.tex:871`) evaluated at `x ∈ ℝ` given `ω₂⁺(-1)`. -/
def sol2PlusRHS (c : ℝ) (n : ℕ) (ω2m1 : ℂ) (x : ℝ) : ℂ :=
  ω2m1 * Complex.exp ((muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)) * (x + 1)) +
    (alphaMinus c n / (2 * (n : ℂ) * Real.pi * Complex.I +
        (muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)))) *
      (Complex.exp (-2 * Complex.I * (n : ℂ) * Real.pi * (x : ℂ)) +
        Complex.exp ((muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)) * (x + 1)))

/-- Real part `a` in the discriminant of `η_±` (`main.tex:639`). -/
def etaA (c d : ℝ) (n : ℕ) : ℝ :=
  -(1 - c) ^ 2 + d ^ 2 * (omegaN c n) ^ 2 - 4 * c / (omegaN c n) ^ 2

/-- Imaginary part `b` in the discriminant of `η_±` (`main.tex:641`). -/
def etaB (c d : ℝ) (n : ℕ) : ℝ := -2 * d * ((1 - c) * omegaN c n + 2 * c / omegaN c n)

/-- Modulus `r = √(a² + b²)` in `main.tex:635`. -/
def etaR (c d : ℝ) (n : ℕ) : ℝ := Real.sqrt ((etaA c d n) ^ 2 + (etaB c d n) ^ 2)

/-- Argument `φ` satisfying `cos φ = a / r` and `sin φ = b / r` (`main.tex:635`). -/
def etaPhi (c d : ℝ) (n : ℕ) : ℝ :=
  Complex.arg ((etaA c d n : ℂ) + Complex.I * (etaB c d n : ℂ))

/-- Principal square-root factor `ω_n √r e^{i φ / 2}` in `main.tex:631`. -/
def etaSqrtTerm (c d : ℝ) (n : ℕ) : ℂ :=
  (omegaN c n : ℂ) * (Real.sqrt (etaR c d n) : ℂ) *
    Complex.exp (Complex.I * ((etaPhi c d n / 2 : ℝ) : ℂ))

/-- Damped-region decoupling root `η_+` (`main.tex:631`). -/
def etaPlus (c d : ℝ) (n : ℕ) : ℂ :=
  (-lamN c n * (1 + lamN c n * (d : ℂ) - (c : ℂ)) + etaSqrtTerm c d n) /
    (2 * (1 + lamN c n * (d : ℂ)))

/-- Damped-region decoupling root `η_-` (`main.tex:631`). -/
def etaMinus (c d : ℝ) (n : ℕ) : ℂ :=
  (-lamN c n * (1 + lamN c n * (d : ℂ) - (c : ℂ)) - etaSqrtTerm c d n) /
    (2 * (1 + lamN c n * (d : ℂ)))

/-- Squared wavenumber `β_+²` (`main.tex:675`). -/
def betaPlusSq (c d : ℝ) (n : ℕ) : ℂ :=
  ((c : ℂ) * (lamN c n) ^ 2 - lamN c n * etaPlus c d n * (1 + lamN c n * (d : ℂ))) /
    ((c : ℂ) * (1 + lamN c n * (d : ℂ)))

/-- Squared wavenumber `β_-²` (`main.tex:675`). -/
def betaMinusSq (c d : ℝ) (n : ℕ) : ℂ :=
  ((c : ℂ) * (lamN c n) ^ 2 - lamN c n * etaMinus c d n * (1 + lamN c n * (d : ℂ))) /
    ((c : ℂ) * (1 + lamN c n * (d : ℂ)))

/-- Transmission coefficient `A_n` in Eq. `(4.42)` (`main.tex:892`). -/
def coeffAn (c d : ℝ) (n : ℕ) : ℂ :=
  (etaMinus c d n - alphaPlus c n) / (etaPlus c d n - alphaPlus c n)

/-- Transmission coefficient `B_n` in Eq. `(4.43)` (`main.tex:898`). -/
def coeffBn (c d : ℝ) (n : ℕ) : ℂ :=
  (alphaPlus c n * (etaPlus c d n - etaMinus c d n) *
      (((muPlus c n / muMinus c n - 1 : ℝ) : ℂ))) /
    (2 * lamN c n * (etaPlus c d n - alphaPlus c n))

/-- Transmission coefficient `A_n'` in Eq. `(4.45)` (`main.tex:919`). -/
def coeffAnPrime (c d : ℝ) (n : ℕ) : ℂ :=
  (betaMinusSq c d n * (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaPlus c d n)) /
    (betaPlusSq c d n * (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaMinus c d n))

/-- Transmission coefficient `B_n'` in Eq. `(4.46)` (`main.tex:927`). -/
def coeffBnPrime (c d : ℝ) (n : ℕ) : ℂ :=
  (Complex.I * (n : ℂ) * (Real.pi : ℂ) * alphaPlus c n *
      (etaPlus c d n - etaMinus c d n) * (((muPlus c n / muMinus c n - 1 : ℝ) : ℂ))) /
    ((muPlus c n : ℂ) * betaPlusSq c d n *
      (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaMinus c d n))

theorem deltaN_def (c : ℝ) (n : ℕ) : deltaN c n = (8 * c * (c - 1) * Real.pi ^ 2 *
    (n : ℝ) ^ 2) ^ 2 + 32 * (c + 1) * (c * Real.pi * (n : ℝ)) ^ 2 + 4 * c ^ 2 := rfl
theorem omegaN_def (c : ℝ) (n : ℕ) : omegaN c n = Real.sqrt ((8 * c * (c + 1) * (n : ℝ) ^ 2 *
    Real.pi ^ 2 + 2 * c + Real.sqrt (deltaN c n)) / (4 * c)) := rfl
theorem lamN_def (c : ℝ) (n : ℕ) : lamN c n = Complex.I * (omegaN c n : ℂ) := rfl
theorem alphaDiscN_def (c : ℝ) (n : ℕ) : alphaDiscN c n =
    Real.sqrt ((1 - c) ^ 2 + 4 * c / (omegaN c n) ^ 2) := rfl
theorem alphaPlus_def (c : ℝ) (n : ℕ) : alphaPlus c n =
    (lamN c n / 2) * ((c - 1 + alphaDiscN c n : ℝ) : ℂ) := rfl
theorem alphaMinus_def (c : ℝ) (n : ℕ) : alphaMinus c n =
    (lamN c n / 2) * ((c - 1 - alphaDiscN c n : ℝ) : ℂ) := rfl
theorem muPlus_def (c : ℝ) (n : ℕ) : muPlus c n = Real.sqrt (2 * c) /
    Real.sqrt (c + 1 - Real.sqrt ((c - 1) ^ 2 + 4 * c / (omegaN c n) ^ 2)) := rfl
theorem muMinus_def (c : ℝ) (n : ℕ) : muMinus c n = Real.sqrt (2 * c) /
    Real.sqrt (c + 1 + Real.sqrt ((c - 1) ^ 2 + 4 * c / (omegaN c n) ^ 2)) := rfl
theorem sol2PlusRHS_def (c : ℝ) (n : ℕ) (ω2m1 : ℂ) (x : ℝ) : sol2PlusRHS c n ω2m1 x =
    ω2m1 * Complex.exp ((muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)) * (x + 1)) +
      (alphaMinus c n / (2 * (n : ℂ) * Real.pi * Complex.I +
          (muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)))) *
        (Complex.exp (-2 * Complex.I * (n : ℂ) * Real.pi * (x : ℂ)) +
          Complex.exp ((muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)) * (x + 1))) := rfl
theorem etaA_def (c d : ℝ) (n : ℕ) : etaA c d n =
    -(1 - c) ^ 2 + d ^ 2 * (omegaN c n) ^ 2 - 4 * c / (omegaN c n) ^ 2 := rfl
theorem etaB_def (c d : ℝ) (n : ℕ) : etaB c d n =
    -2 * d * ((1 - c) * omegaN c n + 2 * c / omegaN c n) := rfl
theorem etaR_def (c d : ℝ) (n : ℕ) : etaR c d n =
    Real.sqrt ((etaA c d n) ^ 2 + (etaB c d n) ^ 2) := rfl
theorem etaPhi_def (c d : ℝ) (n : ℕ) : etaPhi c d n =
    Complex.arg ((etaA c d n : ℂ) + Complex.I * (etaB c d n : ℂ)) := rfl
theorem etaSqrtTerm_def (c d : ℝ) (n : ℕ) : etaSqrtTerm c d n = (omegaN c n : ℂ) *
    (Real.sqrt (etaR c d n) : ℂ) * Complex.exp (Complex.I * ((etaPhi c d n / 2 : ℝ) : ℂ)) := rfl
theorem etaPlus_def (c d : ℝ) (n : ℕ) : etaPlus c d n = (-lamN c n * (1 + lamN c n * (d : ℂ) -
    (c : ℂ)) + etaSqrtTerm c d n) / (2 * (1 + lamN c n * (d : ℂ))) := rfl
theorem etaMinus_def (c d : ℝ) (n : ℕ) : etaMinus c d n = (-lamN c n * (1 + lamN c n * (d : ℂ) -
    (c : ℂ)) - etaSqrtTerm c d n) / (2 * (1 + lamN c n * (d : ℂ))) := rfl
theorem betaPlusSq_def (c d : ℝ) (n : ℕ) : betaPlusSq c d n = ((c : ℂ) * (lamN c n) ^ 2 -
    lamN c n * etaPlus c d n * (1 + lamN c n * (d : ℂ))) / ((c : ℂ) *
      (1 + lamN c n * (d : ℂ))) := rfl
theorem betaMinusSq_def (c d : ℝ) (n : ℕ) : betaMinusSq c d n = ((c : ℂ) * (lamN c n) ^ 2 -
    lamN c n * etaMinus c d n * (1 + lamN c n * (d : ℂ))) / ((c : ℂ) *
      (1 + lamN c n * (d : ℂ))) := rfl
theorem coeffAn_def (c d : ℝ) (n : ℕ) : coeffAn c d n =
    (etaMinus c d n - alphaPlus c n) / (etaPlus c d n - alphaPlus c n) := rfl
theorem coeffBn_def (c d : ℝ) (n : ℕ) : coeffBn c d n = (alphaPlus c n *
    (etaPlus c d n - etaMinus c d n) * (((muPlus c n / muMinus c n - 1 : ℝ) : ℂ))) /
      (2 * lamN c n * (etaPlus c d n - alphaPlus c n)) := rfl
theorem coeffAnPrime_def (c d : ℝ) (n : ℕ) : coeffAnPrime c d n =
    (betaMinusSq c d n * (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaPlus c d n)) /
      (betaPlusSq c d n * (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaMinus c d n)) := rfl
theorem coeffBnPrime_def (c d : ℝ) (n : ℕ) : coeffBnPrime c d n =
    (Complex.I * (n : ℂ) * (Real.pi : ℂ) * alphaPlus c n * (etaPlus c d n - etaMinus c d n) *
      (((muPlus c n / muMinus c n - 1 : ℝ) : ℂ))) / ((muPlus c n : ℂ) * betaPlusSq c d n *
        (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaMinus c d n)) := rfl

private lemma deltaN_pos {c : ℝ} (hc : 1 < c) (n : ℕ) : 0 < deltaN c n := by
  rw [deltaN_def]; have h4 : 0 < 4 * c ^ 2 := by positivity
  linarith [sq_nonneg (8 * c * (c - 1) * Real.pi ^ 2 * (n : ℝ) ^ 2),
    show 0 ≤ 32 * (c + 1) * (c * Real.pi * (n : ℝ)) ^ 2 by positivity]

private lemma omegaN_pos {c : ℝ} (hc : 1 < c) (n : ℕ) : 0 < omegaN c n := by
  rw [omegaN_def, Real.sqrt_pos]; have hc0 : 0 < c := by linarith
  have ht : 0 ≤ 8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 := by positivity
  exact div_pos (by linarith [Real.sqrt_nonneg (deltaN c n)]) (by linarith)

private lemma one_lt_omegaN {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) : 1 < omegaN c n := by
  rw [omegaN_def, Real.lt_sqrt (by norm_num), one_pow]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hc0 : 0 < c := by linarith
  have h8 : 32 * c < 8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith : 1 ≤ (n : ℝ) ^ 2) hpi2
      (by norm_num) (by positivity)) (show 0 ≤ 8 * c * (c + 1) by positivity)]
  exact (one_lt_div (by positivity)).mpr (by linarith [Real.sqrt_nonneg (deltaN c n)])

private lemma alphaDiscN_eq_sub {c : ℝ} (n : ℕ) :
    alphaDiscN c n = Real.sqrt ((c - 1) ^ 2 + 4 * c / (omegaN c n) ^ 2) := by
  rw [alphaDiscN_def, show (1 - c) ^ 2 = (c - 1) ^ 2 by ring]

private lemma lamN_ne_zero {c : ℝ} (hc : 1 < c) (n : ℕ) : lamN c n ≠ 0 := by
  intro h; have him := congrArg Complex.im h; rw [lamN_def] at him; simp at him
  linarith [omegaN_pos hc n]

private lemma one_add_lamN_sq_ne_zero {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) :
    1 + (lamN c n) ^ 2 ≠ 0 := by
  rw [lamN_def, mul_pow, Complex.I_sq, show 1 + (-1 : ℂ) * (omegaN c n : ℂ) ^ 2 =
    ((1 - (omegaN c n) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_ne_zero.mpr (by nlinarith [one_lt_omegaN hc hn])

private lemma alphaMinus_ne_zero {c : ℝ} (hc : 1 < c) (n : ℕ) : alphaMinus c n ≠ 0 := by
  rw [alphaMinus_def]
  have hω := omegaN_pos hc n
  have hlt : c - 1 < alphaDiscN c n := by
    rw [alphaDiscN_def, Real.lt_sqrt (by linarith)]
    have hdiv : 0 < 4 * c / (omegaN c n) ^ 2 := by positivity
    nlinarith [show (1 - c) ^ 2 = (c - 1) ^ 2 by ring]
  exact mul_ne_zero (div_ne_zero (lamN_ne_zero hc n) (by norm_num))
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlt.ne))

private lemma muMinus_pos {c : ℝ} (hc : 1 < c) (n : ℕ) : 0 < muMinus c n := by
  rw [muMinus_def]; have hc0 : 0 < c := by linarith
  have hden : 0 < c + 1 + Real.sqrt ((c - 1) ^ 2 + 4 * c / (omegaN c n) ^ 2) := by
    linarith [Real.sqrt_nonneg ((c - 1) ^ 2 + 4 * c / (omegaN c n) ^ 2)]
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hden)

private lemma lamN_sub_alphaMinus_div_eq {c : ℝ} (hc : 1 < c) (n : ℕ) :
    lamN c n - alphaMinus c n / (c : ℂ) =
      Complex.I * ((omegaN c n * (c + 1 + alphaDiscN c n) / (2 * c) : ℝ) : ℂ) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [alphaMinus_def, lamN_def]; push_cast; field_simp [hc0]; ring

/-- Counterexample to Eq. `(4.39)` (`main.tex:871`): for every `c > 1`, `n ≥ 1`, and boundary
value `ω₂⁺(-1) : ℂ`, the right-hand side of Eq. `(4.39)` evaluated at `x = -1` equals
`ω₂⁺(-1) + 2 α_- / (2 i n π + μ_- (λ - α_- / c)) ≠ ω₂⁺(-1)`. -/
theorem erratum_871_sol2_boundary {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) (ω2m1 : ℂ) :
    alphaMinus c n ≠ 0 ∧
      2 * (n : ℂ) * Real.pi * Complex.I +
        (muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)) ≠ 0 ∧
      sol2PlusRHS c n ω2m1 (-1) =
        ω2m1 + (2 : ℂ) * alphaMinus c n /
          (2 * (n : ℂ) * Real.pi * Complex.I +
            (muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ))) ∧
      sol2PlusRHS c n ω2m1 (-1) ≠ ω2m1 := by
  have hα := alphaMinus_ne_zero hc n
  have hden : 2 * (n : ℂ) * Real.pi * Complex.I +
      (muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0
    rw [lamN_sub_alphaMinus_div_eq hc n, show 2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I =
        Complex.I * ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (muMinus c n : ℂ) * (Complex.I * ((omegaN c n * (c + 1 + alphaDiscN c n) / (2 * c) : ℝ)
        : ℂ)) = Complex.I * ((muMinus c n * (omegaN c n * (c + 1 + alphaDiscN c n) / (2 * c)) : ℝ)
          : ℂ) by push_cast; ring] at him
    simp only [Complex.add_im, Complex.I_mul_im, Complex.ofReal_re, Complex.zero_im] at him
    have hω := omegaN_pos hc n; have hμ := muMinus_pos hc n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hpi := Real.pi_pos; have hdisc : 0 ≤ alphaDiscN c n := Real.sqrt_nonneg _
    linarith [show 0 < 2 * (n : ℝ) * Real.pi by positivity,
      show 0 < muMinus c n * (omegaN c n * (c + 1 + alphaDiscN c n) / (2 * c)) by positivity]
  have heval : sol2PlusRHS c n ω2m1 (-1) = ω2m1 + (2 : ℂ) * alphaMinus c n /
      (2 * (n : ℂ) * Real.pi * Complex.I +
        (muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ))) := by
    rw [sol2PlusRHS_def,
      show (muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ)) * (((-1 : ℝ) : ℂ) + 1) =
        0 by norm_num,
      show -2 * Complex.I * (n : ℂ) * (Real.pi : ℂ) * ((-1 : ℝ) : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_zero, Complex.exp_nat_mul_two_pi_mul_I]; ring
  refine ⟨hα, hden, heval, ?_⟩
  rw [heval]; intro hEq
  have hquot : (2 : ℂ) * alphaMinus c n / (2 * (n : ℂ) * Real.pi * Complex.I +
      (muMinus c n : ℂ) * (lamN c n - alphaMinus c n / (c : ℂ))) = 0 := by
    simpa using sub_eq_zero.mpr hEq
  rcases div_eq_zero_iff.mp hquot with hnum | hdz
  · exact hα ((mul_eq_zero.mp hnum).resolve_left (by norm_num))
  · exact hden hdz

private lemma one_add_lamN_mul_ne_zero (c d : ℝ) (n : ℕ) : (1 : ℂ) + lamN c n * (d : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; rw [lamN_def] at hre; simp at hre

private lemma etaSqrtTerm_sq {c : ℝ} (hc : 1 < c) (d : ℝ) (n : ℕ) : (etaSqrtTerm c d n) ^ 2 =
    (lamN c n * (1 + lamN c n * (d : ℂ) - (c : ℂ))) ^ 2 -
      4 * (c : ℂ) * (1 + lamN c n * (d : ℂ)) := by
  let z : ℂ := (etaA c d n : ℂ) + Complex.I * (etaB c d n : ℂ)
  have hz_norm : etaR c d n = ‖z‖ := by
    rw [etaR_def, show (etaA c d n) ^ 2 + (etaB c d n) ^ 2 = ‖z‖ ^ 2 by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring, Real.sqrt_sq (norm_nonneg _)]
  have hsq1 : (etaSqrtTerm c d n) ^ 2 = (omegaN c n : ℂ) ^ 2 * z := by
    rw [etaSqrtTerm_def]
    by_cases hz : z = 0
    · rw [show etaR c d n = 0 from by rw [hz_norm, hz, norm_zero], hz, Real.sqrt_zero,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_pow two_ne_zero, mul_zero]
    · have hsqr : (Real.sqrt (etaR c d n) : ℂ) ^ 2 = (‖z‖ : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by rw [hz_norm]; exact norm_nonneg _), hz_norm]
      have hexp : (Complex.exp (Complex.I * ((etaPhi c d n / 2 : ℝ) : ℂ))) ^ 2 =
          Complex.exp ((z.arg : ℂ) * Complex.I) := by
        rw [sq, ← Complex.exp_add, etaPhi_def]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, hsqr, hexp, mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  rw [hsq1]
  have hω : (omegaN c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omegaN_pos hc n).ne'
  dsimp only [z]; rw [etaA_def, etaB_def, lamN_def]; push_cast; field_simp [hω]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  ring_nf; rw [hI3, hI4, Complex.I_sq]; ring

private lemma etaPlus_add_etaMinus (c d : ℝ) (n : ℕ) :
    (1 + lamN c n * (d : ℂ)) * (etaPlus c d n + etaMinus c d n) =
      -lamN c n * (1 + lamN c n * (d : ℂ) - (c : ℂ)) := by
  have hD := one_add_lamN_mul_ne_zero c d n; rw [etaPlus_def, etaMinus_def]; field_simp [hD]; ring

private lemma etaPlus_mul_etaMinus {c : ℝ} (hc : 1 < c) (d : ℝ) (n : ℕ) :
    (1 + lamN c n * (d : ℂ)) * (etaPlus c d n * etaMinus c d n) = (c : ℂ) := by
  have hD := one_add_lamN_mul_ne_zero c d n
  rw [etaPlus_def, etaMinus_def]; field_simp [hD]; linear_combination -(etaSqrtTerm_sq hc d n)

private lemma etaPlus_quadratic {c : ℝ} (hc : 1 < c) (d : ℝ) (n : ℕ) :
    (1 + lamN c n * (d : ℂ)) * (etaPlus c d n) ^ 2 +
      lamN c n * (1 + lamN c n * (d : ℂ) - (c : ℂ)) * etaPlus c d n + (c : ℂ) = 0 := by
  linear_combination etaPlus c d n * (etaPlus_add_etaMinus c d n) - etaPlus_mul_etaMinus hc d n

private lemma etaMinus_quadratic {c : ℝ} (hc : 1 < c) (d : ℝ) (n : ℕ) :
    (1 + lamN c n * (d : ℂ)) * (etaMinus c d n) ^ 2 +
      lamN c n * (1 + lamN c n * (d : ℂ) - (c : ℂ)) * etaMinus c d n + (c : ℂ) = 0 := by
  linear_combination etaMinus c d n * (etaPlus_add_etaMinus c d n) - etaPlus_mul_etaMinus hc d n

private lemma alphaPlus_quadratic {c : ℝ} (hc : 1 < c) (n : ℕ) :
    (alphaPlus c n) ^ 2 - lamN c n * ((c : ℂ) - 1) * alphaPlus c n + (c : ℂ) = 0 := by
  have hω : (omegaN c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omegaN_pos hc n).ne'
  have hdiscC : ((alphaDiscN c n : ℂ) ^ 2) =
      ((1 - c : ℝ) : ℂ) ^ 2 + 4 * (c : ℂ) / (omegaN c n : ℂ) ^ 2 := by
    exact_mod_cast (by rw [alphaDiscN_def, Real.sq_sqrt (by positivity)])
  have hlam_sq : (Complex.I * (omegaN c n : ℂ)) ^ 2 = -(omegaN c n : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [alphaPlus_def, lamN_def]
  calc ((Complex.I * (omegaN c n : ℂ) / 2) * ((c - 1 + alphaDiscN c n : ℝ) : ℂ)) ^ 2 -
        (Complex.I * (omegaN c n : ℂ)) * ((c : ℂ) - 1) *
          ((Complex.I * (omegaN c n : ℂ) / 2) * ((c - 1 + alphaDiscN c n : ℝ) : ℂ)) + (c : ℂ)
      = ((Complex.I * (omegaN c n : ℂ)) ^ 2 / 4) *
          ((alphaDiscN c n : ℂ) ^ 2 - ((c : ℂ) - 1) ^ 2) + (c : ℂ) := by push_cast; ring
    _ = (-(omegaN c n : ℂ) ^ 2 / 4) * (4 * (c : ℂ) / (omegaN c n : ℂ) ^ 2) + (c : ℂ) := by
          rw [hlam_sq, hdiscC]; push_cast; ring
    _ = 0 := by field_simp [hω]; ring

private lemma omegaN_sq_quadratic {c : ℝ} (hc : 1 < c) (n : ℕ) :
    (omegaN c n) ^ 4 - ((c + 1) * (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) + 1) * (omegaN c n) ^ 2 +
      c * (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) ^ 2 = 0 := by
  have hc0 : 0 < c := by linarith
  have hsq : 4 * c * (omegaN c n) ^ 2 =
      8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 + 2 * c + Real.sqrt (deltaN c n) := by
    rw [omegaN_def, Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
  have hd : (4 * c * (omegaN c n) ^ 2 -
      (8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 + 2 * c)) ^ 2 = deltaN c n := by
    rw [show 4 * c * (omegaN c n) ^ 2 - (8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 + 2 * c) =
      Real.sqrt (deltaN c n) by linarith, Real.sq_sqrt (deltaN_pos hc n).le]
  have h16 : 16 * c ^ 2 * ((omegaN c n) ^ 4 - ((c + 1) * (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) + 1) *
      (omegaN c n) ^ 2 + c * (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) ^ 2) = 0 := by
    rw [show 16 * c ^ 2 * ((omegaN c n) ^ 4 - ((c + 1) * (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) + 1) *
        (omegaN c n) ^ 2 + c * (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) ^ 2) =
        (4 * c * (omegaN c n) ^ 2 - (8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 + 2 * c)) ^ 2 -
          deltaN c n by rw [deltaN_def]; ring, hd, sub_self]
  exact (mul_eq_zero.mp h16).resolve_left (by positivity)

private lemma c_add_one_sub_alphaDiscN_pos {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) :
    0 < c + 1 - alphaDiscN c n := by
  have hω1 : 1 < (omegaN c n) ^ 2 := by nlinarith [one_lt_omegaN hc hn]
  have hc0 : 0 < c := by linarith
  have hdiv : 4 * c / (omegaN c n) ^ 2 < 4 * c := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have hsq : alphaDiscN c n < c + 1 := by
    rw [alphaDiscN_def, Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

private lemma muPlus_pos {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) : 0 < muPlus c n := by
  rw [muPlus_def, ← alphaDiscN_eq_sub]
  exact div_pos (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_pos.mpr (c_add_one_sub_alphaDiscN_pos hc hn))

private lemma muPlus_mul_lamN_sub_alphaPlus_div {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) :
    (muPlus c n : ℂ) * (lamN c n - alphaPlus c n / (c : ℂ)) =
      2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I := by
  have hc0 : 0 < c := by linarith
  have hω := omegaN_pos hc n; have hsub_pos := c_add_one_sub_alphaDiscN_pos hc hn
  have hω2 : 4 * c * (omegaN c n) ^ 2 ≥ 8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 + 2 * c := by
    rw [omegaN_def, Real.sq_sqrt (by positivity)]
    have h4c : 4 * c * ((8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 + 2 * c +
        Real.sqrt (deltaN c n)) / (4 * c)) =
        8 * c * (c + 1) * (n : ℝ) ^ 2 * Real.pi ^ 2 + 2 * c + Real.sqrt (deltaN c n) := by
      field_simp [hc0.ne']
    linarith [Real.sqrt_nonneg (deltaN c n)]
  have hlhs_nonneg : 0 ≤ (c + 1) * (omegaN c n) ^ 2 - 8 * c * Real.pi ^ 2 * (n : ℝ) ^ 2 := by
    have h2 : 0 ≤ 2 * (c - 1) ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2 + (c + 1) / 2 := by positivity
    nlinarith
  have hsq_eq : ((c + 1) * (omegaN c n) ^ 2 - 8 * c * Real.pi ^ 2 * (n : ℝ) ^ 2) ^ 2 =
      ((omegaN c n) ^ 2 * alphaDiscN c n) ^ 2 := by
    rw [mul_pow, alphaDiscN_def, Real.sq_sqrt (by positivity),
      show ((omegaN c n) ^ 2) ^ 2 * ((1 - c) ^ 2 + 4 * c / (omegaN c n) ^ 2) =
        (1 - c) ^ 2 * (omegaN c n) ^ 4 + 4 * c * (omegaN c n) ^ 2 by field_simp [hω.ne']]
    linear_combination 4 * c * (omegaN_sq_quadratic hc n)
  have heq1 : (c + 1) * (omegaN c n) ^ 2 - 8 * c * Real.pi ^ 2 * (n : ℝ) ^ 2 =
      (omegaN c n) ^ 2 * alphaDiscN c n :=
    (sq_eq_sq₀ hlhs_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp hsq_eq
  have heq2 : (omegaN c n) ^ 2 * (c + 1 - alphaDiscN c n) = 8 * c * Real.pi ^ 2 * (n : ℝ) ^ 2 := by
    linarith
  have hreal_sq : (muPlus c n * (omegaN c n * (c + 1 - alphaDiscN c n) / (2 * c))) ^ 2 =
      (2 * (n : ℝ) * Real.pi) ^ 2 := by
    have hdiv : (muPlus c n * (omegaN c n * (c + 1 - alphaDiscN c n) / (2 * c))) ^ 2 =
        (omegaN c n) ^ 2 * (c + 1 - alphaDiscN c n) / (2 * c) := by
      rw [muPlus_def, ← alphaDiscN_eq_sub, mul_pow, div_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hsub_pos.le]; field_simp [hsub_pos.ne', hc0.ne']
    rw [hdiv, heq2]; field_simp [hc0.ne']; norm_num
  have hμ := muPlus_pos hc hn
  have hreal := (sq_eq_sq₀ (by positivity) (by positivity)).mp hreal_sq
  have hsplit : lamN c n - alphaPlus c n / (c : ℂ) =
      Complex.I * ((omegaN c n * (c + 1 - alphaDiscN c n) / (2 * c) : ℝ) : ℂ) := by
    rw [alphaPlus_def, lamN_def]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hc0.ne']; ring
  rw [hsplit, show (muPlus c n : ℂ) *
      (Complex.I * ((omegaN c n * (c + 1 - alphaDiscN c n) / (2 * c) : ℝ) : ℂ)) =
      ((muPlus c n * (omegaN c n * (c + 1 - alphaDiscN c n) / (2 * c)) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, hreal]; push_cast; ring

private lemma betaPlusSq_eq {c : ℝ} (hc : 1 < c) (d : ℝ) (n : ℕ) :
    betaPlusSq c d n = lamN c n * (lamN c n + etaMinus c d n) / (c : ℂ) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hD := one_add_lamN_mul_ne_zero c d n
  rw [betaPlusSq_def]; field_simp [hc0, hD]
  linear_combination -lamN c n * (etaPlus_add_etaMinus c d n)

private lemma betaPlusSq_ne_zero {c : ℝ} (hc : 1 < c) (d : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    betaPlusSq c d n ≠ 0 := by
  rw [betaPlusSq_eq hc d n]; have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine div_ne_zero (mul_ne_zero (lamN_ne_zero hc n) ?_) hc0
  intro hzero
  have hq := etaMinus_quadratic hc d n
  rw [eq_neg_of_add_eq_zero_right hzero, show (1 + lamN c n * (d : ℂ)) * (-lamN c n) ^ 2 +
      lamN c n * (1 + lamN c n * (d : ℂ) - (c : ℂ)) * (-lamN c n) + (c : ℂ) =
      (c : ℂ) * (1 + (lamN c n) ^ 2) by ring] at hq
  exact one_add_lamN_sq_ne_zero hc hn ((mul_eq_zero.mp hq).resolve_left hc0)

private lemma etaPlus_sub_alphaPlus_ne_zero {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d)
    {n : ℕ} (hn : 1 ≤ n) : etaPlus c d n - alphaPlus c n ≠ 0 := by
  intro h; have hqp := etaPlus_quadratic hc d n; rw [sub_eq_zero.mp h] at hqp
  have hα := alphaPlus_quadratic hc n
  have hdiff : lamN c n * (d : ℂ) * alphaPlus c n * (alphaPlus c n + lamN c n) = 0 := by
    linear_combination hqp - hα
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rcases mul_eq_zero.mp h1 with h11 | hα0
    · exact absurd h11 (mul_ne_zero (lamN_ne_zero hc n) hdC)
    · rw [hα0] at hα; norm_num at hα; linarith
  · rw [eq_neg_of_add_eq_zero_left h2, show (-lamN c n) ^ 2 - lamN c n * ((c : ℂ) - 1) *
        (-lamN c n) + (c : ℂ) = (c : ℂ) * (1 + (lamN c n) ^ 2) by ring] at hα
    exact one_add_lamN_sq_ne_zero hc hn ((mul_eq_zero.mp hα).resolve_left hcC)

private lemma alphaPlus_sub_D_etaMinus_ne_zero {c : ℝ} (hc : 1 < c) {d : ℝ} (hd : 0 < d)
    {n : ℕ} (hn : 1 ≤ n) : alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaMinus c d n ≠ 0 := by
  intro h
  have hqmD : ((1 + lamN c n * (d : ℂ)) * etaMinus c d n) ^ 2 +
      lamN c n * (1 + lamN c n * (d : ℂ) - (c : ℂ)) *
        ((1 + lamN c n * (d : ℂ)) * etaMinus c d n) + (c : ℂ) * (1 + lamN c n * (d : ℂ)) = 0 := by
    linear_combination (1 + lamN c n * (d : ℂ)) * (etaMinus_quadratic hc d n)
  rw [(sub_eq_zero.mp h).symm] at hqmD; have hα := alphaPlus_quadratic hc n
  have hdiff : lamN c n * (d : ℂ) * (lamN c n * alphaPlus c n + (c : ℂ)) = 0 := by
    linear_combination hqmD - hα
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hlin := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (lamN_ne_zero hc n) hdC)
  have hquad : (c : ℂ) ^ 2 * (1 + (lamN c n) ^ 2) = 0 := by
    rw [show (c : ℂ) ^ 2 * (1 + (lamN c n) ^ 2) = (lamN c n) ^ 2 * ((alphaPlus c n) ^ 2 -
        lamN c n * ((c : ℂ) - 1) * alphaPlus c n + (c : ℂ)) - (lamN c n * alphaPlus c n +
        (c : ℂ)) * (lamN c n * alphaPlus c n - (c : ℂ) - (lamN c n) ^ 2 * ((c : ℂ) - 1)) by ring,
      hα, hlin]; ring
  exact one_add_lamN_sq_ne_zero hc hn ((mul_eq_zero.mp hquad).resolve_left (pow_ne_zero 2 hcC))

/-- Counterexample to Eqs. `(4.47)` and `(4.48)` (`main.tex:888–946`): for all `c > 1`,
`d > 0`, and `n ≥ 1`, all denominators in `A_n, B_n, A_n', B_n'` are nonzero and the exact
algebraic identities `1 - A_n A_n' = 0`, `A_n B_n' + B_n = 0`, and `A_n' B_n + B_n' = 0` hold,
making the linear system for `(c₁', c₃')` singular (`0 / 0`). -/
theorem erratum_888_946_singular_determinant {c d : ℝ} (hc : 1 < c) (hd : 0 < d)
    {n : ℕ} (hn : 1 ≤ n) :
    (etaPlus c d n - alphaPlus c n ≠ 0) ∧ (betaPlusSq c d n ≠ 0) ∧
      (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaMinus c d n ≠ 0) ∧
      (muPlus c n ≠ 0) ∧ (muMinus c n ≠ 0) ∧ (lamN c n ≠ 0) ∧
      (1 - coeffAn c d n * coeffAnPrime c d n = 0) ∧
      (coeffAn c d n * coeffBnPrime c d n + coeffBn c d n = 0) ∧
      (coeffAnPrime c d n * coeffBn c d n + coeffBnPrime c d n = 0) := by
  have hD := one_add_lamN_mul_ne_zero c d n
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hηα := etaPlus_sub_alphaPlus_ne_zero hc hd hn
  have hβp := betaPlusSq_ne_zero hc d hn
  have hαDη := alphaPlus_sub_D_etaMinus_ne_zero hc hd hn
  have hμp : muPlus c n ≠ 0 := (muPlus_pos hc hn).ne'
  have hμm : muMinus c n ≠ 0 := (muMinus_pos hc n).ne'
  have hlam := lamN_ne_zero hc n
  have hμpC : (muPlus c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμp
  have hsum := etaPlus_add_etaMinus c d n; have hqp := etaPlus_quadratic hc d n
  have hqm := etaMinus_quadratic hc d n; have hα := alphaPlus_quadratic hc n
  have hAA : 1 - coeffAn c d n * coeffAnPrime c d n = 0 := by
    rw [sub_eq_zero, coeffAn_def, coeffAnPrime_def, betaPlusSq_def, betaMinusSq_def]
    have hcle : (c : ℂ) * lamN c n - etaPlus c d n * (1 + lamN c n * (d : ℂ)) ≠ 0 := fun h0 ↦ by
      apply hβp; rw [betaPlusSq_def, show (c : ℂ) * (lamN c n) ^ 2 -
        lamN c n * etaPlus c d n * (1 + lamN c n * (d : ℂ)) = lamN c n * ((c : ℂ) * lamN c n -
          etaPlus c d n * (1 + lamN c n * (d : ℂ))) by ring, h0, mul_zero, zero_div]
    have hαDη' : alphaPlus c n - etaMinus c d n * (1 + lamN c n * (d : ℂ)) ≠ 0 := by
      simpa only [mul_comm (etaMinus c d n)] using hαDη
    field_simp [hηα, hαDη', hc0, hD, hlam, hcle]
    let D : ℂ := 1 + lamN c n * (d : ℂ); let L : ℂ := lamN c n
    let ep : ℂ := etaPlus c d n; let em : ℂ := etaMinus c d n; let al : ℂ := alphaPlus c n
    have h1 : (c : ℂ) * L - D * ep = D * (L + em) := by linear_combination -hsum
    have h2 : (c : ℂ) * L - D * em = D * (L + ep) := by linear_combination -hsum
    have h3 : (L + em) * (al - D * em) = L * al + (c : ℂ) + (al - (c : ℂ) * L) * em := by
      linear_combination -hqm
    have h4 : (L + ep) * (al - D * ep) = L * al + (c : ℂ) + (al - (c : ℂ) * L) * ep := by
      linear_combination -hqp
    apply eq_of_sub_eq_zero
    calc (ep - al) * ((c : ℂ) * L - ep * D) * (al - em * D) -
          (em - al) * ((c : ℂ) * L - em * D) * (al - ep * D)
        = (ep - al) * (((c : ℂ) * L - D * ep) * (al - D * em)) -
            (em - al) * (((c : ℂ) * L - D * em) * (al - D * ep)) := by ring
      _ = D * ((ep - al) * ((L + em) * (al - D * em)) -
            (em - al) * ((L + ep) * (al - D * ep))) := by rw [h1, h2]; ring
      _ = D * ((ep - em) * (al ^ 2 - L * ((c : ℂ) - 1) * al + (c : ℂ))) := by rw [h3, h4]; ring
      _ = 0 := by rw [hα]; ring
  have hAB : coeffAn c d n * coeffBnPrime c d n + coeffBn c d n = 0 := by
    have hInp : Complex.I * (n : ℂ) * (Real.pi : ℂ) =
        (muPlus c n : ℂ) * (lamN c n - alphaPlus c n / (c : ℂ)) / 2 := by
      linear_combination -(muPlus_mul_lamN_sub_alphaPlus_div hc hn) / 2
    have hle_ne : lamN c n + etaMinus c d n ≠ 0 := fun h0 ↦ by
      apply hβp; rw [betaPlusSq_eq hc d n, h0, mul_zero, zero_div]
    have hbn' : coeffBnPrime c d n = ((c : ℂ) * lamN c n - alphaPlus c n) *
        (alphaPlus c n * (etaPlus c d n - etaMinus c d n) *
          (((muPlus c n / muMinus c n - 1 : ℝ) : ℂ))) /
        (2 * lamN c n * (lamN c n + etaMinus c d n) *
          (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaMinus c d n)) := by
      rw [coeffBnPrime_def, hInp, betaPlusSq_eq hc d n, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero hμpC (div_ne_zero (mul_ne_zero hlam hle_ne) hc0)) hαDη)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) hle_ne) hαDη)]
      field_simp [hc0]
    rw [coeffAn_def, hbn', coeffBn_def, div_mul_div_comm, div_add_div _ _
      (mul_ne_zero hηα (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) hle_ne) hαDη))
      (mul_ne_zero (mul_ne_zero (by norm_num) hlam) hηα), div_eq_zero_iff]
    left
    have hid : (etaMinus c d n - alphaPlus c n) * ((c : ℂ) * lamN c n - alphaPlus c n) +
        (lamN c n + etaMinus c d n) *
          (alphaPlus c n - (1 + lamN c n * (d : ℂ)) * etaMinus c d n) = 0 := by
      linear_combination hα - hqm
    linear_combination (2 * lamN c n * (etaPlus c d n - alphaPlus c n) * (alphaPlus c n *
      (etaPlus c d n - etaMinus c d n) * (((muPlus c n / muMinus c n - 1 : ℝ) : ℂ)))) * hid
  have hApB : coeffAnPrime c d n * coeffBn c d n + coeffBnPrime c d n = 0 := by
    rw [eq_neg_of_add_eq_zero_right hAB,
      show coeffAnPrime c d n * -(coeffAn c d n * coeffBnPrime c d n) + coeffBnPrime c d n =
        (1 - coeffAn c d n * coeffAnPrime c d n) * coeffBnPrime c d n by ring, hAA, zero_mul]
  exact ⟨hηα, hβp, hαDη, hμp, hμm, hlam, hAA, hAB, hApB⟩

/-- Concrete witness at `c = 2`, `d = 1`, `n = 1` for `erratum_888_946_singular_determinant`. -/
theorem erratum_888_946_singular_determinant_witness :
    1 - coeffAn 2 1 1 * coeffAnPrime 2 1 1 = 0 ∧
      coeffAn 2 1 1 * coeffBnPrime 2 1 1 + coeffBn 2 1 1 = 0 ∧
      coeffAnPrime 2 1 1 * coeffBn 2 1 1 + coeffBnPrime 2 1 1 = 0 := by
  have h := erratum_888_946_singular_determinant (c := 2) (d := 1) (n := 1)
    (by norm_num) (by norm_num) le_rfl
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end SpectralParameters

/-! ### 5. Invalid cosine lower bound in Eq. `(4.56)` (`main.tex:997`) -/

section Erratum997

/-- Counterexample to the cosine lower-bound step Eq. `(4.56)` (`main.tex:997`): for `n = 1`,
`θ = 2π`, and amplitudes `a = b = 1`, the `L²(-1, 0)` integral of `a cos(2π x) - b cos(θ(x + 1))`
vanishes, whereas `max(|a|² / 2, |b|²) - min(|a|² / 2, |b|²) = 1 / 2 > 0`. -/
theorem erratum_997_cosine_lower_bound :
    let θ : ℝ := 2 * Real.pi; let a : ℂ := 1; let b : ℂ := 1
    (∫ x in (-1 : ℝ)..0,
        ‖a * (Real.cos (2 * Real.pi * x) : ℂ) - b * (Real.cos (θ * (x + 1)) : ℂ)‖ ^ 2) = 0 ∧
      (∫ x in (omegaLeft : Set ℝ),
        ‖a * (Real.cos (2 * Real.pi * x) : ℂ) - b * (Real.cos (θ * (x + 1)) : ℂ)‖ ^ 2) = 0 ∧
      max (‖a‖ ^ 2 / 2) (‖b‖ ^ 2) - min (‖a‖ ^ 2 / 2) (‖b‖ ^ 2) = 1 / 2 ∧
      (0 : ℝ) < max (‖a‖ ^ 2 / 2) (‖b‖ ^ 2) - min (‖a‖ ^ 2 / 2) (‖b‖ ^ 2) := by
  dsimp only
  have hpt : ∀ x : ℝ, ‖(1 : ℂ) * (Real.cos (2 * Real.pi * x) : ℂ) -
      (1 : ℂ) * (Real.cos (2 * Real.pi * (x + 1)) : ℂ)‖ ^ 2 = 0 := fun x ↦ by
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
    simp
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · simp_rw [hpt]; exact intervalIntegral.integral_zero
  · simp_rw [hpt]; exact integral_zero _ _

end Erratum997

/-! ### 6. Inhomogeneous Agmon trace bound in Eq. `(5.11)` (`main.tex:1091–1095`) -/

section Erratum1091

private lemma ae_eq_Ioo_full_of_left_right {p q : ℝ → ℂ}
    (hL : p =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] q)
    (hR : p =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] q) :
    p =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] q := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hL,
    (ae_restrict_iff' measurableSet_Ioo).1 hR, volume.ae_ne 0] with x hxL hxR hx0 hxI
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · exact hxL ⟨hxI.1, hlt⟩
  · exact hxR ⟨hgt, hxI.2⟩

private lemma erratum_1091_build_u1 :
    ∃ u1 : w12ZeroSubmodule volume omegaFull,
      W12Complex.value u1.1 =ᵐ[volume.restrict (omegaLeft : Set ℝ)]
        (fun x ↦ ((2 * x ^ 2 + x - 1 : ℝ) : ℂ)) ∧
      W12Complex.value u1.1 =ᵐ[volume.restrict (omegaRight : Set ℝ)]
        (fun x ↦ ((x - 1 : ℝ) : ℂ)) ∧
      W12Complex.grad u1.1 =ᵐ[volume.restrict (omegaLeft : Set ℝ)]
        (fun x ↦ ((4 * x + 1 : ℝ) : ℂ)) ∧
      W12Complex.grad u1.1 =ᵐ[volume.restrict (omegaRight : Set ℝ)] (fun _ ↦ (1 : ℂ)) := by
  let fL : ℝ → ℂ := fun x ↦ ((2 * x ^ 2 + x - 1 : ℝ) : ℂ)
  let fR : ℝ → ℂ := fun x ↦ ((x - 1 : ℝ) : ℂ)
  have hdfL : ∀ x : ℝ, deriv fL x = ((4 * x + 1 : ℝ) : ℂ) := fun x ↦ by
    have hreal : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + t - 1) (4 * x + 1) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (((hsq.const_mul 2).add (hasDerivAt_id x)).sub_const 1).congr_deriv (by ring)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).deriv
  have hdfR : ∀ x : ℝ, deriv fR x = (1 : ℂ) := fun x ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).sub_const 1)).deriv
  obtain ⟨u1L, hu1L_v, hu1L_g, hu1L_rep⟩ := W12Complex.exists_of_isInH1Interval (a := -1) (b := 0)
    (by norm_num) (isInH1Interval_of_contDiff
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ 2 * x ^ 2 + x - 1)))
  obtain ⟨u1R, hu1R_v, hu1R_g, hu1R_rep⟩ := W12Complex.exists_of_isInH1Interval (a := 0) (b := 1)
    zero_lt_one (isInH1Interval_of_contDiff
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ x - 1)))
  obtain ⟨u1, hu1_vL, hu1_vR, hu1_gL, hu1_gR⟩ := W12Complex.exists_of_piecewise (a := -1) (b := 1)
    (c := 0) (by norm_num) zero_lt_one u1L u1R (by rw [hu1L_rep, hu1R_rep]; norm_num [fL, fR])
  have hresL : W12Complex.restrictIntervalL (a := -1) (b := 1) (c := -1) (d := 0)
      le_rfl (by norm_num) u1 = u1L :=
    W12Complex.ext_value (Lp.ext ((W12Complex.value_restrictIntervalL_ae _ _ u1).trans hu1_vL))
  have hresR : W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1)
      (by norm_num) le_rfl u1 = u1R :=
    W12Complex.ext_value (Lp.ext ((W12Complex.value_restrictIntervalL_ae _ _ u1).trans hu1_vR))
  have hu1_zero : u1 ∈ w12ZeroSubmodule volume omegaFull := by
    rw [W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL (by norm_num),
      W12Complex.intervalTraceL_apply]
    have ht1 := W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1)
      (c := -1) (d := 0) (by norm_num) le_rfl (by norm_num) (by norm_num) u1
      ⟨-1, left_mem_Icc.2 (by norm_num)⟩
    have ht2 := W12Complex.intervalRepresentative_restrictIntervalL (a := -1) (b := 1)
      (c := 0) (d := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl u1
      ⟨1, right_mem_Icc.2 zero_le_one⟩
    rw [hresL, hu1L_rep] at ht1; rw [hresR, hu1R_rep] at ht2
    refine Prod.ext ?_ ?_
    · change W12Complex.intervalRepresentative (by norm_num) u1 ⟨-1, left_mem_Icc.2 (by norm_num)⟩ =
        0; rw [← ht1]; norm_num [fL]
    · change W12Complex.intervalRepresentative (by norm_num) u1 ⟨1, right_mem_Icc.2 (by norm_num)⟩ =
        0; rw [← ht2]; norm_num [fR]
  exact ⟨⟨u1, hu1_zero⟩, hu1_vL.trans hu1L_v, hu1_vR.trans hu1R_v,
    hu1_gL.trans (hu1L_g.trans (EventuallyEq.of_eq (funext hdfL))),
    hu1_gR.trans (hu1R_g.trans (EventuallyEq.of_eq (funext hdfR)))⟩

private lemma erratum_1091_build_stressSum :
    ∃ s : W12Complex volume omegaFull,
      W12Complex.value s =ᵐ[volume.restrict (omegaLeft : Set ℝ)]
        (fun x ↦ ((4 * x + 1 : ℝ) : ℂ)) ∧
      W12Complex.value s =ᵐ[volume.restrict (omegaRight : Set ℝ)] (fun _ ↦ (1 : ℂ)) ∧
      W12Complex.grad s =ᵐ[volume.restrict (omegaRight : Set ℝ)] (0 : ℝ → ℂ) := by
  let gL : ℝ → ℂ := fun x ↦ ((4 * x + 1 : ℝ) : ℂ); let gR : ℝ → ℂ := fun _ ↦ (1 : ℂ)
  obtain ⟨sL, hsL_v, _, hsL_rep⟩ := W12Complex.exists_of_isInH1Interval (a := -1) (b := 0)
    (by norm_num) (isInH1Interval_of_contDiff
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ 4 * x + 1)))
  obtain ⟨sR, hsR_v, hsR_g, hsR_rep⟩ := W12Complex.exists_of_isInH1Interval (a := 0) (b := 1)
    zero_lt_one (isInH1Interval_of_contDiff (contDiff_const : ContDiff ℝ 1 gR))
  obtain ⟨stressSum, hs_vL, hs_vR, _, hs_gR⟩ := W12Complex.exists_of_piecewise (a := -1) (b := 1)
    (c := 0) (by norm_num) zero_lt_one sL sR (by rw [hsL_rep, hsR_rep]; norm_num [gL, gR])
  exact ⟨stressSum, hs_vL.trans hsL_v, hs_vR.trans hsR_v,
    hs_gR.trans (hsR_g.trans (EventuallyEq.of_eq (funext fun x ↦ deriv_const x (1 : ℂ))))⟩

/-- Counterexample to the homogeneous Agmon trace bound Eq. `(5.11)` (`main.tex:1091–1095`):
for all `c > 0` and `d : ℝ`, there exists a nonzero `Y ∈ (coupledWaveOp c hc d).domain` with
`u¹(x) = 2x² + x - 1` on `(-1, 0)`, `u¹(x) = x - 1` on `(0, 1)`, and `v¹ = u² = v² = 0`, whose
total stress `T := u¹_x + a u²_x` restricts on `(0, 1)` to the constant function `1` (`grad = 0`),
so `C ‖T|_{(0,1)}‖^{1/2} ‖(T|_{(0,1)})_x‖^{1/2} = 0 < 1 = |T(0⁺)|` for every `C : ℝ`. -/
theorem erratum_1091_inhomogeneous_trace (c : ℝ) (hc : 0 < c) (d : ℝ) :
    ∃ Y : (coupledWaveOp c hc d).domain,
      (Y : CoupledWaveSpace c hc) ≠ 0 ∧
      W12Complex.value (Y : CoupledWaveSpace c hc).u1.1 =ᵐ[volume.restrict (omegaLeft : Set ℝ)]
        (fun x ↦ ((2 * x ^ 2 + x - 1 : ℝ) : ℂ)) ∧
      W12Complex.value (Y : CoupledWaveSpace c hc).u1.1 =ᵐ[volume.restrict (omegaRight : Set ℝ)]
        (fun x ↦ ((x - 1 : ℝ) : ℂ)) ∧
      (Y : CoupledWaveSpace c hc).v1 = 0 ∧
      (Y : CoupledWaveSpace c hc).u2 = 0 ∧
      (Y : CoupledWaveSpace c hc).v2 = 0 ∧
      let T : W12Complex volume omegaFull := domStressSum Y
      let T_R : W12Complex volume omegaRight :=
        W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num) le_rfl T
      W12Complex.value T =
        W12Complex.grad (Y : CoupledWaveSpace c hc).u1.1 +
          dampingMulL d (W12Complex.grad (domU2W12 Y).1) ∧
      W12Complex.value T_R =ᵐ[volume.restrict (omegaRight : Set ℝ)] (fun _ ↦ (1 : ℂ)) ∧
      W12Complex.grad T_R = 0 ∧
      ∀ C : ℝ, C * ‖T_R‖ ^ (1 / 2 : ℝ) * ‖W12Complex.grad T_R‖ ^ (1 / 2 : ℝ) <
        ‖W12Complex.intervalRepresentative (by norm_num : (0 : ℝ) < 1) T_R
          ⟨0, left_mem_Icc.2 zero_le_one⟩‖ := by
  obtain ⟨u1, hu1_vL, hu1_vR, hu1_gL, hu1_gR⟩ := erratum_1091_build_u1
  obtain ⟨stressSum, hs_vL, hs_vR, hs_gR⟩ := erratum_1091_build_stressSum
  have hstress : W12Complex.value stressSum =
      W12Complex.grad u1.1 + dampingMulL d (W12Complex.grad (0 : W12Complex volume omegaFull)) := by
    rw [show dampingMulL d (W12Complex.grad (0 : W12Complex volume omegaFull)) = 0 by
      simp [← W12Complex.gradL_apply], add_zero]
    exact Lp.ext (ae_eq_Ioo_full_of_left_right (hs_vL.trans hu1_gL.symm) (hs_vR.trans hu1_gR.symm))
  have hv1_zero_mem : W22Complex.lowerOrder (0 : W22Complex volume omegaFull) ∈
      w12ZeroSubmodule volume omegaFull := by
    rw [← W22Complex.lowerOrderL_apply, map_zero]
    exact (w12ZeroSubmodule volume omegaFull).zero_mem
  let Y := mkMemDomain c hc d u1 0 hv1_zero_mem 0 0 stressSum hstress
  have hY_ne : (Y : CoupledWaveSpace c hc) ≠ 0 := fun hY0 ↦ by
    have hu1_0 : W12Complex.value u1.1 = 0 := by
      have h1 := congrArg (fun W : CoupledWaveSpace c hc ↦ W.u1) hY0
      change u1 = 0 at h1; rw [h1, ZeroMemClass.coe_zero, ← W12Complex.valueL_apply, map_zero]
    have hae0 : (fun x : ℝ ↦ ((x - 1 : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
      hu1_vR.symm.trans (hu1_0 ▸ ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left
        (by norm_num)) le_rfl) (Lp.coeFn_zero ℂ 2 _))
    have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx0, hxI⟩ := (hae0.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hre := congrArg Complex.re hx0; simp at hre; linarith [hxI.2]
  have hY_u2 : (Y : CoupledWaveSpace c hc).u2 = 0 := by
    change W12Complex.value (0 : W12Complex volume omegaFull) = 0
    rw [← W12Complex.valueL_apply, map_zero]
  refine ⟨Y, hY_ne, hu1_vL, hu1_vR, ?_, hY_u2, hY_u2, ?_⟩
  · apply Subtype.ext; change W22Complex.lowerOrder (0 : W22Complex volume omegaFull) = 0
    rw [← W22Complex.lowerOrderL_apply, map_zero]
  · dsimp only
    have hdom_T : domStressSum Y = stressSum :=
      domStressSum_mkMemDomain u1 0 hv1_zero_mem 0 0 stressSum hstress
    let T_R := W12Complex.restrictIntervalL (a := -1) (b := 1) (c := 0) (d := 1) (by norm_num)
      le_rfl (domStressSum Y)
    have hTR_val : W12Complex.value T_R =ᵐ[volume.restrict (omegaRight : Set ℝ)]
        (fun _ ↦ (1 : ℂ)) := by
      dsimp only [T_R]; rw [hdom_T]
      exact (W12Complex.value_restrictIntervalL_ae _ _ stressSum).trans hs_vR
    have hTR_grad : W12Complex.grad T_R = 0 := by
      apply Lp.ext; dsimp only [T_R]; rw [hdom_T]
      exact ((W12Complex.grad_restrictIntervalL_ae _ _ stressSum).trans hs_gR).trans
        (Lp.coeFn_zero ℂ 2 _).symm
    have hTR_rep0 : W12Complex.intervalRepresentative (by norm_num : (0 : ℝ) < 1) T_R
        ⟨0, left_mem_Icc.2 zero_le_one⟩ = 1 := by
      rw [(W12Complex.intervalRepresentative_eq_iff (by norm_num : (0 : ℝ) < 1) T_R
        (ContinuousMap.const (Icc (0 : ℝ) 1) (1 : ℂ))).2 hTR_val]; rfl
    refine ⟨value_domStressSum Y, hTR_val, hTR_grad, fun C ↦ ?_⟩
    rw [hTR_grad, norm_zero, Real.zero_rpow (by norm_num), mul_zero, hTR_rep0, norm_one]; norm_num

end Erratum1091

/-! ### 7. Dominated convergence without an `L²` majorant (`main.tex:1168–1172`) -/

section Erratum1170

/-- Counterexample to applying dominated convergence from `L²` boundedness and a.e. convergence
alone (`main.tex:1168–1172`): the concentrating spike sequence `f_n = √(n+1) · 1_{(0, 1/(n+1))}` in
`L²(0, 1; ℂ)` satisfies `‖f_n‖ = 1` for all `n` while `f_n(x) → 0` for every `x ∈ (0, 1)` (and
hence a.e. on `(0, 1)`), so `¬ Tendsto (fun n ↦ ‖f_n‖) atTop (𝓝 0)`. -/
theorem erratum_1170_dct_without_domination :
    ∃ f : ℕ → Lp ℂ 2 (volume.restrict (omegaRight : Set ℝ)),
      (∀ n : ℕ, (f n : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)]
        fun x ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) *
          (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun _ ↦ (1 : ℂ)) x) ∧
      (∀ n : ℕ, ‖f n‖ = 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) *
          (if x < 1 / ((n : ℝ) + 1) then (1 : ℂ) else 0)) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume.restrict (omegaRight : Set ℝ),
        Tendsto (fun n ↦ (f n : ℝ → ℂ) x) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0) := by
  let g : ℕ → ℝ → ℂ := fun n x ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) *
    (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun _ ↦ (1 : ℂ)) x
  have hg_mem : ∀ n : ℕ, MemLp (g n) 2 (volume.restrict (omegaRight : Set ℝ)) := fun n ↦
    (((memLp_const (1 : ℂ) : MemLp _ 2 (volume.restrict (Ioo (0 : ℝ) 1))).indicator
      measurableSet_Ioo.nullMeasurableSet).const_smul (Real.sqrt ((n : ℝ) + 1) : ℂ))
  let f : ℕ → Lp ℂ 2 (volume.restrict (omegaRight : Set ℝ)) := fun n ↦ (hg_mem n).toLp (g n)
  have hae : ∀ n : ℕ, (f n : ℝ → ℂ) =ᵐ[volume.restrict (omegaRight : Set ℝ)] g n :=
    fun n ↦ MemLp.coeFn_toLp (hg_mem n)
  have hnorm : ∀ n : ℕ, ‖f n‖ = 1 := fun n ↦ by
    have hsq := lp_integral_norm_sq_eq (f n)
    have hpt : ∀ x : ℝ, ‖g n x‖ ^ 2 =
        (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun _ ↦ (n : ℝ) + 1) x := fun x ↦ by
      by_cases hx : x ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))
      · simp only [g, Set.indicator_of_mem hx, mul_one, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
      · simp only [g, Set.indicator_of_notMem hx, mul_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hint : ∫ x in (omegaRight : Set ℝ), ‖g n x‖ ^ 2 = 1 := by
      change ∫ x in Ioo (0 : ℝ) 1, ‖g n x‖ ^ 2 = 1; simp_rw [hpt]
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
          (Ioo_subset_Ioo_right (div_le_one_of_le₀ (by linarith) (by positivity))),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    have hnsq : ‖f n‖ ^ 2 = 1 := by
      rw [← hsq, MeasureTheory.integral_congr_ae (by filter_upwards [hae n] with x hx; rw [hx]),
        hint]
    nlinarith [norm_nonneg (f n)]
  have hpt_lim : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) *
      (if x < 1 / ((n : ℝ) + 1) then (1 : ℂ) else 0)) atTop (𝓝 0) := by
    intro x hx; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx.1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    rw [ite_eq_right_iff.2 (fun h ↦ (not_lt.mpr (hle.trans hN.le) h).elim), mul_zero]
  have hae_lim : ∀ᵐ x ∂volume.restrict (omegaRight : Set ℝ),
      Tendsto (fun n ↦ (f n : ℝ → ℂ) x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 hae, ae_restrict_mem measurableSet_Ioo] with x hx_all hxI
    have hfun : (fun n : ℕ ↦ (f n : ℝ → ℂ) x) = fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) *
        (if x < 1 / ((n : ℝ) + 1) then (1 : ℂ) else 0) := by
      ext n; rw [hx_all n]; dsimp only [g]; congr 1
      by_cases hlt : x < 1 / ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem (show x ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) from ⟨hxI.1, hlt⟩),
          ite_eq_left_iff.2 (fun h ↦ (h hlt).elim)]
      · rw [Set.indicator_of_notMem (fun hm : x ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ↦ hlt hm.2),
          ite_eq_right_iff.2 (fun h ↦ (hlt h).elim)]
    rw [hfun]; exact hpt_lim x hxI
  refine ⟨f, hae, hnorm, hpt_lim, hae_lim, ?_⟩
  simp_rw [hnorm]; rw [tendsto_const_nhds_iff]; norm_num

end Erratum1170

end Papers.arxiv_1909_09838

end
