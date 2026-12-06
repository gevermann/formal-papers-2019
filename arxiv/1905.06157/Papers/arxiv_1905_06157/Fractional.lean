module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New
   Laplace-type integral transform for solving steady heat-transfer problem", arXiv:1905.06157
   (v1), https://arxiv.org/abs/1905.06157, DOI: https://doi.org/10.2298/TSCI180110160M. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_06157.Transforms
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial

/-!
# Fractional Integral and Derivative Formulas for the NL-TI Transform

Formalizes the power-function evaluation, Riemann–Liouville fractional integral rule,
Riemann–Liouville fractional derivative theorem (with sharp boundary-order repair and
counterexample), and Caputo fractional derivative theorem for the two-parameter Laplace-type
integral transform $\Theta[v](s, u)$ (`arXiv:1905.06157v1`).

## Main declarations

- `Papers.arxiv_1905_06157.nlTransform_rpow`,
  `Papers.arxiv_1905_06157.nlTransform_const`,
  `Papers.arxiv_1905_06157.nlTransform_pow`: NL-TI transforms of power functions $t^\gamma$
  ($\gamma > -1$), constants $c$, and monomials $t^n$.
- `Papers.arxiv_1905_06157.nlTransformIntegrable_riemannLiouvilleIntegral`,
  `Papers.arxiv_1905_06157.nlTransform_riemannLiouvilleIntegral`: transform of the left-sided
  Riemann–Liouville fractional integral $\Theta[I_0^\alpha v](s, u) = (u/s)^\alpha \Theta[v](s, u)$.
- `Papers.arxiv_1905_06157.nlTransform_riemannLiouvilleDerivOrder`: repaired NL-TI transform
  of the Riemann–Liouville fractional derivative
  $\Theta[{}^{RL}D_t^\alpha v](s, u) = (s/u)^\alpha \Theta[v](s, u) -
  \sum_{k=0}^{n-1} (s/u)^{n - k - 1} \frac{d^k}{dt^k} I_0^{n - \alpha} v(0+)$.
- `Papers.arxiv_1905_06157.errata_thm5_riemannLiouville_counterexample`: concrete counterexample
  for $\alpha = 3/2$, $n = 2$, $v(t) = \sqrt{\max(t, 0)} \in A$ showing that the paper's literal
  boundary derivative order $k - 1$ in Theorem 1.5, eq. (21), fails while the repaired order $k$
  holds.
- `Papers.arxiv_1905_06157.nlTransform_caputoDerivOrder`,
  `Papers.arxiv_1905_06157.nlTransform_caputoDeriv`: NL-TI transform of the Caputo fractional
  derivative $\Theta[{}^{C}D_t^\alpha v](s, u) = (s/u)^\alpha \Theta[v](s, u) -
  \sum_{k=0}^{n-1} (s/u)^{\alpha - k - 1} v^{(k)}(0)$.

## Source correspondence

In `main.tex` (`arXiv:1905.06157v1`):
- Theorem 1.5 (eq. 21, lines 383–411): `nlTransform_riemannLiouvilleDerivOrder`,
  `errata_thm5_riemannLiouville_counterexample`.
- Theorem 1.6 (eq. 22, lines 413–444): `nlTransform_caputoDerivOrder`,
  `nlTransform_caputoDeriv`.
- Example 3 (eqs. 59–63, lines 722–768): `nlTransform_rpow`, `nlTransform_const`,
  `nlTransform_caputoDeriv`.

## Formalization notes

In Theorem 1.5 (eq. 21, line 392 of `main.tex`),
the boundary sum is printed with $\frac{d^{k-1}}{dt^{k-1}} I^{n-\alpha} v(0+)$ instead of
$\frac{d^k}{dt^k} I^{n-\alpha} v(0+)$ (and line 402 writes $\frac{d^n}{dt^n} v(t)$ instead of
$\frac{d^n}{dt^n} g(t)$). See `errata_thm5_riemannLiouville_counterexample` and
`## Formalization Notes` in `Papers/arxiv-1905.06157/README.md`.
-/

public section

namespace Papers.arxiv_1905_06157

open MeasureTheory Set Filter
open scoped Topology

/-! ### Power Functions and Riemann–Liouville Fractional Integrals -/

/-- NL-TI transform of a power function $t \mapsto t^\gamma$ ($\gamma > -1$):
$\Theta[t^\gamma](s, u) = \Gamma(\gamma + 1) \left(\frac{u}{s}\right)^{\gamma + 1}$
for $s / u > 0$. -/
theorem nlTransform_rpow {γ s u : ℝ} (hγ : -1 < γ) (hsu : 0 < s / u) :
    nlTransform (fun t : ℝ ↦ t ^ γ) s u = Real.Gamma (γ + 1) * (u / s) ^ (γ + 1) := by
  rw [nlTransform_eq_integral]
  have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-(s / u) * t) * t ^ γ) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-((s / u) * t)) * t ^ γ := by
    simp only [neg_mul]
  rw [h1, integral_exp_neg_mul_rpow_Ioi hγ hsu]
  have hinv : (s / u)⁻¹ = u / s := inv_div s u
  rw [div_eq_mul_inv, ← Real.inv_rpow hsu.le, hinv]

/-- NL-TI transform of a constant function $t \mapsto c$:
$\Theta[c](s, u) = c \frac{u}{s}$ for $s / u > 0$. -/
theorem nlTransform_const (c : ℝ) {s u : ℝ} (hsu : 0 < s / u) :
    nlTransform (fun _ : ℝ ↦ c) s u = c * (u / s) := by
  have h0 : (fun t : ℝ ↦ c * (t ^ (0 : ℝ))) = fun _ : ℝ ↦ c := by
    ext t; simp
  have hint0 : NLTransformIntegrable (fun t : ℝ ↦ t ^ (0 : ℝ)) s u := by
    rw [nlTransformIntegrable_iff]
    simpa [neg_mul] using integrableOn_exp_neg_mul_rpow_Ioi (α := 0) (x := s / u)
      (by norm_num) hsu
  have hlin : nlTransform (fun t : ℝ ↦ c * (t ^ (0 : ℝ))) s u =
      c * nlTransform (fun t : ℝ ↦ t ^ (0 : ℝ)) s u := by
    have h1 := nlTransform_linear (v := fun t : ℝ ↦ t ^ (0 : ℝ)) (w := 0) c 0
      hint0 (nlTransformIntegrable_zero s u)
    simpa using h1
  rw [← h0, hlin, nlTransform_rpow (by norm_num) hsu]
  simp

/-- NL-TI transform of a monomial $t \mapsto t^n$ ($n \in \mathbb{N}$):
$\Theta[t^n](s, u) = n! \left(\frac{u}{s}\right)^{n + 1}$ for $s / u > 0$. -/
theorem nlTransform_pow (n : ℕ) {s u : ℝ} (hsu : 0 < s / u) :
    nlTransform (fun t : ℝ ↦ t ^ n) s u = (n.factorial : ℝ) * (u / s) ^ (n + 1) := by
  have hcast : (fun t : ℝ ↦ t ^ (n : ℝ)) = fun t : ℝ ↦ t ^ n := by
    ext t; exact Real.rpow_natCast t n
  rw [← hcast, nlTransform_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hsu,
    Real.Gamma_nat_eq_factorial]
  have hexp : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

private lemma riemannLiouvilleIntegral_eq_causalConv {α : ℝ} {v : ℝ → ℝ} {t : ℝ} :
    riemannLiouvilleIntegral α 0 v t =
      (Real.Gamma α)⁻¹ * causalConv (fun r : ℝ ↦ r ^ (α - 1)) v t := by
  rw [riemannLiouvilleIntegral_def, causalConv_comm, causalConv_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [smul_eq_mul]
  ring

/-- Integrability of the Riemann–Liouville fractional integral $I_0^\alpha v$ ($\alpha > 0$) under
the NL-TI transform when $s / u > 0$ and $v$ is NL-TI integrable. -/
theorem nlTransformIntegrable_riemannLiouvilleIntegral {α : ℝ} (hα : 0 < α)
    {v : ℝ → ℝ} {s u : ℝ} (hsu : 0 < s / u) (hv : NLTransformIntegrable v s u) :
    NLTransformIntegrable (riemannLiouvilleIntegral α 0 v) s u := by
  have hker : NLTransformIntegrable (fun r : ℝ ↦ r ^ (α - 1)) s u := by
    rw [nlTransformIntegrable_iff]
    simpa [neg_mul] using integrableOn_exp_neg_mul_rpow_Ioi (α := α - 1) (x := s / u)
      (by linarith) hsu
  have hconv := (nlTransformIntegrable_causalConv hker hv).const_mul (Real.Gamma α)⁻¹
  rw [nlTransformIntegrable_iff] at hconv ⊢
  refine hconv.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [riemannLiouvilleIntegral_eq_causalConv]

/-- NL-TI transform of the Riemann–Liouville fractional integral $I_0^\alpha v$ ($\alpha > 0$):
$\Theta[I_0^\alpha v](s, u) = \left(\frac{u}{s}\right)^\alpha \Theta[v](s, u)$
for $s / u > 0$. -/
theorem nlTransform_riemannLiouvilleIntegral {α : ℝ} (hα : 0 < α)
    {v : ℝ → ℝ} {s u : ℝ} (hsu : 0 < s / u) (hv : NLTransformIntegrable v s u) :
    nlTransform (riemannLiouvilleIntegral α 0 v) s u =
      (u / s) ^ α * nlTransform v s u := by
  have hker : NLTransformIntegrable (fun r : ℝ ↦ r ^ (α - 1)) s u := by
    rw [nlTransformIntegrable_iff]
    simpa [neg_mul] using integrableOn_exp_neg_mul_rpow_Ioi (α := α - 1) (x := s / u)
      (by linarith) hsu
  have heq : nlTransform (riemannLiouvilleIntegral α 0 v) s u =
      (Real.Gamma α)⁻¹ * nlTransform (causalConv (fun r : ℝ ↦ r ^ (α - 1)) v) s u := by
    rw [nlTransform_eq_integral, nlTransform_eq_integral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [riemannLiouvilleIntegral_eq_causalConv]
    ring
  rw [heq, nlTransform_causalConv hker hv, nlTransform_rpow (by linarith) hsu, sub_add_cancel]
  have hgamma_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  field_simp [hgamma_ne]

/-! ### Riemann–Liouville Fractional Derivative (Theorem 1.5 and Formalization Note) -/

/-- Repaired Theorem 1.5 (eq. 21; NL-TI transform of the Riemann–Liouville fractional derivative
${}^{RL}D_t^\alpha v = \frac{d^n}{dt^n} I_0^{n-\alpha} v$ for $\alpha < n$ and $s / u > 0$),
using right-hand boundary limits $g_0(k) = \lim_{t \to 0^+} \frac{d^k}{dt^k} I_0^{n-\alpha} v(t)$:
$$\Theta\left[{}^{RL}D_t^\alpha v\right](s, u) =
\left(\frac{s}{u}\right)^\alpha \Theta[v](s, u) -
\sum_{k=0}^{n-1} \left(\frac{s}{u}\right)^{n - k - 1} g_0(k).$$ -/
theorem nlTransform_riemannLiouvilleDerivOrder (n : ℕ) {α : ℝ} (hαn : α < (n : ℝ))
    {v : ℝ → ℝ} {g₀ : ℕ → ℝ} {s u : ℝ} (hsu : 0 < s / u)
    (hv_int : NLTransformIntegrable v s u)
    (hg_lim : ∀ k < n, Tendsto
      (iteratedDeriv k (riemannLiouvilleIntegral ((n : ℝ) - α) 0 v)) (𝓝[>] (0 : ℝ)) (𝓝 (g₀ k)))
    (hg_diff : ∀ k < n, DifferentiableOn ℝ
      (iteratedDeriv k (riemannLiouvilleIntegral ((n : ℝ) - α) 0 v)) (Ioi 0))
    (hg_int : ∀ k ≤ n, NLTransformIntegrable
      (iteratedDeriv k (riemannLiouvilleIntegral ((n : ℝ) - α) 0 v)) s u) :
    nlTransform (riemannLiouvilleDerivOrder n α 0 v) s u =
      (s / u) ^ α * nlTransform v s u -
        ∑ k ∈ Finset.range n, (s / u) ^ (n - k - 1) * g₀ k := by
  have hdef : riemannLiouvilleDerivOrder n α 0 v =
      iteratedDeriv n (riemannLiouvilleIntegral ((n : ℝ) - α) 0 v) := by
    ext t; exact riemannLiouvilleDerivOrder_def n α 0 v t
  rw [hdef, nlTransform_iteratedDeriv_of_tendsto _ g₀ n s u hg_lim hg_diff hg_int,
    nlTransform_riemannLiouvilleIntegral (sub_pos.mpr hαn) hsu hv_int]
  have hpow : (s / u) ^ n * (u / s) ^ ((n : ℝ) - α) = (s / u) ^ α := by
    have hinv : u / s = (s / u)⁻¹ := (inv_div s u).symm
    rw [hinv, Real.inv_rpow hsu.le, ← Real.rpow_natCast (s / u) n,
      ← Real.rpow_neg hsu.le, ← Real.rpow_add hsu]
    congr 1; ring
  have hsum : ∑ k ∈ Finset.range n, (s / u) ^ (n - (k + 1)) * g₀ k =
      ∑ k ∈ Finset.range n, (s / u) ^ (n - k - 1) * g₀ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : n - (k + 1) = n - k - 1 := by omega
    rw [hexp]
  rw [← mul_assoc, hpow, hsum]

/-- Counterexample demonstrating the index discrepancy in Theorem 1.5 (eq. 21, line 392) of
`arXiv:1905.06157v1`: for $\alpha = 3/2$ ($n = 1 + \lfloor \alpha \rfloor = 2$), $s = 1$, $u = 1$,
and $v(t) = \sqrt{\max(t, 0)} \in \mathrm{ExpOrderSet}$, we have
$I_0^{1/2} v(t) = \Gamma(3/2)\, t$ for $t > 0$, so
${}^{RL}D_t^{3/2} v(t) = 0$ on $(0, \infty)$ and $\Theta[{}^{RL}D_t^{3/2} v](1, 1) = 0$,
whereas the paper's literal right-hand side with $\frac{d^{k-1}}{dt^{k-1}} I_0^{n-\alpha} v(0+)$
evaluates to $\Gamma(3/2) \ne 0$ (while the repaired formula with
$\frac{d^k}{dt^k} I_0^{n-\alpha} v(0+)$ gives $0$). -/
theorem errata_thm5_riemannLiouville_counterexample :
    let v : ℝ → ℝ := fun t ↦ Real.sqrt (max t 0)
    let g : ℝ → ℝ := riemannLiouvilleIntegral ((2 : ℝ) - 3 / 2) 0 v
    v ∈ ExpOrderSet ∧
      nlTransform (riemannLiouvilleDerivOrder 2 (3 / 2) 0 v) 1 1 = 0 ∧
      (1 / 1 : ℝ) ^ (3 / 2 : ℝ) * nlTransform v 1 1 -
        ((1 / 1 : ℝ) ^ (1 : ℕ) * riemannLiouvilleIntegral (1 + ((2 : ℝ) - 3 / 2)) 0 v 0 +
         (1 / 1 : ℝ) ^ (0 : ℕ) * g 0) ≠
        nlTransform (riemannLiouvilleDerivOrder 2 (3 / 2) 0 v) 1 1 ∧
      (1 / 1 : ℝ) ^ (3 / 2 : ℝ) * nlTransform v 1 1 -
        ((1 / 1 : ℝ) ^ (1 : ℕ) * g 0 +
         (1 / 1 : ℝ) ^ (0 : ℕ) * derivWithin g (Ioi 0) 0) =
        nlTransform (riemannLiouvilleDerivOrder 2 (3 / 2) 0 v) 1 1 := by
  intro v g
  let c : ℝ := Real.Gamma ((1 / 2 : ℝ) + 1)
  have hc_pos : 0 < c := Real.Gamma_pos_of_pos (by norm_num)
  have hv_mem : v ∈ ExpOrderSet := by
    rw [mem_expOrderSet_iff]
    refine ⟨2, zero_lt_two, 1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp [v]
      rw [max_eq_left ht, abs_of_nonneg (Real.sqrt_nonneg t), div_one]
      have hsq : Real.sqrt t ≤ t + 1 := by
        nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]
      have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      linarith
    · dsimp [v]
      rw [max_eq_right ht, Real.sqrt_zero, abs_zero]
      positivity
  have hg_eqOn : EqOn g (fun t : ℝ ↦ c * t) (Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hsub : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
    have hcongr : riemannLiouvilleIntegral (1 / 2) 0 v t =
        riemannLiouvilleIntegral (1 / 2) 0 (fun r : ℝ ↦ (r - 0) ^ (1 / 2 : ℝ)) t := by
      refine riemannLiouvilleIntegral_congr fun r hr ↦ ?_
      dsimp [v]
      rw [sub_zero, max_eq_left hr.1.le, Real.sqrt_eq_rpow]
    dsimp [g]
    rw [hsub, hcongr, riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) ht_pos,
      sub_zero]
    have hg2 : Real.Gamma ((1 / 2 : ℝ) + (1 / 2 : ℝ) + 1) = 1 := by
      have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) + 1 = (1 : ℕ) + 1 := by norm_num
      rw [h1, Real.Gamma_nat_eq_factorial]
      simp
    have hp1 : t ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) = t := by
      have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
    rw [hg2, hp1]
    dsimp [c]
    ring
  have hderiv1 : EqOn (deriv g) (fun _ : ℝ ↦ c) (Ioi 0) := by
    intro t ht
    have hev : g =ᶠ[𝓝 t] fun r : ℝ ↦ c * r :=
      eventuallyEq_of_mem (Ioi_mem_nhds ht) hg_eqOn
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun r : ℝ ↦ c * r) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact hd.deriv
  have hrl_zero : EqOn (riemannLiouvilleDerivOrder 2 (3 / 2) 0 v) 0 (Ioi 0) := by
    intro t ht
    rw [riemannLiouvilleDerivOrder_def]
    change iteratedDeriv 2 g t = 0
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv g =ᶠ[𝓝 t] fun _ : ℝ ↦ c :=
      eventuallyEq_of_mem (Ioi_mem_nhds ht) hderiv1
    rw [hev.deriv_eq, deriv_const]
  have hnl_rl : nlTransform (riemannLiouvilleDerivOrder 2 (3 / 2) 0 v) 1 1 = 0 := by
    rw [nlTransform_eq_integral]
    have h0 : (∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 1) * t) *
        riemannLiouvilleDerivOrder 2 (3 / 2) 0 v t) =
        ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hrl_zero ht]; simp
    rw [h0, integral_zero]
  have hnl_v : nlTransform v 1 1 = c := by
    have hcongr : nlTransform v 1 1 = nlTransform (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 1 1 := by
      rw [nlTransform_eq_integral, nlTransform_eq_integral]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp [v]
      rw [max_eq_left ht.le, Real.sqrt_eq_rpow]
    rw [hcongr, nlTransform_rpow (by norm_num) (by norm_num : (0 : ℝ) < 1 / 1)]
    dsimp [c]
    simp
  have hg0 : g 0 = 0 := riemannLiouvilleIntegral_same _ 0 v
  have hI0 : riemannLiouvilleIntegral (1 + ((2 : ℝ) - 3 / 2)) 0 v 0 = 0 :=
    riemannLiouvilleIntegral_same _ 0 v
  have hd_within : derivWithin g (Ioi 0) 0 = c := by
    have hhas : HasDerivWithinAt g c (Ioi 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hev : slope g 0 =ᶠ[𝓝[Ioi (0 : ℝ) \ {0}] 0] fun _ : ℝ ↦ c := by
        have hmem : Ioi (0 : ℝ) \ {0} ∈ 𝓝[Ioi (0 : ℝ) \ {0}] 0 := self_mem_nhdsWithin
        filter_upwards [hmem] with t ht
        have ht_pos : 0 < t := ht.1
        rw [slope_def_field, hg_eqOn ht_pos, hg0, sub_zero, sub_zero,
          mul_div_cancel_right₀ _ ht_pos.ne']
      exact tendsto_const_nhds.congr' hev.symm
    exact hhas.derivWithin (uniqueDiffWithinAt_Ioi 0)
  refine ⟨hv_mem, hnl_rl, ?_, ?_⟩
  · rw [hnl_v, hnl_rl, hg0, hI0]
    simp [hc_pos.ne']
  · rw [hnl_v, hnl_rl, hg0, hd_within]
    ring

/-! ### Caputo Fractional Derivative (Theorem 1.6) -/

/-- Theorem 1.6 (eq. 22; NL-TI transform of the Caputo fractional derivative
${}^{C}D_t^\alpha v = I_0^{n-\alpha} v^{(n)}$ for $\alpha < n$ and $s / u > 0$):
$$\Theta\left[{}^{C}D_t^\alpha v\right](s, u) =
\left(\frac{s}{u}\right)^\alpha \Theta[v](s, u) -
\sum_{k=0}^{n-1} \left(\frac{s}{u}\right)^{\alpha - k - 1} v^{(k)}(0).$$ -/
theorem nlTransform_caputoDerivOrder (n : ℕ) {α : ℝ} (hαn : α < (n : ℝ))
    {v : ℝ → ℝ} {s u : ℝ} (hsu : 0 < s / u)
    (hv_cont : ∀ k < n, ContinuousOn (iteratedDeriv k v) (Ici 0))
    (hv_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k v) (Ioi 0))
    (hv_int : ∀ k ≤ n, NLTransformIntegrable (iteratedDeriv k v) s u) :
    nlTransform (caputoDerivOrder n α 0 v) s u =
      (s / u) ^ α * nlTransform v s u -
        ∑ k ∈ Finset.range n, (s / u) ^ (α - (k : ℝ) - 1) * iteratedDeriv k v 0 := by
  have hdef : caputoDerivOrder n α 0 v =
      riemannLiouvilleIntegral ((n : ℝ) - α) 0 (iteratedDeriv n v) := by
    ext t; exact caputoDerivOrder_def n α 0 v t
  rw [hdef, nlTransform_riemannLiouvilleIntegral (sub_pos.mpr hαn) hsu (hv_int n le_rfl),
    nlTransform_iteratedDeriv v n s u hv_cont hv_diff hv_int, mul_sub, Finset.mul_sum]
  have hinv : u / s = (s / u)⁻¹ := (inv_div s u).symm
  have hfirst : (u / s) ^ ((n : ℝ) - α) * ((s / u) ^ n * nlTransform v s u) =
      (s / u) ^ α * nlTransform v s u := by
    rw [hinv, Real.inv_rpow hsu.le, ← Real.rpow_natCast (s / u) n,
      ← Real.rpow_neg hsu.le, ← mul_assoc, ← Real.rpow_add hsu]
    congr 2; ring
  have hsum : ∑ k ∈ Finset.range n,
        (u / s) ^ ((n : ℝ) - α) * ((s / u) ^ (n - (k + 1)) * iteratedDeriv k v 0) =
      ∑ k ∈ Finset.range n, (s / u) ^ (α - (k : ℝ) - 1) * iteratedDeriv k v 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    rw [hinv, Real.inv_rpow hsu.le, ← Real.rpow_natCast (s / u) (n - (k + 1)),
      ← Real.rpow_neg hsu.le, ← mul_assoc, ← Real.rpow_add hsu]
    congr 2
    rw [Nat.cast_sub hkn]
    push_cast
    ring
  rw [hfirst, hsum]

/-- Order-$1$ specialization ($0 < \alpha < 1$, $n = 1$) of Theorem 1.6 (eq. 22) for `caputoDeriv`:
$\Theta[{}^{C}D_t^\alpha v](s, u) = \left(\frac{s}{u}\right)^\alpha \Theta[v](s, u) -
\left(\frac{s}{u}\right)^{\alpha - 1} v(0)$ for $s / u > 0$. -/
theorem nlTransform_caputoDeriv {α : ℝ} (hα : α < 1)
    {v : ℝ → ℝ} {s u : ℝ} (hsu : 0 < s / u)
    (hv_cont : ContinuousOn v (Ici 0))
    (hv_diff : DifferentiableOn ℝ v (Ioi 0))
    (hv_int : NLTransformIntegrable v s u)
    (hv'_int : NLTransformIntegrable (deriv v) s u) :
    nlTransform (caputoDeriv α 0 v) s u =
      (s / u) ^ α * nlTransform v s u - (s / u) ^ (α - 1) * v 0 := by
  have hdef : caputoDeriv α 0 v = caputoDerivOrder 1 α 0 v := by
    ext t; exact (caputoDerivOrder_one α 0 v t).symm
  rw [hdef, nlTransform_caputoDerivOrder 1 (by simpa using hα) hsu
    (fun k hk ↦ by interval_cases k; simpa using hv_cont)
    (fun k hk ↦ by interval_cases k; simpa using hv_diff)
    (fun k hk ↦ by
      interval_cases k
      · simpa using hv_int
      · simpa [iteratedDeriv_one] using hv'_int)]
  simp

end Papers.arxiv_1905_06157
