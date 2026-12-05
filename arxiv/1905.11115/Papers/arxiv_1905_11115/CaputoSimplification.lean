module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Momenzadeh, S. Norouzpoor, "Study of New
   Class of q-fractional Derivative Operator and its Properties", arXiv:1905.11115v1 (submitted
   2019-05-27; source main.tex LastRevised 2020-01-29), https://arxiv.org/abs/1905.11115.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1905_11115.Defs

/-!
# Differentiation of $(p, q)$-Power Differences and Caputo Simplification

Formalization of the differentiation formulas for the generalized $(p, q)$-power difference,
the Riemann--Liouville derivative of constants, and the Caputo $(p, q)$-fractional derivative
simplification identities from M. Momenzadeh and S. Norouzpoor, *Study of New Class of
q-fractional Derivative Operator and its Properties* (`arXiv:1905.11115v1`, Section 1,
lines 167–385), proved under standard Lean axioms:

1. **Left and right $q$-derivatives of `pqSubPow`**: `qDeriv_pqSubPow_left` and
   `qDeriv_pqSubPow_right` (Eqs. (3)–(4)).
2. **Telescoping Jackson integral and constant-function formula**: `jacksonIntegralOn_kernel`,
   `pqRLDeriv_const_of_lt_one`, `caputoPQDeriv_eq_pqRLDeriv_sub`, and
   `caputoPQDeriv_eq_pqRLDeriv_sub_kernel` (Eq. (12)).
3. **Caputo simplification on $q$-geometric grids and at $a = 0$**:
   `caputoPQDeriv_geom_eq_jacksonIntegralOn`, `caputoPQDeriv_zero_eq_jacksonIntegralOn`,
   `caputoPQDeriv_eq_jacksonIntegralOn`, `caputoPQDeriv_geom_eq_pqFracInt_pqDiffOp`,
   `caputoPQDeriv_zero_eq_pqFracInt_pqDiffOp`, `caputoPQDeriv_eq_pqFracInt_pqDiffOp`
   (Proposition 2, Eq. (13), and Corollary 3, Eqs. (14)–(15)), together with the power-substitution
   bridges at $a = 0$ (`caputoPQDeriv_zero_eq_qDeriv_qFracInt`,
   `caputoPQDeriv_zero_eq_caputoQDeriv`).

## Main declarations

* `Papers.arxiv_1905_11115.qDeriv_pqSubPow_left`,
  `Papers.arxiv_1905_11115.qDeriv_pqSubPow_right`.
* `Papers.arxiv_1905_11115.jacksonIntegralOn_kernel`,
  `Papers.arxiv_1905_11115.pqRLDeriv_const_of_lt_one`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_eq_pqRLDeriv_sub`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_eq_pqRLDeriv_sub_kernel`.
* `Papers.arxiv_1905_11115.caputoPQDeriv_geom_eq_jacksonIntegralOn`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_zero_eq_jacksonIntegralOn`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_eq_jacksonIntegralOn`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_geom_eq_pqFracInt_pqDiffOp`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_zero_eq_pqFracInt_pqDiffOp`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_eq_pqFracInt_pqDiffOp`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_zero_eq_qDeriv_qFracInt`,
  `Papers.arxiv_1905_11115.caputoPQDeriv_zero_eq_caputoQDeriv`.

## Source correspondence

* `main.tex` (`arXiv:1905.11115v1`, Section 1):
  - Eqs. (3)–(4) (lines 187–194): `qDeriv_pqSubPow_left`, `qDeriv_pqSubPow_right`.
  - Eq. (12) (lines 269–274): `jacksonIntegralOn_kernel`, `pqRLDeriv_const_of_lt_one`,
    `caputoPQDeriv_eq_pqRLDeriv_sub`, `caputoPQDeriv_eq_pqRLDeriv_sub_kernel`.
  - Proposition 2, Eq. (13) (lines 279–287) and Eqs. (16)–(18) (lines 356–378):
    `caputoPQDeriv_geom_eq_jacksonIntegralOn`, `caputoPQDeriv_zero_eq_jacksonIntegralOn`,
    `caputoPQDeriv_eq_jacksonIntegralOn`.
  - Corollary 3, Eqs. (14)–(15) (lines 317–330): `caputoPQDeriv_geom_eq_pqFracInt_pqDiffOp`,
    `caputoPQDeriv_zero_eq_pqFracInt_pqDiffOp`, `caputoPQDeriv_eq_pqFracInt_pqDiffOp`.

## Formalization notes

* In Eq. (12) (line 272), the constant-function term writes `[f(0)]` instead of `f(a)`.
* In Proposition 2, Eq. (13) (line 284), the kernel inside the Jackson integral writes
  `(x^p - w^p)_{q^p}^{(-\alpha)}` instead of `(x^p - (wq)^p)_{q^p}^{(-\alpha)}`.
* In Corollary 3, Eqs. (14)–(15) (lines 322–328), an extraneous prefactor
  `1 / [p(1 - \alpha)]_q` and differential operator `x^{1-p} D_q` appear on the right-hand side.
-/

public section

namespace Papers.arxiv_1905_11115

open Filter Finset QCalculus
open scoped Topology

/-! ### Left and right $q$-derivatives of `pqSubPow` (Eqs. 3–4) -/

section PQSubPowDerivatives

private lemma norm_real_lt_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : ‖u‖ < 1 := by
  rw [Real.norm_of_nonneg hu0.le]; exact hu1

private lemma qPochhammerInf_ofReal_eq {u : ℝ} (hu : ‖u‖ < 1) (a : ℝ) :
    Complex.ofReal (TauCeti.qPochhammerInf a u) = TauCeti.qPochhammerInf (a : ℂ) (u : ℂ) := by
  have huC : ‖(u : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hu
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hu a)
  have h2 : Tendsto (Complex.ofReal ∘ TauCeti.qPochhammer a u) atTop
      (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (u : ℂ))) :=
    (TauCeti.tendsto_qPochhammer huC (a : ℂ)).congr fun m ↦ by
      change TauCeti.qPochhammer (a : ℂ) (u : ℂ) m =
        Complex.ofRealHom (TauCeti.qPochhammer a u m)
      exact (TauCeti.map_qPochhammer Complex.ofRealHom a u m).symm
  exact tendsto_nhds_unique h1 h2

private lemma continuous_qPochhammerInf_real {u : ℝ} (hu : ‖u‖ < 1) :
    Continuous fun a : ℝ ↦ TauCeti.qPochhammerInf a u := by
  have huC : ‖(u : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hu
  have heq : (fun a : ℝ ↦ TauCeti.qPochhammerInf a u) =
      fun a : ℝ ↦ (TauCeti.qPochhammerInf (a : ℂ) (u : ℂ)).re := by
    ext a; rw [← qPochhammerInf_ofReal_eq hu a, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp
    ((TauCeti.continuous_qPochhammerInf_left huC).comp Complex.continuous_ofReal)

private lemma qDeriv_pqSubPow_left_of_ne_one {p q x y α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hx : 0 < x)
    (hpole : ∀ k : ℕ, (q ^ p) ^ (α - 1) * (y ^ p / x ^ p) * (q ^ p) ^ k ≠ 1) :
    qDeriv q (fun t ↦ pqSubPow p q t y α) x =
      x ^ (p - 1) * qNumberReal q (p * α) * pqSubPow p q x y (α - 1) := by
  set u : ℝ := q ^ p
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 p
  have hu1 : u < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hu_norm : ‖u‖ < 1 := norm_real_lt_one hu0 hu1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let A : ℝ := x ^ p
  have hA : 0 < A := Real.rpow_pos_of_pos hx p
  have hqx_pow : (q * x) ^ p = u * A := Real.mul_rpow hq0.le hx.le
  set r : ℝ := y ^ p / A
  have hr_qx : y ^ p / (u * A) = u⁻¹ * r := by
    dsimp only [r]; field_simp [hu0.ne', hA.ne']
  have hshift0 : TauCeti.qPochhammerInf (u⁻¹ * r) u =
      (1 - u⁻¹ * r) * TauCeti.qPochhammerInf r u := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hu_norm (u⁻¹ * r)
    have hinv : u⁻¹ * r * u = r := by
      calc u⁻¹ * r * u = r * (u⁻¹ * u) := by ring
        _ = r := by rw [inv_mul_cancel₀ hu0.ne', mul_one]
    rwa [hinv] at h
  have hshift1 : TauCeti.qPochhammerInf (u ^ (α - 1) * r) u =
      (1 - u ^ (α - 1) * r) * TauCeti.qPochhammerInf (u ^ α * r) u := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hu_norm (u ^ (α - 1) * r)
    have hpow : u ^ (α - 1) * r * u = u ^ α * r := by
      calc u ^ (α - 1) * r * u = (u ^ (α - 1) * u) * r := by ring
        _ = u ^ α * r := by rw [← Real.rpow_add_one hu0.ne' (α - 1), sub_add_cancel]
    rwa [hpow] at h
  have hP1_ne : TauCeti.qPochhammerInf (u ^ (α - 1) * r) u ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hu_norm hpole
  have h1ur_ne : 1 - u ^ (α - 1) * r ≠ 0 := by
    intro h0
    have h0' : u ^ (α - 1) * r = 1 := (sub_eq_zero.mp h0).symm
    exact hpole 0 (by simpa using h0')
  have hP2_ne : TauCeti.qPochhammerInf (u ^ α * r) u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hshift1; exact hP1_ne hshift1
  have huα_pow : (u * A) ^ α = u ^ α * A ^ α := Real.mul_rpow hu0.le hA.le
  have hqpα : u ^ α = q ^ (p * α) := by rw [← Real.rpow_mul hq0.le]
  have hx_pow_split : x ^ (p - 1) * x ^ (p * (α - 1)) = x ^ (p * α) / x := by
    have hx1 : x ^ (p - 1) = x ^ p / x := by rw [Real.rpow_sub hx, Real.rpow_one]
    have hxp : x ^ p * x ^ (p * (α - 1)) = x ^ (p * α) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    calc x ^ (p - 1) * x ^ (p * (α - 1)) = (x ^ p * x ^ (p * (α - 1))) / x := by rw [hx1]; ring
      _ = x ^ (p * α) / x := by rw [hxp]
  rw [qDeriv_of_ne_zero hx.ne', pqSubPow_def, pqSubPow_def, pqSubPow_def,
    qSubPow_def, qSubPow_def, qSubPow_def]
  simp only [(mul_pos hu0 hA).not_ge, hqx_pow, ↓reduceIte]
  rw [hr_qx]
  dsimp only [A] at hA huα_pow ⊢
  simp only [hA.not_ge, ↓reduceIte]
  change ((x ^ p) ^ α * (TauCeti.qPochhammerInf r u / TauCeti.qPochhammerInf (u ^ α * r) u) -
    (u * x ^ p) ^ α * (TauCeti.qPochhammerInf (u⁻¹ * r) u /
      TauCeti.qPochhammerInf (u ^ α * (u⁻¹ * r)) u)) / ((1 - q) * x) =
    x ^ (p - 1) * qNumberReal q (p * α) * ((x ^ p) ^ (α - 1) *
      (TauCeti.qPochhammerInf r u / TauCeti.qPochhammerInf (u ^ (α - 1) * r) u))
  rw [huα_pow, hshift0]
  have hu_inv : u ^ α * u⁻¹ = u ^ (α - 1) := by
    rw [Real.rpow_sub_one hu0.ne' α]; field_simp [hu0.ne']
  have huα_r : u ^ α * (u⁻¹ * r) = u ^ (α - 1) * r := by
    calc u ^ α * (u⁻¹ * r) = (u ^ α * u⁻¹) * r := by ring
      _ = u ^ (α - 1) * r := by rw [hu_inv]
  rw [huα_r]
  have hfirst : TauCeti.qPochhammerInf r u / TauCeti.qPochhammerInf (u ^ α * r) u =
      (1 - u ^ (α - 1) * r) * TauCeti.qPochhammerInf r u /
        TauCeti.qPochhammerInf (u ^ (α - 1) * r) u := by
    rw [hshift1, mul_div_mul_left _ _ h1ur_ne]
  rw [hfirst]
  have hu_mul : u ^ (α - 1) * u = u ^ α := by
    rw [← Real.rpow_add_one hu0.ne' (α - 1), sub_add_cancel]
  have halg :
      ((x ^ p) ^ α * ((1 - u ^ (α - 1) * r) * TauCeti.qPochhammerInf r u /
          TauCeti.qPochhammerInf (u ^ (α - 1) * r) u) -
        u ^ α * (x ^ p) ^ α * ((1 - u⁻¹ * r) * TauCeti.qPochhammerInf r u /
          TauCeti.qPochhammerInf (u ^ (α - 1) * r) u)) / ((1 - q) * x) =
      ((x ^ p) ^ α / x) * ((1 - u ^ α) / (1 - q)) *
        (TauCeti.qPochhammerInf r u / TauCeti.qPochhammerInf (u ^ (α - 1) * r) u) := by
    field_simp [hu0.ne', h1q.ne', hx.ne', hP1_ne]
    linear_combination -(TauCeti.qPochhammerInf r u * y ^ p * A⁻¹) * hu_mul
  rw [halg, qNumberReal_def, hqpα, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← hx_pow_split]
  ring

/-- Left $q$-derivative of `pqSubPow` (Eq. (3)):
${}_x D_q \big[(x^p - y^p)_{q^p}^{(\alpha)}\big] =
x^{p-1} [p\alpha]_q (x^p - y^p)_{q^p}^{(\alpha-1)}$
for $0 < q < 1$, $0 < p$, $0 < x$, $0 \le y$, and $(q^p)^{\alpha - 1} (y^p / x^p) < 1$. -/
theorem qDeriv_pqSubPow_left {p q x y α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hx : 0 < x) (hy0 : 0 ≤ y)
    (hqα : (q ^ p) ^ (α - 1) * (y ^ p / x ^ p) < 1) :
    qDeriv q (fun t ↦ pqSubPow p q t y α) x =
      x ^ (p - 1) * qNumberReal q (p * α) * pqSubPow p q x y (α - 1) := by
  have hu0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hu1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hnn : 0 ≤ (q ^ p) ^ (α - 1) * (y ^ p / x ^ p) :=
    mul_nonneg (Real.rpow_nonneg hu0.le _) (div_nonneg (Real.rpow_nonneg hy0 p)
      (Real.rpow_nonneg hx.le p))
  refine qDeriv_pqSubPow_left_of_ne_one hq0 hq1 hp hx fun k hk ↦ ?_
  have hle : (q ^ p) ^ (α - 1) * (y ^ p / x ^ p) * (q ^ p) ^ k ≤
      (q ^ p) ^ (α - 1) * (y ^ p / x ^ p) :=
    mul_le_of_le_one_right hnn (pow_le_one₀ hu0.le hu1.le)
  linarith

private lemma qDeriv_pqSubPow_right_of_ne_one {p q x y α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hx : 0 < x) (hy0 : 0 < y)
    (hpole : ∀ k : ℕ, (q ^ p) ^ α * (y ^ p / x ^ p) * (q ^ p) ^ k ≠ 1) :
    qDeriv q (fun s ↦ pqSubPow p q x s α) y =
      -y ^ (p - 1) * qNumberReal q (p * α) * pqSubPow p q x (y * q) (α - 1) := by
  set u : ℝ := q ^ p
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 p
  have hu1 : u < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hu_norm : ‖u‖ < 1 := norm_real_lt_one hu0 hu1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let A : ℝ := x ^ p
  have hA : 0 < A := Real.rpow_pos_of_pos hx p
  set r : ℝ := y ^ p / A
  have hyq_pow : (y * q) ^ p / A = u * r := by
    rw [Real.mul_rpow hy0.le hq0.le]; change y ^ p * u / A = u * (y ^ p / A); ring
  have hq_mul_y : (q * y) ^ p / A = u * r := by rw [mul_comm q y]; exact hyq_pow
  have hshift0 : TauCeti.qPochhammerInf r u =
      (1 - r) * TauCeti.qPochhammerInf (u * r) u := by
    simpa [mul_comm r u] using TauCeti.qPochhammerInf_eq_mul_shift hu_norm r
  have hshift1 : TauCeti.qPochhammerInf (u ^ α * r) u =
      (1 - u ^ α * r) * TauCeti.qPochhammerInf (u ^ α * (u * r)) u := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hu_norm (u ^ α * r)
    rwa [show u ^ α * r * u = u ^ α * (u * r) by ring] at h
  have h1uαr : 1 - u ^ α * r ≠ 0 := by
    intro h0
    have h0' : u ^ α * r = 1 := (sub_eq_zero.mp h0).symm
    exact hpole 0 (by simpa using h0')
  have hQ1_ne : TauCeti.qPochhammerInf (u ^ α * r) u ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hu_norm hpole
  have hQ2_ne : TauCeti.qPochhammerInf (u ^ α * (u * r)) u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hshift1; exact hQ1_ne hshift1
  have huα_shift : u ^ (α - 1) * (u * r) = u ^ α * r := by
    calc u ^ (α - 1) * (u * r) = (u ^ (α - 1) * u) * r := by ring
      _ = u ^ α * r := by rw [← Real.rpow_add_one hu0.ne' (α - 1), sub_add_cancel]
  have hqpα : u ^ α = q ^ (p * α) := by rw [← Real.rpow_mul hq0.le]
  have hy_pow_split : y ^ (p - 1) * x ^ (p * (α - 1)) = A ^ α * r / y := by
    have hy1 : y ^ (p - 1) = y ^ p / y := by rw [Real.rpow_sub hy0, Real.rpow_one]
    have hAp : A * x ^ (p * (α - 1)) = A ^ α := by
      dsimp only [A]; rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]; congr 1; ring
    calc y ^ (p - 1) * x ^ (p * (α - 1)) = (A * x ^ (p * (α - 1))) * (y ^ p / A) / y := by
          rw [hy1]; field_simp [hy0.ne', hA.ne']
      _ = A ^ α * r / y := by rw [hAp]
  have hxp_pos : 0 < x ^ p := hA
  rw [qDeriv_of_ne_zero hy0.ne', pqSubPow_def, pqSubPow_def, pqSubPow_def,
    qSubPow_def, qSubPow_def, qSubPow_def]
  simp only [hxp_pos.not_ge, ↓reduceIte]
  change (A ^ α * (TauCeti.qPochhammerInf r u / TauCeti.qPochhammerInf (u ^ α * r) u) -
    A ^ α * (TauCeti.qPochhammerInf ((q * y) ^ p / A) u /
      TauCeti.qPochhammerInf (u ^ α * ((q * y) ^ p / A)) u)) /
    ((1 - q) * y) = -y ^ (p - 1) * qNumberReal q (p * α) *
    (A ^ (α - 1) * (TauCeti.qPochhammerInf ((y * q) ^ p / A) u /
      TauCeti.qPochhammerInf (u ^ (α - 1) * ((y * q) ^ p / A)) u))
  rw [hq_mul_y, hyq_pow, huα_shift, hshift0, hshift1]
  have hsec : TauCeti.qPochhammerInf (u * r) u / TauCeti.qPochhammerInf (u ^ α * (u * r)) u =
      (1 - u ^ α * r) * TauCeti.qPochhammerInf (u * r) u /
        ((1 - u ^ α * r) * TauCeti.qPochhammerInf (u ^ α * (u * r)) u) :=
    (mul_div_mul_left _ _ h1uαr).symm
  rw [hsec]
  have halg :
      (A ^ α * ((1 - r) * TauCeti.qPochhammerInf (u * r) u /
          ((1 - u ^ α * r) * TauCeti.qPochhammerInf (u ^ α * (u * r)) u)) -
        A ^ α * ((1 - u ^ α * r) * TauCeti.qPochhammerInf (u * r) u /
          ((1 - u ^ α * r) * TauCeti.qPochhammerInf (u ^ α * (u * r)) u))) /
        ((1 - q) * y) =
      -(A ^ α * r / y) * ((1 - u ^ α) / (1 - q)) *
        (TauCeti.qPochhammerInf (u * r) u /
          ((1 - u ^ α * r) * TauCeti.qPochhammerInf (u ^ α * (u * r)) u)) := by
    field_simp [h1uαr, hQ2_ne, h1q.ne', hy0.ne']
    ring
  rw [halg, qNumberReal_def, ← hy_pow_split, hqpα]
  dsimp only [A]
  rw [← Real.rpow_mul hx.le]
  ring

/-- Right $q$-derivative of `pqSubPow` (Eq. (4)):
${}_y D_q \big[(x^p - y^p)_{q^p}^{(\alpha)}\big] =
-y^{p-1} [p\alpha]_q (x^p - (yq)^p)_{q^p}^{(\alpha-1)}$
for $0 < q < 1$, $0 < p$, $0 < x$, $0 < y$, and $(q^p)^\alpha (y^p / x^p) < 1$. -/
theorem qDeriv_pqSubPow_right {p q x y α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hx : 0 < x) (hy0 : 0 < y)
    (hqα : (q ^ p) ^ α * (y ^ p / x ^ p) < 1) :
    qDeriv q (fun s ↦ pqSubPow p q x s α) y =
      -y ^ (p - 1) * qNumberReal q (p * α) * pqSubPow p q x (y * q) (α - 1) := by
  have hu0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hu1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hnn : 0 ≤ (q ^ p) ^ α * (y ^ p / x ^ p) :=
    mul_nonneg (Real.rpow_nonneg hu0.le _) (div_nonneg (Real.rpow_nonneg hy0.le p)
      (Real.rpow_nonneg hx.le p))
  refine qDeriv_pqSubPow_right_of_ne_one hq0 hq1 hp hx hy0 fun k hk ↦ ?_
  have hle : (q ^ p) ^ α * (y ^ p / x ^ p) * (q ^ p) ^ k ≤
      (q ^ p) ^ α * (y ^ p / x ^ p) :=
    mul_le_of_le_one_right hnn (pow_le_one₀ hu0.le hu1.le)
  linarith

end PQSubPowDerivatives

/-! ### Telescoping Jackson integral of the $(p, q)$-kernel and Eq. (12) -/

section KernelAndRLConst

private lemma summable_kernel {p q β y z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (_hβ : 0 < β) (hypos : 0 < y) (hz : 0 < z)
    (hqβ : (q ^ p) ^ β * (y ^ p / z ^ p) < 1) :
    Summable fun n : ℕ ↦
      q ^ n * ((y * q ^ n) ^ (p - 1) * pqSubPow p q z ((y * q ^ n) * q) (β - 1)) := by
  set u : ℝ := q ^ p
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 p
  have hu1 : u < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hu_norm : ‖u‖ < 1 := norm_real_lt_one hu0 hu1
  set r0 : ℝ := y ^ p / z ^ p
  have hr0_nn : 0 ≤ r0 := div_nonneg (Real.rpow_nonneg hypos.le p) (Real.rpow_nonneg hz.le p)
  have hP_cont := continuous_qPochhammerInf_real hu_norm
  have huN : Tendsto (fun n : ℕ ↦ u ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu_norm
  have hnum_tend : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf (r0 * u ^ (n + 1)) u)
      atTop (nhds (TauCeti.qPochhammerInf 0 u)) := by
    have harg : Tendsto (fun n : ℕ ↦ r0 * u ^ (n + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ r0 * (u * u ^ n)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul huN)
      simpa [pow_succ'] using h1
    exact (hP_cont.tendsto 0).comp harg
  obtain ⟨M1, hM1⟩ := hnum_tend.norm.bddAbove_range
  have hP0_ne : TauCeti.qPochhammerInf (u ^ β * r0) u ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hu_norm fun k hk ↦ ?_
    have hle : u ^ β * r0 * u ^ k ≤ u ^ β * r0 :=
      mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hu0.le β) hr0_nn)
        (pow_le_one₀ hu0.le hu1.le)
    linarith
  let C : ℝ := |y ^ (p - 1) * z ^ (p * (β - 1))| *
    (max M1 1 / |TauCeti.qPochhammerInf (u ^ β * r0) u|) *
    Real.exp (|u ^ β * r0| / (1 - u))
  have hC_nn : 0 ≤ C := by positivity
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hu0.le hu1).mul_left C) fun n ↦ ?_
  have hqp_n : q ^ n * (y * q ^ n) ^ (p - 1) = y ^ (p - 1) * u ^ n := by
    rw [Real.mul_rpow hypos.le (pow_nonneg hq0.le n)]
    have hq1' : q ^ n * (q ^ n) ^ (p - 1) = u ^ n := by
      rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0,
        ← Real.rpow_natCast u n, ← Real.rpow_mul hq0.le]
      congr 1; ring
    calc q ^ n * (y ^ (p - 1) * (q ^ n) ^ (p - 1)) =
          y ^ (p - 1) * (q ^ n * (q ^ n) ^ (p - 1)) := by ring
      _ = y ^ (p - 1) * u ^ n := by rw [hq1']
  have harg1 : (y * q ^ n * q) ^ p / z ^ p = r0 * u ^ (n + 1) := by
    rw [Real.mul_rpow (mul_nonneg hypos.le (pow_nonneg hq0.le n)) hq0.le,
      Real.mul_rpow hypos.le (pow_nonneg hq0.le n), ← Real.rpow_natCast q n,
      ← Real.rpow_mul hq0.le, mul_comm (n : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
    change y ^ p * u ^ n * u / z ^ p = (y ^ p / z ^ p) * u ^ (n + 1)
    rw [pow_succ]; ring
  have harg2 : u ^ (β - 1) * (r0 * u ^ (n + 1)) = u ^ β * r0 * u ^ n := by
    rw [pow_succ']
    calc u ^ (β - 1) * (r0 * (u * u ^ n)) = (u ^ (β - 1) * u) * r0 * u ^ n := by ring
      _ = u ^ β * r0 * u ^ n := by
          rw [← Real.rpow_add_one hu0.ne' (β - 1), sub_add_cancel]
  have hpoch_rel : TauCeti.qPochhammerInf (u ^ β * r0) u =
      TauCeti.qPochhammer (u ^ β * r0) u n *
        TauCeti.qPochhammerInf (u ^ β * r0 * u ^ n) u :=
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hu_norm (u ^ β * r0) n
  have hden_ne : TauCeti.qPochhammerInf (u ^ β * r0 * u ^ n) u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpoch_rel; exact hP0_ne hpoch_rel
  have hQ_ne : TauCeti.qPochhammer (u ^ β * r0) u n ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpoch_rel; exact hP0_ne hpoch_rel
  have hnum_le : |TauCeti.qPochhammerInf (r0 * u ^ (n + 1)) u| ≤ max M1 1 :=
    (hM1 ⟨n, rfl⟩).trans (le_max_left _ _)
  have hpoch_bound : |TauCeti.qPochhammer (u ^ β * r0) u n| ≤
      Real.exp (|u ^ β * r0| / (1 - u)) := by
    simpa [Real.norm_eq_abs, abs_of_pos hu0] using
      QCalculus.norm_qPochhammer_le_exp (u ^ β * r0) hu_norm n
  have hzp : 0 < z ^ p := Real.rpow_pos_of_pos hz p
  have hterm :
      q ^ n * ((y * q ^ n) ^ (p - 1) * pqSubPow p q z ((y * q ^ n) * q) (β - 1)) =
        (y ^ (p - 1) * z ^ (p * (β - 1))) *
          (TauCeti.qPochhammerInf (r0 * u ^ (n + 1)) u /
            TauCeti.qPochhammerInf (u ^ β * r0) u) *
          TauCeti.qPochhammer (u ^ β * r0) u n * u ^ n := by
    simp only [pqSubPow_def, qSubPow_def, hzp.not_ge, ↓reduceIte, ← Real.rpow_mul hz.le]
    change q ^ n * ((y * q ^ n) ^ (p - 1) * (z ^ (p * (β - 1)) *
      (TauCeti.qPochhammerInf ((y * q ^ n * q) ^ p / z ^ p) u /
        TauCeti.qPochhammerInf (u ^ (β - 1) * ((y * q ^ n * q) ^ p / z ^ p)) u))) = _
    rw [harg1, harg2, ← mul_assoc (q ^ n), hqp_n]
    have hquot :
        TauCeti.qPochhammerInf (r0 * u ^ (n + 1)) u /
          TauCeti.qPochhammerInf (u ^ β * r0 * u ^ n) u =
        (TauCeti.qPochhammerInf (r0 * u ^ (n + 1)) u /
          TauCeti.qPochhammerInf (u ^ β * r0) u) *
          TauCeti.qPochhammer (u ^ β * r0) u n := by
      rw [hpoch_rel, mul_comm (TauCeti.qPochhammer (u ^ β * r0) u n), ← div_div,
        div_mul_cancel₀ _ hQ_ne]
    rw [hquot]; ring
  rw [Real.norm_eq_abs, hterm, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_of_pos hu0]
  have h1 : |y ^ (p - 1) * z ^ (p * (β - 1))| *
      (|TauCeti.qPochhammerInf (r0 * u ^ (n + 1)) u| /
        |TauCeti.qPochhammerInf (u ^ β * r0) u|) *
      |TauCeti.qPochhammer (u ^ β * r0) u n| ≤ C := by
    have hdiv : |TauCeti.qPochhammerInf (r0 * u ^ (n + 1)) u| /
        |TauCeti.qPochhammerInf (u ^ β * r0) u| ≤
        max M1 1 / |TauCeti.qPochhammerInf (u ^ β * r0) u| :=
      div_le_div_of_nonneg_right hnum_le (abs_nonneg _)
    calc _ ≤ |y ^ (p - 1) * z ^ (p * (β - 1))| *
            (max M1 1 / |TauCeti.qPochhammerInf (u ^ β * r0) u|) *
            Real.exp (|u ^ β * r0| / (1 - u)) := by gcongr
      _ = C := rfl
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hu0.le n)

private lemma jacksonIntegral_kernel_aux {p q β y z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hβ : 0 < β) (hy0 : 0 ≤ y) (hz : 0 < z)
    (hqβ : (q ^ p) ^ β * (y ^ p / z ^ p) < 1) :
    jacksonIntegral q (fun w ↦ w ^ (p - 1) * pqSubPow p q z (w * q) (β - 1)) y =
      (z ^ (p * β) - pqSubPow p q z y β) / qNumberReal q (p * β) := by
  rcases hy0.eq_or_lt with rfl | hypos
  · rw [jacksonIntegral_zero_right, pqSubPow_zero_right hp q hz β, sub_self, zero_div]
  · set u : ℝ := q ^ p
    have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 p
    have hu1 : u < 1 := Real.rpow_lt_one hq0.le hq1 hp
    have hu_norm : ‖u‖ < 1 := norm_real_lt_one hu0 hu1
    set c : ℝ := qNumberReal q (p * β)
    have hc_pos : 0 < c := qNumberReal_pos hq0 hq1 (mul_pos hp hβ)
    let F : ℝ → ℝ := fun w ↦ -pqSubPow p q z w β / c
    have hF0 : F 0 = -z ^ (p * β) / c := by simp [F, pqSubPow_zero_right hp q hz β]
    have hqDeriv_F : ∀ n : ℕ,
        qDeriv q F (y * q ^ n) =
          (y * q ^ n) ^ (p - 1) * pqSubPow p q z ((y * q ^ n) * q) (β - 1) := by
      intro n
      have hwn_pos : 0 < y * q ^ n := mul_pos hypos (pow_pos hq0 n)
      have hwn_pow : (y * q ^ n) ^ p / z ^ p = (y ^ p / z ^ p) * u ^ n := by
        rw [Real.mul_rpow hypos.le (pow_nonneg hq0.le n), ← Real.rpow_natCast q n,
          ← Real.rpow_mul hq0.le, mul_comm (n : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
        ring
      have hqβn : u ^ β * ((y * q ^ n) ^ p / z ^ p) < 1 := by
        rw [hwn_pow]
        have hnn : 0 ≤ u ^ β * (y ^ p / z ^ p) :=
          mul_nonneg (Real.rpow_nonneg hu0.le β)
            (div_nonneg (Real.rpow_nonneg hypos.le p) (Real.rpow_nonneg hz.le p))
        calc u ^ β * ((y ^ p / z ^ p) * u ^ n) = (u ^ β * (y ^ p / z ^ p)) * u ^ n := by ring
          _ ≤ u ^ β * (y ^ p / z ^ p) := mul_le_of_le_one_right hnn (pow_le_one₀ hu0.le hu1.le)
          _ < 1 := hqβ
      have hd : qDeriv q F (y * q ^ n) =
          -qDeriv q (fun s ↦ pqSubPow p q z s β) (y * q ^ n) / c := by
        have hF_eq : F = fun s ↦ (-c⁻¹) * pqSubPow p q z s β := by
          ext s; simp [F, div_eq_mul_inv]; ring
        rw [hF_eq, qDeriv_const_mul q _ _ hwn_pos.ne']; ring
      rw [hd, qDeriv_pqSubPow_right hq0 hq1 hp hz hwn_pos hqβn]
      field_simp [hc_pos.ne']; ring
    have hlim : Tendsto (fun N : ℕ ↦ F (y * q ^ N)) atTop (nhds (F 0)) := by
      have huN : Tendsto (fun N : ℕ ↦ u ^ N) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu_norm
      have hr : Tendsto (fun N : ℕ ↦ (y ^ p / z ^ p) * u ^ N) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul huN
      have hur : Tendsto (fun N : ℕ ↦ u ^ β * ((y ^ p / z ^ p) * u ^ N)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hr
      have hP_cont := continuous_qPochhammerInf_real hu_norm
      have hP0 : TauCeti.qPochhammerInf 0 u = 1 := TauCeti.qPochhammerInf_zero_left u
      have hnum : Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf ((y ^ p / z ^ p) * u ^ N) u)
          atTop (nhds 1) := by rw [← hP0]; exact (hP_cont.tendsto 0).comp hr
      have hden : Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (u ^ β * ((y ^ p / z ^ p) * u ^ N)) u)
          atTop (nhds 1) := by rw [← hP0]; exact (hP_cont.tendsto 0).comp hur
      have hzp : 0 < z ^ p := Real.rpow_pos_of_pos hz p
      have hsub_lim : Tendsto (fun N : ℕ ↦ pqSubPow p q z (y * q ^ N) β)
          atTop (nhds (z ^ (p * β))) := by
        have heq : (fun N : ℕ ↦ pqSubPow p q z (y * q ^ N) β) =
            fun N : ℕ ↦ z ^ (p * β) *
              (TauCeti.qPochhammerInf ((y ^ p / z ^ p) * u ^ N) u /
                TauCeti.qPochhammerInf (u ^ β * ((y ^ p / z ^ p) * u ^ N)) u) := by
          ext N
          have hwn_pow : (y * q ^ N) ^ p / z ^ p = (y ^ p / z ^ p) * u ^ N := by
            rw [Real.mul_rpow hypos.le (pow_nonneg hq0.le N), ← Real.rpow_natCast q N,
              ← Real.rpow_mul hq0.le, mul_comm (N : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
            ring
          simp only [pqSubPow_def, qSubPow_def, hzp.not_ge, ↓reduceIte, ← Real.rpow_mul hz.le]
          change z ^ (p * β) * (TauCeti.qPochhammerInf ((y * q ^ N) ^ p / z ^ p) u /
            TauCeti.qPochhammerInf (u ^ β * ((y * q ^ N) ^ p / z ^ p)) u) = _
          rw [hwn_pow]
        rw [heq]; simpa using tendsto_const_nhds.mul (hnum.div hden one_ne_zero)
      rw [hF0]; exact hsub_lim.neg.div_const c
    have hsumm : Summable fun n : ℕ ↦ q ^ n * qDeriv q F (y * q ^ n) :=
      (summable_kernel hq0 hq1 hp hβ hypos hz hqβ).congr fun n ↦ by rw [hqDeriv_F n]
    have hftc := jacksonIntegral_qDeriv_of_tendsto hsumm hlim
    have hftc' : jacksonIntegral q
        (fun w ↦ w ^ (p - 1) * pqSubPow p q z (w * q) (β - 1)) y = F y - F 0 := by
      have hcongr : jacksonIntegral q (qDeriv q F) y =
          jacksonIntegral q (fun w ↦ w ^ (p - 1) * pqSubPow p q z (w * q) (β - 1)) y := by
        simp only [jacksonIntegral_def]; congr 1; exact tsum_congr fun n ↦ by rw [hqDeriv_F n]
      rwa [← hcongr]
    rw [hftc', hF0]; simp only [F]; ring

/-- Telescoping Jackson $q$-integral of the $(p, q)$-power difference kernel:
$\int_a^x w^{p-1} (x^p - (wq)^p)_{q^p}^{(\beta - 1)}\,d_q w =
\frac{(x^p - a^p)_{q^p}^{(\beta)}}{[p\beta]_q}$
for $0 < q < 1$, $0 < p$, $0 < \beta$, $0 \le a \le x$, $0 < x$, and
$(q^p)^\beta (a^p / x^p) < 1$. -/
theorem jacksonIntegralOn_kernel {p q β a x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hβ : 0 < β) (ha0 : 0 ≤ a) (_hax : a ≤ x) (hx : 0 < x)
    (hqβ : (q ^ p) ^ β * (a ^ p / x ^ p) < 1) :
    jacksonIntegralOn q (fun w ↦ w ^ (p - 1) * pqSubPow p q x (w * q) (β - 1)) a x =
      pqSubPow p q x a β / qNumberReal q (p * β) := by
  have hu0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hu1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hqβx : (q ^ p) ^ β * (x ^ p / x ^ p) < 1 := by
    rw [div_self (Real.rpow_pos_of_pos hx p).ne', mul_one]; exact Real.rpow_lt_one hu0.le hu1 hβ
  rw [jacksonIntegralOn_def,
    jacksonIntegral_kernel_aux hq0 hq1 hp hβ hx.le hx hqβx,
    jacksonIntegral_kernel_aux hq0 hq1 hp hβ ha0 hx hqβ,
    pqSubPow_self p q hx β]
  ring

/-- Generalized Riemann--Liouville $(p, q)$-fractional derivative of a constant function for
$0 < \alpha < 1$:
$(D_{a^+, p, q}^\alpha c)(x) = \frac{c ([p]_q)^\alpha}{\Gamma_{q^p}(1 - \alpha)}
(x^p - a^p)_{q^p}^{(-\alpha)}$
for $0 < q < 1$, $0 < p$, $0 < \alpha < 1$, $0 \le a < x$, and
$(q^p)^{-\alpha} (a^p / x^p) < 1$. -/
theorem pqRLDeriv_const_of_lt_one {p q α a x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (ha0 : 0 ≤ a) (hax : a < x)
    (hqα : (q ^ p) ^ (-α) * (a ^ p / x ^ p) < 1) (c : ℝ) :
    pqRLDeriv a p q α (fun _ ↦ c) x =
      c * (qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α) * pqSubPow p q x a (-α) := by
  have hx : 0 < x := lt_of_le_of_lt ha0 hax
  have hu0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hu1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hp1α : qNumberReal q (p * (1 - α)) ≠ 0 :=
    (qNumberReal_pos hq0 hq1 (mul_pos hp h1α)).ne'
  have hqβa : (q ^ p) ^ (1 - α) * (a ^ p / x ^ p) < 1 := by
    have hle : (q ^ p) ^ (1 - α) ≤ (q ^ p) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le (by linarith)
    calc (q ^ p) ^ (1 - α) * (a ^ p / x ^ p) ≤ (q ^ p) ^ (-α) * (a ^ p / x ^ p) :=
          mul_le_mul_of_nonneg_right hle
            (div_nonneg (Real.rpow_nonneg ha0 p) (Real.rpow_nonneg hx.le p))
      _ < 1 := hqα
  have hqβx : (q ^ p) ^ (1 - α) * (x ^ p / x ^ p) < 1 := by
    rw [div_self (Real.rpow_pos_of_pos hx p).ne', mul_one]; exact Real.rpow_lt_one hu0.le hu1 h1α
  have hqx_pos : 0 < q * x := mul_pos hq0 hx
  have hqβqx : (q ^ p) ^ (1 - α) * (a ^ p / (q * x) ^ p) < 1 := by
    have hqx_pow : (q * x) ^ p = q ^ p * x ^ p := Real.mul_rpow hq0.le hx.le
    have hshift : (q ^ p) ^ (1 - α) * (a ^ p / (q * x) ^ p) =
        (q ^ p) ^ (-α) * (a ^ p / x ^ p) := by
      have hexp : (q ^ p) ^ (1 - α) * (q ^ p)⁻¹ = (q ^ p) ^ (-α) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; congr 1; ring
      calc (q ^ p) ^ (1 - α) * (a ^ p / (q * x) ^ p) =
            ((q ^ p) ^ (1 - α) * (q ^ p)⁻¹) * (a ^ p / x ^ p) := by
              rw [hqx_pow]; field_simp [hu0.ne', (Real.rpow_pos_of_pos hx p).ne']
        _ = (q ^ p) ^ (-α) * (a ^ p / x ^ p) := by rw [hexp]
    rwa [hshift]
  have hqβqx2 : (q ^ p) ^ (1 - α) * ((q * x) ^ p / (q * x) ^ p) < 1 := by
    rw [div_self (Real.rpow_pos_of_pos hqx_pos p).ne', mul_one]
    exact Real.rpow_lt_one hu0.le hu1 h1α
  have heval : ∀ y : ℝ, 0 < y →
      (q ^ p) ^ (1 - α) * (a ^ p / y ^ p) < 1 →
      (q ^ p) ^ (1 - α) * (y ^ p / y ^ p) < 1 →
      pqFracInt a p q (1 - α) (fun _ ↦ c) y =
        (c * (qNumberReal q p) ^ α / (qGammaReal (q ^ p) (1 - α) *
          qNumberReal q (p * (1 - α)))) * pqSubPow p q y a (1 - α) := by
    intro y hy hy1 hy2
    rw [pqFracInt_of_ne_zero a p q h1α.ne', sub_sub_cancel]
    have hfun : (fun w ↦ w ^ (p - 1) * c * pqSubPow p q y (w * q) (1 - α - 1)) =
        fun w ↦ c * (w ^ (p - 1) * pqSubPow p q y (w * q) (1 - α - 1)) := by ext w; ring
    have hker : jacksonIntegralOn q
        (fun w ↦ w ^ (p - 1) * pqSubPow p q y (w * q) (1 - α - 1)) a y =
        pqSubPow p q y a (1 - α) / qNumberReal q (p * (1 - α)) := by
      rw [jacksonIntegralOn_def,
        jacksonIntegral_kernel_aux hq0 hq1 hp h1α hy.le hy hy2,
        jacksonIntegral_kernel_aux hq0 hq1 hp h1α ha0 hy hy1,
        pqSubPow_self p q hy (1 - α)]
      ring
    rw [hfun, jacksonIntegralOn_const_mul, hker]; ring
  rw [pqRLDeriv_of_lt_one a p q hα0 hα1, qDeriv_of_ne_zero hx.ne',
    heval x hx hqβa hqβx, heval (q * x) hqx_pos hqβqx hqβqx2]
  have hsub_quot :
      ((c * (qNumberReal q p) ^ α / (qGammaReal (q ^ p) (1 - α) *
          qNumberReal q (p * (1 - α)))) * pqSubPow p q x a (1 - α) -
        (c * (qNumberReal q p) ^ α / (qGammaReal (q ^ p) (1 - α) *
          qNumberReal q (p * (1 - α)))) * pqSubPow p q (q * x) a (1 - α)) /
        ((1 - q) * x) =
      (c * (qNumberReal q p) ^ α / (qGammaReal (q ^ p) (1 - α) *
          qNumberReal q (p * (1 - α)))) *
        qDeriv q (fun t ↦ pqSubPow p q t a (1 - α)) x := by
    rw [qDeriv_of_ne_zero hx.ne']; ring
  rw [hsub_quot,
    qDeriv_pqSubPow_left hq0 hq1 hp hx ha0 (by simpa [sub_sub_cancel] using hqα)]
  have hxpow : x ^ (1 - p) * x ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hx, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
  have hexp : 1 - α - 1 = -α := by ring
  rw [hexp]
  calc x ^ (1 - p) * ((c * (qNumberReal q p) ^ α / (qGammaReal (q ^ p) (1 - α) *
        qNumberReal q (p * (1 - α)))) *
      (x ^ (p - 1) * qNumberReal q (p * (1 - α)) * pqSubPow p q x a (-α)))
      = (x ^ (1 - p) * x ^ (p - 1)) *
          (c * (qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
          (qNumberReal q (p * (1 - α)) / qNumberReal q (p * (1 - α))) *
          pqSubPow p q x a (-α) := by ring
    _ = c * (qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α) * pqSubPow p q x a (-α) := by
        rw [hxpow, div_self hp1α, one_mul, mul_one]

/-- Relation between Caputo-type and Riemann--Liouville $(p, q)$-fractional derivatives for
$0 < \alpha < 1$ (Eq. (12), first equality):
$({}^c D_{a^+, p, q}^\alpha f)(x) = (D_{a^+, p, q}^\alpha f)(x) -
(D_{a^+, p, q}^\alpha (w \mapsto f(a)))(x)$. -/
theorem caputoPQDeriv_eq_pqRLDeriv_sub (a p q : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0)
    (hsfa : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f (a * q ^ n) *
        pqSubPow p q x (a * q ^ n * q) (-α)))
    (hsca : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f a *
        pqSubPow p q x (a * q ^ n * q) (-α)))
    (hsfx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hscx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * f a *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsfaqx : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f (a * q ^ n) *
        pqSubPow p q (q * x) (a * q ^ n * q) (-α)))
    (hscaqx : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f a *
        pqSubPow p q (q * x) (a * q ^ n * q) (-α)))
    (hsfqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * f (q * x * q ^ n) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hscqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * f a *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α))) :
    caputoPQDeriv a p q α f x =
      pqRLDeriv a p q α f x - pqRLDeriv a p q α (fun _ ↦ f a) x := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hsub : ∀ y : ℝ,
      (Summable fun n : ℕ ↦
        q ^ n * ((a * q ^ n) ^ (p - 1) * f (a * q ^ n) *
          pqSubPow p q y (a * q ^ n * q) (-α))) →
      (Summable fun n : ℕ ↦
        q ^ n * ((a * q ^ n) ^ (p - 1) * f a *
          pqSubPow p q y (a * q ^ n * q) (-α))) →
      (Summable fun n : ℕ ↦
        q ^ n * ((y * q ^ n) ^ (p - 1) * f (y * q ^ n) *
          pqSubPow p q y (y * q ^ n * q) (-α))) →
      (Summable fun n : ℕ ↦
        q ^ n * ((y * q ^ n) ^ (p - 1) * f a *
          pqSubPow p q y (y * q ^ n * q) (-α))) →
      pqFracInt a p q (1 - α) (fun w ↦ f w - f a) y =
        pqFracInt a p q (1 - α) f y - pqFracInt a p q (1 - α) (fun _ ↦ f a) y := by
    intro y h1 h2 h3 h4
    rw [pqFracInt_of_ne_zero a p q h1α, pqFracInt_of_ne_zero a p q h1α,
      pqFracInt_of_ne_zero a p q h1α]
    have hfn : (fun w ↦ w ^ (p - 1) * (f w - f a) * pqSubPow p q y (w * q) (1 - α - 1)) =
        fun w ↦ w ^ (p - 1) * f w * pqSubPow p q y (w * q) (1 - α - 1) -
          w ^ (p - 1) * f a * pqSubPow p q y (w * q) (1 - α - 1) := by ext w; ring
    have hexp : 1 - α - 1 = -α := by ring
    rw [hfn, jacksonIntegralOn_sub q a y (by simpa [hexp] using h1) (by simpa [hexp] using h2)
      (by simpa [hexp] using h3) (by simpa [hexp] using h4)]
    ring
  rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one a p q hα0 hα1,
    pqRLDeriv_of_lt_one a p q hα0 hα1, pqRLDeriv_of_lt_one a p q hα0 hα1,
    qDeriv_of_ne_zero hx, qDeriv_of_ne_zero hx, qDeriv_of_ne_zero hx,
    hsub x hsfa hsca hsfx hscx, hsub (q * x) hsfaqx hscaqx hsfqx hscqx]
  ring

/-- Combined Eq. (12) identity for $0 < \alpha < 1$ (correcting the source's `[f(0)]` to `f(a)`):
$({}^c D_{a^+, p, q}^\alpha f)(x) = (D_{a^+, p, q}^\alpha f)(x) -
\frac{f(a) ([p]_q)^\alpha}{\Gamma_{q^p}(1 - \alpha)} (x^p - a^p)_{q^p}^{(-\alpha)}$. -/
theorem caputoPQDeriv_eq_pqRLDeriv_sub_kernel {p q α a x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (ha0 : 0 ≤ a) (hax : a < x)
    (hqα : (q ^ p) ^ (-α) * (a ^ p / x ^ p) < 1) (f : ℝ → ℝ)
    (hsfa : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f (a * q ^ n) *
        pqSubPow p q x (a * q ^ n * q) (-α)))
    (hsca : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f a *
        pqSubPow p q x (a * q ^ n * q) (-α)))
    (hsfx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * f (x * q ^ n) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hscx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * f a *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsfaqx : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f (a * q ^ n) *
        pqSubPow p q (q * x) (a * q ^ n * q) (-α)))
    (hscaqx : Summable fun n : ℕ ↦
      q ^ n * ((a * q ^ n) ^ (p - 1) * f a *
        pqSubPow p q (q * x) (a * q ^ n * q) (-α)))
    (hsfqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * f (q * x * q ^ n) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hscqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * f a *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α))) :
    caputoPQDeriv a p q α f x =
      pqRLDeriv a p q α f x -
        f a * (qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α) * pqSubPow p q x a (-α) := by
  have hx : 0 < x := lt_of_le_of_lt ha0 hax
  rw [caputoPQDeriv_eq_pqRLDeriv_sub a p q hα0 hα1 f hx.ne'
      hsfa hsca hsfx hscx hsfaqx hscaqx hsfqx hscqx,
    pqRLDeriv_const_of_lt_one hq0 hq1 hp hα0 hα1 ha0 hax hqα (f a)]

end KernelAndRLConst

/-! ### Caputo simplification on $q$-geometric grids and at $a = 0$ (Proposition 2 & Corollary 3) -/

section CaputoSimplification

private noncomputable def kernelNeg (p q α y s : ℝ) : ℝ := pqSubPow p q y s (-α)

private lemma kernelNeg_def (p q α y s : ℝ) : kernelNeg p q α y s = pqSubPow p q y s (-α) := rfl

private lemma kernelNeg_self (p q α : ℝ) {y : ℝ} (hy : 0 < y) : kernelNeg p q α y y = 0 :=
  pqSubPow_self p q hy (-α)

private lemma jacksonIntegralOn_geom_eq_sum {q : ℝ} (g : ℝ → ℝ) (x : ℝ) (N : ℕ)
    (hs : Summable fun n : ℕ ↦ q ^ n * g (x * q ^ n)) :
    jacksonIntegralOn q g (x * q ^ N) x =
      (1 - q) * x * ∑ n ∈ Finset.range N, q ^ n * g (x * q ^ n) := by
  rw [jacksonIntegralOn_def, jacksonIntegral_def, jacksonIntegral_def]
  have hshift : (1 - q) * (x * q ^ N) * ∑' n : ℕ, q ^ n * g (x * q ^ N * q ^ n) =
      (1 - q) * x * ∑' n : ℕ, q ^ (n + N) * g (x * q ^ (n + N)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_add, show x * q ^ N * q ^ n = x * (q ^ n * q ^ N) by ring]; ring
  rw [hshift, ← hs.sum_add_tsum_nat_add N]
  ring

private lemma discrete_kernel_step {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (n : ℕ) :
    x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
      ((kernelNeg p q α x (x * q ^ (n + 1)) -
        kernelNeg p q α (q * x) (x * q ^ (n + 1))) / ((1 - q) * x)))) =
      (kernelNeg p q α x (x * q ^ (n + 1)) -
        kernelNeg p q α x (x * q ^ n)) / ((1 - q) * x) := by
  simp only [kernelNeg]
  set u : ℝ := q ^ p
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 p
  have hu1 : u < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hxn_pos : 0 < x * q ^ n := mul_pos hx (pow_pos hq0 n)
  have hne1 : ∀ m k : ℕ, u ^ (-α) * u ^ m * u ^ k ≠ 1 := by
    intro m k hk
    have hexp_eq : u ^ (-α) * u ^ m * u ^ k = u ^ (((m + k : ℕ) : ℝ) - α) := by
      rw [← Real.rpow_natCast u m, ← Real.rpow_natCast u k,
        ← Real.rpow_add hu0, ← Real.rpow_add hu0]
      congr 1; push_cast; ring
    rw [hexp_eq] at hk
    rcases eq_or_ne (m + k) 0 with hmk0 | hmk_pos
    · rw [hmk0, Nat.cast_zero, zero_sub] at hk
      have hgt : 1 < u ^ (-α) := by
        rw [Real.rpow_neg hu0.le]
        exact (one_lt_inv₀ (Real.rpow_pos_of_pos hu0 α)).mpr (Real.rpow_lt_one hu0.le hu1 hα0)
      linarith
    · have hexp_pos : 0 < ((m + k : ℕ) : ℝ) - α := by
        have h1 : (1 : ℝ) ≤ (m + k : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmk_pos
        linarith
      exact (Real.rpow_lt_one hu0.le hu1 hexp_pos).ne hk
  have hpole_left : ∀ k : ℕ,
      (q ^ p) ^ (-α - 1) * ((x * q ^ (n + 1)) ^ p / x ^ p) * (q ^ p) ^ k ≠ 1 := by
    intro k hk
    have hyn_pow : (x * q ^ (n + 1)) ^ p / x ^ p = u ^ (n + 1) := by
      dsimp only [u]
      rw [Real.mul_rpow hx.le (pow_nonneg hq0.le (n + 1)), ← Real.rpow_natCast q (n + 1),
        ← Real.rpow_mul hq0.le, mul_comm ((n + 1 : ℕ) : ℝ) p, Real.rpow_mul hq0.le,
        Real.rpow_natCast]
      field_simp [(Real.rpow_pos_of_pos hx p).ne']
    have hk' : u ^ (-α - 1) * ((x * q ^ (n + 1)) ^ p / x ^ p) * u ^ k = 1 := hk
    rw [hyn_pow, pow_succ'] at hk'
    have hshift : u ^ (-α - 1) * (u * u ^ n) * u ^ k = u ^ (-α) * u ^ n * u ^ k := by
      calc u ^ (-α - 1) * (u * u ^ n) * u ^ k = (u ^ (-α - 1) * u) * u ^ n * u ^ k := by ring
        _ = u ^ (-α) * u ^ n * u ^ k := by
            rw [← Real.rpow_add_one hu0.ne' (-α - 1), sub_add_cancel]
    rw [hshift] at hk'
    exact hne1 n k hk'
  have hleft :
      (pqSubPow p q x (x * q ^ (n + 1)) (-α) -
        pqSubPow p q (q * x) (x * q ^ (n + 1)) (-α)) / ((1 - q) * x) =
      x ^ (p - 1) * qNumberReal q (p * (-α)) *
        pqSubPow p q x (x * q ^ (n + 1)) (-α - 1) := by
    rw [← qDeriv_of_ne_zero (f := fun t ↦ pqSubPow p q t (x * q ^ (n + 1)) (-α)) hx.ne']
    exact qDeriv_pqSubPow_left_of_ne_one hq0 hq1 hp hx hpole_left
  have hpole_right : ∀ k : ℕ,
      (q ^ p) ^ (-α) * ((x * q ^ n) ^ p / x ^ p) * (q ^ p) ^ k ≠ 1 := by
    intro k hk
    have hxn_pow : (x * q ^ n) ^ p / x ^ p = u ^ n := by
      dsimp only [u]
      rw [Real.mul_rpow hx.le (pow_nonneg hq0.le n), ← Real.rpow_natCast q n,
        ← Real.rpow_mul hq0.le, mul_comm (n : ℝ) p, Real.rpow_mul hq0.le, Real.rpow_natCast]
      field_simp [(Real.rpow_pos_of_pos hx p).ne']
    have hk' : u ^ (-α) * ((x * q ^ n) ^ p / x ^ p) * u ^ k = 1 := hk
    rw [hxn_pow] at hk'
    exact hne1 n k hk'
  have hright :
      (pqSubPow p q x (x * q ^ (n + 1)) (-α) -
        pqSubPow p q x (x * q ^ n) (-α)) / ((1 - q) * x) =
      q ^ n * ((x * q ^ n) ^ (p - 1) * qNumberReal q (p * (-α)) *
        pqSubPow p q x (x * q ^ (n + 1)) (-α - 1)) := by
    have h1 := qDeriv_pqSubPow_right_of_ne_one hq0 hq1 hp hx hxn_pos hpole_right
    rw [qDeriv_of_ne_zero hxn_pos.ne'] at h1
    have hqxn_shift : q * (x * q ^ n) = x * q ^ (n + 1) := by rw [pow_succ']; ring
    have hqxn_shift2 : x * q ^ n * q = x * q ^ (n + 1) := by rw [pow_succ]; ring
    rw [hqxn_shift] at h1
    rw [hqxn_shift2] at h1
    have h1' : (pqSubPow p q x (x * q ^ (n + 1)) (-α) -
        pqSubPow p q x (x * q ^ n) (-α)) / ((1 - q) * (x * q ^ n)) =
        (x * q ^ n) ^ (p - 1) * qNumberReal q (p * (-α)) *
          pqSubPow p q x (x * q ^ (n + 1)) (-α - 1) := by
      linear_combination -h1
    rw [← h1']
    field_simp [h1q.ne', hx.ne', hq0.ne']
  have hxpow : x ^ (1 - p) * x ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hx, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
  rw [hleft, hright]
  calc x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
        (x ^ (p - 1) * qNumberReal q (p * (-α)) *
          pqSubPow p q x (x * q ^ (n + 1)) (-α - 1))))
      = (x ^ (1 - p) * x ^ (p - 1)) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
          qNumberReal q (p * (-α)) * pqSubPow p q x (x * q ^ (n + 1)) (-α - 1))) := by ring
    _ = q ^ n * ((x * q ^ n) ^ (p - 1) * qNumberReal q (p * (-α)) *
          pqSubPow p q x (x * q ^ (n + 1)) (-α - 1)) := by rw [hxpow, one_mul]

private lemma abstract_geom_sbp {p q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x)
    (M : ℕ) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hK_self : ∀ y : ℝ, 0 < y → K y y = 0)
    (hK_step : ∀ n : ℕ,
      x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
        ((K x (x * q ^ (n + 1)) - K (q * x) (x * q ^ (n + 1))) / ((1 - q) * x)))) =
      (K x (x * q ^ (n + 1)) - K x (x * q ^ n)) / ((1 - q) * x))
    (hsx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f (x * q ^ (M + 1))) *
        K x (x * q ^ n * q)))
    (hsqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f (x * q ^ (M + 1))) *
        K (q * x) (q * x * q ^ n * q))) :
    x ^ (1 - p) * qDeriv q (fun y ↦ jacksonIntegralOn q
      (fun w ↦ w ^ (p - 1) * (f w - f (x * q ^ (M + 1))) * K y (w * q))
      (x * q ^ (M + 1)) y) x =
      (1 - q) * x * ∑ n ∈ Finset.range (M + 1),
        q ^ n * (qDeriv q f (x * q ^ n) * K x (x * q ^ n * q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qx_ne : (1 - q) * x ≠ 0 := mul_ne_zero h1q.ne' hx.ne'
  set cM : ℝ := f (x * q ^ (M + 1))
  have hHx : jacksonIntegralOn q
      (fun w ↦ w ^ (p - 1) * (f w - cM) * K x (w * q)) (x * q ^ (M + 1)) x =
      (1 - q) * x * ∑ n ∈ Finset.range (M + 1),
        q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - cM) * K x (x * q ^ (n + 1))) := by
    rw [jacksonIntegralOn_geom_eq_sum _ x (M + 1) hsx]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show x * q ^ n * q = x * q ^ (n + 1) by rw [pow_succ]; ring]
  have hqx_geom : x * q ^ (M + 1) = (q * x) * q ^ M := by rw [pow_succ']; ring
  have hHqx : jacksonIntegralOn q
      (fun w ↦ w ^ (p - 1) * (f w - cM) * K (q * x) (w * q)) (x * q ^ (M + 1)) (q * x) =
      (1 - q) * x * ∑ n ∈ Finset.range (M + 1),
        q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - cM) * K (q * x) (x * q ^ (n + 1))) := by
    rw [hqx_geom, jacksonIntegralOn_geom_eq_sum _ (q * x) M hsqx, Finset.sum_range_succ']
    have hzero_term : q ^ 0 * ((x * q ^ 0) ^ (p - 1) * (f (x * q ^ 0) - cM) *
        K (q * x) (x * q ^ (0 + 1))) = 0 := by
      have hK0 : K (q * x) (x * q ^ (0 + 1)) = 0 := by
        rw [pow_one, mul_comm x q]; exact hK_self (q * x) (mul_pos hq0 hx)
      rw [hK0, mul_zero, mul_zero]
    rw [hzero_term, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have harg1 : q * x * q ^ m = x * q ^ (m + 1) := by rw [pow_succ']; ring
    rw [harg1, show x * q ^ (m + 1) * q = x * q ^ (m + 1 + 1) by rw [pow_succ]; ring, pow_succ']
    ring
  rw [qDeriv_of_ne_zero hx.ne', hHx, hHqx]
  have hcancel : ∀ A : ℝ, x ^ (1 - p) * ((1 - q) * x * A) / ((1 - q) * x) = x ^ (1 - p) * A :=
    fun A ↦ by field_simp [h1qx_ne]
  have hK_step' : ∀ n : ℕ,
      x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
        (K x (x * q ^ (n + 1)) - K (q * x) (x * q ^ (n + 1))))) =
      K x (x * q ^ (n + 1)) - K x (x * q ^ n) := by
    intro n
    have hs := congrArg (fun z ↦ z * ((1 - q) * x)) (hK_step n)
    have hl : x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
          ((K x (x * q ^ (n + 1)) - K (q * x) (x * q ^ (n + 1))) / ((1 - q) * x)))) *
        ((1 - q) * x) =
        x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
          (K x (x * q ^ (n + 1)) - K (q * x) (x * q ^ (n + 1))))) := by
      field_simp [h1qx_ne]
    have hr : (K x (x * q ^ (n + 1)) - K x (x * q ^ n)) / ((1 - q) * x) * ((1 - q) * x) =
        K x (x * q ^ (n + 1)) - K x (x * q ^ n) := div_mul_cancel₀ _ h1qx_ne
    rwa [hl, hr] at hs
  have hdiff_sum :
      x ^ (1 - p) * (((1 - q) * x * ∑ n ∈ Finset.range (M + 1),
          q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - cM) * K x (x * q ^ (n + 1)))) -
        ((1 - q) * x * ∑ n ∈ Finset.range (M + 1),
          q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - cM) *
            K (q * x) (x * q ^ (n + 1))))) / ((1 - q) * x) =
      ∑ n ∈ Finset.range (M + 1),
        (f (x * q ^ n) - cM) * (K x (x * q ^ (n + 1)) - K x (x * q ^ n)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hterm :
        x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - cM) *
            K x (x * q ^ (n + 1))) -
          q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - cM) *
            K (q * x) (x * q ^ (n + 1)))) =
        (f (x * q ^ n) - cM) *
          (x ^ (1 - p) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
            (K x (x * q ^ (n + 1)) - K (q * x) (x * q ^ (n + 1)))))) := by ring
    rw [hterm, hK_step' n]
  rw [← mul_div_assoc, hdiff_sum]
  let u : ℕ → ℝ := fun n ↦ f (x * q ^ n) - cM
  let Kn : ℕ → ℝ := fun n ↦ K x (x * q ^ (n + 1))
  have hsbp : ∑ n ∈ Finset.range (M + 1), u n * (Kn n - K x (x * q ^ n)) =
      ∑ n ∈ Finset.range (M + 1), (u n - u (n + 1)) * Kn n := by
    have hsplit : ∑ n ∈ Finset.range (M + 1), u n * (Kn n - K x (x * q ^ n)) =
        (∑ n ∈ Finset.range (M + 1), u n * Kn n) -
          ∑ n ∈ Finset.range (M + 1), u n * K x (x * q ^ n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hshift2 : ∑ n ∈ Finset.range (M + 1), u n * K x (x * q ^ n) =
        ∑ n ∈ Finset.range (M + 1), u (n + 1) * Kn n := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have h0 : u 0 * K x (x * q ^ 0) = 0 := by simp [hK_self x hx]
      have hM1 : u (M + 1) * Kn M = 0 := by simp [u, cM]
      rw [h0, add_zero, hM1, add_zero]
    rw [hsplit, hshift2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsbp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hudiff : u n - u (n + 1) = (1 - q) * x * (q ^ n * qDeriv q f (x * q ^ n)) := by
    simp only [u, sub_sub_sub_cancel_right]
    exact (QCalculus.mul_pow_qDeriv_eq_sub q f x n).symm
  have hKarg : x * q ^ n * q = x * q ^ (n + 1) := by rw [pow_succ]; ring
  dsimp only [Kn]
  rw [hudiff, hKarg]
  ring

/-- Proposition 2 (Eq. (13), repaired kernel) on a $q$-geometric grid $a = x q^N$:
$({}^c D_{(x q^N)^+, p, q}^\alpha f)(x) =
\frac{([p]_q)^\alpha}{\Gamma_{q^p}(1 - \alpha)}
\int_{x q^N}^x [D_q f(w)] (x^p - (wq)^p)_{q^p}^{(-\alpha)}\,d_q w$
for $0 < q < 1$, $0 < p$, $0 < \alpha < 1$, $0 < x$, and $N \in \mathbb{N}$. -/
theorem caputoPQDeriv_geom_eq_jacksonIntegralOn {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (N : ℕ) (f : ℝ → ℝ)
    (hsx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f (x * q ^ N)) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f (x * q ^ N)) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hsrhs : Summable fun n : ℕ ↦
      q ^ n * (qDeriv q f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (-α))) :
    caputoPQDeriv (x * q ^ N) p q α f x =
      ((qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
        jacksonIntegralOn q (fun w ↦ qDeriv q f w * pqSubPow p q x (w * q) (-α))
          (x * q ^ N) x := by
  simp_rw [← kernelNeg_def] at hsx hsqx hsrhs ⊢
  rw [caputoPQDeriv_of_lt_one (x * q ^ N) p q hα0 hα1 f x,
    jacksonIntegralOn_geom_eq_sum
      (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q)) x N hsrhs]
  congr 1
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, mul_zero]
    let g_qx : ℝ → ℝ := fun w ↦ w ^ (p - 1) * (f w - f x) * kernelNeg p q α (q * x) (w * q)
    have hHqx0 : jacksonIntegralOn q g_qx x (q * x) = 0 := by
      have hneg : jacksonIntegralOn q g_qx x (q * x) = -jacksonIntegralOn q g_qx (q * x) x := by
        simp only [jacksonIntegralOn_def]; ring
      have hsqx0 : Summable fun n : ℕ ↦ q ^ n * g_qx (x * q ^ n) := by
        rw [← summable_nat_add_iff 1]
        have hsqx' : Summable fun n : ℕ ↦
            q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f x) *
              kernelNeg p q α (q * x) (q * x * q ^ n * q)) := by
          simpa using hsqx
        refine (hsqx'.mul_left q).congr fun n ↦ ?_
        dsimp only [g_qx]
        rw [pow_succ', show x * (q * q ^ n) = q * x * q ^ n by ring]; ring
      have hqx1 : q * x = x * q ^ 1 := by ring
      have hsum1 := jacksonIntegralOn_geom_eq_sum g_qx x 1 hsqx0
      have hK_qx : g_qx (x * q ^ 0) = 0 := by
        dsimp only [g_qx]
        rw [pow_zero, mul_one, mul_comm x q, kernelNeg_self p q α (mul_pos hq0 hx), mul_zero]
      rw [hneg, hqx1, hsum1, Finset.range_one, Finset.sum_singleton, hK_qx, mul_zero,
        mul_zero, neg_zero]
    rw [qDeriv_of_ne_zero hx.ne', jacksonIntegralOn_self]
    change x ^ (1 - p) * ((0 - jacksonIntegralOn q g_qx x (q * x)) / ((1 - q) * x)) = 0
    rw [hHqx0]; ring
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    exact abstract_geom_sbp hq0 hq1 hx M f (kernelNeg p q α)
      (fun y hy ↦ kernelNeg_self p q α hy) (discrete_kernel_step hq0 hq1 hp hα0 hα1 hx) hsx hsqx

private lemma tail_jacksonIntegral_zero {p q α x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) {f : ℝ → ℝ} (hf0 : ContinuousAt f 0) :
    Tendsto (fun N : ℕ ↦ jacksonIntegral q
      (fun w ↦ w ^ (p - 1) * (f w - f (x * q ^ N)) * kernelNeg p q α y (w * q))
      (x * q ^ N)) atTop (nhds 0) := by
  simp only [kernelNeg]
  set u : ℝ := q ^ p
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 p
  have hu1 : u < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hu_norm : ‖u‖ < 1 := norm_real_lt_one hu0 hu1
  have hq_norm : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  have hfa_tend : Tendsto (fun N : ℕ ↦ f (x * q ^ N)) atTop (nhds (f 0)) := by
    have harg : Tendsto (fun N : ℕ ↦ x * q ^ N) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm)
    exact hf0.tendsto.comp harg
  obtain ⟨Mf, hMf⟩ := hfa_tend.norm.bddAbove_range
  have hP_cont := continuous_qPochhammerInf_real hu_norm
  have hK_tend : Tendsto (fun k : ℕ ↦ pqSubPow p q y (x * q ^ (k + 1)) (-α))
      atTop (nhds (y ^ (p * (-α)))) := by
    have hk_pow : ∀ k : ℕ, (x * q ^ (k + 1)) ^ p / y ^ p = (x ^ p / y ^ p) * u ^ (k + 1) := by
      intro k
      rw [Real.mul_rpow hx.le (pow_nonneg hq0.le (k + 1)), ← Real.rpow_natCast q (k + 1),
        ← Real.rpow_mul hq0.le, mul_comm ((k + 1 : ℕ) : ℝ) p, Real.rpow_mul hq0.le,
        Real.rpow_natCast]
      ring
    have harg : Tendsto (fun k : ℕ ↦ (x ^ p / y ^ p) * u ^ (k + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (x ^ p / y ^ p) * (u * u ^ k)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu_norm))
      simpa [pow_succ'] using h1
    have harg2 : Tendsto (fun k : ℕ ↦ u ^ (-α) * ((x ^ p / y ^ p) * u ^ (k + 1)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul harg
    have hP0 : TauCeti.qPochhammerInf 0 u = 1 := TauCeti.qPochhammerInf_zero_left u
    have hnum : Tendsto (fun k : ℕ ↦ TauCeti.qPochhammerInf ((x ^ p / y ^ p) * u ^ (k + 1)) u)
        atTop (nhds 1) := by rw [← hP0]; exact (hP_cont.tendsto 0).comp harg
    have hden : Tendsto (fun k : ℕ ↦
        TauCeti.qPochhammerInf (u ^ (-α) * ((x ^ p / y ^ p) * u ^ (k + 1))) u)
        atTop (nhds 1) := by rw [← hP0]; exact (hP_cont.tendsto 0).comp harg2
    have heq : (fun k : ℕ ↦ pqSubPow p q y (x * q ^ (k + 1)) (-α)) =
        fun k : ℕ ↦ y ^ (p * (-α)) *
          (TauCeti.qPochhammerInf ((x ^ p / y ^ p) * u ^ (k + 1)) u /
            TauCeti.qPochhammerInf (u ^ (-α) * ((x ^ p / y ^ p) * u ^ (k + 1))) u) := by
      ext k
      simp only [pqSubPow_def, qSubPow_def, hyp.not_ge, ↓reduceIte, ← Real.rpow_mul hy.le]
      change y ^ (p * (-α)) * (TauCeti.qPochhammerInf ((x * q ^ (k + 1)) ^ p / y ^ p) u /
        TauCeti.qPochhammerInf (u ^ (-α) * ((x * q ^ (k + 1)) ^ p / y ^ p)) u) = _
      rw [hk_pow k]
    rw [heq]; simpa using tendsto_const_nhds.mul (hnum.div hden one_ne_zero)
  obtain ⟨MK, hMK⟩ := hK_tend.norm.bddAbove_range
  let B : ℝ := 2 * max Mf 1 * max MK 1
  have hB_nn : 0 ≤ B := by positivity
  let S : ℝ := ∑' n : ℕ, B * u ^ n
  have hS_summ : Summable fun n : ℕ ↦ B * u ^ n :=
    (summable_geometric_of_lt_one hu0.le hu1).mul_left B
  have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦ mul_nonneg hB_nn (pow_nonneg hu0.le n)
  have hbound : ∀ N : ℕ,
      ‖jacksonIntegral q
        (fun w ↦ w ^ (p - 1) * (f w - f (x * q ^ N)) * pqSubPow p q y (w * q) (-α))
        (x * q ^ N)‖ ≤ (|1 - q| * x ^ p * S) * u ^ N := by
    intro N
    rw [jacksonIntegral_def]
    have hterm_eq : ∀ n : ℕ,
        (1 - q) * (x * q ^ N) * (q ^ n * ((x * q ^ N * q ^ n) ^ (p - 1) *
          (f (x * q ^ N * q ^ n) - f (x * q ^ N)) *
          pqSubPow p q y (x * q ^ N * q ^ n * q) (-α))) =
        ((1 - q) * x ^ p * u ^ N) *
          ((f (x * q ^ (N + n)) - f (x * q ^ N)) *
            pqSubPow p q y (x * q ^ (N + n + 1)) (-α) * u ^ n) := by
      intro n
      have harg1 : x * q ^ N * q ^ n = x * q ^ (N + n) := by rw [pow_add]; ring
      have harg2 : x * q ^ (N + n) * q = x * q ^ (N + n + 1) := by rw [pow_succ]; ring
      have hpow_merge : (x * q ^ N) * (q ^ n * (x * q ^ (N + n)) ^ (p - 1)) =
          x ^ p * u ^ N * u ^ n := by
        rw [Real.mul_rpow hx.le (pow_nonneg hq0.le (N + n))]
        have hx1 : x * x ^ (p - 1) = x ^ p := by
          rw [mul_comm, ← Real.rpow_add_one hx.ne', sub_add_cancel]
        have hq1' : q ^ N * (q ^ n * (q ^ (N + n)) ^ (p - 1)) = u ^ N * u ^ n := by
          rw [← Real.rpow_natCast q N, ← Real.rpow_natCast q n,
            ← Real.rpow_natCast q (N + n), ← Real.rpow_mul hq0.le,
            ← Real.rpow_add hq0, ← Real.rpow_add hq0,
            ← Real.rpow_natCast u N, ← Real.rpow_natCast u n,
            ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
          congr 1; push_cast; ring
        calc (x * q ^ N) * (q ^ n * (x ^ (p - 1) * (q ^ (N + n)) ^ (p - 1)))
            = (x * x ^ (p - 1)) * (q ^ N * (q ^ n * (q ^ (N + n)) ^ (p - 1))) := by ring
          _ = x ^ p * u ^ N * u ^ n := by rw [hx1, hq1']; ring
      rw [harg1, harg2]
      calc (1 - q) * (x * q ^ N) * (q ^ n * ((x * q ^ (N + n)) ^ (p - 1) *
            (f (x * q ^ (N + n)) - f (x * q ^ N)) *
            pqSubPow p q y (x * q ^ (N + n + 1)) (-α)))
          = (1 - q) * ((x * q ^ N) * (q ^ n * (x * q ^ (N + n)) ^ (p - 1))) *
              ((f (x * q ^ (N + n)) - f (x * q ^ N)) *
                pqSubPow p q y (x * q ^ (N + n + 1)) (-α)) := by ring
        _ = ((1 - q) * x ^ p * u ^ N) *
              ((f (x * q ^ (N + n)) - f (x * q ^ N)) *
                pqSubPow p q y (x * q ^ (N + n + 1)) (-α) * u ^ n) := by
            rw [hpow_merge]; ring
    have hinner_bound : ∀ n : ℕ,
        ‖(f (x * q ^ (N + n)) - f (x * q ^ N)) *
          pqSubPow p q y (x * q ^ (N + n + 1)) (-α) * u ^ n‖ ≤ B * u ^ n := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hu0]
      have hf_diff : |f (x * q ^ (N + n)) - f (x * q ^ N)| ≤ 2 * max Mf 1 := by
        have h1 : |f (x * q ^ (N + n))| ≤ max Mf 1 := (hMf ⟨N + n, rfl⟩).trans (le_max_left _ _)
        have h2 : |f (x * q ^ N)| ≤ max Mf 1 := (hMf ⟨N, rfl⟩).trans (le_max_left _ _)
        linarith [abs_sub (f (x * q ^ (N + n))) (f (x * q ^ N))]
      have hK_le : |pqSubPow p q y (x * q ^ (N + n + 1)) (-α)| ≤ max MK 1 :=
        (hMK ⟨N + n, rfl⟩).trans (le_max_left _ _)
      have hprod : |f (x * q ^ (N + n)) - f (x * q ^ N)| *
          |pqSubPow p q y (x * q ^ (N + n + 1)) (-α)| ≤ B := by dsimp only [B]; gcongr
      exact mul_le_mul_of_nonneg_right hprod (pow_nonneg hu0.le n)
    have hsumm_inner : Summable fun n : ℕ ↦
        ‖(f (x * q ^ (N + n)) - f (x * q ^ N)) *
          pqSubPow p q y (x * q ^ (N + n + 1)) (-α) * u ^ n‖ :=
      hS_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hinner_bound
    have hsum_le : ‖∑' n : ℕ, (f (x * q ^ (N + n)) - f (x * q ^ N)) *
        pqSubPow p q y (x * q ^ (N + n + 1)) (-α) * u ^ n‖ ≤ S :=
      (norm_tsum_le_tsum_norm hsumm_inner).trans (hsumm_inner.tsum_le_tsum hinner_bound hS_summ)
    rw [← tsum_mul_left]; simp_rw [hterm_eq]
    rw [tsum_mul_left, norm_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (Real.rpow_pos_of_pos hx p), abs_of_pos hu0]
    calc |1 - q| * x ^ p * u ^ N * ‖∑' n : ℕ, _‖
        ≤ |1 - q| * x ^ p * u ^ N * S := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (|1 - q| * x ^ p * S) * u ^ N := by ring
  refine squeeze_zero_norm hbound ?_
  simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu_norm)

/-- Proposition 2 (Eq. (13), repaired kernel) at lower limit $a = 0$:
$({}^c D_{0^+, p, q}^\alpha f)(x) =
\frac{([p]_q)^\alpha}{\Gamma_{q^p}(1 - \alpha)}
\int_0^x [D_q f(w)] (x^p - (wq)^p)_{q^p}^{(-\alpha)}\,d_q w$
for $0 < q < 1$, $0 < p$, $0 < \alpha < 1$, $0 < x$, and $f$ continuous at $0$. -/
theorem caputoPQDeriv_zero_eq_jacksonIntegralOn {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) {f : ℝ → ℝ}
    (hf0 : ContinuousAt f 0)
    (hsx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f 0) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f 0) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hsrhs : Summable fun n : ℕ ↦
      q ^ n * (qDeriv q f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (-α))) :
    caputoPQDeriv 0 p q α f x =
      ((qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
        jacksonIntegralOn q (fun w ↦ qDeriv q f w * pqSubPow p q x (w * q) (-α)) 0 x := by
  have hu0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have hu1 : q ^ p < 1 := Real.rpow_lt_one hq0.le hq1 hp
  have hq_norm : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hqx_pos : 0 < q * x := mul_pos hq0 hx
  have hfa_tend : Tendsto (fun N : ℕ ↦ f (x * q ^ N)) atTop (nhds (f 0)) := by
    have harg : Tendsto (fun N : ℕ ↦ x * q ^ N) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm)
    exact hf0.tendsto.comp harg
  have hkernel_summ : ∀ y : ℝ, 0 < y →
      Summable fun n : ℕ ↦
        q ^ n * ((y * q ^ n) ^ (p - 1) * kernelNeg p q α y (y * q ^ n * q)) := by
    intro y hy
    have hqβ : (q ^ p) ^ (1 - α) * (y ^ p / y ^ p) < 1 := by
      rw [div_self (Real.rpow_pos_of_pos hy p).ne', mul_one]; exact Real.rpow_lt_one hu0.le hu1 h1α
    simpa [kernelNeg, show 1 - α - 1 = -α by ring] using summable_kernel hq0 hq1 hp h1α hy hy hqβ
  have hH_tend : ∀ y : ℝ, 0 < y →
      (Summable fun n : ℕ ↦
        q ^ n * ((y * q ^ n) ^ (p - 1) * (f (y * q ^ n) - f 0) *
          kernelNeg p q α y (y * q ^ n * q))) →
      Tendsto (fun N : ℕ ↦ jacksonIntegralOn q
        (fun w ↦ w ^ (p - 1) * (f w - f (x * q ^ N)) * kernelNeg p q α y (w * q))
        (x * q ^ N) y) atTop
      (nhds (jacksonIntegralOn q
        (fun w ↦ w ^ (p - 1) * (f w - f 0) * kernelNeg p q α y (w * q)) 0 y)) := by
    intro y hy hsy
    let K_y : ℝ → ℝ := fun w ↦ w ^ (p - 1) * kernelNeg p q α y (w * q)
    have hsplit_y : ∀ N : ℕ,
        jacksonIntegral q (fun w ↦ (f w - f (x * q ^ N)) * K_y w) y =
        jacksonIntegral q (fun w ↦ (f w - f 0) * K_y w) y +
          (f 0 - f (x * q ^ N)) * jacksonIntegral q K_y y := by
      intro N
      have hzero_summ : ∀ h : ℝ → ℝ, Summable fun n : ℕ ↦ q ^ n * h (0 * q ^ n) := by
        intro h; simpa [zero_mul] using (summable_geometric_of_lt_one hq0.le hq1).mul_right (h 0)
      have h1 := jacksonIntegralOn_add q
        (f := fun w ↦ (f w - f 0) * K_y w)
        (g := fun w ↦ (f 0 - f (x * q ^ N)) * K_y w)
        0 y
        (hzero_summ (fun w ↦ (f w - f 0) * K_y w))
        (hzero_summ (fun w ↦ (f 0 - f (x * q ^ N)) * K_y w))
        (hsy.congr fun n ↦ by dsimp only [K_y]; ring)
        (((hkernel_summ y hy).mul_left (f 0 - f (x * q ^ N))).congr fun n ↦ by
          dsimp only [K_y]; ring)
      simp only [jacksonIntegralOn_zero_left] at h1
      have hfn : (fun w ↦ (f w - f 0) * K_y w + (f 0 - f (x * q ^ N)) * K_y w) =
          fun w ↦ (f w - f (x * q ^ N)) * K_y w := by ext w; ring
      have hcmul : jacksonIntegral q (fun w ↦ (f 0 - f (x * q ^ N)) * K_y w) y =
          (f 0 - f (x * q ^ N)) * jacksonIntegral q K_y y := by
        have h2 := jacksonIntegralOn_const_mul q (f 0 - f (x * q ^ N)) K_y 0 y
        simp only [jacksonIntegralOn_zero_left] at h2
        exact h2
      rw [hfn, hcmul] at h1; exact h1
    have hlim_y : Tendsto (fun N : ℕ ↦ jacksonIntegral q
        (fun w ↦ w ^ (p - 1) * (f w - f (x * q ^ N)) * kernelNeg p q α y (w * q)) y)
        atTop (nhds (jacksonIntegral q
          (fun w ↦ w ^ (p - 1) * (f w - f 0) * kernelNeg p q α y (w * q)) y)) := by
      have hcongr1 : (fun N : ℕ ↦ jacksonIntegral q
          (fun w ↦ w ^ (p - 1) * (f w - f (x * q ^ N)) * kernelNeg p q α y (w * q)) y) =
          fun N : ℕ ↦ jacksonIntegral q (fun w ↦ (f w - f (x * q ^ N)) * K_y w) y := by
        ext N; congr 1; ext w; dsimp only [K_y]; ring
      have hcongr2 : jacksonIntegral q
          (fun w ↦ w ^ (p - 1) * (f w - f 0) * kernelNeg p q α y (w * q)) y =
          jacksonIntegral q (fun w ↦ (f w - f 0) * K_y w) y := by
        congr 1; ext w; dsimp only [K_y]; ring
      rw [hcongr1, hcongr2]; simp_rw [hsplit_y]
      have hdiff0 : Tendsto (fun N : ℕ ↦ f 0 - f (x * q ^ N)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := f 0)).sub hfa_tend
      simpa using tendsto_const_nhds.add (hdiff0.mul tendsto_const_nhds)
    rw [jacksonIntegralOn_zero_left]; simp_rw [jacksonIntegralOn_def]
    simpa using hlim_y.sub (tail_jacksonIntegral_zero hq0 hq1 hp hx hy hf0)
  simp_rw [← kernelNeg_def] at hsx hsqx hsrhs ⊢
  have hlhs_tend : Tendsto (fun N : ℕ ↦ caputoPQDeriv (x * q ^ N) p q α f x)
      atTop (nhds (caputoPQDeriv 0 p q α f x)) := by
    simp_rw [caputoPQDeriv_of_lt_one _ p q hα0 hα1 f x, ← kernelNeg_def, qDeriv_of_ne_zero hx.ne']
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (((hH_tend x hx hsx).sub (hH_tend (q * x) hqx_pos hsqx)).div_const ((1 - q) * x)))
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      ((qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
        jacksonIntegralOn q (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q))
          (x * q ^ N) x)
      atTop (nhds (((qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
        jacksonIntegralOn q (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q)) 0 x)) := by
    have htail_rhs : Tendsto (fun N : ℕ ↦ jacksonIntegral q
        (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q)) (x * q ^ N))
        atTop (nhds 0) := by
      let g_rhs : ℕ → ℝ := fun n ↦
        q ^ n * (qDeriv q f (x * q ^ n) * kernelNeg p q α x (x * q ^ n * q))
      have hrew : ∀ N : ℕ,
          jacksonIntegral q (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q)) (x * q ^ N) =
          (1 - q) * x * ((∑' n : ℕ, g_rhs n) - ∑ n ∈ Finset.range N, g_rhs n) := by
        intro N
        have htsum_eq : q ^ N * (∑' n : ℕ, q ^ n * (qDeriv q f (x * q ^ N * q ^ n) *
            kernelNeg p q α x (x * q ^ N * q ^ n * q))) = ∑' n : ℕ, g_rhs (n + N) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          dsimp only [g_rhs]
          rw [pow_add, show x * q ^ N * q ^ n = x * (q ^ n * q ^ N) by ring]; ring
        have htail_eq : (∑' n : ℕ, g_rhs (n + N)) =
            (∑' n : ℕ, g_rhs n) - ∑ n ∈ Finset.range N, g_rhs n := by
          linarith [hsrhs.sum_add_tsum_nat_add N]
        rw [jacksonIntegral_def]
        calc (1 - q) * (x * q ^ N) * (∑' n : ℕ, q ^ n * (qDeriv q f (x * q ^ N * q ^ n) *
              kernelNeg p q α x (x * q ^ N * q ^ n * q)))
            = (1 - q) * x * (q ^ N * (∑' n : ℕ, q ^ n * (qDeriv q f (x * q ^ N * q ^ n) *
              kernelNeg p q α x (x * q ^ N * q ^ n * q)))) := by ring
          _ = (1 - q) * x * ((∑' n : ℕ, g_rhs n) - ∑ n ∈ Finset.range N, g_rhs n) := by
              rw [htsum_eq, htail_eq]
      simp_rw [hrew]
      have hsub0 : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, g_rhs n) - ∑ n ∈ Finset.range N, g_rhs n)
          atTop (nhds 0) := by
        have ht : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g_rhs n)
            atTop (nhds (∑' n : ℕ, g_rhs n)) := hsrhs.hasSum.tendsto_sum_nat
        simpa using (tendsto_const_nhds (x := ∑' n : ℕ, g_rhs n)).sub ht
      simpa using tendsto_const_nhds.mul hsub0
    simp_rw [jacksonIntegralOn_def, jacksonIntegral_zero_right, sub_zero]
    have hsub_int : Tendsto (fun N : ℕ ↦
        jacksonIntegral q (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q)) x -
          jacksonIntegral q (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q)) (x * q ^ N))
        atTop (nhds (jacksonIntegral q
          (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q)) x)) := by
      simpa using (tendsto_const_nhds (x := jacksonIntegral q
        (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q)) x)).sub htail_rhs
    exact tendsto_const_nhds.mul hsub_int
  have heq_seq : (fun N : ℕ ↦ caputoPQDeriv (x * q ^ N) p q α f x) =
      fun N : ℕ ↦ ((qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
        jacksonIntegralOn q (fun w ↦ qDeriv q f w * kernelNeg p q α x (w * q))
          (x * q ^ N) x := by
    ext N
    have hsx_N : Summable fun n : ℕ ↦
        q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f (x * q ^ N)) *
          kernelNeg p q α x (x * q ^ n * q)) := by
      have hfn : (fun n : ℕ ↦ q ^ n * ((x * q ^ n) ^ (p - 1) *
            (f (x * q ^ n) - f (x * q ^ N)) * kernelNeg p q α x (x * q ^ n * q))) =
          fun n : ℕ ↦ q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f 0) *
            kernelNeg p q α x (x * q ^ n * q)) +
            (f 0 - f (x * q ^ N)) * (q ^ n * ((x * q ^ n) ^ (p - 1) *
              kernelNeg p q α x (x * q ^ n * q))) := by ext n; ring
      rw [hfn]; exact hsx.add ((hkernel_summ x hx).mul_left (f 0 - f (x * q ^ N)))
    have hsqx_N : Summable fun n : ℕ ↦
        q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f (x * q ^ N)) *
          kernelNeg p q α (q * x) (q * x * q ^ n * q)) := by
      have hfn : (fun n : ℕ ↦ q ^ n * ((q * x * q ^ n) ^ (p - 1) *
            (f (q * x * q ^ n) - f (x * q ^ N)) *
            kernelNeg p q α (q * x) (q * x * q ^ n * q))) =
          fun n : ℕ ↦ q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f 0) *
            kernelNeg p q α (q * x) (q * x * q ^ n * q)) +
            (f 0 - f (x * q ^ N)) * (q ^ n * ((q * x * q ^ n) ^ (p - 1) *
              kernelNeg p q α (q * x) (q * x * q ^ n * q))) := by ext n; ring
      rw [hfn]; exact hsqx.add ((hkernel_summ (q * x) hqx_pos).mul_left (f 0 - f (x * q ^ N)))
    simp only [kernelNeg] at hsx_N hsqx_N hsrhs ⊢
    exact caputoPQDeriv_geom_eq_jacksonIntegralOn hq0 hq1 hp hα0 hα1 hx N f hsx_N hsqx_N hsrhs
  rw [heq_seq] at hlhs_tend
  exact tendsto_nhds_unique hlhs_tend hrhs_tend

/-- Unified Proposition 2 (Eq. (13), repaired kernel) for $a = 0$ or $a = x q^N$
($N \in \mathbb{N}$):
$({}^c D_{a^+, p, q}^\alpha f)(x) =
\frac{([p]_q)^\alpha}{\Gamma_{q^p}(1 - \alpha)}
\int_a^x [D_q f(w)] (x^p - (wq)^p)_{q^p}^{(-\alpha)}\,d_q w$. -/
theorem caputoPQDeriv_eq_jacksonIntegralOn {p q α a x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x)
    (ha : a = 0 ∨ ∃ N : ℕ, a = x * q ^ N) {f : ℝ → ℝ}
    (hf0 : a = 0 → ContinuousAt f 0)
    (hsx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f a) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f a) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hsrhs : Summable fun n : ℕ ↦
      q ^ n * (qDeriv q f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (-α))) :
    caputoPQDeriv a p q α f x =
      ((qNumberReal q p) ^ α / qGammaReal (q ^ p) (1 - α)) *
        jacksonIntegralOn q (fun w ↦ qDeriv q f w * pqSubPow p q x (w * q) (-α)) a x := by
  rcases ha with rfl | ⟨N, rfl⟩
  · exact caputoPQDeriv_zero_eq_jacksonIntegralOn hq0 hq1 hp hα0 hα1 hx (hf0 rfl) hsx hsqx hsrhs
  · exact caputoPQDeriv_geom_eq_jacksonIntegralOn hq0 hq1 hp hα0 hα1 hx N f hsx hsqx hsrhs

private lemma jacksonIntegralOn_pqDiffOp_eq {p q α a x : ℝ} (hq0 : 0 < q)
    (ha0 : 0 ≤ a) (hx : 0 < x) (f : ℝ → ℝ) :
    jacksonIntegralOn q (fun w ↦ w ^ (p - 1) * pqDiffOp p q f w *
      pqSubPow p q x (w * q) ((1 - α) - 1)) a x =
    jacksonIntegralOn q (fun w ↦ qDeriv q f w * pqSubPow p q x (w * q) (-α)) a x := by
  have hpoint : ∀ y : ℝ, 0 ≤ y →
      jacksonIntegral q (fun w ↦ w ^ (p - 1) * pqDiffOp p q f w *
        pqSubPow p q x (w * q) ((1 - α) - 1)) y =
      jacksonIntegral q (fun w ↦ qDeriv q f w * pqSubPow p q x (w * q) (-α)) y := by
    intro y hy
    rcases hy.eq_or_lt with rfl | hypos
    · simp
    · simp only [jacksonIntegral_def]; congr 1; refine tsum_congr fun n ↦ ?_
      have hyn_pos : 0 < y * q ^ n := mul_pos hypos (pow_pos hq0 n)
      have hpow1 : (y * q ^ n) ^ (p - 1) * (y * q ^ n) ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hyn_pos, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
      have hexp : (1 - α) - 1 = -α := by ring
      rw [pqDiffOp_def, hexp]
      calc q ^ n * ((y * q ^ n) ^ (p - 1) * ((y * q ^ n) ^ (1 - p) * qDeriv q f (y * q ^ n)) *
            pqSubPow p q x (y * q ^ n * q) (-α))
          = q ^ n * (((y * q ^ n) ^ (p - 1) * (y * q ^ n) ^ (1 - p)) *
              qDeriv q f (y * q ^ n) * pqSubPow p q x (y * q ^ n * q) (-α)) := by ring
        _ = q ^ n * (qDeriv q f (y * q ^ n) * pqSubPow p q x (y * q ^ n * q) (-α)) := by
            rw [hpow1, one_mul]
  rw [jacksonIntegralOn_def, jacksonIntegralOn_def, hpoint x hx.le, hpoint a ha0]

/-- Corollary 3 (Eqs. (14)–(15), repaired) on a $q$-geometric grid $a = x q^N$:
$({}^c D_{(x q^N)^+, p, q}^\alpha f)(x) =
(J_{(x q^N)^+, p, q}^{1 - \alpha} (w^{1-p} D_q f))(x)$. -/
theorem caputoPQDeriv_geom_eq_pqFracInt_pqDiffOp {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (N : ℕ) (f : ℝ → ℝ)
    (hsx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f (x * q ^ N)) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f (x * q ^ N)) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hsrhs : Summable fun n : ℕ ↦
      q ^ n * (qDeriv q f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (-α))) :
    caputoPQDeriv (x * q ^ N) p q α f x =
      pqFracInt (x * q ^ N) p q (1 - α) (fun w ↦ pqDiffOp p q f w) x := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  rw [caputoPQDeriv_geom_eq_jacksonIntegralOn hq0 hq1 hp hα0 hα1 hx N f hsx hsqx hsrhs,
    pqFracInt_of_ne_zero (x * q ^ N) p q h1α, sub_sub_cancel,
    jacksonIntegralOn_pqDiffOp_eq hq0 (mul_nonneg hx.le (pow_nonneg hq0.le N)) hx f]

/-- Corollary 3 (Eqs. (14)–(15), repaired) at lower limit $a = 0$:
$({}^c D_{0^+, p, q}^\alpha f)(x) =
(J_{0^+, p, q}^{1 - \alpha} (w^{1-p} D_q f))(x)$. -/
theorem caputoPQDeriv_zero_eq_pqFracInt_pqDiffOp {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) {f : ℝ → ℝ}
    (hf0 : ContinuousAt f 0)
    (hsx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f 0) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f 0) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hsrhs : Summable fun n : ℕ ↦
      q ^ n * (qDeriv q f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (-α))) :
    caputoPQDeriv 0 p q α f x =
      pqFracInt 0 p q (1 - α) (fun w ↦ pqDiffOp p q f w) x := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  rw [caputoPQDeriv_zero_eq_jacksonIntegralOn hq0 hq1 hp hα0 hα1 hx hf0 hsx hsqx hsrhs,
    pqFracInt_of_ne_zero 0 p q h1α, sub_sub_cancel,
    jacksonIntegralOn_pqDiffOp_eq hq0 le_rfl hx f]

/-- Unified Corollary 3 (Eqs. (14)–(15), repaired) for $a = 0$ or $a = x q^N$ ($N \in \mathbb{N}$):
$({}^c D_{a^+, p, q}^\alpha f)(x) =
(J_{a^+, p, q}^{1 - \alpha} (w^{1-p} D_q f))(x)$. -/
theorem caputoPQDeriv_eq_pqFracInt_pqDiffOp {p q α a x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x)
    (ha : a = 0 ∨ ∃ N : ℕ, a = x * q ^ N) {f : ℝ → ℝ}
    (hf0 : a = 0 → ContinuousAt f 0)
    (hsx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f a) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f a) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hsrhs : Summable fun n : ℕ ↦
      q ^ n * (qDeriv q f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (-α))) :
    caputoPQDeriv a p q α f x =
      pqFracInt a p q (1 - α) (fun w ↦ pqDiffOp p q f w) x := by
  rcases ha with rfl | ⟨N, rfl⟩
  · exact caputoPQDeriv_zero_eq_pqFracInt_pqDiffOp hq0 hq1 hp hα0 hα1 hx (hf0 rfl) hsx hsqx hsrhs
  · exact caputoPQDeriv_geom_eq_pqFracInt_pqDiffOp hq0 hq1 hp hα0 hα1 hx N f hsx hsqx hsrhs

/-- Power-substitution conjugacy at $a = 0$ (Riemann--Liouville form):
$({}^c D_{0^+, p, q}^\alpha f)(x) =
([p]_q)^\alpha D_{q^p}\big(I_{q^p}^{1-\alpha}(s \mapsto f(s^{1/p}) - f(0))\big)(x^p)$
for $0 < q < 1$, $0 < p$, $0 < \alpha < 1$, and $0 < x$. -/
theorem caputoPQDeriv_zero_eq_qDeriv_qFracInt {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (f : ℝ → ℝ) :
    caputoPQDeriv 0 p q α f x =
      (qNumberReal q p) ^ α *
        qDeriv (q ^ p) (qFracInt (q ^ p) (1 - α) (fun s ↦ f (s ^ (1 / p)) - f 0)) (x ^ p) := by
  have hu0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hqpxp : 0 < q ^ p * x ^ p := mul_pos hu0 hxp
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hpoint : ∀ s : ℝ, 0 < s →
      pqFracInt 0 p q (1 - α) (fun w ↦ f w - f 0) (s ^ (1 / p)) =
      (qNumberReal q p) ^ (-(1 - α)) *
        qFracInt (q ^ p) (1 - α) (fun u ↦ f (u ^ (1 / p)) - f 0) s := by
    intro s hs
    have hs_inv : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hs (1 / p)
    have hsp_cancel : (s ^ (1 / p)) ^ p = s := by
      rw [← Real.rpow_mul hs.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [pqFracInt_zero_eq_qFracInt hq0 hq1 hp h1α _ hs_inv, hsp_cancel]
  rw [caputoPQDeriv_def, pqRLDeriv_of_lt_one 0 p q hα0 hα1, ← pqDiffOp_def,
    pqDiffOp_eq_qDeriv_rpow hq0 hq1 hp _ hx,
    qDeriv_of_ne_zero hxp.ne', qDeriv_of_ne_zero hxp.ne',
    hpoint (x ^ p) hxp, hpoint (q ^ p * x ^ p) hqpxp]
  have hp_merge : qNumberReal q p * (qNumberReal q p) ^ (-(1 - α)) = (qNumberReal q p) ^ α := by
    rw [mul_comm, ← Real.rpow_add_one hpq_pos.ne']; congr 1; ring
  rw [← mul_sub, mul_div_assoc, ← mul_assoc, hp_merge]

/-- Power-substitution conjugacy at $a = 0$ to `QCalculus.caputoQDeriv`:
$({}^c D_{0^+, p, q}^\alpha f)(x) =
([p]_q)^\alpha ({}^C D_{q^p}^\alpha (s \mapsto f(s^{1/p})))(x^p)$
for $0 < q < 1$, $0 < p$, $0 < \alpha < 1$, and $0 < x$. -/
theorem caputoPQDeriv_zero_eq_caputoQDeriv {p q α x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) {f : ℝ → ℝ}
    (hf0 : ContinuousAt f 0)
    (hsx : Summable fun n : ℕ ↦
      q ^ n * ((x * q ^ n) ^ (p - 1) * (f (x * q ^ n) - f 0) *
        pqSubPow p q x (x * q ^ n * q) (-α)))
    (hsqx : Summable fun n : ℕ ↦
      q ^ n * ((q * x * q ^ n) ^ (p - 1) * (f (q * x * q ^ n) - f 0) *
        pqSubPow p q (q * x) (q * x * q ^ n * q) (-α)))
    (hsrhs : Summable fun n : ℕ ↦
      q ^ n * (qDeriv q f (x * q ^ n) * pqSubPow p q x (x * q ^ n * q) (-α))) :
    caputoPQDeriv 0 p q α f x =
      (qNumberReal q p) ^ α * caputoQDeriv (q ^ p) α (fun s ↦ f (s ^ (1 / p))) (x ^ p) := by
  have hu0 : 0 < q ^ p := Real.rpow_pos_of_pos hq0 p
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hpq_pos : 0 < qNumberReal q p := qNumberReal_pos hq0 hq1 hp
  have hqfrac_eq :
      qFracInt (q ^ p) (1 - α) (fun s ↦ pqDiffOp p q f (s ^ (1 / p))) (x ^ p) =
      qFracInt (q ^ p) (1 - α)
        (fun s ↦ qNumberReal q p * qDeriv (q ^ p) (fun u ↦ f (u ^ (1 / p))) s) (x ^ p) := by
    rw [qFracInt_of_pos h1α.ne' _ hxp, qFracInt_of_pos h1α.ne' _ hxp,
      jacksonIntegral_def, jacksonIntegral_def]
    congr 2; refine tsum_congr fun n ↦ ?_
    have hsn_pos : 0 < x ^ p * (q ^ p) ^ n := mul_pos hxp (pow_pos hu0 n)
    have hsn_inv : 0 < (x ^ p * (q ^ p) ^ n) ^ (1 / p) := Real.rpow_pos_of_pos hsn_pos (1 / p)
    have hsp_cancel : ((x ^ p * (q ^ p) ^ n) ^ (1 / p)) ^ p = x ^ p * (q ^ p) ^ n := by
      rw [← Real.rpow_mul hsn_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [pqDiffOp_eq_qDeriv_rpow hq0 hq1 hp f hsn_inv, hsp_cancel]
  have hp_merge : (qNumberReal q p) ^ (-(1 - α)) * qNumberReal q p = (qNumberReal q p) ^ α := by
    rw [← Real.rpow_add_one hpq_pos.ne']; congr 1; ring
  rw [caputoPQDeriv_zero_eq_pqFracInt_pqDiffOp hq0 hq1 hp hα0 hα1 hx hf0 hsx hsqx hsrhs,
    pqFracInt_zero_eq_qFracInt hq0 hq1 hp h1α _ hx, hqfrac_eq,
    qFracInt_const_mul, caputoQDeriv_of_lt_one (q ^ p) hα0 hα1 _ (x ^ p),
    ← mul_assoc, hp_merge]

end CaputoSimplification

end Papers.arxiv_1905_11115
