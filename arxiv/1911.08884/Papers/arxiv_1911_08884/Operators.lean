module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saleh S. Redhwan, Sadikali L. Shaikh,
   Mohammed S. Abdo, "Theory of Nonlinear Caputo-Katugampola Fractional Differential Equations",
   arXiv:1911.08884 (v1), https://arxiv.org/abs/1911.08884. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCompact
public import PaperLib.Analysis.FractionalCalculus.PsiCaputo
public import PaperLib.Analysis.FractionalCalculus.RiemannLiouvilleL2
public import PaperLib.Analysis.SpecialFunctions.Katugampola
public import Mathlib.Topology.UrysohnsLemma

/-!
# Preliminaries: Katugampola and Caputo–Katugampola Fractional Operators

Formalizes the function spaces, Definitions 2.1–2.3, and Lemma 2.6 from Section 2
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:183-389`) of Redhwan, Shaikh, and Abdo
(`arXiv:1911.08884v1`):

- Weighted Lebesgue function spaces $X_c^p(a, b)$ (`MemKatugampolaLp`, `katugampolaLpNorm`,
  `MemKatugampolaLpInfty`, `katugampolaLpInftyNorm`) on $J = [a, b]$.
- **Definition 2.1 (`\label{de1}`, Eq. `\label{a1}`)**: Left-sided Katugampola fractional integral
  $I_{a^+}^{\alpha; \rho} h(t)$, bridged to `MeasureTheory.katugampolaIntegral` and
  `MeasureTheory.psiRiemannLiouvilleIntegral`.
- **Definition 2.2 (Eq. `\label{e2}`)**: Left-sided Katugampola fractional derivative
  $D_{a^+}^{\alpha; \rho} h(t) =
  \left(t^{1-\rho}\frac{d}{dt}\right)^n I_{a^+}^{n-\alpha; \rho} h(t)$.
- **Definition 2.3 (Eq. `\label{e3}`)**: Left-sided Caputo–Katugampola (CK) fractional derivative
  ${}^C D_{a^+}^{\alpha; \rho} h(t)$ via right-sided endpoint Taylor-remainder subtraction,
  together with its $0 < \alpha < 1$ form, general-order $C^n$ equivalence with
  `MeasureTheory.psiCaputoDeriv`, and integer-order cases.
- **Lemma 2.6**: Power rules for $I_{a^+}^{\alpha; \rho}$ and
  ${}^C D_{a^+}^{\alpha; \rho}$ on $\left(\frac{t^\rho - a^\rho}{\rho}\right)^{\delta - 1}$,
  vanishing of ${}^C D_{a^+}^{\alpha; \rho}$ on $\left(\frac{t^\rho - a^\rho}{\rho}\right)^k$ for
  $k < \lceil \alpha \rceil$ and on constants, and counterexamples documenting the repaired
  boundary hypotheses under `## Formalization Notes` in `Papers/arxiv_1911_08884/README.md`.
-/

public section

namespace Papers.arxiv_1911_08884

open Filter Function MeasureTheory Metric PaperLib.MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Katugampola Scale Function $\psi_{\rho, a}(t) = \frac{t^\rho - a^\rho}{\rho}$ -/

/-- The anchored Katugampola scale function
$\psi_{\rho, a}(t) = \frac{t^\rho - a^\rho}{\rho}$ on $[a, b]$. -/
noncomputable def katugampolaScale (ρ a t : ℝ) : ℝ :=
  (t ^ ρ - a ^ ρ) / ρ

/-- Unfolding lemma for `katugampolaScale`. -/
lemma katugampolaScale_def (ρ a t : ℝ) :
    katugampolaScale ρ a t = (t ^ ρ - a ^ ρ) / ρ := by
  rfl

/-- Pointwise evaluation of `katugampolaScale`. -/
@[simp]
theorem katugampolaScale_apply (ρ a t : ℝ) :
    katugampolaScale ρ a t = (t ^ ρ - a ^ ρ) / ρ := by
  rfl

/-- At the lower endpoint $t = a$, $\psi_{\rho, a}(a) = 0$. -/
theorem katugampolaScale_self (ρ a : ℝ) :
    katugampolaScale ρ a a = 0 := by
  simp

/-- Differences of `katugampolaScale` cancel the basepoint $a^\rho / \rho$. -/
theorem katugampolaScale_sub_katugampolaScale (ρ a t s : ℝ) :
    katugampolaScale ρ a t - katugampolaScale ρ a s = (t ^ ρ - s ^ ρ) / ρ := by
  simp only [katugampolaScale_def]
  ring

/-- Derivative of `katugampolaScale ρ a` at $t > 0$ when $\rho \ne 0$. -/
theorem hasDerivAt_katugampolaScale {ρ a t : ℝ} (hρ : ρ ≠ 0) (ht : 0 < t) :
    HasDerivAt (katugampolaScale ρ a) (t ^ (ρ - 1)) t := by
  unfold katugampolaScale
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ ρ - a ^ ρ) (ρ * t ^ (ρ - 1)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).sub_const (a ^ ρ)
  convert h1.div_const ρ using 1
  exact (mul_div_cancel_left₀ (t ^ (ρ - 1)) hρ).symm

/-- Pointwise derivative `deriv (katugampolaScale ρ a) t = t ^ (ρ - 1)` for
$t > 0$, $\rho \ne 0$. -/
theorem deriv_katugampolaScale {ρ a t : ℝ} (hρ : ρ ≠ 0) (ht : 0 < t) :
    deriv (katugampolaScale ρ a) t = t ^ (ρ - 1) :=
  (hasDerivAt_katugampolaScale hρ ht).deriv

/-- Smoothness of `katugampolaScale ρ a` on $[a, b]$ when $0 < a$. -/
theorem contDiffOn_katugampolaScale {ρ a b : ℝ} (ha : 0 < a) (n : ℕ∞ω) :
    ContDiffOn ℝ n (katugampolaScale ρ a) (Icc a b) := by
  unfold katugampolaScale
  refine ((contDiffOn_id.rpow_const_of_ne ?_).sub contDiffOn_const).div_const ρ
  intro t ht
  exact (lt_of_lt_of_le ha ht.1).ne'

/-- Within-interval derivative of `katugampolaScale ρ a` on $[a, b]$ for
$0 < a < b$, $\rho \ne 0$. -/
theorem derivWithin_katugampolaScale_Icc {ρ a b t : ℝ} (hρ : ρ ≠ 0) (ha : 0 < a) (hab : a < b)
    (ht : t ∈ Icc a b) :
    derivWithin (katugampolaScale ρ a) (Icc a b) t = t ^ (ρ - 1) :=
  (hasDerivAt_katugampolaScale hρ (lt_of_lt_of_le ha ht.1)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab t ht)

/-- For $\rho > 0$ and $0 < a < b$, `katugampolaScale ρ a` satisfies `IsIncreasingC1On a b`. -/
theorem isIncreasingC1On_katugampolaScale {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) :
    IsIncreasingC1On a b (katugampolaScale ρ a) := by
  refine ⟨contDiffOn_katugampolaScale ha 1, fun t ht ↦ ?_⟩
  rw [derivWithin_katugampolaScale_Icc hρ.ne' ha hab ht]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le ha ht.1) (ρ - 1)

/-- For $\rho > 0$ and $0 < a < b$, `katugampolaScale ρ a` satisfies `IsPsiScale`. -/
theorem isPsiScale_katugampolaScale {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) :
    IsPsiScale (katugampolaScale ρ a) a b := by
  refine IsPsiScale.of_hasDerivAt hab
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_of_lt_of_le ha ht.1)).differentiableAt) ?_
    (fun t ht ↦ ?_)
  · refine (ContinuousOn.rpow_const continuousOn_id ?_).congr fun t ht ↦
      deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha ht.1)
    intro t ht
    exact Or.inl (lt_of_lt_of_le ha ht.1).ne'
  · rw [deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha ht.1)]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le ha ht.1) (ρ - 1)

/-! ### 2. Weighted Function Space $X_c^p(a, b)$ -/

/-- The weighted $X_c^p(a, b)$ norm
$\|h\|_{X_c^p} = \left(\int_a^b |t^c h(t)|^p \frac{dt}{t}\right)^{1/p}$ for $1 \le p < \infty$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:231-239`). -/
noncomputable def katugampolaLpNorm (c p a b : ℝ) (h : ℝ → ℝ) : ℝ :=
  (∫ t in Ioo a b, |t ^ c * h t| ^ p / t) ^ (1 / p)

/-- Unfolding lemma for `katugampolaLpNorm`. -/
lemma katugampolaLpNorm_def (c p a b : ℝ) (h : ℝ → ℝ) :
    katugampolaLpNorm c p a b h = (∫ t in Ioo a b, |t ^ c * h t| ^ p / t) ^ (1 / p) := by
  rfl

/-- Membership in the function space $X_c^p(a, b)$ for $1 \le p < \infty$: $h$ is a.e. strongly
measurable on $(a, b)$ and $t \mapsto |t^c h(t)|^p / t$ is integrable on $(a, b)$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:231-239`). -/
def MemKatugampolaLp (c p a b : ℝ) (h : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable h (volume.restrict (Ioo a b)) ∧
    IntegrableOn (fun t ↦ |t ^ c * h t| ^ p / t) (Ioo a b)

/-- Simp characterization of `MemKatugampolaLp`. -/
@[simp]
theorem memKatugampolaLp_iff {c p a b : ℝ} {h : ℝ → ℝ} :
    MemKatugampolaLp c p a b h ↔
      AEStronglyMeasurable h (volume.restrict (Ioo a b)) ∧
        IntegrableOn (fun t ↦ |t ^ c * h t| ^ p / t) (Ioo a b) :=
  Iff.rfl

/-- The weighted $X_c^\infty(a, b)$ norm
$\|h\|_{X_c^\infty} = \mathrm{ess\,sup}_{a \le t \le b} |t^c h(t)|$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:240-244`). -/
noncomputable def katugampolaLpInftyNorm (c a b : ℝ) (h : ℝ → ℝ) : ℝ :=
  (eLpNormEssSup (fun t ↦ t ^ c * h t) (volume.restrict (Ioo a b))).toReal

/-- Unfolding lemma for `katugampolaLpInftyNorm`. -/
lemma katugampolaLpInftyNorm_def (c a b : ℝ) (h : ℝ → ℝ) :
    katugampolaLpInftyNorm c a b h =
      (eLpNormEssSup (fun t ↦ t ^ c * h t) (volume.restrict (Ioo a b))).toReal := by
  rfl

/-- Membership in the function space $X_c^\infty(a, b)$ (`p = ∞`). -/
def MemKatugampolaLpInfty (c a b : ℝ) (h : ℝ → ℝ) : Prop :=
  MemLp (fun t ↦ t ^ c * h t) ⊤ (volume.restrict (Ioo a b))

/-- Simp characterization of `MemKatugampolaLpInfty`. -/
@[simp]
theorem memKatugampolaLpInfty_iff {c a b : ℝ} {h : ℝ → ℝ} :
    MemKatugampolaLpInfty c a b h ↔
      MemLp (fun t ↦ t ^ c * h t) ⊤ (volume.restrict (Ioo a b)) :=
  Iff.rfl

/-- Nonnegativity of `katugampolaLpNorm` when $0 \le a$. -/
theorem katugampolaLpNorm_nonneg {c p a b : ℝ} (ha : 0 ≤ a) (h : ℝ → ℝ) :
    0 ≤ katugampolaLpNorm c p a b h := by
  rw [katugampolaLpNorm_def]
  refine Real.rpow_nonneg ?_ _
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
  exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht0.le

/-! ### 3. Definitions 2.1, 2.2, and 2.3: Katugampola and Caputo–Katugampola Operators -/

/-- **Definition 2.1 (`\label{de1}`, Eq. `\label{a1}`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:249-264`)**:
Left-sided Katugampola fractional integral of order $\alpha > 0$ and type $\rho > 0$:
$$I_{a^+}^{\alpha; \rho} h(t) = \frac{1}{\Gamma(\alpha)} \int_a^t s^{\rho - 1}
\left(\frac{t^\rho - s^\rho}{\rho}\right)^{\alpha - 1} h(s)\,ds.$$ -/
noncomputable def katugampolaFracIntegral (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, s ^ (ρ - 1) * ((t ^ ρ - s ^ ρ) / ρ) ^ (α - 1) * h s

/-- Unfolding lemma for `katugampolaFracIntegral`. -/
lemma katugampolaFracIntegral_def (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    katugampolaFracIntegral α ρ a h t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, s ^ (ρ - 1) * ((t ^ ρ - s ^ ρ) / ρ) ^ (α - 1) * h s := by
  rfl

/-- Bridge from `katugampolaFracIntegral` to `MeasureTheory.psiRiemannLiouvilleIntegral` with scale
`katugampolaScale ρ a` when $\rho > 0$ and $0 < a$. -/
theorem katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral {α ρ a t : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (h : ℝ → ℝ) :
    katugampolaFracIntegral α ρ a h t =
      psiRiemannLiouvilleIntegral (katugampolaScale ρ a) α a h t := by
  rw [katugampolaFracIntegral_def, psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_trans ha hs.1
  rw [deriv_katugampolaScale hρ.ne' hs_pos, katugampolaScale_sub_katugampolaScale, smul_eq_mul]
  ring

/-- Bridge from `katugampolaFracIntegral` to `MeasureTheory.katugampolaIntegral (ρ - 1) α a`
when $\rho > 0$ and $0 \le a$. -/
theorem katugampolaFracIntegral_eq_katugampolaIntegral {α ρ a t : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (h : ℝ → ℝ) :
    katugampolaFracIntegral α ρ a h t = katugampolaIntegral (ρ - 1) α a h t := by
  rcases le_or_gt t a with hta | hat
  · rw [katugampolaFracIntegral_def, katugampolaIntegral_of_le hta, Ioo_eq_empty_of_le hta,
      setIntegral_empty, mul_zero]
  · rw [katugampolaFracIntegral_def, katugampolaIntegral_def, smul_eq_mul]
    have hρ1 : ρ - 1 + 1 = ρ := sub_add_cancel ρ 1
    have hpull :
        (ρ ^ (1 - α) / Real.Gamma α) *
            ∫ s in Ioo a t, ((t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1)) • h s =
          (Real.Gamma α)⁻¹ *
            ∫ s in Ioo a t, ρ ^ (1 - α) * (((t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1)) * h s) := by
      rw [div_eq_mul_inv, mul_comm (ρ ^ (1 - α)) (Real.Gamma α)⁻¹, mul_assoc,
        ← integral_const_mul]
      rfl
    rw [hρ1, hpull]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_trans ha hs.1.le
    have hsub : 0 ≤ t ^ ρ - s ^ ρ := sub_nonneg.mpr (Real.rpow_le_rpow hs0 hs.2.le hρ.le)
    rw [Real.div_rpow hsub hρ.le, div_eq_mul_inv, ← Real.rpow_neg hρ.le,
      show -(α - 1) = 1 - α by ring]
    ring

/-- Equivalent $\rho^{1-\alpha}$ prefactor representation of `katugampolaFracIntegral` used in
Equations (3.4) and (3.6) (`Theory_of_Nonlinear_Caputo-Katugampola.tex:532-535,574-578`). -/
theorem katugampolaFracIntegral_eq_rho_rpow_mul_integral {α ρ a t : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (h : ℝ → ℝ) :
    katugampolaFracIntegral α ρ a h t =
      (ρ ^ (1 - α) / Real.Gamma α) *
        ∫ s in Ioo a t, s ^ (ρ - 1) * (t ^ ρ - s ^ ρ) ^ (α - 1) * h s := by
  rw [katugampolaFracIntegral_eq_katugampolaIntegral hρ ha, katugampolaIntegral_def,
    sub_add_cancel, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_eq_mul, mul_comm ((t ^ ρ - s ^ ρ) ^ (α - 1)) (s ^ (ρ - 1))]

/-- Whenever $t \le a$, the Katugampola fractional integral vanishes. -/
theorem katugampolaFracIntegral_of_le {α ρ a t : ℝ} (h : t ≤ a) (f : ℝ → ℝ) :
    katugampolaFracIntegral α ρ a f t = 0 := by
  rw [katugampolaFracIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty, mul_zero]

/-- At the lower endpoint $t = a$, the Katugampola fractional integral vanishes. -/
@[simp]
theorem katugampolaFracIntegral_same (α ρ a : ℝ) (f : ℝ → ℝ) :
    katugampolaFracIntegral α ρ a f a = 0 :=
  katugampolaFracIntegral_of_le le_rfl f

/-- The differential operator $\gamma = t^{1-\rho} \frac{d}{dt}$ from Definition 2.2
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:281,309`). -/
noncomputable def katugampolaGammaDeriv (ρ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (1 - ρ) * deriv h t

/-- Unfolding lemma for `katugampolaGammaDeriv`. -/
lemma katugampolaGammaDeriv_def (ρ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    katugampolaGammaDeriv ρ h t = t ^ (1 - ρ) * deriv h t := by
  rfl

/-- Pointwise evaluation of `katugampolaGammaDeriv`. -/
@[simp]
theorem katugampolaGammaDeriv_apply (ρ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    katugampolaGammaDeriv ρ h t = t ^ (1 - ρ) * deriv h t := by
  rfl

/-- Iterated differential operator $h_\rho^{(k)}(t) = \left(t^{1-\rho} \frac{d}{dt}\right)^k h(t)$
from Definition 2.3 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:309`). -/
noncomputable def katugampolaIteratedDeriv (k : ℕ) (ρ : ℝ) (h : ℝ → ℝ) : ℝ → ℝ :=
  (katugampolaGammaDeriv ρ)^[k] h

/-- Unfolding lemma for `katugampolaIteratedDeriv`. -/
lemma katugampolaIteratedDeriv_def (k : ℕ) (ρ : ℝ) (h : ℝ → ℝ) :
    katugampolaIteratedDeriv k ρ h = (katugampolaGammaDeriv ρ)^[k] h := by
  rfl

/-- Order-$0$ iterated $\gamma$-derivative is the identity. -/
@[simp]
theorem katugampolaIteratedDeriv_zero (ρ : ℝ) (h : ℝ → ℝ) :
    katugampolaIteratedDeriv 0 ρ h = h := by
  rfl

/-- Order-$1$ iterated $\gamma$-derivative is `katugampolaGammaDeriv ρ`. -/
theorem katugampolaIteratedDeriv_one (ρ : ℝ) (h : ℝ → ℝ) :
    katugampolaIteratedDeriv 1 ρ h = katugampolaGammaDeriv ρ h := by
  rfl

/-- Step recursion for `katugampolaIteratedDeriv`. -/
@[simp]
theorem katugampolaIteratedDeriv_succ (k : ℕ) (ρ : ℝ) (h : ℝ → ℝ) :
    katugampolaIteratedDeriv (k + 1) ρ h =
      katugampolaGammaDeriv ρ (katugampolaIteratedDeriv k ρ h) :=
  Function.iterate_succ_apply' (katugampolaGammaDeriv ρ) k h

/-- Within-set differential operator $\gamma_s h(t) = t^{1-\rho} \mathrm{derivWithin}\,h\,s\,t$,
used at the left endpoint $a$ with $s = [a, \infty)$ so that Definition 2.3 depends only on the
values of $h$ on $[a, \infty)$ and agrees with right-sided derivatives for $h \in C^n([a, b])$. -/
noncomputable def katugampolaGammaDerivWithin (s : Set ℝ) (ρ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (1 - ρ) * derivWithin h s t

/-- Unfolding lemma for `katugampolaGammaDerivWithin`. -/
lemma katugampolaGammaDerivWithin_def (s : Set ℝ) (ρ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    katugampolaGammaDerivWithin s ρ h t = t ^ (1 - ρ) * derivWithin h s t := by
  rfl

/-- Iterated within-set differential operator $\gamma_s^k h$. -/
noncomputable def katugampolaIteratedDerivWithin (k : ℕ) (s : Set ℝ) (ρ : ℝ) (h : ℝ → ℝ) :
    ℝ → ℝ :=
  (katugampolaGammaDerivWithin s ρ)^[k] h

/-- Unfolding lemma for `katugampolaIteratedDerivWithin`. -/
lemma katugampolaIteratedDerivWithin_def (k : ℕ) (s : Set ℝ) (ρ : ℝ) (h : ℝ → ℝ) :
    katugampolaIteratedDerivWithin k s ρ h = (katugampolaGammaDerivWithin s ρ)^[k] h := by
  rfl

/-- Order-$0$ iterated within-set $\gamma$-derivative is the identity. -/
@[simp]
theorem katugampolaIteratedDerivWithin_zero (s : Set ℝ) (ρ : ℝ) (h : ℝ → ℝ) :
    katugampolaIteratedDerivWithin 0 s ρ h = h := by
  rfl

/-- Step recursion for `katugampolaIteratedDerivWithin`. -/
@[simp]
theorem katugampolaIteratedDerivWithin_succ (k : ℕ) (s : Set ℝ) (ρ : ℝ) (h : ℝ → ℝ) :
    katugampolaIteratedDerivWithin (k + 1) s ρ h =
      katugampolaGammaDerivWithin s ρ (katugampolaIteratedDerivWithin k s ρ h) :=
  Function.iterate_succ_apply' (katugampolaGammaDerivWithin s ρ) k h

/-- On $[a, b)$ with $0 < a < b$ and $\rho > 0$, `katugampolaIteratedDerivWithin k (Ici a) ρ h`
coincides with `MeasureTheory.iteratedPsiDerivWithin k (Icc a b) (katugampolaScale ρ a) h`. -/
theorem eqOn_katugampolaIteratedDerivWithin_Ici_iteratedPsiDerivWithin_Icc {ρ a b : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) (k : ℕ) (h : ℝ → ℝ) :
    EqOn (katugampolaIteratedDerivWithin k (Ici a) ρ h)
      (iteratedPsiDerivWithin k (Icc a b) (katugampolaScale ρ a) h) (Ico a b) := by
  induction k with
  | zero => exact eqOn_refl h (Ico a b)
  | succ k ih =>
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have ht_cc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hset_eq : (Ici a : Set ℝ) =ᶠ[𝓝 t] Icc a b := by
      filter_upwards [Iio_mem_nhds ht.2] with x hx
      exact ⟨fun h ↦ ⟨h, hx.le⟩, fun h ↦ h.1⟩
    have hco_mem : Ico a b ∈ 𝓝[Ici a] t := by
      rw [← Set.Ici_inter_Iio (a := a) (b := b)]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))
    have hderiv_eq : derivWithin (katugampolaIteratedDerivWithin k (Ici a) ρ h) (Ici a) t =
        derivWithin (iteratedPsiDerivWithin k (Icc a b) (katugampolaScale ρ a) h) (Icc a b) t := by
      have h1 : derivWithin (katugampolaIteratedDerivWithin k (Ici a) ρ h) (Ici a) t =
          derivWithin (iteratedPsiDerivWithin k (Icc a b) (katugampolaScale ρ a) h) (Ici a) t :=
        Filter.EventuallyEq.derivWithin_eq (ih.eventuallyEq_of_mem hco_mem) (ih ht)
      rw [h1]
      exact derivWithin_congr_set' t (hset_eq.filter_mono nhdsWithin_le_nhds)
    rw [katugampolaIteratedDerivWithin_succ, iteratedPsiDerivWithin_succ,
      katugampolaGammaDerivWithin_def, psiDerivWithin_def, hderiv_eq,
      derivWithin_katugampolaScale_Icc hρ.ne' ha hab ht_cc, smul_eq_mul,
      ← Real.rpow_neg ht_pos.le, show -(ρ - 1) = 1 - ρ by ring]

/-- Whenever every step up to order $k$ of `katugampolaIteratedDeriv` is differentiable on
$[a, \infty)$, the right-sided derivative `katugampolaIteratedDerivWithin k (Ici a) ρ h` agrees
with `katugampolaIteratedDeriv k ρ h` on $[a, \infty)$. -/
theorem eqOn_katugampolaIteratedDerivWithin_Ici_of_differentiable {ρ a : ℝ} {h : ℝ → ℝ} :
    ∀ k : ℕ, (∀ j < k, ∀ t ∈ Ici a, DifferentiableAt ℝ (katugampolaIteratedDeriv j ρ h) t) →
      EqOn (katugampolaIteratedDerivWithin k (Ici a) ρ h) (katugampolaIteratedDeriv k ρ h) (Ici a)
  | 0, _ => eqOn_refl h (Ici a)
  | k + 1, hdiff => by
    have h_ih := eqOn_katugampolaIteratedDerivWithin_Ici_of_differentiable k
      (fun j hj ↦ hdiff j (Nat.lt_succ_of_lt hj))
    intro t ht
    rw [katugampolaIteratedDerivWithin_succ, katugampolaIteratedDeriv_succ,
      katugampolaGammaDerivWithin_def, katugampolaGammaDeriv_def]
    have hd : HasDerivWithinAt (katugampolaIteratedDerivWithin k (Ici a) ρ h)
        (deriv (katugampolaIteratedDeriv k ρ h) t) (Ici a) t :=
      (hdiff k (Nat.lt_succ_self k) t ht).hasDerivAt.hasDerivWithinAt.congr h_ih (h_ih ht)
    rw [hd.derivWithin (uniqueDiffOn_Ici a t ht)]

/-- On $(0, \infty)$ with $\rho \ne 0$, `katugampolaGammaDeriv ρ` coincides with
`MeasureTheory.psiDeriv (katugampolaScale ρ a)`. -/
theorem katugampolaGammaDeriv_eq_psiDeriv {ρ a t : ℝ} (hρ : ρ ≠ 0) (ht : 0 < t) (h : ℝ → ℝ) :
    katugampolaGammaDeriv ρ h t = psiDeriv (katugampolaScale ρ a) h t := by
  rw [katugampolaGammaDeriv_def, psiDeriv_def, deriv_katugampolaScale hρ ht, smul_eq_mul,
    ← Real.rpow_neg ht.le, show -(ρ - 1) = 1 - ρ by ring]

/-- On any open subset of $(0, \infty)$ with $\rho \ne 0$, `katugampolaIteratedDeriv k ρ` coincides
with `MeasureTheory.iteratedPsiDeriv k (katugampolaScale ρ a)`. -/
theorem eqOn_katugampolaIteratedDeriv_iteratedPsiDeriv {ρ a : ℝ} (hρ : ρ ≠ 0) (k : ℕ)
    (h : ℝ → ℝ) :
    EqOn (katugampolaIteratedDeriv k ρ h) (iteratedPsiDeriv k (katugampolaScale ρ a) h)
      (Ioi (0 : ℝ)) := by
  induction k with
  | zero => exact eqOn_refl h (Ioi 0)
  | succ k ih =>
    intro t ht
    rw [katugampolaIteratedDeriv_succ, iteratedPsiDeriv_succ,
      katugampolaGammaDeriv_eq_psiDeriv hρ ht, psiDeriv_def, psiDeriv_def,
      (ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht)).deriv_eq]

/-- **Definition 2.2 (Eq. `\label{e2}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:266-294`)**:
Left-sided Katugampola fractional derivative of order $\alpha$ with parameter $\rho > 0$:
$$D_{a^+}^{\alpha; \rho} h(t) = \left(t^{1-\rho}\frac{d}{dt}\right)^n I_{a^+}^{n-\alpha; \rho} h(t),
\qquad n = \lfloor \alpha \rfloor + 1.$$ -/
noncomputable def katugampolaRLDerivOrder (n : ℕ) (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  katugampolaIteratedDeriv n ρ (katugampolaFracIntegral ((n : ℝ) - α) ρ a h) t

/-- Unfolding lemma for `katugampolaRLDerivOrder`. -/
lemma katugampolaRLDerivOrder_def (n : ℕ) (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    katugampolaRLDerivOrder n α ρ a h t =
      katugampolaIteratedDeriv n ρ (katugampolaFracIntegral ((n : ℝ) - α) ρ a h) t := by
  rfl

/-- Left-sided Katugampola fractional derivative $D_{a^+}^{\alpha; \rho} h(t)$ with order index
$n = \lfloor \alpha \rfloor + 1$ (`Theory_of_Nonlinear_Caputo-Katugampola.tex:267-280`). -/
noncomputable def katugampolaRLDeriv (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  katugampolaRLDerivOrder (Nat.floor α + 1) α ρ a h t

/-- Unfolding lemma for `katugampolaRLDeriv`. -/
lemma katugampolaRLDeriv_def (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    katugampolaRLDeriv α ρ a h t = katugampolaRLDerivOrder (Nat.floor α + 1) α ρ a h t := by
  rfl

/-- Specialization of Definition 2.2 to $\alpha < 1$ (in particular $0 < \alpha < 1$,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:281-293`):
$D_{a^+}^{\alpha; \rho} h(t) =
\left(t^{1-\rho}\frac{d}{dt}\right) I_{a^+}^{1-\alpha; \rho} h(t)$. -/
theorem katugampolaRLDeriv_of_mem_Ioo_zero_one {α ρ a : ℝ} (hα1 : α < 1)
    (h : ℝ → ℝ) (t : ℝ) :
    katugampolaRLDeriv α ρ a h t =
      katugampolaGammaDeriv ρ (katugampolaFracIntegral (1 - α) ρ a h) t := by
  have hfl : Nat.floor α = 0 := Nat.floor_eq_zero.mpr hα1
  simp [katugampolaRLDeriv_def, katugampolaRLDerivOrder_def, hfl]

/-- **Definition 2.3 (Eq. `\label{e3}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:296-346`)**:
Left-sided Caputo–Katugampola (CK) fractional derivative of order $\alpha$ and parameter $\rho > 0$
with integer order bound $n$:
$${}^C D_{a^+}^{\alpha; \rho} h(t) = D_{a^+}^{\alpha; \rho}\left[
h(t) - \sum_{k=0}^{n-1} \frac{h_\rho^{(k)}(a^+)}{k!} \left(\frac{t^\rho - a^\rho}{\rho}\right)^k
\right],$$
using right-sided derivatives on $[a, \infty)$ at the endpoint $a$ so that the operator depends
solely on $h|_{[a, \infty)}$ and matches $C^n([a, b])$ functions without two-sided endpoint
artifacts. -/
noncomputable def caputoKatugampolaDerivOrder (n : ℕ) (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  katugampolaRLDerivOrder n α ρ a
    (fun s ↦ h s - ∑ k ∈ Finset.range n,
      (katugampolaIteratedDerivWithin k (Ici a) ρ h a / (k.factorial : ℝ)) *
        ((s ^ ρ - a ^ ρ) / ρ) ^ k) t

/-- Unfolding lemma for `caputoKatugampolaDerivOrder`. -/
lemma caputoKatugampolaDerivOrder_def (n : ℕ) (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    caputoKatugampolaDerivOrder n α ρ a h t =
      katugampolaRLDerivOrder n α ρ a
        (fun s ↦ h s - ∑ k ∈ Finset.range n,
          (katugampolaIteratedDerivWithin k (Ici a) ρ h a / (k.factorial : ℝ)) *
            ((s ^ ρ - a ^ ρ) / ρ) ^ k) t := by
  rfl

/-- Left-sided Caputo–Katugampola fractional derivative ${}^C D_{a^+}^{\alpha; \rho} h(t)$ of order
$\alpha \ge 0$ (`Theory_of_Nonlinear_Caputo-Katugampola.tex:296-346`): given by Equation (\ref{e3})
with $n = \lfloor \alpha \rfloor + 1$ for non-integer $\alpha$, and by $h_\rho^{(n)}(t)$ when
$\alpha = n \in \mathbb{N}_0$ (lines 339–345). -/
noncomputable def caputoKatugampolaDeriv (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α = (Nat.floor α : ℝ) then katugampolaIteratedDeriv (Nat.floor α) ρ h t
  else caputoKatugampolaDerivOrder (Nat.floor α + 1) α ρ a h t

/-- Unfolding lemma for `caputoKatugampolaDeriv`. -/
lemma caputoKatugampolaDeriv_def (α ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    caputoKatugampolaDeriv α ρ a h t =
      if α = (Nat.floor α : ℝ) then katugampolaIteratedDeriv (Nat.floor α) ρ h t
      else caputoKatugampolaDerivOrder (Nat.floor α + 1) α ρ a h t := by
  rfl

/-- For integer order $\alpha = n \in \mathbb{N}_0$, ${}^C D_{a^+}^{n; \rho} h(t) = h_\rho^{(n)}(t)$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:339-344`). -/
@[simp]
theorem caputoKatugampolaDeriv_natCast (n : ℕ) (ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    caputoKatugampolaDeriv (n : ℝ) ρ a h t = katugampolaIteratedDeriv n ρ h t := by
  simp [caputoKatugampolaDeriv_def]

/-- At order $\alpha = 0$, ${}^C D_{a^+}^{0; \rho} h(t) = h_\rho^{(0)}(t) = h(t)$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:344-345`). -/
@[simp]
theorem caputoKatugampolaDeriv_zero_order (ρ a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    caputoKatugampolaDeriv 0 ρ a h t = h t := by
  simpa using caputoKatugampolaDeriv_natCast 0 ρ a h t

/-- For $n - 1 < \alpha < n$, `caputoKatugampolaDeriv α ρ a` equals
`caputoKatugampolaDerivOrder n α ρ a` (`Theory_of_Nonlinear_Caputo-Katugampola.tex:296-308`). -/
theorem caputoKatugampolaDeriv_of_mem_Ioo {n : ℕ} {α ρ a : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ)) (h : ℝ → ℝ) (t : ℝ) :
    caputoKatugampolaDeriv α ρ a h t = caputoKatugampolaDerivOrder n α ρ a h t := by
  have hα0 : 0 ≤ α := by
    have : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hn)
    linarith
  have hfl : Nat.floor α = n - 1 := by
    rw [Nat.floor_eq_iff hα0, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    exact ⟨hlo.le, hhi⟩
  have hne : α ≠ (Nat.floor α : ℝ) := by
    rw [hfl, Nat.cast_sub hn, Nat.cast_one]
    exact hlo.ne'
  have hfl1 : Nat.floor α + 1 = n := by omega
  simp [caputoKatugampolaDeriv_def, hne, hfl1]

/-- For $0 < \alpha < 1$, ${}^C D_{a^+}^{\alpha; \rho} h(t) = D_{a^+}^{\alpha; \rho}[h(t) - h(a)]$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:310-325`). -/
theorem caputoKatugampolaDeriv_of_mem_Ioo_zero_one {α ρ a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : ℝ → ℝ) (t : ℝ) :
    caputoKatugampolaDeriv α ρ a h t =
      katugampolaRLDeriv α ρ a (fun s ↦ h s - h a) t := by
  rw [caputoKatugampolaDeriv_of_mem_Ioo le_rfl (by simpa using hα0) (by simpa using hα1),
    caputoKatugampolaDerivOrder_def, katugampolaRLDeriv_def]
  have hfl : Nat.floor α = 0 := Nat.floor_eq_zero.mpr hα1
  simp [hfl]

/-- Explicit integral formula for ${}^C D_{a^+}^{\alpha; \rho} h(t)$ when $0 < \alpha < 1$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:321-325`). -/
theorem caputoKatugampolaDeriv_eq_gamma_integral_of_mem_Ioo_zero_one {α ρ a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (h : ℝ → ℝ) (t : ℝ) :
    caputoKatugampolaDeriv α ρ a h t =
      katugampolaGammaDeriv ρ
        (fun τ ↦ (Real.Gamma (1 - α))⁻¹ *
          ∫ s in Ioo a τ, s ^ (ρ - 1) * ((τ ^ ρ - s ^ ρ) / ρ) ^ (-α) * (h s - h a)) t := by
  rw [caputoKatugampolaDeriv_of_mem_Ioo_zero_one hα0 hα1,
    katugampolaRLDeriv_of_mem_Ioo_zero_one hα1]
  congr 2
  ext τ
  simp [katugampolaFracIntegral_def]

private lemma eqOn_katugampolaIteratedDeriv_of_isOpen' {s : Set ℝ} (hs : IsOpen s)
    {f g : ℝ → ℝ} (hfg : EqOn f g s) (m : ℕ) (ρ : ℝ) :
    EqOn (katugampolaIteratedDeriv m ρ f) (katugampolaIteratedDeriv m ρ g) s := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
    intro t ht
    rw [katugampolaIteratedDeriv_succ, katugampolaIteratedDeriv_succ,
      katugampolaGammaDeriv_def, katugampolaGammaDeriv_def,
      (ih.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq]

/-- Fundamental theorem of calculus for `katugampolaGammaDeriv` applied to the order-$1$
$\psi_{\rho, a}$-Riemann–Liouville integral of a continuous function on $[a, b]$. -/
theorem katugampolaGammaDeriv_psiRiemannLiouvilleIntegral_one {ρ a b t : ℝ} {g : ℝ → ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (ht : t ∈ Ioo a b) :
    katugampolaGammaDeriv ρ (psiRiemannLiouvilleIntegral (katugampolaScale ρ a) 1 a g) t =
      g t := by
  let ψ := katugampolaScale ρ a
  have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
  have hderiv_I1 : HasDerivAt (psiRiemannLiouvilleIntegral ψ 1 a g) (deriv ψ t * g t) t := by
    have hfg_cont : ContinuousOn (fun s ↦ deriv ψ s * g s) (Icc a b) := by
      refine ContinuousOn.mul ?_ hg
      have hrp : ContinuousOn (fun s : ℝ ↦ s ^ (ρ - 1)) (Icc a b) :=
        ContinuousOn.rpow_const continuousOn_id
          (fun s (hs : s ∈ Icc a b) ↦ Or.inl (lt_of_lt_of_le ha hs.1).ne')
      exact hrp.congr (fun s (hs : s ∈ Icc a b) ↦
        deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha hs.1))
    refine (intervalIntegral.integral_hasDerivAt_right
      ((hfg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hfg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hfg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [psiRiemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo]
    rfl
  rw [katugampolaGammaDeriv_eq_psiDeriv hρ.ne' (lt_trans ha ht.1), psiDeriv_def, hderiv_I1.deriv,
    smul_eq_mul, inv_mul_cancel_left₀ (hψ.deriv_pos ht).ne']

/-- Iterated FTC on $(a, b)$: for every $m \ge 1$ and $g \in \mathcal{C}([a, b], \mathbb{R})$,
$\gamma^m (I_{a^+}^{m; \rho} g)(t) = g(t)$ for all $t \in (a, b)$. -/
theorem katugampolaIteratedDeriv_psiRiemannLiouvilleIntegral_natCast {ρ a b : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) → ∀ t ∈ Ioo a b,
      katugampolaIteratedDeriv m ρ
        (psiRiemannLiouvilleIntegral (katugampolaScale ρ a) (m : ℝ) a g) t = g t
  | 0, hm, _, _, _, _ => absurd hm (by decide)
  | 1, _, g, hg, t, ht => by
    simpa [katugampolaIteratedDeriv_one] using
      katugampolaGammaDeriv_psiRiemannLiouvilleIntegral_one hρ ha hab hg ht
  | m + 2, _, g, hg, t, ht => by
    let ψ := katugampolaScale ρ a
    have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    let g₁ := psiRiemannLiouvilleIntegral ψ ((m + 1 : ℕ) : ℝ) a g
    have hg₁_cont : ContinuousOn g₁ (Icc a b) :=
      continuousOn_psiRiemannLiouvilleIntegral hm1_pos hψ hg
    have hsplit : EqOn (psiRiemannLiouvilleIntegral ψ ((m + 2 : ℕ) : ℝ) a g)
        (psiRiemannLiouvilleIntegral ψ 1 a g₁) (Ioo a b) := by
      intro τ hτ
      have hτ_cc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
      dsimp [g₁]
      rw [psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral zero_lt_one hm1_pos hψ hg hτ_cc]
      congr 1
      push_cast
      ring
    have hstep1 : EqOn
        (katugampolaGammaDeriv ρ (psiRiemannLiouvilleIntegral ψ ((m + 2 : ℕ) : ℝ) a g))
        g₁ (Ioo a b) := by
      intro τ hτ
      rw [katugampolaGammaDeriv_def,
        (hsplit.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ)).deriv_eq,
        ← katugampolaGammaDeriv_def]
      exact katugampolaGammaDeriv_psiRiemannLiouvilleIntegral_one hρ ha hab hg₁_cont hτ
    have hiter :
        katugampolaIteratedDeriv (m + 2) ρ (psiRiemannLiouvilleIntegral ψ ((m + 2 : ℕ) : ℝ) a g) =
          katugampolaIteratedDeriv (m + 1) ρ
            (katugampolaGammaDeriv ρ (psiRiemannLiouvilleIntegral ψ ((m + 2 : ℕ) : ℝ) a g)) := by
      rw [katugampolaIteratedDeriv_def, katugampolaIteratedDeriv_def, Function.iterate_succ_apply]
    rw [hiter, eqOn_katugampolaIteratedDeriv_of_isOpen' isOpen_Ioo hstep1 (m + 1) ρ ht]
    exact katugampolaIteratedDeriv_psiRiemannLiouvilleIntegral_natCast hρ ha hab
      (Nat.succ_pos m) hg t ht

private lemma contDiffOn_iteratedPsiDerivWithin_scale {n : ℕ} {ρ a b : ℝ} {h : ℝ → ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) (hh : ContDiffOn ℝ n h (Icc a b)) :
    ∀ k ≤ n, ContDiffOn ℝ (n - k : ℕ)
      (iteratedPsiDerivWithin k (Icc a b) (katugampolaScale ρ a) h) (Icc a b) := by
  let ψ := katugampolaScale ρ a
  have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
  have hψ_cn : ContDiffOn ℝ n ψ (Icc a b) := contDiffOn_katugampolaScale ha n
  intro k
  induction k with
  | zero => intro _; simpa using hh
  | succ k ih =>
    intro hk
    have h_ih := ih (Nat.le_of_succ_le hk)
    rw [iteratedPsiDerivWithin_succ]
    exact ((hψ_cn.derivWithin (uniqueDiffOn_Icc hab)
      (by exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n))).inv
      fun s hs ↦ (hψ.derivWithin_pos hs).ne').smul
      (h_ih.derivWithin (uniqueDiffOn_Icc hab)
        (by exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n - k)))

/-- **General-Order Bridge from Definition 2.3 to `MeasureTheory.psiCaputoDeriv`
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:296-346`)**:
For any integer $n \ge 1$, order $n - 1 < \alpha \le n$, $\rho > 0$, $0 < a < b$,
$h \in \mathcal{C}^n([a, b], \mathbb{R})$, and $t \in (a, b)$,
$${}^C D_{a^+}^{\alpha; \rho} h(t) = \mathrm{psiCaputoDeriv}\,\alpha\,a\,\psi_{\rho, a}\,h\,t.$$ -/
theorem caputoKatugampolaDeriv_eq_psiCaputoDeriv_of_contDiffOn {n : ℕ} {α ρ a b t : ℝ}
    {h : ℝ → ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α) (hhi : α ≤ (n : ℝ))
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hh : ContDiffOn ℝ n h (Icc a b)) (ht : t ∈ Ioo a b) :
    caputoKatugampolaDeriv α ρ a h t = psiCaputoDeriv α a (katugampolaScale ρ a) h t := by
  let ψ := katugampolaScale ρ a
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [caputoKatugampolaDeriv_natCast, psiCaputoDeriv_natCast]
    exact eqOn_katugampolaIteratedDeriv_iteratedPsiDeriv hρ.ne' n h (lt_trans ha ht.1)
  · have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
    have hψ_cn : ContDiffOn ℝ n ψ (Icc a b) := contDiffOn_katugampolaScale ha n
    have hnα : 0 < (n : ℝ) - α := sub_pos.mpr hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let wn := iteratedPsiDerivWithin n (Icc a b) ψ h
    have hwn_cont : ContinuousOn wn (Icc a b) := by
      simpa using (contDiffOn_iteratedPsiDerivWithin_scale hρ ha hab hh n le_rfl).continuousOn
    have htaylor : ∀ s ∈ Icc a b,
        h s - ∑ k ∈ Finset.range n,
          (katugampolaIteratedDerivWithin k (Ici a) ρ h a / (k.factorial : ℝ)) *
            ((s ^ ρ - a ^ ρ) / ρ) ^ k =
        psiRiemannLiouvilleIntegral ψ (n : ℝ) a wn s := by
      intro s hs
      have h1 := eq_sum_psi_taylor_add_psiRiemannLiouvilleIntegral hn hab hψ_cn hψ.2 hh hs
      have hsum_eq :
          ∑ k ∈ Finset.range n,
            (katugampolaIteratedDerivWithin k (Ici a) ρ h a / (k.factorial : ℝ)) *
              ((s ^ ρ - a ^ ρ) / ρ) ^ k =
          ∑ k ∈ Finset.range n,
            ((ψ s - ψ a) ^ k / (k.factorial : ℝ)) • iteratedPsiDerivWithin k (Icc a b) ψ h a := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hka := eqOn_katugampolaIteratedDerivWithin_Ici_iteratedPsiDerivWithin_Icc
          hρ ha hab k h ⟨le_rfl, hab⟩
        dsimp [ψ]
        rw [hka, katugampolaScale_self, sub_zero, katugampolaScale_apply]
        ring
      rw [hsum_eq]
      exact sub_eq_iff_eq_add'.mpr h1
    let g := psiRiemannLiouvilleIntegral ψ ((n : ℝ) - α) a wn
    have hg_cont : ContinuousOn g (Icc a b) :=
      continuousOn_psiRiemannLiouvilleIntegral hnα hψ hwn_cont
    have hI_eq : EqOn
        (katugampolaFracIntegral ((n : ℝ) - α) ρ a
          (fun s ↦ h s - ∑ k ∈ Finset.range n,
            (katugampolaIteratedDerivWithin k (Ici a) ρ h a / (k.factorial : ℝ)) *
              ((s ^ ρ - a ^ ρ) / ρ) ^ k))
        (psiRiemannLiouvilleIntegral ψ (n : ℝ) a g) (Ioo a b) := by
      intro τ hτ
      have hτ_cc : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
      dsimp [g]
      rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
        psiRiemannLiouvilleIntegral_congr (g := psiRiemannLiouvilleIntegral ψ (n : ℝ) a wn)
          (fun s hs ↦ htaylor s ⟨hs.1.le, (hs.2.trans hτ.2).le⟩),
        psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral hnα hn_pos hψ hwn_cont hτ_cc,
        show ((n : ℝ) - α) + (n : ℝ) = (n : ℝ) + ((n : ℝ) - α) by ring,
        ← psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral hn_pos hnα hψ hwn_cont hτ_cc]
    rw [caputoKatugampolaDeriv_of_mem_Ioo hn hlo hlt, caputoKatugampolaDerivOrder_def,
      katugampolaRLDerivOrder_def,
      eqOn_katugampolaIteratedDeriv_of_isOpen' isOpen_Ioo hI_eq n ρ ht,
      katugampolaIteratedDeriv_psiRiemannLiouvilleIntegral_natCast hρ ha hab hn hg_cont t ht,
      psiCaputoDeriv_of_mem_Ioo hlo hlt, psiCaputoDerivOrder_def]
    refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
    exact (eqOn_iteratedPsiDeriv_iteratedPsiDerivWithin_Icc n a b ψ h ⟨hs.1, hs.2.trans ht.2⟩).symm

/-- For $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, and $h \in \mathcal{C}^1([a, b], \mathbb{R})$,
${}^C D_{a^+}^{\alpha; \rho} h(t) = I_{a^+}^{1-\alpha; \rho} h_\rho^{(1)}(t)$ for all
$t \in (a, b)$ (`Theory_of_Nonlinear_Caputo-Katugampola.tex:333-338`). -/
theorem caputoKatugampolaDeriv_eq_katugampolaFracIntegral_of_contDiffOn_one {α ρ a b t : ℝ}
    {h : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (ht : t ∈ Ioo a b) :
    caputoKatugampolaDeriv α ρ a h t =
      katugampolaFracIntegral (1 - α) ρ a (katugampolaGammaDeriv ρ h) t := by
  rw [caputoKatugampolaDeriv_eq_psiCaputoDeriv_of_contDiffOn (n := 1) le_rfl (by simpa using hα0)
      (by simpa using hα1.le) hρ ha hab hh ht,
    psiCaputoDeriv_of_mem_Ioo_zero_one hα0 hα1,
    katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
  refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
  exact (katugampolaGammaDeriv_eq_psiDeriv hρ.ne' (lt_trans ha hs.1) h).symm

/-- On $(a, b)$, for $0 < \alpha < 1$ and $h \in \mathcal{C}^1([a, b], \mathbb{R})$,
`caputoKatugampolaDeriv α ρ a h t = psiCaputoDeriv α a (katugampolaScale ρ a) h t`. -/
theorem caputoKatugampolaDeriv_eq_psiCaputoDeriv_of_contDiffOn_one {α ρ a b t : ℝ}
    {h : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (ht : t ∈ Ioo a b) :
    caputoKatugampolaDeriv α ρ a h t = psiCaputoDeriv α a (katugampolaScale ρ a) h t :=
  caputoKatugampolaDeriv_eq_psiCaputoDeriv_of_contDiffOn (n := 1) le_rfl (by simpa using hα0)
    (by simpa using hα1.le) hρ ha hab hh ht

/-! ### 4. Lemma 2.6: Power Rules and Polynomial Annihilation -/

/-- **Lemma 2.6, Part 1 (`\label{L5}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:369-377`)**:
Power rule for the left-sided Katugampola fractional integral: for $0 < a < t$, $\rho > 0$,
$\alpha > 0$, and $\delta > 0$,
$$I_{a^+}^{\alpha; \rho}\left(\frac{t^\rho - a^\rho}{\rho}\right)^{\delta - 1}
= \frac{\Gamma(\delta)}{\Gamma(\delta + \alpha)}
  \left(\frac{t^\rho - a^\rho}{\rho}\right)^{\alpha + \delta - 1}.$$ -/
theorem katugampolaFracIntegral_scale_rpow {α δ ρ a t : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hρ : 0 < ρ) (ha : 0 < a) (hat : a < t) :
    katugampolaFracIntegral α ρ a (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) t =
      Real.Gamma δ / Real.Gamma (δ + α) * ((t ^ ρ - a ^ ρ) / ρ) ^ (α + δ - 1) := by
  have hΨ : IsPsiScale (katugampolaScale ρ a) a t := isPsiScale_katugampolaScale hρ ha hat
  rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
  have h1 := psiRiemannLiouvilleIntegral_sub_rpow hΨ hα hδ ⟨hat, le_rfl⟩
  simpa [katugampolaScale_def, add_comm α δ] using h1

private lemma katugampolaGammaDeriv_const_mul_scale_rpow {ρ a c p t : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hat : a < t) :
    katugampolaGammaDeriv ρ (fun s ↦ c * ((s ^ ρ - a ^ ρ) / ρ) ^ p) t =
      (c * p) * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) := by
  have ht : 0 < t := lt_trans ha hat
  have hψ_pos : 0 < (t ^ ρ - a ^ ρ) / ρ :=
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow ha.le hat hρ)) hρ
  have h1 : HasDerivAt (katugampolaScale ρ a) (t ^ (ρ - 1)) t :=
    hasDerivAt_katugampolaScale hρ.ne' ht
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ p)
      (p * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) * t ^ (ρ - 1)) t := by
    simpa [Function.comp_def, katugampolaScale_def] using
      (Real.hasDerivAt_rpow_const (Or.inl hψ_pos.ne')).comp t h1
  have h3 := h2.const_mul c
  rw [katugampolaGammaDeriv_def, h3.deriv]
  have hcancel : t ^ (1 - ρ) * t ^ (ρ - 1) = 1 := by
    rw [← Real.rpow_add ht, show 1 - ρ + (ρ - 1) = 0 by ring, Real.rpow_zero]
  calc
    t ^ (1 - ρ) * (c * (p * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) * t ^ (ρ - 1)))
      = (c * p) * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) * (t ^ (1 - ρ) * t ^ (ρ - 1)) := by ring
    _ = (c * p) * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) := by rw [hcancel, mul_one]

private lemma katugampolaIteratedDeriv_scale_rpow_div_gamma {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) :
    ∀ (m : ℕ) {p : ℝ} (_hGamma : ∀ j < m, p - (j : ℝ) ≠ 0) {t : ℝ} (_hat : a < t),
      katugampolaIteratedDeriv m ρ
        (fun s ↦ (Real.Gamma (p + 1))⁻¹ * ((s ^ ρ - a ^ ρ) / ρ) ^ p) t =
        (Real.Gamma (p + 1 - (m : ℝ)))⁻¹ * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - (m : ℝ))
  | 0, p, _, t, _ => by simp
  | m + 1, p, hGamma, t, hat => by
    have h_ih : EqOn
        (katugampolaIteratedDeriv m ρ
          (fun s ↦ (Real.Gamma (p + 1))⁻¹ * ((s ^ ρ - a ^ ρ) / ρ) ^ p))
        (fun s ↦ (Real.Gamma (p + 1 - (m : ℝ)))⁻¹ * ((s ^ ρ - a ^ ρ) / ρ) ^ (p - (m : ℝ)))
        (Ioi a) := fun s hs ↦
      katugampolaIteratedDeriv_scale_rpow_div_gamma hρ ha m
        (fun j hj ↦ hGamma j (Nat.lt_succ_of_lt hj)) hs
    have hpm : p - (m : ℝ) ≠ 0 := hGamma m (Nat.lt_succ_self m)
    rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
      (h_ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hat)).deriv_eq,
      ← katugampolaGammaDeriv_def,
      katugampolaGammaDeriv_const_mul_scale_rpow hρ ha hat]
    have hG : Real.Gamma (p + 1 - (m : ℝ)) =
        (p - (m : ℝ)) * Real.Gamma (p - (m : ℝ)) := by
      rw [show p + 1 - (m : ℝ) = (p - (m : ℝ)) + 1 by ring]
      exact Real.Gamma_add_one hpm
    have hcoef : (Real.Gamma (p + 1 - (m : ℝ)))⁻¹ * (p - (m : ℝ)) =
        (Real.Gamma (p + 1 - ((m + 1 : ℕ) : ℝ)))⁻¹ := by
      rw [hG, mul_inv, mul_comm (p - (m : ℝ))⁻¹, mul_assoc, inv_mul_cancel₀ hpm, mul_one]
      congr 2
      push_cast
      ring
    rw [hcoef]
    congr 2
    push_cast
    ring

private lemma katugampolaIteratedDeriv_zero_fun (m : ℕ) (ρ : ℝ) :
    katugampolaIteratedDeriv m ρ 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext s
    rw [katugampolaIteratedDeriv_succ, ih, katugampolaGammaDeriv_def, Pi.zero_def, deriv_const,
      mul_zero]

private lemma eqOn_katugampolaIteratedDeriv_of_isOpen {s : Set ℝ} (hs : IsOpen s)
    {f g : ℝ → ℝ} (hfg : EqOn f g s) (m : ℕ) (ρ : ℝ) :
    EqOn (katugampolaIteratedDeriv m ρ f) (katugampolaIteratedDeriv m ρ g) s := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
    intro t ht
    rw [katugampolaIteratedDeriv_succ, katugampolaIteratedDeriv_succ,
      katugampolaGammaDeriv_def, katugampolaGammaDeriv_def,
      (ih.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq]

private lemma katugampolaIteratedDeriv_const_mul (m : ℕ) (ρ c : ℝ) (f : ℝ → ℝ) :
    katugampolaIteratedDeriv m ρ (fun s ↦ c * f s) =
      fun s ↦ c * katugampolaIteratedDeriv m ρ f s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext s
    rw [katugampolaIteratedDeriv_succ, ih, katugampolaGammaDeriv_def, deriv_const_mul_field,
      katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def]
    ring

/-- Power rule for the left-sided Riemann–Liouville-type Katugampola fractional derivative
$D_{a^+}^{\alpha; \rho}$ (`Theory_of_Nonlinear_Caputo-Katugampola.tex:378-382`):
for $n - 1 < \alpha < n$, $0 < a < t$, $\rho > 0$, $\delta > 0$, and
$\delta - \alpha \notin -\mathbb{N}_0$,
$$D_{a^+}^{\alpha; \rho}\left(\frac{t^\rho - a^\rho}{\rho}\right)^{\delta - 1}
= \frac{\Gamma(\delta)}{\Gamma(\delta - \alpha)}
  \left(\frac{t^\rho - a^\rho}{\rho}\right)^{\delta - \alpha - 1}.$$ -/
theorem katugampolaRLDerivOrder_scale_rpow {n : ℕ} {α δ ρ a t : ℝ}
    (hα : α < (n : ℝ)) (hδ : 0 < δ) (hρ : 0 < ρ) (ha : 0 < a) (hat : a < t)
    (hGamma : ∀ j < n, δ + (n : ℝ) - α - 1 - (j : ℝ) ≠ 0) :
    katugampolaRLDerivOrder n α ρ a (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) t =
      Real.Gamma δ / Real.Gamma (δ - α) * ((t ^ ρ - a ^ ρ) / ρ) ^ (δ - α - 1) := by
  have hnα : 0 < (n : ℝ) - α := sub_pos.mpr hα
  let p := (n : ℝ) - α + δ - 1
  have hp1 : p + 1 = δ + ((n : ℝ) - α) := by dsimp [p]; ring
  have hI : EqOn
      (katugampolaFracIntegral ((n : ℝ) - α) ρ a (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)))
      (fun s ↦ Real.Gamma δ * ((Real.Gamma (p + 1))⁻¹ * ((s ^ ρ - a ^ ρ) / ρ) ^ p))
      (Ioi a) := by
    intro s hs
    rw [katugampolaFracIntegral_scale_rpow hnα hδ hρ ha hs, ← hp1, div_eq_mul_inv, mul_assoc]
  have heq := eqOn_katugampolaIteratedDeriv_of_isOpen isOpen_Ioi hI n ρ hat
  rw [katugampolaRLDerivOrder_def, heq, katugampolaIteratedDeriv_const_mul]
  dsimp only
  have hgamma' : ∀ j < n, p - (j : ℝ) ≠ 0 := by
    intro j hj
    have h1 : p - (j : ℝ) = δ + (n : ℝ) - α - 1 - (j : ℝ) := by dsimp [p]; ring
    rw [h1]
    exact hGamma j hj
  rw [katugampolaIteratedDeriv_scale_rpow_div_gamma hρ ha n hgamma' hat]
  have h1 : p + 1 - (n : ℝ) = δ - α := by dsimp [p]; ring
  have h2 : p - (n : ℝ) = δ - α - 1 := by dsimp [p]; ring
  rw [h1, h2, div_eq_mul_inv]
  ring

/-- Global derivative of `s ↦ c * ((s ^ ρ - a ^ ρ) / ρ) ^ p` on $(0, \infty)$ when $1 \le p$. -/
private lemma katugampolaGammaDeriv_const_mul_scale_rpow_of_one_le {ρ a c p : ℝ}
    (hρ : 0 < ρ) (hp : 1 ≤ p) :
    EqOn (katugampolaGammaDeriv ρ (fun s ↦ c * ((s ^ ρ - a ^ ρ) / ρ) ^ p))
      (fun s ↦ (c * p) * ((s ^ ρ - a ^ ρ) / ρ) ^ (p - 1)) (Ioi (0 : ℝ)) := by
  intro t ht
  have h1 : HasDerivAt (katugampolaScale ρ a) (t ^ (ρ - 1)) t :=
    hasDerivAt_katugampolaScale hρ.ne' ht
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ p)
      (p * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) * t ^ (ρ - 1)) t := by
    simpa [Function.comp_def, katugampolaScale_def] using
      (Real.hasDerivAt_rpow_const (Or.inr hp)).comp t h1
  have h3 := h2.const_mul c
  rw [katugampolaGammaDeriv_def, h3.deriv]
  have hcancel : t ^ (1 - ρ) * t ^ (ρ - 1) = 1 := by
    rw [← Real.rpow_add ht, show 1 - ρ + (ρ - 1) = 0 by ring, Real.rpow_zero]
  calc
    t ^ (1 - ρ) * (c * (p * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) * t ^ (ρ - 1)))
      = (c * p) * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) * (t ^ (1 - ρ) * t ^ (ρ - 1)) := by ring
    _ = (c * p) * ((t ^ ρ - a ^ ρ) / ρ) ^ (p - 1) := by rw [hcancel, mul_one]

/-- Iterated $\gamma$-derivative of `s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ p` on $(0, \infty)$ when
$(k : ℝ) < p$. -/
private lemma katugampolaIteratedDeriv_scale_rpow_on_Ioi {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) :
    ∀ (k : ℕ) {p : ℝ}, (k : ℝ) < p →
      ∃ C : ℝ, EqOn (katugampolaIteratedDeriv k ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ p))
        (fun s ↦ C * ((s ^ ρ - a ^ ρ) / ρ) ^ (p - (k : ℝ))) (Ioi (0 : ℝ))
  | 0, p, _ => ⟨1, fun s _ ↦ by simp⟩
  | k + 1, p, hkp => by
    have hkp' : (k : ℝ) < p := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hkp
    obtain ⟨C, hC⟩ := katugampolaIteratedDeriv_scale_rpow_on_Ioi hρ ha k hkp'
    have hp1 : 1 ≤ p - (k : ℝ) := by
      push_cast at hkp
      linarith
    refine ⟨C * (p - (k : ℝ)), fun s hs ↦ ?_⟩
    rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
      (hC.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs)).deriv_eq,
      ← katugampolaGammaDeriv_def,
      katugampolaGammaDeriv_const_mul_scale_rpow_of_one_le hρ hp1 hs]
    dsimp only
    have hexp : p - (k : ℝ) - 1 = p - ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp]

/-- **Lemma 2.6, Part 2 (`\label{L5}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:378-382`)**:
Power rule for the left-sided Caputo–Katugampola fractional derivative: for $n \ge 1$,
$n - 1 < \alpha \le n$, $\delta > n$, $\rho > 0$, and $0 < a < t$,
$${}^C D_{a^+}^{\alpha; \rho}\left(\frac{t^\rho - a^\rho}{\rho}\right)^{\delta - 1}
= \frac{\Gamma(\delta)}{\Gamma(\delta - \alpha)}
  \left(\frac{t^\rho - a^\rho}{\rho}\right)^{\delta - \alpha - 1}.$$ -/
theorem caputoKatugampolaDeriv_scale_rpow {n : ℕ} {α δ ρ a t : ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α) (hhi : α ≤ (n : ℝ)) (hδ : (n : ℝ) < δ)
    (hρ : 0 < ρ) (ha : 0 < a) (hat : a < t) :
    caputoKatugampolaDeriv α ρ a (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) t =
      Real.Gamma δ / Real.Gamma (δ - α) * ((t ^ ρ - a ^ ρ) / ρ) ^ (δ - α - 1) := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [caputoKatugampolaDeriv_natCast]
    have hδ_pos : 0 < δ := lt_of_le_of_lt (Nat.cast_nonneg n) hδ
    have hGne : Real.Gamma δ ≠ 0 := (Real.Gamma_pos_of_pos hδ_pos).ne'
    have hfun : (fun s : ℝ ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) =
        fun s ↦ Real.Gamma δ * ((Real.Gamma ((δ - 1) + 1))⁻¹ *
          ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) := by
      ext s
      rw [sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hGne, one_mul]
    have hgamma : ∀ j < n, (δ - 1) - (j : ℝ) ≠ 0 := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub hn]
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hj)
      linarith
    rw [hfun, katugampolaIteratedDeriv_const_mul]
    dsimp only
    rw [katugampolaIteratedDeriv_scale_rpow_div_gamma hρ ha n hgamma hat]
    have h1 : (δ - 1) + 1 - (n : ℝ) = δ - (n : ℝ) := by ring
    have h2 : (δ - 1) - (n : ℝ) = δ - (n : ℝ) - 1 := by ring
    rw [h1, h2, div_eq_mul_inv]
    ring
  · rw [caputoKatugampolaDeriv_of_mem_Ioo hn hlo hlt, caputoKatugampolaDerivOrder_def]
    have hwithin : ∀ k ∈ Finset.range n,
        katugampolaIteratedDerivWithin k (Ici a) ρ
            (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) a =
          katugampolaIteratedDeriv k ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) a := by
      intro k hk
      refine eqOn_katugampolaIteratedDerivWithin_Ici_of_differentiable k (fun j hj s hs ↦ ?_) le_rfl
      have hs_pos : 0 < s := lt_of_lt_of_le ha hs
      have hjn : j + 1 ≤ n - 1 := by
        have hk' : k < n := Finset.mem_range.mp hk
        omega
      have hj_cast : (j : ℝ) + 1 ≤ (n : ℝ) - 1 := by
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hjn
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn, Nat.cast_one] at hcast
        exact hcast
      have hj_lt : (j : ℝ) < δ - 1 := by linarith
      obtain ⟨C, hC⟩ := katugampolaIteratedDeriv_scale_rpow_on_Ioi hρ ha j hj_lt
      have hp1 : 1 ≤ δ - 1 - (j : ℝ) := by linarith
      have hdiff_s :
          DifferentiableAt ℝ (fun u ↦ C * ((u ^ ρ - a ^ ρ) / ρ) ^ (δ - 1 - (j : ℝ))) s := by
        have h1 : HasDerivAt (katugampolaScale ρ a) (s ^ (ρ - 1)) s :=
          hasDerivAt_katugampolaScale hρ.ne' hs_pos
        have h2 := ((Real.hasDerivAt_rpow_const (Or.inr hp1)).comp s h1).const_mul C
        simpa [Function.comp_def, katugampolaScale_def] using h2.differentiableAt
      exact hdiff_s.congr_of_eventuallyEq (hC.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs_pos))
    have hzero : ∀ k ∈ Finset.range n,
        katugampolaIteratedDerivWithin k (Ici a) ρ
          (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) a = 0 := by
      intro k hk
      rw [hwithin k hk]
      have hk_lt : (k : ℝ) < δ - 1 := by
        have : (k : ℝ) ≤ (n : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub hn]
          exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
        linarith
      obtain ⟨C, hC⟩ := katugampolaIteratedDeriv_scale_rpow_on_Ioi hρ ha k hk_lt
      have hCa := hC ha
      dsimp only at hCa
      rw [hCa, sub_self, zero_div, Real.zero_rpow (by linarith), mul_zero]
    have hsum : (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1) -
        ∑ k ∈ Finset.range n,
          (katugampolaIteratedDerivWithin k (Ici a) ρ
            (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1)) a /
            (k.factorial : ℝ)) * ((s ^ ρ - a ^ ρ) / ρ) ^ k) =
        fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (δ - 1) := by
      ext s
      rw [Finset.sum_eq_zero (fun k hk ↦ by rw [hzero k hk, zero_div, zero_mul]), sub_zero]
    rw [hsum]
    refine katugampolaRLDerivOrder_scale_rpow hlt (lt_of_le_of_lt (Nat.cast_nonneg n) hδ)
      hρ ha hat ?_
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub hn]
      exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hj)
    linarith

/-- Iterated $\gamma$-derivative of a natural power `s ↦ c * ((s ^ ρ - a ^ ρ) / ρ) ^ (m + 1)` on
$(0, \infty)$. -/
private lemma katugampolaGammaDeriv_const_mul_scale_pow {ρ a c : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    EqOn (katugampolaGammaDeriv ρ (fun s ↦ c * ((s ^ ρ - a ^ ρ) / ρ) ^ (m + 1)))
      (fun s ↦ (c * ((m + 1 : ℕ) : ℝ)) * ((s ^ ρ - a ^ ρ) / ρ) ^ m) (Ioi (0 : ℝ)) := by
  intro t ht
  have h1 : HasDerivAt (katugampolaScale ρ a) (t ^ (ρ - 1)) t :=
    hasDerivAt_katugampolaScale hρ.ne' ht
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * ((t ^ ρ - a ^ ρ) / ρ) ^ m * t ^ (ρ - 1)) t := by
    simpa [Function.comp_def, katugampolaScale_def] using
      (hasDerivAt_pow (m + 1) ((t ^ ρ - a ^ ρ) / ρ)).comp t h1
  have h3 := h2.const_mul c
  rw [katugampolaGammaDeriv_def, h3.deriv]
  have hcancel : t ^ (1 - ρ) * t ^ (ρ - 1) = 1 := by
    rw [← Real.rpow_add ht, show 1 - ρ + (ρ - 1) = 0 by ring, Real.rpow_zero]
  calc
    t ^ (1 - ρ) * (c * (((m + 1 : ℕ) : ℝ) * ((t ^ ρ - a ^ ρ) / ρ) ^ m * t ^ (ρ - 1)))
      = (c * ((m + 1 : ℕ) : ℝ)) * ((t ^ ρ - a ^ ρ) / ρ) ^ m *
          (t ^ (1 - ρ) * t ^ (ρ - 1)) := by ring
    _ = (c * ((m + 1 : ℕ) : ℝ)) * ((t ^ ρ - a ^ ρ) / ρ) ^ m := by rw [hcancel, mul_one]

private lemma katugampolaIteratedDeriv_scale_pow_at_a {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) :
    ∀ (j k : ℕ),
      (j ≤ k → EqOn (katugampolaIteratedDeriv j ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k))
        (fun s ↦ ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) *
          ((s ^ ρ - a ^ ρ) / ρ) ^ (k - j)) (Ioi (0 : ℝ))) ∧
      (k < j → EqOn (katugampolaIteratedDeriv j ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k))
        0 (Ioi (0 : ℝ)))
  | 0, k =>
    ⟨fun _ s _ ↦ by
      have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [katugampolaIteratedDeriv_zero]
      dsimp only
      rw [Nat.sub_zero, div_self hne, one_mul],
      fun h ↦ absurd h (Nat.not_lt_zero k)⟩
  | j + 1, k => by
    obtain ⟨hle_ih, hgt_ih⟩ := katugampolaIteratedDeriv_scale_pow_at_a hρ ha j k
    refine ⟨fun hjk s hs ↦ ?_, fun hkj s hs ↦ ?_⟩
    · have hjk' : j ≤ k := Nat.le_of_succ_le hjk
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have h_ih : EqOn (katugampolaIteratedDeriv j ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k))
          (fun s ↦ ((k.factorial : ℝ) / (((k - (j + 1)) + 1).factorial : ℝ)) *
            ((s ^ ρ - a ^ ρ) / ρ) ^ ((k - (j + 1)) + 1)) (Ioi (0 : ℝ)) := by
        simpa [hsub] using hle_ih hjk'
      rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
        (h_ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs)).deriv_eq,
        ← katugampolaGammaDeriv_def,
        katugampolaGammaDeriv_const_mul_scale_pow hρ (k - (j + 1)) hs]
      dsimp only
      have hne : ((k - (j + 1) + 1 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [Nat.factorial_succ (k - (j + 1)), Nat.cast_mul]
      have hcoef :
          (k.factorial : ℝ) / (((k - (j + 1) + 1 : ℕ) : ℝ) * ((k - (j + 1)).factorial : ℝ)) *
            ((k - (j + 1) + 1 : ℕ) : ℝ) =
          (k.factorial : ℝ) / ((k - (j + 1)).factorial : ℝ) := by
        field_simp [hne]
      rw [hcoef]
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkj) with rfl | hlt
      · have h_ih := hle_ih le_rfl
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
          mul_one] at h_ih
        rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
          (h_ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs)).deriv_eq, deriv_const, mul_zero]
        rfl
      · have h_ih := hgt_ih hlt
        rw [katugampolaIteratedDeriv_succ, katugampolaGammaDeriv_def,
          (h_ih.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs)).deriv_eq, Pi.zero_def, deriv_const,
          mul_zero]

private lemma differentiableAt_katugampolaIteratedDeriv_scale_pow_Ioi {ρ a s : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hs : 0 < s) (j k : ℕ) :
    DifferentiableAt ℝ (katugampolaIteratedDeriv j ρ (fun u ↦ ((u ^ ρ - a ^ ρ) / ρ) ^ k)) s := by
  obtain ⟨hle, hgt⟩ := katugampolaIteratedDeriv_scale_pow_at_a hρ ha j k
  rcases le_or_gt j k with hjk | hkj
  · have hd : HasDerivAt (katugampolaScale ρ a) (s ^ (ρ - 1)) s :=
      hasDerivAt_katugampolaScale hρ.ne' hs
    have h1 : DifferentiableAt ℝ
        (fun u : ℝ ↦ ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) *
          ((u ^ ρ - a ^ ρ) / ρ) ^ (k - j)) s := by
      simpa [katugampolaScale_def] using
        ((hd.pow (k - j)).const_mul ((k.factorial : ℝ) / ((k - j).factorial : ℝ))).differentiableAt
    exact h1.congr_of_eventuallyEq ((hle hjk).eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs))
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      ((hgt hkj).eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs))

/-- **Lemma 2.6, Part 3 (`\label{L5}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:384-387`)**:
For any order bound $n \ge 1$, $\alpha \in \mathbb{R}$, $\rho > 0$, $0 < a$, and
$k \in \{0, 1, \dots, n - 1\}$,
$${}^C D_{a^+}^{\alpha; \rho}\left(\frac{t^\rho - a^\rho}{\rho}\right)^k = 0.$$ -/
theorem caputoKatugampolaDerivOrder_scale_pow_eq_zero {n k : ℕ} {α ρ a t : ℝ}
    (hk : k < n) (hρ : 0 < ρ) (ha : 0 < a) :
    caputoKatugampolaDerivOrder n α ρ a (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k) t = 0 := by
  have heval : ∀ j < n,
      katugampolaIteratedDerivWithin j (Ici a) ρ
          (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k) a / (j.factorial : ℝ) =
        if j = k then 1 else 0 := by
    intro j _
    have hwithin : katugampolaIteratedDerivWithin j (Ici a) ρ
          (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k) a =
        katugampolaIteratedDeriv j ρ (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k) a :=
      eqOn_katugampolaIteratedDerivWithin_Ici_of_differentiable j
        (fun i _ s hs ↦ differentiableAt_katugampolaIteratedDeriv_scale_pow_Ioi hρ ha
          (lt_of_lt_of_le ha hs) i k) le_rfl
    rw [hwithin]
    obtain ⟨hle, hgt⟩ := katugampolaIteratedDeriv_scale_pow_at_a hρ ha j k
    rcases lt_trichotomy j k with hlt | rfl | hgt'
    · have h1 := hle hlt.le ha
      dsimp only at h1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), h1, sub_self, zero_div,
        zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero, zero_div]
    · have h1 := hle le_rfl ha
      dsimp only at h1
      have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h1, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_zero, mul_one, div_self hne]
    · have h1 := hgt hgt' ha
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hgt'.ne), h1, Pi.zero_apply, zero_div]
  have hrem : (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k -
      ∑ j ∈ Finset.range n,
        (katugampolaIteratedDerivWithin j (Ici a) ρ
          (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k) a /
          (j.factorial : ℝ)) * ((s ^ ρ - a ^ ρ) / ρ) ^ j) = 0 := by
    ext s
    have hsum_eq : ∑ j ∈ Finset.range n,
        (katugampolaIteratedDerivWithin j (Ici a) ρ
          (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k) a /
          (j.factorial : ℝ)) * ((s ^ ρ - a ^ ρ) / ρ) ^ j =
        ∑ j ∈ Finset.range n, if j = k then ((s ^ ρ - a ^ ρ) / ρ) ^ j else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [heval j (Finset.mem_range.mp hj)]
      split_ifs <;> ring
    rw [hsum_eq, Finset.sum_ite_eq' (Finset.range n) k (fun j ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ j),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr hk) h), sub_self]
    rfl
  have hI0 : katugampolaFracIntegral ((n : ℝ) - α) ρ a 0 = 0 := by
    ext s
    simp [katugampolaFracIntegral_def]
  rw [caputoKatugampolaDerivOrder_def, hrem, katugampolaRLDerivOrder_def, hI0,
    katugampolaIteratedDeriv_zero_fun, Pi.zero_apply]

/-- **Lemma 2.6, Part 3 (`\label{L5}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:384-387`)**:
For $\alpha > 0$, $\rho > 0$, $0 < a$, and $k \in \{0, 1, \dots, \lceil \alpha \rceil - 1\}$
(with $t > 0$ when $\alpha \in \mathbb{N}$),
$${}^C D_{a^+}^{\alpha; \rho}\left(\frac{t^\rho - a^\rho}{\rho}\right)^k = 0.$$ -/
theorem caputoKatugampolaDeriv_scale_pow_eq_zero {k : ℕ} {α ρ a t : ℝ}
    (hk : k < Nat.ceil α) (hρ : 0 < ρ) (ha : 0 < a) (ht : 0 < t) :
    caputoKatugampolaDeriv α ρ a (fun s ↦ ((s ^ ρ - a ^ ρ) / ρ) ^ k) t = 0 := by
  rw [caputoKatugampolaDeriv_def]
  split_ifs with hfl
  · have hceil : Nat.ceil α = Nat.floor α := by
      rw [hfl, Nat.ceil_natCast, Nat.floor_natCast]
    rw [hceil] at hk
    exact (katugampolaIteratedDeriv_scale_pow_at_a hρ ha (Nat.floor α) k).2 hk ht
  · have hle : Nat.ceil α ≤ Nat.floor α + 1 := by
      rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one α).le
    exact caputoKatugampolaDerivOrder_scale_pow_eq_zero (lt_of_lt_of_le hk hle) hρ ha

/-- **Lemma 2.6, Part 4 (`\label{L5}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:388`)**:
In particular, ${}^C D_{a^+}^{\alpha; \rho}(1) = 0$ for $\alpha > 0$, $\rho > 0$, $0 < a$,
$0 < t$. -/
theorem caputoKatugampolaDeriv_one_eq_zero {α ρ a t : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (ht : 0 < t) :
    caputoKatugampolaDeriv α ρ a (fun _ ↦ 1) t = 0 := by
  simpa using caputoKatugampolaDeriv_scale_pow_eq_zero (k := 0) (Nat.ceil_pos.mpr hα) hρ ha ht

/-- Constant functions have vanishing Caputo–Katugampola derivative for $\alpha > 0$. -/
theorem caputoKatugampolaDeriv_const_eq_zero {α ρ a t : ℝ} (c : ℝ)
    (hα : 0 < α) :
    caputoKatugampolaDeriv α ρ a (fun _ ↦ c) t = 0 := by
  have h0 : katugampolaGammaDeriv ρ (fun _ ↦ c) = 0 := by
    ext s
    simp
  have hit_c : ∀ m : ℕ, 1 ≤ m → katugampolaIteratedDeriv m ρ (fun _ ↦ c) = 0 := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [katugampolaIteratedDeriv_def, Function.iterate_succ_apply,
      ← katugampolaIteratedDeriv_def, h0]
    exact katugampolaIteratedDeriv_zero_fun j ρ
  have hit_c_within : ∀ m : ℕ, 1 ≤ m →
      katugampolaIteratedDerivWithin m (Ici a) ρ (fun _ ↦ c) a = 0 := by
    intro m hm
    have hdiff : ∀ j < m, ∀ s ∈ Ici a,
        DifferentiableAt ℝ (katugampolaIteratedDeriv j ρ (fun _ ↦ c)) s := by
      intro j _ s _
      rcases j with _ | j
      · exact differentiableAt_const c
      · rw [hit_c (j + 1) (Nat.succ_pos j)]
        exact differentiableAt_const 0
    rw [eqOn_katugampolaIteratedDerivWithin_Ici_of_differentiable m hdiff le_rfl,
      hit_c m hm, Pi.zero_apply]
  rw [caputoKatugampolaDeriv_def]
  split_ifs with hfl
  · have hpos : 1 ≤ Nat.floor α := by
      by_contra hlt
      have hfl0 : Nat.floor α = 0 := by omega
      rw [hfl0, Nat.cast_zero] at hfl
      exact hα.ne' hfl
    exact congrFun (hit_c (Nat.floor α) hpos) t
  · rw [caputoKatugampolaDerivOrder_def]
    have heval : ∀ j : ℕ,
        katugampolaIteratedDerivWithin j (Ici a) ρ (fun _ ↦ c) a / (j.factorial : ℝ) =
          if j = 0 then c else 0 := by
      intro j
      rcases j with _ | j
      · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j)),
          hit_c_within (j + 1) (Nat.succ_pos j), zero_div]
    have hrem : (fun s ↦ c -
        ∑ j ∈ Finset.range (Nat.floor α + 1),
          (katugampolaIteratedDerivWithin j (Ici a) ρ (fun _ ↦ c) a /
            (j.factorial : ℝ)) * ((s ^ ρ - a ^ ρ) / ρ) ^ j) = 0 := by
      ext s
      have hsum_eq : ∑ j ∈ Finset.range (Nat.floor α + 1),
          (katugampolaIteratedDerivWithin j (Ici a) ρ (fun _ ↦ c) a /
            (j.factorial : ℝ)) * ((s ^ ρ - a ^ ρ) / ρ) ^ j =
          ∑ j ∈ Finset.range (Nat.floor α + 1),
            if j = 0 then c * ((s ^ ρ - a ^ ρ) / ρ) ^ j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [heval j]
        split_ifs <;> ring
      rw [hsum_eq, Finset.sum_ite_eq' (Finset.range (Nat.floor α + 1)) 0
          (fun j ↦ c * ((s ^ ρ - a ^ ρ) / ρ) ^ j),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h),
        pow_zero, mul_one, sub_self]
      rfl
    have hI0 : katugampolaFracIntegral ((Nat.floor α + 1 : ℕ) - α) ρ a 0 = 0 := by
      ext s; simp [katugampolaFracIntegral_def]
    rw [hrem, katugampolaRLDerivOrder_def, hI0, katugampolaIteratedDeriv_zero_fun, Pi.zero_apply]

/-! ### 5. Counterexamples to Unqualified Boundary Hypotheses in Lemma 2.6 -/

/-- Counterexample showing that **Lemma 2.6, Equation 2**
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:378-382`) does not hold for all
$\delta \in (0, \infty)$ without $\delta > \lceil \alpha \rceil$: at $\alpha = 1/2$, $\delta = 1$,
$\rho = 1$, $a = 1$, and $t = 2$, the left-hand side is ${}^C D_{1^+}^{1/2; 1}(1) = 0$ while the
right-hand side is $\Gamma(1) / \Gamma(1/2) \cdot 1^{-1/2} = 1 / \Gamma(1/2) > 0$. -/
theorem caputoKatugampolaDeriv_scale_rpow_counterexample_delta_one :
    caputoKatugampolaDeriv (1 / 2) 1 1
        (fun s ↦ ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ ((1 : ℝ) - 1)) 2 ≠
      Real.Gamma 1 / Real.Gamma (1 - 1 / 2) *
        ((2 ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ ((1 : ℝ) - 1 / 2 - 1) := by
  have hlhs : caputoKatugampolaDeriv (1 / 2) 1 1
      (fun s ↦ ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ ((1 : ℝ) - 1)) 2 = 0 := by
    have hfun : (fun s : ℝ ↦ ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ ((1 : ℝ) - 1)) =
        fun _ ↦ (1 : ℝ) := by
      ext s
      simp
    rw [hfun]
    exact caputoKatugampolaDeriv_const_eq_zero 1 (by norm_num)
  have hrhs_pos :
      0 < Real.Gamma 1 / Real.Gamma (1 - 1 / 2) *
        ((2 ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ ((1 : ℝ) - 1 / 2 - 1) := by
    have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
    have hG2 : 0 < Real.Gamma (1 - 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hbase : ((2 : ℝ) ^ (1 : ℝ) - (1 : ℝ) ^ (1 : ℝ)) / 1 = 1 := by norm_num
    rw [hG1, hbase, Real.one_rpow, mul_one]
    exact div_pos zero_lt_one hG2
  rw [hlhs]
  exact hrhs_pos.ne

/-- Counterexample showing that **Lemma 2.6, Equation 3**
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:384-388`) fails at $\alpha = 0$ (which is permitted
by the stated hypothesis $\alpha \ge 0$ with $k = 0 < \lfloor 0 \rfloor + 1 = 1$):
${}^C D_{1^+}^{0; 1}(1) = 1 \ne 0$. -/
theorem caputoKatugampolaDeriv_scale_pow_counterexample_alpha_zero :
    caputoKatugampolaDeriv 0 1 1 (fun s ↦ ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ (0 : ℕ)) 2 ≠ 0 := by
  simp

/-- Counterexample showing that **Lemma 2.6, Equation 3**
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:384-387`) and the degree bound
$n = \lfloor \alpha \rfloor + 1$ in **Lemma 3.1**
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:440-456`) fail at integer orders
$\alpha = m \in \mathbb{N}$ for $k = m = \lfloor m \rfloor$: at $\alpha = 1$, $k = 1$, $\rho = 1$,
$a = 1$, $t = 2$, ${}^C D_{1^+}^{1; 1}(t - 1) = 1 \ne 0$. -/
theorem caputoKatugampolaDeriv_scale_pow_counterexample_alpha_one :
    caputoKatugampolaDeriv 1 1 1 (fun s ↦ ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ (1 : ℕ)) 2 ≠ 0 := by
  have h1 : caputoKatugampolaDeriv 1 1 1
      (fun s ↦ ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ (1 : ℕ)) 2 = 1 := by
    have hfun : (fun s : ℝ ↦ ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ (1 : ℕ)) =
        fun s ↦ s - 1 := by
      ext s
      simp
    rw [hfun]
    have hnat : caputoKatugampolaDeriv 1 1 1 (fun s ↦ s - 1) 2 =
        katugampolaIteratedDeriv 1 1 (fun s ↦ s - 1) 2 := by
      simpa using caputoKatugampolaDeriv_natCast 1 1 1 (fun s ↦ s - 1) 2
    rw [hnat, katugampolaIteratedDeriv_one, katugampolaGammaDeriv_def]
    have hd : deriv (fun s : ℝ ↦ s - 1) 2 = 1 := ((hasDerivAt_id (2 : ℝ)).sub_const 1).deriv
    rw [hd, sub_self, Real.rpow_zero, mul_one]
  rw [h1]
  exact one_ne_zero

end Papers.arxiv_1911_08884
