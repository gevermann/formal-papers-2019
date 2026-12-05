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

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev

/-!
# Weighted $L^1$ and Real-to-Complex Bochner–Fourier Spaces on $\mathbb{R}^n$

Weighted $L^{1,\gamma}(\mathbb{R}^n)$ spaces and the unitary real-to-complex Bochner–Plancherel
transform on `EuclideanSpace ℝ (Fin n)`, formalizing Section 2 (Notation, items 4 and 7) of
`main.tex` (`arXiv:1907.09299`).

## Main declarations

* `Papers.arxiv_1907_09299.MemL1Weighted`, `Papers.arxiv_1907_09299.l1WeightedNorm`:
  weighted $L^{1,\gamma}(\mathbb{R}^n)$ membership and norm, equivalence with
  `TauCeti.PDE.MemWeightedL1`, moment integrability, and integral bounds.
* `Papers.arxiv_1907_09299.bochnerPlancherelReal`: unitary $\mathbb{R}$-linear
  Bochner–Plancherel isometry `Lp ℝ 2 volume →ₗᵢ[ℝ] Lp ℂ 2 volume`, Plancherel identities,
  Bochner–Fourier integral agreement, Hermitian symmetry, and $L^1 \to L^\infty$ bound.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`):
  * Section 2, Item 4: `bochnerPlancherelReal`, `bochnerFourier_ofReal_neg`,
    `norm_bochnerFourier_ofReal_le`
  * Section 2, Item 7: `MemL1Weighted`, `l1WeightedNorm`, `memL1Weighted_iff_memWeightedL1`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Topology
open scoped ENNReal Real

namespace Papers.arxiv_1907_09299

/-! ### 1. Weighted $L^1$ Spaces $L^{1,\gamma}(\mathbb{R}^n)$ -/

section WeightedL1

variable {n : ℕ} {γ : ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Membership in $L^{1,\gamma}(\mathbb{R}^n)$: $x \mapsto (1 + \|x\|)^\gamma f(x)$ is
integrable on $\mathbb{R}^n$. -/
def MemL1Weighted (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Integrable (fun x ↦ (1 + ‖x‖) ^ γ * f x) volume

/-- Weighted $L^1$ norm
$\|f\|_{1,\gamma} = \int_{\mathbb{R}^n} (1 + \|x\|)^\gamma |f(x)| \, dx$. -/
def l1WeightedNorm (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ γ * ‖f x‖

/-- Definitional unfolding of `MemL1Weighted`. -/
theorem memL1Weighted_def (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemL1Weighted n γ f ↔ Integrable (fun x ↦ (1 + ‖x‖) ^ γ * f x) volume := by rfl

/-- Definitional characterization of `MemL1Weighted`. -/
@[grind =]
theorem memL1Weighted_iff (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemL1Weighted n γ f ↔ Integrable (fun x ↦ (1 + ‖x‖) ^ γ * f x) volume := by rfl

/-- Definitional unfolding of `l1WeightedNorm`. -/
theorem l1WeightedNorm_def (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    l1WeightedNorm n γ f = ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ γ * ‖f x‖ := by rfl

/-- Pointwise integral formula for `l1WeightedNorm`. -/
@[grind =]
theorem l1WeightedNorm_apply (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    l1WeightedNorm n γ f = ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ γ * ‖f x‖ := by rfl

private lemma one_le_one_add_norm (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ 1 + ‖x‖ :=
  le_add_of_nonneg_right (norm_nonneg x)

private lemma one_add_norm_pos (x : EuclideanSpace ℝ (Fin n)) : 0 < 1 + ‖x‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_norm x)

private lemma continuous_one_add_norm_rpow (n : ℕ) (γ : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ γ) :=
  (continuous_const.add continuous_norm).rpow_const fun x ↦ Or.inl (one_add_norm_pos x).ne'

/-- Nonnegativity of `l1WeightedNorm`. -/
theorem l1WeightedNorm_nonneg (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ l1WeightedNorm n γ f := by
  rw [l1WeightedNorm_def]
  exact integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (one_add_norm_pos x).le γ)
    (norm_nonneg (f x))

/-- The zero function belongs to $L^{1,\gamma}(\mathbb{R}^n)$ for all $\gamma \in \mathbb{R}$. -/
@[simp]
theorem memL1Weighted_zero (n : ℕ) (γ : ℝ) : MemL1Weighted n γ 0 := by simp [memL1Weighted_def]

/-- Any $f \in L^{1,\gamma}(\mathbb{R}^n)$ is almost-everywhere strongly measurable. -/
theorem MemL1Weighted.aestronglyMeasurable (hf : MemL1Weighted n γ f) :
    AEStronglyMeasurable f volume := by
  rw [memL1Weighted_def] at hf
  have heq : f = fun x ↦ ((1 + ‖x‖) ^ γ)⁻¹ * ((1 + ‖x‖) ^ γ * f x) := by
    ext x; field_simp [(Real.rpow_pos_of_pos (one_add_norm_pos x) γ).ne']
  rw [heq]
  exact ((continuous_one_add_norm_rpow n γ).inv₀ fun x ↦
    (Real.rpow_pos_of_pos (one_add_norm_pos x) γ).ne').aestronglyMeasurable.mul
      hf.aestronglyMeasurable

/-- Closure of `MemL1Weighted` under pointwise addition. -/
theorem MemL1Weighted.add (hf : MemL1Weighted n γ f) (hg : MemL1Weighted n γ g) :
    MemL1Weighted n γ (f + g) := by
  rw [memL1Weighted_def] at hf hg ⊢
  exact (hf.add hg).congr (.of_forall fun x ↦ by dsimp only; simp [mul_add])

/-- Closure of `MemL1Weighted` under pointwise negation. -/
theorem MemL1Weighted.neg (hf : MemL1Weighted n γ f) : MemL1Weighted n γ (-f) := by
  rw [memL1Weighted_def] at hf ⊢
  exact hf.neg.congr (.of_forall fun x ↦ by dsimp only; simp)

/-- Closure of `MemL1Weighted` under pointwise subtraction. -/
theorem MemL1Weighted.sub (hf : MemL1Weighted n γ f) (hg : MemL1Weighted n γ g) :
    MemL1Weighted n γ (f - g) := by
  rw [memL1Weighted_def] at hf hg ⊢
  exact (hf.sub hg).congr (.of_forall fun x ↦ by dsimp only; simp [mul_sub])

/-- Closure of `MemL1Weighted` under scalar multiplication by $\mathbb{R}$. -/
theorem MemL1Weighted.smul (c : ℝ) (hf : MemL1Weighted n γ f) : MemL1Weighted n γ (c • f) := by
  rw [memL1Weighted_def] at hf ⊢
  exact (hf.const_mul c).congr (.of_forall fun x ↦ by
    dsimp only; rw [Pi.smul_apply, smul_eq_mul, mul_left_comm])

/-- Invariance of `MemL1Weighted` under Lebesgue almost-everywhere equality. -/
theorem MemL1Weighted.congr_ae (hf : MemL1Weighted n γ f) (h : f =ᵐ[volume] g) :
    MemL1Weighted n γ g := by
  rw [memL1Weighted_def] at hf ⊢; exact hf.congr (h.mono fun x hx ↦ by simp [hx])

/-- For $f \in L^{1,\gamma}(\mathbb{R}^n)$, $x \mapsto (1 + \|x\|)^\gamma \|f(x)\|$ is
integrable. -/
theorem MemL1Weighted.integrable_norm_weight (hf : MemL1Weighted n γ f) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ γ * ‖f x‖) volume := by
  rw [memL1Weighted_def] at hf
  refine hf.norm.congr (.of_forall fun x ↦ ?_)
  dsimp only; rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (one_add_norm_pos x).le γ)]

/-- For $f \in L^{1,\gamma}(\mathbb{R}^n)$, $x \mapsto (1 + \|x\|)^\gamma \|(f(x) : \mathbb{C})\|$
is integrable. -/
theorem MemL1Weighted.integrable_rpow_mul_norm_ofReal (hf : MemL1Weighted n γ f) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ γ * ‖(f x : ℂ)‖) volume :=
  hf.integrable_norm_weight.congr (.of_forall fun x ↦ by dsimp only; rw [Complex.norm_real])

/-- The weighted $L^1$ norm of the zero function is $0$. -/
@[simp] theorem l1WeightedNorm_zero (n : ℕ) (γ : ℝ) : l1WeightedNorm n γ 0 = 0 := by
  simp [l1WeightedNorm_apply]

/-- Negating a function preserves `l1WeightedNorm`. -/
@[simp] theorem l1WeightedNorm_neg (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    l1WeightedNorm n γ (-f) = l1WeightedNorm n γ f := by simp [l1WeightedNorm_apply]

/-- Positive homogeneity of `l1WeightedNorm` under real scalar multiplication. -/
@[simp] theorem l1WeightedNorm_smul (n : ℕ) (γ c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    l1WeightedNorm n γ (c • f) = |c| * l1WeightedNorm n γ f := by
  rw [l1WeightedNorm_def, l1WeightedNorm_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]; ring

/-- Triangle inequality for `l1WeightedNorm` on `MemL1Weighted`. -/
theorem l1WeightedNorm_add_le (hf : MemL1Weighted n γ f) (hg : MemL1Weighted n γ g) :
    l1WeightedNorm n γ (f + g) ≤ l1WeightedNorm n γ f + l1WeightedNorm n γ g := by
  rw [l1WeightedNorm_def, l1WeightedNorm_def, l1WeightedNorm_def,
    ← integral_add hf.integrable_norm_weight hg.integrable_norm_weight]
  refine integral_mono (hf.add hg).integrable_norm_weight
    (hf.integrable_norm_weight.add hg.integrable_norm_weight) fun x ↦ ?_
  rw [Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x))
    (Real.rpow_nonneg (one_add_norm_pos x).le γ)

/-- Invariance of `l1WeightedNorm` under Lebesgue almost-everywhere equality. -/
theorem l1WeightedNorm_congr_ae (h : f =ᵐ[volume] g) :
    l1WeightedNorm n γ f = l1WeightedNorm n γ g := by
  rw [l1WeightedNorm_def, l1WeightedNorm_def]
  exact integral_congr_ae (h.mono fun x hx ↦ by simp [hx])

/-- Monotonicity of `MemL1Weighted` in the weight exponent. -/
theorem MemL1Weighted.mono {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (hf : MemL1Weighted n γ₂ f) :
    MemL1Weighted n γ₁ f := by
  rw [memL1Weighted_def]
  refine hf.integrable_norm_weight.mono'
    (((continuous_one_add_norm_rpow n γ₁).aestronglyMeasurable).mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (one_add_norm_pos x).le γ₁)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) hγ) (norm_nonneg (f x))

/-- Monotonicity of `l1WeightedNorm` in the weight exponent on `MemL1Weighted`. -/
theorem l1WeightedNorm_mono {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (hf : MemL1Weighted n γ₂ f) :
    l1WeightedNorm n γ₁ f ≤ l1WeightedNorm n γ₂ f := by
  rw [l1WeightedNorm_def, l1WeightedNorm_def]
  refine integral_mono (hf.mono hγ).integrable_norm_weight hf.integrable_norm_weight fun x ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) hγ) (norm_nonneg (f x))

/-- Every $f \in L^{1,\gamma}(\mathbb{R}^n)$ with $\gamma \ge 0$ is integrable. -/
theorem MemL1Weighted.integrable (hγ : 0 ≤ γ) (hf : MemL1Weighted n γ f) :
    Integrable f volume := by
  have h0 := (memL1Weighted_iff n 0 f).1 (hf.mono hγ); simpa using h0

/-- At $\gamma = 0$, `l1WeightedNorm` equals $\int_{\mathbb{R}^n} |f(x)| \, dx$. -/
theorem l1WeightedNorm_zero_eq (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    l1WeightedNorm n 0 f = ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ := by simp [l1WeightedNorm_apply]

/-- Lower comparison: $\langle v \rangle \le 1 + \|v\|$. -/
theorem japaneseBracket_le_one_add_norm (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.japaneseBracket v ≤ 1 + ‖v‖ := by
  rw [TauCeti.PDE.japaneseBracket_apply, Real.sqrt_le_iff]
  have hnorm : 0 ≤ ‖v‖ := norm_nonneg v
  exact ⟨by positivity, by nlinarith⟩

/-- Upper comparison: $1 + \|v\| \le \sqrt{2}\, \langle v \rangle$. -/
theorem one_add_norm_le_sqrt_two_mul_japaneseBracket (v : EuclideanSpace ℝ (Fin n)) :
    1 + ‖v‖ ≤ Real.sqrt 2 * TauCeti.PDE.japaneseBracket v := by
  rw [TauCeti.PDE.japaneseBracket_apply, ← Real.sqrt_mul zero_le_two (1 + ‖v‖ ^ 2)]
  refine (Real.sqrt_sq (one_add_norm_pos v).le).symm.trans_le (Real.sqrt_le_sqrt ?_)
  have hsq : 0 ≤ (1 - ‖v‖) ^ 2 := sq_nonneg _; linarith

private lemma japaneseBracket_rpow_le_one_add_norm (γ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.japaneseBracket v ^ γ ≤ max 1 ((Real.sqrt 2) ^ (-γ)) * (1 + ‖v‖) ^ γ := by
  have hj := TauCeti.PDE.japaneseBracket_pos v
  have hr := Real.rpow_nonneg (one_add_norm_pos v).le γ
  rcases le_or_gt 0 γ with hγ | hγ
  · calc TauCeti.PDE.japaneseBracket v ^ γ
        ≤ (1 + ‖v‖) ^ γ := Real.rpow_le_rpow hj.le (japaneseBracket_le_one_add_norm v) hγ
      _ = 1 * (1 + ‖v‖) ^ γ := (one_mul _).symm
      _ ≤ max 1 ((Real.sqrt 2) ^ (-γ)) * (1 + ‖v‖) ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hr
  · have h1 : (Real.sqrt 2 * TauCeti.PDE.japaneseBracket v) ^ γ ≤ (1 + ‖v‖) ^ γ :=
      Real.rpow_le_rpow_of_nonpos (one_add_norm_pos v)
        (one_add_norm_le_sqrt_two_mul_japaneseBracket v) hγ.le
    rw [Real.mul_rpow (Real.sqrt_nonneg 2) hj.le] at h1
    have h2 : TauCeti.PDE.japaneseBracket v ^ γ ≤ (Real.sqrt 2) ^ (-γ) * (1 + ‖v‖) ^ γ := by
      rw [Real.rpow_neg (Real.sqrt_nonneg 2)]
      exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by positivity) γ)).2 h1
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)

private lemma one_add_norm_rpow_le_japaneseBracket (γ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖v‖) ^ γ ≤ max 1 ((Real.sqrt 2) ^ γ) * TauCeti.PDE.japaneseBracket v ^ γ := by
  have hj := TauCeti.PDE.japaneseBracket_pos v
  rcases le_or_gt 0 γ with hγ | hγ
  · calc (1 + ‖v‖) ^ γ
        ≤ (Real.sqrt 2 * TauCeti.PDE.japaneseBracket v) ^ γ :=
          Real.rpow_le_rpow (one_add_norm_pos v).le
            (one_add_norm_le_sqrt_two_mul_japaneseBracket v) hγ
      _ = (Real.sqrt 2) ^ γ * TauCeti.PDE.japaneseBracket v ^ γ :=
          Real.mul_rpow (Real.sqrt_nonneg 2) hj.le
      _ ≤ max 1 ((Real.sqrt 2) ^ γ) * TauCeti.PDE.japaneseBracket v ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj.le γ)
  · calc (1 + ‖v‖) ^ γ ≤ TauCeti.PDE.japaneseBracket v ^ γ :=
        Real.rpow_le_rpow_of_nonpos hj (japaneseBracket_le_one_add_norm v) hγ.le
      _ = 1 * TauCeti.PDE.japaneseBracket v ^ γ := (one_mul _).symm
      _ ≤ max 1 ((Real.sqrt 2) ^ γ) * TauCeti.PDE.japaneseBracket v ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hj.le γ)

/-- Exact equivalence between `MemL1Weighted` and `TauCeti.PDE.MemWeightedL1`
for all $\gamma \in \mathbb{R}$. -/
theorem memL1Weighted_iff_memWeightedL1 (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemL1Weighted n γ f ↔ TauCeti.PDE.MemWeightedL1 γ f := by
  rw [memL1Weighted_def, TauCeti.PDE.memWeightedL1_iff]
  constructor
  · intro hf
    have hmeas : AEStronglyMeasurable (fun v ↦ TauCeti.PDE.japaneseBracket v ^ γ * f v) volume :=
      ((TauCeti.PDE.continuous_japaneseBracket_rpow γ).aestronglyMeasurable).mul
        ((memL1Weighted_iff n γ f).2 hf).aestronglyMeasurable
    refine ((((memL1Weighted_iff n γ f).2 hf).integrable_norm_weight).const_mul
      (max 1 ((Real.sqrt 2) ^ (-γ)))).mono' hmeas (.of_forall fun v ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg v) γ),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (japaneseBracket_rpow_le_one_add_norm γ v) (norm_nonneg (f v))
  · intro hf
    have hf_meas : AEStronglyMeasurable f volume := by
      have heq : f = fun v ↦ (TauCeti.PDE.japaneseBracket v ^ γ)⁻¹ *
          (TauCeti.PDE.japaneseBracket v ^ γ * f v) := by
        ext v
        exact (inv_mul_cancel_left₀
          (Real.rpow_pos_of_pos (TauCeti.PDE.japaneseBracket_pos v) γ).ne' _).symm
      rw [heq]
      exact ((TauCeti.PDE.continuous_japaneseBracket_rpow γ).inv₀ fun v ↦
        (Real.rpow_pos_of_pos (TauCeti.PDE.japaneseBracket_pos v) γ).ne').aestronglyMeasurable.mul
          hf.aestronglyMeasurable
    refine (hf.norm.const_mul (max 1 ((Real.sqrt 2) ^ γ))).mono'
      (((continuous_one_add_norm_rpow n γ).aestronglyMeasurable).mul hf_meas)
      (.of_forall fun v ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (one_add_norm_pos v).le γ),
      Real.norm_of_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg v) γ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_add_norm_rpow_le_japaneseBracket γ v) (norm_nonneg (f v))

private lemma integrable_mul_of_memL1Weighted (hf : MemL1Weighted n γ f)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_bound : ∀ x, |g x| ≤ (1 + ‖x‖) ^ γ) :
    Integrable (fun x ↦ g x * f x) volume := by
  refine hf.integrable_norm_weight.mono' (hg_meas.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hg_bound x) (norm_nonneg (f x))

private lemma norm_pow_le_one_add_norm_rpow {s : ℝ} (hs : 0 ≤ s) (hsγ : s ≤ γ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ^ s ≤ (1 + ‖x‖) ^ γ :=
  (Real.rpow_le_rpow (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) hs).trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) hsγ)

private lemma abs_coord_le_one_add_norm_rpow (hγ : 1 ≤ γ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : |x j| ≤ (1 + ‖x‖) ^ γ := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x j).trans
    (by simpa using norm_pow_le_one_add_norm_rpow zero_le_one hγ x)

private lemma abs_sq_coord_le_one_add_norm_rpow (hγ : 2 ≤ γ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : |x j ^ 2| ≤ (1 + ‖x‖) ^ γ := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (x j), ← Real.norm_eq_abs, ← Real.rpow_two ‖x j‖]
  exact (Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le x j) two_pos.le).trans
    (norm_pow_le_one_add_norm_rpow two_pos.le hγ x)

/-- Moment integrability for radial powers: if $0 \le s \le \gamma$ and
$f \in L^{1,\gamma}(\mathbb{R}^n)$, then $x \mapsto \|x\|^s f(x)$ is integrable. -/
theorem integrable_norm_rpow_mul_of_memL1Weighted {s : ℝ} (hs : 0 ≤ s) (hsγ : s ≤ γ)
    (hf : MemL1Weighted n γ f) : Integrable (fun x ↦ ‖x‖ ^ s * f x) volume :=
  integrable_mul_of_memL1Weighted hf (continuous_norm.measurable.pow_const s).aestronglyMeasurable
    fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]
      exact norm_pow_le_one_add_norm_rpow hs hsγ x

/-- First-moment coordinate integrability: if $\gamma \ge 1$ and $f \in L^{1,\gamma}(\mathbb{R}^n)$,
then $x \mapsto x_j f(x)$ is integrable for every $j \in \mathrm{Fin}\,n$. -/
theorem integrable_coord_mul_of_memL1Weighted (hγ : 1 ≤ γ) (hf : MemL1Weighted n γ f)
    (j : Fin n) : Integrable (fun x ↦ x j * f x) volume :=
  integrable_mul_of_memL1Weighted hf
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).aestronglyMeasurable
    fun x ↦ abs_coord_le_one_add_norm_rpow hγ x j

/-- Second-moment diagonal coordinate integrability: if $\gamma \ge 2$ and
$f \in L^{1,\gamma}(\mathbb{R}^n)$, then $x \mapsto x_j^2 f(x)$ is integrable. -/
theorem integrable_sq_coord_mul_of_memL1Weighted (hγ : 2 ≤ γ) (hf : MemL1Weighted n γ f)
    (j : Fin n) : Integrable (fun x ↦ x j ^ 2 * f x) volume :=
  integrable_mul_of_memL1Weighted hf
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).pow 2).aestronglyMeasurable
    fun x ↦ abs_sq_coord_le_one_add_norm_rpow hγ x j

/-- Second-moment mixed coordinate integrability: if $\gamma \ge 2$ and
$f \in L^{1,\gamma}(\mathbb{R}^n)$, then $x \mapsto x_i x_j f(x)$ is integrable. -/
theorem integrable_coord_coord_mul_of_memL1Weighted (hγ : 2 ≤ γ) (hf : MemL1Weighted n γ f)
    (i j : Fin n) : Integrable (fun x ↦ x i * x j * f x) volume :=
  integrable_mul_of_memL1Weighted hf
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).mul
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)).aestronglyMeasurable fun x ↦ by
      rw [← Real.norm_eq_abs, norm_mul]
      calc ‖x i‖ * ‖x j‖
          ≤ ‖x‖ * ‖x‖ := mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j)
            (norm_nonneg _) (norm_nonneg _)
        _ = ‖x‖ ^ (2 : ℝ) := by rw [← sq]; exact (Real.rpow_natCast ‖x‖ 2).symm
        _ ≤ (1 + ‖x‖) ^ γ := norm_pow_le_one_add_norm_rpow two_pos.le hγ x

/-- Multi-index monomial moment integrability: if $\sum_j \alpha_j \le \gamma$ and
$f \in L^{1,\gamma}(\mathbb{R}^n)$, then $x \mapsto \left(\prod_j x_j^{\alpha_j}\right) f(x)$ is
integrable. -/
theorem integrable_prod_pow_mul_of_memL1Weighted {α : Fin n → ℕ}
    (hα : ((∑ j, α j : ℕ) : ℝ) ≤ γ) (hf : MemL1Weighted n γ f) :
    Integrable (fun x ↦ (∏ j, x j ^ α j) * f x) volume :=
  integrable_mul_of_memL1Weighted hf (by fun_prop) fun x ↦ by
    rw [← Real.norm_eq_abs, norm_prod]
    calc ∏ j, ‖x j ^ α j‖
        ≤ ∏ j, ‖x‖ ^ α j := by
          gcongr with j _
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x j) _
      _ = ‖x‖ ^ (∑ j, α j) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = ‖x‖ ^ ((∑ j, α j : ℕ) : ℝ) := (Real.rpow_natCast ‖x‖ _).symm
      _ ≤ (1 + ‖x‖) ^ γ := norm_pow_le_one_add_norm_rpow (Nat.cast_nonneg _) hα x

/-- General weighted integral bound: if $f \in L^{1,\gamma}(\mathbb{R}^n)$ and $g$ is
almost-everywhere strongly measurable with $|g(x)| \le (1 + \|x\|)^\gamma$, then
$\left|\int_{\mathbb{R}^n} g(x) f(x)\,dx\right| \le \|f\|_{1,\gamma}$. -/
theorem abs_integral_mul_le_l1WeightedNorm (hf : MemL1Weighted n γ f)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_bound : ∀ x, |g x| ≤ (1 + ‖x‖) ^ γ) :
    |∫ x : EuclideanSpace ℝ (Fin n), g x * f x| ≤ l1WeightedNorm n γ f := by
  have hint := integrable_mul_of_memL1Weighted hf hg_meas hg_bound
  have h1 : |∫ x, g x * f x| ≤ ∫ x, ‖g x * f x‖ := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
  have h2 : ∫ x, ‖g x * f x‖ ≤ l1WeightedNorm n γ f := by
    rw [l1WeightedNorm_def]
    refine integral_mono hint.norm hf.integrable_norm_weight fun x ↦ ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hg_bound x) (norm_nonneg (f x))
  exact h1.trans h2

/-- Total-integral bound by `l1WeightedNorm` for $\gamma \ge 0$. -/
theorem abs_integral_le_l1WeightedNorm (hγ : 0 ≤ γ) (hf : MemL1Weighted n γ f) :
    |∫ x : EuclideanSpace ℝ (Fin n), f x| ≤ l1WeightedNorm n γ f := by
  have h := abs_integral_mul_le_l1WeightedNorm hf continuous_const.aestronglyMeasurable
    fun x ↦ by rw [abs_one]; exact Real.one_le_rpow (one_le_one_add_norm x) hγ
  simpa only [one_mul] using h

/-- First-moment coordinate integral bound by `l1WeightedNorm` when $\gamma \ge 1$. -/
theorem abs_integral_coord_mul_le_l1WeightedNorm (hγ : 1 ≤ γ) (hf : MemL1Weighted n γ f)
    (j : Fin n) : |∫ x : EuclideanSpace ℝ (Fin n), x j * f x| ≤ l1WeightedNorm n γ f :=
  abs_integral_mul_le_l1WeightedNorm hf
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).aestronglyMeasurable
    fun x ↦ abs_coord_le_one_add_norm_rpow hγ x j

/-- Second-moment diagonal coordinate integral bound by `l1WeightedNorm` when $\gamma \ge 2$. -/
theorem abs_integral_sq_coord_mul_le_l1WeightedNorm (hγ : 2 ≤ γ) (hf : MemL1Weighted n γ f)
    (j : Fin n) : |∫ x : EuclideanSpace ℝ (Fin n), x j ^ 2 * f x| ≤ l1WeightedNorm n γ f :=
  abs_integral_mul_le_l1WeightedNorm hf
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).pow 2).aestronglyMeasurable
    fun x ↦ abs_sq_coord_le_one_add_norm_rpow hγ x j

end WeightedL1

/-! ### 2. Real-to-Complex Bochner–Plancherel Transform and Real $L^2(\mathbb{R}^n)$ -/

section RealBochnerPlancherel

private lemma norm_ofRealCLM_compLp {E : Type*} [MeasurableSpace E]
    {p : ℝ≥0∞} {μ : Measure E} (f : Lp ℝ p μ) : ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  have hm : AEStronglyMeasurable (fun x ↦ Complex.ofRealCLM (f x)) μ :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  exact (eLpNorm_congr_ae (Complex.ofRealCLM.coeFn_compLp f)).trans
    (eLpNorm_congr_norm_ae hm (Lp.aestronglyMeasurable f)
      (.of_forall fun x ↦ by simp [Complex.ofRealCLM_apply]))

/-- Unitary $\mathbb{R}$-linear Bochner–Plancherel transform sending a real $L^2(\mathbb{R}^n)$
function to its complex Bochner–Fourier transform in $L^2(\mathbb{R}^n; \mathbb{C})$. -/
def bochnerPlancherelReal (n : ℕ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →ₗᵢ[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toLinearMap :=
    ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).toLinearEquiv.restrictScalars
      ℝ).toLinearMap ∘ₗ Complex.ofRealCLM.compLpₗ 2 volume
  norm_map' f := by
    change ‖Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      (Complex.ofRealCLM.compLp f)‖ = ‖f‖
    rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealCLM_compLp]

/-- Definitional unfolding of `bochnerPlancherelReal`. -/
theorem bochnerPlancherelReal_def (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    bochnerPlancherelReal n f =
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ (Complex.ofRealCLM.compLp f) := by
  rfl

/-- Plancherel isometry for `bochnerPlancherelReal`:
$\|\widehat{f}\|_{L^2} = \|f\|_{L^2}$. -/
theorem norm_bochnerPlancherelReal (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖bochnerPlancherelReal n f‖ = ‖f‖ :=
  (bochnerPlancherelReal n).norm_map f

private lemma norm_sq_eq_integral_norm_sq {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {μ : Measure E}
    (f : Lp F 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (.of_forall fun x ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

/-- Squared $L^2$ Plancherel identity for `bochnerPlancherelReal`:
$\|f\|_{L^2}^2 = \int_{\mathbb{R}^n} |\widehat{f}(\xi)|^2 \, d\xi$. -/
theorem norm_sq_eq_integral_bochnerPlancherelReal (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖f‖ ^ 2 = ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(bochnerPlancherelReal n f) ξ‖ ^ 2 := by
  rw [← norm_bochnerPlancherelReal n f, norm_sq_eq_integral_norm_sq]

/-- On $L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$, `bochnerPlancherelReal` agrees
almost everywhere with the pointwise Bochner–Fourier integral. -/
theorem coeFn_bochnerPlancherelReal_of_integrable {n : ℕ}
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hu : Integrable (⇑u) volume) :
    (⇑(bochnerPlancherelReal n u) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      bochnerFourier (fun x ↦ (u x : ℂ)) := by
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (u x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hu
  have hf₂ : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (u x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp u)
  have htoLp : hf₂.toLp (fun x ↦ (u x : ℂ)) = Complex.ofRealCLM.compLp u := by
    ext1
    filter_upwards [hf₂.coeFn_toLp, Complex.ofRealCLM.coeFn_compLp u] with x h1 h2
    rw [h1, h2, Complex.ofRealCLM_apply]
  rw [bochnerPlancherelReal_def, ← htoLp]
  exact hf_int.coeFn_bochnerPlancherelEquiv_toLp hf₂

/-- On $L^{1,\gamma}(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$ with $\gamma \ge 0$,
`bochnerPlancherelReal` agrees almost everywhere with the Bochner–Fourier integral. -/
theorem coeFn_bochnerPlancherelReal_of_memL1Weighted {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : MemL1Weighted n γ (⇑u)) :
    (⇑(bochnerPlancherelReal n u) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      bochnerFourier (fun x ↦ (u x : ℂ)) :=
  coeFn_bochnerPlancherelReal_of_integrable (hu.integrable hγ)

/-- Hermitian symmetry of the pointwise Bochner–Fourier transform of a real-valued function:
$\widehat{u}(-\xi) = \overline{\widehat{u}(\xi)}$. -/
theorem bochnerFourier_ofReal_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    bochnerFourier (fun x ↦ (u x : ℂ)) (-ξ) =
      starRingEnd ℂ (bochnerFourier (fun x ↦ (u x : ℂ)) ξ) := by
  rw [bochnerFourier_def, bochnerFourier_def, Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp [inner_neg_right, Complex.conj_ofReal]

/-- Global $L^2$ Hermitian symmetry of `bochnerPlancherelReal`:
for every $u \in L^2(\mathbb{R}^n)$, $\widehat{u}(-\xi) = \overline{\widehat{u}(\xi)}$ for
almost every $\xi \in \mathbb{R}^n$. -/
theorem bochnerPlancherelReal_neg_ae {n : ℕ}
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (bochnerPlancherelReal n u) (-ξ)) =ᵐ[volume]
      fun ξ ↦ starRingEnd ℂ ((bochnerPlancherelReal n u) ξ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let D := (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).toContinuousLinearEquiv
  let C : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
  let P : Lp ℝ 2 (volume : Measure E) → Prop := fun v ↦
    D (bochnerPlancherelReal n v) = C (bochnerPlancherelReal n v)
  have hP : P u := by
    refine DenseRange.induction_on (p := P)
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top) u
      (isClosed_eq (D.continuous.comp (bochnerPlancherelReal n).continuous)
        (C.continuous.comp (bochnerPlancherelReal n).continuous)) fun φ ↦ ?_
    ext1
    have hφ_int : Integrable (⇑(φ.toLp 2 (volume : Measure E))) volume :=
      (φ.integrable (μ := volume)).congr (φ.coeFn_toLp 2 volume).symm
    have h1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
      (bochnerPlancherelReal n (φ.toLp 2 volume))
    have h2 := Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
      (bochnerPlancherelReal n (φ.toLp 2 volume))
    have hF := coeFn_bochnerPlancherelReal_of_integrable hφ_int
    have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (-1 : ℝ) • ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num)
    filter_upwards [h1, h2, hF, hqmp.ae_eq_comp hF] with ξ h1ξ h2ξ hFξ hF_negξ
    have hsc : (|(-1 : ℝ)| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) = 1 := by simp
    change (⇑(Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      (bochnerPlancherelReal n (φ.toLp 2 volume)))) ξ =
      (⇑(C (bochnerPlancherelReal n (φ.toLp 2 volume)))) ξ
    rw [h1ξ, hsc, one_smul, h2ξ, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    dsimp only [Function.comp_apply] at hF_negξ
    rw [hF_negξ, neg_one_smul, hFξ]
    exact bochnerFourier_ofReal_neg (⇑(φ.toLp 2 volume)) ξ
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (bochnerPlancherelReal n u)
  have h2 := Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
    (bochnerPlancherelReal n u)
  have hcoe : (⇑(D (bochnerPlancherelReal n u)) : E → ℂ) =
      ⇑(C (bochnerPlancherelReal n u)) := congrArg (fun g : Lp ℂ 2 volume ↦ (⇑g : E → ℂ)) hP
  filter_upwards [h1, h2] with ξ h1ξ h2ξ
  have hsc : (|(-1 : ℝ)| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) = 1 := by simp
  have hξ := congrFun hcoe ξ
  change (⇑(Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
    (bochnerPlancherelReal n u))) ξ = (⇑(C (bochnerPlancherelReal n u))) ξ at hξ
  rw [h1ξ, hsc, one_smul, neg_one_smul, h2ξ, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply] at hξ
  exact hξ

/-- Pointwise $L^1 \to L^\infty$ bound for the Bochner–Fourier transform of a real-valued function:
$\|\widehat{u}(\xi)\| \le (2\pi)^{-n/2} \int_{\mathbb{R}^n} |u(x)| \, dx$. -/
theorem norm_bochnerFourier_ofReal_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖bochnerFourier (fun x ↦ (u x : ℂ)) ξ‖ ≤
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin n), ‖u x‖ := by
  rw [bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  refine (Real.norm_fourier_le_integral_norm (fun x ↦ (u x : ℂ)) ((2 * Real.pi)⁻¹ • ξ)).trans_eq
    ?_
  congr 1; ext x; exact Complex.norm_real (u x)

/-- Pointwise $L^\infty$ bound on the Bochner–Fourier transform in terms of `l1WeightedNorm`
for $\gamma \ge 0$. -/
theorem norm_bochnerFourier_ofReal_le_l1WeightedNorm {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL1Weighted n γ u)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖bochnerFourier (fun x ↦ (u x : ℂ)) ξ‖ ≤
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n γ u := by
  refine (norm_bochnerFourier_ofReal_le u ξ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  rw [← l1WeightedNorm_zero_eq]; exact l1WeightedNorm_mono hγ hu

end RealBochnerPlancherel

end Papers.arxiv_1907_09299
