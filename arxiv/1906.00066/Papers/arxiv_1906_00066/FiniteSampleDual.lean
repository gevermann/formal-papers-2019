module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.ChernoffAndKL
public import Papers.arxiv_1906_00066.DualBounds
public import Papers.arxiv_1906_00066.DualErrorBounds
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Sample Rademacher Uniform Convergence (Lemma 10)

This module formalizes the finite-sample Rademacher uniform convergence machinery of
`arXiv:1906.00066v3` / JMLR 22 (2021) Section 5 (`20-1143.tex`):

- **Rademacher contraction over $\ell_1$ balls**: a reusable Ledoux–Talagrand + Massart +
  McDiarmid finite-sample uniform deviation inequality for coordinatewise-Lipschitz compositions
  `z ↦ ψ z (∑ j, lam j * f z j)` over `l1ClosedBall R`.
- **Lemma 10 (`lem:dualConsistency1`, `20-1143.tex:759-765`)**: finite-sample Rademacher uniform
  convergence bound `Ḡ * (4 √(2 log(2L)/n) + √(2 log(2/δ)/n))` for both MSP and GEO dual
  objectives over `l1ClosedBall R` (and specifically `Λ₀ = l1ClosedBall (log 2 / ε)`).

Lemmas 11–12 and Theorem 6 (`thm:dualConsistency`) build on this module in
`Papers.arxiv_1906_00066.DualConsistencyFiniteSample`.

## Main declarations

- `Papers.arxiv_1906_00066.measureReal_inter_ge_of_ge`: union bound for two high-probability events.
- `Papers.arxiv_1906_00066.absEmpiricalRademacherComplexity_comp_l1Ball_le`,
  `Papers.arxiv_1906_00066.measureReal_empiricalSupDiscrepancy_comp_l1Ball_le_ge`:
  general finite-sample Rademacher contraction and PAC bound over $\ell_1$ balls.
- `Papers.arxiv_1906_00066.lem_dualConsistency1_general`,
  `Papers.arxiv_1906_00066.lem_dualConsistency1_msp`,
  `Papers.arxiv_1906_00066.lem_dualConsistency1_geo`: Lemma 10 (`lem:dualConsistency1`).

## Source correspondence

Corresponds to `arXiv:1906.00066v3` / JMLR 22 (2021) (`20-1143.tex` Section 5.4 Lemma
`lem:dualConsistency1` and Appendix `sec:consistency:dualProofs`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### Reusable Probability and Rademacher Helpers -/
section RademacherContraction

/-- Two-event union bound in lower-tail probability form (only `A` needs to be measurable,
via Carathéodory splitting of `B`). -/
theorem measureReal_inter_ge_of_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} {a b : ℝ} (hA_meas : MeasurableSet A)
    (hA : 1 - a ≤ μ.real A) (hB : 1 - b ≤ μ.real B) :
    1 - a - b ≤ μ.real (A ∩ B) := by
  have hsplit : μ.real (B ∩ A) + μ.real (B \ A) = μ.real B := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      measure_inter_add_sdiff B hA_meas]
  have hdiff_le : μ.real (B \ A) ≤ μ.real Aᶜ :=
    measureReal_mono fun _ h ↦ h.2
  have hcompl_A : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA_meas
  rw [Set.inter_comm]
  linarith

/-- Finite intersection probability lower bound from individual failure probabilities. -/
theorem measureReal_iInter_ge_one_sub_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ι → Set Ω) (δ : ι → ℝ)
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE : ∀ i, 1 - δ i ≤ μ.real (E i)) :
    1 - ∑ i : ι, δ i ≤ μ.real (⋂ i : ι, E i) := by
  have hcompl : ∀ i : ι, μ.real (E i)ᶜ ≤ δ i := fun i ↦ by
    have h1 : μ.real (E i)ᶜ = 1 - μ.real (E i) := probReal_compl_eq_one_sub (hE_meas i)
    linarith [hE i]
  have hun : (Set.univ : Set Ω) ⊆ (⋂ i : ι, E i) ∪ (⋃ i : ι, (E i)ᶜ) := fun ω _ ↦ by
    by_cases h : ∀ i, ω ∈ E i
    · exact Or.inl (Set.mem_iInter.mpr h)
    · push Not at h; obtain ⟨i, hi⟩ := h; exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have h_union : μ.real (⋃ i : ι, (E i)ᶜ) ≤ ∑ i : ι, μ.real (E i)ᶜ := by
    have h1 : μ (⋃ i : ι, (E i)ᶜ) ≤ ∑ i : ι, μ (E i)ᶜ := by
      calc μ (⋃ i : ι, (E i)ᶜ)
          ≤ ∑' i : ι, μ (E i)ᶜ := measure_iUnion_le _
        _ = ∑ i : ι, μ (E i)ᶜ := tsum_fintype _
    rw [measureReal_def]
    calc (μ (⋃ i : ι, (E i)ᶜ)).toReal
        ≤ (∑ i : ι, μ (E i)ᶜ).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ _) h1
      _ = ∑ i : ι, μ.real (E i)ᶜ := by
          rw [ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _]; rfl
  have htot : 1 ≤ μ.real (⋂ i : ι, E i) + ∑ i : ι, δ i := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real ((⋂ i : ι, E i) ∪ (⋃ i : ι, (E i)ᶜ)) := measureReal_mono hun
      _ ≤ μ.real (⋂ i : ι, E i) + μ.real (⋃ i : ι, (E i)ᶜ) := measureReal_union_le _ _
      _ ≤ μ.real (⋂ i : ι, E i) + ∑ i : ι, μ.real (E i)ᶜ := add_le_add le_rfl h_union
      _ ≤ μ.real (⋂ i : ι, E i) + ∑ i : ι, δ i :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hcompl i)
  linarith

/-- Fubini lift of a slicewise probability lower bound to a product probability measure. -/
theorem measureReal_prod_ge_of_slice {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    {S : Set (Ω₁ × Ω₂)} (hS : MeasurableSet S) {p : ℝ} (hp : 0 ≤ p)
    (hslice : ∀ ω₁ : Ω₁, p ≤ ν.real (Prod.mk ω₁ ⁻¹' S)) :
    p ≤ (μ.prod ν).real S := by
  have hle : ENNReal.ofReal p ≤ (μ.prod ν) S := by
    rw [Measure.prod_apply hS]
    calc ENNReal.ofReal p
        = ∫⁻ _ : Ω₁, ENNReal.ofReal p ∂μ := by simp
      _ ≤ ∫⁻ ω₁ : Ω₁, ν (Prod.mk ω₁ ⁻¹' S) ∂μ := lintegral_mono fun ω₁ ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
          exact ENNReal.ofReal_le_ofReal (hslice ω₁)
  rw [measureReal_def]
  exact (ENNReal.toReal_ofReal hp).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top (μ.prod ν) S) hle)

private lemma expect_sign_mul_sign {n : ℕ} (i j : Fin n) :
    (𝔼 ε : Fin n → ℤˣ, (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ))) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hpt : ∀ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp_rw [hpt]
    exact Finset.expect_const Finset.univ_nonempty (1 : ℝ)
  · simp only [hij, ↓reduceIte]
    let flip : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε i (-ε i)
        invFun := fun ε ↦ Function.update ε i (-ε i)
        left_inv := fun ε ↦ by
          ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε ↦ by
          ext k; by_cases hk : k = i <;> simp [hk] }
    have heq : (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
        -(𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
      rw [← Finset.expect_neg_distrib]
      refine Fintype.expect_equiv flip _ _ fun ε ↦ ?_
      have hji : j ≠ i := Ne.symm hij
      simp [flip, hji]
    linarith

/-- Khintchine $L^1$–$L^2$ offset bound: for any $c \in [-B, B]^n$,
$\mathbb{E}_\varepsilon |n^{-1} \sum_{i=1}^n \varepsilon_i c_i| \le B / \sqrt{n}$. -/
theorem expect_abs_rademacher_weighted_sum_le {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    (c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ B) :
    (𝔼 ε : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|) ≤ B / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_exp : (𝔼 ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i) ^ 2) =
      ∑ i : Fin n, (c i) ^ 2 := by
    have hexpand : ∀ ε : Fin n → ℤˣ,
        (∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * (c i * c j) := fun ε ↦ by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexpand, Finset.expect_sum_comm, ← Finset.expect_mul, expect_sign_mul_sign]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  have hcs : (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|) ^ 2 ≤
      𝔼 ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i) ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hcard_pos]
    have h1 : (∑ ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|) ^ 2 ≤
        (Fintype.card (Fin n → ℤˣ) : ℝ) *
          ∑ ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i) ^ 2 := by
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ℤˣ))
        (fun _ ↦ (1 : ℝ)) (fun ε ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|)
      simpa [sq_abs] using hcs'
    calc (∑ ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|) ^ 2 *
          (Fintype.card (Fin n → ℤˣ) : ℝ)
        ≤ ((Fintype.card (Fin n → ℤˣ) : ℝ) *
            ∑ ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i) ^ 2) *
          (Fintype.card (Fin n → ℤˣ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hcard_pos.le
      _ = (∑ ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i) ^ 2) *
          (Fintype.card (Fin n → ℤˣ) : ℝ) ^ 2 := by ring
  have hsum_le : ∑ i : Fin n, (c i) ^ 2 ≤ (n : ℝ) * B ^ 2 := by
    calc ∑ i : Fin n, (c i) ^ 2
        ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (c i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      _ = (n : ℝ) * B ^ 2 := by simp
  have hrad_le : (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|) ≤ B * √(n : ℝ) := by
    have hle_sq : (𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|) ^ 2 ≤
        (B * √(n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      linarith [hcs.trans_eq hsq_exp]
    exact le_of_sq_le_sq hle_sq (mul_nonneg hB (Real.sqrt_nonneg _))
  have hscale : (𝔼 ε : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|) =
      (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i| := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  rw [hscale]
  calc (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * c i|
      ≤ (n : ℝ)⁻¹ * (B * √(n : ℝ)) := mul_le_mul_of_nonneg_left hrad_le (inv_nonneg.mpr hn_pos.le)
    _ = B / √(n : ℝ) := by
        have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        rw [eq_div_iff hsqrt_ne]
        calc (n : ℝ)⁻¹ * (B * √(n : ℝ)) * √(n : ℝ)
            = (n : ℝ)⁻¹ * (√(n : ℝ) * √(n : ℝ)) * B := by ring
          _ = B := by rw [hsq, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma expect_fintype_congr_inst {ι : Type*} {i1 i2 : Fintype ι} (f : ι → ℝ) :
    @Finset.expect _ _ _ _ (@Finset.univ ι i1) f =
      @Finset.expect _ _ _ _ (@Finset.univ ι i2) f := by
  congr 1; ext x; simp

/-- Two-sided empirical Rademacher complexity bound for $\ell_1$-bounded linear functions:
$\widehat{\mathfrak{R}}_x(\{\lambda^T f : \|\lambda\|_1 \le R\}) \le
R F_{\max} \sqrt{2 \log(2L)/n}$. -/
theorem absEmpiricalRademacherComplexity_l1Ball_linear_le {α ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) {R F_max : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F_max)
    (f : α → ι → ℝ) (hf_bdd : ∀ z j, |f z j| ≤ F_max) (x : Fin n → α) :
    absEmpiricalRademacherComplexity
        ((fun (lam : ι → ℝ) (z : α) ↦ ∑ j : ι, lam j * f z j) '' l1ClosedBall R) x ≤
      R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v : ι → Fin n → ℝ := fun j i ↦ f (x i) j
  let A : Finset (Fin n → ℝ) := Finset.univ.image v
  have hA : A.Nonempty := Finset.univ_nonempty.image v
  have hcard_le : A.card ≤ Fintype.card ι :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hpt : ∀ ε : Fin n → ℤˣ,
      sSup ((fun g : α → ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ *
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)|) ''
        ((fun (lam : ι → ℝ) (z : α) ↦ ∑ j : ι, lam j * f z j) '' l1ClosedBall R)) ≤
      (n : ℝ)⁻¹ * R * A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i| := fun ε ↦ by
    refine csSup_le
      (Set.Nonempty.image _ (Set.Nonempty.image _ ⟨0, zero_mem_l1ClosedBall hR⟩)) ?_
    rintro _ ⟨_, ⟨lam, hlam, rfl⟩, rfl⟩
    simp only [Fintype.card_fin]
    have hcomm : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ∑ j : ι, lam j * f (x i) j =
        ∑ j : ι, lam j * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v j i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp [v]; ring
    rw [hcomm, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    have hholder : |∑ j : ι, lam j * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v j i| ≤
        R * A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i| := by
      set M : ℝ := A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|
      have hM_nn : 0 ≤ M := by
        obtain ⟨a₀, ha₀⟩ := hA
        exact (abs_nonneg _).trans
          (Finset.le_sup' (fun a : Fin n → ℝ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) ha₀)
      calc |∑ j : ι, lam j * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v j i|
          ≤ ∑ j : ι, |lam j * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v j i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : ι, |lam j| * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * v j i| := by simp_rw [abs_mul]
        _ ≤ ∑ j : ι, |lam j| * M := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun a : Fin n → ℝ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|)
                (Finset.mem_image_of_mem v (Finset.mem_univ j)))
              (abs_nonneg _)
        _ = (∑ j : ι, |lam j|) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ R * M := mul_le_mul_of_nonneg_right ((mem_l1ClosedBall_iff R lam).mp hlam) hM_nn
    calc (n : ℝ)⁻¹ * |∑ j : ι, lam j * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v j i|
        ≤ (n : ℝ)⁻¹ * (R * A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) :=
          mul_le_mul_of_nonneg_left hholder (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * R * A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i| := by ring
  rw [absEmpiricalRademacherComplexity_def, expect_fintype_congr_inst (i2 := Pi.instFintype)]
  have hexp_le : (𝔼 ε : Fin n → ℤˣ, sSup ((fun g : α → ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ *
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)|) ''
      ((fun (lam : ι → ℝ) (z : α) ↦ ∑ j : ι, lam j * f z j) '' l1ClosedBall R))) ≤
      (n : ℝ)⁻¹ * R * 𝔼 ε : Fin n → ℤˣ, A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i| := by
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun ε _ ↦ hpt ε
  have ha_rad : ∀ a ∈ A, √(∑ i : Fin n, (a i) ^ 2) ≤ F_max * √(n : ℝ) := fun a ha ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    have hsum : ∑ i : Fin n, (v j i) ^ 2 ≤ (n : ℝ) * F_max ^ 2 := by
      calc ∑ i : Fin n, (v j i) ^ 2
          ≤ ∑ _i : Fin n, F_max ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (v j i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd (x i) j) 2
        _ = (n : ℝ) * F_max ^ 2 := by simp
    exact (Real.sqrt_le_sqrt hsum).trans_eq (by
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hF, mul_comm])
  have hmassart := expect_sup'_abs_sum_rademacher_le hA (mul_nonneg hF (Real.sqrt_nonneg _)) ha_rad
  have hlog_le : Real.log (2 * (A.card : ℝ)) ≤ Real.log (2 * (Fintype.card ι : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hcard_le)
  have hlog_nn : 0 ≤ 2 * Real.log (2 * (Fintype.card ι : ℝ)) := mul_nonneg zero_le_two
    (Real.log_nonneg (by
      have h1 : (1 : ℕ) ≤ Fintype.card ι := Fintype.card_pos
      have : (1 : ℝ) ≤ 2 * (Fintype.card ι : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card ι)
      exact this))
  have hmassart' : (𝔼 ε : Fin n → ℤˣ, A.sup' hA fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) ≤
      F_max * √(n : ℝ) * √(2 * Real.log (2 * (Fintype.card ι : ℝ))) := by
    rw [expect_fintype_congr_inst (i2 := Pi.instFintype)]
    exact hmassart.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le zero_le_two))
      (mul_nonneg hF (Real.sqrt_nonneg _)))
  refine hexp_le.trans ((mul_le_mul_of_nonneg_left hmassart'
    (mul_nonneg (inv_nonneg.mpr hn_pos.le) hR)).trans_eq ?_)
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [Real.sqrt_div hlog_nn]
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  field_simp [hn_pos.ne', hsqrt_ne]
  rw [show √(n : ℝ) ^ 2 = (n : ℝ) from Real.sq_sqrt hn_pos.le]
  ring

private lemma absEmpiricalRademacherComplexity_comp_coord_lipschitz_le {α : Type*} {n : ℕ}
    {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) (x : Fin n → α)
    (hbdd : ∃ C, ∀ g ∈ ℱ, ∀ i : Fin n, |g (x i)| ≤ C) {L : ℝ} (hL : 0 ≤ L)
    (φ : α → ℝ → ℝ) (hφ : ∀ z a b, |φ z a - φ z b| ≤ L * |a - b|) (hφ0 : ∀ z, φ z 0 = 0) :
    absEmpiricalRademacherComplexity ((fun g z ↦ φ z (g z)) '' ℱ) x ≤
      2 * L * absEmpiricalRademacherComplexity ℱ x := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  obtain ⟨C, hC⟩ := hbdd
  have hC_nn : 0 ≤ C := by
    obtain ⟨g₀, hg₀⟩ := hℱ
    exact (abs_nonneg _).trans (hC g₀ hg₀ ⟨0, hn⟩)
  have hbdd_F : ∀ ε : Fin n → ℤˣ, BddAbove ((fun g : α → ℝ ↦ |(n : ℝ)⁻¹ *
      ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)|) '' ℱ) := fun ε ↦ by
    refine ⟨C, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    dsimp only
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * g (x i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hnn
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hC g hg i]) hnn
      _ = C := by simp [hn_pos.ne']
  rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def,
    expect_fintype_congr_inst (i2 := Pi.instFintype),
    expect_fintype_congr_inst (i2 := Pi.instFintype)]
  simp only [Fintype.card_fin]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : Fin n → ℤˣ, ∃ g ∈ ℱ,
      sSup ((fun h : α → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * h (x i)|) ''
        ((fun g z ↦ φ z (g z)) '' ℱ)) - η <
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (g (x i))| := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      ((hℱ.image (fun g z ↦ φ z (g z))).image _) (sub_lt_self _ hη)
    exact ⟨g, hg, hlt⟩
  choose g hg_mem hg_lt using hex
  let T₀ : Finset (Fin n → ℝ) := Finset.univ.image fun δ i ↦ g δ (x i)
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
  have hlhs : (𝔼 ε : Fin n → ℤˣ, sSup ((fun h : α → ℝ ↦ |(n : ℝ)⁻¹ *
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * h (x i)|) '' ((fun g z ↦ φ z (g z)) '' ℱ))) - η ≤
      (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦
        |∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (t i)| := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin n → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ (hg_lt ε).le.trans ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun t : Fin n → ℝ ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (t i)|)
        (Finset.mem_image_of_mem (fun δ i ↦ g δ (x i)) (Finset.mem_univ ε))) hnn
  have hcontr := expect_sup'_abs_sum_rademacher_lipschitz_le hT₀ hL (fun i a ↦ φ (x i) a)
    (fun i a b ↦ hφ (x i) a b) (fun i ↦ hφ0 (x i))
  have hrhs : (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦
        |∑ i : Fin n, ((ε i : ℤ) : ℝ) * t i|) ≤
      𝔼 ε : Fin n → ℤˣ, sSup ((fun u : α → ℝ ↦ |(n : ℝ)⁻¹ *
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u (x i)|) '' ℱ) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [Finset.mul₀_sup' hnn _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    rw [show (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g δ (x i)| =
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g δ (x i)| by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]]
    exact le_csSup (hbdd_F ε) (mem_image_of_mem _ (hg_mem δ))
  have hmid : (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦
        |∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (t i)|) ≤
      2 * L * ((n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦
        |∑ i : Fin n, ((ε i : ℤ) : ℝ) * t i|) :=
    (mul_le_mul_of_nonneg_left hcontr hnn).trans_eq (by ring)
  have hchain := hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs (by positivity)))
  have h1 : (𝔼 ε : Fin n → ℤˣ, sSup ((fun h : α → ℝ ↦ |(n : ℝ)⁻¹ *
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * h (x i)|) '' ((fun g z ↦ φ z (g z)) '' ℱ))) ≤
      2 * L * (𝔼 ε : Fin n → ℤˣ, sSup ((fun u : α → ℝ ↦ |(n : ℝ)⁻¹ *
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u (x i)|) '' ℱ)) + η := by linarith
  refine h1.trans_eq ?_
  congr 1; congr 1
  exact expect_fintype_congr_inst _

/-- Coordinatewise Lipschitz Rademacher contraction with offset over an $\ell_1$ ball:
for `𝒢 = {z ↦ ψ z (∑ j, lam j * f z j) | lam ∈ l1ClosedBall R}` with `ψ z` $L_\varphi$-Lipschitz
and `|ψ z 0| ≤ B`,
`absEmpiricalRademacherComplexity 𝒢 x ≤ 2 * L_φ * R * F_max * √(2 * log (2L) / n) + B / √n`. -/
theorem absEmpiricalRademacherComplexity_comp_l1Ball_le {α ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) {R F_max L_φ B : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F_max) (hL : 0 ≤ L_φ)
    (hB : 0 ≤ B) (f : α → ι → ℝ) (hf_bdd : ∀ z j, |f z j| ≤ F_max)
    (ψ : α → ℝ → ℝ) (hψ_lip : ∀ z a b, |ψ z a - ψ z b| ≤ L_φ * |a - b|)
    (hψ0 : ∀ z, |ψ z 0| ≤ B) (x : Fin n → α) :
    absEmpiricalRademacherComplexity
        ((fun (lam : ι → ℝ) (z : α) ↦ ψ z (∑ j : ι, lam j * f z j)) '' l1ClosedBall R) x ≤
      2 * L_φ * R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
        B / √(n : ℝ) := by
  let ℋ : Set (α → ℝ) := (fun (lam : ι → ℝ) (z : α) ↦ ∑ j : ι, lam j * f z j) '' l1ClosedBall R
  let φ : α → ℝ → ℝ := fun z t ↦ ψ z t - ψ z 0
  let 𝒢₀ : Set (α → ℝ) := (fun g z ↦ φ z (g z)) '' ℋ
  have hℋ_ne : ℋ.Nonempty := Set.Nonempty.image _ ⟨0, zero_mem_l1ClosedBall hR⟩
  have hℋ_bdd : ∃ C, ∀ g ∈ ℋ, ∀ i : Fin n, |g (x i)| ≤ C := by
    refine ⟨R * F_max, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩ i
    calc |∑ j : ι, lam j * f (x i) j|
        ≤ ∑ j : ι, |lam j * f (x i) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |lam j| * |f (x i) j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : ι, |lam j| * F_max := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hf_bdd (x i) j) (abs_nonneg _)
      _ = (∑ j : ι, |lam j|) * F_max := (Finset.sum_mul _ _ _).symm
      _ ≤ R * F_max := mul_le_mul_of_nonneg_right ((mem_l1ClosedBall_iff R lam).mp hlam) hF
  have h𝒢₀_bdd : ∀ ε : Fin n → ℤˣ, BddAbove ((fun g : α → ℝ ↦ |(n : ℝ)⁻¹ *
      ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)|) '' 𝒢₀) := fun ε ↦ by
    obtain ⟨C, hC⟩ := hℋ_bdd
    have hC_nn : 0 ≤ C := by
      obtain ⟨g₀, hg₀⟩ := hℋ_ne
      exact (abs_nonneg _).trans (hC g₀ hg₀ ⟨0, hn⟩)
    refine ⟨L_φ * C, ?_⟩
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (g (x i))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * φ (x i) (g (x i))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L_φ * C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            rcases Int.units_eq_one_or (ε i) with h | h <;> simp only [h, Units.val_one,
              Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul, abs_neg]
            · exact (hψ_lip (x i) (g (x i)) 0).trans
                (by simpa using mul_le_mul_of_nonneg_left (hC g hg i) hL)
            · exact (hψ_lip (x i) (g (x i)) 0).trans
                (by simpa using mul_le_mul_of_nonneg_left (hC g hg i) hL))
          (inv_nonneg.mpr hn_pos.le)
      _ = L_φ * C := by simp [hn_pos.ne']
  have htri : absEmpiricalRademacherComplexity
        ((fun (lam : ι → ℝ) (z : α) ↦ ψ z (∑ j : ι, lam j * f z j)) '' l1ClosedBall R) x ≤
      absEmpiricalRademacherComplexity 𝒢₀ x +
        𝔼 ε : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ψ (x i) 0| := by
    rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
    rw [expect_fintype_congr_inst (f := fun ε : Fin n → ℤˣ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ψ (x i) 0|),
      ← Finset.expect_add_distrib]
    simp only [Fintype.card_fin]
    refine Finset.expect_le_expect fun ε _ ↦ csSup_le
      (Set.Nonempty.image _ (Set.Nonempty.image _ ⟨0, zero_mem_l1ClosedBall hR⟩)) ?_
    rintro _ ⟨_, ⟨lam, hlam, rfl⟩, rfl⟩
    have hsplit : (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ψ (x i) (∑ j : ι, lam j * f (x i) j) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * φ (x i) (∑ j : ι, lam j * f (x i) j) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ψ (x i) 0 := by
      simp_rw [φ, mul_sub, Finset.sum_sub_distrib, mul_sub]; ring
    dsimp only
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add
      (le_csSup (h𝒢₀_bdd ε) ⟨fun z ↦ φ z (∑ j : ι, lam j * f z j),
        ⟨fun z ↦ ∑ j : ι, lam j * f z j, ⟨lam, hlam, rfl⟩, rfl⟩, rfl⟩) le_rfl)
  have hcontr : absEmpiricalRademacherComplexity 𝒢₀ x ≤
      2 * L_φ * absEmpiricalRademacherComplexity ℋ x :=
    absEmpiricalRademacherComplexity_comp_coord_lipschitz_le hℋ_ne x hℋ_bdd hL φ
      (fun z a b ↦ by simpa [φ] using hψ_lip z a b) (fun z ↦ by simp [φ])
  have hlin := absEmpiricalRademacherComplexity_l1Ball_linear_le hn hR hF f hf_bdd x
  have hoff := expect_abs_rademacher_weighted_sum_le hn hB (fun i ↦ ψ (x i) 0) (fun i ↦ hψ0 (x i))
  calc absEmpiricalRademacherComplexity
        ((fun (lam : ι → ℝ) (z : α) ↦ ψ z (∑ j : ι, lam j * f z j)) '' l1ClosedBall R) x
      ≤ absEmpiricalRademacherComplexity 𝒢₀ x +
          𝔼 ε : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ψ (x i) 0| := htri
    _ ≤ 2 * L_φ * absEmpiricalRademacherComplexity ℋ x + B / √(n : ℝ) := add_le_add hcontr hoff
    _ ≤ 2 * L_φ * (R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ))) +
          B / √(n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hlin (by positivity)) le_rfl
    _ = 2 * L_φ * R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
          B / √(n : ℝ) := by ring

/-- High-probability PAC uniform deviation bound over `l1ClosedBall R` for coordinatewise-Lipschitz
compositions `z ↦ ψ z (∑ j, lam j * f z j)`. -/
theorem measureReal_empiricalSupDiscrepancy_comp_l1Ball_le_ge {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [Nonempty ι] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {R F_max L_φ B C δ : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F_max) (hL : 0 ≤ L_φ) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (f : α → ι → ℝ) (hf_bdd : ∀ z j, |f z j| ≤ F_max)
    (ψ : α → ℝ → ℝ)
    (hψ_meas : ∀ lam ∈ l1ClosedBall R, Measurable (fun z ↦ ψ z (∑ j : ι, lam j * f z j)))
    (hψ_lip : ∀ z a b, |ψ z a - ψ z b| ≤ L_φ * |a - b|)
    (hψ0 : ∀ z, |ψ z 0| ≤ B)
    (hψ_bdd : ∀ lam ∈ l1ClosedBall R, ∀ z, |ψ z (∑ j : ι, lam j * f z j)| ≤ C) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α |
        empiricalSupDiscrepancy P
            ((fun (lam : ι → ℝ) (z : α) ↦ ψ z (∑ j : ι, lam j * f z j)) '' l1ClosedBall R) x ≤
          4 * L_φ * R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
            2 * B / √(n : ℝ) + C * √(2 * Real.log (1 / δ) / (n : ℝ))} := by
  let 𝒢 : Set (α → ℝ) :=
    (fun (lam : ι → ℝ) (z : α) ↦ ψ z (∑ j : ι, lam j * f z j)) '' l1ClosedBall R
  have hsep : HasCountablePointwiseDense 𝒢 := by
    refine hasCountablePointwiseDense_image_of_continuous (l1ClosedBall R)
      (fun (lam : ι → ℝ) (z : α) ↦ ψ z (∑ j : ι, lam j * f z j)) fun z ↦ ?_
    have hψ_cont : Continuous (fun t : ℝ ↦ ψ z t) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨L_φ, hL⟩) fun a b ↦ by
        rw [Real.dist_eq, Real.dist_eq]; exact hψ_lip z a b).continuous
    exact hψ_cont.comp (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).mul continuous_const)
  have hmeas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨lam, hlam, rfl⟩; exact hψ_meas lam hlam
  have hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ C := by
    rintro _ ⟨lam, hlam, rfl⟩ z; exact hψ_bdd lam hlam z
  have hpac := measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge P hn hsep hmeas hC hbdd
    hδ hδ1
  have hrad : absPopulationRademacherComplexity (Fin n) P 𝒢 ≤
      2 * L_φ * R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
        B / √(n : ℝ) := by
    obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
    rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
      absPopulationRademacherComplexity_def]
    have hint_rad :
        Integrable (absEmpiricalRademacherComplexity 𝒢₀) (Measure.pi fun _ : Fin n ↦ P) :=
      integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt (fun g hg ↦ hmeas g (hsub hg)) hC
        (fun g hg ↦ hbdd g (hsub hg))
    calc ∫ x : Fin n → α, absEmpiricalRademacherComplexity 𝒢₀ x ∂Measure.pi (fun _ : Fin n ↦ P)
        ≤ ∫ _x : Fin n → α,
            (2 * L_φ * R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
              B / √(n : ℝ)) ∂Measure.pi (fun _ : Fin n ↦ P) :=
          integral_mono hint_rad (integrable_const _) fun x ↦ by
            rw [← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
            exact absEmpiricalRademacherComplexity_comp_l1Ball_le hn hR hF hL hB f hf_bdd ψ
              hψ_lip hψ0 x
      _ = 2 * L_φ * R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
            B / √(n : ℝ) := by simp
  refine hpac.trans (measureReal_mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  dsimp only [𝒢] at hx hrad
  have h2 : 2 * (2 * L_φ * R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
      B / √(n : ℝ)) =
      4 * L_φ * R * F_max * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
        2 * B / √(n : ℝ) := by ring
  linarith

/-- Measurability of the empirical-minus-population supremum over `l1ClosedBall R`. -/
theorem measurable_sSup_empirical_sub_integral_ball {Ω Ω_m ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_m] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {R C : ℝ}
    (G : Ω_m → (ι → ℝ) → Ω → ℝ)
    (hG_meas : ∀ lam : ι → ℝ, Measurable (fun p : Ω_m × Ω ↦ G p.1 lam p.2))
    (hG_cont : ∀ ω_m ω, Continuous (fun lam : ι → ℝ ↦ G ω_m lam ω))
    (hG_bdd : ∀ ω_m, ∀ lam ∈ l1ClosedBall R, ∀ ω, |G ω_m lam ω| ≤ C) :
    Measurable (fun p : Ω_m × (Fin n → Ω) ↦
      sSup ((fun lam : ι → ℝ ↦
        |empiricalExpectation p.2 (G p.1 lam) - ∫ ω', G p.1 lam ω' ∂P|) '' l1ClosedBall R)) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (l1ClosedBall (ι := ι) R)
  let D₀ : Set (ι → ℝ) := Subtype.val '' D
  have hD₀_sub : D₀ ⊆ l1ClosedBall R := by rintro _ ⟨⟨_, h⟩, _, rfl⟩; exact h
  have hD₀_cnt : D₀.Countable := hD_cnt.image _
  have heq : (fun p : Ω_m × (Fin n → Ω) ↦
      sSup ((fun lam : ι → ℝ ↦
        |empiricalExpectation p.2 (G p.1 lam) - ∫ ω', G p.1 lam ω' ∂P|) '' l1ClosedBall R)) =
      fun p : Ω_m × (Fin n → Ω) ↦
        sSup ((fun lam : ι → ℝ ↦
          |empiricalExpectation p.2 (G p.1 lam) - ∫ ω', G p.1 lam ω' ∂P|) '' D₀) := by
    ext ⟨ω_m, x⟩
    have h1 := empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin n) P
      (ℱ := (fun lam : ι → ℝ ↦ G ω_m lam) '' l1ClosedBall R)
      (ℱ₀ := (fun lam : ι → ℝ ↦ G ω_m lam) '' D₀)
      (Set.image_mono hD₀_sub)
      (by rintro _ ⟨lam, _, rfl⟩; exact (hG_meas lam).comp (measurable_const.prodMk measurable_id))
      (C := C)
      (by rintro _ ⟨lam, hlam, rfl⟩ ω; exact hG_bdd ω_m lam hlam ω)
      (by
        rintro _ ⟨lam, hlam, rfl⟩
        obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨lam, hlam⟩)
        refine ⟨fun k ↦ G ω_m (u k).1, fun k ↦ ⟨(u k).1, ⟨u k, hu_mem k, rfl⟩, rfl⟩, fun ω ↦ ?_⟩
        exact (hG_cont ω_m ω).continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp hu_tend))
      x
    simpa only [empiricalSupDiscrepancy_def, Set.image_image] using h1
  rw [heq]
  have h_img : ∀ p : Ω_m × (Fin n → Ω),
      sSup ((fun lam : ι → ℝ ↦
          |empiricalExpectation p.2 (G p.1 lam) - ∫ ω', G p.1 lam ω' ∂P|) '' D₀) =
        sSup ((fun (f : Ω_m × (Fin n → Ω) → ℝ) ↦ f p) ''
          ((fun (lam : ι → ℝ) (q : Ω_m × (Fin n → Ω)) ↦
            |empiricalExpectation q.2 (G q.1 lam) - ∫ ω', G q.1 lam ω' ∂P|) '' D₀)) := by
    intro p; congr 1; ext y; simp
  simp_rw [h_img]
  refine Measurable.sSup (hD₀_cnt.image _) ?_
  rintro _ ⟨lam, _, rfl⟩
  have h1 : Measurable (fun q : Ω_m × (Fin n → Ω) ↦ empiricalExpectation q.2 (G q.1 lam)) := by
    simp_rw [empiricalExpectation_def]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (hG_meas lam).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have h2 : Measurable (fun q : Ω_m × (Fin n → Ω) ↦ ∫ ω', G q.1 lam ω' ∂P) := by
    have h2' : Measurable (fun x : Ω_m ↦ ∫ ω', G x lam ω' ∂P) :=
      ((hG_meas lam).stronglyMeasurable.integral_prod_right (ν := P)).measurable
    exact h2'.comp measurable_fst
  exact continuous_abs.measurable.comp (h1.sub h2)

end RademacherContraction

/-! ### Lemma 10 (`lem:dualConsistency1`): Finite-Sample Rademacher Dual Bound -/
section Lemma10_DualConsistency1

private lemma two_le_four_sqrt_two_log_two_mul {L : ℕ} (hL : 1 ≤ L) :
    (2 : ℝ) ≤ 4 * √(2 * Real.log (2 * (L : ℝ))) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    have h2 : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by linarith
    have h3 : (1 / 2 : ℝ) * (2 * Real.exp (1 / 2 : ℝ)) <
        Real.exp (-1 / 2 : ℝ) * (2 * Real.exp (1 / 2 : ℝ)) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    have h4 : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have h2L : (2 : ℝ) ≤ 2 * (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hlog_ge : (1 : ℝ) ≤ 2 * Real.log (2 * (L : ℝ)) := by
    have := Real.log_le_log (by norm_num) h2L
    linarith
  have hsqrt_ge : (1 : ℝ) ≤ √(2 * Real.log (2 * (L : ℝ))) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge
  linarith

/-- General Lemma 10 (`lem:dualConsistency1`, `20-1143.tex:759-765`): finite-sample Rademacher
uniform convergence of the dual surrogate average over `l1ClosedBall R` for any bounded feature map
`fEst : 𝒳 → ι → ℝ` (`‖fEst‖_∞ ≤ F_max`) and score function `rEst : 𝒳 → [0, 1]`. -/
theorem lem_dualConsistency1_general {Ω 𝒳 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {n : ℕ} (hn : 0 < n)
    {R F_max δ : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F_max) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {fEst : 𝒳 → ι → ℝ} (hf_meas : ∀ j, Measurable (fun x ↦ fEst x j))
    (hf_bdd : ∀ x j, |fEst x j| ≤ F_max)
    {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst) (hr_mem : ∀ x, rEst x ∈ Icc 0 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → Ω |
        sSup ((fun lam : ι → ℝ ↦
          |empiricalExpectation x (fun ω ↦ dualSurrogate
              (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω))) -
            ∫ ω, dualSurrogate (∑ j : ι, lam j * fEst (X ω) j) (rEst (X ω)) ∂P|)
            '' l1ClosedBall R) ≤
        (Real.log 2 + R * F_max) *
          (4 * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ)) +
            √(2 * Real.log (2 / δ) / (n : ℝ)))} := by
  have hG_nn : 0 ≤ Real.log 2 + R * F_max :=
    add_nonneg (Real.log_nonneg one_le_two) (mul_nonneg hR hF)
  have hpac := measureReal_empiricalSupDiscrepancy_comp_l1Ball_le_ge P hn hR hF zero_le_one
    (Real.log_nonneg one_le_two) hG_nn hδ hδ1
    (fun ω j ↦ fEst (X ω) j) (fun ω j ↦ hf_bdd (X ω) j)
    (fun ω μ ↦ dualSurrogate μ (rEst (X ω)))
    (fun lam _ ↦
      (continuousOn_iff_continuous_domRestrict.mp continuousOn_dualSurrogate).measurable.comp
        (((Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul ((hf_meas j).comp hX)).prodMk (hr_meas.comp hX)).subtype_mk
          (h := fun ω ↦ ⟨trivial, hr_mem (X ω)⟩)))
    (fun ω a b ↦ by simpa using abs_dualSurrogate_sub_le a b (hr_mem (X ω)))
    (fun ω ↦ by
      rw [dualSurrogate_zero_left, abs_neg,
        abs_of_nonneg (Real.binEntropy_nonneg (hr_mem (X ω)).1 (hr_mem (X ω)).2)]
      exact Real.binEntropy_le_log_two)
    (fun lam hlam ω ↦ abs_dualSurrogate_sum_le (hr_mem (X ω)) hF (hf_bdd (X ω))
      ((mem_l1ClosedBall_iff R lam).mp hlam))
  refine hpac.trans (measureReal_mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq, empiricalSupDiscrepancy_def, Set.image_image] at hx ⊢
  have h24 := two_le_four_sqrt_two_log_two_mul (Fintype.card_pos (α := ι))
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ 2 * Real.log (2 * (Fintype.card ι : ℝ)) := mul_nonneg zero_le_two
    (Real.log_nonneg (by
      have : (1 : ℕ) ≤ Fintype.card ι := Fintype.card_pos
      exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card ι)))
  have h_off : 2 * Real.log 2 / √(n : ℝ) ≤
      Real.log 2 * (4 * √(2 * Real.log (2 * (Fintype.card ι : ℝ)) / (n : ℝ))) := by
    rw [Real.sqrt_div hlog_nn]
    have hmul := mul_le_mul_of_nonneg_left h24 hlog2_nn
    have hdiv := div_le_div_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
    linarith [show Real.log 2 * (4 * (√(2 * Real.log (2 * (Fintype.card ι : ℝ))) / √(n : ℝ))) =
      Real.log 2 * (4 * √(2 * Real.log (2 * (Fintype.card ι : ℝ)))) / √(n : ℝ) by ring,
      show 2 * Real.log 2 / √(n : ℝ) = Real.log 2 * 2 / √(n : ℝ) by ring]
  have h_log_delta : √(2 * Real.log (1 / δ) / (n : ℝ)) ≤ √(2 * Real.log (2 / δ) / (n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log (one_div_pos.mpr hδ)
        (div_le_div_of_nonneg_right (by norm_num) hδ.le)) zero_le_two) hn_pos.le)
  have h_tail := mul_le_mul_of_nonneg_left h_log_delta hG_nn
  linarith

/-- Feature-bound helper for MSP features with `pHatA a ∈ [η, 1]` and `2 * η ≤ 1`
(or `Subsingleton 𝒜`). -/
lemma abs_mspEmpiricalFeatureKnownA_le_of_eta {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {η : ℝ} (hη : 0 < η) (hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1)
    {pHatA : 𝒜 → ℝ} (hpHatA : ∀ a, pHatA a ∈ Icc η 1) (aTrue a : 𝒜) :
    |mspEmpiricalFeatureKnownA pHatA aTrue a| ≤ 1 / η - 1 := by
  have hinv_ge : 1 ≤ 1 / pHatA a := one_le_one_div (hη.trans_le (hpHatA a).1) (hpHatA a).2
  have hinv_le : 1 / pHatA a ≤ 1 / η := one_div_le_one_div_of_le hη (hpHatA a).1
  have h_eq : mspEmpiricalFeatureKnownA pHatA aTrue a =
      (if aTrue = a then (1 : ℝ) else 0) / pHatA a - 1 := by
    have h := sum_mul_mspEmpiricalFeatureKnownA pHatA
      (fun b ↦ (hη.trans_le (hpHatA b).1).ne') (fun b ↦ if b = a then (1 : ℝ) else 0) aTrue
    have hlhs : ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) * mspEmpiricalFeatureKnownA pHatA aTrue b =
        mspEmpiricalFeatureKnownA pHatA aTrue a := by simp
    have hrhs : (if aTrue = a then (1 : ℝ) else 0) / pHatA aTrue -
        ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) =
        (if aTrue = a then (1 : ℝ) else 0) / pHatA a - 1 := by
      by_cases heq : aTrue = a <;> simp [heq]
    rw [hlhs, hrhs] at h; exact h
  rw [h_eq]
  rcases subsingleton_or_nontrivial 𝒜 with hsub | ⟨a₁, a₂, hne⟩
  · simp only [Subsingleton.elim aTrue a, ↓reduceIte]
    rw [abs_of_nonneg (sub_nonneg.mpr hinv_ge)]; linarith
  · have hcard2 : (2 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by
      have : 2 ≤ Fintype.card 𝒜 := Fintype.one_lt_card_iff.mpr ⟨a₁, a₂, hne⟩
      exact_mod_cast this
    have h2η : 2 * η ≤ 1 := (mul_le_mul_of_nonneg_right hcard2 hη.le).trans hη_card
    have h1_le : 1 ≤ 1 / η - 1 := by
      have : 2 ≤ 1 / η := (le_div_iff₀ hη).mpr (by linarith)
      linarith
    by_cases ha : aTrue = a
    · simp only [ha, ↓reduceIte]; rw [abs_of_nonneg (sub_nonneg.mpr hinv_ge)]; linarith
    · simp only [ha, ↓reduceIte, zero_div, zero_sub, abs_neg, abs_one]; exact h1_le

/-- Feature-bound helper for GEO features parameterized by `(pHatY, pHatAY)` satisfying
`η ≤ pHatAY a y ≤ pHatY y ≤ 1` and `(Fintype.card 𝒜 : ℝ) * η ≤ pHatY y` (and `pHatAY a y = pHatY y`
when `Subsingleton 𝒜`). -/
lemma abs_geoEmpiricalFeatureKnownA_pair_le_of_eta {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {η : ℝ} (hη : 0 < η) {pHatY : Fin 2 → ℝ} {pHatAY : 𝒜 → Fin 2 → ℝ}
    (hpAY_ge : ∀ a y, η ≤ pHatAY a y) (hpAY_le : ∀ a y, pHatAY a y ≤ pHatY y)
    (hpY_ge : ∀ y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY y) (hpY_le : ∀ y, pHatY y ≤ 1)
    (aTrue : 𝒜) {rVal : ℝ} (hrVal : rVal ∈ Icc 0 1) (ay : 𝒜 × Fin 2) :
    |geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y) aTrue rVal ay| ≤
      1 / η - 1 := by
  rcases ay with ⟨a, y⟩
  have hpAY_pos : ∀ a' y', 0 < pHatAY a' y' := fun a' y' ↦ hη.trans_le (hpAY_ge a' y')
  have hpY_pos : ∀ y', 0 < pHatY y' := fun y' ↦ (hpAY_pos a y').trans_le (hpAY_le a y')
  have h_eq : geoEmpiricalFeatureKnownA pHatY
      (fun a' y' ↦ pHatAY a' y' / pHatY y') aTrue rVal (a, y) =
      (if y = 1 then rVal else 1 - rVal) *
        ((if aTrue = a then (1 : ℝ) else 0) / pHatAY a y - 1 / pHatY y) := by
    have h := sum_mul_geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
      (fun y' ↦ (hpY_pos y').ne') (fun a' y' ↦ div_ne_zero (hpAY_pos a' y').ne' (hpY_pos y').ne')
      (fun p : 𝒜 × Fin 2 ↦ if p = (a, y) then (1 : ℝ) else 0) aTrue rVal
    have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (a, y) then (1 : ℝ) else 0) *
        geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y') aTrue rVal p =
        geoEmpiricalFeatureKnownA pHatY
          (fun a' y' ↦ pHatAY a' y' / pHatY y') aTrue rVal (a, y) := by
      simp
    rw [hlhs, Fin.sum_univ_two] at h
    fin_cases y <;> by_cases ha : aTrue = a <;>
      simp only [ha, ↓reduceIte, Prod.ext_iff, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        zero_ne_one, one_ne_zero, and_false, and_true, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero, zero_div] at h ⊢
    all_goals
      have h1 := (hpAY_pos a 0).ne'
      have h2 := (hpY_pos 0).ne'
      have h3 := (hpAY_pos a 1).ne'
      have h4 := (hpY_pos 1).ne'
      rw [h]; field_simp; ring
  rw [h_eq]
  set w : ℝ := if y = 1 then rVal else 1 - rVal
  have hw_nn : 0 ≤ w := by dsimp [w]; split_ifs <;> linarith [hrVal.1, hrVal.2]
  have hw_le : w ≤ 1 := by dsimp [w]; split_ifs <;> linarith [hrVal.1, hrVal.2]
  rw [abs_mul, abs_of_nonneg hw_nn]
  have h1_le_pY : 1 ≤ 1 / pHatY y := one_le_one_div (hpY_pos y) (hpY_le y)
  by_cases ha : aTrue = a
  · simp only [ha, ↓reduceIte]
    have hdiff_nn : 0 ≤ 1 / pHatAY a y - 1 / pHatY y :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (hpAY_pos a y) (hpAY_le a y))
    rw [abs_of_nonneg hdiff_nn]
    have hinv_le : 1 / pHatAY a y ≤ 1 / η := one_div_le_one_div_of_le hη (hpAY_ge a y)
    have hle1 : 1 / pHatAY a y - 1 / pHatY y ≤ 1 / η - 1 := by linarith
    exact (mul_le_mul_of_nonneg_right hw_le hdiff_nn).trans ((one_mul _).le.trans hle1)
  · simp only [ha, ↓reduceIte, zero_div, zero_sub, abs_neg,
      abs_of_nonneg (one_div_nonneg.mpr (hpY_pos y).le)]
    have hcard2 : (2 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by
      have : 2 ≤ Fintype.card 𝒜 := Fintype.one_lt_card_iff.mpr ⟨aTrue, a, ha⟩
      exact_mod_cast this
    have h2η_le_pY : 2 * η ≤ pHatY y :=
      (mul_le_mul_of_nonneg_right hcard2 hη.le).trans (hpY_ge y)
    have h2η_le1 : 2 * η ≤ 1 := h2η_le_pY.trans (hpY_le y)
    have hdiff : 1 / (2 * η) ≤ 1 / η - 1 := by
      have h : (1 / η - 1) - 1 / (2 * η) = (1 - 2 * η) / (2 * η) := by field_simp [hη.ne']; ring
      have hnn : 0 ≤ (1 - 2 * η) / (2 * η) := div_nonneg (by linarith) (by positivity)
      linarith
    have hle1 : 1 / pHatY y ≤ 1 / η - 1 :=
      (one_div_le_one_div_of_le (by positivity) h2η_le_pY).trans hdiff
    exact (mul_le_mul_of_nonneg_right hw_le (one_div_nonneg.mpr (hpY_pos y).le)).trans
      ((one_mul _).le.trans hle1)

/-- Lemma 10 (`lem:dualConsistency1`, `20-1143.tex:759-765`) for MSP over `l1ClosedBall R`
(and in particular `Λ₀ = l1ClosedBall (Real.log 2 / ε)`). -/
theorem lem_dualConsistency1_msp {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) {n : ℕ} (hn : 0 < n)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatA : 𝒜 → ℝ} (hpHatA : ∀ a, pHatA a ∈ Icc η 1)
    {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst) (hr_mem : ∀ x, rEst x ∈ Icc 0 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → Ω |
        sSup ((fun lam : 𝒜 → ℝ ↦
          |empiricalExpectation x (fun ω ↦ dualSurrogate
              (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA (attr (X ω)) a) (rEst (X ω))) -
            ∫ ω, dualSurrogate
              (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA (attr (X ω)) a) (rEst (X ω)) ∂P|) ''
          l1ClosedBall (Real.log 2 / ε)) ≤
        (1 + (1 / η - 1) / ε) * Real.log 2 *
          (4 * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
            √(2 * Real.log (2 / δ) / (n : ℝ)))} := by
  have hη1 : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    nlinarith
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hR : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_nonneg one_le_two) hε.le
  have h := lem_dualConsistency1_general P hX hn hR hF hδ hδ1
    (fEst := fun x a ↦ mspEmpiricalFeatureKnownA pHatA (attr x) a)
    (fun a ↦ (measurable_of_countable
      (fun a₀ : 𝒜 ↦ mspEmpiricalFeatureKnownA pHatA a₀ a)).comp hattr)
    (fun x a ↦ abs_mspEmpiricalFeatureKnownA_le_of_eta hη hη_card hpHatA (attr x) a)
    hr_meas hr_mem
  have hG : Real.log 2 + Real.log 2 / ε * (1 / η - 1) = (1 + (1 / η - 1) / ε) * Real.log 2 := by
    ring
  simpa only [hG] using h

/-- Lemma 10 (`lem:dualConsistency1`, `20-1143.tex:759-765`) for GEO over
`Λ₀ = l1ClosedBall (Real.log 2 / ε)`. -/
theorem lem_dualConsistency1_geo {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) {n : ℕ} (hn : 0 < n)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatY : Fin 2 → ℝ} {pHatAY : 𝒜 → Fin 2 → ℝ}
    (hpAY_ge : ∀ a y, η ≤ pHatAY a y) (hpAY_le : ∀ a y, pHatAY a y ≤ pHatY y)
    (hpY_ge : ∀ y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY y) (hpY_le : ∀ y, pHatY y ≤ 1)
    {rEst : 𝒳 → ℝ} (hr_meas : Measurable rEst) (hr_mem : ∀ x, rEst x ∈ Icc 0 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → Ω |
        sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
          |empiricalExpectation x (fun ω ↦ dualSurrogate
              (∑ ay : 𝒜 × Fin 2, lam ay *
                geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
                  (attr (X ω)) (rEst (X ω)) ay) (rEst (X ω))) -
            ∫ ω, dualSurrogate
              (∑ ay : 𝒜 × Fin 2, lam ay *
                geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
                  (attr (X ω)) (rEst (X ω)) ay) (rEst (X ω)) ∂P|) ''
          l1ClosedBall (Real.log 2 / ε)) ≤
        (1 + (1 / η - 1) / ε) * Real.log 2 *
          (4 * √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
            √(2 * Real.log (2 / δ) / (n : ℝ)))} := by
  have hη1 : η ≤ 1 := (hpAY_ge (Classical.arbitrary 𝒜) 0).trans ((hpAY_le _ 0).trans (hpY_le 0))
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hR : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_nonneg one_le_two) hε.le
  have h := lem_dualConsistency1_general P hX hn hR hF hδ hδ1
    (fEst := fun x ay ↦ geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
      (attr x) (rEst x) ay)
    (fun ⟨a, y⟩ ↦ by
      have hpAY_pos : ∀ a' y', 0 < pHatAY a' y' := fun a' y' ↦ hη.trans_le (hpAY_ge a' y')
      have hpY_pos : ∀ y', 0 < pHatY y' := fun y' ↦ (hpAY_pos a y').trans_le (hpAY_le a y')
      have heq : (fun x ↦ geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
          (attr x) (rEst x) (a, y)) =
          fun x ↦ ∑ a₀ : 𝒜, (if attr x = a₀ then (1 : ℝ) else 0) *
            ((if y = 1 then rEst x else 1 - rEst x) *
              ((if a₀ = a then (1 : ℝ) else 0) / pHatAY a y - 1 / pHatY y)) := by
        ext x
        rw [Finset.sum_eq_single (attr x)]
        · simp only [↓reduceIte, one_mul]
          have h1 := sum_mul_geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
            (fun y' ↦ (hpY_pos y').ne')
            (fun a' y' ↦ div_ne_zero (hpAY_pos a' y').ne' (hpY_pos y').ne')
            (fun p : 𝒜 × Fin 2 ↦ if p = (a, y) then (1 : ℝ) else 0) (attr x) (rEst x)
          have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (a, y) then (1 : ℝ) else 0) *
              geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
                (attr x) (rEst x) p =
              geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
                (attr x) (rEst x) (a, y) := by simp
          rw [hlhs, Fin.sum_univ_two] at h1
          fin_cases y <;> by_cases ha : attr x = a <;>
            simp only [ha, ↓reduceIte, Prod.ext_iff, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              zero_ne_one, one_ne_zero, and_false, and_true, Finset.sum_ite_eq', Finset.mem_univ,
              Finset.sum_const_zero, zero_div] at h1 ⊢
          all_goals
            have := (hpAY_pos a 0).ne'; have := (hpY_pos 0).ne'
            have := (hpAY_pos a 1).ne'; have := (hpY_pos 1).ne'
            rw [h1]; field_simp; ring
        · intro a₀ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.mul ?_ ?_
      · exact Measurable.ite (hattr (measurableSet_singleton a₀)) measurable_const measurable_const
      · refine Measurable.mul ?_ measurable_const
        split_ifs
        · exact hr_meas
        · exact measurable_const.sub hr_meas)
    (fun x ay ↦ abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη hpAY_ge hpAY_le hpY_ge hpY_le
      (attr x) (hr_mem x) ay)
    hr_meas hr_mem
  have hG : Real.log 2 + Real.log 2 / ε * (1 / η - 1) = (1 + (1 / η - 1) / ε) * Real.log 2 := by
    ring
  simpa only [hG] using h

end Lemma10_DualConsistency1

end Papers.arxiv_1906_00066
