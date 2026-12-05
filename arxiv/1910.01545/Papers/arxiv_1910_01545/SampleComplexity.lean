module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Guss, Ruslan Salakhutdinov, "On
   Universal Approximation by Neural Networks with Uniform Guarantees on Approximation of
   Infinite Dimensional Maps", arXiv:1910.01545 (v1), https://arxiv.org/abs/1910.01545. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_01545.MainResults
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Finite Neural Network Operator Sample Complexity (`thm:sample_bounds`, `col:lip`)

This module formalizes Section 3.1 and Section 5.2 of Guss and Salakhutdinov
(`arXiv:1910.01545v1`):

- **Theorem 5** (`\label{thm:sample_bounds}`): `finite_nn_uniform_operator_approximation` and
  `finite_nn_uniform_operator_approximation_of_lipschitz_cover`, establishing uniform approximation
  of a continuous operator `D : C(K, ℝ) → C(K, ℝ)` on compact `E ⊆ C(K, ℝ)` by a two-layer
  finite neural network acting on point samples `S ⊆ K` paired with continuous partition-of-unity
  interpolation `pouInterpCLM`.
- **Arzelà–Ascoli compactness**: `lipschitz_bounded_isCompact`, proving compactness of uniformly
  bounded `lam`-Lipschitz function families `{f : C(K, ℝ) | LipschitzWith lam f ∧ ∀ u, |f u| ≤ R}`.
- **Corollary 6** (`\label{col:lip}`, repaired): `lipschitz_operator_sample_complexity`, giving
  an explicit volumetric covering upper bound `(1 + 32 * diam(K) * max Λ 1 * (lam + 1) / ε) ^ d`
  on a sufficient sample dimension `M` via `TauCeti.exists_finset_isCover_of_subset_closedBall`.

## Source correspondence

In `arXiv:1910.01545v1`:
- `sections/problem_setup.tex:68-83` and `sections/proofs.tex:206-208`
  (`Theorem 5`, `\label{thm:sample_bounds}`): `finite_nn_uniform_operator_approximation`,
  `finite_nn_uniform_operator_approximation_of_lipschitz_cover`.
- `sections/problem_setup.tex:86-87` and `sections/proofs.tex:211-214`
  (`Corollary 6`, `\label{col:lip}`): `lipschitz_bounded_isCompact`,
  `lipschitz_operator_sample_complexity`.

## Formalization notes

See `Errata.lean` and `README.md` (`## Formalization Notes`) for counterexamples and statement
clarifications for Theorem 5 and Corollary 6:
1. Continuous functions in `C(K, ℝ)` need not have finite Lipschitz constants (`sqrtUnitInterval`);
   `finite_nn_uniform_operator_approximation` handles arbitrary compact `E` via uniform continuity,
   while `finite_nn_uniform_operator_approximation_of_lipschitz_cover` handles Lipschitz families.
2. Universal quantification over arbitrary affine interpolators `Interp_{S_Y}` in Theorem 5 fails
   for oscillatory affine interpolators (`exists_affine_interp_no_uniform_approx`); the
   formalization establishes existential existence of the stable linear partition-of-unity
   interpolator `pouInterpCLM`.
3. The unbounded set `{f : C(K, ℝ) | LipschitzWith lam f}` is non-compact
   (`not_isCompact_lipschitzSet`), requiring a uniform value bound `|f u| ≤ R`.
4. Inverse-modulus scaling satisfies `(ε / (4 * Λ)) / 4 = ε / (16 * Λ)` rather than `16 * ε / Λ`,
   and the volumetric covering bound gives an upper bound on a sufficient sample size `M` with `Λ`
   in the numerator and radius `Metric.diam K`.
-/

public section

namespace Papers.arxiv_1910_01545

open Metric Set
open scoped NNReal

/-! ### Theorem 5: Uniform Approximation by Sampled Finite Neural Networks (`thm:sample_bounds`) -/

section SampleBounds

/-- Auxiliary single-sample-set approximation for a continuous operator `D : C(K, ℝ) → C(K, ℝ)` on
a compact family `E`, given a point-evaluation sample factorization on `E ∪ (D '' E)` with error
tolerance `min (ε / 4) δ_D` and decoder norm `≤ 1`. -/
private lemma approx_of_joint_sampleFactorization {d M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {D : C(K, ℝ) → C(K, ℝ)} (hD : Continuous D)
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {ε δD : ℝ} (hε : 0 < ε)
    (hmod : ∀ φ ∈ E, ∀ ψ : C(K, ℝ), dist ψ φ < δD → dist (D ψ) (D φ) < ε / 8)
    (x : Fin M → K)
    (sf : SampleFactorization (E ∪ D '' E) M (min (ε / 4) δD))
    (hsf_enc : sf.encode = pointEvalCLM x) (hsf_dec : ‖sf.decode‖ ≤ 1) :
    ∃ (N : ℕ) (T₁ : NeuralNetwork.AffineLayer M N) (T₂ : NeuralNetwork.AffineLayer N M),
      0 < N ∧
      ApproxCommutesOn E ε
        (fun φ ↦ sf.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (pointEvalCLM x φ)))))
        D := by
  have henc_norm : ‖sf.encode‖ ≤ 1 := by
    rw [hsf_enc]
    exact norm_pointEvalCLM_le_one x
  have hE_enc_comp : IsCompact (sf.encode '' E) := hE.image sf.encode.continuous
  let G : (Fin M → ℝ) → (Fin M → ℝ) := fun z ↦ sf.encode (D (sf.decode z))
  have hG_cont : Continuous G := sf.encode.continuous.comp (hD.comp sf.decode.continuous)
  obtain ⟨N, T₁, T₂, hN_pos, hnn⟩ :=
    exists_twoLayer_affine_approx_compact hg hg_np hE_enc_comp hG_cont (half_pos hε)
  obtain ⟨η₁, hη₁_lt, hη₁_bound⟩ := (approxCommutesOn_def _ _ _ _).mp hnn
  have hfact_bound : ∀ φ ∈ E, dist (sf.decode (G (sf.encode φ))) (D φ) ≤ 3 * ε / 8 := by
    intro φ hφ
    have hφ_recon : dist (sf.decode (sf.encode φ)) φ < δD :=
      (sf.approx_id.lt (Or.inl hφ)).trans_le (min_le_right _ _)
    have hD_err : dist (D (sf.decode (sf.encode φ))) (D φ) < ε / 8 :=
      hmod φ hφ (sf.decode (sf.encode φ)) hφ_recon
    have hlin : dist (sf.decode (sf.encode (D (sf.decode (sf.encode φ)))))
        (sf.decode (sf.encode (D φ))) ≤ ε / 8 := by
      rw [dist_eq_norm, ← map_sub, ← map_sub]
      calc ‖sf.decode (sf.encode (D (sf.decode (sf.encode φ)) - D φ))‖
        _ ≤ ‖sf.decode‖ * ‖sf.encode (D (sf.decode (sf.encode φ)) - D φ)‖ :=
            sf.decode.le_opNorm _
        _ ≤ 1 * (‖sf.encode‖ * ‖D (sf.decode (sf.encode φ)) - D φ‖) :=
            mul_le_mul hsf_dec (sf.encode.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * dist (D (sf.decode (sf.encode φ))) (D φ)) := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right henc_norm (norm_nonneg _)) zero_le_one
        _ ≤ 1 * (1 * (ε / 8)) := by gcongr
        _ = ε / 8 := by ring
    have hDφ_recon : dist (sf.decode (sf.encode (D φ))) (D φ) < ε / 4 :=
      (sf.approx_id.lt (Or.inr (mem_image_of_mem D hφ))).trans_le (min_le_left _ _)
    have htri := dist_triangle (sf.decode (G (sf.encode φ))) (sf.decode (sf.encode (D φ))) (D φ)
    linarith
  refine ⟨N, T₁, T₂, hN_pos, (approxCommutesOn_def _ _ _ _).mpr
    ⟨max η₁ 0 + 3 * ε / 8, by linarith [max_lt hη₁_lt (half_pos hε)], fun φ hφ ↦ ?_⟩⟩
  have hleft :
      dist (sf.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (pointEvalCLM x φ)))))
        (sf.decode (G (sf.encode φ))) ≤ max η₁ 0 := by
    rw [← hsf_enc, dist_eq_norm, ← map_sub]
    calc ‖sf.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sf.encode φ))) -
            G (sf.encode φ))‖
      _ ≤ ‖sf.decode‖ *
            ‖T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sf.encode φ))) -
              G (sf.encode φ)‖ := sf.decode.le_opNorm _
      _ ≤ 1 * dist (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sf.encode φ))))
            (G (sf.encode φ)) := by
          rw [dist_eq_norm]
          exact mul_le_mul hsf_dec le_rfl (norm_nonneg _) zero_le_one
      _ = dist (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sf.encode φ))))
            (G (sf.encode φ)) := one_mul _
      _ ≤ η₁ := hη₁_bound (sf.encode φ) (mem_image_of_mem _ hφ)
      _ ≤ max η₁ 0 := le_max_left _ _
  exact (dist_triangle _ (sf.decode (G (sf.encode φ))) _).trans
    (add_le_add hleft (hfact_bound φ hφ))

/-- **Theorem 5** (`\label{thm:sample_bounds}`, general compact domain form): Let `K ⊆ ℝ^d` be
compact, `D : C(K, ℝ) → C(K, ℝ)` be continuous, `E ⊆ C(K, ℝ)` be compact, `g : ℝ → ℝ` be
continuous and non-polynomial, and `ε > 0`. Then there exist a finite sample count `M : ℕ`,
injective sample nodes `x : Fin M → K`, a continuous linear interpolator
`interp : (Fin M → ℝ) →L[ℝ] C(K, ℝ)` satisfying `interp y (x j) = y j`, and a two-layer finite
neural network `(T₁, T₂)` of hidden width `N > 0` such that
`φ ↦ interp (T₂.eval (multidimAct g (T₁.eval (pointEvalCLM x φ))))` `ε`-approximately commutes
with `D` on `E`. -/
theorem finite_nn_uniform_operator_approximation {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {D : C(K, ℝ) → C(K, ℝ)} (hD : Continuous D)
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N : ℕ) (x : Fin M → K) (_ : Function.Injective x)
      (interp : (Fin M → ℝ) →L[ℝ] C(K, ℝ))
      (T₁ : NeuralNetwork.AffineLayer M N) (T₂ : NeuralNetwork.AffineLayer N M),
      0 < N ∧
      (∀ (y : Fin M → ℝ) (j : Fin M), interp y (x j) = y j) ∧
      ApproxCommutesOn E ε
        (fun φ ↦ interp (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (pointEvalCLM x φ)))))
        D := by
  obtain ⟨δD, hδD, hmod⟩ := exists_delta_ambient_of_isCompact hE hD (by positivity : 0 < ε / 8)
  have hED_comp : IsCompact (E ∪ D '' E) := hE.union (hE.image hD)
  obtain ⟨M, x, hx_inj, sf, hsf_enc, hsf_dec⟩ :=
    exists_sampleFactorization_of_isCompact hED_comp (lt_min (div_pos hε zero_lt_four) hδD)
  obtain ⟨N, T₁, T₂, hN_pos, happrox⟩ :=
    approx_of_joint_sampleFactorization hD hE hg hg_np hε hmod x sf hsf_enc hsf_dec
  refine ⟨M, N, x, hx_inj, sf.decode, T₁, T₂, hN_pos, fun y j ↦ ?_, happrox⟩
  have hretract := congr_fun (sf.exact_retract y) j
  simpa [hsf_enc, pointEvalCLM_apply] using hretract

/-- **Theorem 5** (`\label{thm:sample_bounds}`, Lipschitz-cover form matching `(6)`): When every
function in `E ∪ D '' E` is `lam`-Lipschitz and `D` has Lipschitz modulus `Λ > 0`, any finite
`γ₀`-cover `S ⊆ K` of `K` with `γ₀ ≤ ε / (16 * max Λ 1 * (lam + 1))` suffices as the shared
input/output sample set `S_X = S_Y = S` (`Set.range x = (S : Set K)`) for uniform
`ε`-approximation by a two-layer finite neural network and `pouInterpCLM`. -/
theorem finite_nn_uniform_operator_approximation_of_lipschitz_cover {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {lam : ℝ≥0} {Λ : ℝ} (hΛ : 0 < Λ)
    {D : C(K, ℝ) → C(K, ℝ)}
    (hD_lip : ∀ f₁ f₂ : C(K, ℝ), dist (D f₁) (D f₂) ≤ Λ * dist f₁ f₂)
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    (hE_lip : ∀ f ∈ E, LipschitzWith lam f)
    (hDE_lip : ∀ f ∈ E, LipschitzWith lam (D f))
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {ε : ℝ} (hε : 0 < ε)
    (S : Finset K) {γ₀ : ℝ} (hγ₀_pos : 0 < γ₀)
    (hγ₀_le : γ₀ ≤ ε / (16 * max Λ 1 * ((lam : ℝ) + 1)))
    (hcov : ∀ u : K, ∃ s ∈ S, dist u s ≤ γ₀) :
    ∃ (N : ℕ) (x : Fin S.card → K) (_ : Function.Injective x)
      (interp : (Fin S.card → ℝ) →L[ℝ] C(K, ℝ))
      (T₁ : NeuralNetwork.AffineLayer S.card N) (T₂ : NeuralNetwork.AffineLayer N S.card),
      0 < N ∧
      Set.range x = (S : Set K) ∧
      (∀ (y : Fin S.card → ℝ) (j : Fin S.card), interp y (x j) = y j) ∧
      ApproxCommutesOn E ε
        (fun φ ↦ interp (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (pointEvalCLM x φ)))))
        D := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let x : Fin S.card → K := fun i ↦ (e i : K)
  have hx_inj : Function.Injective x := Subtype.val_injective.comp e.injective
  have hx_range : Set.range x = (S : Set K) := by
    ext u
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hu
      exact ⟨e.symm ⟨u, hu⟩, by simp [x]⟩
  let γ : ℝ := 2 * γ₀
  have hγ : 0 < γ := by positivity
  have hcov_ball : ∀ u : K, ∃ i : Fin S.card, dist u (x i) < γ := by
    intro u
    obtain ⟨s, hs, hus⟩ := hcov u
    refine ⟨e.symm ⟨s, hs⟩, ?_⟩
    have hus' : dist u (x (e.symm ⟨s, hs⟩)) ≤ γ₀ := by simpa [x] using hus
    exact hus'.trans_lt (by linarith)
  let enc := pointEvalCLM x
  let interp := pouInterpCLM x hx_inj hγ hcov_ball
  have hD_cont : Continuous D := by
    refine Metric.continuous_iff.mpr fun f₁ η hη ↦ ?_
    refine ⟨η / Λ, div_pos hη hΛ, fun f₂ hf₂ ↦ ?_⟩
    calc dist (D f₂) (D f₁) ≤ Λ * dist f₂ f₁ := hD_lip f₂ f₁
      _ < Λ * (η / Λ) := mul_lt_mul_of_pos_left hf₂ hΛ
      _ = η := by field_simp [hΛ.ne']
  have hinterp_err : ∀ {f : C(K, ℝ)}, LipschitzWith lam f →
      ‖interp (enc f) - f‖ ≤ ε / (8 * max Λ 1) := by
    intro f hf_lip
    refine (norm_pouInterpCLM_pointEval_sub_le x hx_inj hγ hcov_ball
      (by positivity : 0 ≤ ε / (8 * max Λ 1)) fun i u hu ↦ ?_)
    have hlip_dist : |f (x i) - f u| ≤ (lam : ℝ) * dist u (x i) := by
      rw [← Real.dist_eq, dist_comm u (x i)]
      exact hf_lip.dist_le_mul (x i) u
    have hlam_le : (lam : ℝ) * dist u (x i) ≤ ((lam : ℝ) + 1) * (2 * γ₀) := by
      have h1 : (lam : ℝ) * dist u (x i) ≤ (lam : ℝ) * (2 * γ₀) :=
        mul_le_mul_of_nonneg_left hu.le lam.coe_nonneg
      nlinarith [hγ₀_pos]
    have hmax_pos : (0 : ℝ) < max Λ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hlam1_pos : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
    calc |f (x i) - f u| ≤ ((lam : ℝ) + 1) * (2 * γ₀) := hlip_dist.trans hlam_le
      _ ≤ ((lam : ℝ) + 1) * (2 * (ε / (16 * max Λ 1 * ((lam : ℝ) + 1)))) := by
          gcongr
      _ = ε / (8 * max Λ 1) := by
          field_simp [hmax_pos.ne', hlam1_pos.ne']
          ring
  have hG_cont : Continuous (fun z : Fin S.card → ℝ ↦ enc (D (interp z))) :=
    enc.continuous.comp (hD_cont.comp interp.continuous)
  obtain ⟨N, T₁, T₂, hN_pos, hnn⟩ :=
    exists_twoLayer_affine_approx_compact hg hg_np (hE.image enc.continuous) hG_cont (half_pos hε)
  obtain ⟨η₁, hη₁_lt, hη₁_bound⟩ := (approxCommutesOn_def _ _ _ _).mp hnn
  have henc_norm : ‖enc‖ ≤ 1 := norm_pointEvalCLM_le_one x
  have hinterp_norm : ‖interp‖ ≤ 1 := opNorm_pouInterpCLM_le_one x hx_inj hγ hcov_ball
  refine ⟨N, x, hx_inj, interp, T₁, T₂, hN_pos, hx_range, fun y j ↦ ?_, ?_⟩
  · simpa [interp, pointEvalCLM_apply] using
      congr_fun (pointEvalCLM_comp_pouInterpCLM x hx_inj hγ hcov_ball y) j
  refine (approxCommutesOn_def _ _ _ _).mpr
    ⟨max η₁ 0 + ε / 4, by linarith [max_lt hη₁_lt (half_pos hε)], fun φ hφ ↦ ?_⟩
  have hleft :
      dist (interp (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (enc φ)))))
        (interp (enc (D (interp (enc φ))))) ≤ max η₁ 0 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖interp (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (enc φ))) -
            enc (D (interp (enc φ))))‖
      _ ≤ ‖interp‖ *
            ‖T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (enc φ))) -
              enc (D (interp (enc φ)))‖ := interp.le_opNorm _
      _ ≤ 1 * dist (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (enc φ))))
            (enc (D (interp (enc φ)))) := by
          rw [dist_eq_norm]
          exact mul_le_mul hinterp_norm le_rfl (norm_nonneg _) zero_le_one
      _ ≤ η₁ := by
          rw [one_mul]
          exact hη₁_bound (enc φ) (mem_image_of_mem enc hφ)
      _ ≤ max η₁ 0 := le_max_left _ _
  have hmid : dist (interp (enc (D (interp (enc φ))))) (interp (enc (D φ))) ≤ ε / 8 := by
    have hmax_pos : (0 : ℝ) < max Λ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hφ_recon : dist (interp (enc φ)) φ ≤ ε / (8 * max Λ 1) := by
      rw [dist_eq_norm]
      exact hinterp_err (hE_lip φ hφ)
    have hD_err : dist (D (interp (enc φ))) (D φ) ≤ ε / 8 := by
      calc dist (D (interp (enc φ))) (D φ)
        _ ≤ Λ * dist (interp (enc φ)) φ := hD_lip _ _
        _ ≤ Λ * (ε / (8 * max Λ 1)) := mul_le_mul_of_nonneg_left hφ_recon hΛ.le
        _ ≤ max Λ 1 * (ε / (8 * max Λ 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left Λ 1) (by positivity)
        _ = ε / 8 := by field_simp [hmax_pos.ne']
    rw [dist_eq_norm, ← map_sub, ← map_sub]
    calc ‖interp (enc (D (interp (enc φ)) - D φ))‖
      _ ≤ ‖interp‖ * ‖enc (D (interp (enc φ)) - D φ)‖ := interp.le_opNorm _
      _ ≤ 1 * (‖enc‖ * ‖D (interp (enc φ)) - D φ‖) :=
          mul_le_mul hinterp_norm (enc.le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * dist (D (interp (enc φ))) (D φ)) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right henc_norm (norm_nonneg _)) zero_le_one
      _ ≤ ε / 8 := by linarith
  have hright : dist (interp (enc (D φ))) (D φ) ≤ ε / 8 := by
    rw [dist_eq_norm]
    have h1 : ε / (8 * max Λ 1) ≤ ε / 8 :=
      div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith [le_max_right Λ 1])
    exact (hinterp_err (hDE_lip φ hφ)).trans h1
  have htri1 := dist_triangle
    (interp (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (enc φ)))))
    (interp (enc (D (interp (enc φ))))) (D φ)
  have htri2 := dist_triangle
    (interp (enc (D (interp (enc φ)))))
    (interp (enc (D φ))) (D φ)
  linarith

end SampleBounds

/-! ### Arzelà–Ascoli Compactness and Corollary 6 (`col:lip`) -/

section LipschitzSampleComplexity

/-- **Arzelà–Ascoli compactness** for uniformly bounded `lam`-Lipschitz continuous functions on
a compact domain `K ⊆ EuclideanSpace ℝ (Fin d)`:
`{f : C(K, ℝ) | LipschitzWith lam f ∧ ∀ u, |f u| ≤ R}` is compact in `C(K, ℝ)`. -/
theorem lipschitz_bounded_isCompact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (lam : ℝ≥0) (R : ℝ) :
    IsCompact {f : C(K, ℝ) | LipschitzWith lam f ∧ ∀ u : K, |f u| ≤ R} := by
  let S : Set C(K, ℝ) := {f : C(K, ℝ) | LipschitzWith lam f ∧ ∀ u : K, |f u| ≤ R}
  change IsCompact S
  have hS_eq : S =
      (⋂ u : K, ⋂ v : K, {f : C(K, ℝ) | dist (f u) (f v) ≤ (lam : ℝ) * dist u v}) ∩
      (⋂ u : K, {f : C(K, ℝ) | |f u| ≤ R}) := by
    ext f
    simp only [S, mem_inter_iff, mem_iInter, mem_ofPred_eq, lipschitzWith_iff_dist_le_mul]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine IsClosed.inter (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_)
        (isClosed_iInter fun u ↦ ?_)
    · exact isClosed_le ((ContinuousMap.evalCLM ℝ u).continuous.dist
        (ContinuousMap.evalCLM ℝ v).continuous) continuous_const
    · exact isClosed_le (ContinuousMap.evalCLM ℝ u).continuous.abs
        continuous_const
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_, hS_closed.isComplete⟩
  let γ : ℝ := ε / (4 * ((lam : ℝ) + 1))
  have hγ : 0 < γ := div_pos hε (by positivity)
  obtain ⟨tK, htK_fin, htK_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := K)).totallyBounded γ hγ
  let C_K : Finset K := htK_fin.toFinset
  let M : ℕ := C_K.card
  let e : Fin M ≃ C_K := C_K.equivFin.symm
  let x : Fin M → K := fun i ↦ (e i : K)
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hcov : ∀ u : K, ∃ i : Fin M, dist u (x i) < γ := by
    intro u
    obtain ⟨s, hs, hus⟩ := mem_iUnion₂.mp (htK_cov (mem_univ u))
    exact ⟨e.symm ⟨s, htK_fin.mem_toFinset.mpr hs⟩, by simpa [x] using hus⟩
  let enc := pointEvalCLM x
  let dec := pouInterpCLM x hx hγ hcov
  let B : Set (Fin M → ℝ) := Set.pi univ (fun _ : Fin M ↦ Icc (-R) R)
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨T_fin, hT_fin, hT_cov⟩ :=
    Metric.totallyBounded_iff.mp hB_comp.totallyBounded (ε / 4) (by positivity)
  refine ⟨dec '' T_fin, hT_fin.image dec, fun f hf ↦ ?_⟩
  have hf_B : enc f ∈ B := by
    intro i _
    simpa [enc, pointEvalCLM_apply] using abs_le.mp (hf.2 (x i))
  obtain ⟨y, hy_mem, hfy_ball⟩ := mem_iUnion₂.mp (hT_cov hf_B)
  refine mem_iUnion₂.mpr ⟨dec y, mem_image_of_mem dec hy_mem, ?_⟩
  rw [mem_ball]
  have hrecon : dist f (dec (enc f)) ≤ ε / 4 := by
    rw [dist_comm, dist_eq_norm]
    refine norm_pouInterpCLM_pointEval_sub_le x hx hγ hcov (by positivity) fun i u hu ↦ ?_
    have hlip : |f (x i) - f u| ≤ (lam : ℝ) * dist (x i) u := by
      rw [← Real.dist_eq]
      exact hf.1.dist_le_mul (x i) u
    calc |f (x i) - f u| ≤ (lam : ℝ) * dist (x i) u := hlip
      _ = (lam : ℝ) * dist u (x i) := by rw [dist_comm]
      _ ≤ (lam : ℝ) * γ := mul_le_mul_of_nonneg_left hu.le lam.coe_nonneg
      _ ≤ ((lam : ℝ) + 1) * γ := by nlinarith [hγ.le]
      _ = ε / 4 := by
          have hlam1 : (lam : ℝ) + 1 ≠ 0 := by positivity
          change ((lam : ℝ) + 1) * (ε / (4 * ((lam : ℝ) + 1))) = ε / 4
          field_simp [hlam1]
  have hdec_dist : dist (dec (enc f)) (dec y) < ε / 4 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖dec (enc f - y)‖ ≤ ‖dec‖ * ‖enc f - y‖ := dec.le_opNorm _
      _ ≤ 1 * dist (enc f) y := by
          rw [dist_eq_norm]
          exact mul_le_mul (opNorm_pouInterpCLM_le_one x hx hγ hcov) le_rfl (norm_nonneg _)
            zero_le_one
      _ = dist (enc f) y := one_mul _
      _ < ε / 4 := mem_ball.mp hfy_ball
  calc dist f (dec y) ≤ dist f (dec (enc f)) + dist (dec (enc f)) (dec y) := dist_triangle _ _ _
    _ < ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hrecon hdec_dist
    _ < ε := by linarith

/-- **Corollary 6** (`\label{col:lip}`, repaired): Let `K ⊆ EuclideanSpace ℝ (Fin d)` be a nonempty
compact domain, `E := {f : C(K, ℝ) | LipschitzWith lam f ∧ ∀ u, |f u| ≤ R}` be a uniformly bounded
`lam`-Lipschitz family, `D : C(K, ℝ) → C(K, ℝ)` be `Λ`-Lipschitz (`Λ > 0`) mapping `E` into
`lam`-Lipschitz functions, `g : ℝ → ℝ` be continuous and non-polynomial, and `ε > 0`. Then there
exists a finite sample count `M` bounded above by
`(1 + 32 * Metric.diam K * max Λ 1 * ((lam : ℝ) + 1) / ε) ^ d`, injective sample nodes
`x : Fin M → K`, a continuous interpolator `interp : (Fin M → ℝ) →L[ℝ] C(K, ℝ)` with
`interp y (x j) = y j`, and a two-layer finite neural network `(T₁, T₂)` of hidden width `N > 0`
uniformly `ε`-approximating `D` on `E`. -/
theorem lipschitz_operator_sample_complexity {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K] (hne : K.Nonempty)
    (lam : ℝ≥0) (R : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    {D : C(K, ℝ) → C(K, ℝ)}
    (hD_lip : ∀ f₁ f₂ : C(K, ℝ), dist (D f₁) (D f₂) ≤ Λ * dist f₁ f₂)
    (hD_range : ∀ f ∈ {f : C(K, ℝ) | LipschitzWith lam f ∧ ∀ u : K, |f u| ≤ R},
      LipschitzWith lam (D f))
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {ε : ℝ} (hε : 0 < ε) :
    let E : Set C(K, ℝ) := {f : C(K, ℝ) | LipschitzWith lam f ∧ ∀ u : K, |f u| ≤ R}
    ∃ (M N : ℕ) (x : Fin M → K) (_ : Function.Injective x)
      (interp : (Fin M → ℝ) →L[ℝ] C(K, ℝ))
      (T₁ : NeuralNetwork.AffineLayer M N) (T₂ : NeuralNetwork.AffineLayer N M),
      0 < N ∧
      (M : ℝ) ≤ (1 + 32 * Metric.diam K * max Λ 1 * ((lam : ℝ) + 1) / ε) ^ d ∧
      (∀ (y : Fin M → ℝ) (j : Fin M), interp y (x j) = y j) ∧
      ApproxCommutesOn E ε
        (fun φ ↦ interp (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (pointEvalCLM x φ)))))
        D := by
  intro E
  have hE_comp : IsCompact E := lipschitz_bounded_isCompact lam R
  have hmax_pos : (0 : ℝ) < max Λ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlam1_pos : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
  let γ₀_real : ℝ := ε / (16 * max Λ 1 * ((lam : ℝ) + 1))
  have hγ₀_pos : 0 < γ₀_real := div_pos hε (by positivity)
  let γ₀ : ℝ≥0 := ⟨γ₀_real, hγ₀_pos.le⟩
  have hγ₀_ne : γ₀ ≠ 0 := fun h0 ↦ hγ₀_pos.ne' (congrArg NNReal.toReal h0)
  obtain ⟨x₀, hx₀⟩ := hne
  let r : ℝ≥0 := ⟨Metric.diam K, Metric.diam_nonneg⟩
  have hK_sub : K ⊆ Metric.closedBall x₀ (r : ℝ) := fun y hy ↦
    Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hK.isBounded hy hx₀)
  obtain ⟨S_amb, hS_sub, hS_cov, hS_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hγ₀_ne hK_sub
  let emb : S_amb ↪ K :=
    ⟨fun p ↦ ⟨p.1, hS_sub p.2⟩, fun p q hpq ↦ Subtype.ext (Subtype.mk.inj hpq)⟩
  let S : Finset K := S_amb.attach.map emb
  have hS_card_eq : S.card = S_amb.card := by simp [S]
  have hS_cover : ∀ u : K, ∃ s ∈ S, dist u s ≤ γ₀_real := by
    intro u
    have hu_union := (Metric.isCover_iff_subset_iUnion_closedBall.mp hS_cov) u.2
    obtain ⟨c, hc_mem, huc⟩ := mem_iUnion₂.mp hu_union
    refine ⟨⟨c, hS_sub hc_mem⟩, Finset.mem_map.mpr ⟨⟨c, hc_mem⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [Subtype.dist_eq]
    exact Metric.mem_closedBall.mp huc
  obtain ⟨N, x, hx_inj, interp, T₁, T₂, hN_pos, _, hretract, happrox⟩ :=
    finite_nn_uniform_operator_approximation_of_lipschitz_cover hΛ hD_lip hE_comp
      (fun f hf ↦ hf.1) hD_range hg hg_np hε S hγ₀_pos le_rfl hS_cover
  refine ⟨S.card, N, x, hx_inj, interp, T₁, T₂, hN_pos, ?_, hretract, happrox⟩
  rw [← hS_card_eq, finrank_euclideanSpace_fin] at hS_card
  have hbase_eq : 1 + 2 * (r : ℝ) / (γ₀ : ℝ) =
      1 + 32 * Metric.diam K * max Λ 1 * ((lam : ℝ) + 1) / ε := by
    change 1 + 2 * Metric.diam K / (ε / (16 * max Λ 1 * ((lam : ℝ) + 1))) =
      1 + 32 * Metric.diam K * max Λ 1 * ((lam : ℝ) + 1) / ε
    field_simp [hε.ne', hmax_pos.ne', hlam1_pos.ne']
    ring
  rwa [hbase_eq] at hS_card

end LipschitzSampleComplexity

end Papers.arxiv_1910_01545
