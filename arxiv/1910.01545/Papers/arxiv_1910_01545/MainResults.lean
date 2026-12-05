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

public import Papers.arxiv_1910_01545.LayerApproximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
import Mathlib.Topology.CompactOpen

/-!
# Universal Approximation Theorems for Infinite-Dimensional Neural Networks

This module formalizes the core universal approximation theorems of Guss and Salakhutdinov
(`arXiv:1910.01545v1`):

- Theorem 10 (`\label{thm:neural_map_factorization}`): `neural_map_factorization`
- Theorem 2 (`\label{thm:operator}`): `universal_approximation_operator_layers` and
  `closure_operatorNet_eq`
- Theorem 3 (`\label{thm:fb}`): `universal_approximation_functional_basis_layers` and
  `closure_functionalBasisNet_eq`
- Theorem 4 (`\label{thm:basis}`): `universal_approximation_basis_layers`,
  `universal_approximation_basis_layers_pi`, and `closure_basisNet_eq`

## Source correspondence

In `arXiv:1910.01545v1`:
- `sections/proofs.tex:128-166` (`Theorem 10`, `\label{thm:neural_map_factorization}`):
  `neural_map_factorization`.
- `sections/problem_setup.tex:36-41` and `sections/proofs.tex:191-204`
  (`Theorem 2`, `\label{thm:operator}`): `universal_approximation_operator_layers`,
  `closure_operatorNet_eq`.
- `sections/problem_setup.tex:46-51` and `sections/proofs.tex:191-204`
  (`Theorem 3`, `\label{thm:fb}`): `universal_approximation_functional_basis_layers`,
  `closure_functionalBasisNet_eq`.
- `sections/problem_setup.tex:54-59` and `sections/proofs.tex:191-204`
  (`Theorem 4`, `\label{thm:basis}`): `universal_approximation_basis_layers`,
  `universal_approximation_basis_layers_pi`, `closure_basisNet_eq`.

## Formalization notes

1. Theorems 2 and 3 (together with Lemma 11) implicitly require `HasFullLebesgueSupport K` on the
   compact input domain `K` (as used in `sections/appendix.tex:55` via positive Lebesgue measure of
   balls in `K`); on Lebesgue-null compact sets such as `{0} ⊆ ℝ`, integral operators vanish
   identically and cannot separate distinct continuous inputs.
2. In Theorem 4 (`sections/problem_setup.tex:56, 58`), the displayed formula omits the hidden-layer
   bias `b_i` from `g(W_i^T x + b_i)` (despite quantifying `b ∈ ℝ^N`), and the layer composition
   notation swaps the order to `T^{\mathfrak{n}} ∘ g ∘ T^{\mathfrak{b}}`; the formalization uses the
   well-typed composition `T^{\mathfrak{b}} ∘ g ∘ T^{\mathfrak{n}}` (`realizeBasisNet`) with bias
   `b ∈ ℝ^N`.
-/

public section

namespace Papers.arxiv_1910_01545

open Metric Set
open scoped NNReal

/-! ### Auxiliary Ambient Uniform Continuity, Padding, and Hidden-Domain Factorizations -/

section Helpers

/-- Uniform continuity of an ambient continuous map `F : X → Y` around a compact subset `E ⊆ X`:
for any `η > 0`, there exists `δ > 0` such that `dist h f < δ` with `f ∈ E` implies
`dist (F h) (F f) < η` even when `h` does not lie in `E`. -/
theorem exists_delta_ambient_of_isCompact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} (hE : IsCompact E) {F : X → Y} (hF : Continuous F) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ f ∈ E, ∀ h : X, dist h f < δ → dist (F h) (F f) < η := by
  have hopen : ∀ x : X, ∃ r > 0, ∀ z : X, dist z x < r → dist (F z) (F x) < η / 2 :=
    fun x ↦ Metric.continuousAt_iff.mp hF.continuousAt (η / 2) (half_pos hη)
  choose r hr_pos hr_ball using hopen
  have hcov : E ⊆ ⋃ x ∈ E, ball x (r x / 2) := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (half_pos (hr_pos x))⟩
  obtain ⟨t, _, ht_fin, ht_cov⟩ :=
    hE.elim_finite_subcover_image (fun x _ ↦ isOpen_ball) hcov
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · refine ⟨1, zero_lt_one, fun f hf ↦ False.elim ?_⟩
    simpa using ht_cov hf
  · set T : Finset X := ht_fin.toFinset
    have hT_ne : T.Nonempty := ht_fin.toFinset_nonempty.mpr ht_ne
    set δ : ℝ := T.inf' hT_ne fun x ↦ r x / 2
    have hδ : 0 < δ := (Finset.lt_inf'_iff hT_ne).mpr fun x _ ↦ half_pos (hr_pos x)
    refine ⟨δ, hδ, fun f hf h hhf ↦ ?_⟩
    obtain ⟨x, hx_t, hfx⟩ := mem_iUnion₂.mp (ht_cov hf)
    have hx_T : x ∈ T := ht_fin.mem_toFinset.mpr hx_t
    have hδ_le : δ ≤ r x / 2 := Finset.inf'_le (fun z ↦ r z / 2) hx_T
    have hfx_lt : dist f x < r x :=
      (mem_ball.mp hfx).trans (half_lt_self (hr_pos x))
    have hhx_lt : dist h x < r x := by
      calc dist h x ≤ dist h f + dist f x := dist_triangle h f x
        _ < δ + r x / 2 := add_lt_add hhf (mem_ball.mp hfx)
        _ ≤ r x / 2 + r x / 2 := add_le_add_left hδ_le _
        _ = r x := add_halves (r x)
    calc dist (F h) (F f)
      _ ≤ dist (F h) (F x) + dist (F f) (F x) := dist_triangle_right _ _ _
      _ < η / 2 + η / 2 := add_lt_add (hr_ball x h hhx_lt) (hr_ball x f hfx_lt)
      _ = η := add_halves η

private lemma continuous_pi_of_euclidean {d M₂ : ℕ}
    {f : (Fin d → ℝ) → (Fin M₂ → ℝ)} (hf : Continuous f) :
    ∀ j : Fin M₂, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f x.ofLp j) := by
  intro j
  exact (continuous_apply j).comp (hf.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))

/-- Finite-dimensional non-polynomial universal approximation in the sup-norm on `Fin M₁ → ℝ` and
`Fin M₂ → ℝ` with a strictly positive hidden width `N > 0` (`N = H + 1`). -/
theorem exists_twoLayer_affine_approx_compact {M₁ M₂ : ℕ}
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {S : Set (Fin M₁ → ℝ)} (hS : IsCompact S)
    {G : (Fin M₁ → ℝ) → (Fin M₂ → ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (T₁ : NeuralNetwork.AffineLayer M₁ N) (T₂ : NeuralNetwork.AffineLayer N M₂),
      0 < N ∧
      ApproxCommutesOn S ε
        (fun z ↦ T₂.eval (NeuralNetwork.multidimAct g (T₁.eval z))) G := by
  let K_euclid : Set (EuclideanSpace ℝ (Fin M₁)) := WithLp.toLp 2 '' S
  have hK_comp : IsCompact K_euclid := hS.image (PiLp.continuous_toLp 2 (fun _ : Fin M₁ ↦ ℝ))
  obtain ⟨H, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial hg hg_np
      (ℓ := M₂) (K := K_euclid) (f := fun x ↦ G x.ofLp) (ε := ε / 2)
      hK_comp (fun j ↦ (continuous_pi_of_euclidean hG j).continuousOn) (half_pos hε)
  let W₁' : Matrix (Fin (H + 1)) (Fin M₁) ℝ :=
    Matrix.of fun i j ↦ Fin.lastCases 0 (fun k ↦ W₁ k j) i
  let b₁' : Fin (H + 1) → ℝ := Fin.lastCases 0 b₁
  let W₂' : Matrix (Fin M₂) (Fin (H + 1)) ℝ :=
    Matrix.of fun r i ↦ Fin.lastCases 0 (fun k ↦ W₂ r k) i
  let T₁ : NeuralNetwork.AffineLayer M₁ (H + 1) := ⟨W₁', b₁'⟩
  let T₂ : NeuralNetwork.AffineLayer (H + 1) M₂ := ⟨W₂', 0⟩
  have heq : ∀ (z : Fin M₁ → ℝ) (r : Fin M₂),
      T₂.eval (NeuralNetwork.multidimAct g (T₁.eval z)) r =
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize g z r := by
    intro z r
    rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply]
    simp only [T₂, T₁, NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply, add_zero,
      Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply]
    rw [Fin.sum_univ_castSucc]
    have hlast : W₂' r (Fin.last H) *
        g ((∑ j : Fin M₁, W₁' (Fin.last H) j * z j) + b₁' (Fin.last H)) = 0 := by
      simp [W₂']
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [W₂', W₁', b₁']
  refine ⟨H + 1, T₁, T₂, Nat.succ_pos H, (approxCommutesOn_def _ _ _ _).mpr ?_⟩
  refine ⟨ε / 2, half_lt_self hε, fun z hz ↦ ?_⟩
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Real.norm_eq_abs, Pi.sub_apply, heq z r]
  have hz_euclid : (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin M₁)) ∈ K_euclid :=
    mem_image_of_mem _ hz
  have hcomp := (happrox (WithLp.toLp 2 z) hz_euclid).2 r
  exact hcomp.le

private noncomputable def unitBallHiddenDomain (d'' : ℕ) : Set (EuclideanSpace ℝ (Fin d'')) :=
  Metric.closedBall 0 1

private lemma unitBallHiddenDomain_def (d'' : ℕ) :
    unitBallHiddenDomain d'' = Metric.closedBall 0 1 := rfl

private lemma isCompact_unitBallHiddenDomain (d'' : ℕ) :
    IsCompact (unitBallHiddenDomain d'') :=
  isCompact_closedBall 0 1

private lemma hasFullLebesgueSupport_unitBallHiddenDomain (d'' : ℕ) :
    HasFullLebesgueSupport (unitBallHiddenDomain d'') :=
  hasFullLebesgueSupport_closedBall 0 zero_lt_one

/-- For any positive dimension `d'' > 0` and width `N > 0`, constructs an explicit point-evaluation
encoder and partition-of-unity decoder between `C(unitBallHiddenDomain d'', ℝ)` and `Fin N → ℝ`
satisfying `encZ (decZ y) = y` (`\natural_0`) and `encZ (g.comp (decZ y)) = multidimAct g y`. -/
private lemma exists_hidden_retract {d'' : ℕ} (hd'' : 0 < d'') {N : ℕ} (hN : 0 < N) :
    let K'' := unitBallHiddenDomain d''
    let _ : CompactSpace K'' := isCompact_iff_compactSpace.mp (isCompact_unitBallHiddenDomain d'')
    ∃ (encZ : C(K'', ℝ) →L[ℝ] (Fin N → ℝ)) (decZ : (Fin N → ℝ) →L[ℝ] C(K'', ℝ)),
      (∀ y : Fin N → ℝ, encZ (decZ y) = y) ∧
      (∀ (g : C(ℝ, ℝ)) (y : Fin N → ℝ),
        encZ (g.comp (decZ y)) = NeuralNetwork.multidimAct g y) := by
  intro K'' _
  let i0 : Fin d'' := ⟨0, hd''⟩
  let zPt : Fin N → EuclideanSpace ℝ (Fin d'') := fun i ↦
    WithLp.toLp 2 (fun k : Fin d'' ↦ if k = i0 then (i : ℝ) / (N : ℝ) else 0)
  have hzPt_mem : ∀ i : Fin N, zPt i ∈ K'' := by
    intro i
    dsimp only [K'']
    rw [unitBallHiddenDomain_def, Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖zPt i‖ ^ 2 = ((i : ℝ) / (N : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsingle : ∀ k : Fin d'', k ≠ i0 →
          ‖(zPt i).ofLp k‖ ^ 2 = 0 := fun k hk ↦ by
        simp [zPt, hk]
      rw [Finset.sum_eq_single i0 (fun k _ hk ↦ hsingle k hk) (fun hi0 ↦
        False.elim (hi0 (Finset.mem_univ i0)))]
      simp [zPt]
    have hnonneg : 0 ≤ (i : ℝ) / (N : ℝ) := by positivity
    have hle_one : (i : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast i.isLt.le
    have hsq_le : ‖zPt i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hnorm_sq]
      nlinarith
    nlinarith [norm_nonneg (zPt i)]
  let z : Fin N → K'' := fun i ↦ ⟨zPt i, hzPt_mem i⟩
  have hz_inj : Function.Injective z := by
    intro i₁ i₂ hij
    have hcoord := congr_arg (fun p : K'' ↦ (p.1.ofLp i0)) hij
    simp only [z, zPt, ↓reduceIte] at hcoord
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hnat_real : (i₁ : ℝ) = (i₂ : ℝ) := by
      calc (i₁ : ℝ) = ((i₁ : ℝ) / N) * N := by field_simp [hN_pos.ne']
        _ = ((i₂ : ℝ) / N) * N := by rw [hcoord]
        _ = (i₂ : ℝ) := by field_simp [hN_pos.ne']
    exact Fin.ext (Nat.cast_injective hnat_real)
  let j0 : Fin N := ⟨0, hN⟩
  have hcov : ∀ u : K'', ∃ j : Fin N, dist u (z j) < (3 : ℝ) := by
    intro u
    refine ⟨j0, ?_⟩
    have hu1 : ‖u.1‖ ≤ 1 := by
      have hu : u.1 ∈ unitBallHiddenDomain d'' := u.2
      rw [unitBallHiddenDomain_def, Metric.mem_closedBall, dist_zero_right] at hu
      exact hu
    have hz1 : ‖(z j0).1‖ ≤ 1 := by
      have hz : (z j0).1 ∈ unitBallHiddenDomain d'' := (z j0).2
      rw [unitBallHiddenDomain_def, Metric.mem_closedBall, dist_zero_right] at hz
      exact hz
    calc dist u (z j0) = ‖u.1 - (z j0).1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
      _ ≤ ‖u.1‖ + ‖(z j0).1‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hu1 hz1
      _ < (3 : ℝ) := by norm_num
  let encZ := pointEvalCLM z
  let decZ := pouInterpCLM z hz_inj (by norm_num : (0 : ℝ) < 3) hcov
  refine ⟨encZ, decZ, pointEvalCLM_comp_pouInterpCLM z hz_inj (by norm_num : (0 : ℝ) < 3) hcov,
    fun g y ↦ ?_⟩
  ext i
  have hretract : decZ y (z i) = y i := by
    have h := congr_fun
      (pointEvalCLM_comp_pouInterpCLM z hz_inj (by norm_num : (0 : ℝ) < 3) hcov y) i
    rwa [pointEvalCLM_apply] at h
  simp [encZ, NeuralNetwork.multidimAct_apply, hretract]

private lemma mem_closure_of_approx {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup Y]
    {S : Set C(X, Y)} {F : C(X, Y)}
    (happrox : ∀ ε > 0, ∃ Φ ∈ S, ∃ η < ε, ∀ x : X, dist (Φ x) (F x) ≤ η) :
    F ∈ closure S := by
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨Φ, hΦ_mem, η, hη_lt, hη_bound⟩ := happrox ε hε
  refine ⟨Φ, hΦ_mem, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hnorm_le : ‖Φ - F‖ ≤ max η 0 := by
    rw [ContinuousMap.norm_le _ (le_max_right _ _)]
    intro x
    rw [ContinuousMap.coe_sub, Pi.sub_apply, ← dist_eq_norm]
    exact (hη_bound x).trans (le_max_left _ _)
  exact hnorm_le.trans_lt (max_lt hη_lt hε)

end Helpers

/-! ### Theorem 10: Neural Map Factorization (`thm:neural_map_factorization`) -/

section NeuralMapFactorization

/-- **Theorem 10** (`Neural Map Factorization`, `\label{thm:neural_map_factorization}`): Let `K` and
`K'` be compact domains in `ℝ^d` and `ℝ^{d'}`, `g : ℝ → ℝ` be continuous and non-polynomial,
`F : C(K, ℝ) → C(K', ℝ)` be continuous, and `E ⊆ C(K, ℝ)` be compact. Then for every `ε > 0`,
there exist sample factorizations `sfX` of `E` and `sfY` of `F '' E` (with `‖sfY.decode‖ ≤ 1` and
point-evaluation encoders) together with a two-layer finite neural network `(T₁, T₂)` of positive
hidden width `N > 0` such that:
1. `realizedFactorMap sfX sfY F` `(ε / 2)`-approximately commutes with `F` on `E`,
2. `T₂ ∘ g ∘ T₁` `(ε / 2)`-approximately commutes with `inducedFiniteMap sfX sfY F` on
   `sfX.encode '' E`, and
3. the composition `sfY.decode ∘ T₂ ∘ g ∘ T₁ ∘ sfX.encode` `ε`-approximately commutes with `F`
   on `E` (`\natural_ε`, diagram `(16)`). -/
theorem neural_map_factorization {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {F : C(K, ℝ) → C(K', ℝ)} (hF : Continuous F)
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M₁ M₂ N : ℕ) (δX : ℝ) (x : Fin M₁ → K) (y : Fin M₂ → K')
      (sfX : SampleFactorization E M₁ δX)
      (sfY : SampleFactorization (F '' E) M₂ (ε / 4))
      (T₁ : NeuralNetwork.AffineLayer M₁ N) (T₂ : NeuralNetwork.AffineLayer N M₂),
      0 < N ∧ 0 < δX ∧
      sfX.encode = pointEvalCLM x ∧ sfY.encode = pointEvalCLM y ∧
      ‖sfX.decode‖ ≤ 1 ∧ ‖sfY.decode‖ ≤ 1 ∧
      ApproxCommutesOn E (ε / 2) (realizedFactorMap sfX sfY F) F ∧
      ApproxCommutesOn (sfX.encode '' E) (ε / 2)
        (fun z ↦ T₂.eval (NeuralNetwork.multidimAct g (T₁.eval z)))
        (inducedFiniteMap sfX sfY F) ∧
      ApproxCommutesOn E ε
        (fun f ↦ sfY.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f)))))
        F := by
  have hFE : IsCompact (F '' E) := hE.image hF
  obtain ⟨M₂, y, _, sfY, hsfY_enc, hsfY_dec⟩ :=
    exists_sampleFactorization_of_isCompact hFE (div_pos hε zero_lt_four)
  have h_eq : (ε / 2) / 2 = ε / 4 := by ring
  let sfY' : SampleFactorization (F '' E) M₂ ((ε / 2) / 2) :=
    { encode := sfY.encode
      decode := sfY.decode
      approx_id := by rw [h_eq]; exact sfY.approx_id
      exact_retract := sfY.exact_retract }
  obtain ⟨δX, hδX, hmap_raw⟩ := map_factorization hF hE (half_pos hε) sfY'
  obtain ⟨M₁, x, _, sfX, hsfX_enc, hsfX_dec⟩ :=
    exists_sampleFactorization_of_isCompact hE hδX
  have hrf_eq : realizedFactorMap sfX sfY' F = realizedFactorMap sfX sfY F := by
    funext f
    simp [realizedFactorMap_apply, sfY']
  have hmap : ApproxCommutesOn E (ε / 2) (realizedFactorMap sfX sfY F) F := by
    rw [← hrf_eq]
    exact hmap_raw M₁ sfX
  have hS_comp : IsCompact (sfX.encode '' E) := hE.image sfX.encode.continuous
  have hFtilde_cont : Continuous (inducedFiniteMap sfX sfY F) :=
    continuous_inducedFiniteMap sfX sfY hF
  obtain ⟨N, T₁, T₂, hN_pos, hnn⟩ :=
    exists_twoLayer_affine_approx_compact hg hg_np hS_comp hFtilde_cont (half_pos hε)
  have houter_left :
      ApproxCommutesOn E (ε / 2)
        (fun f ↦ sfY.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f)))))
        (realizedFactorMap sfX sfY F) := by
    obtain ⟨η, hη_lt, hη_bound⟩ := (approxCommutesOn_def _ _ _ _).mp hnn
    refine (approxCommutesOn_def _ _ _ _).mpr ⟨max η 0, max_lt hη_lt (half_pos hε), fun f hf ↦ ?_⟩
    rw [realizedFactorMap_apply, ← inducedFiniteMap_apply]
    rw [dist_eq_norm, ← map_sub]
    calc ‖sfY.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f))) -
            inducedFiniteMap sfX sfY F (sfX.encode f))‖
      _ ≤ ‖sfY.decode‖ *
            ‖T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f))) -
              inducedFiniteMap sfX sfY F (sfX.encode f)‖ := sfY.decode.le_opNorm _
      _ ≤ 1 * dist (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f))))
            (inducedFiniteMap sfX sfY F (sfX.encode f)) := by
          rw [dist_eq_norm]
          exact mul_le_mul hsfY_dec le_rfl (norm_nonneg _) zero_le_one
      _ = dist (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f))))
            (inducedFiniteMap sfX sfY F (sfX.encode f)) := one_mul _
      _ ≤ η := hη_bound (sfX.encode f) (mem_image_of_mem _ hf)
      _ ≤ max η 0 := le_max_left _ _
  have houter : ApproxCommutesOn E ε
      (fun f ↦ sfY.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f)))))
      F := by
    have htr := houter_left.trans hmap
    rwa [add_halves] at htr
  exact ⟨M₁, M₂, N, δX, x, y, sfX, sfY, T₁, T₂, hN_pos, hδX, hsfX_enc, hsfY_enc,
    hsfX_dec, hsfY_dec, hmap, hnn, houter⟩

end NeuralMapFactorization

/-! ### Theorem 2: Universal Approximation by Two-Layer Operator Networks (`thm:operator`) -/

section UniversalOperator

/-- **Theorem 2** (`\label{thm:operator}`): Let `K ⊆ ℝ^d` and `K' ⊆ ℝ^{d'}` be compact domains
(with `K` having full Lebesgue support), let `E ⊆ C(K, ℝ)` be compact, let `g : C(ℝ, ℝ)` be
continuous and non-polynomial, and let `F : C(K, ℝ) → C(K', ℝ)` be continuous. For every `ε > 0`
and every hidden dimension `d'' > 0`, there exist a compact `K'' ⊆ ℝ^{d''}` (`closedBall 0 1`) and
two operator layers `L₁ : OperatorLayer K K''` and `L₂ : OperatorLayer K'' K'` such that the
two-layer operator network `realizeOperatorNet hK hK'' hK' L₁ g L₂` `ε`-approximately commutes
with `F` on `E`. -/
theorem universal_approximation_operator_layers {d d' d'' : ℕ} (hd'' : 0 < d'')
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K)
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K') [CompactSpace K']
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    {g : C(ℝ, ℝ)} (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {F : C(K, ℝ) → C(K', ℝ)} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K'' : Set (EuclideanSpace ℝ (Fin d''))) (hK'' : IsCompact K'')
      (L₁ : OperatorLayer K K'') (L₂ : OperatorLayer K'' K'),
      ApproxCommutesOn E ε (realizeOperatorNet hK hK'' hK' L₁ g L₂) F := by
  let K'' := unitBallHiddenDomain d''
  have hK'' : IsCompact K'' := isCompact_unitBallHiddenDomain d''
  have hsupp'' : HasFullLebesgueSupport K'' := hasFullLebesgueSupport_unitBallHiddenDomain d''
  have : CompactSpace K'' := isCompact_iff_compactSpace.mp hK''
  obtain ⟨_, _, N, _, _, _, sfX, sfY, T₁, T₂, hN_pos, _, _, _, _, _, _, _, houter⟩ :=
    neural_map_factorization g.continuous hg_np hF hE (div_pos hε (by norm_num : (0 : ℝ) < 3))
  obtain ⟨encZ, decZ, _, henc_comp⟩ := exists_hidden_retract hd'' hN_pos
  let Φ : C(K, ℝ) → C(K'', ℝ) := fun f ↦ decZ (T₁.eval (sfX.encode f))
  have hΦ_cont : Continuous Φ :=
    decZ.continuous.comp (T₁.continuous_eval.comp sfX.encode.continuous)
  let Z₀ : Set C(K'', ℝ) := (fun f ↦ g.comp (Φ f)) '' E
  have hgcomp_cont : Continuous (fun ξ : C(K'', ℝ) ↦ g.comp ξ) :=
    ContinuousMap.continuous_postcomp g
  have hZ₀_comp : IsCompact Z₀ := hE.image (hgcomp_cont.comp hΦ_cont)
  obtain ⟨L₂, hL₂⟩ :=
    exists_operatorLayer_approx_clm hK'' hsupp'' hK' hZ₀_comp encZ sfY.decode T₂
      (div_pos hε (by norm_num : (0 : ℝ) < 3))
  have hstep2 : ApproxCommutesOn E (ε / 3)
      (fun f ↦ L₂.eval hK'' hK' (g.comp (Φ f)))
      (fun f ↦ sfY.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f))))) := by
    obtain ⟨η₂, hη₂_lt, hη₂_bound⟩ := (approxCommutesOn_def _ _ _ _).mp hL₂
    refine (approxCommutesOn_def _ _ _ _).mpr ⟨η₂, hη₂_lt, fun f hf ↦ ?_⟩
    have hmem : g.comp (Φ f) ∈ Z₀ := mem_image_of_mem _ hf
    have hcomp_eq : encZ (g.comp (Φ f)) = NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f)) :=
      henc_comp g (T₁.eval (sfX.encode f))
    simpa only [hcomp_eq] using hη₂_bound (g.comp (Φ f)) hmem
  let Ψ : C(K'', ℝ) → C(K', ℝ) := fun ξ ↦ L₂.eval hK'' hK' (g.comp ξ)
  have hΨ_cont : Continuous Ψ := (L₂.continuous_eval hK'' hK').comp hgcomp_cont
  have hΦE_comp : IsCompact (Φ '' E) := hE.image hΦ_cont
  obtain ⟨δ₁, hδ₁, hΨ_unif⟩ :=
    exists_delta_ambient_of_isCompact hΦE_comp hΨ_cont (div_pos hε zero_lt_four)
  obtain ⟨L₁, hL₁⟩ :=
    exists_operatorLayer_approx_clm hK hsupp hK'' hE sfX.encode decZ T₁ hδ₁
  have hstep1 : ApproxCommutesOn E (ε / 3)
      (realizeOperatorNet hK hK'' hK' L₁ g L₂)
      (fun f ↦ L₂.eval hK'' hK' (g.comp (Φ f))) := by
    refine (approxCommutesOn_def _ _ _ _).mpr ⟨ε / 4, by linarith, fun f hf ↦ ?_⟩
    rw [realizeOperatorNet_def]
    exact (hΨ_unif (Φ f) (mem_image_of_mem Φ hf) (L₁.eval hK hK'' f) (hL₁.lt hf)).le
  have hcomb : ApproxCommutesOn E ε (realizeOperatorNet hK hK'' hK' L₁ g L₂) F := by
    have htr := (hstep1.trans hstep2).trans houter
    have hsum : ε / 3 + ε / 3 + ε / 3 = ε := by ring
    rwa [hsum] at htr
  exact ⟨K'', hK'', L₁, L₂, hcomb⟩

/-- Density closure formulation of **Theorem 2** (`\label{thm:operator}`): in `C(E, C(K', ℝ))`
with the uniform supremum metric on compact `E ⊆ C(K, ℝ)`, the closure of the restrictions of
two-layer operator networks equals the closure of the restrictions of all continuous maps
`C(C(K, ℝ), C(K', ℝ))`. -/
theorem closure_operatorNet_eq {d d' d'' : ℕ} (hd'' : 0 < d'')
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K)
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K') [CompactSpace K']
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    {g : C(ℝ, ℝ)} (hg_np : ¬ NeuralNetwork.IsPolynomialFun g) :
    let _ : CompactSpace E := isCompact_iff_compactSpace.mp hE
    let restr : C(C(K, ℝ), C(K', ℝ)) → C(E, C(K', ℝ)) :=
      fun F ↦ F.comp ⟨Subtype.val, continuous_subtype_val⟩
    let G₂ : Set C(E, C(K', ℝ)) :=
      { Φ | ∃ (K'' : Set (EuclideanSpace ℝ (Fin d''))) (hK'' : IsCompact K'')
          (L₁ : OperatorLayer K K'') (L₂ : OperatorLayer K'' K'),
          ∀ f : E, Φ f = realizeOperatorNet hK hK'' hK' L₁ g L₂ f.1 }
    closure G₂ = closure (range restr) := by
  intro _ restr G₂
  have hsub : G₂ ⊆ range restr := by
    rintro Φ ⟨K'', hK'', L₁, L₂, hΦ⟩
    have hgcomp : Continuous (fun ξ : C(K'', ℝ) ↦ g.comp ξ) := ContinuousMap.continuous_postcomp g
    have hnet_eq : realizeOperatorNet hK hK'' hK' L₁ g L₂ =
        fun f ↦ L₂.eval hK'' hK' (g.comp (L₁.eval hK hK'' f)) :=
      funext (realizeOperatorNet_def hK hK'' hK' L₁ g L₂)
    have hnet_cont : Continuous (realizeOperatorNet hK hK'' hK' L₁ g L₂) := by
      rw [hnet_eq]
      exact (L₂.continuous_eval hK'' hK').comp (hgcomp.comp (L₁.continuous_eval hK hK''))
    refine ⟨⟨realizeOperatorNet hK hK'' hK' L₁ g L₂, hnet_cont⟩, ?_⟩
    ext f y
    exact (hΦ f ▸ rfl)
  refine Subset.antisymm (closure_minimal (hsub.trans subset_closure) isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨F, rfl⟩
  refine mem_closure_of_approx fun ε hε ↦ ?_
  obtain ⟨K'', hK'', L₁, L₂, happrox⟩ :=
    universal_approximation_operator_layers hd'' hK hsupp hK' hE hg_np F.continuous hε
  obtain ⟨η, hη_lt, hη_bound⟩ := (approxCommutesOn_def _ _ _ _).mp happrox
  have hgcomp : Continuous (fun ξ : C(K'', ℝ) ↦ g.comp ξ) := ContinuousMap.continuous_postcomp g
  have hnet_eq : realizeOperatorNet hK hK'' hK' L₁ g L₂ =
      fun f ↦ L₂.eval hK'' hK' (g.comp (L₁.eval hK hK'' f)) :=
    funext (realizeOperatorNet_def hK hK'' hK' L₁ g L₂)
  have hnet_cont : Continuous (realizeOperatorNet hK hK'' hK' L₁ g L₂) := by
    rw [hnet_eq]
    exact (L₂.continuous_eval hK'' hK').comp (hgcomp.comp (L₁.continuous_eval hK hK''))
  let Φ : C(E, C(K', ℝ)) := ⟨fun f ↦ realizeOperatorNet hK hK'' hK' L₁ g L₂ f.1,
    hnet_cont.comp continuous_subtype_val⟩
  refine ⟨Φ, ⟨K'', hK'', L₁, L₂, fun _ ↦ rfl⟩, η, hη_lt, fun f ↦ hη_bound f.1 f.2⟩

end UniversalOperator

/-! ### Theorem 3: Universal Approximation by Functional–Basis Networks (`thm:fb`) -/

section UniversalFunctionalBasis

/-- **Theorem 3** (`\label{thm:fb}`): Let `K ⊆ ℝ^d` and `K' ⊆ ℝ^{d'}` be compact domains
(with `K` having full Lebesgue support), let `E ⊆ C(K, ℝ)` be compact, let `g : ℝ → ℝ` be
continuous and non-polynomial, and let `F : C(K, ℝ) → C(K', ℝ)` be continuous. For every `ε > 0`,
there exist a positive finite hidden width `N > 0`, a functional layer `L₁ : FunctionalLayer K N`,
and a basis layer `L₂ : BasisLayer K' N` such that `realizeFunctionalBasisNet L₁ g L₂`
`ε`-approximately commutes with `F` on `E`. -/
theorem universal_approximation_functional_basis_layers {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K)
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K') [CompactSpace K']
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {F : C(K, ℝ) → C(K', ℝ)} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (L₁ : FunctionalLayer K N) (L₂ : BasisLayer K' N),
      0 < N ∧ ApproxCommutesOn E ε (realizeFunctionalBasisNet L₁ g L₂) F := by
  obtain ⟨_, _, N, _, _, _, sfX, sfY, T₁, T₂, hN_pos, _, _, _, _, _, _, _, houter⟩ :=
    neural_map_factorization hg hg_np hF hE (half_pos hε)
  let L₂ : BasisLayer K' N := basisLayer_of_affine sfY.decode T₂
  have hL₂_exact : ∀ y : Fin N → ℝ, L₂.eval y = sfY.decode (T₂.eval y) := fun y ↦
    (exactlyCommutesOn_def _ _ _).mp (basisLayer_of_affine_exact sfY.decode T₂) y (mem_univ y)
  let Φ : C(K, ℝ) → (Fin N → ℝ) := fun f ↦ T₁.eval (sfX.encode f)
  have hΦ_cont : Continuous Φ := T₁.continuous_eval.comp sfX.encode.continuous
  let Ψ : (Fin N → ℝ) → C(K', ℝ) := fun y ↦ L₂.eval (NeuralNetwork.multidimAct g y)
  have hΨ_cont : Continuous Ψ :=
    (L₂.continuous_eval hK').comp (NeuralNetwork.continuous_multidimAct hg)
  obtain ⟨δ₁, hδ₁, hΨ_unif⟩ :=
    exists_delta_ambient_of_isCompact (hE.image hΦ_cont) hΨ_cont (div_pos hε zero_lt_four)
  obtain ⟨L₁, hL₁⟩ := exists_functionalLayer_approx_clm hK hsupp hE sfX.encode T₁ hδ₁
  have hstep1 : ApproxCommutesOn E (ε / 2)
      (realizeFunctionalBasisNet L₁ g L₂)
      (fun f ↦ sfY.decode (T₂.eval (NeuralNetwork.multidimAct g (T₁.eval (sfX.encode f))))) := by
    refine (approxCommutesOn_def _ _ _ _).mpr ⟨ε / 4, by linarith, fun f hf ↦ ?_⟩
    rw [realizeFunctionalBasisNet_def, ← hL₂_exact]
    exact (hΨ_unif (Φ f) (mem_image_of_mem Φ hf) (L₁.eval f) (hL₁.lt hf)).le
  have hcomb : ApproxCommutesOn E ε (realizeFunctionalBasisNet L₁ g L₂) F := by
    have htr := hstep1.trans houter
    rwa [add_halves] at htr
  exact ⟨N, L₁, L₂, hN_pos, hcomb⟩

/-- Density closure formulation of **Theorem 3** (`\label{thm:fb}`): on compact `E ⊆ C(K, ℝ)`,
the uniform closure of two-layer functional–basis networks `T^{\mathfrak{b}} ∘ g ∘ T^{\mathfrak{f}}`
coincides with the closure of all continuous operators restricted to `E`. -/
theorem closure_functionalBasisNet_eq {d d' : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K)
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K') [CompactSpace K']
    {E : Set C(K, ℝ)} (hE : IsCompact E)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g) :
    let _ : CompactSpace E := isCompact_iff_compactSpace.mp hE
    let restr : C(C(K, ℝ), C(K', ℝ)) → C(E, C(K', ℝ)) :=
      fun F ↦ F.comp ⟨Subtype.val, continuous_subtype_val⟩
    let G₂ : Set C(E, C(K', ℝ)) :=
      { Φ | ∃ (N : ℕ) (L₁ : FunctionalLayer K N) (L₂ : BasisLayer K' N),
          0 < N ∧ ∀ f : E, Φ f = realizeFunctionalBasisNet L₁ g L₂ f.1 }
    closure G₂ = closure (range restr) := by
  intro _ restr G₂
  have hsub : G₂ ⊆ range restr := by
    rintro Φ ⟨N, L₁, L₂, _, hΦ⟩
    have hnet_eq : realizeFunctionalBasisNet L₁ g L₂ =
        fun f ↦ L₂.eval (NeuralNetwork.multidimAct g (L₁.eval f)) :=
      funext (realizeFunctionalBasisNet_def L₁ g L₂)
    have hnet_cont : Continuous (realizeFunctionalBasisNet L₁ g L₂) := by
      rw [hnet_eq]
      exact (L₂.continuous_eval hK').comp
        ((NeuralNetwork.continuous_multidimAct hg).comp (L₁.continuous_eval hK))
    refine ⟨⟨realizeFunctionalBasisNet L₁ g L₂, hnet_cont⟩, ?_⟩
    ext f y
    exact (hΦ f ▸ rfl)
  refine Subset.antisymm (closure_minimal (hsub.trans subset_closure) isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨F, rfl⟩
  refine mem_closure_of_approx fun ε hε ↦ ?_
  obtain ⟨N, L₁, L₂, hN_pos, happrox⟩ :=
    universal_approximation_functional_basis_layers hK hsupp hK' hE hg hg_np F.continuous hε
  obtain ⟨η, hη_lt, hη_bound⟩ := (approxCommutesOn_def _ _ _ _).mp happrox
  have hnet_eq : realizeFunctionalBasisNet L₁ g L₂ =
      fun f ↦ L₂.eval (NeuralNetwork.multidimAct g (L₁.eval f)) :=
    funext (realizeFunctionalBasisNet_def L₁ g L₂)
  have hnet_cont : Continuous (realizeFunctionalBasisNet L₁ g L₂) := by
    rw [hnet_eq]
    exact (L₂.continuous_eval hK').comp
      ((NeuralNetwork.continuous_multidimAct hg).comp (L₁.continuous_eval hK))
  let Φ : C(E, C(K', ℝ)) := ⟨fun f ↦ realizeFunctionalBasisNet L₁ g L₂ f.1,
    hnet_cont.comp continuous_subtype_val⟩
  refine ⟨Φ, ⟨N, L₁, L₂, hN_pos, fun _ ↦ rfl⟩, η, hη_lt, fun f ↦ hη_bound f.1 f.2⟩

end UniversalFunctionalBasis

/-! ### Theorem 4: Universal Approximation by Basis-Layer Networks (`thm:basis`) -/

section UniversalBasis

/-- **Theorem 4** (`\label{thm:basis}`, `EuclideanSpace` domain): Let `K' ⊆ ℝ^{d'}` be compact,
`E ⊆ EuclideanSpace ℝ (Fin d)` be compact, `g : ℝ → ℝ` be continuous and non-polynomial, and
`F : EuclideanSpace ℝ (Fin d) → C(K', ℝ)` be continuous. Then for every `ε > 0`, there exist a
positive hidden width `N > 0`, an affine input layer `L₁ : NeuralNetwork.AffineLayer d N`, and a
basis output layer `L₂ : BasisLayer K' N` such that `realizeBasisNet L₁ g L₂ x.ofLp`
`ε`-approximately commutes with `F` on `E`. -/
theorem universal_approximation_basis_layers {d d' : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {F : EuclideanSpace ℝ (Fin d) → C(K', ℝ)} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (L₁ : NeuralNetwork.AffineLayer d N) (L₂ : BasisLayer K' N),
      0 < N ∧ ApproxCommutesOn E ε (fun x ↦ realizeBasisNet L₁ g L₂ x.ofLp) F := by
  let S : Set (Fin d → ℝ) := WithLp.ofLp '' E
  have hS : IsCompact S := hE.image (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  let F_pi : (Fin d → ℝ) → C(K', ℝ) := fun x ↦ F (WithLp.toLp 2 x)
  have hF_pi : Continuous F_pi := hF.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  obtain ⟨M₂, _, _, sfY, _, hsfY_dec⟩ :=
    exists_sampleFactorization_of_isCompact (hS.image hF_pi) (half_pos hε)
  have hG_cont : Continuous (fun x : Fin d → ℝ ↦ sfY.encode (F_pi x)) :=
    sfY.encode.continuous.comp hF_pi
  obtain ⟨N, L₁, T₂, hN_pos, hnn⟩ :=
    exists_twoLayer_affine_approx_compact hg hg_np hS hG_cont (half_pos hε)
  let L₂ : BasisLayer K' N := basisLayer_of_affine sfY.decode T₂
  have hL₂_exact : ∀ y : Fin N → ℝ, L₂.eval y = sfY.decode (T₂.eval y) := fun y ↦
    (exactlyCommutesOn_def _ _ _).mp (basisLayer_of_affine_exact sfY.decode T₂) y (mem_univ y)
  obtain ⟨η₁, hη₁_lt, hη₁_bound⟩ := (approxCommutesOn_def _ _ _ _).mp hnn
  obtain ⟨η₂, hη₂_lt, hη₂_bound⟩ := (approxCommutesOn_def _ _ _ _).mp sfY.approx_id
  refine ⟨N, L₁, L₂, hN_pos, (approxCommutesOn_def _ _ _ _).mpr
    ⟨max η₁ 0 + max η₂ 0, by linarith [max_lt hη₁_lt (half_pos hε), max_lt hη₂_lt (half_pos hε)],
      fun x hx ↦ ?_⟩⟩
  have hx_S : x.ofLp ∈ S := mem_image_of_mem _ hx
  have hFx_img : F x ∈ F_pi '' S := ⟨x.ofLp, hx_S, rfl⟩
  have hleft :
      dist (realizeBasisNet L₁ g L₂ x.ofLp) (sfY.decode (sfY.encode (F x))) ≤ max η₁ 0 := by
    have hnet : realizeBasisNet L₁ g L₂ x.ofLp =
        sfY.decode (T₂.eval (NeuralNetwork.multidimAct g (L₁.eval x.ofLp))) := by
      rw [realizeBasisNet_def, hL₂_exact]
    rw [hnet, dist_eq_norm, ← map_sub]
    calc ‖sfY.decode (T₂.eval (NeuralNetwork.multidimAct g (L₁.eval x.ofLp)) - sfY.encode (F x))‖
      _ ≤ ‖sfY.decode‖ *
            ‖T₂.eval (NeuralNetwork.multidimAct g (L₁.eval x.ofLp)) - sfY.encode (F x)‖ :=
          sfY.decode.le_opNorm _
      _ ≤ 1 * dist (T₂.eval (NeuralNetwork.multidimAct g (L₁.eval x.ofLp)))
            (sfY.encode (F_pi x.ofLp)) := by
          rw [dist_eq_norm]
          exact mul_le_mul hsfY_dec le_rfl (norm_nonneg _) zero_le_one
      _ = dist (T₂.eval (NeuralNetwork.multidimAct g (L₁.eval x.ofLp)))
            (sfY.encode (F_pi x.ofLp)) := one_mul _
      _ ≤ η₁ := hη₁_bound x.ofLp hx_S
      _ ≤ max η₁ 0 := le_max_left _ _
  have hright : dist (sfY.decode (sfY.encode (F x))) (F x) ≤ max η₂ 0 :=
    (hη₂_bound (F x) hFx_img).trans (le_max_left _ _)
  exact (dist_triangle _ (sfY.decode (sfY.encode (F x))) _).trans (add_le_add hleft hright)

/-- **Theorem 4** (`\label{thm:basis}`, `Fin d → ℝ` domain): coordinate-space formulation on
compact `E ⊆ Fin d → ℝ`. -/
theorem universal_approximation_basis_layers_pi {d d' : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))} [CompactSpace K']
    {E : Set (Fin d → ℝ)} (hE : IsCompact E)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g)
    {F : (Fin d → ℝ) → C(K', ℝ)} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (L₁ : NeuralNetwork.AffineLayer d N) (L₂ : BasisLayer K' N),
      0 < N ∧ ApproxCommutesOn E ε (realizeBasisNet L₁ g L₂) F := by
  let E_euclid : Set (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 '' E
  have hE_euclid : IsCompact E_euclid :=
    hE.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  obtain ⟨N, L₁, L₂, hN_pos, happrox⟩ :=
    universal_approximation_basis_layers hE_euclid hg hg_np
      (hF.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))) hε
  obtain ⟨η, hη_lt, hη_bound⟩ := (approxCommutesOn_def _ _ _ _).mp happrox
  refine ⟨N, L₁, L₂, hN_pos, (approxCommutesOn_def _ _ _ _).mpr ⟨η, hη_lt, fun x hx ↦ ?_⟩⟩
  exact hη_bound (WithLp.toLp 2 x) (mem_image_of_mem _ hx)

/-- Density closure formulation of **Theorem 4** (`\label{thm:basis}`): on compact
`E ⊆ EuclideanSpace ℝ (Fin d)`, the uniform closure of two-layer basis-layer networks
`T^{\mathfrak{b}} ∘ g ∘ T^{\mathfrak{n}}` coincides with the closure of all continuous maps
`C(EuclideanSpace ℝ (Fin d), C(K', ℝ))` restricted to `E`. -/
theorem closure_basisNet_eq {d d' : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin d'))} (hK' : IsCompact K') [CompactSpace K']
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_np : ¬ NeuralNetwork.IsPolynomialFun g) :
    let _ : CompactSpace E := isCompact_iff_compactSpace.mp hE
    let restr : C(EuclideanSpace ℝ (Fin d), C(K', ℝ)) → C(E, C(K', ℝ)) :=
      fun F ↦ F.comp ⟨Subtype.val, continuous_subtype_val⟩
    let G₂ : Set C(E, C(K', ℝ)) :=
      { Φ | ∃ (N : ℕ) (L₁ : NeuralNetwork.AffineLayer d N) (L₂ : BasisLayer K' N),
          0 < N ∧ ∀ x : E, Φ x = realizeBasisNet L₁ g L₂ x.1.ofLp }
    closure G₂ = closure (range restr) := by
  intro _ restr G₂
  have hsub : G₂ ⊆ range restr := by
    rintro Φ ⟨N, L₁, L₂, _, hΦ⟩
    have hnet_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ realizeBasisNet L₁ g L₂ x.ofLp) =
        fun x ↦ L₂.eval (NeuralNetwork.multidimAct g (L₁.eval x.ofLp)) :=
      funext fun x ↦ realizeBasisNet_def L₁ g L₂ x.ofLp
    have hnet_cont :
        Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ realizeBasisNet L₁ g L₂ x.ofLp) := by
      rw [hnet_eq]
      exact (L₂.continuous_eval hK').comp
        ((NeuralNetwork.continuous_multidimAct hg).comp
          (L₁.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))))
    refine ⟨⟨fun x ↦ realizeBasisNet L₁ g L₂ x.ofLp, hnet_cont⟩, ?_⟩
    ext x y
    exact (hΦ x ▸ rfl)
  refine Subset.antisymm (closure_minimal (hsub.trans subset_closure) isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨F, rfl⟩
  refine mem_closure_of_approx fun ε hε ↦ ?_
  obtain ⟨N, L₁, L₂, hN_pos, happrox⟩ :=
    universal_approximation_basis_layers hE hg hg_np F.continuous hε
  obtain ⟨η, hη_lt, hη_bound⟩ := (approxCommutesOn_def _ _ _ _).mp happrox
  have hnet_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ realizeBasisNet L₁ g L₂ x.ofLp) =
      fun x ↦ L₂.eval (NeuralNetwork.multidimAct g (L₁.eval x.ofLp)) :=
    funext fun x ↦ realizeBasisNet_def L₁ g L₂ x.ofLp
  have hnet_cont :
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ realizeBasisNet L₁ g L₂ x.ofLp) := by
    rw [hnet_eq]
    exact (L₂.continuous_eval hK').comp
      ((NeuralNetwork.continuous_multidimAct hg).comp
        (L₁.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))))
  let Φ : C(E, C(K', ℝ)) := ⟨fun x ↦ realizeBasisNet L₁ g L₂ x.1.ofLp,
    hnet_cont.comp continuous_subtype_val⟩
  refine ⟨Φ, ⟨N, L₁, L₂, hN_pos, fun _ ↦ rfl⟩, η, hη_lt, fun x ↦ hη_bound x.1 x.2⟩

end UniversalBasis

end Papers.arxiv_1910_01545
