module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Papers.arxiv_1907_06857.GordonMinMax
import Papers.arxiv_1907_06857.TerminalJLGaussian

/-!
# Terminal Johnson–Lindenstrauss Lemma (Narayanan–Nelson 2018)

Unconditionally proves the Terminal Johnson–Lindenstrauss theorem of Narayanan and Nelson
(`arXiv:1810.02988`, cited in Theorem 3.1 of `arXiv:1907.06857`) under standard Lean axioms:
given `ε ∈ (0, 1)` and `k` terminal points `K : Fin k → EuclideanSpace ℝ (Fin d)`, there exists a
map `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` into dimension
`m = O(ε⁻² log(k + 2))` preserving every terminal-to-arbitrary distance `‖K i - y‖` within a
factor `1 ± ε`.

## Proof architecture

1. **Gordon comparison + Markov on the symmetric convex hull**: via `gordon_minmax_le` and the
   Gaussian moment/tail bounds in `TerminalJLGaussian.lean`, a random Gaussian projection
   `A = (1 / √m) G` simultaneously satisfies standard JL on `K` and `‖A x‖ ≥ ‖x‖ - δ` on all of
   `conv(±T)` with probability `> 1/2`.
2. **Outer extension via Hahn–Banach** (`geometric_hahn_banach_point_closed`): for any unit vector
   `u`, there exists `u' ∈ closedBall 0 1` with `|⟪u', A (T i)⟫ - ⟪u, T i⟫| ≤ δ` for all `i`.
3. **Nearest-terminal extension**: mapping `y` to `(A (K x₀) + r • u', r * √(1 - ‖u'‖²))` yields
   `(1 ± 8 δ)` squared distances to all terminals `K j`.

## Main results

* `Papers.arxiv_1907_06857.exists_terminal_jl`: Narayanan–Nelson Terminal JL lemma with explicit
  dimension bound `O(ε⁻² log(k + 2))`.
-/

namespace Papers.arxiv_1907_06857

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal RealInnerProductSpace BigOperators Pointwise

/-! ### Section 1: Symmetric convex hull and Gordon–Markov projection existence -/

/-- Symmetric convex hull `conv(±T)` of a finite vector family `T`. -/
private def symConvHull {N d : ℕ} (T : Fin N → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∃ w : Fin N → ℝ, (∑ i : Fin N, |w i| ≤ 1) ∧ x = ∑ i : Fin N, w i • T i }

private lemma zero_mem_symConvHull {N d : ℕ} (T : Fin N → EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ symConvHull T :=
  ⟨fun _ ↦ 0, by simp, by simp⟩

private lemma isCompact_symConvHull {N d : ℕ} (T : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCompact (symConvHull T) := by
  let B : Set (Fin N → ℝ) := { w | ∑ i : Fin N, |w i| ≤ 1 }
  have hB_closed : IsClosed B :=
    isClosed_le (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).abs) continuous_const
  have hB_sub : B ⊆ Metric.closedBall (0 : Fin N → ℝ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun j : Fin N ↦ |w j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hw
  have hB_compact : IsCompact B := (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset
    hB_closed hB_sub
  have hcont : Continuous fun w : Fin N → ℝ ↦ ∑ i : Fin N, w i • T i :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have himg : symConvHull T = (fun w : Fin N → ℝ ↦ ∑ i : Fin N, w i • T i) '' B := by
    ext x; simp [symConvHull, B, eq_comm]
  rw [himg]
  exact hB_compact.image hcont

private lemma norm_le_one_of_mem_symConvHull {N d : ℕ} {T : Fin N → EuclideanSpace ℝ (Fin d)}
    (hT : ∀ i, ‖T i‖ ≤ 1) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ symConvHull T) :
    ‖x‖ ≤ 1 := by
  obtain ⟨w, hw, rfl⟩ := hx
  calc ‖∑ i : Fin N, w i • T i‖
      ≤ ∑ i : Fin N, ‖w i • T i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, |w i| := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hT i)
    _ ≤ 1 := hw

/-- Apply `G : (Σ _ : Fin m, Fin d) → ℝ` as a linear map `ℝ^d → ℝ^m`. -/
private def matApply {m d : ℕ} (G : (Σ _ : Fin m, Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 fun r : Fin m ↦ ∑ j : Fin d, G ⟨r, j⟩ * x j
  map_add' x y := by
    ext r; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext r; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_matApply {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun G : (Σ _ : Fin m, Fin d) → ℝ ↦ matApply G x := by
  change Continuous fun G : (Σ _ : Fin m, Fin d) → ℝ ↦
    WithLp.toLp 2 fun r : Fin m ↦ ∑ j : Fin d, G ⟨r, j⟩ * x j
  fun_prop

private lemma norm_matApply_le_frob {m d : ℕ} (G : (Σ _ : Fin m, Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖matApply G x‖ ≤ ‖WithLp.toLp 2 G‖ * ‖x‖ := by
  have hsq : ‖matApply G x‖ ^ 2 ≤ (‖WithLp.toLp 2 G‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [matApply, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
    have hrow : ∀ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * x j) ^ 2 ≤
        (∑ j : Fin d, G ⟨r, j⟩ ^ 2) * ‖x‖ ^ 2 := by
      intro r
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun j ↦ G ⟨r, j⟩) (fun j ↦ x j)
      have hxsq : ∑ j : Fin d, x j ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rwa [hxsq] at hcs
    calc ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ * x j) ^ 2
        ≤ ∑ r : Fin m, (∑ j : Fin d, G ⟨r, j⟩ ^ 2) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hrow r
      _ = (∑ r : Fin m, ∑ j : Fin d, G ⟨r, j⟩ ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (∑ p : Σ _ : Fin m, Fin d, G p ^ 2) * ‖x‖ ^ 2 := by
          rw [Fintype.sum_sigma]
  nlinarith [norm_nonneg (matApply G x), mul_nonneg (norm_nonneg (WithLp.toLp 2 G)) (norm_nonneg x)]

/-- Gordon comparison bound on a finite subset `W_set ⊆ symConvHull T` containing `0`:
`E_G[max_{x ∈ W_set} (√m ‖x‖ - ‖G x‖)] ≤ √2 + η √m + √(2 log (2 N))`. -/
private lemma gordon_net_expectation_le {m d N : ℕ} (hm1 : 1 ≤ m) (hN : 1 ≤ N)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (hT : ∀ i, ‖T i‖ ≤ 1)
    {η : ℝ} (hη_pos : 0 < η)
    {U_set : Set (EuclideanSpace ℝ (Fin m))} (hU_fin : U_set.Finite) [Nonempty U_set]
    (hU_sub : U_set ⊆ Metric.sphere 0 1)
    (hU_cov : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ⊆ ⋃ u ∈ U_set, Metric.ball u η)
    {W_set : Set (EuclideanSpace ℝ (Fin d))} [Fintype W_set]
    (h0W : (0 : EuclideanSpace ℝ (Fin d)) ∈ W_set)
    (hW_sub : W_set ⊆ symConvHull T) :
    ∫ G : (Σ _ : Fin m, Fin d) → ℝ,
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h0W⟩⟩)
          fun x : W_set ↦ √(m : ℝ) * ‖x.1‖ - ‖matApply G x.1‖)
        ∂(Measure.pi fun _ : Σ _ : Fin m, Fin d ↦ gaussianReal 0 1) ≤
      √2 + η * √(m : ℝ) + √(2 * Real.log (2 * (N : ℝ))) := by
  let _ : Fintype U_set := hU_fin.fintype
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hW_ne : Nonempty W_set := ⟨⟨0, h0W⟩⟩
  set P := Measure.pi fun _ : Σ _ : Fin m, Fin d ↦ gaussianReal 0 1
  set P_U := Measure.pi fun _ : (Σ _ : Fin m, Fin d) ⊕ Unit ↦ gaussianReal 0 1
  set P_V := Measure.pi fun _ : Fin m ⊕ Fin d ↦ gaussianReal 0 1
  set P_m := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  set P_d := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let uVec : W_set × U_set → EuclideanSpace ℝ ((Σ _ : Fin m, Fin d) ⊕ Unit) := fun ⟨x, u⟩ ↦
    WithLp.toLp 2 fun γ ↦
      match γ with
      | .inl ⟨r, j⟩ => -(u.1 r * x.1 j)
      | .inr () => ‖x.1‖
  let vVec : W_set × U_set → EuclideanSpace ℝ (Fin m ⊕ Fin d) := fun ⟨x, u⟩ ↦
    WithLp.toLp 2 fun γ ↦
      match γ with
      | .inl r => ‖x.1‖ * u.1 r
      | .inr j => x.1 j
  have hu_inner : ∀ p q : W_set × U_set,
      ⟪uVec p, uVec q⟫ = ⟪p.2.1, q.2.1⟫ * ⟪p.1.1, q.1.1⟫ + ‖p.1.1‖ * ‖q.1.1‖ := by
    intro ⟨x, u⟩ ⟨x', u'⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, uVec, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_sigma]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · exact mul_comm _ _
  have hv_inner : ∀ p q : W_set × U_set,
      ⟪vVec p, vVec q⟫ = ‖p.1.1‖ * ‖q.1.1‖ * ⟪p.2.1, q.2.1⟫ + ⟪p.1.1, q.1.1⟫ := by
    intro ⟨x, u⟩ ⟨x', u'⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vVec, Fintype.sum_sum_type]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hdiag : ∀ (x : W_set) (u₁ u₂ : U_set),
      ⟪uVec (x, u₁), uVec (x, u₂)⟫ = ⟪vVec (x, u₁), vVec (x, u₂)⟫ := by
    intro x u₁ u₂
    have h1 := hu_inner (x, u₁) (x, u₂)
    have h2 := hv_inner (x, u₁) (x, u₂)
    dsimp only at h1 h2
    rw [h1, h2, real_inner_self_eq_norm_sq]
    ring
  have hoff : ∀ (x₁ x₂ : W_set) (u₁ u₂ : U_set), x₁ ≠ x₂ →
      ⟪vVec (x₁, u₁), vVec (x₂, u₂)⟫ ≤ ⟪uVec (x₁, u₁), uVec (x₂, u₂)⟫ := by
    intro x₁ x₂ u₁ u₂ _
    have h1 := hu_inner (x₁, u₁) (x₂, u₂)
    have h2 := hv_inner (x₁, u₁) (x₂, u₂)
    dsimp only at h1 h2
    rw [h1, h2]
    have hx_cs : ⟪x₁.1, x₂.1⟫ ≤ ‖x₁.1‖ * ‖x₂.1‖ := real_inner_le_norm x₁.1 x₂.1
    have hu1_norm : ‖u₁.1‖ = 1 := by
      have h := hU_sub u₁.2; rwa [Metric.mem_sphere, dist_zero_right] at h
    have hu2_norm : ‖u₂.1‖ = 1 := by
      have h := hU_sub u₂.2; rwa [Metric.mem_sphere, dist_zero_right] at h
    have hu_cs : ⟪u₁.1, u₂.1⟫ ≤ 1 := by
      calc ⟪u₁.1, u₂.1⟫ ≤ ‖u₁.1‖ * ‖u₂.1‖ := real_inner_le_norm u₁.1 u₂.1
        _ = 1 := by rw [hu1_norm, hu2_norm, mul_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx_cs) (sub_nonneg.mpr hu_cs)]
  let c : W_set → ℝ := fun x ↦ √(m : ℝ) * ‖x.1‖
  have hgordon := gordon_minmax_le uVec vVec hdiag hoff c
  let M_G : ((Σ _ : Fin m, Fin d) → ℝ) → ℝ := fun G ↦
    Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦ √(m : ℝ) * ‖x.1‖ - ‖matApply G x.1‖
  have hMG_cont : Continuous M_G :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun x _ ↦
      continuous_const.sub (continuous_matApply x.1).norm
  have hMG_nonneg : ∀ G, 0 ≤ M_G G := fun G ↦ by
    have h0 := Finset.le_sup' (f := fun x : W_set ↦ √(m : ℝ) * ‖x.1‖ - ‖matApply G x.1‖)
      (Finset.mem_univ ⟨0, h0W⟩)
    exact le_trans (by simp) h0
  have hMG_int : Integrable M_G P := by
    refine (integrable_const (√(m : ℝ))).mono' hMG_cont.aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (hMG_nonneg G)]
    refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    have hx1 : ‖x.1‖ ≤ 1 := norm_le_one_of_mem_symConvHull hT (hW_sub x.2)
    have hnn := norm_nonneg (matApply G x.1)
    nlinarith
  -- LHS lower bound via Fubini averaging over the auxiliary standard Gaussian `γ ()`.
  have hlhs_le : ∫ G, M_G G ∂P ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
        Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
          c x + ⟪uVec (x, u), WithLp.toLp 2 ω⟫) ∂P_U := by
    let φ : ((Σ _ : Fin m, Fin d) → ℝ) → (Unit → ℝ) → ℝ := fun G γ ↦
      Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
        Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
          √(m : ℝ) * ‖x.1‖ - ⟪u.1, matApply G x.1⟫ + ‖x.1‖ * γ ()
    have hmp_prod : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ) P_U
        (P.prod (Measure.pi fun _ : Unit ↦ gaussianReal 0 1)) :=
      measurePreserving_sumPiEquivProdPi _
    have hφ_eq : ∀ ω : ((Σ _ : Fin m, Fin d) ⊕ Unit) → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
          Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
            c x + ⟪uVec (x, u), WithLp.toLp 2 ω⟫) =
        φ (ω ∘ Sum.inl) (ω ∘ Sum.inr) := by
      intro ω
      congr 1; ext x; congr 1; ext u
      dsimp only [c, uVec]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
        Fintype.sum_unique, Fintype.sum_sigma, matApply, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply]
      have h1 : ∑ r : Fin m, ∑ j : Fin d, ω (.inl ⟨r, j⟩) * -(u.1 r * x.1 j) =
          -∑ r : Fin m, (∑ j : Fin d, ω (.inl ⟨r, j⟩) * x.1 j) * u.1 r := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]; ring
    have hφ_cont : Continuous (Function.uncurry φ) := by
      refine Continuous.finset_sup'_apply Finset.univ_nonempty fun x _ ↦
        Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦ ?_
      have h1 : Continuous fun p : ((Σ _ : Fin m, Fin d) → ℝ) × (Unit → ℝ) ↦
          ⟪u.1, matApply p.1 x.1⟫ :=
        continuous_const.inner ((continuous_matApply x.1).comp continuous_fst)
      exact (continuous_const.sub h1).add
        (continuous_const.mul ((continuous_apply ()).comp continuous_snd))
    have hγ_int : Integrable (fun γ : Unit → ℝ ↦ γ ())
        (Measure.pi fun _ : Unit ↦ gaussianReal 0 1) := by
      have hpres : MeasurePreserving (Function.eval ())
          (Measure.pi fun _ : Unit ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
        measurePreserving_eval _ ()
      have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
      exact (hpres.integrable_comp h1.aestronglyMeasurable).2 h1
    have hγ_abs_int : Integrable (fun γ : Unit → ℝ ↦ |γ ()|)
        (Measure.pi fun _ : Unit ↦ gaussianReal 0 1) := by
      simpa [Real.norm_eq_abs] using hγ_int.norm
    have hφ_int : Integrable (Function.uncurry φ)
        (P.prod (Measure.pi fun _ : Unit ↦ gaussianReal 0 1)) := by
      let dom : (((Σ _ : Fin m, Fin d) → ℝ) × (Unit → ℝ)) → ℝ := fun p ↦
        √(m : ℝ) + ‖WithLp.toLp 2 p.1‖ + |p.2 ()|
      have hdom_int : Integrable dom (P.prod (Measure.pi fun _ : Unit ↦ gaussianReal 0 1)) :=
        ((integrable_const (√(m : ℝ))).add
          (gaussian_norm_integrable.comp_fst _)).add
          (hγ_abs_int.comp_snd _)
      refine hdom_int.mono' hφ_cont.aestronglyMeasurable (ae_of_all _ fun ⟨G, γ⟩ ↦ ?_)
      rw [Real.norm_eq_abs]
      obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun x : W_set ↦ Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
          √(m : ℝ) * ‖x.1‖ - ⟪u.1, matApply G x.1⟫ + ‖x.1‖ * γ ())
      obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun u : U_set ↦ √(m : ℝ) * ‖x₀.1‖ - ⟪u.1, matApply G x₀.1⟫ + ‖x₀.1‖ * γ ())
      have heq : φ G γ = √(m : ℝ) * ‖x₀.1‖ - ⟪u₀.1, matApply G x₀.1⟫ + ‖x₀.1‖ * γ () :=
        hx₀.trans hu₀
      rw [Function.uncurry_apply_pair, heq]
      have hx1 : ‖x₀.1‖ ≤ 1 := norm_le_one_of_mem_symConvHull hT (hW_sub x₀.2)
      have hu1 : ‖u₀.1‖ = 1 := by
        have h := hU_sub u₀.2; rwa [Metric.mem_sphere, dist_zero_right] at h
      have hcs : |⟪u₀.1, matApply G x₀.1⟫| ≤ ‖WithLp.toLp 2 G‖ := by
        calc |⟪u₀.1, matApply G x₀.1⟫| ≤ ‖u₀.1‖ * ‖matApply G x₀.1‖ := abs_real_inner_le_norm _ _
          _ = ‖matApply G x₀.1‖ := by rw [hu1, one_mul]
          _ ≤ ‖WithLp.toLp 2 G‖ * ‖x₀.1‖ := norm_matApply_le_frob G x₀.1
          _ ≤ ‖WithLp.toLp 2 G‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
          _ = ‖WithLp.toLp 2 G‖ := mul_one _
      have h1 : |√(m : ℝ) * ‖x₀.1‖| ≤ √(m : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg hsm_pos.le (norm_nonneg _))]; nlinarith
      have h2 : |‖x₀.1‖ * γ ()| ≤ |γ ()| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) hx1
      have htri1 := abs_add_le (√(m : ℝ) * ‖x₀.1‖ - ⟪u₀.1, matApply G x₀.1⟫) (‖x₀.1‖ * γ ())
      have htri2 := abs_sub (√(m : ℝ) * ‖x₀.1‖) ⟪u₀.1, matApply G x₀.1⟫
      dsimp only [dom]; linarith
    have hrew_int : ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
          Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
            c x + ⟪uVec (x, u), WithLp.toLp 2 ω⟫) ∂P_U =
        ∫ G, (∫ γ, φ G γ ∂(Measure.pi fun _ : Unit ↦ gaussianReal 0 1)) ∂P := by
      simp_rw [hφ_eq]
      have h1 : ∫ ω, φ (ω ∘ Sum.inl) (ω ∘ Sum.inr) ∂P_U =
          ∫ p, Function.uncurry φ p ∂(P.prod (Measure.pi fun _ : Unit ↦ gaussianReal 0 1)) :=
        integral_comp_measurePreserving hmp_prod hφ_cont.aestronglyMeasurable
      rw [h1, integral_prod _ hφ_int]; rfl
    rw [hrew_int]
    refine integral_mono hMG_int hφ_int.integral_prod_left fun G ↦ ?_
    refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    have hinf_lb : ∀ γ : Unit → ℝ,
        √(m : ℝ) * ‖x.1‖ - ‖matApply G x.1‖ + ‖x.1‖ * γ () ≤ φ G γ := fun γ ↦ by
      refine le_trans ?_ (Finset.le_sup' (f := fun x' : W_set ↦
        Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
          √(m : ℝ) * ‖x'.1‖ - ⟪u.1, matApply G x'.1⟫ + ‖x'.1‖ * γ ()) (Finset.mem_univ x))
      refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
      have hu1 : ‖u.1‖ = 1 := by
        have h := hU_sub u.2; rwa [Metric.mem_sphere, dist_zero_right] at h
      have hcs : ⟪u.1, matApply G x.1⟫ ≤ ‖matApply G x.1‖ := by
        calc ⟪u.1, matApply G x.1⟫ ≤ ‖u.1‖ * ‖matApply G x.1‖ := real_inner_le_norm _ _
          _ = ‖matApply G x.1‖ := by rw [hu1, one_mul]
      linarith
    have hγ_mean : ∫ γ : Unit → ℝ, γ () ∂(Measure.pi fun _ : Unit ↦ gaussianReal 0 1) = 0 := by
      have hpres : MeasurePreserving (Function.eval ())
          (Measure.pi fun _ : Unit ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
        measurePreserving_eval _ ()
      exact (integral_comp_measurePreserving hpres (g := id)
        continuous_id.aestronglyMeasurable).trans (by simp)
    have hφG_int : Integrable (φ G) (Measure.pi fun _ : Unit ↦ gaussianReal 0 1) := by
      refine ((integrable_const (√(m : ℝ) + ‖WithLp.toLp 2 G‖)).add
        hγ_abs_int).mono'
        (hφ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun γ ↦ ?_)
      rw [Real.norm_eq_abs]
      obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun x' : W_set ↦ Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
          √(m : ℝ) * ‖x'.1‖ - ⟪u.1, matApply G x'.1⟫ + ‖x'.1‖ * γ ())
      obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun u : U_set ↦ √(m : ℝ) * ‖x₀.1‖ - ⟪u.1, matApply G x₀.1⟫ + ‖x₀.1‖ * γ ())
      rw [show φ G γ =
        √(m : ℝ) * ‖x₀.1‖ - ⟪u₀.1, matApply G x₀.1⟫ + ‖x₀.1‖ * γ () from hx₀.trans hu₀]
      have hx1 : ‖x₀.1‖ ≤ 1 := norm_le_one_of_mem_symConvHull hT (hW_sub x₀.2)
      have hu1 : ‖u₀.1‖ = 1 := by
        have h := hU_sub u₀.2; rwa [Metric.mem_sphere, dist_zero_right] at h
      have hcs : |⟪u₀.1, matApply G x₀.1⟫| ≤ ‖WithLp.toLp 2 G‖ := by
        calc |⟪u₀.1, matApply G x₀.1⟫| ≤ ‖u₀.1‖ * ‖matApply G x₀.1‖ := abs_real_inner_le_norm _ _
          _ = ‖matApply G x₀.1‖ := by rw [hu1, one_mul]
          _ ≤ ‖WithLp.toLp 2 G‖ * ‖x₀.1‖ := norm_matApply_le_frob G x₀.1
          _ ≤ ‖WithLp.toLp 2 G‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
          _ = ‖WithLp.toLp 2 G‖ := mul_one _
      have h1 : |√(m : ℝ) * ‖x₀.1‖| ≤ √(m : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg hsm_pos.le (norm_nonneg _))]; nlinarith
      have h2 : |‖x₀.1‖ * γ ()| ≤ |γ ()| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]; exact mul_le_of_le_one_left (abs_nonneg _) hx1
      have htri1 := abs_add_le (√(m : ℝ) * ‖x₀.1‖ - ⟪u₀.1, matApply G x₀.1⟫) (‖x₀.1‖ * γ ())
      have htri2 := abs_sub (√(m : ℝ) * ‖x₀.1‖) ⟪u₀.1, matApply G x₀.1⟫
      dsimp only [Pi.add_apply]; linarith
    have hlhs_eval : ∫ γ : Unit → ℝ, (√(m : ℝ) * ‖x.1‖ - ‖matApply G x.1‖ + ‖x.1‖ * γ ())
        ∂(Measure.pi fun _ : Unit ↦ gaussianReal 0 1) = √(m : ℝ) * ‖x.1‖ - ‖matApply G x.1‖ := by
      rw [integral_add (integrable_const _) (hγ_int.const_mul _), integral_const_mul, hγ_mean,
        mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    rw [← hlhs_eval]
    exact integral_mono ((integrable_const _).add (hγ_int.const_mul _)) hφG_int hinf_lb
  -- RHS upper bound via `η`-net on `S^{m-1}` + Gaussian width on `symConvHull T`.
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  have hrhs_le :
      ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
        Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
          c x + ⟪vVec (x, u), WithLp.toLp 2 ω'⟫) ∂P_V ≤
      √2 + η * √(m : ℝ) + √(2 * Real.log (2 * (N : ℝ))) := by
    let ψ : (Fin m ⊕ Fin d → ℝ) → ℝ := fun ω' ↦
      max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖) +
      η * ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖ +
      Finset.univ.sup' hneN fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 (ω' ∘ Sum.inr)⟫|
    have hpt : ∀ ω' : Fin m ⊕ Fin d → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
          Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
            c x + ⟪vVec (x, u), WithLp.toLp 2 ω'⟫) ≤ ψ ω' := by
      intro ω'
      let h : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (ω' ∘ Sum.inl)
      let g : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (ω' ∘ Sum.inr)
      refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
      have hx1 : ‖x.1‖ ≤ 1 := norm_le_one_of_mem_symConvHull hT (hW_sub x.2)
      have hmin_h : ∃ u₀ : U_set, ⟪u₀.1, h⟫ ≤ -‖h‖ + η * ‖h‖ := by
        by_cases hh : h = 0
        · obtain ⟨u₀⟩ := ‹Nonempty U_set›
          exact ⟨u₀, by simp [hh]⟩
        · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
          let y : EuclideanSpace ℝ (Fin m) := -(‖h‖⁻¹ • h)
          have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
            rw [Metric.mem_sphere, dist_zero_right]
            simp [y, norm_neg, norm_smul, inv_mul_cancel₀ hh_pos.ne']
          have hmem := hU_cov hy_mem
          rw [Set.mem_iUnion₂] at hmem
          obtain ⟨u₀, hu₀, hdist⟩ := hmem
          refine ⟨⟨u₀, hu₀⟩, ?_⟩
          rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist
          have hinner : ⟪u₀, h⟫ = ⟪y, h⟫ + ⟪u₀ - y, h⟫ := by rw [inner_sub_left]; ring
          have hy_in : ⟪y, h⟫ = -‖h‖ := by
            simp only [y, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq]
            field_simp [hh_pos.ne']
          have herr : ⟪u₀ - y, h⟫ ≤ η * ‖h‖ :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _))
          linarith
      obtain ⟨u₀, hu₀⟩ := hmin_h
      have hle_u0 := Finset.inf'_le (f := fun u : U_set ↦ c x + ⟪vVec (x, u), WithLp.toLp 2 ω'⟫)
        (Finset.mem_univ u₀)
      have hv_split : c x + ⟪vVec (x, u₀), WithLp.toLp 2 ω'⟫ =
          ‖x.1‖ * (√(m : ℝ) + ⟪u₀.1, h⟫) + ⟪x.1, g⟫ := by
        dsimp only [c, vVec, h, g]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
          Function.comp_apply]
        have h1 : ∑ r : Fin m, ω' (.inl r) * (‖x.1‖ * u₀.1 r) =
            ‖x.1‖ * ∑ r : Fin m, ω' (.inl r) * u₀.1 r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [h1]; ring
      have hx_g : ⟪x.1, g⟫ ≤ Finset.univ.sup' hneN fun i : Fin N ↦ |⟪T i, g⟫| := by
        obtain ⟨w, hw, hxeq⟩ := hW_sub x.2
        rw [hxeq, sum_inner]
        calc ∑ i : Fin N, ⟪w i • T i, g⟫
            ≤ ∑ i : Fin N, |w i| * |⟪T i, g⟫| := Finset.sum_le_sum fun i _ ↦ by
              rw [real_inner_smul_left]
              exact (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ ∑ i : Fin N, |w i| * (Finset.univ.sup' hneN fun j : Fin N ↦ |⟪T j, g⟫|) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (f := fun j : Fin N ↦ |⟪T j, g⟫|) (Finset.mem_univ i))
                (abs_nonneg _)
          _ = (∑ i : Fin N, |w i|) * (Finset.univ.sup' hneN fun j : Fin N ↦ |⟪T j, g⟫|) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (Finset.univ.sup' hneN fun j : Fin N ↦ |⟪T j, g⟫|) :=
              mul_le_mul_of_nonneg_right hw
                (le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j : Fin N ↦ |⟪T j, g⟫|)
                  (Finset.mem_univ ⟨0, hN⟩)))
          _ = _ := one_mul _
      have hterm1 : ‖x.1‖ * (√(m : ℝ) + ⟪u₀.1, h⟫) ≤
          max (0 : ℝ) (√(m : ℝ) - ‖h‖) + η * ‖h‖ := by
        have h1 : √(m : ℝ) + ⟪u₀.1, h⟫ ≤ max (0 : ℝ) (√(m : ℝ) - ‖h‖) + η * ‖h‖ := by
          linarith [le_max_right (0 : ℝ) (√(m : ℝ) - ‖h‖)]
        have h2 : 0 ≤ max (0 : ℝ) (√(m : ℝ) - ‖h‖) + η * ‖h‖ := by
          linarith [le_max_left (0 : ℝ) (√(m : ℝ) - ‖h‖), mul_nonneg hη_pos.le (norm_nonneg h)]
        calc ‖x.1‖ * (√(m : ℝ) + ⟪u₀.1, h⟫)
            ≤ ‖x.1‖ * (max (0 : ℝ) (√(m : ℝ) - ‖h‖) + η * ‖h‖) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ ≤ 1 * (max (0 : ℝ) (√(m : ℝ) - ‖h‖) + η * ‖h‖) :=
              mul_le_mul_of_nonneg_right hx1 h2
          _ = max (0 : ℝ) (√(m : ℝ) - ‖h‖) + η * ‖h‖ := one_mul _
      dsimp only [ψ]; linarith
    have hmp_l : MeasurePreserving (fun ω' : Fin m ⊕ Fin d → ℝ ↦ ω' ∘ Sum.inl) P_V P_m :=
      measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi _)
    have hmp_r : MeasurePreserving (fun ω' : Fin m ⊕ Fin d → ℝ ↦ ω' ∘ Sum.inr) P_V P_d :=
      measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi _)
    have hi1 : Integrable (fun h : Fin m → ℝ ↦ max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 h‖)) P_m :=
      (integrable_const (√(m : ℝ))).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun h ↦ by
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le hsm_pos.le (by linarith [norm_nonneg (WithLp.toLp 2 h)]))
    have hi2 : Integrable (fun h : Fin m → ℝ ↦ η * ‖WithLp.toLp 2 h‖) P_m :=
      gaussian_norm_integrable.const_mul η
    have hi3 : Integrable (fun g : Fin d → ℝ ↦
        Finset.univ.sup' hneN fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 g⟫|) P_d :=
      gaussian_norm_integrable.mono'
        (Continuous.finset_sup'_apply hneN fun i _ ↦ by fun_prop).aestronglyMeasurable
        (ae_of_all _ fun g ↦ by
          have hnn : 0 ≤ Finset.univ.sup' hneN fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 g⟫| :=
            le_trans (abs_nonneg _) (Finset.le_sup' (f := fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 g⟫|)
              (Finset.mem_univ ⟨0, hN⟩))
          rw [Real.norm_of_nonneg hnn]
          refine Finset.sup'_le hneN _ fun i _ ↦
            (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _)).trans_eq (one_mul _)))
    have hi1_comp : Integrable
        (fun ω' : Fin m ⊕ Fin d → ℝ ↦ max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖))
        P_V := (hmp_l.integrable_comp hi1.aestronglyMeasurable).2 hi1
    have hi2_comp : Integrable
        (fun ω' : Fin m ⊕ Fin d → ℝ ↦ η * ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖) P_V :=
      (hmp_l.integrable_comp hi2.aestronglyMeasurable).2 hi2
    have hi3_comp : Integrable
        (fun ω' : Fin m ⊕ Fin d → ℝ ↦
          Finset.univ.sup' hneN fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 (ω' ∘ Sum.inr)⟫|) P_V :=
      (hmp_r.integrable_comp hi3.aestronglyMeasurable).2 hi3
    have hi12_comp : Integrable
        (fun ω' : Fin m ⊕ Fin d → ℝ ↦
          max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖) +
          η * ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖) P_V := hi1_comp.add hi2_comp
    have hψ_int : Integrable ψ P_V := hi12_comp.add hi3_comp
    have hv_int : Integrable (fun ω' : Fin m ⊕ Fin d → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
          Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
            c x + ⟪vVec (x, u), WithLp.toLp 2 ω'⟫) P_V := by
      have hcont : Continuous fun ω' : Fin m ⊕ Fin d → ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
            Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
              c x + ⟪vVec (x, u), WithLp.toLp 2 ω'⟫ :=
        Continuous.finset_sup'_apply Finset.univ_nonempty fun x _ ↦
          Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦ by fun_prop
      let dom : (Fin m ⊕ Fin d → ℝ) → ℝ := fun ω' ↦
        √(m : ℝ) + ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖ + ‖WithLp.toLp 2 (ω' ∘ Sum.inr)‖
      have hdom_int : Integrable dom P_V :=
        ((integrable_const (√(m : ℝ))).add
          ((hmp_l.integrable_comp gaussian_norm_integrable.aestronglyMeasurable).2
            gaussian_norm_integrable)).add
          ((hmp_r.integrable_comp gaussian_norm_integrable.aestronglyMeasurable).2
            gaussian_norm_integrable)
      refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω' ↦ ?_)
      rw [Real.norm_eq_abs]
      obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun x : W_set ↦ Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
          c x + ⟪vVec (x, u), WithLp.toLp 2 ω'⟫)
      obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun u : U_set ↦ c x₀ + ⟪vVec (x₀, u), WithLp.toLp 2 ω'⟫)
      rw [hx₀.trans hu₀]
      have hx1 : ‖x₀.1‖ ≤ 1 := norm_le_one_of_mem_symConvHull hT (hW_sub x₀.2)
      have hu1 : ‖u₀.1‖ = 1 := by
        have h := hU_sub u₀.2; rwa [Metric.mem_sphere, dist_zero_right] at h
      have hrew : c x₀ + ⟪vVec (x₀, u₀), WithLp.toLp 2 ω'⟫ =
          √(m : ℝ) * ‖x₀.1‖ + ‖x₀.1‖ * ⟪u₀.1, WithLp.toLp 2 (ω' ∘ Sum.inl)⟫ +
            ⟪x₀.1, WithLp.toLp 2 (ω' ∘ Sum.inr)⟫ := by
        dsimp only [c, vVec]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
          Function.comp_apply]
        have h1 : ∑ r : Fin m, ω' (.inl r) * (‖x₀.1‖ * u₀.1 r) =
            ‖x₀.1‖ * ∑ r : Fin m, ω' (.inl r) * u₀.1 r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [h1]; ring
      rw [hrew]
      have h1 : |√(m : ℝ) * ‖x₀.1‖| ≤ √(m : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg hsm_pos.le (norm_nonneg _))]; nlinarith
      have h2 : |‖x₀.1‖ * ⟪u₀.1, WithLp.toLp 2 (ω' ∘ Sum.inl)⟫| ≤
          ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖ := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        calc ‖x₀.1‖ * |⟪u₀.1, WithLp.toLp 2 (ω' ∘ Sum.inl)⟫|
            ≤ 1 * (‖u₀.1‖ * ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖) :=
              mul_le_mul hx1 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
          _ = ‖WithLp.toLp 2 (ω' ∘ Sum.inl)‖ := by rw [hu1, one_mul, one_mul]
      have h3 : |⟪x₀.1, WithLp.toLp 2 (ω' ∘ Sum.inr)⟫| ≤ ‖WithLp.toLp 2 (ω' ∘ Sum.inr)‖ :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)).trans_eq (one_mul _))
      have htri1 := abs_add_le
        (√(m : ℝ) * ‖x₀.1‖ + ‖x₀.1‖ * ⟪u₀.1, WithLp.toLp 2 (ω' ∘ Sum.inl)⟫)
        ⟪x₀.1, WithLp.toLp 2 (ω' ∘ Sum.inr)⟫
      have htri2 := abs_add_le (√(m : ℝ) * ‖x₀.1‖)
        (‖x₀.1‖ * ⟪u₀.1, WithLp.toLp 2 (ω' ∘ Sum.inl)⟫)
      dsimp only [dom]; linarith
    calc ∫ ω', (Finset.univ.sup' Finset.univ_nonempty fun x : W_set ↦
            Finset.univ.inf' Finset.univ_nonempty fun u : U_set ↦
              c x + ⟪vVec (x, u), WithLp.toLp 2 ω'⟫) ∂P_V
        ≤ ∫ ω', ψ ω' ∂P_V := integral_mono hv_int hψ_int hpt
      _ = (∫ h, max (0 : ℝ) (√(m : ℝ) - ‖WithLp.toLp 2 h‖) ∂P_m) +
          η * (∫ h, ‖WithLp.toLp 2 h‖ ∂P_m) +
          ∫ g, (Finset.univ.sup' hneN fun i : Fin N ↦ |⟪T i, WithLp.toLp 2 g⟫|) ∂P_d := by
          dsimp only [ψ]
          rw [integral_add hi12_comp hi3_comp, integral_add hi1_comp hi2_comp,
            integral_comp_measurePreserving hmp_l hi1.aestronglyMeasurable,
            integral_comp_measurePreserving hmp_l hi2.aestronglyMeasurable,
            integral_comp_measurePreserving hmp_r hi3.aestronglyMeasurable,
            integral_const_mul]
      _ ≤ √2 + η * √(m : ℝ) + √(2 * Real.log (2 * (N : ℝ))) := by
          have h1 := gaussian_sqrt_sub_norm_pos_le hm1
          have h2 : η * ∫ h, ‖WithLp.toLp 2 h‖ ∂P_m ≤ η * √(m : ℝ) := by
            have := gaussian_norm_integral_le (α := Fin m)
            simp only [Fintype.card_fin] at this
            exact mul_le_mul_of_nonneg_left this hη_pos.le
          have h3 := gaussian_max_abs_inner_le hN T hT
          linarith
  exact hlhs_le.trans (hgordon.trans hrhs_le)

/-- **Gordon–Markov existence of a linear map `A`** simultaneously preserving all pairwise squared
distances of `K` and satisfying `‖A x‖ ≥ ‖x‖ - δ` on the symmetric convex hull `conv(±T)`. -/
private lemma exists_outer_extension_matrix {d k N : ℕ} (hN : 1 ≤ N)
    (K : Fin k → EuclideanSpace ℝ (Fin d))
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (hT : ∀ i, ‖T i‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (m : ℕ), 1 ≤ m ∧
      m ≤ ⌈(1024 / δ ^ 2) * (Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 4)⌉₊ + 1 ∧
      ∃ A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
        (∀ i j : Fin k,
          (1 - δ) * ‖K i - K j‖ ^ 2 ≤ ‖A (K i - K j)‖ ^ 2 ∧
          ‖A (K i - K j)‖ ^ 2 ≤ (1 + δ) * ‖K i - K j‖ ^ 2) ∧
        (∀ x ∈ symConvHull T, ‖x‖ - δ ≤ ‖A x‖) := by
  classical
  let m : ℕ := ⌈(1024 / δ ^ 2) * (Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 4)⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm_lb : (1024 / δ ^ 2) * (Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 4) ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil ((1024 / δ ^ 2) * (Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 4))
    have h2 : (⌈(1024 / δ ^ 2) * (Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 4)⌉₊ : ℝ) ≤
        (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    exact h1.trans h2
  set P := Measure.pi fun _ : Σ _ : Fin m, Fin d ↦ gaussianReal 0 1
  -- Step 1: Finite `η`-net `U_set` of `S^{m-1}` and finite `τ`-net `W_set` of `symConvHull T`.
  let η : ℝ := δ / 16
  have hη_pos : 0 < η := by positivity
  obtain ⟨U_set, hU_sub, hU_fin, hU_cov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1) hη_pos
  let _ : Fintype U_set := hU_fin.fintype
  have hU_nonempty : Nonempty U_set := by
    let e0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single ⟨0, hm1⟩ (1 : ℝ))
    have he0_mem : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e0, Pi.single_apply]
      nlinarith [norm_nonneg e0]
    have hmem := hU_cov he0_mem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨u, hu, _⟩ := hmem
    exact ⟨⟨u, hu⟩⟩
  let τ : ℝ := (δ / 32) / (1 + √(d : ℝ))
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨W_set0, hW0_sub, hW0_fin, hW0_cov⟩ :=
    finite_cover_balls_of_compact (isCompact_symConvHull T) hτ_pos
  let W_set : Set (EuclideanSpace ℝ (Fin d)) := insert 0 W_set0
  have hW_fin : W_set.Finite := hW0_fin.insert 0
  let _ : Fintype W_set := hW_fin.fintype
  have h0W : (0 : EuclideanSpace ℝ (Fin d)) ∈ W_set := Set.mem_insert 0 _
  have hW_sub : W_set ⊆ symConvHull T := Set.insert_subset (zero_mem_symConvHull T) hW0_sub
  -- Step 2: Invoke Gordon comparison on `(W_set, U_set)` and Markov on `Z G`.
  have hneW : (Finset.univ : Finset W_set).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, h0W⟩⟩
  let M_G : ((Σ _ : Fin m, Fin d) → ℝ) → ℝ := fun G ↦
    Finset.univ.sup' hneW fun x : W_set ↦ √(m : ℝ) * ‖x.1‖ - ‖matApply G x.1‖
  have hMG_cont : Continuous M_G :=
    Continuous.finset_sup'_apply hneW fun x _ ↦
      continuous_const.sub (continuous_matApply x.1).norm
  have hMG_nonneg : ∀ G, 0 ≤ M_G G := fun G ↦ by
    have h0 := Finset.le_sup' (f := fun x : W_set ↦ √(m : ℝ) * ‖x.1‖ - ‖matApply G x.1‖)
      (Finset.mem_univ ⟨0, h0W⟩)
    exact le_trans (by simp) h0
  have hMG_int : Integrable M_G P := by
    refine (integrable_const (√(m : ℝ))).mono' hMG_cont.aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (hMG_nonneg G)]
    refine Finset.sup'_le hneW _ fun x _ ↦ ?_
    have hx1 : ‖x.1‖ ≤ 1 := norm_le_one_of_mem_symConvHull hT (hW_sub x.2)
    have hnn := norm_nonneg (matApply G x.1)
    nlinarith
  have hMG_exp_le : ∫ G, M_G G ∂P ≤ √2 + η * √(m : ℝ) + √(2 * Real.log (2 * (N : ℝ))) :=
    gordon_net_expectation_le hm1 hN T hT hη_pos hU_fin hU_sub hU_cov h0W hW_sub
  let Z : ((Σ _ : Fin m, Fin d) → ℝ) → ℝ := fun G ↦ M_G G + τ * (√(m : ℝ) + ‖WithLp.toLp 2 G‖)
  have hZ_nonneg : 0 ≤ᵐ[P] Z := ae_of_all _ fun G ↦
    add_nonneg (hMG_nonneg G) (mul_nonneg hτ_pos.le (add_nonneg hsm_pos.le (norm_nonneg _)))
  have hZ_int : Integrable Z P :=
    hMG_int.add (((integrable_const (√(m : ℝ))).add gaussian_norm_integrable).const_mul τ)
  have hZ_exp : ∫ G, Z G ∂P < (1 / 4 : ℝ) * (δ * √(m : ℝ)) := by
    have hG_frob : ∫ G, ‖WithLp.toLp 2 G‖ ∂P ≤ √(m : ℝ) * √(d : ℝ) := by
      have h := gaussian_norm_integral_le (α := Σ _ : Fin m, Fin d)
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, Nat.cast_mul] at h
      rwa [Real.sqrt_mul (Nat.cast_nonneg m)] at h
    have hZ_eval : ∫ G, Z G ∂P ≤
        (√2 + η * √(m : ℝ) + √(2 * Real.log (2 * (N : ℝ)))) +
        τ * (√(m : ℝ) + √(m : ℝ) * √(d : ℝ)) := by
      dsimp only [Z]
      have hadd_f : Integrable (fun G : (Σ _ : Fin m, Fin d) → ℝ ↦
          √(m : ℝ) + ‖WithLp.toLp 2 G‖) P :=
        (integrable_const _).add gaussian_norm_integrable
      rw [integral_add hMG_int (hadd_f.const_mul τ), integral_const_mul,
        integral_add (integrable_const _) gaussian_norm_integrable,
        integral_const, probReal_univ, one_smul]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (√(m : ℝ))) hG_frob) hτ_pos.le
      linarith
    have hτ_term : τ * (√(m : ℝ) + √(m : ℝ) * √(d : ℝ)) = (δ / 32) * √(m : ℝ) := by
      dsimp only [τ]
      have hpos : 0 < 1 + √(d : ℝ) := by positivity
      field_simp [hpos.ne']
    have hlogN_le : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (k : ℝ)])
    have hsmall : √2 + √(2 * Real.log (2 * (N : ℝ))) ≤ (δ / 8) * √(m : ℝ) := by
      have hsq_lhs : (√2 + √(2 * Real.log (2 * (N : ℝ)))) ^ 2 ≤
          4 + 4 * Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) := by
        have h1 : (√2 + √(2 * Real.log (2 * (N : ℝ)))) ^ 2 ≤
            2 * (√2 ^ 2 + √(2 * Real.log (2 * (N : ℝ))) ^ 2) := by
          nlinarith [sq_nonneg (√2 - √(2 * Real.log (2 * (N : ℝ))))]
        have hlogN_nn : 0 ≤ 2 * Real.log (2 * (N : ℝ)) := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (N : ℝ))]
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hlogN_nn] at h1
        linarith
      have hsq_rhs : 4 + 4 * Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) ≤
          ((δ / 8) * √(m : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]
        have hmul := mul_le_mul_of_nonneg_left hm_lb (by positivity : (0 : ℝ) ≤ (δ / 8) ^ 2)
        have hsimp : (δ / 8) ^ 2 * ((1024 / δ ^ 2) *
            (Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 4)) =
            16 * Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 64 := by
          field_simp [hδ0.ne']; ring
        have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) :=
          Real.log_nonneg (by nlinarith [sq_nonneg (k : ℝ)])
        linarith
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (2 * Real.log (2 * (N : ℝ))),
        mul_nonneg (by positivity : (0 : ℝ) ≤ δ / 8) hsm_pos.le]
    rw [hτ_term] at hZ_eval
    dsimp only [η] at hZ_eval
    linarith [mul_pos hδ0 hsm_pos]
  have hmarkov : P.real {G | δ * √(m : ℝ) ≤ Z G} < 1 / 4 := by
    have hm := mul_meas_ge_le_integral_of_nonneg hZ_nonneg hZ_int (δ * √(m : ℝ))
    have hmul : (δ * √(m : ℝ)) * P.real {G | δ * √(m : ℝ) ≤ Z G} < (δ * √(m : ℝ)) * (1 / 4) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  -- Step 3: Union bound over all `k²` pairs for Gaussian JL on `K`.
  let badPair (i j : Fin k) : Set ((Σ _ : Fin m, Fin d) → ℝ) :=
    {G | ¬ ((1 - δ) * ‖K i - K j‖ ^ 2 ≤
        (1 / (m : ℝ)) * ∑ r : Fin m, (∑ l : Fin d, G ⟨r, l⟩ * (K i - K j) l) ^ 2 ∧
        (1 / (m : ℝ)) * ∑ r : Fin m, (∑ l : Fin d, G ⟨r, l⟩ * (K i - K j) l) ^ 2 ≤
        (1 + δ) * ‖K i - K j‖ ^ 2)}
  let badJL : Set ((Σ _ : Fin m, Fin d) → ℝ) := ⋃ p : Fin k × Fin k, badPair p.1 p.2
  have hbadJL_le : P.real badJL < 1 / 2 := by
    have h1 : P.real badJL ≤ ∑ p : Fin k × Fin k, P.real (badPair p.1 p.2) :=
      measureReal_iUnion_fintype_le _
    have h2 : ∑ p : Fin k × Fin k, P.real (badPair p.1 p.2) ≤
        ((k : ℝ) ^ 2) * (2 * Real.exp (-(m : ℝ) * δ ^ 2 / 8)) := by
      calc ∑ p : Fin k × Fin k, P.real (badPair p.1 p.2)
          ≤ ∑ _p : Fin k × Fin k, (2 * Real.exp (-(m : ℝ) * δ ^ 2 / 8)) :=
            Finset.sum_le_sum fun p _ ↦ gaussian_jl_pair_tail hm1 hδ0 hδ1 (K p.1 - K p.2)
        _ = ((k : ℝ) ^ 2) * (2 * Real.exp (-(m : ℝ) * δ ^ 2 / 8)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, ← sq]
    have hprod : ((k : ℝ) ^ 2) * (2 * (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4)⁻¹) < 1 := by
      have hpos : 0 < 2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4 := by positivity
      have : (k : ℝ) ^ 2 * (2 * (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4)⁻¹) =
          (2 * (k : ℝ) ^ 2) / (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) := by ring
      rw [this, div_lt_one hpos]
      linarith
    have h3 : ((k : ℝ) ^ 2) * (2 * Real.exp (-(m : ℝ) * δ ^ 2 / 8)) < 1 / 2 := by
      have hexp2 : Real.exp (-(m : ℝ) * δ ^ 2 / 8) ≤
          (1 / 2) * (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4)⁻¹ := by
        have hpos : 0 < 2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4 := by positivity
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hinv2 : (1 / 2 : ℝ) ≥ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2e
        have hcomb : Real.exp (-(m : ℝ) * δ ^ 2 / 8) ≤
            Real.exp (-1) * (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4)⁻¹ := by
          rw [← Real.exp_log hpos, ← Real.exp_neg, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hmul := mul_le_mul_of_nonneg_left hm_lb (by positivity : (0 : ℝ) ≤ δ ^ 2 / 8)
          have hsimp : (δ ^ 2 / 8) * ((1024 / δ ^ 2) *
              (Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 4)) =
              128 * Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 512 := by
            field_simp [hδ0.ne']; ring
          have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) :=
            Real.log_nonneg (by nlinarith [sq_nonneg (k : ℝ)])
          linarith
        exact hcomb.trans (mul_le_mul_of_nonneg_right hinv2 (inv_nonneg.mpr hpos.le))
      have hmul2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp2 (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (k : ℝ))
      linarith
    linarith
  -- Step 4: Positive probability of avoiding `badJL ∪ {G | δ * √m ≤ Z G}` yields the desired `G`.
  have hbad_lt_one : P.real (badJL ∪ {G | δ * √(m : ℝ) ≤ Z G}) < 1 := by
    have h1 := measureReal_union_le (μ := P) badJL {G | δ * √(m : ℝ) ≤ Z G}
    linarith
  have hex_G : ∃ G : (Σ _ : Fin m, Fin d) → ℝ, G ∉ badJL ∪ {G | δ * √(m : ℝ) ≤ Z G} := by
    by_contra hall
    push Not at hall
    have huniv : badJL ∪ {G | δ * √(m : ℝ) ≤ Z G} = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, probReal_univ] at hbad_lt_one
    linarith
  obtain ⟨G, hG⟩ := hex_G
  rw [Set.mem_union, not_or] at hG
  obtain ⟨hG_jl, hG_gordon⟩ := hG
  simp only [Set.mem_ofPred_eq, not_le] at hG_gordon
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (1 / √(m : ℝ)) • matApply G
  refine ⟨m, hm1, le_rfl, A, ?_, ?_⟩
  · intro i j
    have hnot : G ∉ badPair i j := fun h ↦ hG_jl (Set.mem_iUnion.mpr ⟨(i, j), h⟩)
    simp only [badPair, Set.mem_ofPred_eq, not_not] at hnot
    have hnorm_eq : ‖A (K i - K j)‖ ^ 2 =
        (1 / (m : ℝ)) * ∑ r : Fin m, (∑ l : Fin d, G ⟨r, l⟩ * (K i - K j) l) ^ 2 := by
      simp only [A, LinearMap.smul_apply, norm_smul, mul_pow, one_div, inv_pow,
        Real.sq_sqrt hm_pos.le, EuclideanSpace.norm_sq_eq, matApply, LinearMap.coe_mk,
        AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq]
    exact hnot
  · intro x hx
    have hmem := hW0_cov hx
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨x', hx', hdist⟩ := hmem
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    let w' : W_set := ⟨x', Set.mem_insert_of_mem 0 hx'⟩
    have hMG_ge : √(m : ℝ) * ‖x'‖ - ‖matApply G x'‖ ≤ M_G G :=
      Finset.le_sup' (f := fun w : W_set ↦ √(m : ℝ) * ‖w.1‖ - ‖matApply G w.1‖)
        (Finset.mem_univ w')
    have hdiff_x : ‖x‖ - ‖x'‖ ≤ ‖x - x'‖ := norm_sub_norm_le x x'
    have hdiff_G : ‖matApply G x'‖ - ‖matApply G x‖ ≤ ‖matApply G (x - x')‖ := by
      have h1 := norm_sub_norm_le (matApply G x') (matApply G x)
      rw [norm_sub_rev, ← map_sub] at h1
      exact h1
    have hGx_lip : ‖matApply G (x - x')‖ ≤ ‖WithLp.toLp 2 G‖ * τ :=
      (norm_matApply_le_frob G (x - x')).trans (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _))
    have hbound : √(m : ℝ) * ‖x‖ - ‖matApply G x‖ ≤ Z G := by
      dsimp only [Z]
      nlinarith [hdist.le, hsm_pos.le]
    have hlt : √(m : ℝ) * ‖x‖ - ‖matApply G x‖ ≤ δ * √(m : ℝ) := hbound.trans hG_gordon.le
    have hA_norm : ‖A x‖ = ‖matApply G x‖ / √(m : ℝ) := by
      change ‖(1 / √(m : ℝ)) • matApply G x‖ = ‖matApply G x‖ / √(m : ℝ)
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(m : ℝ)), one_div,
        div_eq_inv_mul]
    rw [hA_norm, le_div_iff₀ hsm_pos]
    nlinarith

/-! ### Section 2: Outer Extension via Hahn–Banach and Nearest-Terminal Extension -/

/-- **Outer Extension Lemma (Narayanan–Nelson)**: if `A` satisfies `‖A x‖ ≥ ‖x‖ - δ` on all of
`symConvHull T`, then for every unit vector `u` there exists `u' ∈ closedBall 0 1` such that
`|⟪u', A (T i)⟫ - ⟪u, T i⟫| ≤ δ` for every `i`. -/
private lemma exists_outer_extension_vec {d m N : ℕ}
    (T : Fin N → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {δ : ℝ} (hδ : 0 < δ)
    (hconv : ∀ x ∈ symConvHull T, ‖x‖ - δ ≤ ‖A x‖)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    ∃ u' : EuclideanSpace ℝ (Fin m), ‖u'‖ ≤ 1 ∧
      ∀ i : Fin N, |⟪u', A (T i)⟫ - ⟪u, T i⟫| ≤ δ := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v i ↦ ⟪v, A (T i)⟫
        map_add' := fun v₁ v₂ ↦ by ext i; exact inner_add_left v₁ v₂ (A (T i))
        map_smul' := fun c v ↦ by ext i; exact real_inner_smul_left v (A (T i)) c }
  let B : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 1
  let Q : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-δ) δ
  let S : Set (Fin N → ℝ) := (L '' B) + Q
  have hS_convex : Convex ℝ S :=
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).linear_image L.toLinearMap).add
      (convex_pi fun _ _ ↦ convex_Icc (-δ) δ)
  have hS_compact : IsCompact S :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).image L.continuous).add
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let b : Fin N → ℝ := fun i ↦ ⟪u, T i⟫
  suffices hb_mem : b ∈ S by
    obtain ⟨_, ⟨u', hu', rfl⟩, z, hz, hsum⟩ := Set.mem_add.mp hb_mem
    refine ⟨u', by rwa [Metric.mem_closedBall, dist_zero_right] at hu', fun i ↦ ?_⟩
    have hi : ⟪u', A (T i)⟫ + z i = ⟪u, T i⟫ := congrFun hsum i
    have hzi := hz i (Set.mem_univ i)
    rw [Set.mem_Icc] at hzi
    rw [abs_le]
    constructor <;> linarith
  by_contra hb_not
  obtain ⟨φ, c, hφb, hφS⟩ := geometric_hahn_banach_point_closed hS_convex hS_compact.isClosed hb_not
  let w : Fin N → ℝ := fun i ↦ -φ (Pi.single i 1)
  have hφ_eval : ∀ y : Fin N → ℝ, -φ y = ∑ i : Fin N, w i * y i := by
    intro y
    have hy : y = ∑ i : Fin N, y i • (Pi.single i (1 : ℝ) : Fin N → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]; dsimp only [w]; ring
  let x : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, w i • T i
  let v : EuclideanSpace ℝ (Fin m) := if A x = 0 then 0 else ‖A x‖⁻¹ • A x
  have hv_mem : v ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [v]
    split_ifs with h0
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  let z : Fin N → ℝ := fun i ↦ if 0 ≤ w i then δ else -δ
  have hz_mem : z ∈ Q := fun i _ ↦ by
    dsimp only [z]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hs_mem : L v + z ∈ S := Set.add_mem_add (Set.mem_image_of_mem L hv_mem) hz_mem
  have hstrict : -φ (L v + z) < -φ b := by linarith [hφS (L v + z) hs_mem]
  have hLv_eval : ∑ i : Fin N, w i * (L v) i = ‖A x‖ := by
    have h1 : ∑ i : Fin N, w i * (L v) i = ⟪v, A x⟫ := by
      dsimp only [L, x]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_smul_right]; rfl
    rw [h1]
    dsimp only [v]
    split_ifs with h0
    · simp [h0]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [(norm_pos_iff.mpr h0).ne']
  have hz_eval : ∑ i : Fin N, w i * z i = δ * ∑ i : Fin N, |w i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [z]
    split_ifs with hnn
    · rw [abs_of_nonneg hnn]; ring
    · rw [abs_of_neg (not_le.mp hnn)]; ring
  have hb_eval : ∑ i : Fin N, w i * b i ≤ ‖x‖ := by
    have h1 : ∑ i : Fin N, w i * b i = ⟪u, x⟫ := by
      dsimp only [b, x]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right]
    rw [h1]
    exact (real_inner_le_norm u x).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg x)).trans_eq
      (one_mul _))
  rw [hφ_eval, hφ_eval] at hstrict
  have hsum_add : ∑ i : Fin N, w i * (L v + z) i =
      (∑ i : Fin N, w i * (L v) i) + ∑ i : Fin N, w i * z i := by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum_add, hLv_eval, hz_eval] at hstrict
  have hlt_x : ‖A x‖ + δ * ∑ i : Fin N, |w i| < ‖x‖ := lt_of_lt_of_le hstrict hb_eval
  have hW_pos : 0 < ∑ i : Fin N, |w i| := by
    by_contra hle
    have h0 : ∑ i : Fin N, |w i| = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    have hw0 : ∀ i : Fin N, w i = 0 := fun i ↦
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp h0 i
        (Finset.mem_univ i))
    have hx0 : x = 0 := by simp [x, hw0]
    simp [hx0, h0] at hlt_x
  set W_tot : ℝ := ∑ i : Fin N, |w i|
  let x' : EuclideanSpace ℝ (Fin d) := W_tot⁻¹ • x
  have hx'_mem : x' ∈ symConvHull T := by
    refine ⟨fun i ↦ W_tot⁻¹ * w i, ?_, ?_⟩
    · simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hW_pos), ← Finset.mul_sum]
      rw [inv_mul_cancel₀ hW_pos.ne']
    · dsimp only [x', x]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  have hconv_x' := hconv x' hx'_mem
  have hx'_norm : ‖x'‖ = W_tot⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le)]
  have hAx'_norm : ‖A x'‖ = W_tot⁻¹ * ‖A x‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le)]
  rw [hx'_norm, hAx'_norm] at hconv_x'
  have hmul := mul_le_mul_of_nonneg_left hconv_x' hW_pos.le
  rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul, one_mul] at hmul
  linarith

/-- **Narayanan–Nelson Terminal Johnson–Lindenstrauss Lemma**: for every `ε ∈ (0, 1)`, `d`, `k`,
and `k` terminal points `K : Fin k → EuclideanSpace ℝ (Fin d)`, there exists a dimension
`m ≤ ⌈(262144 / ε ^ 2) * (Real.log (4 * (k : ℝ) ^ 2 + 4) + 4)⌉₊ + 2` (i.e. `O(ε⁻² log(k + 2))`)
and a map `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` preserving all terminal-to-point
distances within `1 ± ε`. -/
theorem exists_terminal_jl {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {d k : ℕ}
    (K : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃ (m : ℕ),
      m ≤ ⌈(262144 / ε ^ 2) * (Real.log (4 * (k : ℝ) ^ 2 + 4) + 4)⌉₊ + 2 ∧
      ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m),
        ∀ (i : Fin k) (y : EuclideanSpace ℝ (Fin d)),
          (1 - ε) * ‖K i - y‖ ≤ ‖f (K i) - f y‖ ∧
          ‖f (K i) - f y‖ ≤ (1 + ε) * ‖K i - y‖ := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, by omega, fun _ ↦ 0, fun i ↦ Fin.elim0 i⟩
  let δ : ℝ := ε / 16
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
  let N : ℕ := k * k
  have hN : 1 ≤ N := Nat.mul_pos hk hk
  let ePair : Fin N ≃ Fin k × Fin k := finProdFinEquiv.symm
  let T : Fin N → EuclideanSpace ℝ (Fin d) := fun idx ↦
    let p := ePair idx
    if K p.1 = K p.2 then 0 else ‖K p.1 - K p.2‖⁻¹ • (K p.1 - K p.2)
  have hT_norm : ∀ idx : Fin N, ‖T idx‖ ≤ 1 := by
    intro idx
    dsimp only [T]
    split_ifs with h0
    · simp
    · have hne : K (ePair idx).1 - K (ePair idx).2 ≠ 0 := sub_ne_zero.mpr h0
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  obtain ⟨m, hm1, hm_le, A, hA_jl, hA_conv⟩ := exists_outer_extension_matrix hN K T hT_norm hδ0 hδ1
  have hnearest : ∀ y : EuclideanSpace ℝ (Fin d),
      ∃ x₀ : Fin k, ∀ j : Fin k, ‖y - K x₀‖ ≤ ‖y - K j‖ := by
    intro y
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
      (fun j ↦ ‖y - K j‖) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    exact ⟨x₀, fun j ↦ hx₀ j (Finset.mem_univ j)⟩
  choose x₀ hx₀ using hnearest
  have houter : ∀ y : EuclideanSpace ℝ (Fin d),
      ∃ u' : EuclideanSpace ℝ (Fin m), ‖u'‖ ≤ 1 ∧
        (∀ idx : Fin N,
          |⟪u', A (T idx)⟫ -
            ⟪if y = K (x₀ y) then 0 else ‖y - K (x₀ y)‖⁻¹ • (y - K (x₀ y)), T idx⟫| ≤ δ) := by
    intro y
    let u : EuclideanSpace ℝ (Fin d) :=
      if y = K (x₀ y) then 0 else ‖y - K (x₀ y)‖⁻¹ • (y - K (x₀ y))
    have hu : ‖u‖ ≤ 1 := by
      dsimp only [u]
      split_ifs with h0
      · simp
      · have hne : y - K (x₀ y) ≠ 0 := sub_ne_zero.mpr h0
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    exact exists_outer_extension_vec T A hδ0 hA_conv hu
  choose u' hu'_norm hu'_inner using houter
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m + 1)) := fun y ↦
    let r : ℝ := ‖y - K (x₀ y)‖
    WithLp.toLp 2 fun q : Fin (m + 1) ↦
      if hq : q.val < m then (A (K (x₀ y)) + r • u' y) ⟨q.val, hq⟩
      else r * √(1 - ‖u' y‖ ^ 2)
  have hf_term : ∀ j : Fin k,
      f (K j) = WithLp.toLp 2 fun q : Fin (m + 1) ↦
        if hq : q.val < m then (A (K j)) ⟨q.val, hq⟩ else 0 := by
    intro j
    have hr0 : ‖K j - K (x₀ (K j))‖ = 0 := by
      have hle := hx₀ (K j) j
      rw [sub_self, norm_zero] at hle
      exact le_antisymm hle (norm_nonneg _)
    have hkeq : K (x₀ (K j)) = K j := (sub_eq_zero.mp (norm_eq_zero.mp hr0)).symm
    ext q
    dsimp only [f]
    rw [hr0, hkeq]
    split_ifs <;> simp
  have hm_bound : m + 1 ≤ ⌈(262144 / ε ^ 2) * (Real.log (4 * (k : ℝ) ^ 2 + 4) + 4)⌉₊ + 2 := by
    have hceq : (1024 / δ ^ 2) * (Real.log (2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4) + 4) =
        (262144 / ε ^ 2) * (Real.log (4 * (k : ℝ) ^ 2 + 4) + 4) := by
      have hN_eq : (N : ℝ) = (k : ℝ) ^ 2 := by simp [N, sq]
      have harg : 2 * (N : ℝ) + 2 * (k : ℝ) ^ 2 + 4 = 4 * (k : ℝ) ^ 2 + 4 := by rw [hN_eq]; ring
      rw [harg]; dsimp only [δ]; field_simp [hε0.ne']; ring
    rw [hceq] at hm_le
    omega
  refine ⟨m + 1, hm_bound, f, fun j y ↦ ?_⟩
  set r : ℝ := ‖y - K (x₀ y)‖
  set w : EuclideanSpace ℝ (Fin d) := K (x₀ y) - K j
  have hsq_split : ‖f (K j) - f y‖ ^ 2 =
      ‖A w + r • u' y‖ ^ 2 + r ^ 2 * (1 - ‖u' y‖ ^ 2) := by
    rw [norm_sub_rev, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hfront : ∑ q : Fin m, (f y q.castSucc - f (K j) q.castSucc) ^ 2 =
        ‖A w + r • u' y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hf_term j]
      dsimp only [f]
      simp only [Fin.val_castSucc, q.isLt, ↓reduceDIte, Real.norm_eq_abs, sq_abs]
      have hsub : (A (K (x₀ y)) + r • u' y) q - (A (K j)) q = (A w + r • u' y) q := by
        simp [w, map_sub]; ring
      rw [hsub]
    have hlast : (f y (Fin.last m) - f (K j) (Fin.last m)) ^ 2 = r ^ 2 * (1 - ‖u' y‖ ^ 2) := by
      rw [hf_term j]
      dsimp only [f]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, sub_zero, mul_pow]
      have hnn : 0 ≤ 1 - ‖u' y‖ ^ 2 := by nlinarith [hu'_norm y, norm_nonneg (u' y)]
      rw [Real.sq_sqrt hnn]
    rw [hfront, hlast]
  have hsq_exp : ‖f (K j) - f y‖ ^ 2 = ‖A w‖ ^ 2 + 2 * r * ⟪u' y, A w⟫ + r ^ 2 := by
    rw [hsq_split, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow,
      real_inner_smul_right, real_inner_comm]
    ring
  have htrue_exp : ‖K j - y‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪y - K (x₀ y), w⟫ + r ^ 2 := by
    have hrew : K j - y = -(w + (y - K (x₀ y))) := by dsimp only [w]; abel
    rw [hrew, norm_neg, norm_add_sq_real, real_inner_comm]
  have herr_sq : |‖f (K j) - f y‖ ^ 2 - ‖K j - y‖ ^ 2| ≤ 8 * δ * ‖K j - y‖ ^ 2 := by
    have hr_le : r ≤ ‖K j - y‖ := by rw [norm_sub_rev]; exact hx₀ y j
    have hw_le : ‖w‖ ≤ 2 * ‖K j - y‖ := by
      have htri : ‖K (x₀ y) - K j‖ ≤ ‖K (x₀ y) - y‖ + ‖y - K j‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (K (x₀ y)) y, norm_sub_rev y (K j)] at htri
      linarith
    have hjl_err : |‖A w‖ ^ 2 - ‖w‖ ^ 2| ≤ δ * ‖w‖ ^ 2 := by
      have h := hA_jl (x₀ y) j
      rw [abs_le]; constructor <;> linarith
    have hcross_err : |r * ⟪u' y, A w⟫ - ⟪y - K (x₀ y), w⟫| ≤ δ * r * ‖w‖ := by
      by_cases hy0 : y = K (x₀ y)
      · have hysub : y - K (x₀ y) = 0 := sub_eq_zero.mpr hy0
        have hr0 : r = 0 := by rw [show r = ‖y - K (x₀ y)‖ from rfl, hysub, norm_zero]
        rw [hr0, hysub]; simp
      · by_cases hw0 : K (x₀ y) = K j
        · have hwz : w = 0 := sub_eq_zero.mpr hw0
          rw [hwz]; simp
        · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw0)
          have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
          let idx : Fin N := ePair.symm (x₀ y, j)
          have hT_idx : T idx = ‖w‖⁻¹ • w := by
            dsimp only [T, idx]; rw [ePair.apply_symm_apply]; simp [hw0, w]
          have hinner := hu'_inner y idx
          simp only [hy0, ↓reduceIte, hT_idx, map_smul, real_inner_smul_right,
            real_inner_smul_left] at hinner
          have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hr_pos.le hw_pos.le)
          rw [← abs_of_pos (mul_pos hr_pos hw_pos), ← abs_mul] at hmul
          have hsimp : r * ‖w‖ *
              (‖w‖⁻¹ * ⟪u' y, A w⟫ - ‖w‖⁻¹ * (‖y - K (x₀ y)‖⁻¹ * ⟪y - K (x₀ y), w⟫)) =
              r * ⟪u' y, A w⟫ - ⟪y - K (x₀ y), w⟫ := by
            change r * ‖w‖ * (‖w‖⁻¹ * ⟪u' y, A w⟫ - ‖w‖⁻¹ * (r⁻¹ * ⟪y - K (x₀ y), w⟫)) = _
            field_simp [hr_pos.ne', hw_pos.ne']
          rw [hsimp, abs_of_pos (mul_pos hr_pos hw_pos)] at hmul
          linarith
    have hdiff : ‖f (K j) - f y‖ ^ 2 - ‖K j - y‖ ^ 2 =
        (‖A w‖ ^ 2 - ‖w‖ ^ 2) + 2 * (r * ⟪u' y, A w⟫ - ⟪y - K (x₀ y), w⟫) := by
      rw [hsq_exp, htrue_exp]; ring
    rw [hdiff]
    calc |(‖A w‖ ^ 2 - ‖w‖ ^ 2) + 2 * (r * ⟪u' y, A w⟫ - ⟪y - K (x₀ y), w⟫)|
        ≤ |‖A w‖ ^ 2 - ‖w‖ ^ 2| + 2 * |r * ⟪u' y, A w⟫ - ⟪y - K (x₀ y), w⟫| := by
          have := abs_add_le (‖A w‖ ^ 2 - ‖w‖ ^ 2) (2 * (r * ⟪u' y, A w⟫ - ⟪y - K (x₀ y), w⟫))
          rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      _ ≤ δ * ‖w‖ ^ 2 + 2 * (δ * r * ‖w‖) := by linarith
      _ ≤ δ * (2 * ‖K j - y‖) ^ 2 + 2 * (δ * ‖K j - y‖ * (2 * ‖K j - y‖)) := by
          have hw2 : ‖w‖ ^ 2 ≤ (2 * ‖K j - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
          have hrw : r * ‖w‖ ≤ ‖K j - y‖ * (2 * ‖K j - y‖) :=
            mul_le_mul hr_le hw_le (norm_nonneg _) (norm_nonneg _)
          nlinarith
      _ = 8 * δ * ‖K j - y‖ ^ 2 := by ring
  have herr_bounds := abs_le.mp herr_sq
  have h8δ : 8 * δ = ε / 2 := by dsimp only [δ]; ring
  rw [h8δ] at herr_bounds
  rw [norm_sub_rev (K j) y]
  constructor
  · have hsq_lb : ((1 - ε) * ‖y - K j‖) ^ 2 ≤ ‖f (K j) - f y‖ ^ 2 := by
      rw [norm_sub_rev y (K j)]
      nlinarith [sq_nonneg ε, sq_nonneg ‖K j - y‖]
    nlinarith [norm_nonneg (f (K j) - f y),
      mul_nonneg (by linarith : 0 ≤ 1 - ε) (norm_nonneg (y - K j))]
  · have hsq_ub : ‖f (K j) - f y‖ ^ 2 ≤ ((1 + ε) * ‖y - K j‖) ^ 2 := by
      rw [norm_sub_rev y (K j)]
      nlinarith [sq_nonneg ε, sq_nonneg ‖K j - y‖]
    nlinarith [norm_nonneg (f (K j) - f y),
      mul_nonneg (by linarith : 0 ≤ 1 + ε) (norm_nonneg (y - K j))]

end

end Papers.arxiv_1907_06857
