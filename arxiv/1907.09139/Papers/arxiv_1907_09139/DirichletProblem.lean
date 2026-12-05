module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrihari Sridharan, Sharvari Neetin
   Tikekar, "A Laplacian on the Full Shift Space", arXiv:1907.09139v5 (updated 2021-05-25),
   https://arxiv.org/abs/1907.09139. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09139.Laplacian

/-!
# Solution to the Dirichlet Boundary Value Problem on the Full Shift Space

This module formalizes Section 9 and Theorem 1.1 of Sridharan and Tikekar, *A Laplacian on the Full
Shift Space* (`arXiv:1907.09139v5`, updated 2021-05-25), together with non-vacuity witnesses and
verified formalization-notes counterexamples:

1. **Action of `H_n` on the Green's operator (Lemma 9.1)**:
   `diffOp_greensOp_eq_neg_integral` proves `H_n (G_μ f)(p) = -∫ χ_p^n f dμ` for `n ≥ 1`,
   `p ∈ V_n \ V_{n-1}`, and `f ∈ L^1(μ)` using `X_n (-G_n) = I` (`XMat_mul_neg_GMat`).
2. **Poisson equation for `G_μ` (Lemma 9.2)**:
   `hasLaplacian_greensOp_neg` proves `G_μ f ∈ D_μ` and `Δ(G_μ f) = -f` for every
   `f ∈ C(Σ_N^+)`.
3. **Dirichlet boundary value problem (Theorem 1.1 / Theorem 9.3)**:
   `dirichlet_bvp_existence` constructs `u = ∑_{p ∈ V_0} ζ(p) χ_p^0 - G_μ f ∈ D_μ` satisfying
   `Δ u = f` and `u|_{V_0} = ζ`, and `dirichlet_bvp_solution_iff` characterizes all solutions as
   `u + h` where `h` is harmonic (`Δ h = 0`) and vanishes on `V_0`.
4. **Non-vacuity witnesses and formalization-notes counterexamples**:
   explicit non-harmonic solution witness (`nonvacuous_dirichlet_bvp_witness`), nontrivial
   boundary-vanishing harmonic function (`nontrivial_harmonic_vanishing_on_boundary`), Section 5
   resistance-bound counterexample (`section5_resistance_counterexample_N4_m1`), and Section 8
   pointwise `L^1`-bound counterexample (`section8_pointwise_bound_counterexample`).

## Main declarations

- `Papers.arxiv_1907_09139.diffOp_greensFnReal_kernel`, `diffOp_greensOp_eq_neg_integral`.
- `Papers.arxiv_1907_09139.hasLaplacian_greensOp_neg`.
- `Papers.arxiv_1907_09139.dirichletSolution`, `dirichlet_bvp_existence`,
  `dirichlet_bvp_solution_iff`.
- `Papers.arxiv_1907_09139.nonvacuous_dirichlet_bvp_witness`,
  `nontrivial_harmonic_vanishing_on_boundary`,
  `section5_resistance_counterexample_N4_m1`, `section8_pointwise_bound_counterexample`.

## Source correspondence

- Compiled source: `main.tex` (`arXiv:1907.09139v5`, Section 9 and Theorem 1.1: Lemma 9.1,
  Lemma 9.2, Theorem 9.3).

## Formalization notes

- Section 5 (`section5_resistance_counterexample_N4_m1`): `R(a, b) > m + 1` fails for `N ≥ 4`
  (`m ≥ 1`) and `N = 3, m = 1`, and the `δ_1^2 + δ_2^2` upper bound is negative at `m = 1`
  (see `README.md`, `## Formalization Notes`).
- Section 8 (`section8_pointwise_bound_counterexample`): the uniform pointwise bound in the proof
  of Theorem 8.2(1) fails for localized `L^1` functions of norm `1` (see `README.md`,
  `## Formalization Notes`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1907_09139

/-! ### Action of `H_n` on `G_μ f` and `Δ(G_μ f) = -f` -/

section DirichletProblem

/-- Pointwise kernel identity: for `2 ≤ N`, `k : ℕ`, `p ∈ VNew N (k + 1)`, and any
`y : ShiftSpace N`,
`-(N - 1) * g(p, y) + ∑ q ∈ delNbhd N (k + 1) p, g(q, y) = -χ_p^{k+1}(y)`. -/
theorem diffOp_greensFnReal_kernel {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {p : ShiftSpace N}
    (hp : p ∈ VNew N (k + 1)) (y : ShiftSpace N) :
    -((N - 1 : ℕ) : ℝ) * greensFnReal N p y +
        ∑ q ∈ delNbhd N (k + 1) p, greensFnReal N q y =
      -chiCyl p (k + 1) y := by
  classical
  have hp_sdiff := mem_VNew_succ_iff.mp hp
  have hpV : p ∈ VSet N (k + 1) := hp_sdiff.1
  have hpar_mem : mParent (k + 1) p ∈ VSet N k := by
    simpa [Nat.add_one_sub_one] using mParent_mem_VSet (Nat.succ_pos k) p
  have hp_sum : greensFnReal N p y =
      ∑ m ∈ Finset.Icc 1 k, greensTerm N m p y + greensTerm N (k + 1) p y := by
    rw [greensFnReal_of_mem_VSet hpV y,
      show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hpar_sum : greensFnReal N (mParent (k + 1) p) y =
      ∑ m ∈ Finset.Icc 1 k, greensTerm N m (mParent (k + 1) p) y :=
    greensFnReal_of_mem_VSet hpar_mem y
  have hq_sum : ∀ q ∈ newDelNbhd N (k + 1) p,
      greensFnReal N q y =
        ∑ m ∈ Finset.Icc 1 k, greensTerm N m q y + greensTerm N (k + 1) q y := by
    intro q hq
    have hqV : q ∈ VSet N (k + 1) :=
      VNew_subset_VSet N (k + 1) (newDelNbhd_subset_VNew (Nat.succ_pos k) p hq)
    rw [greensFnReal_of_mem_VSet hqV y,
      show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hlow_eq : ∀ q ∈ delNbhd N (k + 1) p, ∀ m ∈ Finset.Icc 1 k,
      greensTerm N m q y = greensTerm N m p y := by
    intro q hq m hm
    have hm_le : m + 1 ≤ k + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hm).2
    have hq_cyl : q ∈ PiNat.cylinder p (k + 1) := by
      rw [PiNat.mem_cylinder_iff]
      intro i hi
      exact ((mem_delNbhd_iff.mp hq).2.2 i hi).symm
    exact greensTerm_eq_of_mem_cylinder (PiNat.cylinder_anti p hm_le hq_cyl)
      (PiNat.self_mem_cylinder y (m + 1))
  rw [delNbhd_eq_insert_newDelNbhd (Nat.succ_pos k) hp_sdiff,
    Finset.sum_insert (mParent_notMem_newDelNbhd (Nat.succ_pos k) p),
    hp_sum, hpar_sum, Finset.sum_congr rfl hq_sum, Finset.sum_add_distrib]
  have hcancel :
      -((N - 1 : ℕ) : ℝ) * (∑ m ∈ Finset.Icc 1 k, greensTerm N m p y) +
        (∑ m ∈ Finset.Icc 1 k, greensTerm N m (mParent (k + 1) p) y +
          ∑ q ∈ newDelNbhd N (k + 1) p, ∑ m ∈ Finset.Icc 1 k, greensTerm N m q y) = 0 := by
    have hpar_low :
        ∑ m ∈ Finset.Icc 1 k, greensTerm N m (mParent (k + 1) p) y =
          ∑ m ∈ Finset.Icc 1 k, greensTerm N m p y :=
      Finset.sum_congr rfl fun m hm ↦
        hlow_eq (mParent (k + 1) p) (mParent_mem_delNbhd (Nat.succ_pos k) hp_sdiff) m hm
    have hnew_low :
        ∑ q ∈ newDelNbhd N (k + 1) p, ∑ m ∈ Finset.Icc 1 k, greensTerm N m q y =
          ∑ _q ∈ newDelNbhd N (k + 1) p, ∑ m ∈ Finset.Icc 1 k, greensTerm N m p y := by
      refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      exact hlow_eq q (mem_newDelNbhd_iff.mp hq).1 m hm
    rw [hpar_low, hnew_low, Finset.sum_const, nsmul_eq_mul,
      card_newDelNbhd (Nat.succ_pos k) hp_sdiff]
    have hN1 : 1 ≤ N := by omega
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub hN1]
    ring
  have htop :
      -((N - 1 : ℕ) : ℝ) * greensTerm N (k + 1) p y +
        ∑ q ∈ newDelNbhd N (k + 1) p, greensTerm N (k + 1) q y = -chiCyl p (k + 1) y := by
    have hterm_val : ∀ z ∈ VNew N (k + 1),
        greensTerm N (k + 1) z y =
          ∑ s ∈ VNew N (k + 1), GMat N (k + 1) z s * chiCyl s (k + 1) y := by
      intro z hz
      rw [greensTerm_def]
      have hrow : ∀ r ∈ VNew N (k + 1),
          (∑ s ∈ VNew N (k + 1), GMat N (k + 1) r s * chiCyl r (k + 1) z * chiCyl s (k + 1) y) =
            if r = z then
              ∑ s ∈ VNew N (k + 1), GMat N (k + 1) z s * chiCyl s (k + 1) y
            else 0 := by
        intro r hr
        by_cases hrz : r = z
        · subst hrz
          have hc1 : chiCyl r (k + 1) r = 1 :=
            (chiCyl_eq_one_iff_eq_of_mem_VNew hr hr).mpr rfl
          rw [ite_eq_left rfl]
          refine Finset.sum_congr rfl fun s _ ↦ by rw [hc1, mul_one]
        · have hc0 : chiCyl r (k + 1) z = 0 := by
            by_contra hne
            have hmem : z ∈ PiNat.cylinder r (k + 1 + 1) := by
              by_contra hn
              exact hne (chiCyl_eq_zero_iff.mpr hn)
            exact hrz ((chiCyl_eq_one_iff_eq_of_mem_VNew hr hz).mp (chiCyl_eq_one_iff.mpr hmem))
          rw [ite_eq_right hrz]
          exact Finset.sum_eq_zero fun s _ ↦ by rw [hc0, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq', ite_eq_left hz]
    rw [hterm_val p hp, Finset.sum_congr rfl fun q hq ↦
        hterm_val q (newDelNbhd_subset_VNew (Nat.succ_pos k) p hq)]
    have hswap1 :
        ∑ q ∈ newDelNbhd N (k + 1) p,
          ∑ s ∈ VNew N (k + 1), GMat N (k + 1) q s * chiCyl s (k + 1) y =
        ∑ s ∈ VNew N (k + 1),
          (∑ q ∈ newDelNbhd N (k + 1) p, GMat N (k + 1) q s) * chiCyl s (k + 1) y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_mul]
    rw [hswap1, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hX_id : ∀ s ∈ VNew N (k + 1),
        (-((N - 1 : ℕ) : ℝ) * (GMat N (k + 1) p s * chiCyl s (k + 1) y) +
          (∑ q ∈ newDelNbhd N (k + 1) p, GMat N (k + 1) q s) * chiCyl s (k + 1) y) =
        -(∑ q ∈ VNew N (k + 1), XMat N (k + 1) p q * (-GMat N (k + 1) q s)) *
          chiCyl s (k + 1) y := by
      intro s hs
      have hX_expand :
          ∑ q ∈ VNew N (k + 1), XMat N (k + 1) p q * (-GMat N (k + 1) q s) =
            ((N - 1 : ℕ) : ℝ) * GMat N (k + 1) p s -
              ∑ q ∈ newDelNbhd N (k + 1) p, GMat N (k + 1) q s := by
        rw [← Finset.add_sum_erase (VNew N (k + 1))
            (fun q ↦ XMat N (k + 1) p q * (-GMat N (k + 1) q s)) hp,
          XMat_apply hp hp, ite_eq_left rfl]
        have hsub : newDelNbhd N (k + 1) p ⊆ (VNew N (k + 1)).erase p := fun q hq ↦
          Finset.mem_erase.mpr ⟨fun hEq ↦ (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hq).1).2.1 hEq,
            newDelNbhd_subset_VNew (Nat.succ_pos k) p hq⟩
        have hterm : ∀ q ∈ (VNew N (k + 1)).erase p,
            XMat N (k + 1) p q * (-GMat N (k + 1) q s) =
              if q ∈ newDelNbhd N (k + 1) p then -GMat N (k + 1) q s else 0 := by
          intro q hq
          rcases Finset.mem_erase.mp hq with ⟨hqp, hqV⟩
          rw [XMat_apply hp hqV, ite_eq_right hqp.symm]
          split_ifs <;> simp
        have hfilt : ((VNew N (k + 1)).erase p).filter (fun q ↦ q ∈ newDelNbhd N (k + 1) p) =
            newDelNbhd N (k + 1) p := by
          ext q; simp only [Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨hsub h, h⟩⟩
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, Finset.sum_neg_distrib]
        ring
      rw [hX_expand]
      ring
    rw [Finset.sum_congr rfl hX_id]
    have hunit : ∀ s ∈ VNew N (k + 1),
        -(∑ q ∈ VNew N (k + 1), XMat N (k + 1) p q * (-GMat N (k + 1) q s)) *
          chiCyl s (k + 1) y =
        if s = p then -chiCyl p (k + 1) y else 0 := by
      intro s hs
      rw [XMat_mul_neg_GMat hN k hp hs]
      by_cases hsp : p = s
      · subst hsp; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right hsp, ite_eq_right (Ne.symm hsp)]; ring
    rw [Finset.sum_congr rfl hunit, Finset.sum_ite_eq', ite_eq_left hp]
  linarith [hcancel, htop]

private theorem integrable_sum_finset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private theorem integral_sum_finset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∑ i ∈ s, ∫ x, g i x ∂μ) = ∫ x, (∑ i ∈ s, g i x) ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hg_s : ∀ j ∈ s, Integrable (g j) μ := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [ih hg_s, ← integral_add (hg i (Finset.mem_insert_self i s))
      (integrable_sum_finset μ s g hg_s)]

/-- For `2 ≤ N`, `1 ≤ n`, `p ∈ VNew N n`, and any `f ∈ L^1(μ)`,
`diffOp N n (greensOp N f) p = -∫ y, chiCyl p n y * f y ∂(bernoulliMeasure N)`. -/
theorem diffOp_greensOp_eq_neg_integral {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {p : ShiftSpace N} (hp : p ∈ VNew N n) {f : ShiftSpace N → ℝ}
    (hf : Integrable f (bernoulliMeasure N)) :
    diffOp N n (greensOp N f) p =
      -∫ y, chiCyl p n y * f y ∂(bernoulliMeasure N) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k] at hp ⊢
  rw [diffOp_of_mem_VNew_succ _ hp]
  simp_rw [greensOp_eq_integral hN f]
  have hint_V : ∀ z ∈ insert p (delNbhd N (k + 1) p),
      Integrable (fun y ↦ greensFnReal N z y * f y) (bernoulliMeasure N) := by
    intro z hz
    have hzV : z ∈ VSet N (k + 1) := by
      rcases Finset.mem_insert.mp hz with rfl | hqz
      · exact VNew_subset_VSet N (k + 1) hp
      · exact (mem_delNbhd_iff.mp hqz).1
    have hbd : ∀ y, |greensFnReal N z y| ≤ ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) / N) := by
      intro y
      rw [abs_of_nonneg (greensFnReal_nonneg N z y), greensFnReal_of_mem_VSet hzV y]
      calc ∑ m ∈ Finset.Icc 1 (k + 1), greensTerm N m z y
          ≤ ∑ _m ∈ Finset.Icc 1 (k + 1), (2 : ℝ) / N := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hm).1
            rw [Nat.add_comm 1 m']
            exact greensTerm_succ_le z y
        _ = ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) / N) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one, nsmul_eq_mul]
    exact hf.bdd_mul (measurable_greensFnReal_left z).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hbd y)
  have hp_int := hint_V p (Finset.mem_insert_self p _)
  have hdel_int : ∀ q ∈ delNbhd N (k + 1) p,
      Integrable (fun y ↦ greensFnReal N q y * f y) (bernoulliMeasure N) := fun q hq ↦
    hint_V q (Finset.mem_insert_of_mem hq)
  rw [← integral_const_mul, integral_sum_finset _ _ _ hdel_int,
    ← integral_add (hp_int.const_mul _) (integrable_sum_finset _ _ _ hdel_int), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hker := diffOp_greensFnReal_kernel hN k hp y
  calc -((N - 1 : ℕ) : ℝ) * (greensFnReal N p y * f y) +
        ∑ q ∈ delNbhd N (k + 1) p, greensFnReal N q y * f y
      = (-((N - 1 : ℕ) : ℝ) * greensFnReal N p y +
          ∑ q ∈ delNbhd N (k + 1) p, greensFnReal N q y) * f y := by
        rw [add_mul, Finset.sum_mul]; ring
    _ = -(chiCyl p (k + 1) y * f y) := by rw [hker]; ring

/-- For `2 ≤ N` and any continuous `f : ShiftSpace N → ℝ`, `greensOp N f ∈ domLaplacian N` and
`HasLaplacian N (greensOp N f) (-f)` (so `laplacian N (greensOp N f) = -f`). -/
theorem hasLaplacian_greensOp_neg {N : ℕ} (hN : 2 ≤ N) {f : ShiftSpace N → ℝ}
    (hf : Continuous f) :
    HasLaplacian N (greensOp N f) (-f) := by
  have : NeZero N := ⟨by omega⟩
  rw [hasLaplacian_iff_forall]
  refine ⟨continuous_greensOp hN hf, hf.neg, fun ε hε ↦ ?_⟩
  let _ := shiftMetricSpace N
  have hunif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 2) (half_pos hε)
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow) δ hδ
  have hM_le : ∀ m ≥ M, (1 / 2 : ℝ) ^ (m + 2) < δ := fun m hm ↦ by
    have := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  refine ⟨max M 1, le_max_right M 1, fun m hm p hp ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right M 1).trans hm
  have hmM : M ≤ m := (le_max_left M 1).trans hm
  have hf_int : Integrable f (bernoulliMeasure N) := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  rw [diffOp_greensOp_eq_neg_integral hN hm1 hp hf_int]
  have hchi_int : Integrable (fun y ↦ chiCyl p m y * f y) (bernoulliMeasure N) :=
    ((continuous_chiCyl p m).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst_int : Integrable (fun y ↦ chiCyl p m y * f p) (bernoulliMeasure N) :=
    ((continuous_chiCyl p m).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfp_eq : (N : ℝ) ^ (m + 1) * ∫ y, chiCyl p m y * f p ∂(bernoulliMeasure N) = f p := by
    rw [integral_mul_const, integral_chiCyl N p m]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [inv_pow]
    field_simp [hNne]
  have hdiff_eq :
      (N : ℝ) ^ (m + 1) * (-∫ y, chiCyl p m y * f y ∂(bernoulliMeasure N)) - (-f) p =
        (N : ℝ) ^ (m + 1) * ∫ y, chiCyl p m y * (f p - f y) ∂(bernoulliMeasure N) := by
    have hsub :
        (∫ y, chiCyl p m y * f p ∂(bernoulliMeasure N)) -
          (∫ y, chiCyl p m y * f y ∂(bernoulliMeasure N)) =
          ∫ y, chiCyl p m y * (f p - f y) ∂(bernoulliMeasure N) := by
      rw [← integral_sub hconst_int hchi_int]
      refine integral_congr_ae (ae_of_all _ fun y ↦ by dsimp; ring)
    calc (N : ℝ) ^ (m + 1) * (-∫ y, chiCyl p m y * f y ∂(bernoulliMeasure N)) - (-f) p
        = (N : ℝ) ^ (m + 1) * (-∫ y, chiCyl p m y * f y ∂(bernoulliMeasure N)) +
            (N : ℝ) ^ (m + 1) * ∫ y, chiCyl p m y * f p ∂(bernoulliMeasure N) := by
          rw [Pi.neg_apply, sub_neg_eq_add, hfp_eq]
      _ = (N : ℝ) ^ (m + 1) *
            ((∫ y, chiCyl p m y * f p ∂(bernoulliMeasure N)) -
              (∫ y, chiCyl p m y * f y ∂(bernoulliMeasure N))) := by ring
      _ = (N : ℝ) ^ (m + 1) * ∫ y, chiCyl p m y * (f p - f y) ∂(bernoulliMeasure N) := by
          rw [hsub]
  have hpt_bd : ∀ y : ShiftSpace N,
      ‖chiCyl p m y * (f p - f y)‖ ≤ chiCyl p m y * (ε / 2) := by
    intro y
    by_cases hy : y ∈ PiNat.cylinder p (m + 1)
    · rw [chiCyl_eq_one_iff.mpr hy, one_mul, one_mul, Real.norm_eq_abs]
      have hdist : dist p y ≤ (1 / 2 : ℝ) ^ (m + 2) := by
        rw [shiftMetricSpace_dist_eq, shiftDist_comm]
        exact mem_cylinder_iff_shiftDist_le.mp hy
      have huc_pt : |f p - f y| < ε / 2 := by
        simpa only [Real.dist_eq] using huc (lt_of_le_of_lt hdist (hM_le m hmM))
      exact huc_pt.le
    · rw [chiCyl_eq_zero_iff.mpr hy, zero_mul, zero_mul, norm_zero]
  have hrhs_int : Integrable (fun y ↦ chiCyl p m y * (ε / 2)) (bernoulliMeasure N) :=
    ((continuous_chiCyl p m).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmul_int : Integrable (fun y ↦ chiCyl p m y * (f p - f y)) (bernoulliMeasure N) :=
    (hconst_int.sub hchi_int).congr (ae_of_all _ fun y ↦ by dsimp; ring)
  have hint_bd :
      ‖∫ y, chiCyl p m y * (f p - f y) ∂(bernoulliMeasure N)‖ ≤
        (ε / 2) * (N : ℝ)⁻¹ ^ (m + 1) := by
    calc ‖∫ y, chiCyl p m y * (f p - f y) ∂(bernoulliMeasure N)‖
        ≤ ∫ y, ‖chiCyl p m y * (f p - f y)‖ ∂(bernoulliMeasure N) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, chiCyl p m y * (ε / 2) ∂(bernoulliMeasure N) :=
          integral_mono_ae hmul_int.norm hrhs_int (ae_of_all _ hpt_bd)
      _ = (ε / 2) * (N : ℝ)⁻¹ ^ (m + 1) := by
          rw [integral_mul_const, integral_chiCyl N p m, mul_comm]
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ (m + 1))]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle_half :
      (N : ℝ) ^ (m + 1) * |∫ y, chiCyl p m y * (f p - f y) ∂(bernoulliMeasure N)| ≤ ε / 2 := by
    calc (N : ℝ) ^ (m + 1) * |∫ y, chiCyl p m y * (f p - f y) ∂(bernoulliMeasure N)|
        ≤ (N : ℝ) ^ (m + 1) * ((ε / 2) * (N : ℝ)⁻¹ ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hint_bd) (by positivity)
      _ = ε / 2 := by rw [inv_pow]; field_simp [hNne]
  linarith

/-- Compatibility of `harmExtInf ζ` and the explicit boundary sum `∑ p ∈ VSet N 0, ζ p * χ_p^0`:
for any `ζ : ShiftSpace N → ℝ` and `x : ShiftSpace N`,
`harmExtInf ζ x = ∑ p ∈ VSet N 0, ζ p * chiCyl p 0 x`. -/
theorem harmExtInf_eq_sum_chiCyl_zero {N : ℕ} (ζ : ShiftSpace N → ℝ) (x : ShiftSpace N) :
    harmExtInf ζ x = ∑ p ∈ VSet N 0, ζ p * chiCyl p 0 x := by
  rw [← energyMinimizerExt_def, energyMinimizerExt_eq_approxSeq, harmExtInf_apply]
  congr 1

/-- Explicit solution to the Dirichlet boundary value problem on `ShiftSpace N`:
`dirichletSolution N ζ f x = harmExtInf ζ x - greensOp N f x`. -/
noncomputable def dirichletSolution (N : ℕ) (ζ f : ShiftSpace N → ℝ) (x : ShiftSpace N) : ℝ :=
  harmExtInf ζ x - greensOp N f x

/-- Definitional expansion of `dirichletSolution`. -/
theorem dirichletSolution_def (N : ℕ) (ζ f : ShiftSpace N → ℝ) (x : ShiftSpace N) :
    dirichletSolution N ζ f x = harmExtInf ζ x - greensOp N f x :=
  rfl

/-- For `2 ≤ N`, any continuous forcing `f : ShiftSpace N → ℝ`, and any boundary data
`ζ : ShiftSpace N → ℝ`, `u := dirichletSolution N ζ f` satisfies `HasLaplacian N u f` (hence lies
in `domLaplacian N` and `domEnergy N`) and agrees with `ζ` on `VSet N 0`. -/
theorem dirichlet_bvp_existence {N : ℕ} (hN : 2 ≤ N) {f : ShiftSpace N → ℝ} (hf : Continuous f)
    (ζ : ShiftSpace N → ℝ) :
    HasLaplacian N (dirichletSolution N ζ f) f ∧
      (∀ p ∈ VSet N 0, dirichletSolution N ζ f p = ζ p) := by
  have hharm : IsHarmonic N (harmExtInf ζ) := by
    apply hasLaplacian_zero_of_isEnergyMinimizer
    refine ⟨0, fun p hp x hx ↦ ?_⟩
    rw [harmExtInf_apply, harmExtInf_apply, PiNat.mem_cylinder_iff.mp hx 0 (Nat.zero_lt_one)]
  have hG : HasLaplacian N (greensOp N f) (-f) := hasLaplacian_greensOp_neg hN hf
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have hsub := hharm.sub hG
    rw [zero_sub, neg_neg] at hsub
    exact hsub
  · rw [dirichletSolution_def, greensOp_eq_zero_of_mem_VSet_zero hN f hp, sub_zero,
      harmExtInf_apply]
    obtain ⟨l, rfl⟩ := mem_VSet_zero.mp hp
    rfl

/-- Uniqueness characterization: for `2 ≤ N`, continuous `f`, and boundary data `ζ`, a function
`v` solves `HasLaplacian N v f` with `v|_{VSet N 0} = ζ` iff `v` differs from
`dirichletSolution N ζ f` by a harmonic function vanishing on `VSet N 0`. -/
theorem dirichlet_bvp_solution_iff {N : ℕ} (hN : 2 ≤ N) {f : ShiftSpace N → ℝ} (hf : Continuous f)
    (ζ v : ShiftSpace N → ℝ) :
    (HasLaplacian N v f ∧ ∀ p ∈ VSet N 0, v p = ζ p) ↔
      ∃ h : ShiftSpace N → ℝ, IsHarmonic N h ∧ (∀ p ∈ VSet N 0, h p = 0) ∧
        v = dirichletSolution N ζ f + h := by
  obtain ⟨hu_lap, hu_bd⟩ := dirichlet_bvp_existence hN hf ζ
  constructor
  · rintro ⟨hv_lap, hv_bd⟩
    refine ⟨v - dirichletSolution N ζ f, ?_, fun p hp ↦ ?_, ?_⟩
    · simpa [isHarmonic_iff] using hv_lap.sub hu_lap
    · simp [hv_bd p hp, hu_bd p hp]
    · ext x; simp
  · rintro ⟨h, hh_harm, hh_bd, rfl⟩
    refine ⟨?_, fun p hp ↦ ?_⟩
    · simpa using hu_lap.add hh_harm
    · simp [hu_bd p hp, hh_bd p hp]

end DirichletProblem

/-! ### Non-Vacuity Witnesses and Verified Formalization-Notes Counterexamples -/

section WitnessesAndCounterexamples

/-- Non-vacuity witness for the Dirichlet boundary value problem: for `N = 3`, non-constant
continuous forcing `f(x) = (x 0 : ℝ)` and non-constant boundary data `ζ(p) = (p 0 : ℝ) + 1`, the
solution `u = dirichletSolution 3 ζ f` lies in `domLaplacian 3` and `domEnergy 3`, satisfies
`laplacian 3 u = f ≠ 0` (so is non-harmonic), and matches `ζ` on `VSet 3 0`. -/
theorem nonvacuous_dirichlet_bvp_witness :
    let f : ShiftSpace 3 → ℝ := fun x ↦ (x 0 : ℝ)
    let ζ : ShiftSpace 3 → ℝ := fun p ↦ (p 0 : ℝ) + 1
    let u := dirichletSolution 3 ζ f
    u ∈ domLaplacian 3 ∧ u ∈ domEnergy 3 ∧ laplacian 3 u = f ∧ f ≠ 0 ∧
      (∀ p ∈ VSet 3 0, u p = ζ p) := by
  intro f ζ u
  have hf : Continuous f :=
    (continuous_of_discreteTopology (f := fun l : Fin 3 ↦ (l : ℝ))).comp (continuous_apply 0)
  obtain ⟨hu_lap, hu_bd⟩ := dirichlet_bvp_existence (by omega : 2 ≤ 3) hf ζ
  refine ⟨⟨f, hu_lap⟩, domLaplacian_subset_domEnergy (by omega) ⟨f, hu_lap⟩,
    laplacian_eq_of_hasLaplacian (by omega) hu_lap, ?_, hu_bd⟩
  intro h0
  have hpt := congrFun h0 (fixedPt ⟨1, by omega⟩)
  simp [f] at hpt

/-- Nontriviality of the boundary-vanishing harmonic subspace: for `2 ≤ N`,
`chiCyl (altZero hN 1) 1` is harmonic, vanishes on `VSet N 0`, and is nonzero. -/
theorem nontrivial_harmonic_vanishing_on_boundary {N : ℕ} (hN : 2 ≤ N) :
    let h := chiCyl (altZero hN 1) 1
    IsHarmonic N h ∧ (∀ p ∈ VSet N 0, h p = 0) ∧ h ≠ 0 := by
  intro h
  refine ⟨hasLaplacian_zero_of_isEnergyMinimizer ⟨1, fun p _ x hx ↦ ?_⟩, fun p hp ↦ ?_, ?_⟩
  · have hiff : x ∈ PiNat.cylinder (altZero hN 1) 2 ↔ p ∈ PiNat.cylinder (altZero hN 1) 2 := by
      simp only [PiNat.mem_cylinder_iff]
      exact ⟨fun h1 i hi ↦ (PiNat.mem_cylinder_iff.mp hx i hi).symm.trans (h1 i hi),
        fun h1 i hi ↦ (PiNat.mem_cylinder_iff.mp hx i hi).trans (h1 i hi)⟩
    classical
    simp only [h, chiCyl_def]
    congr 1
    exact propext hiff
  · exact chiCyl_of_mem_VNew_of_mem_VSet_pred le_rfl (altZero_mem_VNew hN le_rfl)
      (by simpa using hp)
  · intro h0
    have hpt := congrFun h0 (altZero hN 1)
    have h1 : chiCyl (altZero hN 1) 1 (altZero hN 1) = 1 :=
      chiCyl_eq_one_iff.mpr (PiNat.self_mem_cylinder _ _)
    rw [show h (altZero hN 1) = chiCyl (altZero hN 1) 1 (altZero hN 1) from rfl, h1] at hpt
    norm_num at hpt

/-- Concrete counterexample (`N = 4, m = 1`) to the resistance bound `R(a, b) > m + 1` and the
associated `δ_1^2 + δ_2^2` inequality: `a = altZero _ 1` and `b = altOne _ 1` satisfy the
alternating conditions (`∈ VNew 4 1`, distinct adjacent symbols, distinct at coordinates `≤ 1`),
yet `effResMetric 4 a b = 3/2 < 2` and the claimed `δ_1^2 + δ_2^2` upper bound is negative at
`m = 1`. -/
theorem section5_resistance_counterexample_N4_m1 :
    let hN : 2 ≤ 4 := by omega
    let a := altZero hN 1
    let b := altOne hN 1
    a ∈ VNew 4 1 ∧ b ∈ VNew 4 1 ∧ a 0 ≠ a 1 ∧ b 0 ≠ b 1 ∧ a 0 ≠ b 0 ∧ a 1 ≠ b 1 ∧
      effResMetric 4 a b = ENNReal.ofReal (3 / 2) ∧
      effResMetric 4 a b < ENNReal.ofReal ((1 : ℝ) + 1) ∧
      (6 * (((1 : ℝ) ^ 2 - 1 - 1) / (((1 : ℝ) ^ 4 + 1) * ((4 : ℝ) - 1) ^ 2 *
        (2 * (4 : ℝ) ^ 2 - 4))) < 0) := by
  intro hN a b
  refine ⟨altZero_mem_VNew hN le_rfl, altOne_mem_VNew hN le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact altSeq_step_ne (by intro h; have := congrArg Fin.val h; norm_num at this) Nat.zero_lt_one
  · exact altSeq_step_ne (by intro h; have := congrArg Fin.val h; norm_num at this) Nat.zero_lt_one
  · intro h; have := congrArg Fin.val h
    simp [a, b, altZero_def, altOne_def, altSeq_apply_of_lt] at this
  · intro h; have := congrArg Fin.val h
    simp [a, b, altZero_def, altOne_def, altSeq_apply_of_ge] at this
  · rw [effResMetric_altZero_altOne hN 1]
    norm_num
  · simpa using effResMetric_altZero_altOne_le_succ (by omega : 4 ≤ 4) le_rfl
  · norm_num

/-- Concrete counterexample (`N = 2, M = 2`) showing that `(G_μ f)(x)` is not bounded by
`((2M - 3)/N + ((N - 1)/N) ∑_{i≥1} (2(M+i)-3)/N^{M+i}) ‖f‖_{L^1} = 9/8`: taking
`x = (0, 1, 0, 1, ...)` and `f = 2 ^ 11 * 1_{C}`, where `C` is a length-`11` cylinder
disagreeing with `x` at index `10`, we have `‖f‖_{L^1} = 1` yet `greensOp 2 f x ≥ 9 > 9/8`. -/
theorem section8_pointwise_bound_counterexample :
    let x : ShiftSpace 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k (by omega)⟩
    let p : ShiftSpace 2 := fun k ↦ if k < 10 then x k else (1 : Fin 2)
    let f : ShiftSpace 2 → ℝ := fun y ↦ (2 : ℝ) ^ 11 * chiCyl p 10 y
    Integrable f (bernoulliMeasure 2) ∧
      (∫ y, ‖f y‖ ∂(bernoulliMeasure 2)) = 1 ∧
      (9 : ℝ) ≤ greensOp 2 f x ∧
      (9 / 8 : ℝ) < greensOp 2 f x := by
  intro x p f
  have hf_cont : Continuous f := continuous_const.mul (continuous_chiCyl p 10)
  have hf_int : Integrable f (bernoulliMeasure 2) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm_eq : ∫ y, ‖f y‖ ∂(bernoulliMeasure 2) = 1 := by
    have hnn : ∀ y, ‖f y‖ = (2 : ℝ) ^ 11 * chiCyl p 10 y := fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (chiCyl_nonneg p 10 y))]
    simp_rw [hnn]
    rw [integral_const_mul, integral_chiCyl 2 p 10]
    norm_num
  have hp_ne : ∀ y ∈ PiNat.cylinder p 11, x ≠ y := by
    intro y hy hEq
    have h10 := PiNat.mem_cylinder_iff.mp hy 10 (by omega)
    rw [← hEq] at h10
    have hv := congrArg Fin.val h10
    simp [x, p] at hv
  have hfd_ge : ∀ y ∈ PiNat.cylinder p 11, 10 ≤ PiNat.firstDiff x y := by
    intro y hy
    rw [← PiNat.mem_cylinder_iff_le_firstDiff (hp_ne y hy)]
    intro i hi
    have hyi := PiNat.mem_cylinder_iff.mp hy i (by omega)
    dsimp [p] at hyi
    rw [ite_eq_left hi] at hyi
    exact hyi.symm
  have hg_ge : ∀ y ∈ PiNat.cylinder p 11, (9 : ℝ) ≤ greensFnReal 2 x y := by
    intro y hy
    rw [greensFnReal_of_ne (hp_ne y hy)]
    have hsub : Finset.Ico 1 10 ⊆ Finset.Ico 1 (PiNat.firstDiff x y + 1) := by
      intro m hm
      simp only [Finset.mem_Ico] at hm ⊢
      exact ⟨hm.1, by have := hfd_ge y hy; omega⟩
    have hterm_ge : ∀ m ∈ Finset.Ico 1 10, greensTerm 2 m x y = 1 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm9 : m ≤ 9 := by have := (Finset.mem_Ico.mp hm).2; omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
      rw [Nat.add_comm 1 k] at hm9 ⊢
      have hx_new : approxSeq x (k + 1) ∈ VNew 2 (k + 1) := by
        rw [approxSeq_mem_VNew_succ_iff]
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp [x] at hv
        omega
      have hxy_k : ∀ i ≤ k + 1, x i = y i := by
        intro i hi
        have hyi := PiNat.mem_cylinder_iff.mp hy i (by omega)
        dsimp [p] at hyi
        rw [ite_eq_left (by omega : i < 10)] at hyi
        exact hyi.symm
      have happ_eq : approxSeq y (k + 1) = approxSeq x (k + 1) := by
        refine eq_of_mem_VSet_of_eq_prefix (approxSeq_mem_VSet y _) (approxSeq_mem_VSet x _)
          fun i hi ↦ ?_
        rw [approxSeq_apply_of_le y hi, approxSeq_apply_of_le x hi, (hxy_k i hi).symm]
      rw [greensTerm_eq, happ_eq, ite_eq_left ⟨hx_new, hx_new⟩,
        GMat_diag hx_new]
      norm_num
    calc (9 : ℝ) = ∑ _m ∈ Finset.Ico 1 10, (1 : ℝ) := by norm_num
      _ = ∑ m ∈ Finset.Ico 1 10, greensTerm 2 m x y :=
          (Finset.sum_congr rfl hterm_ge).symm
      _ ≤ ∑ m ∈ Finset.Ico 1 (PiNat.firstDiff x y + 1), greensTerm 2 m x y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ greensTerm_nonneg 2 _ x y
  have hOp_ge : (9 : ℝ) ≤ greensOp 2 f x := by
    rw [greensOp_eq_integral (by omega : 2 ≤ 2) f x]
    have hpt : ∀ y : ShiftSpace 2, (9 : ℝ) * f y ≤ greensFnReal 2 x y * f y := by
      intro y
      by_cases hy : y ∈ PiNat.cylinder p 11
      · have hfnn : 0 ≤ f y := mul_nonneg (by positivity) (chiCyl_nonneg p 10 y)
        exact mul_le_mul_of_nonneg_right (hg_ge y hy) hfnn
      · have hf0 : f y = 0 := by simp [f, chiCyl_eq_zero_iff.mpr hy]
        simp [hf0]
    have hlhs_int : Integrable (fun y ↦ (9 : ℝ) * f y) (bernoulliMeasure 2) := hf_int.const_mul 9
    have hrhs_int : Integrable (fun y ↦ greensFnReal 2 x y * f y) (bernoulliMeasure 2) := by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
      simpa only [mul_comm] using
        (integrable_greensFnReal (by omega) x).bdd_mul hf_cont.aestronglyMeasurable
          (ae_of_all _ fun y ↦ hC y (Set.mem_univ y))
    have hmul_eq : ∫ y, (9 : ℝ) * f y ∂(bernoulliMeasure 2) = 9 := by
      rw [integral_const_mul]
      have hf_eq : ∫ y, f y ∂(bernoulliMeasure 2) = 1 := by
        simp only [f]
        rw [integral_const_mul, integral_chiCyl 2 p 10]
        norm_num
      rw [hf_eq, mul_one]
    calc (9 : ℝ) = ∫ y, (9 : ℝ) * f y ∂(bernoulliMeasure 2) := hmul_eq.symm
      _ ≤ ∫ y, greensFnReal 2 x y * f y ∂(bernoulliMeasure 2) :=
          integral_mono_ae hlhs_int hrhs_int (ae_of_all _ hpt)
  exact ⟨hf_int, hnorm_eq, hOp_ge, by linarith⟩

end WitnessesAndCounterexamples

end Papers.arxiv_1907_09139
