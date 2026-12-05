module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee,
and Nguyen Van Tuyen, "Second-order optimality conditions for multiobjective optimization problems
with constraints", arXiv:1909.09795 (v1), https://arxiv.org/abs/1909.09795. Original paper
copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1909_09795.OptimalityConditions

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Dimensional Second-Order KKT Conditions and Non-Vacuity Benchmark

Specialization of `main_result_1` to finite-dimensional equality constraints `H : X → Fin p → ℝ`
and inequality constraints `G : X → Fin k → ℝ` with `Q = {z : Fin k → ℝ | ∀ i, z i ≤ 0}`
(Corollary 3.6 of `arXiv:1909.09795v1`, `main.tex`, lines 785–821), together with a joint
non-vacuity benchmark verifying all hypotheses of `main_result_1` on a non-degenerate
multiobjective problem on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations
- `nonposOrthant`: the closed convex orthant `{z : Fin k → ℝ | ∀ i, z i ≤ 0}`.
- `corollary_3_1`: second-order KKT necessary optimality conditions for `C^{1,1}` equality and
  inequality constraints (Corollary 3.6).
- `main_result_1_nonvacuous_benchmark`: joint inhabitation of all hypotheses of `main_result_1` on a
  non-degenerate constrained bi-objective problem on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence
Anchored to `main.tex` (`arXiv:1909.09795v1`, Section 3):
- Corollary 3.6 (`lines 785–821`): `nonposOrthant`, `corollary_3_1`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise BigOperators

namespace Papers.arxiv_1909_09795

/-! ### Part 1: Nonpositive Orthant and Second-Order KKT Conditions (Corollary 3.6) -/

section Corollary31

/-- The nonpositive orthant `-ℝ^k_+ = {z : Fin k → ℝ | ∀ i, z i ≤ 0}`. -/
@[expose] def nonposOrthant (k : ℕ) : Set (Fin k → ℝ) :=
  {z : Fin k → ℝ | ∀ i : Fin k, z i ≤ 0}

/-- Definitional unfolding of `nonposOrthant`. -/
theorem nonposOrthant_def (k : ℕ) : nonposOrthant k = {z : Fin k → ℝ | ∀ i : Fin k, z i ≤ 0} :=
  rfl

/-- Membership characterization for `nonposOrthant`. -/
@[simp, grind =]
theorem mem_nonposOrthant_iff {k : ℕ} {z : Fin k → ℝ} :
    z ∈ nonposOrthant k ↔ ∀ i : Fin k, z i ≤ 0 :=
  Iff.rfl

private lemma convex_nonposOrthant (k : ℕ) : Convex ℝ (nonposOrthant k) :=
  fun z₁ hz₁ z₂ hz₂ a b ha hb hab i ↦ by
    dsimp [nonposOrthant]; nlinarith [hz₁ i, hz₂ i]

private lemma nonempty_interior_nonposOrthant (k : ℕ) :
    (interior (nonposOrthant k)).Nonempty := by
  refine ⟨fun _ ↦ (-1 : ℝ), mem_interior_iff_mem_nhds.mpr ?_⟩
  refine Filter.mem_of_superset
    ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio).mem_nhds
      (fun _ _ ↦ (by norm_num : (-1 : ℝ) < 0))) ?_
  intro z hz i
  exact (hz i (Set.mem_univ i)).le

private lemma mem_posCone_nonposOrthant_sub_of_mem_closure {k : ℕ} {zHat v : Fin k → ℝ}
    (hzHat : zHat ∈ nonposOrthant k)
    (hv : v ∈ closure (posCone (nonposOrthant k - {zHat}))) :
    v ∈ posCone (nonposOrthant k - {zHat}) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, zHat - zHat, Set.sub_mem_sub hzHat (Set.mem_singleton zHat), ?_⟩
    ext i; exact Fin.elim0 i
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hv_le : ∀ i : Fin k, zHat i = 0 → v i ≤ 0 := fun i hi ↦ by
    have hcl := closure_minimal (s := posCone (nonposOrthant k - {zHat}))
      (t := {w : Fin k → ℝ | w i ≤ 0})
      (fun w hw ↦ by
        simp only [mem_posCone_iff, Set.sub_singleton, Set.mem_image] at hw
        rcases hw with ⟨t, ht, _, ⟨q, hq, rfl⟩, rfl⟩
        change t * (q i - zHat i) ≤ 0
        have hqi := hq i
        rw [hi, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos ht.le hqi)
      (isClosed_Iic.preimage (continuous_apply i)) hv
    exact hcl
  let B : ℝ := 1 + ∑ i : Fin k, |v i|
  have hB_pos : 0 < B := by positivity
  have hB_ge : ∀ i : Fin k, |v i| < B := fun i ↦ by
    have hle : |v i| ≤ ∑ j : Fin k, |v j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)
    dsimp [B]; linarith
  let t : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin k ↦
    if zHat i = 0 then 1 else (-zHat i) / (2 * B)
  have ht_pos : 0 < t := by
    rw [Finset.lt_inf'_iff]; intro i _
    split_ifs with hi
    · exact zero_lt_one
    · have hlt : zHat i < 0 := lt_of_le_of_ne (hzHat i) hi
      exact div_pos (neg_pos.mpr hlt) (by positivity)
  have ht_le : ∀ i : Fin k, t ≤ if zHat i = 0 then 1 else (-zHat i) / (2 * B) :=
    fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨1 / t, one_div_pos.mpr ht_pos, (zHat + t • v) - zHat,
    Set.sub_mem_sub (fun i ↦ ?_) (Set.mem_singleton zHat), ?_⟩
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : zHat i = 0
    · rw [hi, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hv_le i hi)
    · have hti := ht_le i
      simp only [hi, ↓reduceIte] at hti
      have hlt : zHat i < 0 := lt_of_le_of_ne (hzHat i) hi
      have hv_bound : v i ≤ B := (le_abs_self (v i)).trans (hB_ge i).le
      have hratio_nonneg : 0 ≤ (-zHat i) / (2 * B) :=
        div_nonneg (neg_nonneg.mpr hlt.le) (by positivity)
      have hhalf : ((-zHat i) / (2 * B)) * B = -zHat i / 2 := by
        field_simp [hB_pos.ne']
      nlinarith
  · rw [add_sub_cancel_left, one_div, inv_smul_smul₀ ht_pos.ne']

private lemma supportFun_secondOrderInteriorSet_nonposOrthant_eq_zero {k : ℕ}
    {zHat v : Fin k → ℝ} (hzHat : zHat ∈ nonposOrthant k)
    (hv : v ∈ closure (posCone (nonposOrthant k - {zHat})))
    {zStar : StrongDual ℝ (Fin k → ℝ)} (hzStar : zStar ∈ dualNormalCone (nonposOrthant k) zHat)
    (hzStar_v : zStar v = 0) :
    supportFun (evalPairing (Fin k → ℝ)) (secondOrderInteriorSet (nonposOrthant k) zHat v)
      zStar = 0 := by
  refine le_antisymm (supportFun_secondOrderInteriorSet_nonpos hzStar hzStar_v) ?_
  have hv_cone := mem_posCone_nonposOrthant_sub_of_mem_closure hzHat hv
  obtain ⟨hEq, _⟩ := secondOrderInteriorSet_eq_posCone_of_mem_posCone
    (convex_nonposOrthant k) (nonempty_interior_nonposOrthant k) hzHat hv_cone
  obtain ⟨q₀, hq₀⟩ := nonempty_interior_nonposOrthant k
  have hq₀_neg : ∀ i : Fin k, q₀ i < 0 := fun i ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq₀)
    have hmem_ball : q₀ + Pi.single i (r / 2) ∈ Metric.ball q₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hle := hball hmem_ball i
    simp only [Pi.add_apply, Pi.single_eq_same] at hle
    linarith
  have hθ_mem : ∀ θ > (0 : ℝ),
      θ • (q₀ - zHat) ∈ secondOrderInteriorSet (nonposOrthant k) zHat v := fun θ hθ ↦ by
    rw [hEq]
    simp only [mem_posCone_iff, Set.sub_singleton, Set.mem_image] at hv_cone
    rcases hv_cone with ⟨s, hs, _, ⟨q₁, hq₁, rfl⟩, hv_eq⟩
    let a : ℝ := θ
    let b : ℝ := (θ + s) * s
    let c : ℝ := a + b
    have ha_pos : 0 < a := hθ
    have hb_pos : 0 < b := mul_pos (add_pos hθ hs) hs
    have hc_pos : 0 < c := add_pos ha_pos hb_pos
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hts_pos : 0 < θ + s := add_pos hθ hs
    have hts_ne : (θ + s) ≠ 0 := hts_pos.ne'
    let q_comb : Fin k → ℝ := (a / c) • q₀ + (b / c) • q₁
    have hq_int : q_comb ∈ interior (nonposOrthant k) := by
      have hsub : Set.pi Set.univ (fun _ : Fin k ↦ Set.Iio (0 : ℝ)) ⊆ nonposOrthant k :=
        fun z hz i ↦ (hz i (Set.mem_univ i)).le
      have hopen : IsOpen (Set.pi Set.univ (fun _ : Fin k ↦ Set.Iio (0 : ℝ))) :=
        isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio
      refine interior_maximal hsub hopen fun i _ ↦ ?_
      change ((a / c) • q₀ + (b / c) • q₁) i < 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (a / c) * q₀ i < 0 := mul_neg_of_pos_of_neg (div_pos ha_pos hc_pos) (hq₀_neg i)
      have h2 : (b / c) * q₁ i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hb_pos.le hc_pos.le) (hq₁ i)
      linarith
    have hw_mem : (c / (θ + s)) • (q_comb - zHat) ∈
        posCone (interior (nonposOrthant k) - {zHat}) := by
      rw [mem_posCone_iff]
      refine ⟨c / (θ + s), div_pos hc_pos hts_pos, q_comb - zHat,
        Set.sub_mem_sub (s := interior (nonposOrthant k)) (t := {zHat}) hq_int
          (Set.mem_singleton zHat), rfl⟩
    refine ⟨θ + s, hts_pos, (c / (θ + s)) • (q_comb - zHat) - v,
      Set.sub_mem_sub (s := posCone (interior (nonposOrthant k) - {zHat})) (t := {v}) hw_mem
        (Set.mem_singleton v), ?_⟩
    ext i
    have hvi : v i = s * (q₁ i - zHat i) := by
      simpa [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using congrFun hv_eq i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, q_comb]
    rw [hvi]
    dsimp [a, b, c]
    field_simp [hc_ne, hts_ne]
    ring
  have hle_zero : ∀ ε > (0 : ℝ),
      ((-ε : ℝ) : EReal) ≤
        supportFun (evalPairing (Fin k → ℝ)) (secondOrderInteriorSet (nonposOrthant k) zHat v)
          zStar := fun ε hε ↦ by
    let c : ℝ := |zStar (q₀ - zHat)| + 1
    let θ : ℝ := ε / c
    have hθ : 0 < θ := div_pos hε (by positivity)
    have hsup := le_supportFun (evalPairing (Fin k → ℝ)) (hθ_mem θ hθ) zStar
    rw [evalPairing_apply, map_smul, smul_eq_mul] at hsup
    have hbound : -ε ≤ θ * zStar (q₀ - zHat) := by
      have habs : -(θ * |zStar (q₀ - zHat)|) ≤ θ * zStar (q₀ - zHat) := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hθ.le
      have hθc : θ * |zStar (q₀ - zHat)| ≤ ε := by
        dsimp [θ, c]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg (zStar (q₀ - zHat))]
      linarith
    exact (EReal.coe_le_coe_iff.2 hbound).trans hsup
  by_contra hlt
  push Not at hlt
  have hne_top : supportFun (evalPairing (Fin k → ℝ))
      (secondOrderInteriorSet (nonposOrthant k) zHat v) zStar ≠ ⊤ := fun ht ↦ by
    rw [ht] at hlt; exact not_lt_of_ge le_top hlt
  have hne_bot : supportFun (evalPairing (Fin k → ℝ))
      (secondOrderInteriorSet (nonposOrthant k) zHat v) zStar ≠ ⊥ := fun hb ↦ by
    have h1 := hle_zero 1 zero_lt_one
    rw [hb] at h1; exact EReal.coe_ne_bot (-1 : ℝ) (le_bot_iff.1 h1)
  set r : ℝ := (supportFun (evalPairing (Fin k → ℝ))
    (secondOrderInteriorSet (nonposOrthant k) zHat v) zStar).toReal
  have hr_coe : (r : EReal) = supportFun (evalPairing (Fin k → ℝ))
      (secondOrderInteriorSet (nonposOrthant k) zHat v) zStar := EReal.coe_toReal hne_top hne_bot
  have hr_neg : r < 0 := EReal.coe_lt_coe_iff.1 (hr_coe.symm ▸ hlt)
  have h2 := hle_zero (-r / 2) (by linarith)
  rw [← hr_coe, EReal.coe_le_coe_iff] at h2
  linarith

private lemma fderiv_pi_apply_of_c11 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ} {D : Set X} (hD : IsOpen D) {φ : Fin q → X → ℝ}
    (hφ : ∀ i, IsGateauxC11On D (φ i)) {x : X} (hx : x ∈ D) (v : X) (i : Fin q) :
    fderiv ℝ (fun z l ↦ φ l z) x v i = gateauxDeriv ℝ (φ i) x v := by
  have hd := hasFDerivAt_pi.mpr fun l ↦ ((hφ l).hasStrictFDerivAt hD hx).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.pi_apply]

/-- **Corollary 3.6** (`main.tex`, lines 786–821): second-order Karush–Kuhn–Tucker necessary
optimality conditions for a weak Pareto efficient solution `xHat` of `(P)` with `C^{1,1}` equality
constraints `H = (h₁, ..., h_p)` and `C^{1,1}` inequality constraints `G = (g₁, ..., g_k) ≤ 0`. -/
theorem corollary_3_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hBX : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {D : Set X} (hD : IsOpen D) {m p k : ℕ}
    {f : Fin m → X → ℝ} (hf : ∀ j : Fin m, IsGateauxC11On D (f j))
    {h : Fin p → X → ℝ} (hh : ∀ l : Fin p, IsGateauxC11On D (h l))
    {g : Fin k → X → ℝ} (hg : ∀ i : Fin k, IsGateauxC11On D (g i))
    {xHat d : X}
    (hEff : Multiobjective.IsWeaklyEfficient
      (constrainedFeasibleSet D (fun x i ↦ g i x) (nonposOrthant k) (fun x l ↦ h l x))
      (fun x j ↦ f j x) xHat)
    (hd : d ∈ criticalDirections f (fun x l ↦ h l x) (fun x i ↦ g i x) (nonposOrthant k) xHat) :
    ∃ (μ : Fin m → ℝ) (lam : Fin k → ℝ) (beta : Fin p → ℝ)
      (L : Fin m → StrongDual ℝ X) (M : Fin k → StrongDual ℝ X) (K : Fin p → StrongDual ℝ X),
      (∀ j, 0 ≤ μ j) ∧
      (∀ i, 0 ≤ lam i) ∧
      (μ ≠ 0 ∨ lam ≠ 0 ∨ beta ≠ 0) ∧
      (∀ j, L j ∈ clarkeSecondOrderSubdiff (f j) xHat d) ∧
      (∀ i, M i ∈ clarkeSecondOrderSubdiff (g i) xHat d) ∧
      (∀ l, K l ∈ clarkeSecondOrderSubdiff (h l) xHat d) ∧
      (∀ i, lam i * g i xHat = 0) ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        (∑ i : Fin k, lam i • gateauxDeriv ℝ (g i) xHat) +
        (∑ l : Fin p, beta l • gateauxDeriv ℝ (h l) xHat) = 0 ∧
      0 ≤ (∑ j : Fin m, μ j * L j d) + (∑ i : Fin k, lam i * M i d) +
        (∑ l : Fin p, beta l * K l d) := by
  have hx_feas := hEff.mem
  have hxD : xHat ∈ D := (mem_constrainedFeasibleSet_iff.mp hx_feas).1
  have hxQ : (fun i ↦ g i xHat) ∈ nonposOrthant k := (mem_constrainedFeasibleSet_iff.mp hx_feas).2.1
  let H : X → Fin p → ℝ := fun x l ↦ h l x
  let G : X → Fin k → ℝ := fun x i ↦ g i x
  have hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat := by
    have hs := hasStrictFDerivAt_pi.mpr fun l ↦ ((hh l).hasStrictFDerivAt hD hxD)
    rwa [hs.hasFDerivAt.fderiv]
  have hG_strict : HasStrictFDerivAt G (fderiv ℝ G xHat) xHat := by
    have hs := hasStrictFDerivAt_pi.mpr fun i ↦ ((hg i).hasStrictFDerivAt hD hxD)
    rwa [hs.hasFDerivAt.fderiv]
  have hH_range : IsClosed (Set.range (fderiv ℝ H xHat)) :=
    (fderiv ℝ H xHat).range.isClosed_of_finiteDimensional
  let hg_all : Fin (p + k) → X → ℝ := Fin.append h g
  have hhg_all : ∀ s : Fin (p + k), IsGateauxC11On D (hg_all s) :=
    Fin.addCases (motive := fun s ↦ IsGateauxC11On D (hg_all s))
      (fun l ↦ by simpa [hg_all] using hh l)
      (fun i ↦ by simpa [hg_all] using hg i)
  obtain ⟨y_all, hy_all⟩ :=
    nonempty_secondOrderWeakDirDeriv_pi_of_isGateauxC11On hBX hD hhg_all hxD d
  have hy_pi := secondOrderWeakDirDeriv_pi_subset hD hhg_all hxD d hy_all
  have hK_ex : ∀ l : Fin p, ∃ Kl ∈ clarkeSecondOrderSubdiff (h l) xHat d,
      Kl d = y_all (Fin.castAdd k l) := fun l ↦ by
    have hmem_l : y_all (Fin.castAdd k l) ∈ secondOrderWeakDirDeriv (h l) xHat d := by
      simpa [hg_all, Fin.append_left] using hy_pi (Fin.castAdd k l) (Set.mem_univ _)
    exact secondOrderWeakDirDeriv_subset_image_clarkeSecondOrderSubdiff hBX hD (hh l) hxD d hmem_l
  have hM_ex : ∀ i : Fin k, ∃ Mi ∈ clarkeSecondOrderSubdiff (g i) xHat d,
      Mi d = y_all (Fin.natAdd p i) := fun i ↦ by
    have hmem_i : y_all (Fin.natAdd p i) ∈ secondOrderWeakDirDeriv (g i) xHat d := by
      simpa [hg_all, Fin.append_right] using hy_pi (Fin.natAdd p i) (Set.mem_univ _)
    exact secondOrderWeakDirDeriv_subset_image_clarkeSecondOrderSubdiff hBX hD (hg i) hxD d hmem_i
  choose K hK_mem hK_val using hK_ex
  choose M hM_mem hM_val using hM_ex
  let k₀ : Fin p → ℝ := fun l ↦ K l d
  let m₀ : Fin k → ℝ := fun i ↦ M i d
  have hkm₀ : (k₀, m₀) ∈
      secondOrderWeakDirDeriv (fun q : X × (Fin k → ℝ) ↦ (H q.1, G q.1 - q.2)) (xHat, G xHat)
        (d, fderiv ℝ G xHat d) := by
    obtain ⟨ε, hε_pos, hε0, htend_all⟩ := mem_secondOrderWeakDirDeriv_iff_exists_seq.mp hy_all
    refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr ⟨ε, hε_pos, hε0, ?_⟩
    have hfderiv_pair : fderiv ℝ (fun q : X × (Fin k → ℝ) ↦ (H q.1, G q.1 - q.2)) (xHat, G xHat)
        (d, fderiv ℝ G xHat d) = (fderiv ℝ H xHat d, 0) := by
      have hs : HasStrictFDerivAt (fun q : X × (Fin k → ℝ) ↦ (H q.1, G q.1 - q.2))
          (((fderiv ℝ H xHat).comp (ContinuousLinearMap.fst ℝ X (Fin k → ℝ))).prod
            (((fderiv ℝ G xHat).comp (ContinuousLinearMap.fst ℝ X (Fin k → ℝ))) -
              ContinuousLinearMap.snd ℝ X (Fin k → ℝ))) (xHat, G xHat) :=
        (hH_strict.comp (xHat, G xHat)
          (ContinuousLinearMap.fst ℝ X (Fin k → ℝ)).hasStrictFDerivAt).prodMk
          ((hG_strict.comp (xHat, G xHat)
            (ContinuousLinearMap.fst ℝ X (Fin k → ℝ)).hasStrictFDerivAt).sub
            (ContinuousLinearMap.snd ℝ X (Fin k → ℝ)).hasStrictFDerivAt)
      rw [hs.hasFDerivAt.fderiv]; ext <;> simp
    refine Filter.Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun l ↦ ?_)
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    · have hl := (tendsto_pi_nhds.mp htend_all) (Fin.castAdd k l)
      dsimp [k₀]
      rw [hK_val l]
      refine hl.congr fun n ↦ ?_
      rw [hfderiv_pair]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        fderiv_pi_apply_of_c11 hD hhg_all hxD d (Fin.castAdd k l)]
      simp only [hg_all, Fin.append_left, H, fderiv_pi_apply_of_c11 hD hh hxD d l]
    · have hi := (tendsto_pi_nhds.mp htend_all) (Fin.natAdd p i)
      dsimp [m₀]
      rw [hM_val i]
      refine hi.congr fun n ↦ ?_
      rw [hfderiv_pair]
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
        fderiv_pi_apply_of_c11 hD hhg_all hxD d (Fin.natAdd p i)]
      simp only [hg_all, Fin.append_right, G, fderiv_pi_apply_of_c11 hD hg hxD d i]
      ring
  obtain ⟨μ, yStar, zStar, hμ, hne, hzStar_cone, hzStar_Gd, hfo, hsec⟩ :=
    main_result_1_singleton hBX hD (convex_nonposOrthant k) (nonempty_interior_nonposOrthant k)
      hf hEff hH_strict hG_strict hH_range hd hkm₀
  let lam : Fin k → ℝ := fun i ↦ zStar (Pi.single i 1)
  let beta : Fin p → ℝ := fun l ↦ yStar (Pi.single l 1)
  have hzStar_expand : ∀ v : Fin k → ℝ, zStar v = ∑ i : Fin k, v i * lam i := fun v ↦ by
    have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hyStar_expand : ∀ w : Fin p → ℝ, yStar w = ∑ l : Fin p, w l * beta l := fun w ↦ by
    have hw : w = ∑ l : Fin p, w l • Pi.single l (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hlam_nonneg : ∀ i : Fin k, 0 ≤ lam i := fun i ↦ by
    let y : Fin k → ℝ := Function.update (G xHat) i (g i xHat - 1)
    have hyQ : y ∈ nonposOrthant k := fun j ↦ by
      dsimp [y]; by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; linarith [hxQ j]
      · simp only [Function.update_of_ne hji]; exact hxQ j
    have hle := (mem_dualNormalCone_iff.1 hzStar_cone).2 y hyQ
    have hdiff : y - G xHat = -Pi.single i (1 : ℝ) := by
      ext j; dsimp [y, G]; by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hdiff, map_neg, neg_nonpos] at hle
    exact hle
  have hcomp : ∀ i : Fin k, lam i * g i xHat = 0 := by
    have h0 := (mem_dualNormalCone_iff.1 hzStar_cone).2 0 (fun _ ↦ le_rfl)
    rw [zero_sub, map_neg, neg_nonpos, hzStar_expand] at h0
    have hsum0 : ∑ i : Fin k, g i xHat * lam i = 0 :=
      le_antisymm (Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonpos_of_nonneg (hxQ i) (hlam_nonneg i)) h0
    intro i
    have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hxQ j) (hlam_nonneg j)).mp hsum0 i (Finset.mem_univ i)
    linarith
  have hL_ex : ∀ j : Fin m, ∃ Lj ∈ clarkeSecondOrderSubdiff (f j) xHat d,
      Lj d = sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (f j) xHat d) := fun j ↦ by
    obtain ⟨Lj, hLj_mem, _, hLj_eq⟩ :=
      exists_mem_clarkeSecondOrderSubdiff_isGreatest hD (hf j) hxD d d
    exact ⟨Lj, hLj_mem, hLj_eq⟩
  choose L hL_mem hL_val using hL_ex
  have hsup_Q0 : supportFun (evalPairing (Fin k → ℝ))
      (secondOrderInteriorSet (nonposOrthant k) (G xHat) (fderiv ℝ G xHat d)) zStar = 0 :=
    supportFun_secondOrderInteriorSet_nonposOrthant_eq_zero hxQ
      (mem_criticalDirections_iff.mp hd).2.2 hzStar_cone hzStar_Gd
  refine ⟨μ, lam, beta, L, M, K, hμ, hlam_nonneg, ?_, hL_mem, hM_mem, hK_mem, hcomp, ?_, ?_⟩
  · rcases hne with hμ_ne | hy_ne | hz_ne
    · exact Or.inl hμ_ne
    · refine Or.inr (Or.inr fun hb0 ↦ hy_ne ?_)
      ext w; rw [hyStar_expand, hb0]; simp
    · refine Or.inr (Or.inl fun hl0 ↦ hz_ne ?_)
      ext v; rw [hzStar_expand, hl0]; simp
  · ext u
    have h0 := congrArg (fun φ : StrongDual ℝ X ↦ φ u) hfo
    rw [add_apply, add_apply, adjointCLM_apply_apply, adjointCLM_apply_apply,
      hyStar_expand, hzStar_expand, zero_apply] at h0
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply,
      fderiv_pi_apply_of_c11 hD hh hxD u, fderiv_pi_apply_of_c11 hD hg hxD u, mul_comm] at h0 ⊢
    linarith
  · rw [supportFun_evalPairing_singleton, supportFun_evalPairing_singleton, hsup_Q0,
      neg_apply, neg_apply, hyStar_expand, hzStar_expand,
      mul_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsec
    have hsum_L :
        (∑ j : Fin m, μ j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (f j) xHat d)) =
        ∑ j : Fin m, μ j * L j d :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← hL_val j]
    rw [hsum_L] at hsec
    dsimp [k₀, m₀] at hsec
    have hsum_K : ∑ l : Fin p, K l d * beta l = ∑ l : Fin p, beta l * K l d :=
      Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hsum_M : ∑ i : Fin k, M i d * lam i = ∑ i : Fin k, lam i * M i d :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith

end Corollary31

/-! ### Part 2: Non-Vacuity Benchmark on a Concrete Multiobjective Problem -/

section NonVacuityBenchmark

/-- Joint non-vacuity check for `main_result_1` on `X = EuclideanSpace ℝ (Fin 2)` with `m = 2`
objectives `f₀(x) = x 0`, `f₁(x) = x 1`, equality constraint `H(x) = x 0 + x 1 = 0`, and
inequality constraint `G(x) = (x 0) ^ 2 + (x 1) ^ 2 - 1 ≤ 0` at `xHat = 0` along the critical
direction `d = 0`: every hypothesis of `main_result_1` holds jointly. -/
theorem main_result_1_nonvacuous_benchmark :
    let X := EuclideanSpace ℝ (Fin 2)
    let f : Fin 2 → X → ℝ := fun j x ↦ x j
    let H : X → ℝ := fun x ↦ x 0 + x 1
    let G : X → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1
    let Q : Set ℝ := Set.Iic 0
    let xHat : X := 0
    let d : X := 0
    IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1) ∧
      Convex ℝ Q ∧
      (interior Q).Nonempty ∧
      (∀ j : Fin 2, IsGateauxC11On Set.univ (f j)) ∧
      Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet Set.univ G Q H)
        (fun x j ↦ f j x) xHat ∧
      HasStrictFDerivAt H (fderiv ℝ H xHat) xHat ∧
      HasStrictFDerivAt G (fderiv ℝ G xHat) xHat ∧
      Function.Surjective (fderiv ℝ H xHat) ∧
      d ∈ criticalDirections f H G Q xHat ∧
      (({(0 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆
        secondOrderWeakDirDeriv (fun p : X × ℝ ↦ (H p.1, G p.1 - p.2)) (xHat, G xHat)
          (d, fderiv ℝ G xHat d)) := by
  dsimp only
  set X := EuclideanSpace ℝ (Fin 2)
  set f : Fin 2 → X → ℝ := fun j x ↦ x j
  set H : X → ℝ := fun x ↦ x 0 + x 1
  set G : X → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1
  set Q : Set ℝ := Set.Iic 0
  set xHat : X := 0
  set d : X := 0
  have hf_strict : ∀ j : Fin 2, HasStrictFDerivAt (f j) (EuclideanSpace.proj (𝕜 := ℝ) j) xHat :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasStrictFDerivAt
  have hf_c11 : ∀ j : Fin 2, IsGateauxC11On Set.univ (f j) := fun j ↦ by
    refine ⟨fun x _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.gateauxDifferentiableAt,
      fun x _ ↦ ⟨0, Set.univ, univ_mem, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_⟩⟩
    have ha : gateauxDeriv ℝ (f j) a = EuclideanSpace.proj (𝕜 := ℝ) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasGateauxDerivAt.gateauxDeriv
    have hb : gateauxDeriv ℝ (f j) b = EuclideanSpace.proj (𝕜 := ℝ) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasGateauxDerivAt.gateauxDeriv
    simp [ha, hb]
  let H' : StrongDual ℝ X :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hH_all : ∀ x : X, HasStrictFDerivAt H H' x := fun x ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasStrictFDerivAt.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasStrictFDerivAt
  have hH_fderiv : fderiv ℝ H xHat = H' := (hH_all xHat).hasFDerivAt.fderiv
  have hG_strict : HasStrictFDerivAt G (0 : StrongDual ℝ X) xHat := by
    have h0 : HasStrictFDerivAt (fun x : X ↦ (x 0) ^ 2) (0 : StrongDual ℝ X) xHat := by
      have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasStrictFDerivAt
        (x := xHat)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasStrictFDerivAt (x := xHat))
      convert hmul using 1
      · ext x; simp [sq]
      · ext v; simp [xHat]
    have h1 : HasStrictFDerivAt (fun x : X ↦ (x 1) ^ 2) (0 : StrongDual ℝ X) xHat := by
      have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasStrictFDerivAt
        (x := xHat)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasStrictFDerivAt (x := xHat))
      convert hmul using 1
      · ext x; simp [sq]
      · ext v; simp [xHat]
    simpa [G] using (h0.add h1).sub_const (1 : ℝ)
  have hG_fderiv : fderiv ℝ G xHat = 0 := hG_strict.hasFDerivAt.fderiv
  have hBX : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1) := by
    intro u hu
    obtain ⟨L, hL_mem, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : StrongDual ℝ X) 1).isSeqCompact hu
    refine ⟨StrongDual.toWeakDual L, hL_mem, φ, hφ_mono, ?_⟩
    exact (NormedSpace.Dual.toWeakDual_continuous.continuousAt.tendsto).comp hφ_tend
  refine ⟨hBX, convex_Iic 0, ⟨-1, by simp [Q]⟩, hf_c11, ?_, hH_fderiv.symm ▸ hH_all xHat,
    hG_fderiv.symm ▸ hG_strict, ?_, ?_, ?_⟩
  · rw [Multiobjective.isWeaklyEfficient_iff]
    refine ⟨⟨Set.mem_univ _, by simp [G, Q, xHat], by simp [H, xHat]⟩, fun x hx hdom ↦ ?_⟩
    have h0 : x 0 < 0 := by simpa [f, xHat] using hdom 0
    have h1 : x 1 < 0 := by simpa [f, xHat] using hdom 1
    have hH0 : x 0 + x 1 = 0 := hx.2.2
    linarith
  · rw [hH_fderiv]; intro r
    refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then r else 0), ?_⟩
    simp [H']
  · rw [mem_criticalDirections_iff]
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · have hgd : gateauxDeriv ℝ (f j) xHat = EuclideanSpace.proj (𝕜 := ℝ) j :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasGateauxDerivAt.gateauxDeriv
      rw [hgd]
      simp [xHat]
    · exact map_zero _
    · rw [hG_fderiv, zero_apply]
      refine subset_closure (subset_posCone _ ?_)
      refine ⟨G xHat, by simp [G, Q, xHat], G xHat, Set.mem_singleton _, sub_self _⟩
  · rintro ⟨y, z⟩ ⟨rfl, rfl⟩
    refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr
      ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    have hpair_fderiv : fderiv ℝ (fun p : X × ℝ ↦ (H p.1, G p.1 - p.2)) (xHat, G xHat)
        (d, fderiv ℝ G xHat d) = (0, 0) := by
      have hs : HasStrictFDerivAt (fun p : X × ℝ ↦ (H p.1, G p.1 - p.2))
          ((H'.comp (ContinuousLinearMap.fst ℝ X ℝ)).prod
            (((0 : StrongDual ℝ X).comp (ContinuousLinearMap.fst ℝ X ℝ)) -
              ContinuousLinearMap.snd ℝ X ℝ)) (xHat, G xHat) :=
        ((hH_all xHat).comp (xHat, G xHat)
          (ContinuousLinearMap.fst ℝ X ℝ).hasStrictFDerivAt).prodMk
          ((hG_strict.comp (xHat, G xHat)
            (ContinuousLinearMap.fst ℝ X ℝ).hasStrictFDerivAt).sub
            (ContinuousLinearMap.snd ℝ X ℝ).hasStrictFDerivAt)
      rw [hs.hasFDerivAt.fderiv]; ext <;> simp [H', d]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [hpair_fderiv]
    ext <;> simp [G, xHat]

end NonVacuityBenchmark

end Papers.arxiv_1909_09795
