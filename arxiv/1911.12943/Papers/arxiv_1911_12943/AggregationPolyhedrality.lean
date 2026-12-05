module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoran Zhu, "The k-aggregation Closure for Covering Sets", arXiv:1911.12943v4,
https://arxiv.org/abs/1911.12943. Original paper copyright (c) 2019 the author, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1911_12943.AggregationDefs
public import Papers.arxiv_1911_12943.FinitelyIrredundant

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Tactic.Positivity

/-!
# Polyhedrality of the $k$-Aggregation Closure for Covering Sets

This module completes the formalization of the polyhedrality of the $k$-aggregation closure
$\mathcal{A}_k(Q)$ of covering sets and covering polyhedra in $\mathbb{R}^n_+$, together with the
counterexample and repair for the extreme-ray membership proposition on non-polyhedral covering
sets, the finiteness of extreme rays of $\mathrm{cone}(\Omega_Q)$ and $\Omega_Q$, the
unconditional polyhedrality theorem, and intended-domain joint non-vacuity witnesses:

1. **Counterexample to the unguarded extreme-ray membership proposition**: on the non-polyhedral
   hyperbola covering set $Q = \{x \in \mathbb{R}^2_+ \mid 1 \le x_0 x_1\}$, the extreme ray
   generator $(-e^0, -1)$ of $\mathrm{cl}\,\mathrm{cone}(\Omega_Q)$ is not a positive multiple of
   any element of $\Omega_Q$ (`erratum_prop3_counterexample`).
2. **Full-support and polyhedral extreme-ray membership**: for any nonempty covering set $Q$,
   every extreme ray generator $(\alpha, \beta)$ of $\mathrm{cl}\,\mathrm{cone}(\Omega_Q)$ with
   full support $\forall j,\, \alpha_j \ne 0$ is a positive multiple of an element of $\Omega_Q$
   (`extremeRayGen_mem_omegaAgg_of_full_support`); for any nonempty covering polyhedron $Q$, this
   holds unconditionally by strong induction on dimension using coordinate-permutation equivariance
   and the repaired projection lemma (`extremeRayGen_mem_omegaAgg_of_isCoveringPolyhedron`).
3. **Finiteness of extreme rays of $\mathrm{cone}(\Omega_Q)$ and $\Omega_Q$**: for any nonempty
   covering set $Q$, $\mathrm{cone}(\Omega_Q)$ has finitely many extreme rays directly via finite
   Farkas without Proposition 3 (`finite_coneExtremeRays_hull_omegaAgg`), and hence
   $\{p \in \Omega_Q \mid \mathrm{IsExtremeRayGen}(\mathrm{cl}\,\mathrm{cone}(\Omega_Q), p)\}$
   is finite (`finite_extremeRayGen_mem_omegaAgg`).
4. **Polyhedrality of the $k$-aggregation closure**: for any nonempty covering set $Q$ and any
   $k \in \mathbb{N}$, $\mathcal{A}_k(Q)$ is a covering polyhedron
   (`isCoveringPolyhedron_kAggClosure`) and hence a convex polyhedron
   (`isConvexPolyhedron_kAggClosure`), with an independent extreme-ray derivation for covering
   polyhedra (`isConvexPolyhedron_kAggClosure_of_isCoveringPolyhedron_via_extremeRays`).
5. **Intended-domain joint non-vacuity witnesses**: a genuinely fractional planar covering
   polyhedron `fractionalCoveringWitness` jointly instantiating all main theorems, alongside the
   non-polyhedral covering set `hyperbolaCoveringSet`
   (`not_isConvexPolyhedron_hyperbolaCoveringSet`, `hyperbolaCoveringSet_nonpolyhedral_witness`).

## Main declarations

- `Papers.arxiv_1911_12943.erratum_prop3_counterexample`: Prop. 3 counterexample on
  `hyperbolaCoveringSet`.
- `Papers.arxiv_1911_12943.extremeRayGen_mem_omegaAgg_of_full_support`: unconditional
  full-support case of extreme-ray membership in `ℝ₊ • omegaAgg k Q`.
- `Papers.arxiv_1911_12943.extremeRayGen_mem_omegaAgg_of_isCoveringPolyhedron`: repaired
  extreme-ray membership in `ℝ₊ • omegaAgg k Q` for nonempty covering polyhedra.
- `Papers.arxiv_1911_12943.finite_coneExtremeRays_hull_omegaAgg` and
  `Papers.arxiv_1911_12943.finite_extremeRayGen_mem_omegaAgg`: finiteness of extreme rays of
  `PointedCone.hull ℝ (omegaAgg k Q)` and extreme ray generators belonging to `omegaAgg k Q`.
- `Papers.arxiv_1911_12943.isCoveringPolyhedron_kAggClosure`,
  `Papers.arxiv_1911_12943.isConvexPolyhedron_kAggClosure`, and
  `Papers.arxiv_1911_12943.isConvexPolyhedron_kAggClosure_of_isCoveringPolyhedron_via_extremeRays`:
  polyhedrality of the $k$-aggregation closure of any nonempty covering set, and its extreme-ray
  proof for covering polyhedra.
- `Papers.arxiv_1911_12943.fractionalCoveringWitness`,
  `Papers.arxiv_1911_12943.fractionalCoveringWitness_joint_theorems`,
  `Papers.arxiv_1911_12943.not_isConvexPolyhedron_hyperbolaCoveringSet`,
  `Papers.arxiv_1911_12943.hyperbolaCoveringSet_nonpolyhedral_witness`: intended-domain witnesses.

## Source correspondence

Read against `elsarticle_closure.tex` (`arXiv:1911.12943v4`):
- Prop. 3 (`\label{prop: first_step}`, lines 712–715, 768–800):
  `erratum_prop3_counterexample` (refuting the unguarded non-polyhedral claim on
  `Q = {x | 1 ≤ x_0 x_1}`, where `(-e^0, -1)` generates an extreme ray of `cl cone(Ω_Q)`
  outside `ℝ₊ • Ω_Q`), `extremeRayGen_mem_omegaAgg_of_full_support`,
  `extremeRayGen_mem_omegaAgg_of_isCoveringPolyhedron`.
- Prop. 4 (`\label{prop: second_step}`, lines 717–720, 820–848):
  `finite_coneExtremeRays_hull_omegaAgg`, `finite_extremeRayGen_mem_omegaAgg`.
- Thm. 2 (`\label{theo: aggregation_sign_pattern}`, lines 317–320, 728–730):
  `isCoveringPolyhedron_kAggClosure`, `isConvexPolyhedron_kAggClosure`,
  `isConvexPolyhedron_kAggClosure_of_isCoveringPolyhedron_via_extremeRays`.
-/

public section

open Set Filter Topology
open scoped Matrix Pointwise

namespace Papers.arxiv_1911_12943

/-! ### Section 1: Erratum counterexample on the hyperbola covering set -/

section ErratumCounterexample

/-- On `hyperbolaCoveringSet`, for every `k ≥ 1`, `(-Pi.single 0 1, -1)` is an extreme ray
generator of `closedConicHull (omegaAgg k hyperbolaCoveringSet)` that is not a positive scalar
multiple of any element of `omegaAgg k hyperbolaCoveringSet`. -/
theorem erratum_prop3_counterexample {k : ℕ} (hk : 1 ≤ k) :
    IsExtremeRayGen (closedConicHull (omegaAgg k hyperbolaCoveringSet))
      (-Pi.single (0 : Fin 2) (1 : ℝ), (-1 : ℝ)) ∧
    ¬ ∃ ω ∈ omegaAgg k hyperbolaCoveringSet, ∃ c : ℝ, 0 < c ∧
      (-Pi.single (0 : Fin 2) (1 : ℝ), (-1 : ℝ)) = c • ω := by
  let Ω := omegaAgg k hyperbolaCoveringSet
  have hclo : cuttingPlaneClosure Ω = {x : Fin 2 → ℝ | 1 ≤ x 0 ∧ 1 ≤ x 1} := by
    rw [cuttingPlaneClosure_omegaAgg_eq_kAggClosure k isCoveringSet_hyperbolaCoveringSet
      hyperbolaCoveringSet_nonempty, kAggClosure_hyperbolaCoveringSet hk]
  have h01 : ((0 : Fin 2 → ℝ), (1 : ℝ)) ∈ Ω := zero_one_mem_omegaAgg k hyperbolaCoveringSet
  have hne : (cuttingPlaneClosure Ω).Nonempty := ⟨![1, 1], by rw [hclo]; norm_num⟩
  have hcone_iff (p : (Fin 2 → ℝ) × ℝ) :
      p ∈ closedConicHull Ω ↔ ∀ x : Fin 2 → ℝ, 1 ≤ x 0 → 1 ≤ x 1 → p.1 ⬝ᵥ x ≤ p.2 := by
    rw [← isValidInequality_cuttingPlaneClosure_iff h01 hne p.1 p.2, hclo, isValidInequality_iff]
    simp only [Set.mem_ofPred_eq, and_imp]
  constructor
  · rw [isExtremeRayGen_iff_forall_add]
    refine ⟨(hcone_iff _).mpr fun x hx0 _ ↦ ?_, fun h0 ↦ by
        have h2 := congrArg Prod.snd h0; norm_num at h2,
      fun u hu v hv huv ↦ ?_⟩
    · simp only [neg_dotProduct, single_dotProduct, one_mul, neg_le_neg_iff]; exact hx0
    · have hu_val := (hcone_iff u).mp hu
      have hv_val := (hcone_iff v).mp hv
      have hu11 : u.1 0 + u.1 1 ≤ u.2 := by
        simpa [dotProduct, Fin.sum_univ_two] using hu_val ![1, 1] le_rfl le_rfl
      have hv11 : v.1 0 + v.1 1 ≤ v.2 := by
        simpa [dotProduct, Fin.sum_univ_two] using hv_val ![1, 1] le_rfl le_rfl
      have hu12 : u.1 0 + u.1 1 * 2 ≤ u.2 := by
        simpa [dotProduct, Fin.sum_univ_two] using hu_val ![1, 2] le_rfl (by norm_num)
      have hv12 : v.1 0 + v.1 1 * 2 ≤ v.2 := by
        simpa [dotProduct, Fin.sum_univ_two] using hv_val ![1, 2] le_rfl (by norm_num)
      have hu21 : u.1 0 * 2 + u.1 1 ≤ u.2 := by
        simpa [dotProduct, Fin.sum_univ_two] using hu_val ![2, 1] (by norm_num) le_rfl
      have hv21 : v.1 0 * 2 + v.1 1 ≤ v.2 := by
        simpa [dotProduct, Fin.sum_univ_two] using hv_val ![2, 1] (by norm_num) le_rfl
      have h0sum : u.1 0 + v.1 0 = -1 := by simpa using congrFun (congrArg Prod.fst huv) 0
      have h1sum : u.1 1 + v.1 1 = 0 := by simpa using congrFun (congrArg Prod.fst huv) 1
      have h2sum : u.2 + v.2 = -1 := by simpa using congrArg Prod.snd huv
      have hu1_eq : u.1 1 = 0 := by linarith
      have hv1_eq : v.1 1 = 0 := by linarith
      refine ⟨⟨-u.1 0, neg_nonneg.mpr (by linarith), Prod.ext (funext fun i ↦ ?_) ?_⟩,
        ⟨-v.1 0, neg_nonneg.mpr (by linarith), Prod.ext (funext fun i ↦ ?_) ?_⟩⟩
      · fin_cases i <;> simp [hu1_eq]
      · simp; linarith
      · fin_cases i <;> simp [hv1_eq]
      · simp; linarith
  · rintro ⟨ω, hω, c, hc, hrc⟩
    rcases mem_omegaAgg_iff.mp hω with ⟨j, rfl⟩ | rfl | ⟨C, hC, hω_unit⟩
    · have h2 := congrArg Prod.snd hrc; norm_num at h2
    · have h2 := congrArg Prod.snd hrc; simp only [Prod.smul_snd, smul_eq_mul, mul_one] at h2
      linarith
    · obtain ⟨y, hy_hull, hy_proj⟩ := zero_mem_projFirst_integerHull_of_mem_kAggFamily_hyperbola hC
      have hy0 : y 0 = 0 := by simpa using congrFun hy_proj 0
      have hval : ω.1 ⬝ᵥ y ≤ ω.2 := (mem_unitFacetSet_iff.mp hω_unit).1.1 y hy_hull
      have hmul : (-Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ y ≤ -1 := by
        have h1 : (-Pi.single (0 : Fin 2) (1 : ℝ)) = c • ω.1 := congrArg Prod.fst hrc
        have h2 : (-1 : ℝ) = c * ω.2 := congrArg Prod.snd hrc
        rw [h1, h2, smul_dotProduct, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hval hc.le
      simp only [neg_dotProduct, single_dotProduct, one_mul, hy0, neg_zero] at hmul
      linarith

end ErratumCounterexample

/-! ### Section 2: Geometric helpers for facets, perturbations, and permutations -/

section GeometricHelpers

private lemma dotProduct_eq_zero_imp_eq_smul {n : ℕ} {u α : Fin n → ℝ} (hu : u ≠ 0)
    (hperp : ∀ v : Fin n → ℝ, u ⬝ᵥ v = 0 → α ⬝ᵥ v = 0) : ∃ c : ℝ, α = c • u := by
  classical
  have hu_pos : 0 < u ⬝ᵥ u := by
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (u j))
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  refine ⟨(α ⬝ᵥ u) / (u ⬝ᵥ u), funext fun k ↦ ?_⟩
  let v : Fin n → ℝ := Pi.single k (1 : ℝ) - ((u k) / (u ⬝ᵥ u)) • u
  have huv : u ⬝ᵥ v = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
      div_mul_cancel₀ _ hu_pos.ne', sub_self]
  have hαv := hperp v huv
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, sub_eq_zero] at hαv
  rw [Pi.smul_apply, smul_eq_mul, hαv]; ring

private lemma exists_pos_smul_add_mem_halfspaceFacet {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {b : Fin m → ℝ} {i : Fin m} {p : Fin n → ℝ}
    (hpi : a i ⬝ᵥ p = b i) (hpj : ∀ j ≠ i, a j ⬝ᵥ p < b j)
    {v : Fin n → ℝ} (hav : a i ⬝ᵥ v = 0) :
    ∃ eps : ℝ, 0 < eps ∧ p + eps • v ∈ Optimization.LatticeFree.halfspaceFacet a b i := by
  classical
  let term : Fin m → ℝ := fun k ↦ if k = i then 0 else |a k ⬝ᵥ v| / (b k - a k ⬝ᵥ p)
  have hterm_nn (k : Fin m) : 0 ≤ term k := by
    dsimp only [term]; split_ifs with hk
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (sub_pos.mpr (hpj k hk)).le
  let denom : ℝ := 1 + ∑ j : Fin m, term j
  have hd_pos : 0 < denom := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ ↦ hterm_nn k)
  let eps : ℝ := (2 * denom)⁻¹
  have heps_pos : 0 < eps := inv_pos.mpr (mul_pos two_pos hd_pos)
  refine ⟨eps, heps_pos, Optimization.LatticeFree.mem_halfspaceFacet_iff.mpr ⟨fun j ↦ ?_, ?_⟩⟩
  · by_cases hji : j = i
    · subst hji; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpi, hav, mul_zero, add_zero]
    · have hsingle : term j ≤ denom := by
        have hs := Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ j)
        dsimp only [denom]; linarith
      have hlt_inv : |a j ⬝ᵥ v| / (b j - a j ⬝ᵥ p) < eps⁻¹ := by
        have hterm_j : term j = |a j ⬝ᵥ v| / (b j - a j ⬝ᵥ p) := by simp [term, hji]
        simpa [eps, inv_inv, hterm_j] using (show term j < 2 * denom by linarith)
      rw [div_lt_iff₀ (sub_pos.mpr (hpj j hji))] at hlt_inv
      have hstep : eps * |a j ⬝ᵥ v| < b j - a j ⬝ᵥ p := by
        simpa [mul_inv_cancel_left₀ heps_pos.ne'] using mul_lt_mul_of_pos_left hlt_inv heps_pos
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (le_abs_self (a j ⬝ᵥ v)) heps_pos.le]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpi, hav, mul_zero, add_zero]

private lemma eq_of_sameRayIneq_of_norm_eq_one {n : ℕ} {p q : (Fin n → ℝ) × ℝ}
    (hray : SameRayIneq p q) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : p = q := by
  obtain ⟨c, hc, rfl⟩ := hray
  rw [norm_smul, Real.norm_of_nonneg hc.le, hq, mul_one] at hp
  rw [hp, one_smul]

private def boundAndTrivial (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  (Set.range fun j : Fin n ↦ (-Pi.single j (1 : ℝ), (0 : ℝ))) ∪ {((0 : Fin n → ℝ), (1 : ℝ))}

private lemma finite_boundAndTrivial (n : ℕ) : (boundAndTrivial n).Finite :=
  (Set.finite_range _).union (Set.finite_singleton _)

private lemma nonpos_dotProduct_eq_zero_coord {n : ℕ} {α q : Fin n → ℝ}
    (hα : α ≤ 0) (hq : 0 ≤ q) (hdot : α ⬝ᵥ q = 0) {j : Fin n} (hj : α j ≠ 0) : q j = 0 := by
  classical
  have hle : α j * q j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hα j) (hq j)
  have hge : ∑ c : Fin n, α c * q c ≤ α j * q j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ c ∈ Finset.univ.erase j, α c * q c ≤ 0 :=
      Finset.sum_nonpos fun c _ ↦ mul_nonpos_of_nonpos_of_nonneg (hα c) (hq c)
    linarith
  rw [dotProduct] at hdot
  exact (mul_eq_zero.mp (by linarith : α j * q j = 0)).resolve_left hj

private lemma mem_unitFacetSet_and_snd_zero_imp {n k : ℕ} {Q C : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) (hC : C ∈ kAggFamily k Q)
    {p : (Fin n → ℝ) × ℝ} (hp : p ∈ unitFacetSet C) (hp2 : p.2 = 0) :
    ∃ j : Fin n, p = (-Pi.single j (1 : ℝ), (0 : ℝ)) := by
  classical
  rcases p with ⟨α, β⟩; dsimp only at hp2; subst hp2
  obtain ⟨hCpoly, -, hCne⟩ := isCoveringPolyhedron_of_mem_kAggFamily hQ hne hC
  have hPpoly := isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hCpoly
  have hPcov := hPpoly.isCoveringSet
  have hPne : (integerHull C).Nonempty :=
    (hCpoly.isCoveringSet.integerPoints_nonempty hCne).mono (inter_intPoints_subset_integerHull C)
  obtain ⟨m, a, b, hirr, hPeq⟩ :=
    Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron
      hPpoly.isConvexPolyhedron (hPcov.interior_nonempty hPne)
  obtain ⟨hα_le, -⟩ := unitFacetSet_subset_nonpos hQ hne hC (α, 0) hp
  obtain ⟨hfd, hnorm⟩ := mem_unitFacetSet_iff.mp hp; dsimp only at hfd
  obtain ⟨i, c, hc, hEq⟩ := (isFacetDefining_halfspaceInter_iff hirr).mp (hPeq ▸ hfd)
  have hα_eq : α = c • a i := congrArg Prod.fst hEq
  have hbi0 : b i = 0 :=
    (mul_eq_zero.mp (congrArg Prod.snd hEq : (0 : ℝ) = c * b i).symm).resolve_left hc.ne'
  obtain ⟨q, hqi, hqj⟩ := hirr.2.2 i
  have hqP : q ∈ integerHull C := by
    rw [hPeq, Optimization.LatticeFree.mem_halfspaceInter_iff]
    exact fun j ↦ if hj : j = i then hj ▸ hqi.le else (hqj j hj).le
  have hαq0 : α ⬝ᵥ q = 0 := by rw [hα_eq, smul_dotProduct, smul_eq_mul, hqi, hbi0, mul_zero]
  obtain ⟨j₁, hj₁⟩ : ∃ j : Fin n, α j ≠ 0 := by
    by_contra hall; push Not at hall; exact hfd.2.1 (funext hall)
  have hqj₁ : q j₁ = 0 :=
    nonpos_dotProduct_eq_zero_coord hα_le (hPcov.subset_nonneg hqP) hαq0 hj₁
  have hother_zero : ∀ j : Fin n, j ≠ j₁ → α j = 0 := fun j₂ hj₂ ↦ by
    by_contra hαj₂
    have hαj₂_neg : α j₂ < 0 := lt_of_le_of_ne (hα_le j₂) hαj₂
    let v : Fin n → ℝ := α j₂ • Pi.single j₁ (1 : ℝ) - α j₁ • Pi.single j₂ (1 : ℝ)
    have hαv : α ⬝ᵥ v = 0 := by
      simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]; ring
    have hav : a i ⬝ᵥ v = 0 := by
      rw [hα_eq, smul_dotProduct, smul_eq_mul] at hαv
      exact (mul_eq_zero.mp hαv).resolve_left hc.ne'
    obtain ⟨eps, heps, hqv_fac⟩ := exists_pos_smul_add_mem_halfspaceFacet hqi hqj hav
    have hqv_nn : 0 ≤ (q + eps • v) j₁ := hPcov.subset_nonneg (hPeq.symm ▸ hqv_fac.1) j₁
    have hcoord : (q + eps • v) j₁ = eps * α j₂ := by simp [v, hqj₁, hj₂.symm]
    rw [hcoord] at hqv_nn
    linarith [mul_neg_of_pos_of_neg heps hαj₂_neg]
  have hα_single : α = (-α j₁) • (-Pi.single j₁ (1 : ℝ)) := funext fun j ↦ by
    by_cases hjj : j = j₁
    · subst hjj; simp
    · simp [hother_zero j hjj, hjj]
  have hnorm_e : ‖((-Pi.single j₁ (1 : ℝ) : Fin n → ℝ), (0 : ℝ))‖ = 1 := by
    rw [Prod.norm_def, norm_neg, Pi.norm_single, norm_one, norm_zero, max_eq_left zero_le_one]
  have hαj₁_eq : -α j₁ = 1 := by
    have hprod : (α, (0 : ℝ)) = (-α j₁) • ((-Pi.single j₁ (1 : ℝ) : Fin n → ℝ), (0 : ℝ)) :=
      Prod.ext hα_single (by simp)
    rw [hprod, norm_smul, Real.norm_of_nonneg (neg_nonneg.mpr (hα_le j₁)), hnorm_e, mul_one]
      at hnorm
    exact hnorm
  exact ⟨j₁, Prod.ext (by rw [hα_single, hαj₁_eq, one_smul]) rfl⟩

private lemma omegaAgg_diff_boundAndTrivial_spec {n k : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) {p : (Fin n → ℝ) × ℝ}
    (hp : p ∈ omegaAgg k Q) (hnot : p ∉ boundAndTrivial n) :
    ∃ C ∈ kAggFamily k Q, p ∈ unitFacetSet C ∧ p.1 ≤ 0 ∧ p.2 < 0 ∧ ‖p‖ = 1 := by
  rcases mem_omegaAgg_iff.mp hp with ⟨j, rfl⟩ | rfl | ⟨C, hC, hp_unit⟩
  · exact absurd (Or.inl ⟨j, rfl⟩) hnot
  · exact absurd (Or.inr rfl) hnot
  · obtain ⟨hp1, hp2⟩ := unitFacetSet_subset_nonpos hQ hne hC p hp_unit
    have hp2_lt : p.2 < 0 := lt_of_le_of_ne hp2 fun h0 ↦ by
      obtain ⟨j, rfl⟩ := mem_unitFacetSet_and_snd_zero_imp hQ hne hC hp_unit h0
      exact hnot (Or.inl ⟨j, rfl⟩)
    exact ⟨C, hC, hp_unit, hp1, hp2_lt, (mem_unitFacetSet_iff.mp hp_unit).2⟩

private lemma facet_eq_convexHull_add_orthant {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsCoveringSet C) {α : Fin n → ℝ} {β : ℝ}
    (hval : IsValidInequality (integerHull C) α β) (hα : α ≤ 0) :
    ∃ E : Set (Fin n → ℕ),
      (∀ z ∈ E, α ⬝ᵥ natVecCast z = β) ∧
      integerHull C ∩ {x | α ⬝ᵥ x = β} =
        convexHull ℝ (natVecCast '' E) +
          {r : Fin n → ℝ | 0 ≤ r ∧ ∀ j : Fin n, α j ≠ 0 → r j = 0} := by
  classical
  let X : Set (Fin n → ℕ) := {z | natVecCast z ∈ C}
  have hX : IsUpperSet X := fun _ _ hle hz ↦ hC.upward_closed hz (natVecCast_mono hle)
  have hpts : C ∩ intPoints (Fin n) = natVecCast '' X := by
    ext x; constructor
    · rintro ⟨hxC, hxint⟩
      obtain ⟨z, rfl⟩ := mem_intPoints_and_nonneg_iff.mp ⟨hxint, hC.subset_nonneg hxC⟩
      exact ⟨z, hxC, rfl⟩
    · rintro ⟨z, hzC, rfl⟩; exact ⟨hzC, natVecCast_mem_intPoints z⟩
  have hP_eq : integerHull C = convexHull ℝ (natVecCast '' X) := by rw [integerHull_def, hpts]
  obtain ⟨V, hVsub, hVeq⟩ := exists_finset_convexHull_add_nonneg_of_isUpperSet hX
  let E : Set (Fin n → ℕ) := {z | z ∈ (V : Set (Fin n → ℕ)) ∧ α ⬝ᵥ natVecCast z = β}
  let Rα : Set (Fin n → ℝ) := {r : Fin n → ℝ | 0 ≤ r ∧ ∀ j : Fin n, α j ≠ 0 → r j = 0}
  refine ⟨E, fun _ hz ↦ hz.2, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxP, hxα⟩
    rw [hP_eq, hVeq] at hxP
    rcases hxP with ⟨y, hyV, r, hr0, rfl⟩
    have hyP : y ∈ integerHull C := by
      rw [hP_eq, hVeq]; exact ⟨y, hyV, 0, Set.mem_ofPred_eq.mpr le_rfl, add_zero y⟩
    have hy_le : α ⬝ᵥ y ≤ β := hval y hyP
    have hr_le : α ⬝ᵥ r ≤ 0 := Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hα j) (hr0 j)
    have hsum : α ⬝ᵥ y + α ⬝ᵥ r = β := by rw [← dotProduct_add]; exact hxα
    have hy_eq : α ⬝ᵥ y = β := by linarith
    have hr_eq : α ⬝ᵥ r = 0 := by linarith
    have hr_mem : r ∈ Rα := ⟨hr0, fun j hj ↦ nonpos_dotProduct_eq_zero_coord hα hr0 hr_eq hj⟩
    obtain ⟨ι, hfin, p, w, hrange, -, hwpos, hwsum, hpcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hyV
    let _ := hfin
    choose z hzV hzp using fun i : ι ↦ hrange (Set.mem_range_self i)
    have hzE : ∀ i : ι, z i ∈ E := fun i ↦ ⟨hzV i, by
      have hle_all : ∀ j : ι, α ⬝ᵥ natVecCast (z j) ≤ β := fun j ↦
        hval _ (hP_eq.symm ▸ subset_convexHull ℝ _ ⟨z j, hVsub (hzV j), rfl⟩)
      have hdot_sum : ∑ j : ι, w j * (α ⬝ᵥ natVecCast (z j)) = β := by
        rw [← hy_eq, ← hpcomb, dotProduct_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul, hzp j]
      have hterm_eq : w i * (β - α ⬝ᵥ natVecCast (z i)) = 0 := by
        have hnonneg : ∀ j : ι, 0 ≤ w j * (β - α ⬝ᵥ natVecCast (z j)) := fun j ↦
          mul_nonneg (hwpos j).le (sub_nonneg.mpr (hle_all j))
        have htotal : ∑ j : ι, w j * (β - α ⬝ᵥ natVecCast (z j)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul, hdot_sum,
            sub_self]
        exact le_antisymm (htotal ▸ Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i))
          (hnonneg i)
      linarith [(mul_eq_zero.mp hterm_eq).resolve_left (hwpos i).ne']⟩
    refine ⟨y, ?_, r, hr_mem, rfl⟩
    rw [← hpcomb]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hwpos i).le) hwsum fun i _ ↦
      subset_convexHull ℝ _ ⟨z i, hzE i, hzp i⟩
  · rintro _ ⟨y, hyE, r, hr, rfl⟩
    have hyV : y ∈ convexHull ℝ (natVecCast '' (V : Set (Fin n → ℕ))) :=
      convexHull_mono (Set.image_mono (f := natVecCast) fun (_ : Fin n → ℕ) (hz : _ ∈ E) ↦ hz.1) hyE
    refine ⟨by rw [hP_eq, hVeq]; exact ⟨y, hyV, r, hr.1, rfl⟩, ?_⟩
    have hconv_eq : Convex ℝ {u : Fin n → ℝ | α ⬝ᵥ u = β} := by
      intro u₁ hu₁ u₂ hu₂ a b _ _ hab
      change α ⬝ᵥ (a • u₁ + b • u₂) = β
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu₁, hu₂,
        ← add_mul, hab, one_mul]
    have hyα : α ⬝ᵥ y = β :=
      convexHull_min (by rintro _ ⟨z, hzE, rfl⟩; exact hzE.2) hconv_eq hyE
    have hrα : α ⬝ᵥ r = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : α j = 0
      · rw [hj, zero_mul]
      · rw [hr.2 j hj, mul_zero]
    change α ⬝ᵥ (y + r) = β; rw [dotProduct_add, hyα, hrα, add_zero]

private lemma isFacetDefining_of_isFII_of_subset {n : ℕ} {S P : Set (Fin n → ℝ)}
    (hSP : S ⊆ P) (hP : TauCeti.IsConvexPolyhedron P) (hint : (interior P).Nonempty)
    {α : Fin n → ℝ} {β : ℝ} (hval : IsValidInequality P α β) (hfii : IsFII S α β) :
    IsFacetDefining P α β := by
  obtain ⟨m, a, b, hirr, rfl⟩ :=
    Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron hP hint
  have hnot_all : ¬ ∀ i : Fin m, ¬ SameRayIneq (a i, b i) (α, β) := fun hall ↦ by
    apply (isFII_iff.mp hfii).2 m (fun i ↦ (a i, b i))
      (fun i ↦ ⟨fun x hx ↦ (Optimization.LatticeFree.mem_halfspaceInter_iff.mp (hSP hx)) i, hall i⟩)
    intro x hx
    exact hval x (Optimization.LatticeFree.mem_halfspaceInter_iff.mpr fun i ↦
      Set.mem_iInter.mp hx i)
  push Not at hnot_all
  obtain ⟨i, hray⟩ := hnot_all
  obtain ⟨c, hc, hEq⟩ := hray.symm
  exact (isFacetDefining_halfspaceInter_iff hirr).mpr ⟨i, c, hc, hEq⟩

private lemma sameRayIneq_of_isFacetDefining_subset_hyperplane {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : TauCeti.IsConvexPolyhedron P) (hint : (interior P).Nonempty)
    {α₁ α₂ : Fin n → ℝ} {β₁ β₂ : ℝ} (hβ₁ : β₁ < 0) (hβ₂ : β₂ < 0)
    (hfd : IsFacetDefining P α₁ β₁)
    (hsub : P ∩ {x | α₁ ⬝ᵥ x = β₁} ⊆ {x | α₂ ⬝ᵥ x = β₂}) :
    SameRayIneq (α₂, β₂) (α₁, β₁) := by
  obtain ⟨m, a, b, hirr, rfl⟩ :=
    Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron hP hint
  obtain ⟨i, c, hc, hEq⟩ := (isFacetDefining_halfspaceInter_iff hirr).mp hfd
  have hα₁ : α₁ = c • a i := congrArg Prod.fst hEq
  have hβ₁_eq : β₁ = c * b i := congrArg Prod.snd hEq
  have hfac_eq : Optimization.LatticeFree.halfspaceFacet a b i =
      Optimization.LatticeFree.halfspaceInter a b ∩ {x | α₁ ⬝ᵥ x = β₁} := by
    ext x
    simp only [Optimization.LatticeFree.mem_halfspaceFacet_iff, Set.mem_inter_iff,
      Optimization.LatticeFree.mem_halfspaceInter_iff, Set.mem_ofPred_eq, hα₁, hβ₁_eq,
      smul_dotProduct, smul_eq_mul, mul_eq_mul_left_iff, hc.ne', or_false]
  obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i
  have hp_fac : p ∈ Optimization.LatticeFree.halfspaceFacet a b i :=
    Optimization.LatticeFree.mem_halfspaceFacet_iff.mpr
      ⟨fun j ↦ if hj : j = i then hj ▸ hpi.le else (hpj j hj).le, hpi⟩
  have hp_eq1 : α₁ ⬝ᵥ p = β₁ := (hfac_eq ▸ hp_fac).2
  have hp_eq2 : α₂ ⬝ᵥ p = β₂ := hsub (hfac_eq ▸ hp_fac)
  have hperp : ∀ v : Fin n → ℝ, α₁ ⬝ᵥ v = 0 → α₂ ⬝ᵥ v = 0 := fun v hα₁v ↦ by
    have hav : a i ⬝ᵥ v = 0 := by
      rw [hα₁, smul_dotProduct, smul_eq_mul] at hα₁v
      exact (mul_eq_zero.mp hα₁v).resolve_left hc.ne'
    obtain ⟨eps, heps, hpv_fac⟩ := exists_pos_smul_add_mem_halfspaceFacet hpi hpj hav
    have hpv_eq2 : α₂ ⬝ᵥ (p + eps • v) = β₂ := hsub (hfac_eq ▸ hpv_fac)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hp_eq2] at hpv_eq2
    exact (mul_eq_zero.mp (by linarith : eps * (α₂ ⬝ᵥ v) = 0)).resolve_left heps.ne'
  obtain ⟨d, hd⟩ := dotProduct_eq_zero_imp_eq_smul hfd.2.1 hperp
  have hβ₂_eq : β₂ = d * β₁ := by rw [← hp_eq2, hd, smul_dotProduct, smul_eq_mul, hp_eq1]
  exact ⟨d, by nlinarith, Prod.ext hd (by simpa using hβ₂_eq)⟩

private lemma extremeRayGen_mem_omegaAgg_of_zero_left {n k : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) {β : ℝ}
    (hext : IsExtremeRayGen (closedConicHull (omegaAgg k Q)) ((0 : Fin n → ℝ), β)) :
    ∃ ω ∈ omegaAgg k Q, ∃ c : ℝ, 0 < c ∧ ((0 : Fin n → ℝ), β) = c • ω := by
  have hclo := cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQ hne
  have hne_clo : (cuttingPlaneClosure (omegaAgg k Q)).Nonempty :=
    hclo.symm ▸ kAggClosure_nonempty k hQ hne
  have hval := (isValidInequality_cuttingPlaneClosure_iff (zero_one_mem_omegaAgg k Q) hne_clo
    0 β).mpr hext.mem
  obtain ⟨x₀, hx₀⟩ := hne_clo
  have hβ_nn : 0 ≤ β := by simpa [zero_dotProduct] using hval x₀ hx₀
  have hβ_ne : β ≠ 0 := fun h0 ↦ hext.ne_zero (Prod.ext rfl h0)
  exact ⟨(0, 1), zero_one_mem_omegaAgg k Q, β, lt_of_le_of_ne hβ_nn hβ_ne.symm,
    Prod.ext (by simp) (by simp)⟩

private def permLinearEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun j ↦ by simp
  right_inv x := funext fun j ↦ by simp

private lemma perm_dotProduct {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n → ℝ) :
    (u ∘ σ) ⬝ᵥ (v ∘ σ) = u ⬝ᵥ v :=
  Equiv.sum_comp σ fun j ↦ u j * v j

private lemma norm_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    ‖v ∘ σ‖ = ‖v‖ := by
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j ↦ norm_le_pi_norm v (σ j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa using norm_le_pi_norm (v ∘ σ) (σ.symm j))

private lemma linearEquiv_symm_image_image {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) : e.symm '' (e '' S) = S := by
  rw [← Set.image_comp, show (e.symm : (Fin n → ℝ) → (Fin n → ℝ)) ∘ e = id from
    funext e.symm_apply_apply, Set.image_id]

private lemma permLinearEquiv_symm_image {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Set (Fin n → ℝ)) :
    permLinearEquiv σ.symm '' (permLinearEquiv σ '' S) = S :=
  linearEquiv_symm_image_image (permLinearEquiv σ) S

private lemma isConvexFace_image_linearEquiv {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    {S F : Set (Fin n → ℝ)} (hF : Set.IsConvexFace S F) :
    Set.IsConvexFace (e '' S) (e '' F) := by
  rw [Set.isConvexFace_iff]
  refine ⟨hF.convex.linear_image e.toLinearMap, Set.image_mono hF.subset, ?_⟩
  rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ _ ⟨z, hzF, rfl⟩ ⟨a, b, ha, hb, hab, hmix⟩
  have hseg : z ∈ openSegment ℝ x y := ⟨a, b, ha, hb, hab, e.injective (by simpa using hmix)⟩
  exact ⟨x, (Set.isConvexFace_iff.mp hF).2.2 hxS hyS hzF hseg, rfl⟩

private lemma linearEquiv_image_symm_image {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) : e '' (e.symm '' S) = S := by
  rw [← Set.image_comp, show (e : (Fin n → ℝ) → (Fin n → ℝ)) ∘ e.symm = id from
    funext e.apply_symm_apply, Set.image_id]

private lemma isMaximalProperFace_image_linearEquiv {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    {S F : Set (Fin n → ℝ)} (hF : Set.IsMaximalProperFace S F) :
    Set.IsMaximalProperFace (e '' S) (e '' F) := by
  rw [Set.isMaximalProperFace_iff]
  refine ⟨isConvexFace_image_linearEquiv e hF.isConvexFace,
    fun heq ↦ hF.ne_self (Set.image_injective.mpr e.injective heq),
    fun G hG hGne hFG ↦ ?_⟩
  have hpre : Set.IsConvexFace S (e.symm '' G) :=
    linearEquiv_symm_image_image e S ▸ isConvexFace_image_linearEquiv e.symm hG
  have hpre_ne : e.symm '' G ≠ S := fun heq ↦ hGne <| by
    have h2 := congrArg (fun T ↦ e '' T) heq
    rwa [linearEquiv_image_symm_image e G] at h2
  have hF_sub : F ⊆ e.symm '' G := fun x hx ↦ ⟨e x, hFG ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have h2 := congrArg (fun T ↦ e '' T) (hF.eq_of_subset hpre hpre_ne hF_sub)
  rwa [linearEquiv_image_symm_image e G] at h2

private lemma perm_isCoveringPolyhedron {n : ℕ} (σ : Equiv.Perm (Fin n)) {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringPolyhedron Q) : IsCoveringPolyhedron (permLinearEquiv σ '' Q) := by
  rcases hQ with ⟨m, M, d, hM, hd, rfl⟩
  let e := permLinearEquiv σ
  have he_nn (x : Fin n → ℝ) : 0 ≤ e x ↔ 0 ≤ x :=
    ⟨fun h j ↦ by simpa [e, permLinearEquiv] using h (σ.symm j), fun h j ↦ h (σ j)⟩
  refine ⟨m, Matrix.of fun i j ↦ M i (σ j), d, fun i j ↦ hM i (σ j), hd, ?_⟩
  ext y; constructor
  · rintro ⟨x, ⟨hx0, hxd⟩, rfl⟩
    refine ⟨(he_nn x).mpr hx0, fun i ↦ (hxd i).trans_eq ?_⟩
    exact (perm_dotProduct σ (M i) x).symm
  · rintro ⟨hy0, hyd⟩
    refine ⟨e.symm y, ⟨(he_nn (e.symm y)).mp (by simpa using hy0), fun i ↦ ?_⟩,
      e.apply_symm_apply y⟩
    have hmul : (M *ᵥ e.symm y) i = ((Matrix.of fun r c ↦ M r (σ c)) *ᵥ y) i := by
      change M i ⬝ᵥ (y ∘ σ.symm) = (M i ∘ σ) ⬝ᵥ y
      simpa [Function.comp_def] using (perm_dotProduct σ (M i) (y ∘ σ.symm)).symm
    rw [hmul]; exact hyd i

private lemma perm_mem_kAggFamily {n k : ℕ} (σ : Equiv.Perm (Fin n)) {Q C : Set (Fin n → ℝ)}
    (hC : C ∈ kAggFamily k Q) : permLinearEquiv σ '' C ∈ kAggFamily k (permLinearEquiv σ '' Q) := by
  let e := permLinearEquiv σ; let Qp := e '' Q
  rcases hC with ⟨f, hf, rfl⟩
  have himg (j : Fin k) : (fun y ↦ (f j ∘ σ) ⬝ᵥ y) '' Qp = (fun x ↦ f j ⬝ᵥ x) '' Q := by
    ext r; simp only [Set.mem_image, Qp, e, permLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact ⟨fun ⟨_, ⟨x, hxQ, rfl⟩, hrx⟩ ↦ ⟨x, hxQ, by rwa [perm_dotProduct] at hrx⟩,
      fun ⟨x, hxQ, hrx⟩ ↦ ⟨x ∘ σ, ⟨x, hxQ, rfl⟩, by rwa [perm_dotProduct]⟩⟩
  refine ⟨fun j ↦ f j ∘ σ, fun j ↦ by rw [mem_boundedDirections_iff, himg j]; exact hf j, ?_⟩
  have he_nn (x : Fin n → ℝ) : 0 ≤ e x ↔ 0 ≤ x :=
    ⟨fun h j ↦ by simpa [e, permLinearEquiv] using h (σ.symm j), fun h j ↦ h (σ j)⟩
  ext y; constructor
  · rintro ⟨x, ⟨hx0, hxf⟩, rfl⟩
    refine ⟨(he_nn x).mpr hx0, fun j ↦ ?_⟩
    rw [himg j]; change (f j ∘ σ) ⬝ᵥ (x ∘ σ) ≤ _; rw [perm_dotProduct]; exact hxf j
  · rintro ⟨hy0, hyf⟩
    refine ⟨e.symm y, ⟨(he_nn (e.symm y)).mp (by simpa using hy0), fun j ↦ ?_⟩,
      e.apply_symm_apply y⟩
    have hdot : f j ⬝ᵥ e.symm y = (f j ∘ σ) ⬝ᵥ y := by
      simpa [e, permLinearEquiv, Function.comp_def] using
        (perm_dotProduct σ (f j) (y ∘ σ.symm)).symm
    rw [hdot, ← himg j]; exact hyf j

private lemma perm_image_integerHull {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : Set (Fin n → ℝ)) :
    permLinearEquiv σ '' integerHull C = integerHull (permLinearEquiv σ '' C) := by
  let e := permLinearEquiv σ
  have he_int (x : Fin n → ℝ) : e x ∈ intPoints (Fin n) ↔ x ∈ intPoints (Fin n) := by
    simp only [mem_intPoints_iff, e, permLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp_apply]
    exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩
  rw [integerHull_def, integerHull_def, show (e : (Fin n → ℝ) → (Fin n → ℝ)) '' convexHull ℝ _ =
    e.toLinearMap '' convexHull ℝ _ from rfl, LinearMap.image_convexHull]
  congr 1; ext y; constructor
  · rintro ⟨x, ⟨hxC, hxint⟩, rfl⟩; exact ⟨⟨x, hxC, rfl⟩, (he_int x).mpr hxint⟩
  · rintro ⟨⟨x, hxC, rfl⟩, hxint⟩; exact ⟨x, ⟨hxC, (he_int x).mp hxint⟩, rfl⟩

private lemma perm_image_kAggClosure {n k : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Set (Fin n → ℝ)) :
    permLinearEquiv σ '' kAggClosure k Q = kAggClosure k (permLinearEquiv σ '' Q) := by
  let e := permLinearEquiv σ
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_kAggClosure_iff]; intro Cp hCp
    have hpre : permLinearEquiv σ.symm '' Cp ∈ kAggFamily k Q := by
      simpa only [permLinearEquiv_symm_image] using perm_mem_kAggFamily σ.symm hCp
    have himg : e x ∈ e '' integerHull (permLinearEquiv σ.symm '' Cp) :=
      ⟨x, mem_kAggClosure_iff.mp hx _ hpre, rfl⟩
    rw [perm_image_integerHull,
      show permLinearEquiv σ '' (permLinearEquiv σ.symm '' Cp) = Cp from
        linearEquiv_symm_image_image (permLinearEquiv σ).symm Cp] at himg
    exact himg
  · intro hy; refine ⟨e.symm y, mem_kAggClosure_iff.mpr fun C hC ↦ ?_, e.apply_symm_apply y⟩
    have hyC : y ∈ e '' integerHull C := by
      rw [perm_image_integerHull]
      exact mem_kAggClosure_iff.mp hy (e '' C) (perm_mem_kAggFamily σ hC)
    rcases hyC with ⟨x, hx, rfl⟩; simpa using hx

private lemma perm_mem_omegaAgg {n k : ℕ} (σ : Equiv.Perm (Fin n)) {Q : Set (Fin n → ℝ)}
    {p : (Fin n → ℝ) × ℝ} (hp : p ∈ omegaAgg k Q) :
    (p.1 ∘ σ, p.2) ∈ omegaAgg k (permLinearEquiv σ '' Q) := by
  classical
  let e := permLinearEquiv σ
  rcases mem_omegaAgg_iff.mp hp with ⟨j, rfl⟩ | rfl | ⟨C, hC, hp_unit⟩
  · refine mem_omegaAgg_iff.mpr (Or.inl ⟨σ.symm j, Prod.ext (funext fun i ↦ ?_) rfl⟩)
    simp only [Function.comp_apply, Pi.neg_apply, Pi.single_apply, ← Equiv.eq_symm_apply]
  · exact mem_omegaAgg_iff.mpr (Or.inr (Or.inl (Prod.ext (funext fun _ ↦ rfl) rfl)))
  · refine mem_omegaAgg_iff.mpr (Or.inr (Or.inr ⟨e '' C, perm_mem_kAggFamily σ hC, ?_⟩))
    obtain ⟨⟨hval, hne0, hfac⟩, hnorm⟩ := mem_unitFacetSet_iff.mp hp_unit
    have hface_eq : e '' (integerHull C ∩ {x | p.1 ⬝ᵥ x = p.2}) =
        integerHull (e '' C) ∩ {y | (p.1 ∘ σ) ⬝ᵥ y = p.2} := by
      rw [← perm_image_integerHull σ C]; ext y; constructor
      · rintro ⟨x, ⟨hx, hxdot⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by change (p.1 ∘ σ) ⬝ᵥ (x ∘ σ) = p.2; rwa [perm_dotProduct]⟩
      · rintro ⟨⟨x, hx, rfl⟩, hxdot⟩
        change (p.1 ∘ σ) ⬝ᵥ (x ∘ σ) = p.2 at hxdot
        rw [perm_dotProduct] at hxdot; exact ⟨x, ⟨hx, hxdot⟩, rfl⟩
    refine ⟨⟨?_, fun h0 ↦ hne0 (funext fun j ↦ by simpa using congrFun h0 (σ.symm j)), ?_⟩, ?_⟩
    · rw [← perm_image_integerHull σ C]; rintro _ ⟨x, hx, rfl⟩
      change (p.1 ∘ σ) ⬝ᵥ (x ∘ σ) ≤ p.2; rw [perm_dotProduct]; exact hval x hx
    · rw [isFacet_iff, ← hface_eq, ← perm_image_integerHull σ C]
      exact isMaximalProperFace_image_linearEquiv e (isFacet_iff.mp hfac)
    · rw [Prod.norm_def, norm_comp_perm, ← Prod.norm_def]; exact hnorm

private lemma perm_isExtremeRayGen {n k : ℕ} (σ : Equiv.Perm (Fin n)) {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringPolyhedron Q) (hne : Q.Nonempty) {p : (Fin n → ℝ) × ℝ}
    (hext : IsExtremeRayGen (closedConicHull (omegaAgg k Q)) p) :
    IsExtremeRayGen (closedConicHull (omegaAgg k (permLinearEquiv σ '' Q))) (p.1 ∘ σ, p.2) := by
  let e := permLinearEquiv σ; let Qp := e '' Q
  have hQp_poly := perm_isCoveringPolyhedron σ hQ
  have hQp_ne : Qp.Nonempty := hne.image e
  have hcone_iff (q : (Fin n → ℝ) × ℝ) :
      q ∈ closedConicHull (omegaAgg k Q) ↔ (q.1 ∘ σ, q.2) ∈ closedConicHull (omegaAgg k Qp) := by
    have hne1 : (cuttingPlaneClosure (omegaAgg k Q)).Nonempty :=
      (cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQ.isCoveringSet hne).symm ▸
        kAggClosure_nonempty k hQ.isCoveringSet hne
    have hne2 : (cuttingPlaneClosure (omegaAgg k Qp)).Nonempty :=
      (cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQp_poly.isCoveringSet hQp_ne).symm ▸
        kAggClosure_nonempty k hQp_poly.isCoveringSet hQp_ne
    rw [← isValidInequality_cuttingPlaneClosure_iff (zero_one_mem_omegaAgg k Q) hne1 q.1 q.2,
      ← isValidInequality_cuttingPlaneClosure_iff (zero_one_mem_omegaAgg k Qp) hne2 (q.1 ∘ σ) q.2,
      cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQ.isCoveringSet hne,
      cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQp_poly.isCoveringSet hQp_ne,
      ← perm_image_kAggClosure σ Q]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩; change (q.1 ∘ σ) ⬝ᵥ (x ∘ σ) ≤ q.2
      rw [perm_dotProduct]; exact h x hx
    · intro h x hx; have h1 := h (e x) ⟨x, hx, rfl⟩
      change (q.1 ∘ σ) ⬝ᵥ (x ∘ σ) ≤ q.2 at h1; rwa [perm_dotProduct] at h1
  rw [isExtremeRayGen_iff_forall_add] at hext ⊢
  refine ⟨(hcone_iff p).mp hext.1, fun h0 ↦ hext.2.1 (Prod.ext (funext fun j ↦ ?_) ?_),
    fun x hx y hy hxy ↦ ?_⟩
  · simpa using congrFun (congrArg Prod.fst h0) (σ.symm j)
  · simpa using congrArg Prod.snd h0
  · let x' : (Fin n → ℝ) × ℝ := (x.1 ∘ σ.symm, x.2)
    let y' : (Fin n → ℝ) × ℝ := (y.1 ∘ σ.symm, y.2)
    have hx' : x' ∈ closedConicHull (omegaAgg k Q) := (hcone_iff x').mpr (by
      simpa [x', Function.comp_def] using hx)
    have hy' : y' ∈ closedConicHull (omegaAgg k Q) := (hcone_iff y').mpr (by
      simpa [y', Function.comp_def] using hy)
    have hsum : x' + y' = p := Prod.ext (funext fun j ↦ by
      simpa [x', y'] using congrFun (congrArg Prod.fst hxy) (σ.symm j)) (by
      simpa [x', y'] using congrArg Prod.snd hxy)
    obtain ⟨⟨cx, hcx, hxeq⟩, ⟨cy, hcy, hyeq⟩⟩ := hext.2.2 x' hx' y' hy' hsum
    refine ⟨⟨cx, hcx, Prod.ext (funext fun j ↦ ?_) (by simpa [x'] using congrArg Prod.snd hxeq)⟩,
      ⟨cy, hcy, Prod.ext (funext fun j ↦ ?_) (by simpa [y'] using congrArg Prod.snd hyeq)⟩⟩
    · simpa [x'] using congrFun (congrArg Prod.fst hxeq) (σ j)
    · simpa [y'] using congrFun (congrArg Prod.fst hyeq) (σ j)

private def padZeroVec (n t : ℕ) (y : Fin t → ℝ) : Fin n → ℝ :=
  fun j ↦ if h : j.1 < t then y ⟨j.1, h⟩ else 0

private lemma padZeroVec_dotProduct {n t : ℕ} (ht : t ≤ n) (y : Fin t → ℝ) (x : Fin n → ℝ) :
    padZeroVec n t y ⬝ᵥ x = y ⬝ᵥ projFirst t ht x := by
  let f : Fin t → Fin n := Fin.castLE ht
  have himg : ∑ c : Fin t, padZeroVec n t y (f c) * x (f c) =
      ∑ j ∈ Finset.univ.image f, padZeroVec n t y j * x j :=
    (Finset.sum_image (f := fun j ↦ padZeroVec n t y j * x j)
      fun _ _ _ _ hab ↦ Fin.castLE_injective ht hab).symm
  rw [dotProduct, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
    ← himg]
  · exact Finset.sum_congr rfl fun c _ ↦ by simp [padZeroVec, f, c.2]
  · intro j _ hj
    have hnot : ¬ j.1 < t := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padZeroVec, hnot]

private lemma norm_padZeroVec {n t : ℕ} (ht : t ≤ n) (y : Fin t → ℝ) :
    ‖padZeroVec n t y‖ = ‖y‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun j ↦ ?_
    dsimp only [padZeroVec]; split_ifs with h
    · exact norm_le_pi_norm y ⟨j.1, h⟩
    · simp [norm_nonneg]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    simpa [padZeroVec, i.2] using norm_le_pi_norm (padZeroVec n t y) (Fin.castLE ht i)

end GeometricHelpers

/-! ### Section 3: Full-support and polyhedral extreme-ray membership in $\Omega_Q$ -/

section ExtremeRayMembership

/-- **Full-support extreme-ray membership**: for any nonempty covering set `Q ⊆ Fin n → ℝ` and
any `k : ℕ`, every extreme ray generator `(α, β)` of `closedConicHull (omegaAgg k Q)` with full
support (`∀ j, α j ≠ 0`) is a positive scalar multiple of some element of `omegaAgg k Q`. -/
theorem extremeRayGen_mem_omegaAgg_of_full_support {n : ℕ} {k : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) {α : Fin n → ℝ} {β : ℝ}
    (hext : IsExtremeRayGen (closedConicHull (omegaAgg k Q)) (α, β))
    (hsupp : ∀ j : Fin n, α j ≠ 0) :
    ∃ ω ∈ omegaAgg k Q, ∃ c : ℝ, 0 < c ∧ (α, β) = c • ω := by
  classical
  by_cases hα0 : α = 0
  · subst hα0; exact extremeRayGen_mem_omegaAgg_of_zero_left hQ hne hext
  · have hfull : (interior (cuttingPlaneClosure (omegaAgg k Q))).Nonempty :=
      (cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQ hne).symm ▸
        interior_kAggClosure_nonempty k hQ hne
    rcases extremeRayGen_mem_or_exists_conicallyConverges_of_interior_nonempty
        (zero_one_mem_omegaAgg k Q) hfull hext with
        hmem | ⟨s, hs_mem, hs_inj, hs_nray, hs_conv⟩
    · exact hmem
    · exfalso
      obtain ⟨-, -, lam, hlam_pos, hlim⟩ := hs_conv
      have hfin_bt : {i : ℕ | s i ∈ boundAndTrivial n}.Finite :=
        (finite_boundAndTrivial n).preimage hs_inj.injOn
      obtain ⟨M₁, hM₁⟩ := hfin_bt.bddAbove
      let N₁ : ℕ := M₁ + 1
      have hs_not_bt : ∀ i ≥ N₁, s i ∉ boundAndTrivial n := fun i hi hmem ↦ by
        have hle : i ≤ M₁ := hM₁ hmem; omega
      have hspec (i : ℕ) (hi : N₁ ≤ i) :=
        omegaAgg_diff_boundAndTrivial_spec hQ hne (hs_mem i) (hs_not_bt i hi)
      have hlim_fst (j : Fin n) : Tendsto (fun i ↦ lam i * (s i).1 j) atTop (𝓝 (α j)) := by
        simpa only [Function.comp_def, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] using
          ((continuous_apply j).comp continuous_fst).continuousAt.tendsto.comp hlim
      have hlim_snd : Tendsto (fun i ↦ lam i * (s i).2) atTop (𝓝 β) := by
        simpa only [Function.comp_def, Prod.smul_snd, smul_eq_mul] using
          continuous_snd.continuousAt.tendsto.comp hlim
      have hα_neg (j : Fin n) : α j < 0 := by
        have hle : α j ≤ 0 := le_of_tendsto (hlim_fst j) (Filter.eventually_atTop.mpr
          ⟨N₁, fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_pos i).le
            ((hspec i hi).choose_spec.2.2.1 j)⟩)
        exact lt_of_le_of_ne hle (hsupp j)
      have hev_fst : ∀ᶠ i in atTop, ∀ j : Fin n, lam i * (s i).1 j < α j / 2 :=
        ((Filter.eventually_all_finset Finset.univ).mpr fun j _ ↦
          (hlim_fst j).eventually (Iio_mem_nhds (show α j < α j / 2 by linarith [hα_neg j]))).mono
          fun _ hi j ↦ hi j (Finset.mem_univ j)
      have hev_snd : ∀ᶠ i in atTop, β - 1 < lam i * (s i).2 :=
        hlim_snd.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        ((Filter.eventually_ge_atTop N₁).and (hev_fst.and hev_snd))
      let Bcoord : Fin n → ℕ := fun j ↦ ⌈2 * (1 - β) / (-α j)⌉₊
      let M : ℕ := Finset.univ.sup Bcoord
      have hz_bound : ∀ i ≥ N₂, ∀ z : Fin n → ℕ,
          (s i).1 ⬝ᵥ natVecCast z = (s i).2 → ∀ j : Fin n, z j ≤ M := fun i hi z hz j ↦ by
        obtain ⟨-, hlt_j, hlt_β⟩ := hN₂ i hi
        have hterm_le (c : Fin n) : lam i * (s i).1 c * (z c : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            ((hlt_j c).le.trans (by linarith [hα_neg c])) (Nat.cast_nonneg _)
        have hdot_mul : ∑ c : Fin n, lam i * (s i).1 c * (z c : ℝ) = lam i * (s i).2 := by
          rw [← hz, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [natVecCast_apply, mul_assoc]
        have hsingle : lam i * (s i).2 ≤ lam i * (s i).1 j * (z j : ℝ) := by
          rw [← hdot_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          linarith [Finset.sum_nonpos fun c (_ : c ∈ Finset.univ.erase j) ↦ hterm_le c]
        have hα_half : β - 1 ≤ (α j / 2) * (z j : ℝ) := by
          have h1 : lam i * (s i).1 j * (z j : ℝ) ≤ (α j / 2) * (z j : ℝ) :=
            mul_le_mul_of_nonneg_right (hlt_j j).le (Nat.cast_nonneg _)
          linarith
        have hz_real : (z j : ℝ) ≤ 2 * (1 - β) / (-α j) := by
          rw [le_div_iff₀ (neg_pos.mpr (hα_neg j))]; linarith
        have hz_ceil : z j ≤ Bcoord j := by
          exact_mod_cast Nat.le_of_lt_succ (by
            have h := hz_real.trans (Nat.le_ceil (2 * (1 - β) / (-α j)))
            exact_mod_cast lt_of_le_of_lt h (lt_add_one _))
        exact hz_ceil.trans (Finset.le_sup (Finset.mem_univ j))
      let Box : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.range (M + 1)
      let Sbox : ℕ → {A : Finset (Fin n → ℕ) // A ∈ Box.powerset} := fun t ↦
        ⟨Box.filter fun z ↦ (s (t + N₂)).1 ⬝ᵥ natVecCast z = (s (t + N₂)).2,
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      obtain ⟨t₁, t₂, htne, hSeq⟩ := Finite.exists_ne_map_eq_of_infinite Sbox
      let a := t₁ + N₂; let b := t₂ + N₂
      have hab : a ≠ b := fun h ↦ htne (by omega)
      have ha_ge : N₂ ≤ a := Nat.le_add_left N₂ t₁
      have hb_ge : N₂ ≤ b := Nat.le_add_left N₂ t₂
      obtain ⟨Ca, hCa, hsa_unit, hsa_le, hsa_neg, -⟩ := hspec a (hN₂ a ha_ge).1
      obtain ⟨Cb, -, -, -, hsb_neg, -⟩ := hspec b (hN₂ b hb_ge).1
      have hsa_lt : ∀ j : Fin n, (s a).1 j < 0 := fun j ↦
        neg_of_mul_neg_right (lt_trans ((hN₂ a ha_ge).2.1 j) (by linarith [hα_neg j]))
          (hlam_pos a).le
      obtain ⟨hCa_poly, -, hCa_ne⟩ := isCoveringPolyhedron_of_mem_kAggFamily hQ hne hCa
      obtain ⟨Ea, hEa_eq, hFa_eq⟩ := facet_eq_convexHull_add_orthant hCa_poly.isCoveringSet
        (mem_unitFacetSet_iff.mp hsa_unit).1.1 hsa_le
      have hEa_b : ∀ z ∈ Ea, (s b).1 ⬝ᵥ natVecCast z = (s b).2 := fun z hz ↦ by
        have hzBox : z ∈ Box := Fintype.mem_piFinset.mpr fun j ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hz_bound a ha_ge z (hEa_eq z hz) j))
        have hz1 : z ∈ (Sbox t₁).1 := Finset.mem_filter.mpr ⟨hzBox, hEa_eq z hz⟩
        rw [hSeq] at hz1
        exact (Finset.mem_filter.mp hz1).2
      have hFa_sub : integerHull Ca ∩ {x | (s a).1 ⬝ᵥ x = (s a).2} ⊆
          {x | (s b).1 ⬝ᵥ x = (s b).2} := by
        rw [hFa_eq]; rintro _ ⟨y, hy, r, hr, rfl⟩
        have hr0 : r = 0 := funext fun j ↦ hr.2 j (hsa_lt j).ne
        change y + r ∈ _; rw [hr0, add_zero]
        have hconv : Convex ℝ {u : Fin n → ℝ | (s b).1 ⬝ᵥ u = (s b).2} := by
          intro u₁ hu₁ u₂ hu₂ c₁ c₂ _ _ hsum
          change (s b).1 ⬝ᵥ (c₁ • u₁ + c₂ • u₂) = (s b).2
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu₁, hu₂,
            ← add_mul, hsum, one_mul]
        exact convexHull_min (by rintro _ ⟨z, hz, rfl⟩; exact hEa_b z hz) hconv hy
      have hPa_poly := isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hCa_poly
      have hPa_ne : (integerHull Ca).Nonempty :=
        (hCa_poly.isCoveringSet.integerPoints_nonempty hCa_ne).mono
          (inter_intPoints_subset_integerHull Ca)
      have hray := sameRayIneq_of_isFacetDefining_subset_hyperplane hPa_poly.isConvexPolyhedron
        (hPa_poly.isCoveringSet.interior_nonempty hPa_ne) hsa_neg hsb_neg
        (mem_unitFacetSet_iff.mp hsa_unit).1 hFa_sub
      exact hs_nray b a hab.symm hray

/-- **Repaired extreme-ray membership for covering polyhedra**: for any nonempty covering
polyhedron `Q ⊆ Fin n → ℝ` and any `k : ℕ`, every extreme ray generator `(α, β)` of
`closedConicHull (omegaAgg k Q)` is a positive scalar multiple of some element of `omegaAgg k Q`. -/
theorem extremeRayGen_mem_omegaAgg_of_isCoveringPolyhedron {n : ℕ} {k : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringPolyhedron Q) (hne : Q.Nonempty) {α : Fin n → ℝ} {β : ℝ}
    (hext : IsExtremeRayGen (closedConicHull (omegaAgg k Q)) (α, β)) :
    ∃ ω ∈ omegaAgg k Q, ∃ c : ℝ, 0 < c ∧ (α, β) = c • ω := by
  classical
  revert Q α β
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hQ hne α β hext
    by_cases hα0 : α = 0
    · subst hα0; exact extremeRayGen_mem_omegaAgg_of_zero_left hQ.isCoveringSet hne hext
    · by_cases hsupp : ∀ j : Fin n, α j ≠ 0
      · exact extremeRayGen_mem_omegaAgg_of_full_support hQ.isCoveringSet hne hext hsupp
      · push Not at hsupp
        obtain ⟨j₀, hj₀⟩ := hsupp
        let S : Finset (Fin n) := Finset.univ.filter fun j ↦ α j ≠ 0
        let t : ℕ := S.card
        have ht_lt : t < n := by
          have hsub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h ↦ by
              have hmem : j₀ ∈ S := h ▸ Finset.mem_univ j₀
              exact (Finset.mem_filter.mp hmem).2 hj₀⟩
          simpa [t] using Finset.card_lt_card hsub
        have ht_le : t ≤ n := ht_lt.le
        let P : Fin n → Prop := fun j ↦ j ∈ S
        have hcard1 : Fintype.card {j : Fin n // P j} = t := by simp [P, t]
        have hcard2 : Fintype.card {j : Fin n // ¬ P j} = n - t := by
          have h2 : Fintype.card {j : Fin n // ¬ P j} = Fintype.card (Sᶜ : Finset (Fin n)) :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp [P])
          rw [h2, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
        let e₁ : Fin t ≃ {j : Fin n // P j} := (Fintype.equivFinOfCardEq hcard1).symm
        let e₂ : Fin (n - t) ≃ {j : Fin n // ¬ P j} := (Fintype.equivFinOfCardEq hcard2).symm
        let eSplit : Fin n ≃ Fin t ⊕ Fin (n - t) :=
          (finCongr (Nat.add_sub_of_le ht_le).symm).trans finSumFinEquiv.symm
        let σ : Equiv.Perm (Fin n) := eSplit.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl P))
        have hσ_zero : ∀ j : Fin n, t ≤ j.1 → α (σ j) = 0 := fun j hj ↦ by
          have hlt : j.1 - t < n - t := Nat.sub_lt_left_of_lt_add hj (by omega)
          have hsplit : eSplit j = Sum.inr ⟨j.1 - t, hlt⟩ := by
            apply eSplit.symm.injective
            simp only [eSplit, Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
              finSumFinEquiv_apply_right]
            apply Fin.ext; simp [Nat.add_sub_of_le hj]
          have hnotP : ¬ P (σ j) := by
            simp only [σ, Equiv.trans_apply, hsplit, Equiv.sumCongr_apply, Sum.map_inr,
              Equiv.sumCompl_apply_inr]
            exact (e₂ ⟨j.1 - t, hlt⟩).2
          simpa [P, S] using hnotP
        let Qp : Set (Fin n → ℝ) := permLinearEquiv σ '' Q
        have hQp_poly : IsCoveringPolyhedron Qp := perm_isCoveringPolyhedron σ hQ
        have hQp_ne : Qp.Nonempty := hne.image (permLinearEquiv σ)
        let αp : Fin n → ℝ := α ∘ σ
        have hext_p : IsExtremeRayGen (closedConicHull (omegaAgg k Qp)) (αp, β) :=
          perm_isExtremeRayGen σ hQ hne hext
        have hpad_αp : padZeroVec n t (projFirst t ht_le αp) = αp := funext fun j ↦ by
          simp only [padZeroVec, projFirst_apply]; split_ifs with hj
          · rfl
          · exact (hσ_zero j (Nat.le_of_not_lt hj)).symm
        let Q' : Set (Fin t → ℝ) := projFirst t ht_le '' Qp
        obtain ⟨hQ'poly, hQ'ne, hproj_cl, hlift⟩ :=
          exists_coveringPolyhedron_projFirst_kAggClosure hQp_poly hQp_ne k t ht_le
        let α' : Fin t → ℝ := projFirst t ht_le αp
        have hcone_p_iff (u : Fin n → ℝ) (v : ℝ) :
            (u, v) ∈ closedConicHull (omegaAgg k Qp) ↔
              IsValidInequality (kAggClosure k Qp) u v := by
          have hne_p : (cuttingPlaneClosure (omegaAgg k Qp)).Nonempty :=
            (cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQp_poly.isCoveringSet hQp_ne).symm ▸
              kAggClosure_nonempty k hQp_poly.isCoveringSet hQp_ne
          rw [← isValidInequality_cuttingPlaneClosure_iff (zero_one_mem_omegaAgg k Qp) hne_p u v,
            cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQp_poly.isCoveringSet hQp_ne]
        have hcone'_iff (u' : Fin t → ℝ) (v' : ℝ) :
            (u', v') ∈ closedConicHull (omegaAgg k Q') ↔
              IsValidInequality (kAggClosure k Q') u' v' := by
          have hne' : (cuttingPlaneClosure (omegaAgg k Q')).Nonempty :=
            (cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQ'poly.isCoveringSet hQ'ne).symm ▸
              kAggClosure_nonempty k hQ'poly.isCoveringSet hQ'ne
          rw [← isValidInequality_cuttingPlaneClosure_iff (zero_one_mem_omegaAgg k Q') hne' u' v',
            cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQ'poly.isCoveringSet hQ'ne]
        have hext' : IsExtremeRayGen (closedConicHull (omegaAgg k Q')) (α', β) := by
          rw [isExtremeRayGen_iff_forall_add]
          refine ⟨(hcone'_iff α' β).mpr ?_, fun h0 ↦ hext_p.ne_zero ?_, fun u' hu' v' hv' huv' ↦ ?_⟩
          · rw [← hproj_cl]; rintro _ ⟨x, hx, rfl⟩
            rw [← padZeroVec_dotProduct ht_le α' x, hpad_αp]
            exact (hcone_p_iff αp β).mp hext_p.mem x hx
          · refine Prod.ext ?_ (by simpa using congrArg Prod.snd h0)
            have h1 : projFirst t ht_le αp = 0 := congrArg Prod.fst h0
            change αp = 0; rw [← hpad_αp, h1]; exact funext fun j ↦ by simp [padZeroVec]
          · let u : (Fin n → ℝ) × ℝ := (padZeroVec n t u'.1, u'.2)
            let v : (Fin n → ℝ) × ℝ := (padZeroVec n t v'.1, v'.2)
            have hu_mem : u ∈ closedConicHull (omegaAgg k Qp) :=
              (hcone_p_iff u.1 u.2).mpr fun x hx ↦ by
                dsimp only [u]; rw [padZeroVec_dotProduct ht_le]
                exact (hcone'_iff u'.1 u'.2).mp hu' _ (hproj_cl ▸ ⟨x, hx, rfl⟩)
            have hv_mem : v ∈ closedConicHull (omegaAgg k Qp) :=
              (hcone_p_iff v.1 v.2).mpr fun x hx ↦ by
                dsimp only [v]; rw [padZeroVec_dotProduct ht_le]
                exact (hcone'_iff v'.1 v'.2).mp hv' _ (hproj_cl ▸ ⟨x, hx, rfl⟩)
            have huv_eq : u + v = (αp, β) := Prod.ext (funext fun j ↦ by
              have h1 : u'.1 + v'.1 = α' := congrArg Prod.fst huv'
              change padZeroVec n t u'.1 j + padZeroVec n t v'.1 j = αp j
              rw [← hpad_αp]; dsimp only [padZeroVec]
              split_ifs with hj
              · exact congrFun h1 ⟨j.1, hj⟩
              · exact add_zero 0) (by simpa [u, v] using congrArg Prod.snd huv')
            obtain ⟨⟨cu, hcu, hueq⟩, ⟨cv, hcv, hveq⟩⟩ :=
              (isExtremeRayGen_iff_forall_add.mp hext_p).2.2 u hu_mem v hv_mem huv_eq
            refine ⟨⟨cu, hcu, Prod.ext (funext fun i ↦ ?_)
                (by simpa [u] using congrArg Prod.snd hueq)⟩,
              ⟨cv, hcv, Prod.ext (funext fun i ↦ ?_)
                (by simpa [v] using congrArg Prod.snd hveq)⟩⟩
            · simpa [u, padZeroVec, i.2, α'] using
                congrFun (congrArg Prod.fst hueq) (Fin.castLE ht_le i)
            · simpa [v, padZeroVec, i.2, α'] using
                congrFun (congrArg Prod.fst hveq) (Fin.castLE ht_le i)
        obtain ⟨ω', hω', c, hc, hα'eq⟩ := ih t ht_lt hQ'poly hQ'ne hext'
        have hαp_eq : (αp, β) = c • (padZeroVec n t ω'.1, ω'.2) := by
          have h1 : α' = c • ω'.1 := congrArg Prod.fst hα'eq
          refine Prod.ext (funext fun j ↦ ?_) (by simpa using congrArg Prod.snd hα'eq)
          change αp j = c * padZeroVec n t ω'.1 j
          rw [← hpad_αp]; dsimp only [padZeroVec]
          split_ifs with hj
          · simpa [α', projFirst_apply] using congrFun h1 ⟨j.1, hj⟩
          · simp
        have hmem_Qp : (padZeroVec n t ω'.1, ω'.2) ∈ omegaAgg k Qp := by
          rcases mem_omegaAgg_iff.mp hω' with ⟨i, rfl⟩ | rfl | ⟨C', hC', hω'_unit⟩
          · refine mem_omegaAgg_iff.mpr (Or.inl ⟨Fin.castLE ht_le i, Prod.ext (funext fun j ↦ ?_)
              rfl⟩)
            change (-Pi.single (Fin.castLE ht_le i) (1 : ℝ) : Fin n → ℝ) j =
              padZeroVec n t (-Pi.single i (1 : ℝ) : Fin t → ℝ) j
            dsimp only [padZeroVec]
            split_ifs with hj
            · by_cases hji : j = Fin.castLE ht_le i
              · subst hji; simp
              · have hne' : (⟨j.1, hj⟩ : Fin t) ≠ i :=
                  fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h))
                simp [hji, hne']
            · have hne' : j ≠ Fin.castLE ht_le i := fun h ↦ hj (h ▸ i.2)
              simp [hne']
          · refine mem_omegaAgg_iff.mpr (Or.inr (Or.inl (Prod.ext (funext fun j ↦ ?_) rfl)))
            simp [padZeroVec]
          · obtain ⟨C, hC, hCproj⟩ := hlift C' hC'
            have hω_norm : ‖(padZeroVec n t ω'.1, ω'.2)‖ = 1 := by
              rw [Prod.norm_def, norm_padZeroVec ht_le, ← Prod.norm_def]
              exact (mem_unitFacetSet_iff.mp hω'_unit).2
            have hω_val : IsValidInequality (integerHull C) (padZeroVec n t ω'.1) ω'.2 :=
              fun x hx ↦ by
                rw [padZeroVec_dotProduct ht_le]
                exact (mem_unitFacetSet_iff.mp hω'_unit).1.1 _ (hCproj ▸ ⟨x, hx, rfl⟩)
            have hαp_ne : αp ≠ 0 := fun h0 ↦ hα0 (funext fun j ↦ by
              simpa [αp] using congrFun h0 (σ.symm j))
            have hclo_p := cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQp_poly.isCoveringSet
              hQp_ne
            have hfull_p : (interior (cuttingPlaneClosure (omegaAgg k Qp))).Nonempty :=
              hclo_p.symm ▸ interior_kAggClosure_nonempty k hQp_poly.isCoveringSet hQp_ne
            have hfii_p : IsFII (kAggClosure k Qp) αp β := by
              rw [← hclo_p]
              exact (isFII_cuttingPlaneClosure_iff_isExtremeRayGen (zero_one_mem_omegaAgg k Qp)
                hfull_p (hclo_p.symm ▸ (hcone_p_iff αp β).mp hext_p.mem) hαp_ne).mpr hext_p
            have hfii_ω : IsFII (kAggClosure k Qp) (padZeroVec n t ω'.1) ω'.2 := by
              rw [← isFII_smul_iff hc]
              have h1 : c • padZeroVec n t ω'.1 = αp := (congrArg Prod.fst hαp_eq).symm
              have h2 : c * ω'.2 = β := (congrArg Prod.snd hαp_eq).symm
              rwa [h1, h2]
            obtain ⟨hCpoly, -, hCne⟩ :=
              isCoveringPolyhedron_of_mem_kAggFamily hQp_poly.isCoveringSet hQp_ne hC
            have hPpoly := isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hCpoly
            have hPne : (integerHull C).Nonempty :=
              (hCpoly.isCoveringSet.integerPoints_nonempty hCne).mono
                (inter_intPoints_subset_integerHull C)
            have hfd := isFacetDefining_of_isFII_of_subset
              (fun _ hx ↦ mem_kAggClosure_iff.mp hx C hC) hPpoly.isConvexPolyhedron
              (hPpoly.isCoveringSet.interior_nonempty hPne) hω_val hfii_ω
            exact mem_omegaAgg_iff.mpr (Or.inr (Or.inr ⟨C, hC, ⟨hfd, hω_norm⟩⟩))
        have hω_mem : (padZeroVec n t ω'.1 ∘ σ.symm, ω'.2) ∈ omegaAgg k Q := by
          simpa only [Qp, permLinearEquiv_symm_image] using perm_mem_omegaAgg σ.symm hmem_Qp
        refine ⟨(padZeroVec n t ω'.1 ∘ σ.symm, ω'.2), hω_mem, c, hc,
          Prod.ext (funext fun j ↦ ?_) (by simpa using congrArg Prod.snd hαp_eq)⟩
        simpa [αp] using congrFun (congrArg Prod.fst hαp_eq) (σ.symm j)

end ExtremeRayMembership

/-! ### Section 4: Finiteness of extreme rays in $\mathrm{cone}(\Omega_Q)$ and $\Omega_Q$ -/

section FiniteExtremeRays

/-- **Proposition 4** (`\label{prop: second_step}`): for any nonempty covering set `Q ⊆ Fin n → ℝ`
and any `k : ℕ`, `PointedCone.hull ℝ (omegaAgg k Q)` has finitely many extreme rays (proved
directly via finite Farkas without Proposition 3). -/
theorem finite_coneExtremeRays_hull_omegaAgg {n : ℕ} {k : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) :
    (coneExtremeRays (PointedCone.hull ℝ (omegaAgg k Q))).Finite := by
  classical
  let C : PointedCone ℝ ((Fin n → ℝ) × ℝ) := PointedCone.hull ℝ (omegaAgg k Q)
  let T : Set ((Fin n → ℝ) × ℝ) := {p ∈ omegaAgg k Q | IsConeExtremeRayGen C p}
  suffices hT : T.Finite by
    refine (hT.image fun p : (Fin n → ℝ) × ℝ ↦ (ℝ ∙₊ p : PointedCone ℝ ((Fin n → ℝ) × ℝ))).subset
      ?_
    rintro R ⟨r, hr, rfl⟩
    obtain ⟨ω, hω, c, hc, rfl⟩ := hr.exists_mem_of_hull_eq rfl
    refine ⟨ω, ⟨hω, (isConeExtremeRayGen_smul_iff hc).mp hr⟩, ?_⟩
    ext x; simp only [PointedCone.mem_hull_singleton]; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * c⁻¹, mul_nonneg ht (inv_nonneg.mpr hc.le), by rw [mul_smul, inv_smul_smul₀ hc.ne']⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t * c, mul_nonneg ht hc.le, mul_smul t c ω⟩
  suffices hdiff : (T \ boundAndTrivial n).Finite by
    exact (hdiff.union (finite_boundAndTrivial n)).subset fun p hp ↦
      (em (p ∈ boundAndTrivial n)).elim Or.inr fun hnot ↦ Or.inl ⟨hp, hnot⟩
  by_contra hinf
  have hInf : (T \ boundAndTrivial n).Infinite := hinf
  let emb : ℕ ↪ ↥(T \ boundAndTrivial n) := hInf.natEmbedding (T \ boundAndTrivial n)
  let p : ℕ → (Fin n → ℝ) × ℝ := fun i ↦ (emb i).1
  have hp_inj : Function.Injective p := fun i j hij ↦ emb.injective (Subtype.ext hij)
  have hspec (i : ℕ) :=
    omegaAgg_diff_boundAndTrivial_spec hQ hne (emb i).2.1.1 (emb i).2.2
  choose C_fam hC hp_unit hp_le hp_neg hp_norm using hspec
  let supp : ℕ → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ (p i).1 j ≠ 0
  obtain ⟨I, hI_inf⟩ := Finite.exists_infinite_fiber supp
  let embI : ℕ ↪ ↥(supp ⁻¹' {I}) := (Set.infinite_coe_iff.mp hI_inf).natEmbedding (supp ⁻¹' {I})
  let φ : ℕ → ℕ := fun t ↦ (embI t).1
  have hφ_inj : Function.Injective φ := fun a b hab ↦ embI.injective (Subtype.ext hab)
  let q : ℕ → (Fin n → ℝ) × ℝ := fun t ↦ p (φ t)
  let D : ℕ → Set (Fin n → ℝ) := fun t ↦ C_fam (φ t)
  have hq_inj : Function.Injective q := hp_inj.comp hφ_inj
  have hq_supp : ∀ t : ℕ, ∀ j : Fin n, (q t).1 j ≠ 0 ↔ j ∈ I := fun t j ↦ by
    have hEq : supp (φ t) = I := (embI t).2
    rw [← hEq]; simp [supp, q]
  have hfac_decomp (t : ℕ) :
      ∃ E : Set (Fin n → ℕ),
        (∀ z ∈ E, (q t).1 ⬝ᵥ natVecCast z = (q t).2) ∧
        integerHull (D t) ∩ {x | (q t).1 ⬝ᵥ x = (q t).2} =
          convexHull ℝ (natVecCast '' E) +
            {r : Fin n → ℝ | 0 ≤ r ∧ ∀ j : Fin n, (q t).1 j ≠ 0 → r j = 0} :=
    facet_eq_convexHull_add_orthant
      (isCoveringPolyhedron_of_mem_kAggFamily hQ hne (hC (φ t))).1.isCoveringSet
      (mem_unitFacetSet_iff.mp (hp_unit (φ t))).1.1 (hp_le (φ t))
  choose E hE_eq hF_eq using hfac_decomp
  obtain ⟨t₁, t₂, htlt, hdown⟩ := exists_lt_downwardClosureNat_subset E
  have hE1_ge : ∀ z₁ ∈ E t₁, (q t₂).2 ≤ (q t₂).1 ⬝ᵥ natVecCast z₁ := fun z₁ hz₁ ↦ by
    obtain ⟨z₂, hz₂, hle⟩ := hdown (subset_downwardClosureNat (E t₁) hz₁)
    rw [← hE_eq t₂ z₂ hz₂]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonpos_left (natVecCast_mono hle j) (hp_le (φ t₂) j)
  have hF1_ge : ∀ x ∈ integerHull (D t₁) ∩ {x | (q t₁).1 ⬝ᵥ x = (q t₁).2},
      (q t₂).2 ≤ (q t₂).1 ⬝ᵥ x := by
    rw [hF_eq t₁]; rintro _ ⟨y, hy, r, hr, rfl⟩
    have hconv : Convex ℝ {u : Fin n → ℝ | (q t₂).2 ≤ (q t₂).1 ⬝ᵥ u} := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      change (q t₂).2 ≤ (q t₂).1 ⬝ᵥ (a • u₁ + b • u₂)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc (q t₂).2 = a * (q t₂).2 + b * (q t₂).2 := by rw [← add_mul, hab, one_mul]
        _ ≤ a * ((q t₂).1 ⬝ᵥ u₁) + b * ((q t₂).1 ⬝ᵥ u₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
    have hy_ge : (q t₂).2 ≤ (q t₂).1 ⬝ᵥ y :=
      convexHull_min (by rintro _ ⟨z, hz, rfl⟩; exact hE1_ge z hz) hconv hy
    have hr_zero : (q t₂).1 ⬝ᵥ r = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : (q t₂).1 j = 0
      · rw [hj, zero_mul]
      · rw [hr.2 j ((hq_supp t₁ j).mpr ((hq_supp t₂ j).mp hj)), mul_zero]
    rw [dotProduct_add, hr_zero, add_zero]; exact hy_ge
  let P₁₂ : Set (Fin n → ℝ) := integerHull (D t₁) ∩ integerHull (D t₂)
  obtain ⟨hD1poly, -, hD1ne⟩ := isCoveringPolyhedron_of_mem_kAggFamily hQ hne (hC (φ t₁))
  obtain ⟨hD2poly, -, hD2ne⟩ := isCoveringPolyhedron_of_mem_kAggFamily hQ hne (hC (φ t₂))
  have hP1 := isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hD1poly
  have hP2 := isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hD2poly
  have hP12 : IsCoveringPolyhedron P₁₂ := hP1.inter hP2
  have hcl_sub : kAggClosure k Q ⊆ P₁₂ := fun _ hx ↦
    ⟨mem_kAggClosure_iff.mp hx _ (hC (φ t₁)), mem_kAggClosure_iff.mp hx _ (hC (φ t₂))⟩
  have hP12_ne : P₁₂.Nonempty := (kAggClosure_nonempty k hQ hne).mono hcl_sub
  have hP12_sub : P₁₂ ∩ {x | (q t₁).1 ⬝ᵥ x = (q t₁).2} ⊆ {x | (q t₂).1 ⬝ᵥ x = (q t₂).2} :=
    fun x ⟨⟨hx1, hx2⟩, hxeq⟩ ↦ le_antisymm
      ((mem_unitFacetSet_iff.mp (hp_unit (φ t₂))).1.1 x hx2) (hF1_ge x ⟨hx1, hxeq⟩)
  obtain ⟨m, a, b, hirr, hP12_eq⟩ :=
    Optimization.LatticeFree.exists_isIrredundantHalfspaceRep_of_isConvexPolyhedron
      hP12.isConvexPolyhedron (hP12.isCoveringSet.interior_nonempty hP12_ne)
  let Ω₁₂ : Set ((Fin n → ℝ) × ℝ) :=
    insert ((0 : Fin n → ℝ), (1 : ℝ)) (unitFacetSet (D t₁) ∪ unitFacetSet (D t₂))
  have hΩ₁₂_sub : Ω₁₂ ⊆ omegaAgg k Q := by
    rintro w (rfl | hw1 | hw2)
    · exact zero_one_mem_omegaAgg k Q
    · exact mem_omegaAgg_iff.mpr (Or.inr (Or.inr ⟨D t₁, hC (φ t₁), hw1⟩))
    · exact mem_omegaAgg_iff.mpr (Or.inr (Or.inr ⟨D t₂, hC (φ t₂), hw2⟩))
  have hΩ₁₂_fin : Ω₁₂.Finite :=
    ((unitFacetSet_finite hD1poly hD1ne).union (unitFacetSet_finite hD2poly hD2ne)).insert _
  have hΩ₁₂_clo : cuttingPlaneClosure Ω₁₂ = P₁₂ := by
    have hI1 := integerHull_eq_cuttingPlaneClosure_unitFacetSet hD1poly hD1ne
    have hI2 := integerHull_eq_cuttingPlaneClosure_unitFacetSet hD2poly hD2ne
    ext x; refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · rw [hI1, mem_cuttingPlaneClosure_iff]
      exact fun w hw ↦ mem_cuttingPlaneClosure_iff.mp hx w (Or.inr (Or.inl hw))
    · rw [hI2, mem_cuttingPlaneClosure_iff]
      exact fun w hw ↦ mem_cuttingPlaneClosure_iff.mp hx w (Or.inr (Or.inr hw))
    · rw [mem_cuttingPlaneClosure_iff]; rintro w (rfl | hw1 | hw2)
      · simp
      · exact mem_cuttingPlaneClosure_iff.mp (hI1 ▸ hx1) w hw1
      · exact mem_cuttingPlaneClosure_iff.mp (hI2 ▸ hx2) w hw2
  have hab_C : ∀ i : Fin m, (a i, b i) ∈ C := fun i ↦ by
    have hval : IsValidInequality (cuttingPlaneClosure Ω₁₂) (a i) (b i) := fun x hx ↦ by
      rw [hΩ₁₂_clo, hP12_eq, Optimization.LatticeFree.mem_halfspaceInter_iff] at hx; exact hx i
    have hmem : (a i, b i) ∈ closedConicHull Ω₁₂ :=
      (isValidInequality_cuttingPlaneClosure_iff (Set.mem_insert _ _) (hΩ₁₂_clo ▸ hP12_ne)
        (a i) (b i)).mp hval
    change (a i, b i) ∈ (closedConicHull Ω₁₂).toSubmodule at hmem
    rw [closedConicHull_eq_hull_of_finite hΩ₁₂_fin] at hmem
    exact Submodule.span_mono hΩ₁₂_sub hmem
  let Ω_rep : Set ((Fin n → ℝ) × ℝ) :=
    insert ((0 : Fin n → ℝ), (1 : ℝ)) (Set.range fun i : Fin m ↦ (a i, b i))
  have hΩ_rep_sub : Ω_rep ⊆ (C : Set ((Fin n → ℝ) × ℝ)) := by
    rintro w (rfl | ⟨i, rfl⟩)
    · exact PointedCone.subset_hull (zero_one_mem_omegaAgg k Q)
    · exact hab_C i
  have hΩ_rep_clo : cuttingPlaneClosure Ω_rep = P₁₂ := by
    rw [hP12_eq]; ext x
    simp only [mem_cuttingPlaneClosure_iff, Set.mem_insert_iff, Set.mem_range,
      Optimization.LatticeFree.mem_halfspaceInter_iff, Ω_rep]
    constructor
    · intro hx i; exact hx _ (Or.inr ⟨i, rfl⟩)
    · rintro hx w (rfl | ⟨i, rfl⟩)
      · simp
      · exact hx i
  have hq1_val : IsValidInequality (cuttingPlaneClosure Ω_rep) (q t₁).1 (q t₁).2 := fun x hx ↦
    (mem_unitFacetSet_iff.mp (hp_unit (φ t₁))).1.1 x (hΩ_rep_clo ▸ hx).1
  have hq1_mem_rep : q t₁ ∈ PointedCone.hull ℝ Ω_rep := by
    have hmem := (isValidInequality_cuttingPlaneClosure_iff (Set.mem_insert _ _)
      (hΩ_rep_clo ▸ hP12_ne) (q t₁).1 (q t₁).2).mp hq1_val
    change q t₁ ∈ (closedConicHull Ω_rep).toSubmodule at hmem
    rwa [closedConicHull_eq_hull_of_finite ((Set.finite_range _).insert _)] at hmem
  obtain ⟨w, hw, c, hc, hwc⟩ :=
    (emb (φ t₁)).2.1.2.exists_mem_of_mem_hull hΩ_rep_sub hq1_mem_rep
  rcases hw with rfl | ⟨i, rfl⟩
  · have h0 := congrArg Prod.snd hwc; simp only [Prod.smul_snd, smul_eq_mul, mul_one] at h0
    linarith [hp_neg (φ t₁)]
  · have hq1_fd : IsFacetDefining P₁₂ (q t₁).1 (q t₁).2 := by
      rw [hP12_eq]; exact (isFacetDefining_halfspaceInter_iff hirr).mpr ⟨i, c, hc, hwc⟩
    have hray := sameRayIneq_of_isFacetDefining_subset_hyperplane hP12.isConvexPolyhedron
      (hP12.isCoveringSet.interior_nonempty hP12_ne) (hp_neg (φ t₁)) (hp_neg (φ t₂))
      hq1_fd hP12_sub
    exact htlt.ne' (hq_inj (eq_of_sameRayIneq_of_norm_eq_one hray (hp_norm (φ t₂))
      (hp_norm (φ t₁))))

/-- **Finiteness of extreme-ray generators of `closedConicHull (omegaAgg k Q)` in $\Omega_Q$**:
for any nonempty covering set `Q ⊆ Fin n → ℝ` and any `k : ℕ`, only finitely many elements of
`omegaAgg k Q` generate extreme rays of `closedConicHull (omegaAgg k Q)`. -/
theorem finite_extremeRayGen_mem_omegaAgg {n : ℕ} {k : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) :
    {p ∈ omegaAgg k Q | IsExtremeRayGen (closedConicHull (omegaAgg k Q)) p}.Finite := by
  let C : PointedCone ℝ ((Fin n → ℝ) × ℝ) := PointedCone.hull ℝ (omegaAgg k Q)
  have hCK : C ≤ (closedConicHull (omegaAgg k Q)).toSubmodule :=
    Submodule.span_le.mpr fun ω hω ↦ subset_closedConicHull (omegaAgg k Q) hω
  have hnorm : ∀ p ∈ omegaAgg k Q, ‖p‖ = 1 := fun p hp ↦ by
    rcases mem_omegaAgg_iff.mp hp with ⟨j, rfl⟩ | rfl | ⟨_, _, hp_unit⟩
    · rw [Prod.norm_def, norm_neg, Pi.norm_single, norm_one, norm_zero, max_eq_left zero_le_one]
    · rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
    · exact (mem_unitFacetSet_iff.mp hp_unit).2
  let f : ((Fin n → ℝ) × ℝ) → PointedCone ℝ ((Fin n → ℝ) × ℝ) := fun p ↦ ℝ ∙₊ p
  have himg_fin :
      (f '' {p ∈ omegaAgg k Q | IsExtremeRayGen (closedConicHull (omegaAgg k Q)) p}).Finite :=
    (finite_coneExtremeRays_hull_omegaAgg hQ hne).subset (by
      rintro R ⟨p, ⟨hp, hext⟩, rfl⟩
      exact mem_coneExtremeRays_iff.mpr
        ⟨p, hext.to_isConeExtremeRayGen hCK (PointedCone.subset_hull hp), rfl⟩)
  refine himg_fin.of_finite_image fun p₁ hp₁ p₂ hp₂ hray ↦ ?_
  dsimp only [f] at hray
  have hp₁_mem : p₁ ∈ (ℝ ∙₊ p₂) := hray ▸ PointedCone.subset_hull (Set.mem_singleton p₁)
  obtain ⟨c, hc, hEq⟩ := PointedCone.mem_hull_singleton.mp hp₁_mem
  have hc_eq : c = 1 := by
    have h1 := hnorm p₁ hp₁.1
    rw [← hEq, norm_smul, Real.norm_of_nonneg hc, hnorm p₂ hp₂.1, mul_one] at h1; exact h1
  rw [← hEq, hc_eq, one_smul]

end FiniteExtremeRays

/-! ### Section 5: Polyhedrality of the $k$-aggregation closure -/

section MainPolyhedrality

/-- **Covering polyhedrality of the $k$-aggregation closure**: for any nonempty covering set
`Q ⊆ Fin n → ℝ` and any `k : ℕ`, `kAggClosure k Q` is a covering polyhedron. -/
theorem isCoveringPolyhedron_kAggClosure {n : ℕ} (k : ℕ) {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) :
    IsCoveringPolyhedron (kAggClosure k Q) := by
  let toUpper : Set (Fin n → ℝ) → Set (Fin n → ℕ) := fun C ↦ {z | natVecCast z ∈ C}
  let ℱ : Set (Set (Fin n → ℕ)) := toUpper '' kAggFamily k Q
  have h0_fam : kAggPolyhedron Q (fun _ : Fin k ↦ (0 : Fin n → ℝ)) ∈ kAggFamily k Q :=
    ⟨fun _ ↦ 0, fun _ ↦ ⟨0, fun _ ⟨_, _, h⟩ ↦ by dsimp only at h; rw [← h, zero_dotProduct]⟩, rfl⟩
  have hℱne : ℱ.Nonempty := ⟨toUpper _, _, h0_fam, rfl⟩
  have hℱupper : ∀ X ∈ ℱ, IsUpperSet X := by
    rintro _ ⟨C, hC, rfl⟩ _ _ hle hz
    exact (isCoveringPolyhedron_of_mem_kAggFamily hQ hne hC).1.isCoveringSet.upward_closed hz
      (natVecCast_mono hle)
  have hEq : kAggClosure k Q = ⋂ X ∈ ℱ, convexHull ℝ (natVecCast '' X) := by
    rw [kAggClosure_def, Set.biInter_image]
    refine Set.iInter₂_congr fun C hC ↦ ?_
    have hCcov := (isCoveringPolyhedron_of_mem_kAggFamily hQ hne hC).1.isCoveringSet
    rw [integerHull_def]; congr 1; ext x; constructor
    · rintro ⟨hxC, hxint⟩
      obtain ⟨z, rfl⟩ := mem_intPoints_and_nonneg_iff.mp ⟨hxint, hCcov.subset_nonneg hxC⟩
      exact ⟨z, hxC, rfl⟩
    · rintro ⟨z, hzC, rfl⟩; exact ⟨hzC, natVecCast_mem_intPoints z⟩
  rw [hEq]
  exact isCoveringPolyhedron_sInter_convexHull_of_isUpperSet hℱne hℱupper

/-- **Polyhedrality of the $k$-aggregation closure**: for any nonempty covering set `Q ⊆ Fin n → ℝ`
and any `k : ℕ`, `kAggClosure k Q` is a convex polyhedron. -/
theorem isConvexPolyhedron_kAggClosure {n : ℕ} (k : ℕ) {Q : Set (Fin n → ℝ)}
    (hQ : IsCoveringSet Q) (hne : Q.Nonempty) :
    TauCeti.IsConvexPolyhedron (kAggClosure k Q) :=
  (isCoveringPolyhedron_kAggClosure k hQ hne).isConvexPolyhedron

/-- **Extreme-ray derivation of polyhedrality for covering polyhedra**: for any nonempty covering
polyhedron `Q ⊆ Fin n → ℝ` and any `k : ℕ`, `kAggClosure k Q` is a convex polyhedron via the
extreme-ray characterization of cutting-plane closures, extreme-ray membership in `ℝ₊ • omegaAgg`,
and finiteness of extreme-ray generators in `omegaAgg`. -/
theorem isConvexPolyhedron_kAggClosure_of_isCoveringPolyhedron_via_extremeRays {n : ℕ} (k : ℕ)
    {Q : Set (Fin n → ℝ)} (hQ : IsCoveringPolyhedron Q) (hne : Q.Nonempty) :
    TauCeti.IsConvexPolyhedron (kAggClosure k Q) := by
  have hclo := cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQ.isCoveringSet hne
  have hfull : (interior (cuttingPlaneClosure (omegaAgg k Q))).Nonempty :=
    hclo.symm ▸ interior_kAggClosure_nonempty k hQ.isCoveringSet hne
  rw [← hclo,
    isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays_of_interior_nonempty
      (zero_one_mem_omegaAgg k Q) hfull]
  let S : Set ((Fin n → ℝ) × ℝ) :=
    {p ∈ omegaAgg k Q | IsExtremeRayGen (closedConicHull (omegaAgg k Q)) p}
  have hSfin : S.Finite := finite_extremeRayGen_mem_omegaAgg hQ.isCoveringSet hne
  refine (hSfin.image fun p : (Fin n → ℝ) × ℝ ↦ (ℝ ∙₊ p : PointedCone ℝ ((Fin n → ℝ) × ℝ))).subset
    ?_
  rintro R ⟨⟨α, β⟩, hr, rfl⟩
  obtain ⟨ω, hω, c, hc, hEq⟩ := extremeRayGen_mem_omegaAgg_of_isCoveringPolyhedron hQ hne hr
  have hω_ext : IsExtremeRayGen (closedConicHull (omegaAgg k Q)) ω :=
    (isExtremeRayGen_smul_iff hc).mp (hEq ▸ hr)
  refine ⟨ω, ⟨hω, hω_ext⟩, ?_⟩
  exact ((ray_eq_ray_iff_exists_pos_smul hr.ne_zero).mpr ⟨c, hc, hEq⟩).symm

end MainPolyhedrality

/-! ### Section 6: Intended-domain joint non-vacuity witnesses -/

section Witnesses

/-- A genuinely fractional planar covering polyhedron witnessing all main results on covering
polyhedra: `{x : Fin 2 → ℝ | 0 ≤ x ∧ 1 ≤ 2 * x 0 + 2 * x 1 ∧ 1 ≤ x 0 + 3 * x 1}`. -/
@[expose] def fractionalCoveringWitness : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x ∧ 1 ≤ 2 * x 0 + 2 * x 1 ∧ 1 ≤ x 0 + 3 * x 1}

/-- Definitional unfolding of `fractionalCoveringWitness`. -/
lemma fractionalCoveringWitness_def :
    fractionalCoveringWitness =
      {x : Fin 2 → ℝ | 0 ≤ x ∧ 1 ≤ 2 * x 0 + 2 * x 1 ∧ 1 ≤ x 0 + 3 * x 1} := rfl

/-- Membership characterization for `fractionalCoveringWitness`. -/
@[simp, grind =]
lemma mem_fractionalCoveringWitness_iff {x : Fin 2 → ℝ} :
    x ∈ fractionalCoveringWitness ↔
      0 ≤ x ∧ 1 ≤ 2 * x 0 + 2 * x 1 ∧ 1 ≤ x 0 + 3 * x 1 := Iff.rfl

/-- `fractionalCoveringWitness` is nonempty (witnessed by `![1, 1]`). -/
theorem fractionalCoveringWitness_nonempty : fractionalCoveringWitness.Nonempty :=
  ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num⟩

/-- `fractionalCoveringWitness` is a covering polyhedron in $\mathbb{R}^2_+$. -/
theorem isCoveringPolyhedron_fractionalCoveringWitness :
    IsCoveringPolyhedron fractionalCoveringWitness := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2
    | 0, 1 => 2
    | 1, 0 => 1
    | 1, 1 => 3
  let d : Fin 2 → ℝ := ![1, 1]
  refine ⟨2, M, d, fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [M]
  · fin_cases i <;> norm_num [d]
  · ext x
    simp only [mem_fractionalCoveringWitness_iff, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, d, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]

/-- The point `(1 / 4, 1 / 4)` belongs to `fractionalCoveringWitness` and is non-integral. -/
theorem fractional_point_mem_witness :
    (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∈ fractionalCoveringWitness ∧
      (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∉ intPoints (Fin 2) := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num⟩, fun hint ↦ ?_⟩
  obtain ⟨z, hz⟩ := (mem_intPoints_iff.mp hint) 0
  have h4 : (4 : ℝ) * (z : ℝ) = 1 := by simp only [Matrix.cons_val_zero] at hz; linarith
  have h4z : (4 : ℤ) * z = 1 := by exact_mod_cast h4
  omega

/-- Simultaneous instantiation of the cutting-plane closure polyhedrality equivalence, the
finitely-irredundant inequality characterization, covering integer-hull polyhedrality, the repaired
projection lemma, extreme-ray membership in `ℝ₊ • omegaAgg`, finiteness of extreme-ray generators
in `omegaAgg`, and polyhedrality of the $k$-aggregation closure on the genuinely fractional
covering polyhedron `fractionalCoveringWitness`. -/
theorem fractionalCoveringWitness_joint_theorems (k : ℕ) :
    let Q := fractionalCoveringWitness
    let Ω := omegaAgg k Q
    (TauCeti.IsConvexPolyhedron (cuttingPlaneClosure Ω) ↔
      (extremeRays (closedConicHull Ω)).Finite) ∧
    (∀ α β, IsValidInequality (kAggClosure k Q) α β →
      (IsFII (kAggClosure k Q) α β ↔ α ≠ 0 ∧ IsExtremeRayGen (closedConicHull Ω) (α, β))) ∧
    IsCoveringPolyhedron (integerHull Q) ∧
    (IsCoveringPolyhedron (projFirst 1 (by omega) '' Q) ∧
      (projFirst 1 (by omega) '' Q).Nonempty ∧
      projFirst 1 (by omega) '' kAggClosure k Q =
        kAggClosure k (projFirst 1 (by omega) '' Q) ∧
      ∀ C' ∈ kAggFamily k (projFirst 1 (by omega) '' Q),
        ∃ C ∈ kAggFamily k Q, projFirst 1 (by omega) '' integerHull C = integerHull C') ∧
    (∀ α β, IsExtremeRayGen (closedConicHull Ω) (α, β) →
      ∃ ω ∈ Ω, ∃ c : ℝ, 0 < c ∧ (α, β) = c • ω) ∧
    {p ∈ Ω | IsExtremeRayGen (closedConicHull Ω) p}.Finite ∧
    (coneExtremeRays (PointedCone.hull ℝ Ω)).Finite ∧
    IsCoveringPolyhedron (kAggClosure k Q) ∧
    TauCeti.IsConvexPolyhedron (kAggClosure k Q) := by
  intro Q Ω
  have hQpoly := isCoveringPolyhedron_fractionalCoveringWitness
  have hQcov := hQpoly.isCoveringSet
  have hQne := fractionalCoveringWitness_nonempty
  have hclo := cuttingPlaneClosure_omegaAgg_eq_kAggClosure k hQcov hQne
  have hfull : (interior (cuttingPlaneClosure Ω)).Nonempty :=
    hclo.symm ▸ interior_kAggClosure_nonempty k hQcov hQne
  refine ⟨isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays_of_interior_nonempty
      (zero_one_mem_omegaAgg k Q) hfull,
    fun α β hval ↦ ?_,
    isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron hQpoly,
    exists_coveringPolyhedron_projFirst_kAggClosure hQpoly hQne k 1 (by omega),
    fun α β hext ↦ extremeRayGen_mem_omegaAgg_of_isCoveringPolyhedron hQpoly hQne hext,
    finite_extremeRayGen_mem_omegaAgg hQcov hQne,
    finite_coneExtremeRays_hull_omegaAgg hQcov hQne,
    isCoveringPolyhedron_kAggClosure k hQcov hQne,
    isConvexPolyhedron_kAggClosure k hQcov hQne⟩
  rw [← hclo]
  exact isFII_cuttingPlaneClosure_iff_ne_zero_and_isExtremeRayGen (zero_one_mem_omegaAgg k Q) hfull
    (hclo.symm ▸ hval)

/-- The hyperbola covering set `hyperbolaCoveringSet` is not a convex polyhedron. -/
theorem not_isConvexPolyhedron_hyperbolaCoveringSet :
    ¬ TauCeti.IsConvexPolyhedron hyperbolaCoveringSet := by
  classical
  intro hpoly
  obtain ⟨Ω, hΩfin, hΩeq⟩ := isConvexPolyhedron_iff_exists_finite_cuttingPlaneClosure.mp hpoly
  let q : ℕ → Fin 2 → ℝ := fun m ↦ ![((m : ℝ) + 1) / 2, ((m : ℝ) + 1)⁻¹]
  have hq_not : ∀ m : ℕ, ∃ p ∈ Ω, p.2 < p.1 ⬝ᵥ q m := fun m ↦ by
    have hnot_mem : q m ∉ hyperbolaCoveringSet := fun hmem ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hprod : 1 ≤ (((m : ℝ) + 1) / 2) * ((m : ℝ) + 1)⁻¹ := hmem.2
      have hhalf : (((m : ℝ) + 1) / 2) * ((m : ℝ) + 1)⁻¹ = 1 / 2 := by field_simp
      linarith
    rw [hΩeq, mem_cuttingPlaneClosure_iff] at hnot_mem
    push Not at hnot_mem; exact hnot_mem
  choose f hfΩ hf_gt using hq_not
  let _ : Finite Ω := hΩfin.to_subtype
  let f' : ℕ → Ω := fun m ↦ ⟨f m, hfΩ m⟩
  obtain ⟨⟨⟨α, β⟩, hpΩ⟩, hinf⟩ := Finite.exists_infinite_fiber f'
  have hval : IsValidInequality hyperbolaCoveringSet α β := fun x hx ↦
    mem_cuttingPlaneClosure_iff.mp (hΩeq ▸ hx) (α, β) hpΩ
  have hα_le : α ≤ 0 := boundedDirections_subset_nonpos_of_isCoveringSet
    isCoveringSet_hyperbolaCoveringSet hyperbolaCoveringSet_nonempty ⟨β, by
      rintro _ ⟨x, hx, rfl⟩; exact hval x hx⟩
  have hα0_le : α 0 ≤ 0 := hα_le 0
  have hα1_le : α 1 ≤ 0 := hα_le 1
  have hfiber_gt : ∀ m ∈ f' ⁻¹' {⟨(α, β), hpΩ⟩},
      β < α 0 * (((m : ℝ) + 1) / 2) + α 1 * ((m : ℝ) + 1)⁻¹ := fun m hm ↦ by
    have hfeq : f m = (α, β) := congrArg Subtype.val hm
    have hgt := hf_gt m
    rw [hfeq] at hgt
    simpa [q, dotProduct, Fin.sum_univ_two] using hgt
  rcases eq_or_lt_of_le hα0_le with hα0 | hα0_neg
  · have hβ_nn : 0 ≤ β := by
      by_contra hβ_neg; push Not at hβ_neg
      let t : ℝ := (1 + (-α 1)) / (-β)
      have ht_pos : 0 < t := div_pos (by linarith) (neg_pos.mpr hβ_neg)
      have hpt : ![t, t⁻¹] ∈ hyperbolaCoveringSet :=
        ⟨fun i ↦ by fin_cases i <;> simp [ht_pos.le, inv_nonneg.mpr ht_pos.le],
          by simp [mul_inv_cancel₀ ht_pos.ne']⟩
      have hv := hval ![t, t⁻¹] hpt
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hα0,
        zero_mul, zero_add] at hv
      have hmul := mul_le_mul_of_nonneg_left hv ht_pos.le
      rw [mul_left_comm, mul_inv_cancel₀ ht_pos.ne', mul_one] at hmul
      have htβ : t * β = -(1 + (-α 1)) := by
        dsimp only [t]; field_simp [hβ_neg.ne]
      linarith
    obtain ⟨m, hm⟩ := (Set.infinite_coe_iff.mp hinf).nonempty
    have hgt := hfiber_gt m hm
    rw [hα0, zero_mul, zero_add] at hgt
    have hnp : α 1 * ((m : ℝ) + 1)⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα1_le (by positivity)
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * max 0 (-β) / (-α 0))
    obtain ⟨m, hm, hmgt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N
    have hgt := hfiber_gt m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : α 1 * ((m : ℝ) + 1)⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hα1_le (inv_nonneg.mpr hm_pos.le)
    have h2 : 2 * max 0 (-β) / (-α 0) < (m : ℝ) + 1 :=
      lt_trans hN (by exact_mod_cast Nat.lt_succ_of_lt hmgt)
    rw [div_lt_iff₀ (neg_pos.mpr hα0_neg)] at h2
    linarith [le_max_right (0 : ℝ) (-β)]

/-- `hyperbolaCoveringSet` is a non-polyhedral nonempty covering set whose $k$-aggregation closure
is nevertheless a covering polyhedron (and convex polyhedron) with finitely many extreme-ray
generators in `omegaAgg k hyperbolaCoveringSet`. -/
theorem hyperbolaCoveringSet_nonpolyhedral_witness (k : ℕ) :
    IsCoveringSet hyperbolaCoveringSet ∧
      hyperbolaCoveringSet.Nonempty ∧
      ¬ TauCeti.IsConvexPolyhedron hyperbolaCoveringSet ∧
      (coneExtremeRays (PointedCone.hull ℝ (omegaAgg k hyperbolaCoveringSet))).Finite ∧
      {p ∈ omegaAgg k hyperbolaCoveringSet |
        IsExtremeRayGen (closedConicHull (omegaAgg k hyperbolaCoveringSet)) p}.Finite ∧
      IsCoveringPolyhedron (kAggClosure k hyperbolaCoveringSet) ∧
      TauCeti.IsConvexPolyhedron (kAggClosure k hyperbolaCoveringSet) :=
  ⟨isCoveringSet_hyperbolaCoveringSet, hyperbolaCoveringSet_nonempty,
    not_isConvexPolyhedron_hyperbolaCoveringSet,
    finite_coneExtremeRays_hull_omegaAgg isCoveringSet_hyperbolaCoveringSet
      hyperbolaCoveringSet_nonempty,
    finite_extremeRayGen_mem_omegaAgg isCoveringSet_hyperbolaCoveringSet
      hyperbolaCoveringSet_nonempty,
    isCoveringPolyhedron_kAggClosure k isCoveringSet_hyperbolaCoveringSet
      hyperbolaCoveringSet_nonempty,
    isConvexPolyhedron_kAggClosure k isCoveringSet_hyperbolaCoveringSet
      hyperbolaCoveringSet_nonempty⟩

end Witnesses

end Papers.arxiv_1911_12943
