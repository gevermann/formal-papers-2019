module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee, "Quantile
   Inverse Optimization: Improving Stability in Inverse Linear Programming", arXiv:1908.02376
   (v2), https://arxiv.org/abs/1908.02376, DOI: https://doi.org/10.1287/opre.2021.2143. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02376.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantile Inverse Optimization: Bicliques, Algorithms 3–4, and Online Learning

Formalizes biclique representations, LP-relaxation heuristics, and online learning extensions
from Shahmoradi & Lee (*Quantile Inverse Optimization: Improving Stability in Inverse Linear
Programming*, `arXiv:1908.02376v2`, `DOI:10.1287/opre.2021.2143`):

1. **Lemma 2 (`lemma 1`)**: `MQIO` optimal existence and exact `⌈θ K⌉` cardinality.
2. **Proposition 7 (`prop:Dbar-IO`)**: `QIO` feasibility from `Dbar` submatrices.
3. **Biclique equivalence (Eq. (14), `eq:Biclique`)**: `Clique(D, θ)` vs. all-one submatrices.
4. **Lemma 4, Prop. 11, Alg. 3 (`alg:Dtilde-alg`)**: LP relaxation `(15)` and `Dtilde` `(16)`.
5. **Online MIP `(17)` & Alg. 4 (`alg:Online1`)**: `eq:IO_mipOnline` and online soundness.

## Main declarations

- **Cardinality & `Dbar` (`lemma 1`, `prop:Dbar-IO`, `eq:Biclique`)**:
  `exists_mqioOptimal_of_feasible`, `exists_mqioOptimal_card_eq_ceil_of_optimal`,
  `exists_mqioOptimal_card_eq_ceil`, `isQIOFeasible_of_dbar_allOneSubmatrix_of_mem_conicHull`,
  `mem_qioCostSet_of_dbar_allOneSubmatrix`, `exists_qio_of_dbar_allOneSubmatrix`,
  `isBicliqueFeasible_iff_allOneSubmatrix`, `isBicliqueOptimal_iff_allOneSubmatrix`,
  `exists_isBicliqueOptimal_of_feasible`.
- **LP relaxation & `Dtilde` (`lemma:Alpha_vs_ReducedMIP`, `prop:Dtilde-IO`, `alg:Dtilde-alg`)**:
  `isReducedMipFeasible_of_isAlphaLPFeasible`, `exists_bigM_isDbarMatrix_of_isDtildeMatrix`,
  `mem_qioCostSet_of_dtilde_allOneSubmatrix`, `exists_qio_of_dtilde_allOneSubmatrix`,
  `IsAlphaLPOptimal`, `IsAlgDtildeMatrix`, `IsAlgDtildeMatrix.isDtildeMatrix`, `algDtilde_sound`.
- **Online `MQIO` (`eq:IO_mipOnline`, `alg:Online1`)**: `IsOnlineMipFeasible`,
  `IsOnlineMipOptimal`, `isOnlineMipFeasible_sound`, `IsIOMipWeightedOptimal`,
  `norm_algOnline1Weight_eq_one`, `algOnline1_sound`,
  `algOnline1_isOnlineMipFeasible_of_all_batches`, `algOnline1_run_sound`,
  `exists_biclique_dtilde_online_witness_fin2`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`): Lemma 2 (`lemma 1`, L804–806, L1821–1825), Proposition 7
  (`prop:Dbar-IO`, L859–861, L1827–1838), Eq. (14) (`eq:Biclique`, L1483–1496), Lemma 4
  (`lemma:Alpha_vs_ReducedMIP`, L1537–1539, L1920–1926), Proposition 11 (`prop:Dtilde-IO`,
  L1543–1545, L1928–1932), Algorithm 3 (`alg:Dtilde-alg`, L1561–1576), Eq. (17)
  (`eq:IO_mipOnline`, L1591–1601), and Algorithm 4 (`alg:Online1`, L1608–1622).

## Formalization notes

In Proposition 11 (`main.tex:1930`), `‖c‖_p = 1` is commented out in the proof; the formalized
theorems supply `‖c‖_p = 1` explicitly via `qioCostSet`. In Lemma 4, the standing Appendix A.2
Big-$M$ bound `(A *ᵥ (xk - eps)) i ≤ b i + M` is stated explicitly because Eq. (15) omits
`α_i ≤ 1`.
-/

public section

namespace Papers.arxiv_1908_02376

open scoped Matrix
open LinearProgramming

/-! ### Internal helpers -/

section Helpers

private lemma sum_binary_eq_card_filter {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ i, Optimization.IsBinary (u i)) :
    ∑ i : ι, u i = ((@Finset.filter ι (fun i ↦ u i = 1)
      (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ u i = 1
  have hEq : ∀ i : ι, u i = if i ∈ S then 1 else 0 := fun i ↦ by
    rcases (Optimization.isBinary_iff _).mp (hu i) with h0 | h1
    · simp [h0, show i ∉ S from fun hm ↦ by linarith [(Finset.mem_filter.mp hm).2]]
    · simp [h1, S]
  rw [Finset.sum_congr rfl fun i _ ↦ hEq i]; simp [S]

private lemma exists_max_binary_card {m : Type*} [Fintype m] (P : (m → ℝ) → Prop)
    (hP : ∃ v, (∀ i, Optimization.IsBinary (v i)) ∧ P v) :
    ∃ v, (∀ i, Optimization.IsBinary (v i)) ∧ P v ∧
      ∀ v', (∀ i, Optimization.IsBinary (v' i)) → P v' → ∑ i : m, v' i ≤ ∑ i : m, v i := by
  classical
  let objs : Finset ℕ := (Finset.range (Fintype.card m + 1)).filter fun z ↦
    ∃ v, (∀ i, Optimization.IsBinary (v i)) ∧ P v ∧ (Finset.univ.filter fun i ↦ v i = 1).card = z
  have hne : objs.Nonempty := by
    obtain ⟨v0, hv0, hP0⟩ := hP
    exact ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), v0, hv0, hP0, rfl⟩⟩
  obtain ⟨v, hv, hPv, hvCard⟩ := (Finset.mem_filter.mp (Finset.max'_mem objs hne)).2
  refine ⟨v, hv, hPv, fun v' hv' hPv' ↦ ?_⟩
  have hmem : (Finset.univ.filter fun i ↦ v' i = 1).card ∈ objs := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), v', hv', hPv', rfl⟩
  rw [sum_binary_eq_card_filter v hv, sum_binary_eq_card_filter v' hv']
  exact Nat.cast_le.mpr ((Finset.le_max' objs _ hmem).trans_eq hvCard.symm)

end Helpers

/-! ### Lemma 2 (`lemma 1`): `MQIO` optimal existence and exact `⌈θ K⌉` cardinality -/

section MqioCardinality

/-- Existence of an optimal solution to `MQIO(K, τ, θ)` whenever `IO_mip` is feasible. -/
theorem exists_mqioOptimal_of_feasible {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ}
    (hfeas : ∃ v u eps, IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps) :
    ∃ v u eps, IsMQIOOptimal l A b xhat τ θ M1 M2 v u eps := by
  have hP : ∃ v, (∀ i, Optimization.IsBinary (v i)) ∧
      ∃ u eps, IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps := by
    obtain ⟨v, u, eps, h⟩ := hfeas; exact ⟨v, (isIOMipFeasible_iff.mp h).1, u, eps, h⟩
  obtain ⟨v, -, ⟨u, eps, hvuf⟩, hmax⟩ := exists_max_binary_card _ hP
  exact ⟨v, u, eps, isMQIOOptimal_iff.mpr ⟨hvuf, fun v' u' eps' h' ↦
    hmax v' (isIOMipFeasible_iff.mp h').1 ⟨u', eps', h'⟩⟩⟩

/-- **Lemma 2 (`lemma 1`)**, from a given optimum: under `0 ≤ θ` and `0 ≤ M2`, any optimal
`(v, u, eps)` admits `uStar` with `(v, uStar, eps)` optimal and `∑ k, uStar k = ⌈θ K⌉`. -/
theorem exists_mqioOptimal_card_eq_ceil_of_optimal {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 : ℝ} {v : m → ℝ} {u : kIdx → ℝ} {eps : kIdx → n → ℝ} (hθ : 0 ≤ θ) (hM2 : 0 ≤ M2)
    (hopt : IsMQIOOptimal l A b xhat τ θ M1 M2 v u eps) :
    ∃ uStar : kIdx → ℝ, IsMQIOOptimal l A b xhat τ θ M1 M2 v uStar eps ∧
      ∑ k : kIdx, uStar k = (Int.ceil (θ * (Fintype.card kIdx : ℝ)) : ℝ) := by
  classical
  obtain ⟨hfeas, hmax⟩ := isMQIOOptimal_iff.mp hopt
  obtain ⟨hv, hu, hAb, heps, hcard⟩ := isIOMipFeasible_iff.mp hfeas
  let S : Finset kIdx := Finset.univ.filter fun k ↦ u k = 1
  have hScard : θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ) := by
    simpa [S, ← sum_binary_eq_card_filter u hu] using hcard
  let cNat : ℕ := (Int.ceil (θ * (Fintype.card kIdx : ℝ))).toNat
  have hcNat : (cNat : ℤ) = Int.ceil (θ * (Fintype.card kIdx : ℝ)) :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg hθ (Nat.cast_nonneg _)))
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq
    (Int.ofNat_le.mp (hcNat.symm ▸ Int.ceil_le.mpr (by exact_mod_cast hScard)))
  let uStar : kIdx → ℝ := fun k ↦ if k ∈ S' then 1 else 0
  have huStar : ∑ k : kIdx, uStar k = (Int.ceil (θ * (Fintype.card kIdx : ℝ)) : ℝ) := by
    rw [show ∑ k : kIdx, uStar k = (S'.card : ℝ) by simp [uStar], hS'card]; exact_mod_cast hcNat
  refine ⟨uStar, isMQIOOptimal_iff.mpr ⟨isIOMipFeasible_iff.mpr ⟨hv,
    fun _ ↦ Optimization.isBinary_ite _, hAb, fun k ↦ ?_, by rw [huStar]; exact Int.le_ceil _⟩,
    hmax⟩, huStar⟩
  by_cases hk : k ∈ S'
  · simpa [uStar, hk, (Finset.mem_filter.mp (hS'sub hk)).2] using heps k
  · have hM2_le : M2 * (1 - u k) ≤ M2 * (1 - uStar k) := by
      have hu_le : 1 - u k ≤ 1 := by linarith [(hu k).nonneg]
      simpa [uStar, hk] using mul_le_mul_of_nonneg_left hu_le hM2
    exact (heps k).trans (add_le_add le_rfl hM2_le)

/-- **Lemma 2 (`lemma 1`)**: under `0 ≤ θ` and `0 ≤ M2`, whenever `MQIO(K, τ, θ)` is feasible
there exists an optimal solution `(v, u, eps)` satisfying `∑ k, u k = ⌈θ K⌉`. -/
theorem exists_mqioOptimal_card_eq_ceil {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ}
    (hθ : 0 ≤ θ) (hM2 : 0 ≤ M2)
    (hfeas : ∃ v u eps, IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps) :
    ∃ v u eps, IsMQIOOptimal l A b xhat τ θ M1 M2 v u eps ∧
      ∑ k : kIdx, u k = (Int.ceil (θ * (Fintype.card kIdx : ℝ)) : ℝ) := by
  obtain ⟨v, u, eps, hopt⟩ := exists_mqioOptimal_of_feasible hfeas
  obtain ⟨uStar, hoptStar, hcardStar⟩ := exists_mqioOptimal_card_eq_ceil_of_optimal hθ hM2 hopt
  exact ⟨v, uStar, eps, hoptStar, hcardStar⟩

end MqioCardinality

/-! ### Proposition 7 (`prop:Dbar-IO`): inverse-feasible `QIO` from `Dbar` submatrices -/

section DbarToQIO

/-- Any `ℓ_p`-normalized `cbar ∈ cone({a^i}_{i ∈ Ibar})` is feasible for `QIO` with active
subset `Sbar` when `(Sbar, Ibar)` is an all-one submatrix of `Dbar` with `|Sbar| ≥ θ K`. -/
theorem isQIOFeasible_of_dbar_allOneSubmatrix_of_mem_conicHull {m n kIdx : Type*} [Fintype m]
    [Fintype n] [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {τ θ M : ℝ} {Dbar : Matrix kIdx m ℝ} {Sbar : Finset kIdx}
    {Ibar : Finset m} {cbar : n → ℝ} (hDbar : IsDbarMatrix l A b xhat τ M Dbar)
    (hAllOne : IsAllOneSubmatrix Dbar Sbar Ibar)
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ (Sbar.card : ℝ))
    (hc : cbar ∈ conicHullOfSet A (Ibar : Set m)) (hcnorm : ‖WithLp.toLp p cbar‖ = 1) :
    ∃ (epsbar : kIdx → n → ℝ) (ybar : m → ℝ),
      IsQIOFeasible p l A b xhat τ θ cbar epsbar ybar Sbar := by
  classical
  obtain ⟨ybar, hy0, hyOut, hyc⟩ := mem_conicHullOfSet_iff.mp hc
  have hex : ∀ k : kIdx, ∃ epsk : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M (Dbar k) epsk :=
    fun k ↦ (isDbarMatrix_iff.mp hDbar) k
  let epsbar : kIdx → n → ℝ := fun k ↦ (hex k).choose
  have hpr : ∀ k i, b i ≤ (A *ᵥ (xhat k - epsbar k)) i :=
    fun k i ↦ ((isReducedMipFeasible_iff.mp (hex k).choose_spec).2.1 i).1
  refine ⟨epsbar, ybar, isQIOFeasible_iff.mpr ⟨⟨hyc, hy0⟩, fun k _ ↦ hpr k, fun k hk ↦
    (freeIneq_complementary_slackness_iff (hpr k) ⟨hyc, hy0⟩).mpr fun i ↦ ?_,
    fun k _ ↦ (isReducedMipFeasible_iff.mp (hex k).choose_spec).2.2, hcard, hcnorm⟩⟩
  by_cases hi : i ∈ Ibar
  · have hle : (A *ᵥ (xhat k - epsbar k)) i ≤ b i + M * (1 - Dbar k i) :=
      ((isReducedMipFeasible_iff.mp (hex k).choose_spec).2.1 i).2
    rw [(isAllOneSubmatrix_iff.mp hAllOne) k hk i hi, sub_self, mul_zero, add_zero] at hle
    simp [le_antisymm hle (hpr k i)]
  · simp [hyOut i hi]

/-- Conic-set form of Proposition 7 (`prop:Dbar-IO`). -/
theorem mem_qioCostSet_of_dbar_allOneSubmatrix {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M : ℝ} {Dbar : Matrix kIdx m ℝ} {Sbar : Finset kIdx} {Ibar : Finset m} {cbar : n → ℝ}
    (hDbar : IsDbarMatrix l A b xhat τ M Dbar) (hAllOne : IsAllOneSubmatrix Dbar Sbar Ibar)
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ (Sbar.card : ℝ))
    (hc : cbar ∈ conicHullOfSet A (Ibar : Set m)) (hcnorm : ‖WithLp.toLp p cbar‖ = 1) :
    cbar ∈ qioCostSet p l A b xhat τ θ :=
  let ⟨epsbar, ybar, hqio⟩ :=
    isQIOFeasible_of_dbar_allOneSubmatrix_of_mem_conicHull hDbar hAllOne hcard hc hcnorm
  mem_qioCostSet_iff.mpr ⟨epsbar, ybar, Sbar, hqio⟩

/-- **Proposition 7 (`prop:Dbar-IO`)**: under `IsNormalizedRows p A` and `Ibar.Nonempty`, any
all-one submatrix `(Sbar, Ibar)` of `Dbar` with `θ K ≤ |Sbar|` yields a feasible `QIO` solution
`(cbar, epsbar, ybar, Sbar)` with `cbar ∈ conicHullOfSet A (Ibar : Set m)`. -/
theorem exists_qio_of_dbar_allOneSubmatrix {m n kIdx : Type*} [Fintype m] [Fintype n]
    [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M : ℝ} {Dbar : Matrix kIdx m ℝ} {Sbar : Finset kIdx} {Ibar : Finset m}
    (hnorm : IsNormalizedRows p A) (hDbar : IsDbarMatrix l A b xhat τ M Dbar)
    (hAllOne : IsAllOneSubmatrix Dbar Sbar Ibar)
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ (Sbar.card : ℝ)) (hIne : Ibar.Nonempty) :
    ∃ (cbar : n → ℝ) (epsbar : kIdx → n → ℝ) (ybar : m → ℝ),
      IsQIOFeasible p l A b xhat τ θ cbar epsbar ybar Sbar ∧
        cbar ∈ conicHullOfSet A (Ibar : Set m) :=
  let ⟨i0, hi0⟩ := hIne
  let ⟨epsbar, ybar, hqio⟩ := isQIOFeasible_of_dbar_allOneSubmatrix_of_mem_conicHull
    hDbar hAllOne hcard (row_mem_conicHullOfSet A hi0) ((isNormalizedRows_iff.mp hnorm) i0)
  ⟨A i0, epsbar, ybar, hqio, row_mem_conicHullOfSet A hi0⟩

end DbarToQIO

/-! ### Biclique equivalence (`eq:Biclique`) -/

section BicliqueEquivalence

/-- Every entry of a `Dbar` matrix is binary (`0` or `1`). -/
theorem isBinary_of_isDbarMatrix {m n kIdx : Type*} [Fintype n] {l : ENNReal}
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ M : ℝ} {Dbar : Matrix kIdx m ℝ}
    (hDbar : IsDbarMatrix l A b xhat τ M Dbar) : ∀ k i, Optimization.IsBinary (Dbar k i) :=
  fun k i ↦ (isReducedMipFeasible_iff.mp ((isDbarMatrix_iff.mp hDbar) k).choose_spec).1 i

/-- Every entry of a `Dtilde` matrix is binary (`0` or `1`). -/
theorem isBinary_of_isDtildeMatrix {m n kIdx : Type*} [Fintype n] {l : ENNReal}
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ M : ℝ} {Dtilde : Matrix kIdx m ℝ}
    (hDtilde : IsDtildeMatrix l A b xhat τ M Dtilde) :
    ∀ k i, Optimization.IsBinary (Dtilde k i) := fun k i ↦ by
  obtain ⟨alpha, -, -, hEq⟩ := (isDtildeMatrix_iff.mp hDtilde) k
  rw [hEq i]; exact Optimization.isBinary_ite _

/-- **Biclique feasibility equivalence (`eq:Biclique`)**: for binary `D`, `Clique(D, θ)` holds at
`(v, u)` iff `v, u` are binary, `D` is all-one on `{k | u k = 1} × {i | v i = 1}`, and
`θ K ≤ |{k | u k = 1}|`. -/
theorem isBicliqueFeasible_iff_allOneSubmatrix {kIdx m : Type*} [Fintype kIdx] [Fintype m]
    {D : Matrix kIdx m ℝ} {θ : ℝ} {v : m → ℝ} {u : kIdx → ℝ}
    (hD : ∀ k i, Optimization.IsBinary (D k i)) :
    IsBicliqueFeasible D θ v u ↔
      (∀ i, Optimization.IsBinary (v i)) ∧ (∀ k, Optimization.IsBinary (u k)) ∧
      IsAllOneSubmatrix D
        (@Finset.filter kIdx (fun k ↦ u k = 1) (Classical.decPred _) Finset.univ)
        (@Finset.filter m (fun i ↦ v i = 1) (Classical.decPred _) Finset.univ) ∧
      θ * (Fintype.card kIdx : ℝ) ≤ ((@Finset.filter kIdx (fun k ↦ u k = 1)
        (Classical.decPred _) Finset.univ).card : ℝ) := by
  rw [isBicliqueFeasible_iff]
  refine ⟨fun ⟨hv, hu, hclq, hcard⟩ ↦ ⟨hv, hu, isAllOneSubmatrix_iff.mpr fun k hk i hi ↦ ?_,
      by rwa [← sum_binary_eq_card_filter u hu]⟩,
    fun ⟨hv, hu, hsub, hcard⟩ ↦ ⟨hv, hu, fun k i h0 ↦ ?_,
      by rwa [sum_binary_eq_card_filter u hu]⟩⟩
  · exact (hD k i).eq_one_of_ne_zero fun h0 ↦ by
      linarith [hclq k i h0, (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hi).2]
  · by_cases huk : u k = 1
    · by_cases hvi : v i = 1
      · have h1 := (isAllOneSubmatrix_iff.mp hsub) k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk⟩) i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩); linarith
      · linarith [(hv i).eq_zero_of_ne_one hvi]
    · linarith [(hu k).eq_zero_of_ne_one huk, (hv i).le_one]

/-- Any all-one submatrix `(S, I)` of `D` with `θ K ≤ |S|` induces a feasible `Clique(D, θ)`
solution `(v, u)` with support `(I, S)`. -/
theorem isBicliqueFeasible_of_allOneSubmatrix {kIdx m : Type*} [Fintype kIdx]
    {D : Matrix kIdx m ℝ} {θ : ℝ} {S : Finset kIdx} {I : Finset m}
    (hsub : IsAllOneSubmatrix D S I) (hcard : θ * (Fintype.card kIdx : ℝ) ≤ (S.card : ℝ)) :
    ∃ (v : m → ℝ) (u : kIdx → ℝ),
      IsBicliqueFeasible D θ v u ∧ (∀ i, v i = 1 ↔ i ∈ I) ∧ (∀ k, u k = 1 ↔ k ∈ S) := by
  classical
  let v : m → ℝ := fun i ↦ if i ∈ I then 1 else 0
  let u : kIdx → ℝ := fun k ↦ if k ∈ S then 1 else 0
  refine ⟨v, u, isBicliqueFeasible_iff.mpr ⟨fun _ ↦ Optimization.isBinary_ite _,
    fun _ ↦ Optimization.isBinary_ite _, fun k i h0 ↦ ?_, by simpa [u] using hcard⟩,
    fun i ↦ by simp [v], fun k ↦ by simp [u]⟩
  by_cases hk : k ∈ S <;> by_cases hi : i ∈ I <;> simp only [u, v, hk, hi, ↓reduceIte]
  · linarith [(isAllOneSubmatrix_iff.mp hsub) k hk i hi]
  all_goals norm_num

/-- **Biclique optimality equivalence (`eq:Biclique`)**: for binary `D`, `Clique(D, θ)`
optimality characterizes maximum-column all-one submatrices of `D` with `≥ θ K` rows. -/
theorem isBicliqueOptimal_iff_allOneSubmatrix {kIdx m : Type*} [Fintype kIdx] [Fintype m]
    {D : Matrix kIdx m ℝ} {θ : ℝ} {v : m → ℝ} {u : kIdx → ℝ}
    (hD : ∀ k i, Optimization.IsBinary (D k i)) :
    IsBicliqueOptimal D θ v u ↔
      (∀ i, Optimization.IsBinary (v i)) ∧ (∀ k, Optimization.IsBinary (u k)) ∧
      IsAllOneSubmatrix D
        (@Finset.filter kIdx (fun k ↦ u k = 1) (Classical.decPred _) Finset.univ)
        (@Finset.filter m (fun i ↦ v i = 1) (Classical.decPred _) Finset.univ) ∧
      θ * (Fintype.card kIdx : ℝ) ≤ ((@Finset.filter kIdx (fun k ↦ u k = 1)
        (Classical.decPred _) Finset.univ).card : ℝ) ∧
      ∀ (S' : Finset kIdx) (I' : Finset m),
        IsAllOneSubmatrix D S' I' → θ * (Fintype.card kIdx : ℝ) ≤ (S'.card : ℝ) → I'.card ≤
          (@Finset.filter m (fun i ↦ v i = 1) (Classical.decPred _) Finset.univ).card := by
  classical
  rw [isBicliqueOptimal_iff, isBicliqueFeasible_iff_allOneSubmatrix hD]
  refine ⟨fun ⟨⟨hv, hu, hsub, hcard⟩, hmax⟩ ↦ ⟨hv, hu, hsub, hcard, fun S' I' hsub' hcard' ↦ ?_⟩,
    fun ⟨hv, hu, hsub, hcard, hmax⟩ ↦ ⟨⟨hv, hu, hsub, hcard⟩, fun v' u' hfeas' ↦ ?_⟩⟩
  · obtain ⟨v', u', hfeas', hvI', -⟩ := isBicliqueFeasible_of_allOneSubmatrix hsub' hcard'
    have hle := hmax v' u' hfeas'; have hv' := (isBicliqueFeasible_iff.mp hfeas').1
    rw [sum_binary_eq_card_filter v hv, sum_binary_eq_card_filter v' hv'] at hle
    have hEq : @Finset.filter m (fun i ↦ v' i = 1) (Classical.decPred _) Finset.univ = I' :=
      Finset.ext fun i ↦ by simp [hvI' i]
    rw [hEq] at hle; exact Nat.cast_le.mp hle
  · obtain ⟨hv', -, hsub', hcard'⟩ := (isBicliqueFeasible_iff_allOneSubmatrix hD).mp hfeas'
    rw [sum_binary_eq_card_filter v hv, sum_binary_eq_card_filter v' hv']
    exact Nat.cast_le.mpr (hmax _ _ hsub' hcard')

/-- Existence of an optimal solution to `Clique(D, θ)` whenever `Clique(D, θ)` is feasible. -/
theorem exists_isBicliqueOptimal_of_feasible {kIdx m : Type*} [Fintype kIdx] [Fintype m]
    {D : Matrix kIdx m ℝ} {θ : ℝ} (hfeas : ∃ v u, IsBicliqueFeasible D θ v u) :
    ∃ v u, IsBicliqueOptimal D θ v u := by
  have hP : ∃ v, (∀ i, Optimization.IsBinary (v i)) ∧ ∃ u, IsBicliqueFeasible D θ v u := by
    obtain ⟨v, u, h⟩ := hfeas; exact ⟨v, (isBicliqueFeasible_iff.mp h).1, u, h⟩
  obtain ⟨v, -, ⟨u, hvu⟩, hmax⟩ := exists_max_binary_card _ hP
  exact ⟨v, u, isBicliqueOptimal_iff.mpr ⟨hvu, fun v' u' h' ↦
    hmax v' (isBicliqueFeasible_iff.mp h').1 ⟨u', h'⟩⟩⟩

end BicliqueEquivalence

/-! ### Lemma 4 (`lemma:Alpha_vs_ReducedMIP`), Prop. 11 (`prop:Dtilde-IO`), & Algorithm 3 -/

section AlphaRelaxationAndAlg3

/-- **Lemma 4 (`lemma:Alpha_vs_ReducedMIP`)**: given a feasible `(alpha, eps)` for `(15)` at
`xk` and Big-$M$ bound `(A *ᵥ (xk - eps)) i ≤ b i + M` (Appendix A.2), `v i = 1` if `alpha i = 0`
else `0` yields a feasible `(v, eps)` for reduced MIP `(8)`. -/
theorem isReducedMipFeasible_of_isAlphaLPFeasible {m n : Type*} [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xk : n → ℝ} {τ M : ℝ}
    {alpha : m → ℝ} {eps : n → ℝ} (hfeas : IsAlphaLPFeasible l A b xk τ M alpha eps)
    (hM : ∀ i, (A *ᵥ (xk - eps)) i ≤ b i + M) :
    IsReducedMipFeasible l A b xk τ M (fun i ↦ if alpha i = 0 then 1 else 0) eps := by
  obtain ⟨-, hAb, heps⟩ := isAlphaLPFeasible_iff.mp hfeas
  refine isReducedMipFeasible_iff.mpr
    ⟨fun _ ↦ Optimization.isBinary_ite _, fun i ↦ ⟨(hAb i).1, ?_⟩, heps⟩
  by_cases hi : alpha i = 0
  · have hle := (hAb i).2; rw [hi, mul_zero] at hle; simpa [hi] using hle
  · simpa [hi] using hM i

/-- Every `Dtilde` matrix from LP relaxation `(15)` is a valid `Dbar` matrix for `(8)` for a
sufficiently large Big-$M$ constant `M'`. -/
theorem exists_bigM_isDbarMatrix_of_isDtildeMatrix {m n kIdx : Type*}
    [Finite m] [Fintype n] [Finite kIdx] {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {τ M : ℝ} {Dtilde : Matrix kIdx m ℝ}
    (hDtilde : IsDtildeMatrix l A b xhat τ M Dtilde) :
    ∃ M', IsDbarMatrix l A b xhat τ M' Dtilde := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite kIdx
  have hex : ∀ k : kIdx, ∃ alpha eps, IsAlphaLPFeasible l A b (xhat k) τ M alpha eps ∧
      ∀ i, Dtilde k i = if alpha i = 0 then 1 else 0 := fun k ↦ (isDtildeMatrix_iff.mp hDtilde) k
  let epsOf : kIdx → n → ℝ := fun k ↦ (hex k).choose_spec.choose
  let g : kIdx → m → ℝ := fun k i ↦ max 0 ((A *ᵥ (xhat k - epsOf k)) i - b i)
  refine ⟨∑ k : kIdx, ∑ i : m, g k i, isDbarMatrix_iff.mpr fun k ↦ ⟨epsOf k, ?_⟩⟩
  have hspec := (hex k).choose_spec.choose_spec
  obtain ⟨-, hAb, heps⟩ := isAlphaLPFeasible_iff.mp hspec.1
  refine isReducedMipFeasible_iff.mpr
    ⟨fun i ↦ by rw [hspec.2 i]; exact Optimization.isBinary_ite _, fun i ↦ ⟨(hAb i).1, ?_⟩, heps⟩
  rw [hspec.2 i]
  by_cases hi : (hex k).choose i = 0
  · have hle : (A *ᵥ (xhat k - epsOf k)) i ≤ b i + M * (hex k).choose i := (hAb i).2
    rw [hi, mul_zero] at hle; simpa [hi] using hle
  · have hterm := Finset.single_le_sum (f := fun j : m ↦ g k j)
      (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i)
    have hrow := Finset.single_le_sum (f := fun k' : kIdx ↦ ∑ j : m, g k' j)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Finset.mem_univ k)
    have hsub : (A *ᵥ (xhat k - epsOf k)) i - b i ≤ g k i := le_max_right _ _
    simp only [hi, ↓reduceIte, sub_zero, mul_one]; linarith

/-- Conic-set form of Proposition 11 (`prop:Dtilde-IO`). -/
theorem mem_qioCostSet_of_dtilde_allOneSubmatrix {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {τ M θ : ℝ} {Dtilde : Matrix kIdx m ℝ} {Sbar : Finset kIdx}
    {Ibar : Finset m} {cbar : n → ℝ} (hDtilde : IsDtildeMatrix l A b xhat τ M Dtilde)
    (hAllOne : IsAllOneSubmatrix Dtilde Sbar Ibar)
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ (Sbar.card : ℝ))
    (hc : cbar ∈ conicHullOfSet A (Ibar : Set m)) (hcnorm : ‖WithLp.toLp p cbar‖ = 1) :
    cbar ∈ qioCostSet p l A b xhat τ θ :=
  let ⟨_, hDbar⟩ := exists_bigM_isDbarMatrix_of_isDtildeMatrix hDtilde
  mem_qioCostSet_of_dbar_allOneSubmatrix hDbar hAllOne hcard hc hcnorm

/-- **Proposition 11 (`prop:Dtilde-IO`)**: under `IsNormalizedRows p A` and `Ibar.Nonempty`, any
all-one submatrix `(Sbar, Ibar)` of `Dtilde` with `θ K ≤ |Sbar|` yields a feasible `QIO` solution
`(cbar, epsbar, ybar, Sbar)` with `cbar ∈ conicHullOfSet A (Ibar : Set m)`. -/
theorem exists_qio_of_dtilde_allOneSubmatrix {m n kIdx : Type*}
    [Fintype m] [Fintype n] [Fintype kIdx] {p l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : kIdx → n → ℝ} {τ M θ : ℝ} {Dtilde : Matrix kIdx m ℝ} {Sbar : Finset kIdx}
    {Ibar : Finset m} (hnorm : IsNormalizedRows p A)
    (hDtilde : IsDtildeMatrix l A b xhat τ M Dtilde)
    (hAllOne : IsAllOneSubmatrix Dtilde Sbar Ibar)
    (hcard : θ * (Fintype.card kIdx : ℝ) ≤ (Sbar.card : ℝ)) (hIne : Ibar.Nonempty) :
    ∃ (cbar : n → ℝ) (epsbar : kIdx → n → ℝ) (ybar : m → ℝ),
      IsQIOFeasible p l A b xhat τ θ cbar epsbar ybar Sbar ∧
        cbar ∈ conicHullOfSet A (Ibar : Set m) :=
  let ⟨_, hDbar⟩ := exists_bigM_isDbarMatrix_of_isDtildeMatrix hDtilde
  exists_qio_of_dbar_allOneSubmatrix hnorm hDbar hAllOne hcard hIne

/-- Optimality predicate for weighted LP `(15)` (`alg:Dtilde-alg`, Line 3). -/
def IsAlphaLPOptimal {m n : Type*} [Fintype m] [Fintype n] (l : ENNReal) (A : Matrix m n ℝ)
    (b : m → ℝ) (xk : n → ℝ) (τ M : ℝ) (w alpha : m → ℝ) (eps : n → ℝ) : Prop :=
  IsAlphaLPFeasible l A b xk τ M alpha eps ∧
    ∀ alpha' eps', IsAlphaLPFeasible l A b xk τ M alpha' eps' → w ⬝ᵥ alpha ≤ w ⬝ᵥ alpha'

lemma isAlphaLPOptimal_def {m n : Type*} [Fintype m] [Fintype n] (l : ENNReal) (A : Matrix m n ℝ)
    (b : m → ℝ) (xk : n → ℝ) (τ M : ℝ) (w alpha : m → ℝ) (eps : n → ℝ) :
    IsAlphaLPOptimal l A b xk τ M w alpha eps = (IsAlphaLPFeasible l A b xk τ M alpha eps ∧
      ∀ alpha' eps', IsAlphaLPFeasible l A b xk τ M alpha' eps' →
        w ⬝ᵥ alpha ≤ w ⬝ᵥ alpha') := by rfl

@[simp]
lemma isAlphaLPOptimal_iff {m n : Type*} [Fintype m] [Fintype n] {l : ENNReal} {A : Matrix m n ℝ}
    {b : m → ℝ} {xk : n → ℝ} {τ M : ℝ} {w alpha : m → ℝ} {eps : n → ℝ} :
    IsAlphaLPOptimal l A b xk τ M w alpha eps ↔ (IsAlphaLPFeasible l A b xk τ M alpha eps ∧
      ∀ alpha' eps', IsAlphaLPFeasible l A b xk τ M alpha' eps' →
        w ⬝ᵥ alpha ≤ w ⬝ᵥ alpha') := by rfl

/-- Sequential weight vector `w^k` in Algorithm 3 (`alg:Dtilde-alg`), guarded at `ϑ = 0`. -/
noncomputable def algDtildeWeight {K : ℕ} {m : Type*} [Fintype m] (Dtilde : Matrix (Fin K) m ℝ)
    (k : Fin K) : m → ℝ :=
  if k.1 = 0 then fun _ ↦ 1 else
    let ϑ : m → ℝ := fun i ↦
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ℓ.1 < k.1), Dtilde ℓ i
    if ‖WithLp.toLp 2 ϑ‖ = 0 then (0 : m → ℝ) else (‖WithLp.toLp 2 ϑ‖)⁻¹ • ϑ

lemma algDtildeWeight_def {K : ℕ} {m : Type*} [Fintype m] (Dtilde : Matrix (Fin K) m ℝ)
    (k : Fin K) : algDtildeWeight Dtilde k = if k.1 = 0 then fun _ ↦ 1 else
      let ϑ : m → ℝ := fun i ↦
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ℓ.1 < k.1), Dtilde ℓ i
      if ‖WithLp.toLp 2 ϑ‖ = 0 then (0 : m → ℝ) else (‖WithLp.toLp 2 ϑ‖)⁻¹ • ϑ := by rfl

/-- Condition that `Dtilde` is generated by the weighted LP loop of Algorithm 3. -/
def IsAlgDtildeMatrix {K : ℕ} {m n : Type*} [Fintype m] [Fintype n] (l : ENNReal)
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : Fin K → n → ℝ) (τ M : ℝ)
    (Dtilde : Matrix (Fin K) m ℝ) : Prop :=
  ∀ k : Fin K, ∃ alpha eps, IsAlphaLPOptimal l A b (xhat k) τ M (algDtildeWeight Dtilde k)
    alpha eps ∧ ∀ i, Dtilde k i = if alpha i = 0 then 1 else 0

lemma isAlgDtildeMatrix_def {K : ℕ} {m n : Type*} [Fintype m] [Fintype n] (l : ENNReal)
    (A : Matrix m n ℝ) (b : m → ℝ) (xhat : Fin K → n → ℝ) (τ M : ℝ)
    (Dtilde : Matrix (Fin K) m ℝ) :
    IsAlgDtildeMatrix l A b xhat τ M Dtilde = (∀ k : Fin K, ∃ alpha eps,
      IsAlphaLPOptimal l A b (xhat k) τ M (algDtildeWeight Dtilde k) alpha eps ∧
        ∀ i, Dtilde k i = if alpha i = 0 then 1 else 0) := by rfl

@[simp]
lemma isAlgDtildeMatrix_iff {K : ℕ} {m n : Type*} [Fintype m] [Fintype n] {l : ENNReal}
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ} {τ M : ℝ}
    {Dtilde : Matrix (Fin K) m ℝ} :
    IsAlgDtildeMatrix l A b xhat τ M Dtilde ↔ (∀ k : Fin K, ∃ alpha eps,
      IsAlphaLPOptimal l A b (xhat k) τ M (algDtildeWeight Dtilde k) alpha eps ∧
        ∀ i, Dtilde k i = if alpha i = 0 then 1 else 0) := by rfl

/-- Any matrix `Dtilde` produced by Algorithm 3 (`alg:Dtilde-alg`) satisfies `IsDtildeMatrix`. -/
theorem IsAlgDtildeMatrix.isDtildeMatrix {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ} {τ M : ℝ}
    {Dtilde : Matrix (Fin K) m ℝ} (halg : IsAlgDtildeMatrix l A b xhat τ M Dtilde) :
    IsDtildeMatrix l A b xhat τ M Dtilde := isDtildeMatrix_iff.mpr fun k ↦
  let ⟨alpha, eps, hopt, hD⟩ := (isAlgDtildeMatrix_iff.mp halg) k
  ⟨alpha, eps, (isAlphaLPOptimal_iff.mp hopt).1, hD⟩

/-- **Algorithm 3 (`alg:Dtilde-alg`) soundness**: given `Dtilde` from the weighted LP loop and
optimal `(vStar, uStar)` for `Clique(Dtilde, θ)`, `θ K ≤ |SStar|`, every normalized vector in
`cone({a^i}_{i ∈ IStar})` lies in `qioCostSet`, and under `IsNormalizedRows p A` and
`IStar.Nonempty`, `QIO` admits a feasible `(c, eps, y, SStar)` in that cone. -/
theorem algDtilde_sound {K : ℕ} {m n : Type*} [Fintype m] [Fintype n] {p l : ENNReal}
    {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ} {τ M θ : ℝ}
    {Dtilde : Matrix (Fin K) m ℝ} {vStar : m → ℝ} {uStar : Fin K → ℝ}
    (halg : IsAlgDtildeMatrix l A b xhat τ M Dtilde)
    (hclq : IsBicliqueOptimal Dtilde θ vStar uStar) :
    let SStar : Finset (Fin K) :=
      @Finset.filter (Fin K) (fun k ↦ uStar k = 1) (Classical.decPred _) Finset.univ
    let IStar : Finset m :=
      @Finset.filter m (fun i ↦ vStar i = 1) (Classical.decPred _) Finset.univ
    θ * (K : ℝ) ≤ (SStar.card : ℝ) ∧
      (∀ c ∈ conicHullOfSet A (IStar : Set m), ‖WithLp.toLp p c‖ = 1 →
        c ∈ qioCostSet p l A b xhat τ θ) ∧
      (IsNormalizedRows p A → IStar.Nonempty → ∃ c eps y,
        IsQIOFeasible p l A b xhat τ θ c eps y SStar ∧ c ∈ conicHullOfSet A (IStar : Set m)) := by
  have hDtilde := halg.isDtildeMatrix
  obtain ⟨-, -, hsub, hcard⟩ := (isBicliqueFeasible_iff_allOneSubmatrix
    (isBinary_of_isDtildeMatrix hDtilde)).mp (isBicliqueOptimal_iff.mp hclq).1
  refine ⟨by simpa [Fintype.card_fin] using hcard, fun c hc hcnorm ↦
    mem_qioCostSet_of_dtilde_allOneSubmatrix hDtilde hsub hcard hc hcnorm,
    fun hnorm hIne ↦ exists_qio_of_dtilde_allOneSubmatrix hnorm hDtilde hsub hcard hIne⟩

end AlphaRelaxationAndAlg3

/-! ### Online learning MIP `(17)` (`eq:IO_mipOnline`) and Algorithm 4 (`alg:Online1`) -/

section OnlineLearning

/-- Feasibility predicate for pooled online learning MIP `(17)` (`eq:IO_mipOnline`). -/
def IsOnlineMipFeasible {m n tIdx : Type*} {kIdx : tIdx → Type*} [Fintype n] [Fintype tIdx]
    [∀ t, Fintype (kIdx t)] (l : ENNReal) (A : Matrix m n ℝ) (b : tIdx → m → ℝ)
    (xhat : ∀ t, kIdx t → n → ℝ) (τ : tIdx → ℝ) (θ M1 M2 : ℝ) (v : m → ℝ)
    (u : ∀ t, kIdx t → ℝ) (eps : ∀ t, kIdx t → n → ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (v i)) ∧ (∀ t k, Optimization.IsBinary (u t k)) ∧
    (∀ t i k, b t i ≤ (A *ᵥ (xhat t k - eps t k)) i ∧
      (A *ᵥ (xhat t k - eps t k)) i ≤ b t i + M1 * (1 - v i)) ∧
    (∀ t k, ‖WithLp.toLp l (eps t k)‖ ≤ τ t + M2 * (1 - u t k)) ∧
    θ * (∑ t : tIdx, (Fintype.card (kIdx t) : ℝ)) ≤ ∑ t : tIdx, ∑ k : kIdx t, u t k

lemma isOnlineMipFeasible_def {m n tIdx : Type*} {kIdx : tIdx → Type*} [Fintype n]
    [Fintype tIdx] [∀ t, Fintype (kIdx t)] (l : ENNReal) (A : Matrix m n ℝ) (b : tIdx → m → ℝ)
    (xhat : ∀ t, kIdx t → n → ℝ) (τ : tIdx → ℝ) (θ M1 M2 : ℝ) (v : m → ℝ)
    (u : ∀ t, kIdx t → ℝ) (eps : ∀ t, kIdx t → n → ℝ) :
    IsOnlineMipFeasible l A b xhat τ θ M1 M2 v u eps = ((∀ i, Optimization.IsBinary (v i)) ∧
      (∀ t k, Optimization.IsBinary (u t k)) ∧ (∀ t i k, b t i ≤ (A *ᵥ (xhat t k - eps t k)) i ∧
        (A *ᵥ (xhat t k - eps t k)) i ≤ b t i + M1 * (1 - v i)) ∧
      (∀ t k, ‖WithLp.toLp l (eps t k)‖ ≤ τ t + M2 * (1 - u t k)) ∧
      θ * (∑ t : tIdx, (Fintype.card (kIdx t) : ℝ)) ≤
        ∑ t : tIdx, ∑ k : kIdx t, u t k) := by rfl

@[simp]
lemma isOnlineMipFeasible_iff {m n tIdx : Type*} {kIdx : tIdx → Type*} [Fintype n]
    [Fintype tIdx] [∀ t, Fintype (kIdx t)] {l : ENNReal} {A : Matrix m n ℝ} {b : tIdx → m → ℝ}
    {xhat : ∀ t, kIdx t → n → ℝ} {τ : tIdx → ℝ} {θ M1 M2 : ℝ} {v : m → ℝ}
    {u : ∀ t, kIdx t → ℝ} {eps : ∀ t, kIdx t → n → ℝ} :
    IsOnlineMipFeasible l A b xhat τ θ M1 M2 v u eps ↔ ((∀ i, Optimization.IsBinary (v i)) ∧
      (∀ t k, Optimization.IsBinary (u t k)) ∧ (∀ t i k, b t i ≤ (A *ᵥ (xhat t k - eps t k)) i ∧
        (A *ᵥ (xhat t k - eps t k)) i ≤ b t i + M1 * (1 - v i)) ∧
      (∀ t k, ‖WithLp.toLp l (eps t k)‖ ≤ τ t + M2 * (1 - u t k)) ∧
      θ * (∑ t : tIdx, (Fintype.card (kIdx t) : ℝ)) ≤
        ∑ t : tIdx, ∑ k : kIdx t, u t k) := by rfl

/-- Optimality predicate for pooled online learning MIP `(17)` (`eq:IO_mipOnline`). -/
def IsOnlineMipOptimal {m n tIdx : Type*} {kIdx : tIdx → Type*} [Fintype m] [Fintype n]
    [Fintype tIdx] [∀ t, Fintype (kIdx t)] (l : ENNReal) (A : Matrix m n ℝ) (b : tIdx → m → ℝ)
    (xhat : ∀ t, kIdx t → n → ℝ) (τ : tIdx → ℝ) (θ M1 M2 : ℝ) (v : m → ℝ)
    (u : ∀ t, kIdx t → ℝ) (eps : ∀ t, kIdx t → n → ℝ) : Prop :=
  IsOnlineMipFeasible l A b xhat τ θ M1 M2 v u eps ∧ ∀ v' u' eps',
    IsOnlineMipFeasible l A b xhat τ θ M1 M2 v' u' eps' → ∑ i : m, v' i ≤ ∑ i : m, v i

lemma isOnlineMipOptimal_def {m n tIdx : Type*} {kIdx : tIdx → Type*} [Fintype m] [Fintype n]
    [Fintype tIdx] [∀ t, Fintype (kIdx t)] (l : ENNReal) (A : Matrix m n ℝ) (b : tIdx → m → ℝ)
    (xhat : ∀ t, kIdx t → n → ℝ) (τ : tIdx → ℝ) (θ M1 M2 : ℝ) (v : m → ℝ)
    (u : ∀ t, kIdx t → ℝ) (eps : ∀ t, kIdx t → n → ℝ) :
    IsOnlineMipOptimal l A b xhat τ θ M1 M2 v u eps =
      (IsOnlineMipFeasible l A b xhat τ θ M1 M2 v u eps ∧ ∀ v' u' eps',
        IsOnlineMipFeasible l A b xhat τ θ M1 M2 v' u' eps' →
          ∑ i : m, v' i ≤ ∑ i : m, v i) := by rfl

lemma isOnlineMipOptimal_iff {m n tIdx : Type*} {kIdx : tIdx → Type*} [Fintype m] [Fintype n]
    [Fintype tIdx] [∀ t, Fintype (kIdx t)] {l : ENNReal} {A : Matrix m n ℝ} {b : tIdx → m → ℝ}
    {xhat : ∀ t, kIdx t → n → ℝ} {τ : tIdx → ℝ} {θ M1 M2 : ℝ} {v : m → ℝ}
    {u : ∀ t, kIdx t → ℝ} {eps : ∀ t, kIdx t → n → ℝ} :
    IsOnlineMipOptimal l A b xhat τ θ M1 M2 v u eps ↔
      IsOnlineMipFeasible l A b xhat τ θ M1 M2 v u eps ∧ ∀ v' u' eps',
        IsOnlineMipFeasible l A b xhat τ θ M1 M2 v' u' eps' →
          ∑ i : m, v' i ≤ ∑ i : m, v i := by rfl

/-- Soundness of pooled online MIP `(17)`: any `c ∈ cone({a^i : v_i = 1})` renders every
chosen batch observation `k ∈ S t` (`u t k = 1`) forward-optimal with `‖eps t k‖_ℓ ≤ τ t` and
pooled count `∑ t, |S t| ≥ θ ∑ t, K_t`. -/
theorem isOnlineMipFeasible_sound {m n tIdx : Type*} {kIdx : tIdx → Type*} [Fintype m]
    [Fintype n] [Fintype tIdx] [∀ t, Fintype (kIdx t)] {l : ENNReal} {A : Matrix m n ℝ}
    {b : tIdx → m → ℝ} {xhat : ∀ t, kIdx t → n → ℝ} {τ : tIdx → ℝ} {θ M1 M2 : ℝ} {v : m → ℝ}
    {u : ∀ t, kIdx t → ℝ} {eps : ∀ t, kIdx t → n → ℝ} {c : n → ℝ}
    (hfeas : IsOnlineMipFeasible l A b xhat τ θ M1 M2 v u eps)
    (hc : c ∈ conicHullOfSet A {i | v i = 1}) :
    ∃ y : m → ℝ,
      let S : ∀ t, Finset (kIdx t) := fun t ↦
        @Finset.filter (kIdx t) (fun k ↦ u t k = 1) (Classical.decPred _) Finset.univ
      θ * (∑ t : tIdx, (Fintype.card (kIdx t) : ℝ)) ≤ ∑ t : tIdx, ((S t).card : ℝ) ∧
        ∀ t, ∀ k ∈ S t, IsFreeIneqPrimalOptimal A (b t) c (xhat t k - eps t k) ∧
          IsFreeIneqDualOptimal A (b t) c y ∧
          c ⬝ᵥ (xhat t k - eps t k) = b t ⬝ᵥ y ∧ ‖WithLp.toLp l (eps t k)‖ ≤ τ t := by
  classical
  obtain ⟨hv, hu, hAb, heps, hcard⟩ := isOnlineMipFeasible_iff.mp hfeas
  obtain ⟨y, hy0, hyOut, hyc⟩ := mem_conicHullOfSet_iff.mp hc
  have hsum : ∀ t, ∑ k : kIdx t, u t k = ((@Finset.filter (kIdx t) (fun k ↦ u t k = 1)
      (Classical.decPred _) Finset.univ).card : ℝ) := fun t ↦ sum_binary_eq_card_filter _ (hu t)
  refine ⟨y, by simpa [hsum] using hcard, fun t k hk ↦ ?_⟩
  have hp : IsFreeIneqPrimalFeasible A (b t) (xhat t k - eps t k) := fun i ↦ (hAb t i k).1
  have hcs : ∀ i, ((A *ᵥ (xhat t k - eps t k)) i - b t i) * y i = 0 := fun i ↦ by
    rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
    · simp [hyOut i (by simp [h0])]
    · have hle := (hAb t i k).2; rw [h1, sub_self, mul_zero, add_zero] at hle
      simp [le_antisymm hle (hp i)]
  have htau := heps t k; rw [(Finset.mem_filter.mp hk).2, sub_self, mul_zero, add_zero] at htau
  exact ⟨isFreeIneqPrimalOptimal_of_complementary_slackness hp ⟨hyc, hy0⟩ hcs,
    isFreeIneqDualOptimal_of_complementary_slackness hp ⟨hyc, hy0⟩ hcs,
    (freeIneq_complementary_slackness_iff hp ⟨hyc, hy0⟩).mpr hcs, htau⟩

/-- Weighted `IO_mip` optimality predicate used in Algorithm 4 (`alg:Online1`, Line 4). -/
def IsIOMipWeightedOptimal {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ θ M1 M2 : ℝ)
    (w v : m → ℝ) (u : kIdx → ℝ) (eps : kIdx → n → ℝ) : Prop :=
  IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧
    ∀ v' u' eps', IsIOMipFeasible l A b xhat τ θ M1 M2 v' u' eps' → w ⬝ᵥ v' ≤ w ⬝ᵥ v

lemma isIOMipWeightedOptimal_def {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : kIdx → n → ℝ) (τ θ M1 M2 : ℝ)
    (w v : m → ℝ) (u : kIdx → ℝ) (eps : kIdx → n → ℝ) :
    IsIOMipWeightedOptimal l A b xhat τ θ M1 M2 w v u eps =
      (IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧ ∀ v' u' eps',
        IsIOMipFeasible l A b xhat τ θ M1 M2 v' u' eps' → w ⬝ᵥ v' ≤ w ⬝ᵥ v) := by rfl

@[simp]
lemma isIOMipWeightedOptimal_iff {m n kIdx : Type*} [Fintype m] [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ} {τ θ M1 M2 : ℝ}
    {w v : m → ℝ} {u : kIdx → ℝ} {eps : kIdx → n → ℝ} :
    IsIOMipWeightedOptimal l A b xhat τ θ M1 M2 w v u eps ↔
      IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps ∧ ∀ v' u' eps',
        IsIOMipFeasible l A b xhat τ θ M1 M2 v' u' eps' → w ⬝ᵥ v' ≤ w ⬝ᵥ v := by rfl

/-- Weight update `(1 + v) / ‖1 + v‖_2` in Algorithm 4 (`alg:Online1`, Line 7). -/
noncomputable def algOnline1Weight {m : Type*} [Fintype m] (v : m → ℝ) : m → ℝ :=
  let z : m → ℝ := fun i ↦ 1 + v i
  if ‖WithLp.toLp 2 z‖ = 0 then (0 : m → ℝ) else (‖WithLp.toLp 2 z‖)⁻¹ • z

lemma algOnline1Weight_def {m : Type*} [Fintype m] (v : m → ℝ) :
    algOnline1Weight v = let z : m → ℝ := fun i ↦ 1 + v i
      if ‖WithLp.toLp 2 z‖ = 0 then (0 : m → ℝ) else (‖WithLp.toLp 2 z‖)⁻¹ • z := by rfl

/-- On nonempty `m` with `v ≥ 0`, `algOnline1Weight v` has unit `ℓ_2`-norm. -/
theorem norm_algOnline1Weight_eq_one {m : Type*} [Fintype m] [Nonempty m]
    {v : m → ℝ} (hv : ∀ i, 0 ≤ v i) : ‖WithLp.toLp 2 (algOnline1Weight v)‖ = 1 := by
  let z : m → ℝ := fun i ↦ 1 + v i
  have hz0 : ‖WithLp.toLp 2 z‖ ≠ 0 := fun h0 ↦ by
    have hv0 := congrArg (fun f : PiLp 2 (fun _ : m ↦ ℝ) ↦ f (Classical.arbitrary m))
      (norm_eq_zero.mp h0)
    dsimp [z] at hv0; linarith [hv (Classical.arbitrary m)]
  rw [algOnline1Weight_def]; dsimp only; dsimp only [z] at hz0; simp only [hz0, ↓reduceIte]
  rw [show WithLp.toLp 2 ((‖WithLp.toLp 2 z‖)⁻¹ • z) =
      (‖WithLp.toLp 2 z‖)⁻¹ • WithLp.toLp 2 z from rfl, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hz0]

/-- Batch-biclique soundness for Algorithm 4: an optimal biclique `(vStar, uStar)` of `Dbar`
yields `|T_sel| ≥ θ |tIdx|` and QIO-feasibility of every normalized
`c ∈ cone({a^i}_{i ∈ I_sel})` for every selected batch `t ∈ T_sel`. -/
theorem algOnline1_sound {m n tIdx : Type*} {kIdx : tIdx → Type*} [Fintype m] [Fintype n]
    [Fintype tIdx] [∀ t, Fintype (kIdx t)] {p l : ENNReal} {A : Matrix m n ℝ}
    {b : tIdx → m → ℝ} {xhat : ∀ t, kIdx t → n → ℝ} {τ : tIdx → ℝ} {θ M1 M2 : ℝ}
    {Dbar : Matrix tIdx m ℝ} {vStar : m → ℝ} {uStar : tIdx → ℝ}
    (hDbar : ∀ t, ∃ u eps, IsIOMipFeasible l A (b t) (xhat t) (τ t) θ M1 M2 (Dbar t) u eps)
    (hclq : IsBicliqueOptimal Dbar θ vStar uStar) :
    let T_sel : Finset tIdx :=
      @Finset.filter tIdx (fun t ↦ uStar t = 1) (Classical.decPred _) Finset.univ
    let I_sel : Finset m :=
      @Finset.filter m (fun i ↦ vStar i = 1) (Classical.decPred _) Finset.univ
    θ * (Fintype.card tIdx : ℝ) ≤ (T_sel.card : ℝ) ∧
      (∀ c ∈ conicHullOfSet A (I_sel : Set m), ‖WithLp.toLp p c‖ = 1 →
        ∀ t ∈ T_sel, c ∈ qioCostSet p l A (b t) (xhat t) (τ t) θ) ∧
      (IsNormalizedRows p A → I_sel.Nonempty →
        ∃ c ∈ conicHullOfSet A (I_sel : Set m), ‖WithLp.toLp p c‖ = 1 ∧
          ∀ t ∈ T_sel, c ∈ qioCostSet p l A (b t) (xhat t) (τ t) θ) := by
  classical
  have hDb : ∀ t i, Optimization.IsBinary (Dbar t i) :=
    fun t i ↦ (isIOMipFeasible_iff.mp (hDbar t).choose_spec.choose_spec).1 i
  obtain ⟨-, -, hsub, hcard⟩ :=
    (isBicliqueFeasible_iff_allOneSubmatrix hDb).mp (isBicliqueOptimal_iff.mp hclq).1
  let T_sel : Finset tIdx := Finset.univ.filter fun t ↦ uStar t = 1
  let I_sel : Finset m := Finset.univ.filter fun i ↦ vStar i = 1
  have hqio : ∀ c ∈ conicHullOfSet A (I_sel : Set m), ‖WithLp.toLp p c‖ = 1 →
      ∀ t ∈ T_sel, c ∈ qioCostSet p l A (b t) (xhat t) (τ t) θ := fun c hc hcnorm t ht ↦ by
    obtain ⟨u, eps, hmip⟩ := hDbar t
    obtain ⟨-, hu, hAb, heps, hucard⟩ := isIOMipFeasible_iff.mp hmip
    obtain ⟨y, hy0, hyOut, hyc⟩ := mem_conicHullOfSet_iff.mp hc
    let St : Finset (kIdx t) := Finset.univ.filter fun k ↦ u k = 1
    refine mem_qioCostSet_iff.mpr ⟨eps, y, St, isQIOFeasible_iff.mpr ⟨⟨hyc, hy0⟩,
      fun k _ i ↦ (hAb i k).1, fun k _ ↦ (freeIneq_complementary_slackness_iff
        (fun i ↦ (hAb i k).1) ⟨hyc, hy0⟩).mpr fun i ↦ ?_,
      fun k hk ↦ ?_, by simpa [St, ← sum_binary_eq_card_filter u hu] using hucard, hcnorm⟩⟩
    · by_cases hi : i ∈ I_sel
      · have hle := (hAb i k).2
        rw [(isAllOneSubmatrix_iff.mp hsub) t ht i hi, sub_self, mul_zero, add_zero] at hle
        simp [le_antisymm hle (hAb i k).1]
      · simp [hyOut i hi]
    · have hle := heps k; rwa [(Finset.mem_filter.mp hk).2, sub_self, mul_zero, add_zero] at hle
  refine ⟨hcard, hqio, fun hnorm ⟨i0, hi0⟩ ↦ ⟨A i0, row_mem_conicHullOfSet A hi0,
    (isNormalizedRows_iff.mp hnorm) i0,
    hqio (A i0) (row_mem_conicHullOfSet A hi0) ((isNormalizedRows_iff.mp hnorm) i0)⟩⟩

/-- When a biclique solution `vStar` covers all batches (`uStar t = 1` for all `t`) and
`0 ≤ M1`, `vStar` is feasible for the pooled online MIP `(17)`. -/
theorem algOnline1_isOnlineMipFeasible_of_all_batches {m n tIdx : Type*} {kIdx : tIdx → Type*}
    [Fintype n] [Fintype tIdx] [∀ t, Fintype (kIdx t)] {l : ENNReal} {A : Matrix m n ℝ}
    {b : tIdx → m → ℝ} {xhat : ∀ t, kIdx t → n → ℝ} {τ : tIdx → ℝ} {θ M1 M2 : ℝ}
    {Dbar : Matrix tIdx m ℝ} {vStar : m → ℝ} {uStar : tIdx → ℝ} (hM1 : 0 ≤ M1)
    (hDbar : ∀ t, ∃ u eps, IsIOMipFeasible l A (b t) (xhat t) (τ t) θ M1 M2 (Dbar t) u eps)
    (hclq : IsBicliqueFeasible Dbar θ vStar uStar) (hAll : ∀ t, uStar t = 1) :
    ∃ u eps, IsOnlineMipFeasible l A b xhat τ θ M1 M2 vStar u eps := by
  classical
  have hmip : ∀ t, IsIOMipFeasible l A (b t) (xhat t) (τ t) θ M1 M2 (Dbar t)
      (hDbar t).choose (hDbar t).choose_spec.choose := fun t ↦ (hDbar t).choose_spec.choose_spec
  obtain ⟨hv, -, hZero, -⟩ := isBicliqueFeasible_iff.mp hclq
  refine ⟨_, _, isOnlineMipFeasible_iff.mpr ⟨hv, fun t ↦ (isIOMipFeasible_iff.mp (hmip t)).2.1,
    fun t i k ↦ ?_, fun t k ↦ (isIOMipFeasible_iff.mp (hmip t)).2.2.2.1 k, ?_⟩⟩
  · have hm := isIOMipFeasible_iff.mp (hmip t)
    refine ⟨(hm.2.2.1 i k).1, ?_⟩
    rcases (Optimization.isBinary_iff _).mp (hv i) with hv0 | hv1
    · have hDle : 1 - Dbar t i ≤ 1 := by linarith [(hm.1 i).nonneg]
      have hM : M1 * (1 - Dbar t i) ≤ M1 * (1 - vStar i) := by
        simpa [hv0] using mul_le_mul_of_nonneg_left hDle hM1
      exact (hm.2.2.1 i k).2.trans (add_le_add le_rfl hM)
    · have hDne : Dbar t i ≠ 0 := fun h0 ↦ by linarith [hZero t i h0, hAll t, hv1]
      simpa [hv1, (hm.1 i).eq_one_of_ne_zero hDne] using (hm.2.2.1 i k).2
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ (isIOMipFeasible_iff.mp (hmip t)).2.2.2.2

/-- Full-run soundness of Algorithm 4 (`alg:Online1`): over steps `t : Fin (T + 1)`, the final
biclique `(vSeq (Fin.last T), uSeq (Fin.last T))` selects `≥ θ (T + 1)` batches where every
normalized `c ∈ cone({a^i}_{i ∈ I_sel})` is QIO-feasible, and if `T_sel = Finset.univ` it is
feasible for pooled online MIP `(17)`. -/
theorem algOnline1_run_sound {T : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    {kIdx : Fin (T + 1) → Type*} [∀ t, Fintype (kIdx t)] {p l : ENNReal} {A : Matrix m n ℝ}
    {b : Fin (T + 1) → m → ℝ} {xhat : ∀ t, kIdx t → n → ℝ} {τ : Fin (T + 1) → ℝ}
    {θ M1 M2 : ℝ} {w : Fin (T + 1) → m → ℝ} {Dbar : Matrix (Fin (T + 1)) m ℝ}
    {vSeq : Fin (T + 1) → m → ℝ} {uSeq : ∀ t : Fin (T + 1), Fin (t.1 + 1) → ℝ} (hM1 : 0 ≤ M1)
    (hstep : ∀ t : Fin (T + 1),
      ∃ u eps, IsIOMipWeightedOptimal l A (b t) (xhat t) (τ t) θ M1 M2 (w t) (Dbar t) u eps)
    (hclq : ∀ t : Fin (T + 1),
      IsBicliqueOptimal (fun ℓ : Fin (t.1 + 1) ↦ Dbar ⟨ℓ.1, lt_of_lt_of_le ℓ.2 t.isLt⟩)
        θ (vSeq t) (uSeq t)) :
    let vT := vSeq (Fin.last T); let uT := uSeq (Fin.last T)
    let T_sel : Finset (Fin (T + 1)) :=
      @Finset.filter (Fin (T + 1)) (fun t ↦ uT t = 1) (Classical.decPred _) Finset.univ
    let I_sel : Finset m := @Finset.filter m (fun i ↦ vT i = 1) (Classical.decPred _) Finset.univ
    θ * ((T + 1 : ℕ) : ℝ) ≤ (T_sel.card : ℝ) ∧
      (∀ c ∈ conicHullOfSet A (I_sel : Set m), ‖WithLp.toLp p c‖ = 1 →
        ∀ t ∈ T_sel, c ∈ qioCostSet p l A (b t) (xhat t) (τ t) θ) ∧
      (IsNormalizedRows p A → I_sel.Nonempty →
        ∃ c ∈ conicHullOfSet A (I_sel : Set m), ‖WithLp.toLp p c‖ = 1 ∧
          ∀ t ∈ T_sel, c ∈ qioCostSet p l A (b t) (xhat t) (τ t) θ) ∧
      (T_sel = Finset.univ → ∃ u eps, IsOnlineMipFeasible l A b xhat τ θ M1 M2 vT u eps) := by
  have hDbar : ∀ t : Fin (T + 1),
      ∃ u eps, IsIOMipFeasible l A (b t) (xhat t) (τ t) θ M1 M2 (Dbar t) u eps := fun t ↦
    let ⟨u, eps, h⟩ := hstep t; ⟨u, eps, (isIOMipWeightedOptimal_iff.mp h).1⟩
  have hopt := hclq (Fin.last T)
  change IsBicliqueOptimal Dbar θ (vSeq (Fin.last T)) (uSeq (Fin.last T)) at hopt
  obtain ⟨hc, hq, hn⟩ := algOnline1_sound hDbar hopt
  refine ⟨by simpa [Fintype.card_fin] using hc, hq, hn, fun hEq ↦
    algOnline1_isOnlineMipFeasible_of_all_batches hM1 hDbar (isBicliqueOptimal_iff.mp hopt).1
      fun t ↦ (Finset.mem_filter.mp ((Finset.ext_iff.mp hEq t).mpr (Finset.mem_univ t))).2⟩

end OnlineLearning

/-! ### Non-vacuity witness for biclique, `Dtilde`, and online MIP models -/

section NonVacuity

private def bicliqueBoxA : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![-1, 0], ![0, 1], ![1, 0]]
private def bicliqueBoxb : Fin 4 → ℝ := ![-2, -2, 0, 0]

private lemma bicliqueBoxA_mulVec (x : Fin 2 → ℝ) (i : Fin 4) :
    (bicliqueBoxA *ᵥ x) i = match i with | 0 => -x 1 | 1 => -x 0 | 2 => x 1 | 3 => x 0 := by
  fin_cases i <;> simp [bicliqueBoxA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive and negative non-vacuity witness on `Fin 2 → ℝ` jointly witnessing
`IsNormalizedRows`, `IsDtildeMatrix`, `IsBicliqueOptimal`, `IsOnlineMipFeasible`, and
infeasibility of an invalid column pair. -/
theorem exists_biclique_dtilde_online_witness_fin2 :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (xhat : Fin 2 → Fin 2 → ℝ)
      (D : Matrix (Fin 2) (Fin 4) ℝ) (v : Fin 4 → ℝ) (u : Fin 2 → ℝ),
      IsNormalizedRows ⊤ A ∧ IsDtildeMatrix ⊤ A b xhat 0.5 3 D ∧ IsBicliqueOptimal D 1 v u ∧
      (∃ (uO : ∀ t : Fin 2, (fun _ : Fin 2 ↦ Fin 1) t → ℝ)
         (epsO : ∀ t : Fin 2, (fun _ : Fin 2 ↦ Fin 1) t → Fin 2 → ℝ),
        IsOnlineMipFeasible (kIdx := fun _ : Fin 2 ↦ Fin 1) ⊤ A (fun _ ↦ b)
          (fun t _ ↦ xhat t) (fun _ ↦ 0.5) 1 3 3 v uO epsO) ∧
      ¬ IsBicliqueFeasible D 1 ![1, 1, 0, 0] u := by
  let xhat : Fin 2 → Fin 2 → ℝ := ![ ![2, 2], ![2, 0] ]
  let alpha : Fin 2 → Fin 4 → ℝ := ![![0, 0, 1, 1], ![1, 0, 0, 1]]
  let D : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 1, 0, 0], ![0, 1, 1, 0]]
  let v : Fin 4 → ℝ := ![0, 1, 0, 0]; let u : Fin 2 → ℝ := ![1, 1]
  have hnorm : IsNormalizedRows ⊤ bicliqueBoxA := isNormalizedRows_iff.mpr fun i ↦ by
    rw [PiLp.norm_eq_ciSup]; let idx : Fin 4 → Fin 2 := ![1, 0, 1, 0]
    exact le_antisymm
      (ciSup_le fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [bicliqueBoxA])
      (le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) (idx i)
        (by fin_cases i <;> norm_num [idx, bicliqueBoxA]))
  have hD : IsDtildeMatrix ⊤ bicliqueBoxA bicliqueBoxb xhat 0.5 3 D :=
    isDtildeMatrix_iff.mpr fun k ↦ ⟨alpha k, 0, isAlphaLPFeasible_iff.mpr ⟨fun i ↦ by
        fin_cases k <;> fin_cases i <;> norm_num [alpha], fun i ↦ by
        fin_cases k <;> rw [sub_zero, bicliqueBoxA_mulVec] <;>
          fin_cases i <;> norm_num [bicliqueBoxb, xhat, alpha],
      by simp; norm_num⟩, fun i ↦ by fin_cases k <;> fin_cases i <;> norm_num [D, alpha]⟩
  have hv : ∀ i, Optimization.IsBinary (v i) := fun i ↦ by
    fin_cases i <;> simp [v, Optimization.isBinary_iff]
  have hclq : IsBicliqueOptimal D 1 v u := isBicliqueOptimal_iff.mpr ⟨isBicliqueFeasible_iff.mpr
    ⟨hv, fun k ↦ by fin_cases k <;> simp [u, Optimization.isBinary_iff], fun k i h0 ↦ by
        fin_cases k <;> fin_cases i <;> first | (norm_num [D] at h0; done) | norm_num [u, v],
      by norm_num [u]⟩, fun v' u' h' ↦ by
    obtain ⟨hv', hu', hZero', hcard'⟩ := isBicliqueFeasible_iff.mp h'
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two] at hcard'
    have h02 := hZero' 0 2 (by norm_num [D]); have h03 := hZero' 0 3 (by norm_num [D])
    have h10 := hZero' 1 0 (by norm_num [D]); norm_num [Fin.sum_univ_four, v]
    linarith [(hu' 0).le_one, (hu' 1).le_one, (hv' 0).nonneg, (hv' 1).le_one,
      (hv' 2).nonneg, (hv' 3).nonneg]⟩
  have honl : IsOnlineMipFeasible (kIdx := fun _ : Fin 2 ↦ Fin 1) ⊤ bicliqueBoxA
      (fun _ ↦ bicliqueBoxb) (fun t _ ↦ xhat t) (fun _ ↦ 0.5) 1 3 3 v
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) :=
    isOnlineMipFeasible_iff.mpr ⟨hv, fun _ _ ↦ (Optimization.isBinary_iff _).mpr (Or.inr rfl),
      fun t i _ ↦ by
        fin_cases t <;> rw [sub_zero, bicliqueBoxA_mulVec] <;>
          fin_cases i <;> norm_num [bicliqueBoxb, xhat, v],
      fun _ _ ↦ by simp; norm_num, by norm_num⟩
  have hnot : ¬ IsBicliqueFeasible D 1 ![1, 1, 0, 0] u := fun h ↦ by
    have h10 := (isBicliqueFeasible_iff.mp h).2.2.1 1 0 (by norm_num [D]); norm_num [u] at h10
  exact ⟨bicliqueBoxA, bicliqueBoxb, xhat, D, v, u, hnorm, hD, hclq,
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 0, honl⟩, hnot⟩

end NonVacuity

end Papers.arxiv_1908_02376
