module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Warburton,
"Ulam-Warburton Automaton - Counting Cells with Quadratics", arXiv:1901.10565 (v2),
https://arxiv.org/abs/1901.10565. Original paper copyright (c) 2019 Mike Warburton,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_1901_10565.Automaton
public import Papers.arxiv_1901_10565.Coeff

import Mathlib.Tactic.Positivity

/-!
# Asymptotic Limit Inferior and Limit Superior of the Ulam–Warburton Density Ratio

This module formalizes Section 3 of Warburton (`arXiv:1901.10565v2`), analyzing the normalized
quadratic cell-density ratio
$$\frac{U(n)}{n^2}$$
of the planar Ulam–Warburton cellular automaton under standard Lean axioms.

Along every dyadic ray $n_m(k) = m \cdot 2^k$ ($m \ge 1$), $\frac{U(n_m)}{n_m^2}$ converges as
$k \to \infty$ to the rational leading quadratic coefficient
$\mathrm{ulamQuadLeadCoeff}(m) = \frac{a_m}{m^2} \cdot \frac{4}{3}$, showing that this rational
coefficient dominates the asymptotic ratio. Combining dyadic ray convergence with the uniform
rational bounds on `Papers.arxiv_1901_10565.ulamQuadLeadCoeff`, we establish both in $\mathbb{R}$
(with explicit boundedness and coboundedness guards) and in the complete linear order
$\mathrm{EReal}$:
$$0.9026116569 < \liminf_{n \to \infty} \frac{U(n)}{n^2} < 0.9026116570
  < \limsup_{n \to \infty} \frac{U(n)}{n^2} = \frac{4}{3}.$$

## Main declarations

* `Papers.arxiv_1901_10565.ulamDensityRatio`: the normalized quadratic active-cell ratio
  $\frac{U(n)}{n^2}$ in $\mathbb{R}$, with `ulamDensityRatio_eq_ulamQuadLeadCoeff_sub`,
  `ulamDensityRatio_lt_four_thirds`, `ulamDensityRatio_le_four_thirds`, and explicit filter
  boundedness/coboundedness guards `isBoundedUnder_le_ulamDensityRatio`,
  `isBoundedUnder_ge_ulamDensityRatio`, `isCoboundedUnder_le_ulamDensityRatio`,
  `isCoboundedUnder_ge_ulamDensityRatio`.
* `Papers.arxiv_1901_10565.ulamDensityRatio_ulamDyadicSeq`,
  `Papers.arxiv_1901_10565.tendsto_ulamDensityRatio_ulamDyadicSeq`,
  `Papers.arxiv_1901_10565.tendsto_ulamDensityRatio_two_pow`: convergence of
  $\frac{U(m \cdot 2^k)}{(m \cdot 2^k)^2}$ to the dominant rational quadratic coefficient
  $\frac{a_m}{m^2} \cdot \frac{4}{3}$ as $k \to \infty$, specializing to $\frac{4}{3}$ along $2^k$.
* `Papers.arxiv_1901_10565.limsup_ulamDensityRatio`,
  `Papers.arxiv_1901_10565.liminf_ulamDensityRatio_eq_sInf`: exact characterizations
  $\limsup_{n \to \infty} \frac{U(n)}{n^2} = \frac{4}{3}$ and
  $\liminf_{n \to \infty} \frac{U(n)}{n^2} = \inf_{m \ge 1} \mathrm{ulamQuadLeadCoeff}(m)$
  (accompanied by `nonempty_image_ulamQuadLeadCoeff_Ici_one` and
  `bddBelow_image_ulamQuadLeadCoeff_Ici_one`).
* `Papers.arxiv_1901_10565.lower_bound_lt_liminf_ulamDensityRatio`,
  `Papers.arxiv_1901_10565.liminf_ulamDensityRatio_lt_upper_bound`,
  `Papers.arxiv_1901_10565.natFloor_ten_pow_ten_mul_liminf_ulamDensityRatio`,
  `Papers.arxiv_1901_10565.liminf_ulamDensityRatio_lt_limsup_ulamDensityRatio`,
  `Papers.arxiv_1901_10565.ulamDensityRatio_liminf_limsup_bounds`: unconditional 10-decimal-digit
  certification $0.9026116569\ldots = \liminf_{n \to \infty} \frac{U(n)}{n^2} <
  \limsup_{n \to \infty} \frac{U(n)}{n^2} = \frac{4}{3}$, together with extended-real counterparts
  `ereal_liminf_ulamDensityRatio_eq_coe`, `ereal_limsup_ulamDensityRatio_eq_coe`,
  `ereal_limsup_ulamDensityRatio`, and `ereal_ulamDensityRatio_liminf_limsup_bounds`.

## Source correspondence

* `UWCA_3.tex` / `uwca_4.tex` (`arXiv:1901.10565v2`):
  * Section 3, line 153 — `ulamDensityRatio`, `limsup_ulamDensityRatio`,
    `liminf_ulamDensityRatio_eq_sInf`, `lower_bound_lt_liminf_ulamDensityRatio`,
    `liminf_ulamDensityRatio_lt_upper_bound`,
    `natFloor_ten_pow_ten_mul_liminf_ulamDensityRatio`,
    `liminf_ulamDensityRatio_lt_limsup_ulamDensityRatio`,
    `ulamDensityRatio_liminf_limsup_bounds`,
    `ereal_limsup_ulamDensityRatio`, `ereal_ulamDensityRatio_liminf_limsup_bounds`.
  * Section 3, line 156 — `ulamDensityRatio_eq_ulamQuadLeadCoeff_sub`,
    `ulamDensityRatio_ulamDyadicSeq`, `tendsto_ulamDensityRatio_ulamDyadicSeq`,
    `tendsto_ulamDensityRatio_two_pow`.
-/

public section

namespace Papers.arxiv_1901_10565

/-! ### 1. Normalized quadratic density ratio $\frac{U(n)}{n^2}$ and filter boundedness guards -/

/-- The normalized quadratic cell-density ratio $\frac{U(n)}{n^2}$ of the planar Ulam–Warburton
cellular automaton at generation $n$. -/
noncomputable def ulamDensityRatio (n : ℕ) : ℝ :=
  (ulamTotalCount n : ℝ) / (n : ℝ) ^ 2

/-- Definitional expansion of `Papers.arxiv_1901_10565.ulamDensityRatio`. -/
theorem ulamDensityRatio_def (n : ℕ) :
    ulamDensityRatio n = (ulamTotalCount n : ℝ) / (n : ℝ) ^ 2 := by
  rfl

/-- At generation $n = 0$, `ulamDensityRatio 0` evaluates to `0`. -/
@[simp, grind =]
theorem ulamDensityRatio_zero : ulamDensityRatio 0 = 0 := by
  simp [ulamDensityRatio_def]

/-- At generation $n = 1$, `ulamDensityRatio 1` evaluates to `1`. -/
@[simp, grind =]
theorem ulamDensityRatio_one : ulamDensityRatio 1 = 1 := by
  simp [ulamDensityRatio_def]

/-- For every generation $n$, the density ratio `ulamDensityRatio n` is nonnegative. -/
theorem ulamDensityRatio_nonneg (n : ℕ) : 0 ≤ ulamDensityRatio n := by
  rw [ulamDensityRatio_def]
  positivity

/-- For every positive generation $n \ge 1$, the density ratio $\frac{U(n)}{n^2}$ decomposes into
its rational quadratic leading coefficient minus $\frac{1}{3 n^2}$:
$\frac{U(n)}{n^2} = \mathrm{ulamQuadLeadCoeff}(n) - \frac{1}{3 n^2}$. -/
theorem ulamDensityRatio_eq_ulamQuadLeadCoeff_sub {n : ℕ} (hn : 1 ≤ n) :
    ulamDensityRatio n = (ulamQuadLeadCoeff n : ℝ) - 1 / (3 * (n : ℝ) ^ 2) := by
  have htot := three_mul_ulamTotalCount_add_one hn
  rw [← ulamCoeff_def] at htot
  have htot_r : (3 : ℝ) * (ulamTotalCount n : ℝ) + 1 = 4 * (ulamCoeff n : ℝ) := by
    exact_mod_cast htot
  have hu : (ulamTotalCount n : ℝ) = 4 / 3 * (ulamCoeff n : ℝ) - 1 / 3 := by linarith
  have hlead : (ulamQuadLeadCoeff n : ℝ) = (ulamCoeff n : ℝ) / (n : ℝ) ^ 2 * (4 / 3) := by
    rw [ulamQuadLeadCoeff_def]
    push_cast
    rfl
  have hn_sq_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
  rw [ulamDensityRatio_def, hu, hlead]
  field_simp

/-- For every positive generation $n \ge 1$, the density ratio satisfies the strict upper bound
$\frac{U(n)}{n^2} < \frac{4}{3}$. -/
theorem ulamDensityRatio_lt_four_thirds {n : ℕ} (hn : 1 ≤ n) : ulamDensityRatio n < 4 / 3 := by
  rw [ulamDensityRatio_eq_ulamQuadLeadCoeff_sub hn]
  have hle_q : ulamQuadLeadCoeff n ≤ 4 / 3 := ulamQuadLeadCoeff_le_four_thirds n
  have hle_r : (ulamQuadLeadCoeff n : ℝ) ≤ 4 / 3 := by
    have hcast : (ulamQuadLeadCoeff n : ℝ) ≤ ((4 / 3 : ℚ) : ℝ) := by exact_mod_cast hle_q
    norm_num at hcast
    exact hcast
  have hpos : 0 < 1 / (3 * (n : ℝ) ^ 2) := by positivity
  linarith

/-- For every generation $n \in \mathbb{N}$, `ulamDensityRatio n` is at most $\frac{4}{3}$. -/
theorem ulamDensityRatio_le_four_thirds (n : ℕ) : ulamDensityRatio n ≤ 4 / 3 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [ulamDensityRatio_zero]
    norm_num
  · exact (ulamDensityRatio_lt_four_thirds (by omega)).le

/-- Upper filter-boundedness of `ulamDensityRatio` along `Filter.atTop`. -/
theorem isBoundedUnder_le_ulamDensityRatio :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop ulamDensityRatio :=
  ⟨4 / 3, Filter.eventually_map.mpr (Filter.Eventually.of_forall ulamDensityRatio_le_four_thirds)⟩

/-- Lower filter-boundedness of `ulamDensityRatio` along `Filter.atTop`. -/
theorem isBoundedUnder_ge_ulamDensityRatio :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop ulamDensityRatio :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall ulamDensityRatio_nonneg)⟩

/-- Upper filter-coboundedness of `ulamDensityRatio` along `Filter.atTop`. -/
theorem isCoboundedUnder_le_ulamDensityRatio :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop ulamDensityRatio :=
  isBoundedUnder_ge_ulamDensityRatio.isCobounded_le

/-- Lower filter-coboundedness of `ulamDensityRatio` along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_ulamDensityRatio :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop ulamDensityRatio :=
  isBoundedUnder_le_ulamDensityRatio.isCobounded_ge

/-! ### 2. Dominant rational quadratic coefficient along dyadic rays $n_m = m \cdot 2^k$ -/

/-- For every positive base index $m \ge 1$, the dyadic sequence $k \mapsto m \cdot 2^k$ is
strictly increasing. -/
theorem strictMono_ulamDyadicSeq {m : ℕ} (hm : 1 ≤ m) : StrictMono (ulamDyadicSeq m) := by
  intro a b hab
  simp only [ulamDyadicSeq_def]
  exact (Nat.mul_lt_mul_left (by omega)).mpr (Nat.pow_lt_pow_right (by decide) hab)

/-- Along the dyadic sequence $n_m(k) = m \cdot 2^k$ ($m \ge 1$), the density ratio equals the
$k$-independent rational leading coefficient `ulamQuadLeadCoeff m` minus $\frac{1}{3 n_m(k)^2}$. -/
theorem ulamDensityRatio_ulamDyadicSeq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ulamDensityRatio (ulamDyadicSeq m k) =
      (ulamQuadLeadCoeff m : ℝ) - 1 / (3 * (ulamDyadicSeq m k : ℝ) ^ 2) := by
  rw [ulamDensityRatio_eq_ulamQuadLeadCoeff_sub (ulamDyadicSeq_pos hm k), ulamDyadicSeq_def,
    ulamQuadLeadCoeff_mul_two_pow, ← ulamDyadicSeq_def]

private lemma tendsto_one_div_three_mul_sq :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (3 * (n : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
  have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⌈b⌉₊, fun n hn ↦ (Nat.le_ceil b).trans (by exact_mod_cast hn)⟩
  have hsq : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    simpa only [sq] using Filter.Tendsto.atTop_mul_atTop₀ hnat hnat
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) * (n : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hsq
  have hinv := tendsto_inv_atTop_zero.comp hmul
  simpa only [Function.comp_def, one_div] using hinv

/-- Along every dyadic ray $n_m(k) = m \cdot 2^k$ ($m \ge 1$), the normalized cell density
$\frac{U(n_m(k))}{n_m(k)^2}$ converges as $k \to \infty$ to the rational leading quadratic
coefficient `ulamQuadLeadCoeff m`. -/
theorem tendsto_ulamDensityRatio_ulamDyadicSeq {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun k : ℕ ↦ ulamDensityRatio (ulamDyadicSeq m k)) Filter.atTop
      (nhds (ulamQuadLeadCoeff m : ℝ)) := by
  have herr : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (3 * (ulamDyadicSeq m k : ℝ) ^ 2))
      Filter.atTop (nhds 0) :=
    tendsto_one_div_three_mul_sq.comp (strictMono_ulamDyadicSeq hm).tendsto_atTop
  have hsub := tendsto_const_nhds (x := (ulamQuadLeadCoeff m : ℝ)).sub herr
  simpa only [sub_zero, ← ulamDensityRatio_ulamDyadicSeq hm] using hsub

/-- Along powers of two $2^k$, the normalized cell density $\frac{U(2^k)}{(2^k)^2}$ converges to
$\frac{4}{3}$ as $k \to \infty$. -/
theorem tendsto_ulamDensityRatio_two_pow :
    Filter.Tendsto (fun k : ℕ ↦ ulamDensityRatio (2 ^ k)) Filter.atTop (nhds (4 / 3 : ℝ)) := by
  have h := tendsto_ulamDensityRatio_ulamDyadicSeq (le_rfl : 1 ≤ 1)
  simp only [ulamDyadicSeq_one_left, ulamQuadLeadCoeff_one] at h
  norm_num at h
  exact h

/-! ### 3. Exact limit superior, limit inferior characterization, and 10-digit bounds -/

/-- Exact limit superior of the Ulam–Warburton quadratic cell density:
$\limsup_{n \to \infty} \frac{U(n)}{n^2} = \frac{4}{3}$. -/
theorem limsup_ulamDensityRatio : Filter.limsup ulamDensityRatio Filter.atTop = 4 / 3 := by
  apply le_antisymm
  · exact Filter.limsup_le_of_le isCoboundedUnder_le_ulamDensityRatio
      (Filter.Eventually.of_forall ulamDensityRatio_le_four_thirds)
  · have hmono : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
      fun _ _ hab ↦ Nat.pow_lt_pow_right (by decide) hab
    have hcl : MapClusterPt (4 / 3 : ℝ) Filter.atTop ulamDensityRatio :=
      MapClusterPt.of_comp hmono.tendsto_atTop tendsto_ulamDensityRatio_two_pow.mapClusterPt
    exact hcl.le_limsup isBoundedUnder_le_ulamDensityRatio

/-- Nonemptiness of the set of positive-index rational quadratic leading coefficients in
$\mathbb{R}$. -/
theorem nonempty_image_ulamQuadLeadCoeff_Ici_one :
    ((fun m : ℕ ↦ (ulamQuadLeadCoeff m : ℝ)) '' Set.Ici 1).Nonempty :=
  ⟨(ulamQuadLeadCoeff 1 : ℝ), 1, Set.mem_Ici.mpr le_rfl, rfl⟩

/-- Lower boundedness of the set of positive-index rational quadratic leading coefficients in
$\mathbb{R}$. -/
theorem bddBelow_image_ulamQuadLeadCoeff_Ici_one :
    BddBelow ((fun m : ℕ ↦ (ulamQuadLeadCoeff m : ℝ)) '' Set.Ici 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  have hpos : (0 : ℚ) < ulamQuadLeadCoeff m := ulamQuadLeadCoeff_pos (Set.mem_Ici.mp hm)
  exact Rat.cast_nonneg.mpr hpos.le

private lemma lower_le_sInf_ulamQuadLeadCoeff :
    (902611656901 : ℝ) / 10 ^ 12 ≤
      sInf ((fun m : ℕ ↦ (ulamQuadLeadCoeff m : ℝ)) '' Set.Ici 1) := by
  refine le_csInf nonempty_image_ulamQuadLeadCoeff_Ici_one ?_
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  have hgt : (902611656901 : ℚ) / 10 ^ 12 < ulamQuadLeadCoeff m :=
    ulamQuadLeadCoeff_gt_lower (Set.mem_Ici.mp hm)
  have hgt_r : (((902611656901 : ℚ) / 10 ^ 12 : ℚ) : ℝ) < (ulamQuadLeadCoeff m : ℝ) := by
    exact_mod_cast hgt
  norm_num at hgt_r ⊢
  linarith

/-- Exact characterization of the limit inferior of $\frac{U(n)}{n^2}$ as the infimum of the
rational quadratic leading coefficients over all $m \ge 1$. -/
theorem liminf_ulamDensityRatio_eq_sInf :
    Filter.liminf ulamDensityRatio Filter.atTop =
      sInf ((fun m : ℕ ↦ (ulamQuadLeadCoeff m : ℝ)) '' Set.Ici 1) := by
  set S : Set ℝ := (fun m : ℕ ↦ (ulamQuadLeadCoeff m : ℝ)) '' Set.Ici 1
  apply le_antisymm
  · refine le_csInf nonempty_image_ulamQuadLeadCoeff_Ici_one ?_
    rintro _ ⟨m, hm, rfl⟩
    have hm1 : 1 ≤ m := Set.mem_Ici.mp hm
    have hcl : MapClusterPt (ulamQuadLeadCoeff m : ℝ) Filter.atTop ulamDensityRatio :=
      MapClusterPt.of_comp (strictMono_ulamDyadicSeq hm1).tendsto_atTop
        (tendsto_ulamDensityRatio_ulamDyadicSeq hm1).mapClusterPt
    exact hcl.liminf_le isBoundedUnder_ge_ulamDensityRatio
  · let g : ℕ → ℝ := fun n ↦ sInf S - 1 / (3 * (n : ℝ) ^ 2)
    have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (sInf S)) := by
      simpa only [g, sub_zero] using
        (tendsto_const_nhds (x := sInf S)).sub tendsto_one_div_three_mul_sq
    have hev : ∀ᶠ n in Filter.atTop, g n ≤ ulamDensityRatio n := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      rw [ulamDensityRatio_eq_ulamQuadLeadCoeff_sub hn]
      have hmem : (ulamQuadLeadCoeff n : ℝ) ∈ S := ⟨n, Set.mem_Ici.mpr hn, rfl⟩
      have hle : sInf S ≤ (ulamQuadLeadCoeff n : ℝ) :=
        csInf_le bddBelow_image_ulamQuadLeadCoeff_Ici_one hmem
      dsimp only [g]
      linarith
    calc
      sInf S = Filter.liminf g Filter.atTop := hg_tendsto.liminf_eq.symm
      _ ≤ Filter.liminf ulamDensityRatio Filter.atTop :=
        Filter.liminf_le_liminf hev hg_tendsto.isBoundedUnder_ge
          isCoboundedUnder_ge_ulamDensityRatio

/-- Strict 10-decimal-digit lower bound
$0.9026116569 < \liminf_{n \to \infty} \frac{U(n)}{n^2}$. -/
theorem lower_bound_lt_liminf_ulamDensityRatio :
    (9026116569 : ℝ) / 10 ^ 10 < Filter.liminf ulamDensityRatio Filter.atTop := by
  rw [liminf_ulamDensityRatio_eq_sInf]
  have hstep : (9026116569 : ℝ) / 10 ^ 10 < (902611656901 : ℝ) / 10 ^ 12 := by norm_num
  exact hstep.trans_le lower_le_sInf_ulamQuadLeadCoeff

/-- Strict 10-decimal-digit upper bound
$\liminf_{n \to \infty} \frac{U(n)}{n^2} < 0.9026116570$. -/
theorem liminf_ulamDensityRatio_lt_upper_bound :
    Filter.liminf ulamDensityRatio Filter.atTop < (9026116570 : ℝ) / 10 ^ 10 := by
  rw [liminf_ulamDensityRatio_eq_sInf]
  have hmem : (ulamQuadLeadCoeff ulamMinWitness : ℝ) ∈
      (fun m : ℕ ↦ (ulamQuadLeadCoeff m : ℝ)) '' Set.Ici 1 :=
    ⟨ulamMinWitness, Set.mem_Ici.mpr ulamMinWitness_pos, rfl⟩
  have hle : sInf ((fun m : ℕ ↦ (ulamQuadLeadCoeff m : ℝ)) '' Set.Ici 1) ≤
      (ulamQuadLeadCoeff ulamMinWitness : ℝ) :=
    csInf_le bddBelow_image_ulamQuadLeadCoeff_Ici_one hmem
  have hlt_q := ulamQuadLeadCoeff_ulamMinWitness_lt
  have hlt_r : (ulamQuadLeadCoeff ulamMinWitness : ℝ) <
      (((9026116570 : ℚ) / 10 ^ 10 : ℚ) : ℝ) := by
    exact_mod_cast hlt_q
  norm_num at hlt_r ⊢
  linarith

/-- Exact 10-decimal-place truncation
$\lfloor 10^{10} \liminf_{n \to \infty} \frac{U(n)}{n^2} \rfloor = 9026116569$, certifying the
decimal expansion $0.9026116569\ldots$. -/
theorem natFloor_ten_pow_ten_mul_liminf_ulamDensityRatio :
    ⌊(10 : ℝ) ^ 10 * Filter.liminf ulamDensityRatio Filter.atTop⌋₊ = 9026116569 := by
  have hlo := lower_bound_lt_liminf_ulamDensityRatio
  have hhi := liminf_ulamDensityRatio_lt_upper_bound
  refine (Nat.floor_eq_iff (by linarith)).mpr ⟨?_, ?_⟩
  · norm_num at hlo ⊢
    linarith
  · norm_num at hhi ⊢
    linarith

/-- Strict asymptotic oscillation of the Ulam–Warburton quadratic density ratio:
$\liminf_{n \to \infty} \frac{U(n)}{n^2} < \limsup_{n \to \infty} \frac{U(n)}{n^2}$. -/
theorem liminf_ulamDensityRatio_lt_limsup_ulamDensityRatio :
    Filter.liminf ulamDensityRatio Filter.atTop < Filter.limsup ulamDensityRatio Filter.atTop := by
  rw [limsup_ulamDensityRatio]
  linarith [liminf_ulamDensityRatio_lt_upper_bound]

/-- Complete asymptotic chain for $\frac{U(n)}{n^2}$ in $\mathbb{R}$:
$0.9026116569 < \liminf_{n \to \infty} \frac{U(n)}{n^2} < 0.9026116570$,
$\liminf_{n \to \infty} \frac{U(n)}{n^2} < \limsup_{n \to \infty} \frac{U(n)}{n^2}$, and
$\limsup_{n \to \infty} \frac{U(n)}{n^2} = \frac{4}{3}$. -/
theorem ulamDensityRatio_liminf_limsup_bounds :
    (9026116569 : ℝ) / 10 ^ 10 < Filter.liminf ulamDensityRatio Filter.atTop ∧
      Filter.liminf ulamDensityRatio Filter.atTop < (9026116570 : ℝ) / 10 ^ 10 ∧
      Filter.liminf ulamDensityRatio Filter.atTop < Filter.limsup ulamDensityRatio Filter.atTop ∧
      Filter.limsup ulamDensityRatio Filter.atTop = 4 / 3 :=
  ⟨lower_bound_lt_liminf_ulamDensityRatio,
    liminf_ulamDensityRatio_lt_upper_bound,
    liminf_ulamDensityRatio_lt_limsup_ulamDensityRatio,
    limsup_ulamDensityRatio⟩

/-! ### 4. Extended-real (`EReal`) complete-lattice counterparts -/

/-- Extended-real `Filter.liminf` of `ulamDensityRatio` agrees with the coercion of the real
`Filter.liminf`. -/
theorem ereal_liminf_ulamDensityRatio_eq_coe :
    Filter.liminf (fun n : ℕ ↦ (ulamDensityRatio n : EReal)) Filter.atTop =
      ((Filter.liminf ulamDensityRatio Filter.atTop : ℝ) : EReal) :=
  (EReal.coe_strictMono.monotone.map_liminf_of_continuousAt ulamDensityRatio
    continuous_coe_real_ereal.continuousAt
    isCoboundedUnder_ge_ulamDensityRatio
    isBoundedUnder_ge_ulamDensityRatio).symm

/-- Extended-real `Filter.limsup` of `ulamDensityRatio` agrees with the coercion of the real
`Filter.limsup`. -/
theorem ereal_limsup_ulamDensityRatio_eq_coe :
    Filter.limsup (fun n : ℕ ↦ (ulamDensityRatio n : EReal)) Filter.atTop =
      ((Filter.limsup ulamDensityRatio Filter.atTop : ℝ) : EReal) :=
  (EReal.coe_strictMono.monotone.map_limsup_of_continuousAt ulamDensityRatio
    continuous_coe_real_ereal.continuousAt
    isBoundedUnder_le_ulamDensityRatio
    isCoboundedUnder_le_ulamDensityRatio).symm

/-- Exact extended-real limit superior
$\limsup_{n \to \infty} \frac{U(n)}{n^2} = \frac{4}{3}$ in `EReal` (without conditional-lattice
boundedness side conditions). -/
theorem ereal_limsup_ulamDensityRatio :
    Filter.limsup (fun n : ℕ ↦ (ulamDensityRatio n : EReal)) Filter.atTop = 4 / 3 := by
  rw [ereal_limsup_ulamDensityRatio_eq_coe, limsup_ulamDensityRatio, EReal.coe_div]
  rfl

/-- Complete asymptotic chain for $\frac{U(n)}{n^2}$ in the complete linear order `EReal`. -/
theorem ereal_ulamDensityRatio_liminf_limsup_bounds :
    (9026116569 : EReal) / 10 ^ 10 <
        Filter.liminf (fun n : ℕ ↦ (ulamDensityRatio n : EReal)) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (ulamDensityRatio n : EReal)) Filter.atTop <
        (9026116570 : EReal) / 10 ^ 10 ∧
      Filter.liminf (fun n : ℕ ↦ (ulamDensityRatio n : EReal)) Filter.atTop <
        Filter.limsup (fun n : ℕ ↦ (ulamDensityRatio n : EReal)) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (ulamDensityRatio n : EReal)) Filter.atTop = 4 / 3 := by
  have h1 : ((9026116569 / 10 ^ 10 : ℝ) : EReal) = (9026116569 : EReal) / 10 ^ 10 := by
    rw [EReal.coe_div, EReal.coe_pow]
    rfl
  have h2 : ((9026116570 / 10 ^ 10 : ℝ) : EReal) = (9026116570 : EReal) / 10 ^ 10 := by
    rw [EReal.coe_div, EReal.coe_pow]
    rfl
  rw [ereal_liminf_ulamDensityRatio_eq_coe, ereal_limsup_ulamDensityRatio_eq_coe]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]
    exact EReal.coe_lt_coe_iff.mpr lower_bound_lt_liminf_ulamDensityRatio
  · rw [← h2]
    exact EReal.coe_lt_coe_iff.mpr liminf_ulamDensityRatio_lt_upper_bound
  · exact EReal.coe_lt_coe_iff.mpr liminf_ulamDensityRatio_lt_limsup_ulamDensityRatio
  · rw [limsup_ulamDensityRatio, EReal.coe_div]
    rfl

end Papers.arxiv_1901_10565
