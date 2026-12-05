module

public import Papers.arxiv_1906_08447.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Malen, Érika Roldán, "Polyiamonds
   Attaining Extremal Topological Properties, Part II", arXiv:1906.08447,
   https://arxiv.org/abs/1906.08447. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Topological Isoperimetric Inequality and Minimum-Perimeter Step Bounds

This module proves the preliminary minimum-perimeter step and growth bounds, the topological
isoperimetric inequality $h \le M(n, h)$, monotonicity of $M(n, h)$ in $n$, the minimality
criterion for $g_\triangle(h)$, and the exact evaluations of $p_{\min}$ and $M$ on the
benchmark sequences $h_k$ and $n_k$ from Greg Malen and Érika Roldán, *Polyiamonds Attaining
Extremal Topological Properties, Part I* (`arXiv:1906.08447`).

## Main declarations
- `Papers.arxiv_1906_08447.polyiamondMinPerimeter_succ_eq_add_or_sub`,
  `Papers.arxiv_1906_08447.polyiamondMinPerimeter_add_le`,
  `Papers.arxiv_1906_08447.polyiamondMinPerimeter_sub_one_le_add`,
  `Papers.arxiv_1906_08447.polyiamondMinPerimeter_le_add_of_succ_eq_add_one`,
  `Papers.arxiv_1906_08447.lemma_jumpspmin`: one-step $\pm 1$ increments and growth bounds for
  $p_{\min}(n)$.
- `Papers.arxiv_1906_08447.numHoles_le_upperBoundM`,
  `Papers.arxiv_1906_08447.lemma_LTupperbound`: topological isoperimetric inequality
  $h \le M(n, h)$ for every $n$-iamond with $h$ holes.
- `Papers.arxiv_1906_08447.upperBoundM_mono_left`: monotonicity $M(n_1, h) \le M(n_2, h)$ for
  $1 \le n_1 \le n_2$.
- `Papers.arxiv_1906_08447.not_exists_isNiamond_of_upperBoundM_lt`,
  `Papers.arxiv_1906_08447.minTiles_eq_of_isLeast_upperBoundM`,
  `Papers.arxiv_1906_08447.minTiles_eq_of_upperBoundM_eq_and_pred_lt`: nonexistence when
  $M(n, h) < h$ and exact characterization of $g_\triangle(h)$ via the least $n \ge 1$ with
  $M(n, h) = h$.
- `Papers.arxiv_1906_08447.polyiamondMinPerimeter_six_mul_sq_sub_two`,
  `Papers.arxiv_1906_08447.polyiamondMinPerimeter_six_mul_sq_sub_three`,
  `Papers.arxiv_1906_08447.upperBoundM_tileSeq_holeSeq`,
  `Papers.arxiv_1906_08447.upperBoundM_tileSeq_sub_one_lt`,
  `Papers.arxiv_1906_08447.isLeast_upperBoundM_tileSeq`: exact evaluations $M(n_k, h_k) = h_k$
  and $M(n_k - 1, h_k) < h_k$ for the spiral benchmark sequences.

## Source correspondence
- `main.tex`: Section 2 and Section 3 (computation in the
  proof of ).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1906_08447

open Combinatorics.Grid

section MinPerimeterStepBounds

private noncomputable def halfAddSqrt (n : ℕ) : ℝ :=
  ((n : ℝ) + Real.sqrt (6 * (n : ℝ))) / 2

private noncomputable def ceilHalf (n : ℕ) : ℕ :=
  ⌈halfAddSqrt n⌉₊

private lemma halfAddSqrt_nonneg (n : ℕ) : 0 ≤ halfAddSqrt n := by
  dsimp [halfAddSqrt]
  positivity

private lemma le_two_mul_ceilHalf (n : ℕ) : n ≤ 2 * ceilHalf n := by
  rw [← @Nat.cast_le ℝ]
  push_cast
  have hs := Real.sqrt_nonneg (6 * (n : ℝ))
  have hc : halfAddSqrt n ≤ (ceilHalf n : ℝ) := Nat.le_ceil _
  dsimp [halfAddSqrt] at hc
  linarith

private lemma ceil_add_nat_le_ceil {x y : ℝ} {m : ℕ} (hx : 0 ≤ x)
    (hxy : x + (m : ℝ) ≤ y) : ⌈x⌉₊ + m ≤ ⌈y⌉₊ := by
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have h2 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have h3 : ((⌈x⌉₊ + m : ℕ) : ℝ) < ((⌈y⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h4 : ⌈x⌉₊ + m < ⌈y⌉₊ + 1 := Nat.cast_lt.mp h3
  omega

private lemma halfAddSqrt_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    halfAddSqrt n₁ ≤ halfAddSqrt n₂ := by
  dsimp [halfAddSqrt]
  have hs : Real.sqrt (6 * (n₁ : ℝ)) ≤ Real.sqrt (6 * (n₂ : ℝ)) := by
    apply Real.sqrt_le_sqrt
    have h1 : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr h
    linarith
  have h1 : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr h
  linarith

private lemma halfAddSqrt_add_nat_le (n m : ℕ) :
    halfAddSqrt n + (m : ℝ) ≤ halfAddSqrt (n + 2 * m) := by
  dsimp [halfAddSqrt]
  have hs : Real.sqrt (6 * (n : ℝ)) ≤ Real.sqrt (6 * ((n + 2 * m : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  push_cast at hs ⊢
  linarith

private lemma ceilHalf_add_le {n k : ℕ} : ceilHalf n + k / 2 ≤ ceilHalf (n + k) :=
  ceil_add_nat_le_ceil (halfAddSqrt_nonneg n)
    ((halfAddSqrt_add_nat_le n (k / 2)).trans (halfAddSqrt_mono (by omega)))

private lemma ceilHalf_succ_cases {n : ℕ} (hn : 2 ≤ n) :
    ceilHalf (n + 1) = ceilHalf n + 1 ∨ ceilHalf (n + 1) = ceilHalf n := by
  have hle : ceilHalf n ≤ ceilHalf (n + 1) :=
    Nat.ceil_mono (halfAddSqrt_mono (Nat.le_succ n))
  have hlt_sq : (5 / 2 : ℝ) < Real.sqrt (6 * (n : ℝ)) := by
    have hs := Real.sqrt_nonneg (6 * (n : ℝ))
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6 * (n : ℝ))
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hsqrt_le : Real.sqrt (6 * ((n + 1 : ℕ) : ℝ)) ≤ Real.sqrt (6 * (n : ℝ)) + 1 := by
    have hs0 := Real.sqrt_nonneg (6 * (n : ℝ))
    have hs1 := Real.sqrt_nonneg (6 * ((n + 1 : ℕ) : ℝ))
    have hsq0 := Real.sq_sqrt (by positivity : 0 ≤ 6 * (n : ℝ))
    have hsq1 := Real.sq_sqrt (by positivity : 0 ≤ 6 * ((n + 1 : ℕ) : ℝ))
    push_cast at hs1 hsq1 ⊢
    nlinarith
  have hstep : halfAddSqrt (n + 1) ≤ ((ceilHalf n + 1 : ℕ) : ℝ) := by
    have hc : halfAddSqrt n ≤ (ceilHalf n : ℝ) := Nat.le_ceil _
    dsimp [halfAddSqrt] at hc ⊢
    push_cast at hsqrt_le ⊢
    linarith
  have hle1 : ceilHalf (n + 1) ≤ ceilHalf n + 1 := Nat.ceil_le.mpr hstep
  omega

/-- For every $n \ge 1$, $p_{\min}(n + 1) = p_{\min}(n) + 1$ or
$p_{\min}(n + 1) = p_{\min}(n) - 1$. -/
theorem polyiamondMinPerimeter_succ_eq_add_or_sub {n : ℕ} (hn : 1 ≤ n) :
    polyiamondMinPerimeter (n + 1) = polyiamondMinPerimeter n + 1 ∨
      polyiamondMinPerimeter (n + 1) = polyiamondMinPerimeter n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · left
    simp
  · have hcases := ceilHalf_succ_cases hn2
    have h1 := le_two_mul_ceilHalf n
    have h2 := le_two_mul_ceilHalf (n + 1)
    have h3 := three_le_polyiamondMinPerimeter hn
    rw [polyiamondMinPerimeter_def, polyiamondMinPerimeter_def]
    change 2 * ceilHalf (n + 1) - (n + 1) = 2 * ceilHalf n - n + 1 ∨
      2 * ceilHalf (n + 1) - (n + 1) = 2 * ceilHalf n - n - 1
    rcases hcases with heq | heq
    · left; omega
    · right; omega

/-- For every $n \ge 1$ and $k \in \mathbb{N}$,
$p_{\min}(n + k) \le p_{\min}(n) + k$. -/
theorem polyiamondMinPerimeter_add_le {n k : ℕ} (hn : 1 ≤ n) :
    polyiamondMinPerimeter (n + k) ≤ polyiamondMinPerimeter n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := polyiamondMinPerimeter_succ_eq_add_or_sub (by omega : 1 ≤ n + k)
    rw [← Nat.add_assoc]
    rcases hstep with hplus | hminus <;> omega

/-- For every $n \ge 1$ and $k \ge 1$,
$p_{\min}(n) - 1 \le p_{\min}(n + k)$. -/
theorem polyiamondMinPerimeter_sub_one_le_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    polyiamondMinPerimeter n - 1 ≤ polyiamondMinPerimeter (n + k) := by
  by_cases hn0 : n = 0
  · exact absurd hn (by omega)
  · by_cases hk0 : k = 0
    · exact absurd hk (by omega)
    · have h1 := le_two_mul_ceilHalf n
      have h2 := le_two_mul_ceilHalf (n + k)
      have hc : ceilHalf n + k / 2 ≤ ceilHalf (n + k) := ceilHalf_add_le
      rw [polyiamondMinPerimeter_def, polyiamondMinPerimeter_def]
      change 2 * ceilHalf n - n - 1 ≤ 2 * ceilHalf (n + k) - (n + k)
      omega

/-- If $n \ge 1$, $k \ge 1$, and $p_{\min}(n + 1) = p_{\min}(n) + 1$, then
$p_{\min}(n) \le p_{\min}(n + k)$. -/
theorem polyiamondMinPerimeter_le_add_of_succ_eq_add_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hstep : polyiamondMinPerimeter (n + 1) = polyiamondMinPerimeter n + 1) :
    polyiamondMinPerimeter n ≤ polyiamondMinPerimeter (n + k) := by
  by_cases hn0 : n = 0
  · exact absurd hn (by omega)
  · by_cases hk0 : k = 0
    · exact absurd hk (by omega)
    · have h1 := le_two_mul_ceilHalf n
      have h2 := le_two_mul_ceilHalf (n + 1)
      have h3 := le_two_mul_ceilHalf (n + k)
      rw [polyiamondMinPerimeter_def, polyiamondMinPerimeter_def] at hstep
      have hceil_step : ceilHalf (n + 1) = ceilHalf n + 1 := by
        change 2 * ceilHalf (n + 1) - (n + 1) = 2 * ceilHalf n - n + 1 at hstep
        omega
      have hgt : (ceilHalf n : ℝ) < halfAddSqrt (n + 1) := by
        by_contra hle
        push Not at hle
        have hceil_le : ceilHalf (n + 1) ≤ ceilHalf n := Nat.ceil_le.mpr hle
        omega
      rw [polyiamondMinPerimeter_def, polyiamondMinPerimeter_def]
      change 2 * ceilHalf n - n ≤ 2 * ceilHalf (n + k) - (n + k)
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hc : ceilHalf n + m ≤ ceilHalf (n + 2 * m) := by
          have := ceilHalf_add_le (n := n) (k := 2 * m)
          simpa using this
        omega
      · have hlt_m : ((ceilHalf n + m : ℕ) : ℝ) < halfAddSqrt (n + (2 * m + 1)) := by
          have hadd : halfAddSqrt (n + 1) + (m : ℝ) ≤ halfAddSqrt ((n + 1) + 2 * m) :=
            halfAddSqrt_add_nat_le (n + 1) m
          have heq : n + (2 * m + 1) = (n + 1) + 2 * m := by omega
          rw [heq]
          push_cast
          linarith
        have hceil_lt : ceilHalf n + m < ceilHalf (n + (2 * m + 1)) := Nat.lt_ceil.mpr hlt_m
        omega

/-- Bundled step and growth properties of $p_{\min}$: for every $n \ge 1$,
$p_{\min}(n + 1) = p_{\min}(n) \pm 1$, and for all $k \ge 1$,
$p_{\min}(n) - 1 \le p_{\min}(n + k) \le p_{\min}(n) + k$, with $p_{\min}(n) \le p_{\min}(n + k)$
whenever $p_{\min}(n + 1) = p_{\min}(n) + 1$. -/
theorem lemma_jumpspmin {n : ℕ} (hn : 1 ≤ n) :
    (polyiamondMinPerimeter (n + 1) = polyiamondMinPerimeter n + 1 ∨
      polyiamondMinPerimeter (n + 1) = polyiamondMinPerimeter n - 1) ∧
    ∀ k ≥ 1, polyiamondMinPerimeter n - 1 ≤ polyiamondMinPerimeter (n + k) ∧
      polyiamondMinPerimeter (n + k) ≤ polyiamondMinPerimeter n + k ∧
      (polyiamondMinPerimeter (n + 1) = polyiamondMinPerimeter n + 1 →
        polyiamondMinPerimeter n ≤ polyiamondMinPerimeter (n + k)) :=
  ⟨polyiamondMinPerimeter_succ_eq_add_or_sub hn, fun _ hk ↦
    ⟨polyiamondMinPerimeter_sub_one_le_add hn hk,
      polyiamondMinPerimeter_add_le hn,
      fun hstep ↦ polyiamondMinPerimeter_le_add_of_succ_eq_add_one hn hk hstep⟩⟩

end MinPerimeterStepBounds

section IsoperimetricInequality

/-- **Topological isoperimetric inequality**: every $n$-iamond $A$ with $h$ holes satisfies
$h \le M(n, h)$. -/
theorem numHoles_le_upperBoundM {n h : ℕ} {A : Finset TriTile}
    (hA : IsNiamond n A) (hh : polyiamondNumHoles A = h) : (h : ℚ) ≤ upperBoundM n h := by
  have hn : 1 ≤ n := hA.pos
  have hcard : A.card = n := hA.card_eq
  have hhand := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter A
  rw [hcard] at hhand
  have hperim := polyiamondPerimeter_eq_outer_add_hole A
  have hb_min : minInternalEdges n ≤ polyiamondInternalEdges A := by
    rw [minInternalEdges_eq hn, ← hcard]
    exact card_sub_one_le_polyiamondInternalEdges hA.isPolyiamond
  have hle_tiles : h ≤ (polyiamondHoleTiles A).card := by
    rw [← hh]
    exact polyiamondNumHoles_le_card_holeTiles A
  let j := (polyiamondHoleTiles A).card - h
  have hfilled_card : (filledPolyiamond A).card = n + h + j := by
    rw [card_filledPolyiamond, ← card_polyiamondHoleTiles_eq_sum, hcard]
    omega
  have hout_min : polyiamondMinPerimeter (n + h + j) ≤ polyiamondOuterPerimeter A := by
    rw [polyiamondOuterPerimeter_eq_filled, ← hfilled_card]
    exact polyiamondMinPerimeter_le_polyiamondPerimeter (filledPolyiamond A)
  have h3h : 3 * h ≤ polyiamondHolePerimeter A := by
    rw [← hh]
    exact three_mul_polyiamondNumHoles_le_holePerimeter A
  let i := polyiamondHolePerimeter A - 3 * h
  have hpmin_step : polyiamondMinPerimeter (n + h) ≤ polyiamondMinPerimeter (n + h + j) + i := by
    by_cases hj0 : j = 0
    · rw [hj0, add_zero]
      omega
    · have hj1 : 1 ≤ j := by omega
      have hcard_lt : (polyiamondHoles A).card < ∑ H ∈ polyiamondHoles A, H.card := by
        have hsum := card_polyiamondHoleTiles_eq_sum A
        have hh' : h = (polyiamondHoles A).card := by rw [← hh, polyiamondNumHoles_def]
        omega
      have hex_big : ∃ H₀ ∈ polyiamondHoles A, 2 ≤ H₀.card := by
        by_contra hno
        push Not at hno
        have hle : ∑ H ∈ polyiamondHoles A, H.card ≤ ∑ _H ∈ polyiamondHoles A, 1 :=
          Finset.sum_le_sum fun H hH ↦ Nat.lt_succ_iff.mp (hno H hH)
        rw [Finset.sum_const, smul_eq_mul, mul_one] at hle
        omega
      obtain ⟨H₀, hH₀, hH₀_card⟩ := hex_big
      have hP₀ : 4 ≤ polyiamondPerimeter H₀ := four_le_polyiamondPerimeter hH₀_card
      have hP_rest : 3 * ((polyiamondHoles A).erase H₀).card ≤
          ∑ H ∈ (polyiamondHoles A).erase H₀, polyiamondPerimeter H := by
        calc 3 * ((polyiamondHoles A).erase H₀).card
            = ∑ _H ∈ (polyiamondHoles A).erase H₀, 3 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ H ∈ (polyiamondHoles A).erase H₀, polyiamondPerimeter H := by
              refine Finset.sum_le_sum fun H hH ↦ ?_
              exact three_le_polyiamondPerimeter
                (isPolyiamond_of_mem_polyiamondHoles (Finset.mem_of_mem_erase hH)).nonempty
      have hsum_perim := Finset.add_sum_erase (polyiamondHoles A) polyiamondPerimeter hH₀
      have hcard_erase := Finset.card_erase_of_mem hH₀
      have hpos_holes : 1 ≤ (polyiamondHoles A).card := Finset.card_pos.mpr ⟨H₀, hH₀⟩
      rw [← polyiamondHolePerimeter_eq_sum] at hsum_perim
      have hnum_eq : (polyiamondHoles A).card = h := by rw [← hh, polyiamondNumHoles_def]
      have hi1 : 1 ≤ i := by
        dsimp [i]
        omega
      have hjump := polyiamondMinPerimeter_sub_one_le_add (by omega : 1 ≤ n + h) hj1
      omega
  have hnat : 3 * h + polyiamondMinPerimeter (n + h) + 2 * minInternalEdges n ≤ 3 * n := by
    omega
  have hq : 3 * (h : ℚ) + (polyiamondMinPerimeter (n + h) : ℚ) + 2 * (minInternalEdges n : ℚ) ≤
      3 * (n : ℚ) := by
    exact_mod_cast hnat
  rw [upperBoundM_def]
  linarith

/-- Existential form of the topological isoperimetric inequality: if there exists an $n$-iamond
with $h$ holes, then $h \le M(n, h)$. -/
theorem lemma_LTupperbound {n h : ℕ}
    (hex : ∃ A : Finset TriTile, IsNiamond n A ∧ polyiamondNumHoles A = h) :
    (h : ℚ) ≤ upperBoundM n h := by
  obtain ⟨A, hA, hh⟩ := hex
  exact numHoles_le_upperBoundM hA hh

/-- For every $h \in \mathbb{N}$, $M(n, h)$ is nondecreasing in $n \ge 1$. -/
theorem upperBoundM_mono_left {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) (h : ℕ) :
    upperBoundM n₁ h ≤ upperBoundM n₂ h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hn₂ : 1 ≤ n₁ + k := by omega
  rw [upperBoundM_eq hn₁ h, upperBoundM_eq hn₂ h]
  have hjump : polyiamondMinPerimeter (n₁ + h + k) ≤ polyiamondMinPerimeter (n₁ + h) + k :=
    polyiamondMinPerimeter_add_le (by omega : 1 ≤ n₁ + h)
  have hjump' : polyiamondMinPerimeter (n₁ + k + h) ≤ polyiamondMinPerimeter (n₁ + h) + k := by
    simpa [Nat.add_right_comm] using hjump
  have hq : (polyiamondMinPerimeter (n₁ + k + h) : ℚ) ≤
      (polyiamondMinPerimeter (n₁ + h) : ℚ) + (k : ℚ) := by
    exact_mod_cast hjump'
  push_cast
  linarith

/-- If $M(n, h) < h$, then no $n$-iamond can have $h$ holes. -/
theorem not_exists_isNiamond_of_upperBoundM_lt {n h : ℕ} (hlt : upperBoundM n h < (h : ℚ)) :
    ¬ ∃ A : Finset TriTile, IsNiamond n A ∧ polyiamondNumHoles A = h :=
  fun hex ↦ not_le_of_gt hlt (lemma_LTupperbound hex)

/-- If an $n$-iamond with $h$ holes exists and $n$ is the least positive integer satisfying
$M(n, h) = h$, then $g_\triangle(h) = n$. -/
theorem minTiles_eq_of_isLeast_upperBoundM {n h : ℕ} (hn : 1 ≤ n)
    (hex : ∃ A : Finset TriTile, IsNiamond n A ∧ polyiamondNumHoles A = h)
    (hmin : IsLeast {m : ℕ | 1 ≤ m ∧ upperBoundM m h = (h : ℚ)} n) : minTiles h = n := by
  by_cases hn0 : n = 0
  · exact absurd hn (by omega)
  · apply le_antisymm
    · obtain ⟨A, hA, hh⟩ := hex
      exact (isLeast_minTiles h).2 ⟨A, ⟨hA.isPolyiamond, hh⟩, hA.card_eq⟩
    · obtain ⟨B, ⟨hB, hhB⟩, hcardB⟩ := (isLeast_minTiles h).1
      have hBpos : 1 ≤ minTiles h := hcardB ▸ hB.one_le_card
      by_contra hlt
      push Not at hlt
      have hle_B : (h : ℚ) ≤ upperBoundM (minTiles h) h :=
        numHoles_le_upperBoundM ⟨hB, hcardB⟩ hhB
      have hmono : upperBoundM (minTiles h) h ≤ upperBoundM n h :=
        upperBoundM_mono_left hBpos (by omega) h
      have hB_eq : upperBoundM (minTiles h) h = (h : ℚ) :=
        le_antisymm (hmono.trans hmin.1.2.le) hle_B
      have hn_le : n ≤ minTiles h := hmin.2 ⟨hBpos, hB_eq⟩
      omega

/-- Convenience criterion for $g_\triangle(h) = n$ when $n \ge 2$, an $n$-iamond with $h$ holes
exists, $M(n, h) = h$, and $M(n - 1, h) < h$. -/
theorem minTiles_eq_of_upperBoundM_eq_and_pred_lt {n h : ℕ} (hn : 2 ≤ n)
    (hex : ∃ A : Finset TriTile, IsNiamond n A ∧ polyiamondNumHoles A = h)
    (heq : upperBoundM n h = (h : ℚ)) (hlt : upperBoundM (n - 1) h < (h : ℚ)) :
    minTiles h = n := by
  refine minTiles_eq_of_isLeast_upperBoundM (by omega) hex ⟨⟨by omega, heq⟩, ?_⟩
  rintro m ⟨hm1, hmeq⟩
  by_contra hm_lt
  push Not at hm_lt
  have hm_le : m ≤ n - 1 := by omega
  have hmono : upperBoundM m h ≤ upperBoundM (n - 1) h := upperBoundM_mono_left hm1 hm_le h
  linarith

end IsoperimetricInequality

section BenchmarkEvaluations

private lemma sqrt_six_mul_gt {n a : ℕ} (h : a ^ 2 < 6 * n) :
    (a : ℝ) < Real.sqrt (6 * (n : ℝ)) := by
  have hs := Real.sqrt_nonneg (6 * (n : ℝ))
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6 * (n : ℝ))
  have hr : (a : ℝ) ^ 2 < 6 * (n : ℝ) := by exact_mod_cast h
  nlinarith

private lemma sqrt_six_mul_lt {n a : ℕ} (h : 6 * n < a ^ 2) :
    Real.sqrt (6 * (n : ℝ)) < (a : ℝ) := by
  have hs := Real.sqrt_nonneg (6 * (n : ℝ))
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 6 * (n : ℝ))
  have hr : 6 * (n : ℝ) < (a : ℝ) ^ 2 := by exact_mod_cast h
  nlinarith

private lemma ceil_six_mul_sq_sub {k m : ℕ} (hk : 2 ≤ k) (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    ⌈(((6 * k ^ 2 - m : ℕ) : ℝ) + Real.sqrt (6 * ((6 * k ^ 2 - m : ℕ) : ℝ))) / 2⌉₊ =
      3 * k ^ 2 + 3 * k - 1 := by
  have hgem : m ≤ 6 * k ^ 2 := by nlinarith
  have h6n : 6 * (6 * k ^ 2 - m) = 36 * k ^ 2 - 6 * m := by omega
  have ha_sq : (6 * k - 1) ^ 2 < 6 * (6 * k ^ 2 - m) := by
    rw [h6n]
    zify [show 1 ≤ 6 * k by omega, show 6 * m ≤ 36 * k ^ 2 by nlinarith]
    nlinarith
  have hb_sq : 6 * (6 * k ^ 2 - m) < (6 * k) ^ 2 := by
    rw [h6n]
    zify [show 6 * m ≤ 36 * k ^ 2 by nlinarith]
    nlinarith
  have hgt : ((6 * k - 1 : ℕ) : ℝ) < Real.sqrt (6 * ((6 * k ^ 2 - m : ℕ) : ℝ)) :=
    sqrt_six_mul_gt ha_sq
  have hlt : Real.sqrt (6 * ((6 * k ^ 2 - m : ℕ) : ℝ)) < ((6 * k : ℕ) : ℝ) :=
    sqrt_six_mul_lt hb_sq
  have hgec : 2 ≤ 3 * k ^ 2 + 3 * k := by nlinarith
  have hc_ne : 3 * k ^ 2 + 3 * k - 1 ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hc_ne]
  have hn_r : ((6 * k ^ 2 - m : ℕ) : ℝ) = 6 * (k : ℝ) ^ 2 - (m : ℝ) := by
    rw [Nat.cast_sub hgem]; push_cast; rfl
  have h6k1_r : ((6 * k - 1 : ℕ) : ℝ) = 6 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 6 * k)]; push_cast; rfl
  have hc_r : ((3 * k ^ 2 + 3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * k ^ 2 + 3 * k)]; push_cast; rfl
  have hc1_r : ((3 * k ^ 2 + 3 * k - 1 - 1 : ℕ) : ℝ) = 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 2 := by
    have heq : 3 * k ^ 2 + 3 * k - 1 - 1 = 3 * k ^ 2 + 3 * k - 2 := by omega
    rw [heq, Nat.cast_sub hgec]; push_cast; norm_num
  rw [h6k1_r, hn_r] at hgt
  push_cast at hlt
  rw [hn_r] at hlt
  have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm3r : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
  rw [hn_r, hc_r, hc1_r]
  constructor <;> linarith

/-- Exact minimum perimeter at the benchmark filled hexagon minus two:
$p_{\min}(6k^2 - 2) = 6k$ for all $k \ge 1$. -/
theorem polyiamondMinPerimeter_six_mul_sq_sub_two {k : ℕ} (hk : 1 ≤ k) :
    polyiamondMinPerimeter (6 * k ^ 2 - 2) = 6 * k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hgt : (4 : ℝ) < Real.sqrt (6 * ((4 : ℕ) : ℝ)) :=
      sqrt_six_mul_gt (n := 4) (a := 4) (by decide)
    have hlt : Real.sqrt (6 * ((4 : ℕ) : ℝ)) < (5 : ℝ) :=
      sqrt_six_mul_lt (n := 4) (a := 5) (by decide)
    have hc : ⌈(((4 : ℕ) : ℝ) + Real.sqrt (6 * ((4 : ℕ) : ℝ))) / 2⌉₊ = 5 := by
      rw [Nat.ceil_eq_iff (by decide)]
      norm_num at hgt hlt ⊢
      constructor <;> linarith
    rw [show 6 * 1 ^ 2 - 2 = 4 by decide, polyiamondMinPerimeter_def, hc]
  · rw [polyiamondMinPerimeter_def, ceil_six_mul_sq_sub hk2 le_rfl (by omega)]
    have hge2 : 2 ≤ 6 * k ^ 2 := by nlinarith
    have hge1 : 1 ≤ 3 * k ^ 2 + 3 * k := by nlinarith
    have hadd : 6 * k ^ 2 - 2 + 6 * k = 2 * (3 * k ^ 2 + 3 * k - 1) := by
      zify [hge2, hge1]
      ring
    omega

/-- Exact minimum perimeter at the benchmark filled hexagon minus three:
$p_{\min}(6k^2 - 3) = 6k + 1$ for all $k \ge 2$. -/
theorem polyiamondMinPerimeter_six_mul_sq_sub_three {k : ℕ} (hk : 2 ≤ k) :
    polyiamondMinPerimeter (6 * k ^ 2 - 3) = 6 * k + 1 := by
  rw [polyiamondMinPerimeter_def, ceil_six_mul_sq_sub hk (by omega) le_rfl]
  have hge3 : 3 ≤ 6 * k ^ 2 := by nlinarith
  have hge1 : 1 ≤ 3 * k ^ 2 + 3 * k := by nlinarith
  have hadd : 6 * k ^ 2 - 3 + (6 * k + 1) = 2 * (3 * k ^ 2 + 3 * k - 1) := by
    zify [hge3, hge1]
    ring
  omega

private lemma tileSeq_add_two_eq (k : ℕ) (hk : 1 ≤ k) :
    tileSeq k + 2 = 6 * k + 3 * holeSeq k := by
  have h1 := two_mul_tileSeq hk
  have h2 := two_mul_holeSeq k
  have hge : 4 ≤ 9 * k ^ 2 + 3 * k := by nlinarith
  have hmul : 2 * (tileSeq k + 2) = 2 * (6 * k + 3 * holeSeq k) := by
    zify [hge, hk] at h1 h2 ⊢
    linarith
  omega

/-- Exact upper bound value on the benchmark sequences:
$M(n_k, h_k) = h_k$ for all $k \ge 1$. -/
theorem upperBoundM_tileSeq_holeSeq {k : ℕ} (hk : 1 ≤ k) :
    upperBoundM (tileSeq k) (holeSeq k) = (holeSeq k : ℚ) := by
  have h1 := two_mul_tileSeq hk
  have hn_pos : 1 ≤ tileSeq k := by
    have hge : 8 ≤ 9 * k ^ 2 + 3 * k - 4 := by
      have : 12 ≤ 9 * k ^ 2 + 3 * k := by nlinarith
      omega
    omega
  rw [upperBoundM_eq hn_pos (holeSeq k), tileSeq_add_holeSeq hk,
    polyiamondMinPerimeter_six_mul_sq_sub_two hk]
  have hid : (tileSeq k : ℚ) + 2 = 6 * (k : ℚ) + 3 * (holeSeq k : ℚ) := by
    exact_mod_cast tileSeq_add_two_eq k hk
  push_cast
  linarith

/-- Strict deficit one step below the benchmark tile count:
$M(n_k - 1, h_k) < h_k$ for all $k \ge 2$. -/
theorem upperBoundM_tileSeq_sub_one_lt {k : ℕ} (hk : 2 ≤ k) :
    upperBoundM (tileSeq k - 1) (holeSeq k) < (holeSeq k : ℚ) := by
  have hk1 : 1 ≤ k := by omega
  have h1 := two_mul_tileSeq hk1
  have hn2 : 2 ≤ tileSeq k := by
    have hge : 38 ≤ 9 * k ^ 2 + 3 * k - 4 := by
      have : 42 ≤ 9 * k ^ 2 + 3 * k := by nlinarith
      omega
    omega
  have hn_pos : 1 ≤ tileSeq k - 1 := by omega
  have hsum : tileSeq k - 1 + holeSeq k = 6 * k ^ 2 - 3 := by
    have hs := tileSeq_add_holeSeq hk1
    have hge : 3 ≤ 6 * k ^ 2 := by nlinarith
    omega
  rw [upperBoundM_eq hn_pos (holeSeq k), hsum, polyiamondMinPerimeter_six_mul_sq_sub_three hk]
  have hsub_q : ((tileSeq k - 1 : ℕ) : ℚ) = (tileSeq k : ℚ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ tileSeq k)
  have hid : (tileSeq k : ℚ) + 2 = 6 * (k : ℚ) + 3 * (holeSeq k : ℚ) := by
    exact_mod_cast tileSeq_add_two_eq k hk1
  rw [hsub_q]
  push_cast
  linarith

/-- For every $k \ge 2$, $n_k$ is the least integer $m \ge 1$ satisfying $M(m, h_k) = h_k$. -/
theorem isLeast_upperBoundM_tileSeq {k : ℕ} (hk : 2 ≤ k) :
    IsLeast {m : ℕ | 1 ≤ m ∧ upperBoundM m (holeSeq k) = (holeSeq k : ℚ)} (tileSeq k) := by
  have hk1 : 1 ≤ k := by omega
  have h1 := two_mul_tileSeq hk1
  have hn2 : 2 ≤ tileSeq k := by
    have hge : 38 ≤ 9 * k ^ 2 + 3 * k - 4 := by
      have : 42 ≤ 9 * k ^ 2 + 3 * k := by nlinarith
      omega
    omega
  refine ⟨⟨by omega, upperBoundM_tileSeq_holeSeq hk1⟩, ?_⟩
  rintro m ⟨hm1, hmeq⟩
  by_contra hm_lt
  push Not at hm_lt
  have hm_le : m ≤ tileSeq k - 1 := by omega
  have hmono := upperBoundM_mono_left hm1 hm_le (holeSeq k)
  have hlt := upperBoundM_tileSeq_sub_one_lt hk
  linarith

end BenchmarkEvaluations

end Papers.arxiv_1906_08447
