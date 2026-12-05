module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Constructive proof of
   Herschfeld's Convergence Theorem", arXiv:1907.02700 (submitted 2019-07-05, revised
   2020-05-22), https://arxiv.org/abs/1907.02700. Original paper copyright (c) 2019 Ran Gutin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_1907_02700.TransfiniteU
public import Papers.arxiv_1907_02700.Constructivity

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Necessity of Tail Suprema and Constructive Herschfeld Convergence

Section 8 (lines 501–585) and the combined Constructive Herschfeld Convergence Theorem (Section 9,
lines 591–592) of Ran Gutin, *Constructive proof of Herschfeld's Convergence Theorem*
(`arXiv:1907.02700`, revised `2020-05-22`):

1. **Adjacent-swap monotonicity (Lemma 10)**: sorting two adjacent entries `α n` and `α (n + 1)`
   into increasing order via `kapSwapAdjacent` preserves convergence
   (`kapConverges_kapSwapAdjacent`) and does not increase `kapApprox` at any depth or `kap`
   (`kapApprox_kapSwapAdjacent_le`, `kap_kapSwapAdjacent_le`).
2. **Finite-subset transfinite radicals and maxima**: `kapFinset α Ω` and `maxFinset α Ω` for
   finite sets of ordinal indices `Ω : Finset OmegaIdx`, homogeneity, coordinate lower bounds,
   and finite-set Cauchy predicate `KapFinsetCauchy`.
3. **Constructive $U^{-1}$ enclosure and Cauchy-to-convergence bridge (Lemma 11)**: existence of
   `M = sup_{k ≥ 1} α k` from `KapFinsetCauchy α` with explicit interval enclosure
   `M ∈ [maxFinset α (H.erase ⊤), M_H * transfiniteUInv (ε / M_H + transfiniteU 1)]` when
   `M_H = maxFinset α H > 0` and `M ∈ [0, ε]` when `M_H = 0`
   (`exists_isLUB_range_pnat_of_kapFinsetCauchy`), full equivalence
   `KapConverges α ↔ KapFinsetCauchy α` (`kapConverges_of_kapFinsetCauchy`,
   `kapFinsetCauchy_of_kapConverges`, `kapConverges_iff_kapFinsetCauchy`), the `KapConverges`
   supremum and enclosure lemmas (`exists_isLUB_range_pnat_of_kapConverges`,
   `exists_isLUB_range_pnat_enclosure_of_kapConverges`), and the `M_H = 0` witness
   (`lemma_eleven_zero_maxFinset_witness`).
4. **Theorem 2 and Constructive HCT**: existence of tail suprema `s n = sup_{k ≥ n} α k` from
   `KapConverges α` (`exists_nat_tail_isLUB_of_kapConverges`), specialization to ordinary infinite
   radicals (`exists_dyadic_tail_isLUB_of_ordinaryRadicalConverges`), and the full Constructive
   Herschfeld Convergence Theorem (`constructive_hct_iff`).

## Main declarations

* `kapSwapAdjacent`, `kapSwapAdjacent_def`, `kapSwapAdjacent_top`, `kapSwapAdjacent_self`,
  `kapSwapAdjacent_succ`, `kapSwapAdjacent_of_ne`, `kapSwapAdjacent_nonneg`,
  `kapApprox_kapSwapAdjacent_le`, `kapConverges_kapSwapAdjacent`, `kap_kapSwapAdjacent_le`
* `listKapAux`, `kapFinset`, `kapFinset_def`, `kapFinset_empty`, `kapFinset_singleton`,
  `kapFinset_singleton_of_nonneg`, `kapFinset_nonneg`, `kapFinset_mono`,
  `kapFinset_const_mul`, `le_kapFinset_of_mem`, `maxFinset`, `maxFinset_def`,
  `maxFinset_empty`, `maxFinset_nonempty`, `le_maxFinset_of_mem`, `maxFinset_le_iff`,
  `maxFinset_nonneg`
* `KapFinsetCauchy`, `kapFinsetCauchy_def`, `kapFinset_insert_gt_sub_ge`,
  `exists_isLUB_range_pnat_of_kapFinsetCauchy`, `kapConverges_of_kapFinsetCauchy`,
  `kapFinsetCauchy_of_kapConverges`, `kapConverges_iff_kapFinsetCauchy`,
  `exists_isLUB_range_pnat_of_kapConverges`, `exists_isLUB_range_pnat_enclosure_of_kapConverges`,
  `lemma_eleven_zero_maxFinset_witness`
* `exists_nat_tail_isLUB_of_kapConverges`,
  `exists_dyadic_tail_isLUB_of_ordinaryRadicalConverges`, `constructive_hct_iff`

## Source correspondence

Read against `constructive-herschfeld.tex` (`arXiv:1907.02700`, revised `2020-05-22`):

* Lemma 10 (lines 505–536): `kapSwapAdjacent`, `kapSwapAdjacent_def`,
  `kapSwapAdjacent_top`, `kapSwapAdjacent_self`, `kapSwapAdjacent_succ`,
  `kapSwapAdjacent_of_ne`, `kapSwapAdjacent_nonneg`, `kapApprox_kapSwapAdjacent_le`,
  `kapConverges_kapSwapAdjacent`, `kap_kapSwapAdjacent_le`.
* Section 8 Definitions and Cauchy criterion (lines 539–547): `listKapAux`, `kapFinset`,
  `kapFinset_def`, `kapFinset_empty`, `kapFinset_singleton`, `kapFinset_singleton_of_nonneg`,
  `kapFinset_nonneg`, `kapFinset_mono`, `kapFinset_const_mul`, `le_kapFinset_of_mem`,
  `maxFinset`, `maxFinset_def`, `maxFinset_empty`, `maxFinset_nonempty`, `le_maxFinset_of_mem`,
  `maxFinset_le_iff`, `maxFinset_nonneg`, `KapFinsetCauchy`, `kapFinsetCauchy_def`,
  `kapConverges_of_kapFinsetCauchy`, `kapFinsetCauchy_of_kapConverges`,
  `kapConverges_iff_kapFinsetCauchy`.
* Lemma 11 (lines 554–573): `kapFinset_insert_gt_sub_ge`,
  `exists_isLUB_range_pnat_of_kapFinsetCauchy`, `exists_isLUB_range_pnat_of_kapConverges`,
  `exists_isLUB_range_pnat_enclosure_of_kapConverges`, `lemma_eleven_zero_maxFinset_witness`.
* Theorem 2 (lines 575–584) and Constructive HCT (Section 9, lines 591–592):
  `exists_nat_tail_isLUB_of_kapConverges`,
  `exists_dyadic_tail_isLUB_of_ordinaryRadicalConverges`, `constructive_hct_iff`.

## Formalization notes

* In Lemma 11 (proof line 572 of `constructive-herschfeld.tex`, `arXiv:1907.02700`), the enclosure
  `M ∈ [M_H, M_H · U⁻¹(ε / M_H + U(1))]` divides by `M_H = max_{k ∈ H} α_k` (and prints `α_K`
  for `M_K = α_k`). When `M_H = 0` (`lemma_eleven_zero_maxFinset_witness`), `ε / M_H` divides by
  zero; in that case `α_k < ε` and `M ∈ [0, ε]`.
* In Theorem 2 (line 576), the conclusion prints `a_k^{2^{-k}}` while its proof (line 582) yields
  `sup_{k ≥ n} α_k`; both forms are proved.
-/

@[expose] public section

namespace Papers.arxiv_1907_02700

open Filter Set Topology Real

/-! ### 1. Adjacent-swap monotonicity (Lemma 10) -/

/-- Rearrange the adjacent entries `α n` and `α (n + 1)` into nondecreasing order
`min (α n) (α (n + 1))` at `n` and `max (α n) (α (n + 1))` at `n + 1`, leaving all other
indices unchanged. -/
def kapSwapAdjacent (α : OmegaIdx → ℝ) (n : ℕ+) (i : OmegaIdx) : ℝ :=
  if i = (n : OmegaIdx) then min (α n) (α (n + 1))
  else if i = ((n + 1 : ℕ+) : OmegaIdx) then max (α n) (α (n + 1))
  else α i

theorem kapSwapAdjacent_def (α : OmegaIdx → ℝ) (n : ℕ+) (i : OmegaIdx) :
    kapSwapAdjacent α n i =
      if i = (n : OmegaIdx) then min (α n) (α (n + 1))
      else if i = ((n + 1 : ℕ+) : OmegaIdx) then max (α n) (α (n + 1))
      else α i := by rfl

@[simp, grind =]
theorem kapSwapAdjacent_top (α : OmegaIdx → ℝ) (n : ℕ+) : kapSwapAdjacent α n ⊤ = α ⊤ := by
  simp only [kapSwapAdjacent_def, WithTop.top_ne_coe, ↓reduceIte]

@[simp, grind =]
theorem kapSwapAdjacent_self (α : OmegaIdx → ℝ) (n : ℕ+) :
    kapSwapAdjacent α n (n : OmegaIdx) = min (α n) (α (n + 1)) := by
  simp only [kapSwapAdjacent_def, ↓reduceIte]

@[simp, grind =]
theorem kapSwapAdjacent_succ (α : OmegaIdx → ℝ) (n : ℕ+) :
    kapSwapAdjacent α n ((n : OmegaIdx) + 1) = max (α n) (α (n + 1)) := by
  have hne : ((n + 1 : ℕ+) : OmegaIdx) ≠ (n : OmegaIdx) := by
    intro h
    have hv : n.val + 1 = n.val := congrArg PNat.val (WithTop.coe_inj.mp h)
    omega
  change kapSwapAdjacent α n ((n + 1 : ℕ+) : OmegaIdx) = max (α n) (α (n + 1))
  simp only [kapSwapAdjacent_def, hne, ↓reduceIte]

theorem kapSwapAdjacent_of_ne (α : OmegaIdx → ℝ) (n : ℕ+) {i : OmegaIdx}
    (h1 : i ≠ (n : OmegaIdx)) (h2 : i ≠ ((n + 1 : ℕ+) : OmegaIdx)) :
    kapSwapAdjacent α n i = α i := by
  simp only [kapSwapAdjacent_def, h1, h2, ↓reduceIte]

/-- Pointwise nonnegativity of `kapSwapAdjacent α n` when `α` is nonnegative. -/
theorem kapSwapAdjacent_nonneg {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (n : ℕ+) (i : OmegaIdx) :
    0 ≤ kapSwapAdjacent α n i := by
  rw [kapSwapAdjacent_def]
  split_ifs
  · exact le_min (hα n) (hα (n + 1))
  · exact le_max_of_le_left (hα n)
  · exact hα i

private abbrev omegaIdxSucc (k : ℕ) : OmegaIdx := WithTop.some ⟨k + 1, Nat.succ_pos k⟩

private lemma mapsTo_sqrt_Ici_nec : Set.MapsTo Real.sqrt (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  fun _ _ ↦ Real.sqrt_nonneg _

private lemma monotoneOn_sqrt_Ici_nec : MonotoneOn Real.sqrt (Set.Ici (0 : ℝ)) :=
  fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy

private lemma omegaIdxSucc_ne_of_ne {k : ℕ} {q : ℕ+} (hkq : k + 1 ≠ q.val) :
    omegaIdxSucc k ≠ (q : OmegaIdx) := by
  intro h
  exact hkq (congrArg PNat.val (WithTop.coe_inj.mp h))

/-- Depth-`m` approximant adjacent-transposition monotonicity: rearranging `α n` and `α (n + 1)`
into increasing order cannot increase `kapApprox` at any depth `m`. -/
theorem kapApprox_kapSwapAdjacent_le {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (n : ℕ+) (m : ℕ) :
    kapApprox (kapSwapAdjacent α n) m ≤ kapApprox α m := by
  have hn1 : 1 ≤ n.val := n.2
  have hnsucc : ((n + 1 : ℕ+) : ℕ) = n.val + 1 := rfl
  let d := n.val - 1
  rcases lt_trichotomy m d with hlt | rfl | hgt
  · rw [kapApprox_def, kapApprox_def, kapSwapAdjacent_top]
    refine le_of_eq (continuedComp_congr fun k hk ↦ ?_)
    rw [kapSwapAdjacent_of_ne α n (omegaIdxSucc_ne_of_ne (by dsimp only [d] at hlt; omega))
      (omegaIdxSucc_ne_of_ne (by rw [hnsucc]; dsimp only [d] at hlt; omega))]
  · rw [kapApprox_def, kapApprox_def, kapSwapAdjacent_top]
    refine le_of_eq (continuedComp_congr fun k hk ↦ ?_)
    rw [kapSwapAdjacent_of_ne α n (omegaIdxSucc_ne_of_ne (by dsimp only [d] at hk; omega))
      (omegaIdxSucc_ne_of_ne (by rw [hnsucc]; dsimp only [d] at hk; omega))]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
    · rw [kapApprox_def, kapApprox_def, kapSwapAdjacent_top]
      refine continuedComp_mono monotoneOn_sqrt_Ici_nec mapsTo_sqrt_Ici_nec
        (fun k _ ↦ pow_nonneg (kapSwapAdjacent_nonneg hα n _) _) (fun k hk ↦ ?_)
        (pow_nonneg (hα ⊤) _) le_rfl
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt' | rfl
      · rw [kapSwapAdjacent_of_ne α n (omegaIdxSucc_ne_of_ne (by dsimp only [d] at hlt'; omega))
          (omegaIdxSucc_ne_of_ne (by rw [hnsucc]; dsimp only [d] at hlt'; omega))]
      · have heq : (WithTop.some ⟨d + 1, Nat.succ_pos d⟩ : OmegaIdx) = (n : OmegaIdx) := by
          apply congrArg WithTop.some; apply Subtype.ext
          change d + 1 = n.val; dsimp only [d]; omega
        rw [heq, kapSwapAdjacent_self]
        exact pow_le_pow_left₀ (le_min (hα n) (hα (n + 1))) (min_le_left _ _) _
    · let r := m - (d + 2)
      have hmr : m = d + (r + 2) := by dsimp only [r]; omega
      rw [kapApprox_def, kapApprox_def, kapSwapAdjacent_top, hmr]
      conv_lhs => rw [continuedComp_add]
      conv_rhs => rw [continuedComp_add]
      have houter :
          continuedComp Real.sqrt
              (fun k ↦ (kapSwapAdjacent α n (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^
                (2 ^ (k + 1))) d =
            continuedComp Real.sqrt
              (fun k ↦ (α (WithTop.some ⟨k + 1, Nat.succ_pos k⟩)) ^ (2 ^ (k + 1))) d := by
        ext y; refine continuedComp_congr fun k hk ↦ ?_
        rw [kapSwapAdjacent_of_ne α n (omegaIdxSucc_ne_of_ne (by dsimp only [d] at hk; omega))
          (omegaIdxSucc_ne_of_ne (by rw [hnsucc]; dsimp only [d] at hk; omega))]
      conv_lhs => rw [houter]
      refine continuedComp_mono_right monotoneOn_sqrt_Ici_nec mapsTo_sqrt_Ici_nec
        (fun _ _ ↦ pow_nonneg (hα _) _)
        (continuedComp_nonneg mapsTo_sqrt_Ici_nec
          (fun _ _ ↦ pow_nonneg (kapSwapAdjacent_nonneg hα n _) _) (pow_nonneg (hα ⊤) _)) ?_
      rw [continuedComp_succ, continuedComp_succ, continuedComp_succ, continuedComp_succ]
      have htail :
          continuedComp Real.sqrt
              (fun k ↦ (kapSwapAdjacent α n
                  (WithTop.some ⟨d + (k + 1 + 1) + 1, Nat.succ_pos _⟩)) ^
                (2 ^ (d + (k + 1 + 1) + 1))) r ((α ⊤) ^ (2 ^ (d + (r + 2)))) =
            continuedComp Real.sqrt
              (fun k ↦ (α (WithTop.some ⟨d + (k + 1 + 1) + 1, Nat.succ_pos _⟩)) ^
                (2 ^ (d + (k + 1 + 1) + 1))) r ((α ⊤) ^ (2 ^ (d + (r + 2)))) := by
        refine continuedComp_congr fun k _ ↦ ?_
        rw [kapSwapAdjacent_of_ne α n
          (omegaIdxSucc_ne_of_ne (by dsimp only [d]; omega))
          (omegaIdxSucc_ne_of_ne (by rw [hnsucc]; dsimp only [d]; omega))]
      have heq0 : (WithTop.some ⟨d + 0 + 1, Nat.succ_pos _⟩ : OmegaIdx) = (n : OmegaIdx) := by
        apply congrArg WithTop.some; apply Subtype.ext
        change d + 0 + 1 = n.val; dsimp only [d]; omega
      have heq1 : (WithTop.some ⟨d + (0 + 1) + 1, Nat.succ_pos _⟩ : OmegaIdx) =
          ((n : OmegaIdx) + 1) := by
        change (WithTop.some ⟨d + (0 + 1) + 1, Nat.succ_pos _⟩ : OmegaIdx) =
          ((n + 1 : ℕ+) : OmegaIdx)
        apply congrArg WithTop.some; apply Subtype.ext
        change d + (0 + 1) + 1 = n.val + 1; dsimp only [d]; omega
      rw [htail, heq0, heq1, kapSwapAdjacent_self, kapSwapAdjacent_succ]
      let y : ℝ :=
        continuedComp Real.sqrt
          (fun k ↦ (α (WithTop.some ⟨d + (k + 1 + 1) + 1, Nat.succ_pos _⟩)) ^
            (2 ^ (d + (k + 1 + 1) + 1))) r ((α ⊤) ^ (2 ^ (d + (r + 2))))
      have hy0 : 0 ≤ y := continuedComp_nonneg mapsTo_sqrt_Ici_nec
        (fun _ _ ↦ pow_nonneg (hα _) _) (pow_nonneg (hα ⊤) _)
      rcases le_total (α n) (α (n + 1)) with hle | hge
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hge, max_eq_left hge]
        let A : ℝ := (α (n + 1)) ^ (2 ^ d)
        let B : ℝ := (α n) ^ (2 ^ d)
        have hA0 : 0 ≤ A := pow_nonneg (hα _) _
        have hAB : A ≤ B := pow_le_pow_left₀ (hα _) hge _
        have hswap := sqrt_sq_add_sqrt_pow_four_le hA0 hAB hy0
        have hA2 : A ^ 2 = (α (n + 1)) ^ (2 ^ (d + 0 + 1)) := by
          dsimp only [A]; rw [← pow_mul, show 2 ^ d * 2 = 2 ^ (d + 0 + 1) by ring]
        have hB4 : B ^ 4 = (α n) ^ (2 ^ (d + (0 + 1) + 1)) := by
          dsimp only [B]
          rw [← pow_mul, show 2 ^ d * 4 = 2 ^ (d + (0 + 1) + 1) by
            rw [show d + (0 + 1) + 1 = d + 2 by omega, pow_add]; ring]
        have hB2 : B ^ 2 = (α n) ^ (2 ^ (d + 0 + 1)) := by
          dsimp only [B]; rw [← pow_mul, show 2 ^ d * 2 = 2 ^ (d + 0 + 1) by ring]
        have hA4 : A ^ 4 = (α (n + 1)) ^ (2 ^ (d + (0 + 1) + 1)) := by
          dsimp only [A]
          rw [← pow_mul, show 2 ^ d * 4 = 2 ^ (d + (0 + 1) + 1) by
            rw [show d + (0 + 1) + 1 = d + 2 by omega, pow_add]; ring]
        rwa [hA2, hB4, hB2, hA4] at hswap

/-- Adjacent transposition preserves transfinite radical convergence for nonnegative sequences. -/
theorem kapConverges_kapSwapAdjacent {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (n : ℕ+)
    (hcα : KapConverges α) : KapConverges (kapSwapAdjacent α n) := by
  obtain ⟨B, hB⟩ := hcα.tendsto.bddAbove_range
  have hbdd_α : ∀ i : OmegaIdx, α i ≤ B := fun i ↦ by
    cases i using WithTop.recTopCoe with
    | top => exact (le_kapApprox_top hα 0).trans (hB ⟨0, rfl⟩)
    | coe k => exact (le_kapApprox_coe hα (le_rfl : k.val ≤ k.val)).trans (hB ⟨k.val, rfl⟩)
  refine kapConverges_of_bddAbove (kapSwapAdjacent_nonneg hα n) ⟨B, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [kapSwapAdjacent_def]
  split_ifs
  · exact min_le_of_left_le (hbdd_α n)
  · exact max_le (hbdd_α n) (hbdd_α (n + 1))
  · exact hbdd_α i

/-- Adjacent-transposition monotonicity: rearranging two adjacent elements of a nonnegative sequence
into nondecreasing order preserves convergence and cannot increase `kap`. -/
theorem kap_kapSwapAdjacent_le {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (n : ℕ+)
    (hcα : KapConverges α) :
    kap (kapSwapAdjacent α n) ≤ kap α :=
  le_of_tendsto_of_tendsto (kapConverges_kapSwapAdjacent hα n hcα).tendsto hcα.tendsto
    (Eventually.of_forall (kapApprox_kapSwapAdjacent_le hα n))

/-! ### 2. Finite-subset transfinite radicals and maxima -/

/-- Recursive dyadic-power nested radical `√(x_0^{2^{d+1}} + √(x_1^{2^{d+2}} + ...))` starting at
nesting depth `d` over a list `xs : List ℝ`. -/
noncomputable def listKapAux : ℕ → List ℝ → ℝ
  | _, [] => 0
  | d, x :: xs => √(x ^ (2 ^ (d + 1)) + listKapAux (d + 1) xs)

private lemma listKapAux_nonneg (d : ℕ) (xs : List ℝ) : 0 ≤ listKapAux d xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => exact Real.sqrt_nonneg _

private lemma listKapAux_eq_continuedComp (xs : List ℝ) :
    listKapAux 0 xs =
      continuedComp Real.sqrt (fun j ↦ (xs.getD j 0) ^ (2 ^ (j + 1))) xs.length 0 := by
  have hgen : ∀ (d : ℕ) (ys : List ℝ),
      listKapAux d ys = continuedComp Real.sqrt
        (fun j ↦ (ys.getD j 0) ^ (2 ^ (d + j + 1))) ys.length 0 := by
    intro d ys
    induction ys generalizing d with
    | nil => rfl
    | cons y ys ih =>
      rw [listKapAux, List.length_cons, continuedComp_succ]
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      congr 2
      rw [ih (d + 1)]
      refine congrArg (fun f ↦ continuedComp Real.sqrt f ys.length 0) ?_
      ext j
      simp only [show d + 1 + j + 1 = d + (j + 1) + 1 by omega]
  simpa only [Nat.zero_add] using hgen 0 xs

private lemma listKapAux_const_mul {C : ℝ} (hC : 0 ≤ C) (d : ℕ) (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 ≤ x) :
    listKapAux d (xs.map (C * ·)) = C ^ (2 ^ d) * listKapAux d xs := by
  induction xs generalizing d with
  | nil => simp [listKapAux]
  | cons x xs ih =>
    have hx0 : 0 ≤ x := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, listKapAux]
    rw [ih (d + 1) hxs', mul_pow, pow_succ, pow_mul,
      ← mul_add, Real.sqrt_mul' _ (add_nonneg (pow_nonneg hx0 _) (listKapAux_nonneg _ _)),
      Real.sqrt_sq (pow_nonneg hC _)]

private lemma le_listKapAux_of_mem {d : ℕ} {xs : List ℝ} (hxs : ∀ x ∈ xs, 0 ≤ x)
    {x : ℝ} (hx : x ∈ xs) : x ^ (2 ^ d) ≤ listKapAux d xs := by
  induction xs generalizing d with
  | nil => cases hx
  | cons y ys ih =>
    have hy0 : 0 ≤ y := hxs y List.mem_cons_self
    have hys : ∀ z ∈ ys, 0 ≤ z := fun z hz ↦ hxs z (List.mem_cons_of_mem y hz)
    simp only [listKapAux]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [← Real.sqrt_sq (pow_nonneg hy0 _)]
      refine Real.sqrt_le_sqrt ?_
      rw [← pow_mul, show 2 ^ d * 2 = 2 ^ (d + 1) by ring]
      exact le_add_of_nonneg_right (listKapAux_nonneg _ _)
    · have hrec : x ^ (2 ^ (d + 1)) ≤ listKapAux (d + 1) ys := ih hys hmem
      rw [← Real.sqrt_sq (pow_nonneg (hxs x hx) _)]
      refine Real.sqrt_le_sqrt ?_
      rw [← pow_mul, show 2 ^ d * 2 = 2 ^ (d + 1) by ring]
      exact le_add_of_nonneg_left (pow_nonneg hy0 _) |>.trans (add_le_add_right hrec _)

private lemma listKapAux_le_listKapAux_append (d : ℕ) (xs ys : List ℝ) :
    listKapAux d xs ≤ listKapAux d (xs ++ ys) := by
  induction xs generalizing d with
  | nil => exact listKapAux_nonneg d ys
  | cons x xs ih =>
    simp only [List.cons_append, listKapAux]
    exact Real.sqrt_le_sqrt (add_le_add_right (ih (d + 1)) _)

private lemma listKapAux_bubble_max (d : ℕ) (xs : List ℝ) (hxs : ∀ x ∈ xs, 0 ≤ x)
    {M : ℝ} (hM : ∀ x ∈ xs, x ≤ M) :
    listKapAux d (xs ++ [M]) ≤ listKapAux d (M :: xs) := by
  induction xs generalizing d with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hx0 : 0 ≤ x := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    have hxM : x ≤ M := hM x List.mem_cons_self
    have hM' : ∀ y ∈ xs, y ≤ M := fun y hy ↦ hM y (List.mem_cons_of_mem x hy)
    have hstep1 : listKapAux d (x :: (xs ++ [M])) ≤ listKapAux d (x :: M :: xs) := by
      simp only [listKapAux]
      exact Real.sqrt_le_sqrt (add_le_add_right (ih (d + 1) hxs' hM') _)
    have hstep2 : listKapAux d (x :: M :: xs) ≤ listKapAux d (M :: x :: xs) := by
      simp only [listKapAux]
      let A : ℝ := x ^ (2 ^ d)
      let B : ℝ := M ^ (2 ^ d)
      have hA0 : 0 ≤ A := pow_nonneg hx0 _
      have hAB : A ≤ B := pow_le_pow_left₀ hx0 hxM _
      have hswap := sqrt_sq_add_sqrt_pow_four_le hA0 hAB (listKapAux_nonneg (d + 2) xs)
      have hA2 : A ^ 2 = x ^ (2 ^ (d + 1)) := by
        dsimp only [A]; rw [← pow_mul, show 2 ^ d * 2 = 2 ^ (d + 1) by ring]
      have hB4 : B ^ 4 = M ^ (2 ^ (d + 1 + 1)) := by
        dsimp only [B]
        rw [← pow_mul, show 2 ^ d * 4 = 2 ^ (d + 1 + 1) by rw [pow_add]; ring]
      have hB2 : B ^ 2 = M ^ (2 ^ (d + 1)) := by
        dsimp only [B]; rw [← pow_mul, show 2 ^ d * 2 = 2 ^ (d + 1) by ring]
      have hA4 : A ^ 4 = x ^ (2 ^ (d + 1 + 1)) := by
        dsimp only [A]
        rw [← pow_mul, show 2 ^ d * 4 = 2 ^ (d + 1 + 1) by rw [pow_add]; ring]
      rwa [hA2, hB4, hB2, hA4] at hswap
    simpa only [List.cons_append] using hstep1.trans hstep2

private lemma listKapAux_bubble_insert (d : ℕ) (l₁ l₂ : List ℝ)
    (hl₁ : ∀ x ∈ l₁, 0 ≤ x) (hl₂ : ∀ x ∈ l₂, 0 ≤ x)
    {M : ℝ} (hM₂ : ∀ x ∈ l₂, x ≤ M) :
    listKapAux d ((l₁ ++ l₂) ++ [M]) ≤ listKapAux d (l₁ ++ M :: l₂) := by
  induction l₁ generalizing d with
  | nil => exact listKapAux_bubble_max d l₂ hl₂ hM₂
  | cons x l₁ ih =>
    have hl₁' : ∀ y ∈ l₁, 0 ≤ y := fun y hy ↦ hl₁ y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append, listKapAux]
    exact Real.sqrt_le_sqrt (add_le_add_right (ih (d + 1) hl₁') _)

private lemma listKapAux_append_singleton_eq_continuedComp (xs : List ℝ) (M : ℝ) :
    listKapAux 0 (xs ++ [M]) =
      continuedComp Real.sqrt (fun j ↦ (xs.getD j 0) ^ (2 ^ (j + 1))) xs.length
        (|M| ^ (2 ^ xs.length)) := by
  have hgen : ∀ (d : ℕ) (ys : List ℝ),
      listKapAux d (ys ++ [M]) =
        continuedComp Real.sqrt (fun j ↦ (ys.getD j 0) ^ (2 ^ (d + j + 1))) ys.length
          (|M| ^ (2 ^ (d + ys.length))) := by
    intro d ys
    induction ys generalizing d with
    | nil =>
      simp only [List.nil_append, listKapAux, add_zero, List.length_nil, continuedComp_zero]
      rw [← abs_pow, ← Real.sqrt_sq_eq_abs, ← pow_mul,
        show 2 ^ d * 2 = 2 ^ (d + 1) by ring]
    | cons y ys ih =>
      simp only [List.cons_append, listKapAux, List.length_cons, continuedComp_succ,
        List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      congr 2
      rw [ih (d + 1)]
      have hlen : d + 1 + ys.length = d + (ys.length + 1) := by omega
      rw [hlen]
      refine congrArg (fun f ↦ continuedComp Real.sqrt f ys.length
        (|M| ^ (2 ^ (d + (ys.length + 1))))) ?_
      ext j
      simp only [show d + 1 + j + 1 = d + (j + 1) + 1 by omega]
  simpa only [Nat.zero_add] using hgen 0 xs

private lemma listKapAux_le_mul_goldenRatio {B : ℝ} (hB : 0 ≤ B) (d : ℕ) (xs : List ℝ)
    (hxs0 : ∀ x ∈ xs, 0 ≤ x) (hxsB : ∀ x ∈ xs, x ≤ B) :
    listKapAux d xs ≤ B ^ (2 ^ d) * Real.goldenRatio := by
  induction xs generalizing d with
  | nil =>
    rw [listKapAux]
    exact mul_nonneg (pow_nonneg hB _) Real.goldenRatio_pos.le
  | cons x xs ih =>
    have hx0 : 0 ≤ x := hxs0 x List.mem_cons_self
    have hxB : x ≤ B := hxsB x List.mem_cons_self
    have hxs0' : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hxs0 y (List.mem_cons_of_mem x hy)
    have hxsB' : ∀ y ∈ xs, y ≤ B := fun y hy ↦ hxsB y (List.mem_cons_of_mem x hy)
    simp only [listKapAux]
    have h1 : x ^ (2 ^ (d + 1)) ≤ B ^ (2 ^ (d + 1)) := pow_le_pow_left₀ hx0 hxB _
    have h2 : listKapAux (d + 1) xs ≤ B ^ (2 ^ (d + 1)) * Real.goldenRatio :=
      ih (d + 1) hxs0' hxsB'
    calc √(x ^ (2 ^ (d + 1)) + listKapAux (d + 1) xs)
        ≤ √(B ^ (2 ^ (d + 1)) + B ^ (2 ^ (d + 1)) * Real.goldenRatio) :=
          Real.sqrt_le_sqrt (add_le_add h1 h2)
      _ = √((B ^ (2 ^ d)) ^ 2 * (1 + Real.goldenRatio)) := by
          congr 1; rw [pow_succ', pow_mul]; ring
      _ = B ^ (2 ^ d) * √(1 + Real.goldenRatio) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hB _)]
      _ = B ^ (2 ^ d) * Real.goldenRatio := by rw [sqrt_one_add_goldenRatio]

/-- Finite-subset transfinite radical `𝒦_{i ∈ Ω} (α_i) = √(α_{ι_1}^{2^1} + √(α_{ι_2}^{2^2} + ...))`
over the ascending enumeration `Ω.sort (· ≤ ·)` of a finite set of ordinal indices
`Ω : Finset OmegaIdx`. -/
noncomputable def kapFinset (α : OmegaIdx → ℝ) (Ω : Finset OmegaIdx) : ℝ :=
  listKapAux 0 ((Ω.sort (· ≤ ·)).map α)

theorem kapFinset_def (α : OmegaIdx → ℝ) (Ω : Finset OmegaIdx) :
    kapFinset α Ω = listKapAux 0 ((Ω.sort (· ≤ ·)).map α) := by rfl

@[simp, grind =]
theorem kapFinset_empty (α : OmegaIdx → ℝ) : kapFinset α ∅ = 0 := by
  simp [kapFinset_def, listKapAux]

@[simp, grind =]
theorem kapFinset_singleton (α : OmegaIdx → ℝ) (i : OmegaIdx) :
    kapFinset α {i} = |α i| := by
  simp [kapFinset_def, listKapAux, Real.sqrt_sq_eq_abs]

theorem kapFinset_singleton_of_nonneg {α : OmegaIdx → ℝ} {i : OmegaIdx} (hα : 0 ≤ α i) :
    kapFinset α {i} = α i := by
  rw [kapFinset_singleton, abs_of_nonneg hα]

/-- `kapFinset α Ω` is nonnegative for every `α` and `Ω`. -/
theorem kapFinset_nonneg (α : OmegaIdx → ℝ) (Ω : Finset OmegaIdx) : 0 ≤ kapFinset α Ω :=
  listKapAux_nonneg 0 _

/-- Monotonicity of `kapFinset` in `α` on `Ω`. -/
theorem kapFinset_mono {α β : OmegaIdx → ℝ} {Ω : Finset OmegaIdx}
    (hα : ∀ i ∈ Ω, 0 ≤ α i) (hαβ : ∀ i ∈ Ω, α i ≤ β i) :
    kapFinset α Ω ≤ kapFinset β Ω := by
  rw [kapFinset_def, kapFinset_def, listKapAux_eq_continuedComp, listKapAux_eq_continuedComp]
  simp only [List.length_map, Finset.length_sort]
  refine continuedComp_mono monotoneOn_sqrt_Ici_nec mapsTo_sqrt_Ici_nec
    (fun k _ ↦ ?_) (fun k _ ↦ ?_) le_rfl le_rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases hget : (Ω.sort (· ≤ ·))[k]? with _ | i
    · simp [zero_pow (pow_ne_zero _ two_ne_zero)]
    · simp only [Option.map_some, Option.getD_some]
      exact pow_nonneg (hα i ((Finset.mem_sort _).mp (List.mem_of_getElem? hget))) _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases hget : (Ω.sort (· ≤ ·))[k]? with _ | i
    · simp [zero_pow (pow_ne_zero _ two_ne_zero)]
    · simp only [Option.map_some, Option.getD_some]
      have hi : i ∈ Ω := (Finset.mem_sort _).mp (List.mem_of_getElem? hget)
      exact pow_le_pow_left₀ (hα i hi) (hαβ i hi) _

/-- Positive homogeneity of `kapFinset` for `0 ≤ C` and `0 ≤ α i` on `Ω`. -/
theorem kapFinset_const_mul {C : ℝ} (hC : 0 ≤ C) {α : OmegaIdx → ℝ} {Ω : Finset OmegaIdx}
    (hα : ∀ i ∈ Ω, 0 ≤ α i) :
    kapFinset (fun i ↦ C * α i) Ω = C * kapFinset α Ω := by
  rw [kapFinset_def, kapFinset_def]
  have hmap : (Ω.sort (· ≤ ·)).map (fun i ↦ C * α i) =
      ((Ω.sort (· ≤ ·)).map α).map (C * ·) := by
    rw [List.map_map]; rfl
  rw [hmap, listKapAux_const_mul hC 0 _ (fun x hx ↦ ?_), pow_zero, pow_one]
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hα i ((Finset.mem_sort _).mp hi)

/-- Every coordinate `α i` with `i ∈ Ω` is bounded above by `kapFinset α Ω` when `0 ≤ α` on `Ω`. -/
theorem le_kapFinset_of_mem {α : OmegaIdx → ℝ} {Ω : Finset OmegaIdx}
    (hα : ∀ j ∈ Ω, 0 ≤ α j) {i : OmegaIdx} (hi : i ∈ Ω) :
    α i ≤ kapFinset α Ω := by
  rw [kapFinset_def]
  have hmem : α i ∈ (Ω.sort (· ≤ ·)).map α :=
    List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr hi, rfl⟩
  have hle := le_listKapAux_of_mem (d := 0) (fun x hx ↦ ?_) hmem
  · simpa only [pow_zero, pow_one] using hle
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hα j ((Finset.mem_sort _).mp hj)

/-- Maximum element `M_Ω = max_{k ∈ Ω} α_k` over a finite set `Ω : Finset OmegaIdx` (defaulting to
`0` on `∅`). -/
noncomputable def maxFinset (α : OmegaIdx → ℝ) (Ω : Finset OmegaIdx) : ℝ :=
  if h : Ω.Nonempty then (Ω.image α).max' (h.image α) else 0

theorem maxFinset_def (α : OmegaIdx → ℝ) (Ω : Finset OmegaIdx) :
    maxFinset α Ω = if h : Ω.Nonempty then (Ω.image α).max' (h.image α) else 0 := by rfl

@[simp, grind =]
theorem maxFinset_empty (α : OmegaIdx → ℝ) : maxFinset α ∅ = 0 := by
  simp [maxFinset_def]

theorem maxFinset_nonempty (α : OmegaIdx → ℝ) {Ω : Finset OmegaIdx} (hΩ : Ω.Nonempty) :
    maxFinset α Ω = (Ω.image α).max' (hΩ.image α) := by
  simp [maxFinset_def, hΩ]

theorem le_maxFinset_of_mem (α : OmegaIdx → ℝ) {Ω : Finset OmegaIdx} {i : OmegaIdx} (hi : i ∈ Ω) :
    α i ≤ maxFinset α Ω := by
  have hΩ : Ω.Nonempty := ⟨i, hi⟩
  rw [maxFinset_nonempty α hΩ]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem α hi)

theorem maxFinset_le_iff {α : OmegaIdx → ℝ} {Ω : Finset OmegaIdx} (hΩ : Ω.Nonempty) {B : ℝ} :
    maxFinset α Ω ≤ B ↔ ∀ i ∈ Ω, α i ≤ B := by
  rw [maxFinset_nonempty α hΩ, Finset.max'_le_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem maxFinset_nonneg {α : OmegaIdx → ℝ} {Ω : Finset OmegaIdx} (hα : ∀ i ∈ Ω, 0 ≤ α i) :
    0 ≤ maxFinset α Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp
  · obtain ⟨i, hi⟩ := hΩ
    exact (hα i hi).trans (le_maxFinset_of_mem α hi)

/-! ### 3. Finite-subset Cauchy criterion and constructive `U⁻¹` enclosure (Lemma 11) -/

/-- Cauchy convergence of the finite-subset transfinite radicals `kapFinset α Ω` along the
directed family of finite subsets `Ω : Finset OmegaIdx`. -/
def KapFinsetCauchy (α : OmegaIdx → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : Finset OmegaIdx, ∀ K : Finset OmegaIdx,
    H ⊆ K → |kapFinset α K - kapFinset α H| < ε

theorem kapFinsetCauchy_def (α : OmegaIdx → ℝ) :
    KapFinsetCauchy α ↔ ∀ ε : ℝ, 0 < ε → ∃ H : Finset OmegaIdx, ∀ K : Finset OmegaIdx,
      H ⊆ K → |kapFinset α K - kapFinset α H| < ε := by rfl

private lemma sorted_eq_of_perm : ∀ {l₁ l₂ : List OmegaIdx},
    List.Perm l₁ l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp (by simp)
  | _ :: _, [], hp, _, _ => absurd hp (by simp)
  | a :: l₁, b :: l₂, hp, h₁, h₂ => by
    have ha_mem : a ∈ b :: l₂ := hp.mem_iff.mp List.mem_cons_self
    have hb_mem : b ∈ a :: l₁ := hp.mem_iff.mpr List.mem_cons_self
    have hab : a ≤ b := by
      rcases List.mem_cons.mp hb_mem with rfl | hb'
      · exact le_rfl
      · exact (List.pairwise_cons.mp h₁).1 b hb'
    have hba : b ≤ a := by
      rcases List.mem_cons.mp ha_mem with rfl | ha'
      · exact le_rfl
      · exact (List.pairwise_cons.mp h₂).1 a ha'
    obtain rfl : a = b := le_antisymm hab hba
    rw [sorted_eq_of_perm ((List.perm_cons a).mp hp)
      (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2]

private lemma sort_insert_of_notMem {Ω : Finset OmegaIdx} {k : OmegaIdx} (hk : k ∉ Ω) :
    ∃ l₁ l₂ : List OmegaIdx,
      Ω.sort (· ≤ ·) = l₁ ++ l₂ ∧
      (insert k Ω).sort (· ≤ ·) = l₁ ++ k :: l₂ ∧
      (∀ x ∈ l₁, x < k) ∧
      (∀ x ∈ l₂, k < x) := by
  let s := Ω.sort (· ≤ ·)
  let l₁ := s.filter (fun x ↦ decide (x ≤ k))
  let l₂ := s.filter (fun x ↦ !decide (x ≤ k))
  have hs_pair : s.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hs_nodup : s.Nodup := Finset.sort_nodup _ _
  have hl₁_lt : ∀ x ∈ l₁, x < k := by
    intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    have hne : x ≠ k := fun h ↦ hk (h ▸ (Finset.mem_sort _).mp hx.1)
    exact lt_of_le_of_ne hx.2 hne
  have hl₂_gt : ∀ x ∈ l₂, k < x := by
    intro x hx
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hx
    exact hx.2
  have hp12 : (l₁ ++ l₂).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨hs_pair.filter _, hs_pair.filter _, fun a ha b hb ↦ ?_⟩
    exact ((hl₁_lt a ha).trans (hl₂_gt b hb)).le
  have hnd12 : (l₁ ++ l₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨hs_nodup.filter _, hs_nodup.filter _, fun a ha b hb hab ↦ ?_⟩
    subst hab
    exact lt_irrefl a ((hl₁_lt a ha).trans (hl₂_gt a hb))
  have hs_split : s = l₁ ++ l₂ := by
    refine sorted_eq_of_perm ?_ hs_pair hp12
    rw [List.perm_ext_iff_of_nodup hs_nodup hnd12]
    intro x
    rw [List.mem_append]
    constructor
    · intro hx
      by_cases hxk : x ≤ k
      · exact Or.inl (List.mem_filter.mpr ⟨hx, decide_eq_true hxk⟩)
      · exact Or.inr (List.mem_filter.mpr ⟨hx, by simp [hxk]⟩)
    · intro h
      cases h with
      | inl hx => exact (List.mem_filter.mp hx).1
      | inr hx => exact (List.mem_filter.mp hx).1
  have hins_sort : (insert k Ω).sort (· ≤ ·) = l₁ ++ k :: l₂ := by
    have hp_ins : (l₁ ++ k :: l₂).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append] at hp12
      rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hp12.1, ⟨fun x hx ↦ (hl₂_gt x hx).le, hp12.2.1⟩, fun a ha b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with heq | hb2
      · rw [heq]; exact (hl₁_lt a ha).le
      · exact hp12.2.2 a ha b hb2
    have hnd_ins : (l₁ ++ k :: l₂).Nodup := by
      rw [List.nodup_append] at hnd12
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨hnd12.1, ⟨fun hk2 ↦ lt_irrefl k (hl₂_gt k hk2), hnd12.2.1⟩, fun a ha b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with heq | hb2
      · rw [heq]; exact (hl₁_lt a ha).ne
      · exact hnd12.2.2 a ha b hb2
    refine sorted_eq_of_perm ?_ (Finset.pairwise_sort _ _) hp_ins
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd_ins]
    intro x
    simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_cons]
    have hmem_s : x ∈ l₁ ∨ x ∈ l₂ ↔ x ∈ Ω := by
      rw [← List.mem_append, ← hs_split, Finset.mem_sort]
    tauto
  exact ⟨l₁, l₂, hs_split, hins_sort, hl₁_lt, hl₂_gt⟩

private lemma kapFinset_insert_max_ge_kapFinset {α : OmegaIdx → ℝ} {H : Finset OmegaIdx}
    {k : OmegaIdx} (hk : k ∉ H) (hα : ∀ i ∈ insert k H, 0 ≤ α i)
    (hmax : ∀ i ∈ H, α i ≤ α k) :
    kapFinset α H ≤ kapFinset α (insert k H) := by
  obtain ⟨l₁, l₂, hs_split, hins_sort, _, _⟩ := sort_insert_of_notMem hk
  rw [kapFinset_def, kapFinset_def, hs_split, hins_sort, List.map_append, List.map_append,
    List.map_cons]
  have hl₁0 : ∀ x ∈ l₁.map α, 0 ≤ x := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiH : i ∈ H := (Finset.mem_sort _).mp (hs_split ▸ List.mem_append_left l₂ hi)
    exact hα i (Finset.mem_insert_of_mem hiH)
  have hl₂0 : ∀ x ∈ l₂.map α, 0 ≤ x := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiH : i ∈ H := (Finset.mem_sort _).mp (hs_split ▸ List.mem_append_right l₁ hi)
    exact hα i (Finset.mem_insert_of_mem hiH)
  have hl₂M : ∀ x ∈ l₂.map α, x ≤ α k := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiH : i ∈ H := (Finset.mem_sort _).mp (hs_split ▸ List.mem_append_right l₁ hi)
    exact hmax i hiH
  exact (listKapAux_le_listKapAux_append 0 (l₁.map α ++ l₂.map α) [α k]).trans
    (listKapAux_bubble_insert 0 (l₁.map α) (l₂.map α) hl₁0 hl₂0 hl₂M)

/-- Lower bound on the increment `kapFinset α (insert k H) - kapFinset α H` when `k ∉ H` has
strictly larger value `M_K = α k > M_H = maxFinset α H > 0`:
`M_H * (transfiniteU (M_K / M_H) - transfiniteU 1) ≤ kapFinset α (insert k H) - kapFinset α H`. -/
theorem kapFinset_insert_gt_sub_ge {α : OmegaIdx → ℝ} {H : Finset OmegaIdx}
    {k : OmegaIdx} (hk : k ∉ H) (hα : ∀ i ∈ insert k H, 0 ≤ α i)
    (hMH_pos : 0 < maxFinset α H) (hMK_gt : maxFinset α H < α k) :
    maxFinset α H * (transfiniteU (α k / maxFinset α H) - transfiniteU 1) ≤
      kapFinset α (insert k H) - kapFinset α H := by
  let M_H := maxFinset α H
  let M_K := α k
  obtain ⟨l₁, l₂, hs_split, hins_sort, _, _⟩ := sort_insert_of_notMem hk
  let xs : List ℝ := (l₁ ++ l₂).map α
  have hxs_len : xs.length = H.card := by
    dsimp only [xs]; rw [List.length_map, ← hs_split, Finset.length_sort]
  have hxs0 : ∀ j < H.card, 0 ≤ xs.getD j 0 := by
    intro j hj
    rw [← hxs_len] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hmem : xs[j] ∈ xs := List.getElem_mem hj
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
    have hiH : i ∈ H := (Finset.mem_sort _).mp (hs_split ▸ hi)
    rw [← heq]
    exact hα i (Finset.mem_insert_of_mem hiH)
  have hxs_le : ∀ j < H.card, xs.getD j 0 ≤ M_H := by
    intro j hj
    rw [← hxs_len] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hmem : xs[j] ∈ xs := List.getElem_mem hj
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
    have hiH : i ∈ H := (Finset.mem_sort _).mp (hs_split ▸ hi)
    rw [← heq]
    exact le_maxFinset_of_mem α hiH
  have hl₁0 : ∀ x ∈ l₁.map α, 0 ≤ x := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hα i (Finset.mem_insert_of_mem ((Finset.mem_sort _).mp
      (hs_split ▸ List.mem_append_left l₂ hi)))
  have hl₂0 : ∀ x ∈ l₂.map α, 0 ≤ x := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hα i (Finset.mem_insert_of_mem ((Finset.mem_sort _).mp
      (hs_split ▸ List.mem_append_right l₁ hi)))
  have hl₂M : ∀ x ∈ l₂.map α, x ≤ M_K := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiH : i ∈ H := (Finset.mem_sort _).mp (hs_split ▸ List.mem_append_right l₁ hi)
    exact (le_maxFinset_of_mem α hiH).trans hMK_gt.le
  have hK_bubble :
      continuedComp Real.sqrt (fun j ↦ (xs.getD j 0) ^ (2 ^ (j + 1))) H.card (M_K ^ (2 ^ H.card)) ≤
        kapFinset α (insert k H) := by
    have hMK0 : 0 ≤ M_K := hMH_pos.le.trans hMK_gt.le
    have hb := listKapAux_bubble_insert 0 (l₁.map α) (l₂.map α) hl₁0 hl₂0 hl₂M
    rw [← List.map_append] at hb
    rw [listKapAux_append_singleton_eq_continuedComp xs M_K, abs_of_nonneg hMK0, hxs_len] at hb
    rw [kapFinset_def, hins_sort, List.map_append, List.map_cons]
    exact hb
  have hH_eq :
      kapFinset α H =
        continuedComp Real.sqrt (fun j ↦ (xs.getD j 0) ^ (2 ^ (j + 1))) H.card 0 := by
    rw [kapFinset_def, hs_split, listKapAux_eq_continuedComp, hxs_len]
  have hMK0 : 0 ≤ M_K := hMH_pos.le.trans hMK_gt.le
  have hconc := continuedComp_sub_le_continuedComp_sub strictConcaveOn_sqrt.concaveOn
    monotoneOn_sqrt_Ici_nec mapsTo_sqrt_Ici_nec
    (a := fun j ↦ (xs.getD j 0) ^ (2 ^ (j + 1)))
    (b := fun j ↦ M_H ^ (2 ^ (j + 1))) (n := H.card)
    (fun j hj ↦ pow_nonneg (hxs0 j hj) _)
    (fun j hj ↦ pow_le_pow_left₀ (hxs0 j hj) (hxs_le j hj) _)
    le_rfl (pow_nonneg hMK0 (2 ^ H.card))
  have hscale_u :
      continuedComp Real.sqrt (fun j ↦ M_H ^ (2 ^ (j + 1))) H.card (M_K ^ (2 ^ H.card)) =
        M_H * continuedComp Real.sqrt (fun _ ↦ 1) H.card ((M_K / M_H) ^ (2 ^ H.card)) := by
    have h1 : (fun j : ℕ ↦ M_H ^ (2 ^ (j + 1))) = fun j : ℕ ↦ M_H ^ (2 ^ (j + 1)) * (1 : ℝ) := by
      ext; ring
    have h2 : M_K ^ (2 ^ H.card) = M_H ^ (2 ^ H.card) * (M_K / M_H) ^ (2 ^ H.card) := by
      rw [← mul_pow, mul_div_cancel₀ _ hMH_pos.ne']
    rw [h1, h2]
    exact continuedComp_sqrt_mul hMH_pos.le (n := H.card) (fun _ _ ↦ zero_le_one)
      (pow_nonneg (div_nonneg hMK0 hMH_pos.le) _)
  have hscale_0 :
      continuedComp Real.sqrt (fun j ↦ M_H ^ (2 ^ (j + 1))) H.card 0 =
        M_H * continuedComp Real.sqrt (fun _ ↦ 1) H.card 0 := by
    dsimp only [M_H]
    have h1 : (fun j : ℕ ↦ (maxFinset α H) ^ (2 ^ (j + 1))) =
        fun j : ℕ ↦ (maxFinset α H) ^ (2 ^ (j + 1)) * (1 : ℝ) := by
      ext; ring
    have h2 : (0 : ℝ) = (maxFinset α H) ^ (2 ^ H.card) * 0 := by ring
    rw [h1, h2]
    rw [continuedComp_sqrt_mul hMH_pos.le (n := H.card) (fun _ _ ↦ zero_le_one) le_rfl, mul_zero]
  let r : ℝ := M_K / M_H
  have hr_gt : 1 < r := (one_lt_div hMH_pos).mpr hMK_gt
  have htail_comp :
      transfiniteU r - transfiniteU 1 ≤
        continuedComp Real.sqrt (fun _ ↦ 1) H.card (r ^ (2 ^ H.card)) -
          continuedComp Real.sqrt (fun _ ↦ 1) H.card 0 := by
    let p : ℕ+ := ⟨H.card + 1, Nat.succ_pos H.card⟩
    have hp_sub : p.val - 1 = H.card := rfl
    have hU_r : Tendsto (fun m ↦ kapApprox (transfiniteUSeq r) m) atTop (𝓝 (transfiniteU r)) := by
      rw [transfiniteU_def]
      exact (kapConverges_transfiniteUSeq (zero_le_one.trans hr_gt.le)).tendsto
    have hU_1 : Tendsto (fun m ↦ kapApprox (transfiniteUSeq 1) m) atTop (𝓝 (transfiniteU 1)) := by
      rw [transfiniteU_def]
      exact (kapConverges_transfiniteUSeq zero_le_one).tendsto
    have hev : ∀ᶠ m in atTop,
        kapApprox (transfiniteUSeq r) m - kapApprox (transfiniteUSeq 1) m ≤
          continuedComp Real.sqrt (fun _ ↦ 1) H.card (r ^ (2 ^ H.card)) -
            continuedComp Real.sqrt (fun _ ↦ 1) H.card 0 := by
      refine (eventually_ge_atTop H.card).mono fun m hm ↦ ?_
      have hcut_stab_r := kapApprox_kapCutoffOmega_eq_of_le (fun _ ↦ 1) p
        (zero_le_one.trans hr_gt.le) (show p.val - 1 ≤ m from hm)
      have hcut_stab_0 := kapApprox_kapCutoffOmega_eq_of_le (fun _ ↦ 1) p
        le_rfl (show p.val - 1 ≤ m from hm)
      rw [hp_sub, show (fun k : ℕ ↦ (1 : ℝ) ^ (2 ^ (k + 1))) = fun _ ↦ 1 by ext; exact one_pow _]
        at hcut_stab_r hcut_stab_0
      rw [zero_pow (pow_ne_zero _ two_ne_zero)] at hcut_stab_0
      rw [← hcut_stab_r, ← hcut_stab_0]
      let qk : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      have hstep_conc := continuedComp_sub_le_continuedComp_sub strictConcaveOn_sqrt.concaveOn
        monotoneOn_sqrt_Ici_nec mapsTo_sqrt_Ici_nec
        (a := fun k ↦ (kapCutoffOmega (fun _ ↦ 1) p r
          (WithTop.some (qk k))) ^ (2 ^ (k + 1)))
        (b := fun k ↦ (transfiniteUSeq r
          (WithTop.some (qk k))) ^ (2 ^ (k + 1))) (n := m)
        (fun k _ ↦ pow_nonneg (kapCutoffOmega_nonneg (fun _ _ ↦ zero_le_one)
          (zero_le_one.trans hr_gt.le) _) _)
        (fun k _ ↦ by
          refine pow_le_pow_left₀ (kapCutoffOmega_nonneg (fun _ _ ↦ zero_le_one)
            (zero_le_one.trans hr_gt.le) _) ?_ _
          rw [transfiniteUSeq_coe]
          rcases lt_or_ge (WithTop.some (qk k)) (p : OmegaIdx) with hlt | hge
          · rw [kapCutoffOmega_of_lt _ _ _ hlt]
          · rw [kapCutoffOmega_coe_of_le _ _ _ (WithTop.coe_le_coe.mp hge)]
            exact zero_le_one)
        (pow_nonneg zero_le_one (2 ^ m))
        (pow_le_pow_left₀ zero_le_one hr_gt.le (2 ^ m))
      have hcut1_le : kapApprox (kapCutoffOmega (fun _ ↦ 1) p 0) m ≤
          kapApprox (kapCutoffOmega (fun _ ↦ 1) p 1) m :=
        kapApprox_mono (kapCutoffOmega_nonneg (fun _ _ ↦ zero_le_one) le_rfl) (fun i ↦ by
          cases i using WithTop.recTopCoe with
          | top => rw [kapCutoffOmega_top, kapCutoffOmega_top]; exact zero_le_one
          | coe q =>
            rcases lt_or_ge q p with hlt | hge
            · rw [kapCutoffOmega_of_lt _ _ _ (WithTop.coe_lt_coe.mpr hlt),
                kapCutoffOmega_of_lt _ _ _ (WithTop.coe_lt_coe.mpr hlt)]
            · rw [kapCutoffOmega_coe_of_le _ _ _ hge, kapCutoffOmega_coe_of_le _ _ _ hge]) m
      have hcut_eq_b :
          continuedComp Real.sqrt
              (fun k ↦ (kapCutoffOmega (fun _ ↦ 1) p r
                (WithTop.some (qk k))) ^ (2 ^ (k + 1))) m
              ((1 : ℝ) ^ (2 ^ m)) =
            kapApprox (kapCutoffOmega (fun _ ↦ 1) p 1) m := by
        rw [kapApprox_def, kapCutoffOmega_top]
        refine continuedComp_congr fun k _ ↦ ?_
        rcases lt_or_ge (WithTop.some (qk k)) (p : OmegaIdx) with hlt | hge
        · rw [kapCutoffOmega_of_lt _ _ _ hlt, kapCutoffOmega_of_lt _ _ _ hlt]
        · rw [kapCutoffOmega_coe_of_le _ _ _ (WithTop.coe_le_coe.mp hge),
            kapCutoffOmega_coe_of_le _ _ _ (WithTop.coe_le_coe.mp hge)]
      have hcut_eq_a :
          continuedComp Real.sqrt
              (fun k ↦ (kapCutoffOmega (fun _ ↦ 1) p r
                (WithTop.some (qk k))) ^ (2 ^ (k + 1))) m
              (r ^ (2 ^ m)) =
            kapApprox (kapCutoffOmega (fun _ ↦ 1) p r) m := by
        rw [kapApprox_def, kapCutoffOmega_top]
      rw [kapApprox_def, kapApprox_def, transfiniteUSeq_top, transfiniteUSeq_top]
      have hseq1 :
          (fun k : ℕ ↦ (transfiniteUSeq 1 (WithTop.some (qk k))) ^
              (2 ^ (k + 1))) =
            fun k : ℕ ↦ (transfiniteUSeq r (WithTop.some (qk k))) ^
              (2 ^ (k + 1)) := by
        ext k; simp only [transfiniteUSeq_coe]
      rw [hseq1]
      change continuedComp Real.sqrt _ m _ - continuedComp Real.sqrt _ m _ ≤
        continuedComp Real.sqrt _ m _ - continuedComp Real.sqrt _ m _ at hstep_conc
      rw [hcut_eq_a, hcut_eq_b] at hstep_conc
      linarith
    exact le_of_tendsto (hU_r.sub hU_1) hev
  have hmul_le := mul_le_mul_of_nonneg_left htail_comp hMH_pos.le
  rw [hH_eq]
  linarith

/-- Finite-subset Cauchy supremum with explicit `transfiniteUInv` enclosure: if `0 ≤ α i` for all
`i : OmegaIdx` and `KapFinsetCauchy α`, then `{α k | k : ℕ+}` admits a least upper bound
`M : ℝ`, and for every `ε > 0` there is a nonempty finite set `H : Finset OmegaIdx` such that
`M ∈ [maxFinset α (H.erase ⊤), M_H * U⁻¹(ε / M_H + U(1))]` when `M_H = maxFinset α H > 0` and
`M ∈ [0, ε]` when `M_H = 0`. -/
theorem exists_isLUB_range_pnat_of_kapFinsetCauchy {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hc : KapFinsetCauchy α) :
    (∃ M : ℝ, IsLUB {x | ∃ k : ℕ+, x = α k} M) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : Finset OmegaIdx, H.Nonempty ∧
        (0 < maxFinset α H →
          ∀ M : ℝ, IsLUB {x | ∃ k : ℕ+, x = α k} M →
            M ∈ Set.Icc (maxFinset α (H.erase ⊤))
              (maxFinset α H * transfiniteUInv (ε / maxFinset α H + transfiniteU 1))) ∧
        (maxFinset α H = 0 →
          ∀ M : ℝ, IsLUB {x | ∃ k : ℕ+, x = α k} M → M ∈ Set.Icc 0 ε) := by
  have hencl : ∀ ε : ℝ, 0 < ε → ∃ H : Finset OmegaIdx, H.Nonempty ∧
      (0 < maxFinset α H →
        ∀ k : ℕ+, α k < maxFinset α H * transfiniteUInv (ε / maxFinset α H + transfiniteU 1)) ∧
      (maxFinset α H = 0 → ∀ k : ℕ+, α k < ε) := by
    intro ε hε
    obtain ⟨H₀, hH₀⟩ := hc (ε / 2) (half_pos hε)
    let H : Finset OmegaIdx := insert ((1 : ℕ+) : OmegaIdx) H₀
    have hH_ne : H.Nonempty := ⟨((1 : ℕ+) : OmegaIdx), Finset.mem_insert_self _ _⟩
    have hH_sub : H₀ ⊆ H := Finset.subset_insert _ _
    have hH_cauchy : ∀ K : Finset OmegaIdx, H ⊆ K → |kapFinset α K - kapFinset α H| < ε := by
      intro K hHK
      have h1 := hH₀ K (hH_sub.trans hHK)
      have h2 := hH₀ H hH_sub
      calc |kapFinset α K - kapFinset α H|
          = |(kapFinset α K - kapFinset α H₀) - (kapFinset α H - kapFinset α H₀)| := by ring_nf
        _ ≤ |kapFinset α K - kapFinset α H₀| + |kapFinset α H - kapFinset α H₀| := abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    refine ⟨H, hH_ne, ?_, ?_⟩
    · intro hMH_pos k
      let M_H := maxFinset α H
      have hU1_lt : transfiniteU 1 < ε / M_H + transfiniteU 1 :=
        lt_add_of_pos_left _ (div_pos hε hMH_pos)
      have hUinv_gt : 1 < transfiniteUInv (ε / M_H + transfiniteU 1) :=
        (lt_transfiniteUInv_iff le_rfl hU1_lt.le).mpr hU1_lt
      have hMH_lt_rhs : M_H < M_H * transfiniteUInv (ε / M_H + transfiniteU 1) :=
        lt_mul_of_one_lt_right hMH_pos hUinv_gt
      rcases le_or_gt (α k) M_H with hle | hgt
      · exact hle.trans_lt hMH_lt_rhs
      · have hk_not : ((k : ℕ+) : OmegaIdx) ∉ H := fun hkH ↦
          not_lt_of_ge (le_maxFinset_of_mem α hkH) hgt
        let K : Finset OmegaIdx := insert ((k : ℕ+) : OmegaIdx) H
        have hK_ge : kapFinset α H ≤ kapFinset α K :=
          kapFinset_insert_max_ge_kapFinset hk_not (fun i _ ↦ hα i)
            (fun j hj ↦ (le_maxFinset_of_mem α hj).trans hgt.le)
        have hsub_lt : kapFinset α K - kapFinset α H < ε := by
          have habs := hH_cauchy K (Finset.subset_insert _ _)
          rwa [abs_of_nonneg (sub_nonneg.mpr hK_ge)] at habs
        have hlow := kapFinset_insert_gt_sub_ge hk_not (fun i _ ↦ hα i) hMH_pos hgt
        have hU_lt : transfiniteU (α k / M_H) < ε / M_H + transfiniteU 1 := by
          have hmul_lt : M_H * (transfiniteU (α k / M_H) - transfiniteU 1) < ε :=
            hlow.trans_lt hsub_lt
          have hdiv := div_lt_div_of_pos_right hmul_lt hMH_pos
          rw [mul_div_cancel_left₀ _ hMH_pos.ne'] at hdiv
          linarith
        have h1_le : 1 ≤ α k / M_H := (one_le_div hMH_pos).mpr hgt.le
        have hdiv_lt : α k / M_H < transfiniteUInv (ε / M_H + transfiniteU 1) :=
          (lt_transfiniteUInv_iff h1_le hU1_lt.le).mpr hU_lt
        exact (div_lt_iff₀' hMH_pos).mp hdiv_lt
    · intro hMH_zero k
      by_cases hkH : ((k : ℕ+) : OmegaIdx) ∈ H
      · have hle : α k ≤ 0 := hMH_zero ▸ le_maxFinset_of_mem α hkH
        exact hle.trans_lt hε
      · let K : Finset OmegaIdx := insert ((k : ℕ+) : OmegaIdx) H
        have hK_ge : kapFinset α H ≤ kapFinset α K :=
          kapFinset_insert_max_ge_kapFinset hkH (fun i _ ↦ hα i) (fun j hj ↦ by
            have hj0 : α j ≤ 0 := hMH_zero ▸ le_maxFinset_of_mem α hj
            exact hj0.trans (hα k))
        have hsub_lt : kapFinset α K - kapFinset α H < ε := by
          have habs := hH_cauchy K (Finset.subset_insert _ _)
          rwa [abs_of_nonneg (sub_nonneg.mpr hK_ge)] at habs
        have hH_zero : kapFinset α H = 0 := by
          refine le_antisymm ?_ (kapFinset_nonneg α H)
          rw [kapFinset_def]
          have hle := listKapAux_le_mul_goldenRatio (le_rfl : (0 : ℝ) ≤ 0) 0
            ((H.sort (· ≤ ·)).map α) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          · simpa only [pow_zero, pow_one, zero_mul] using hle
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact hα j
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            exact hMH_zero ▸ le_maxFinset_of_mem α ((Finset.mem_sort _).mp hj)
        have hmem_k : α k ≤ kapFinset α K :=
          le_kapFinset_of_mem (fun i _ ↦ hα i) (Finset.mem_insert_self _ _)
        linarith
  have hbdd : BddAbove {x | ∃ k : ℕ+, x = α k} := by
    obtain ⟨H, _, hpos, hzero⟩ := hencl 1 zero_lt_one
    rcases lt_or_eq_of_le (maxFinset_nonneg (α := α) (Ω := H) fun i _ ↦ hα i) with hgt | heq
    · refine ⟨maxFinset α H * transfiniteUInv (1 / maxFinset α H + transfiniteU 1), ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (hpos hgt k).le
    · refine ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (hzero heq.symm k).le
  have hne : ({x | ∃ k : ℕ+, x = α k} : Set ℝ).Nonempty := ⟨α (1 : ℕ+), ⟨(1 : ℕ+), rfl⟩⟩
  refine ⟨⟨sSup {x | ∃ k : ℕ+, x = α k}, isLUB_csSup hne hbdd⟩, fun ε hε ↦ ?_⟩
  obtain ⟨H, hH_ne, hpos, hzero⟩ := hencl ε hε
  refine ⟨H, hH_ne, ?_, ?_⟩
  · intro hMH_pos M hM
    refine ⟨?_, hM.2 (by rintro _ ⟨k, rfl⟩; exact (hpos hMH_pos k).le)⟩
    rcases eq_or_lt_of_le (maxFinset_nonneg (α := α) (Ω := H.erase ⊤) fun i _ ↦ hα i) with
      heq0 | hpos'
    · rw [← heq0]
      exact (hα (1 : ℕ+)).trans (hM.1 ⟨(1 : ℕ+), rfl⟩)
    · have hne' : (H.erase ⊤).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, maxFinset_empty] at hpos'
        exact lt_irrefl 0 hpos'
      rw [maxFinset_le_iff hne']
      intro i hi
      cases i using WithTop.recTopCoe with
      | top => exact absurd hi (Finset.notMem_erase ⊤ H)
      | coe k => exact hM.1 ⟨k, rfl⟩
  · intro hMH_zero M hM
    refine ⟨?_, hM.2 (by rintro _ ⟨k, rfl⟩; exact (hzero hMH_zero k).le)⟩
    exact (hα (1 : ℕ+)).trans (hM.1 ⟨(1 : ℕ+), rfl⟩)

/-- Every finite-subset Cauchy nonnegative sequence `α : OmegaIdx → ℝ` converges under `kap`. -/
theorem kapConverges_of_kapFinsetCauchy {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hc : KapFinsetCauchy α) : KapConverges α := by
  obtain ⟨⟨M, hM⟩, _⟩ := exists_isLUB_range_pnat_of_kapFinsetCauchy hα hc
  refine kapConverges_of_bddAbove hα ⟨max M (α ⊤), ?_⟩
  rintro _ ⟨i, rfl⟩
  cases i using WithTop.recTopCoe with
  | top => exact le_max_right _ _
  | coe k => exact (hM.1 ⟨k, rfl⟩).trans (le_max_left _ _)

private def prefixFinset (N : ℕ) : Finset OmegaIdx :=
  insert ⊤ ((Finset.range N).image fun k ↦ WithTop.some ⟨k + 1, Nat.succ_pos k⟩)

private def prefList (N : ℕ) : List OmegaIdx :=
  (List.range N).map fun k ↦ WithTop.some ⟨k + 1, Nat.succ_pos k⟩

private def tailPred (N : ℕ) : OmegaIdx → Bool
  | ⊤ => false
  | (k : ℕ+) => decide (N < k.val)

private noncomputable def tailFilter (N : ℕ) (K : Finset OmegaIdx) : List OmegaIdx :=
  (K.sort (· ≤ ·)).filter (tailPred N)

private lemma prefList_pairwise_lt (N : ℕ) : (prefList N).Pairwise (· < ·) := by
  induction N with
  | zero => simp [prefList]
  | succ N ih =>
    rw [prefList, List.range_succ, List.map_append, List.map_singleton]
    refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_singleton] at hb; subst hb; rw [List.mem_range] at hk
    exact WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ hk)

private lemma sort_eq_of_prefixFinset_subset (N : ℕ) {K : Finset OmegaIdx}
    (hK : prefixFinset N ⊆ K) :
    K.sort (· ≤ ·) = prefList N ++ tailFilter N K ++ [⊤] := by
  have hmem_pref : ∀ {x}, x ∈ prefList N ↔
      ∃ k < N, x = WithTop.some ⟨k + 1, Nat.succ_pos k⟩ := fun {x} ↦ by
    simp only [prefList, List.mem_map, List.mem_range]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩
  have hp_spec : ∀ {x}, tailPred N x = true → ∃ k : ℕ+, x = (k : OmegaIdx) ∧ N < k.val := by
    intro x hx; cases x using WithTop.recTopCoe with
    | top => simp [tailPred] at hx
    | coe k => exact ⟨k, rfl, decide_eq_true_eq.mp hx⟩
  have hpref_lt_tail : ∀ a ∈ prefList N, ∀ b ∈ tailFilter N K, a < b := by
    intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := hmem_pref.mp ha
    obtain ⟨k, rfl, hk⟩ := hp_spec (List.mem_filter.mp hb).2
    exact WithTop.coe_lt_coe.mpr (by change j + 1 < k.val; omega)
  have hlt_top : ∀ x ∈ prefList N ++ tailFilter N K, x < (⊤ : OmegaIdx) := by
    intro x hx
    rcases List.mem_append.mp hx with ha | hb
    · obtain ⟨j, _, rfl⟩ := hmem_pref.mp ha; exact WithTop.coe_lt_top _
    · obtain ⟨k, rfl, _⟩ := hp_spec (List.mem_filter.mp hb).2; exact WithTop.coe_lt_top _
  have h12_pair : (prefList N ++ tailFilter N K).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨(prefList_pairwise_lt N).imp le_of_lt,
      (Finset.pairwise_sort _ _).filter _, fun a ha b hb ↦ (hpref_lt_tail a ha b hb).le⟩
  have h12_nodup : (prefList N ++ tailFilter N K).Nodup :=
    List.nodup_append.mpr ⟨List.nodup_iff_pairwise_ne.mpr ((prefList_pairwise_lt N).imp ne_of_lt),
      (Finset.sort_nodup _ _).filter _, fun a ha b hb hab ↦ by
        subst hab; exact lt_irrefl a (hpref_lt_tail a ha a hb)⟩
  refine sorted_eq_of_perm ?_ (Finset.pairwise_sort _ _)
    (List.pairwise_append.mpr ⟨h12_pair, List.pairwise_singleton _ _, fun x hx y hy ↦ by
      rw [List.mem_singleton] at hy; subst hy; exact (hlt_top x hx).le⟩)
  rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_append.mpr
    ⟨h12_nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ by
      rcases List.mem_singleton.mp hy with rfl; subst hxy; exact lt_irrefl _ (hlt_top ⊤ hx)⟩)]
  intro x
  simp only [Finset.mem_sort, List.mem_append, List.mem_singleton, tailFilter, List.mem_filter]
  constructor
  · intro hx
    cases x using WithTop.recTopCoe with
    | top => exact Or.inr rfl
    | coe k =>
      have hk1 : 1 ≤ k.val := k.2
      rcases le_or_gt k.val N with hle | hgt
      · refine Or.inl (Or.inl (hmem_pref.mpr ⟨k.val - 1, by omega, ?_⟩))
        congr 1; apply Subtype.ext; change k.val = k.val - 1 + 1; omega
      · exact Or.inl (Or.inr ⟨hx, by simp [tailPred, hgt]⟩)
  · rintro ((hx | hx) | rfl)
    · obtain ⟨k, hk, rfl⟩ := hmem_pref.mp hx
      exact hK (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
    · exact hx.1
    · exact hK (Finset.mem_insert_self _ _)

private lemma listKapAux_append (d : ℕ) (xs ys : List ℝ) :
    listKapAux d (xs ++ ys) =
      continuedComp Real.sqrt (fun j ↦ (xs.getD j 0) ^ (2 ^ (d + j + 1))) xs.length
        (listKapAux (d + xs.length) ys) := by
  induction xs generalizing d with
  | nil => simp [continuedComp_zero]
  | cons x xs ih =>
    simp only [List.cons_append, listKapAux, List.length_cons, continuedComp_succ,
      List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    congr 2
    rw [ih (d + 1), show d + 1 + xs.length = d + (xs.length + 1) by omega]
    refine congrArg (fun f ↦ continuedComp Real.sqrt f xs.length
      (listKapAux (d + (xs.length + 1)) ys)) ?_
    ext j; simp only [show d + 1 + j + 1 = d + (j + 1) + 1 by omega]

private lemma sqrt_pow_two_pow_succ (d : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    √(z ^ (2 ^ (d + 1))) = z ^ (2 ^ d) := by
  rw [show 2 ^ (d + 1) = 2 ^ d * 2 by ring, pow_mul, Real.sqrt_sq (pow_nonneg hz _)]

private lemma pow_le_listKapAux_append_singleton (d : ℕ) (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 ≤ x) {z : ℝ} (hz : 0 ≤ z) :
    z ^ (2 ^ d) ≤ listKapAux d (xs ++ [z]) := by
  induction xs generalizing d with
  | nil =>
    simp only [List.nil_append, listKapAux, add_zero, sqrt_pow_two_pow_succ d hz, le_rfl]
  | cons x xs ih =>
    have hx0 : 0 ≤ x := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append, listKapAux]
    rw [← sqrt_pow_two_pow_succ d hz]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_left (pow_nonneg hx0 _)).trans
      (add_le_add_right (ih (d + 1) hxs') _))

private lemma listKapAux_append_singleton_le_add (d : ℕ) (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 ≤ x) {z : ℝ} (hz : 0 ≤ z) :
    listKapAux d (xs ++ [z]) ≤ listKapAux d xs + z ^ (2 ^ d) := by
  induction xs generalizing d with
  | nil =>
    simp only [List.nil_append, listKapAux, add_zero, zero_add, sqrt_pow_two_pow_succ d hz, le_rfl]
  | cons x xs ih =>
    have hx0 : 0 ≤ x := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append, listKapAux]
    have hrec := ih (d + 1) hxs'
    have hstep : √(x ^ (2 ^ (d + 1)) + listKapAux (d + 1) (xs ++ [z])) ≤
        √((x ^ (2 ^ (d + 1)) + listKapAux (d + 1) xs) + z ^ (2 ^ (d + 1))) :=
      Real.sqrt_le_sqrt (by linarith)
    refine hstep.trans ?_
    rw [← sqrt_pow_two_pow_succ d hz]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hu : 0 ≤ x ^ (2 ^ (d + 1)) + listKapAux (d + 1) xs :=
      add_nonneg (pow_nonneg hx0 _) (listKapAux_nonneg _ _)
    have hv : 0 ≤ z ^ (2 ^ (d + 1)) := pow_nonneg hz _
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg (x ^ (2 ^ (d + 1)) +
      listKapAux (d + 1) xs), Real.sqrt_nonneg (z ^ (2 ^ (d + 1)))]

private lemma rpow_sqrt_neg_two_pow (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (√x) ^ ((2 : ℝ) ^ (-(d : ℤ))) = x ^ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
    ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  congr 2; omega

private lemma continuedComp_sqrt_const_zero (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    continuedComp Real.sqrt (fun _ ↦ 0) d x = x ^ ((2 : ℝ) ^ (-(d : ℤ))) := by
  induction d generalizing x with
  | zero => simp [continuedComp_zero]
  | succ d ih =>
    rw [continuedComp_succ_right, zero_add, ih (Real.sqrt_nonneg x), rpow_sqrt_neg_two_pow d hx]

private lemma concaveOn_rpow_neg_two_pow {N : ℕ} (hN : 1 ≤ N) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ ((2 : ℝ) ^ (-(N : ℤ)))) :=
  (strictConcaveOn_rpow (by positivity) (by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega)))).concaveOn

private lemma pow_two_pow_rpow_neg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (2 ^ n)) ^ ((2 : ℝ) ^ (-(n : ℤ))) = x := by
  rw [← Real.rpow_natCast x (2 ^ n), ← Real.rpow_mul hx,
    show ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) n,
        ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero], Real.rpow_one]

private lemma kapFinset_prefixFinset {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) (N : ℕ) :
    kapFinset α (prefixFinset N) = kapApprox α N := by
  have hs := sort_eq_of_prefixFinset_subset N (K := prefixFinset N) Subset.rfl
  have hnil : tailFilter N (prefixFinset N) = [] := by
    rw [tailFilter, List.filter_eq_nil_iff]
    intro x hx
    rw [Finset.mem_sort, prefixFinset, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · simp [tailPred]
    · simp [tailPred, Nat.not_lt_of_ge (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
  rw [hnil, List.append_nil] at hs
  rw [kapFinset_def, hs, List.map_append, List.map_singleton,
    listKapAux_append_singleton_eq_continuedComp, List.length_map,
    show (prefList N).length = N by simp [prefList], abs_of_nonneg (hα ⊤), kapApprox_def]
  exact continuedComp_congr fun j hj ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, prefList, List.getElem?_map,
      List.getElem?_range hj]; simp

private lemma kapFinset_eq_continuedComp_of_subset {α : OmegaIdx → ℝ} (N : ℕ)
    {K : Finset OmegaIdx} (hK : prefixFinset N ⊆ K) :
    kapFinset α K =
      continuedComp Real.sqrt
        (fun j ↦ (α (WithTop.some ⟨j + 1, Nat.succ_pos j⟩)) ^ (2 ^ (j + 1))) N
        (listKapAux N ((tailFilter N K).map α ++ [α ⊤])) := by
  rw [kapFinset_def, sort_eq_of_prefixFinset_subset N hK, List.append_assoc, List.map_append,
    listKapAux_append, List.length_map, show (prefList N).length = N by simp [prefList],
    Nat.zero_add, List.map_append, List.map_singleton]
  exact continuedComp_congr fun j hj ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, prefList, List.getElem?_map,
      List.getElem?_range hj]; simp

/-- Every `KapConverges` nonnegative sequence is Cauchy along the directed family of finite sets
`Ω : Finset OmegaIdx`. -/
theorem kapFinsetCauchy_of_kapConverges {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hc : KapConverges α) : KapFinsetCauchy α := by
  obtain ⟨B, hB⟩ := hc.tendsto.bddAbove_range
  let M : ℕ+ → ℝ := fun n ↦ sSup {x | ∃ k : ℕ+, n ≤ k ∧ x = α k}
  have hM : ∀ n : ℕ+, IsLUB {x | ∃ k : ℕ+, n ≤ k ∧ x = α k} (M n) := fun n ↦
    isLUB_csSup ⟨α n, ⟨n, le_rfl, rfl⟩⟩ ⟨B, by rintro _ ⟨k, _, rfl⟩; exact
      (le_kapApprox_coe hα (le_rfl : k.val ≤ k.val)).trans (hB ⟨k.val, rfl⟩)⟩
  have hM0 : ∀ n : ℕ+, 0 ≤ M n := fun n ↦ (hα n).trans ((hM n).1 ⟨n, le_rfl, rfl⟩)
  have hM_anti : ∀ {n m : ℕ+}, n ≤ m → M m ≤ M n := fun {n m} hnm ↦
    (hM m).2 (by rintro _ ⟨k, hmk, rfl⟩; exact (hM n).1 ⟨k, hnm.trans hmk, rfl⟩)
  let L : ℝ := sInf (Set.range M)
  have hM_bdd : BddBelow (Set.range M) := ⟨0, fun _ ⟨m, hm⟩ ↦ hm ▸ hM0 m⟩
  have hM_ne : (Set.range M).Nonempty := ⟨M 1, ⟨1, rfl⟩⟩
  have hL0 : 0 ≤ L := le_csInf hM_ne (by rintro _ ⟨n, rfl⟩; exact hM0 n)
  have hL_le : ∀ n : ℕ+, L ≤ M n := fun n ↦ csInf_le hM_bdd ⟨n, rfl⟩
  have htail_bound : ∀ (N : ℕ) {K : Finset OmegaIdx}, prefixFinset N ⊆ K →
      (α ⊤) ^ (2 ^ N) ≤ listKapAux N ((tailFilter N K).map α ++ [α ⊤]) ∧
        listKapAux N ((tailFilter N K).map α ++ [α ⊤]) ≤
          (M ⟨N + 1, Nat.succ_pos N⟩) ^ (2 ^ N) * Real.goldenRatio + (α ⊤) ^ (2 ^ N) := by
    intro N K _
    have htail0 : ∀ x ∈ (tailFilter N K).map α, 0 ≤ x := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hα i
    have htailM : ∀ x ∈ (tailFilter N K).map α, x ≤ M ⟨N + 1, Nat.succ_pos N⟩ := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hp := (List.mem_filter.mp hi).2
      cases i using WithTop.recTopCoe with
      | top => simp [tailPred] at hp
      | coe k => exact (hM _).1 ⟨k, Nat.succ_le_of_lt (decide_eq_true_eq.mp hp), rfl⟩
    exact ⟨pow_le_listKapAux_append_singleton N _ htail0 (hα ⊤),
      (listKapAux_append_singleton_le_add N _ htail0 (hα ⊤)).trans
        (add_le_add (listKapAux_le_mul_goldenRatio (hM0 _) N _ htail0 htailM) le_rfl)⟩
  have hk_ge_of_prefix : ∀ (N : ℕ) {K : Finset OmegaIdx}, prefixFinset N ⊆ K →
      kapFinset α (prefixFinset N) ≤ kapFinset α K := fun N K hK ↦ by
    rw [kapFinset_prefixFinset hα N, kapFinset_eq_continuedComp_of_subset N hK, kapApprox_def]
    exact continuedComp_mono_right monotoneOn_sqrt_Ici_nec mapsTo_sqrt_Ici_nec
      (fun _ _ ↦ pow_nonneg (hα _) _) (pow_nonneg (hα ⊤) _) (htail_bound N hK).1
  intro ε hε
  rcases eq_or_lt_of_le hL0 with hL_zero | hL_pos
  · have hL_lt : L < ε / Real.goldenRatio := hL_zero ▸ div_pos hε Real.goldenRatio_pos
    obtain ⟨_, ⟨n₀, rfl⟩, hn₀⟩ := (csInf_lt_iff hM_bdd hM_ne).mp hL_lt
    let N : ℕ := n₀.val
    have hN1 : 1 ≤ N := n₀.2
    let n₁ : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
    have hMN : M n₁ ≤ M n₀ :=
      hM_anti (show n₀ ≤ n₁ by change n₀.val ≤ n₀.val + 1; omega)
    refine ⟨prefixFinset N, fun K hK ↦ ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (hk_ge_of_prefix N hK))]
    let T := listKapAux N ((tailFilter N K).map α ++ [α ⊤])
    obtain ⟨hT_low, hT_up⟩ := htail_bound N hK
    have hdiff_conc :
        kapFinset α K - kapFinset α (prefixFinset N) ≤ T ^ ((2 : ℝ) ^ (-(N : ℤ))) - α ⊤ := by
      rw [kapFinset_prefixFinset hα N, kapFinset_eq_continuedComp_of_subset N hK, kapApprox_def]
      have hc0 := continuedComp_sub_le_continuedComp_sub strictConcaveOn_sqrt.concaveOn
        monotoneOn_sqrt_Ici_nec mapsTo_sqrt_Ici_nec
        (a := fun _ ↦ 0)
        (b := fun j ↦ (α (WithTop.some ⟨j + 1, Nat.succ_pos j⟩)) ^ (2 ^ (j + 1)))
        (n := N) (fun _ _ ↦ le_rfl) (fun _ _ ↦ pow_nonneg (hα _) _)
        (pow_nonneg (hα ⊤) _) hT_low
      rwa [continuedComp_sqrt_const_zero N (pow_nonneg (hα ⊤) _),
        continuedComp_sqrt_const_zero N ((pow_nonneg (hα ⊤) _).trans hT_low),
        pow_two_pow_rpow_neg (hα ⊤) N] at hc0
    let u : ℝ := (M n₁) ^ (2 ^ N) * Real.goldenRatio
    let v : ℝ := (α ⊤) ^ (2 ^ N)
    have hT_rpow : T ^ ((2 : ℝ) ^ (-(N : ℤ))) ≤ (u + v) ^ ((2 : ℝ) ^ (-(N : ℤ))) :=
      Real.rpow_le_rpow ((pow_nonneg (hα ⊤) _).trans hT_low) hT_up (by positivity)
    have hsub_conc := (concaveOn_rpow_neg_two_pow hN1).add_sub_le_add_sub
      (s := 0) (b := v) (l := 0) (u := u) le_rfl (pow_nonneg (hα ⊤) _) le_rfl
      (mul_nonneg (pow_nonneg (hM0 _) _) Real.goldenRatio_pos.le)
    simp only [zero_add, add_zero, Real.zero_rpow (zpow_ne_zero _ two_ne_zero), sub_zero]
      at hsub_conc
    have huv : (u + v) ^ ((2 : ℝ) ^ (-(N : ℤ))) - α ⊤ ≤ u ^ ((2 : ℝ) ^ (-(N : ℤ))) := by
      rw [add_comm v u] at hsub_conc
      simpa only [v, pow_two_pow_rpow_neg (hα ⊤) N] using hsub_conc
    have hu_bound : u ^ ((2 : ℝ) ^ (-(N : ℤ))) < ε := by
      dsimp only [u]
      rw [Real.mul_rpow (pow_nonneg (hM0 _) _) Real.goldenRatio_pos.le,
        pow_two_pow_rpow_neg (hM0 n₁) N]
      have hφ_le : Real.goldenRatio ^ ((2 : ℝ) ^ (-(N : ℤ))) ≤ Real.goldenRatio := by
        calc Real.goldenRatio ^ ((2 : ℝ) ^ (-(N : ℤ))) ≤ Real.goldenRatio ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le (by
              rw [zpow_neg, zpow_natCast]
              exact (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))).le)
          _ = Real.goldenRatio := Real.rpow_one _
      calc M n₁ * Real.goldenRatio ^ ((2 : ℝ) ^ (-(N : ℤ)))
          ≤ M n₁ * Real.goldenRatio := mul_le_mul_of_nonneg_left hφ_le (hM0 _)
        _ ≤ M n₀ * Real.goldenRatio := mul_le_mul_of_nonneg_right hMN Real.goldenRatio_pos.le
        _ < (ε / Real.goldenRatio) * Real.goldenRatio :=
            mul_lt_mul_of_pos_right hn₀ Real.goldenRatio_pos
        _ = ε := div_mul_cancel₀ ε Real.goldenRatio_pos.ne'
    linarith
  · let δ : ℝ := min (L / 4) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have h2δ : 2 * δ ≤ ε / 2 := by linarith [min_le_right (L / 4) (ε / 4)]
    have hexp_lim : Tendsto (fun k : ℕ ↦
        ((2 * Real.goldenRatio) ^ ((2 : ℝ) ^ (-(k : ℤ))) - 1) * (L + δ)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
        rw [show (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k by
          ext k; rw [inv_pow, zpow_neg, zpow_natCast]]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hcont : Continuous (fun t : ℝ ↦ (2 * Real.goldenRatio) ^ t) := by
        rw [show (fun t : ℝ ↦ (2 * Real.goldenRatio) ^ t) =
            fun t : ℝ ↦ Real.exp (Real.log (2 * Real.goldenRatio) * t) by
          ext t; exact Real.rpow_def_of_pos (mul_pos two_pos Real.goldenRatio_pos) t]
        exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have h1 := (hcont.continuousAt.tendsto.comp hexp0).sub_const (1 : ℝ)
      rw [Function.comp_def, Real.rpow_zero, sub_self] at h1
      simpa only [zero_mul] using h1.mul_const (L + δ)
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hexp_lim.eventually (gt_mem_nhds (half_pos hε)))
    let n₁ : ℕ+ := ⟨k₁ + 1, Nat.succ_pos k₁⟩
    obtain ⟨_, ⟨n₂, rfl⟩, hn₂⟩ := (csInf_lt_iff hM_bdd hM_ne).mp (lt_add_of_pos_right L hδ_pos)
    let n₀ : ℕ+ := max n₁ n₂
    have hn₀_M : M n₀ < L + δ := (hM_anti (le_max_right n₁ n₂)).trans_lt hn₂
    have hex_p : ∃ x ∈ {x | ∃ k : ℕ+, n₀ ≤ k ∧ x = α k}, L - δ < x := by
      by_contra! hle; linarith [(hM n₀).2 hle, hL_le n₀]
    obtain ⟨_, ⟨p, hp_ge, rfl⟩, hp_gt⟩ := hex_p
    have hexp_p : ((2 * Real.goldenRatio) ^ ((2 : ℝ) ^ (-(p.val : ℤ))) - 1) * (L + δ) < ε / 2 :=
      hk₁ p.val (by
        have : n₁ ≤ p := (le_max_left n₁ n₂).trans hp_ge; change k₁ + 1 ≤ p.val at this; omega)
    let p1 : ℕ+ := ⟨p.val + 1, Nat.succ_pos p.val⟩
    have hMp1 : M p1 < L + δ :=
      (hM_anti (hp_ge.trans (show p ≤ p1 by change p.val ≤ p.val + 1; omega))).trans_lt hn₀_M
    have hAp_le : α p < L + δ := ((hM n₀).1 ⟨p, hp_ge, rfl⟩).trans_lt hn₀_M
    refine ⟨prefixFinset p.val, fun K hK ↦ ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (hk_ge_of_prefix p.val hK))]
    let T := listKapAux p.val ((tailFilter p.val K).map α ++ [α ⊤])
    obtain ⟨hT_low, hT_up⟩ := htail_bound p.val hK
    let d := p.val - 1
    have hp_eq : p.val = d + 1 := (Nat.sub_add_cancel p.2).symm
    let q : ℝ := (2 : ℝ) ^ (-(p.val : ℤ))
    have hq_nn : 0 ≤ q := by positivity
    have hp_sub_conc :
        kapFinset α K - kapFinset α (prefixFinset p.val) ≤
          ((α p) ^ (2 ^ p.val) + T) ^ q - ((α p) ^ (2 ^ p.val) + (α ⊤) ^ (2 ^ p.val)) ^ q := by
      let a_seq : ℕ → ℝ := fun j ↦
        (α (WithTop.some ⟨j + 1, Nat.succ_pos j⟩)) ^ (2 ^ (j + 1))
      have ha_d : a_seq d = (α p) ^ (2 ^ p.val) := by
        dsimp only [a_seq]
        have hp_mk : (WithTop.some ⟨d + 1, Nat.succ_pos d⟩ : OmegaIdx) = (p : OmegaIdx) := by
          apply congrArg WithTop.some; apply Subtype.ext; change d + 1 = p.val; omega
        rw [hp_mk, ← hp_eq]
      rw [kapFinset_prefixFinset hα p.val, kapFinset_eq_continuedComp_of_subset p.val hK,
        kapApprox_def]
      change continuedComp Real.sqrt a_seq p.val T -
          continuedComp Real.sqrt a_seq p.val ((α ⊤) ^ (2 ^ p.val)) ≤ _
      rw [hp_eq, continuedComp_succ_right, continuedComp_succ_right, ha_d]
      have hc0 := continuedComp_sub_le_continuedComp_sub strictConcaveOn_sqrt.concaveOn
        monotoneOn_sqrt_Ici_nec mapsTo_sqrt_Ici_nec
        (a := fun _ ↦ 0) (b := a_seq) (n := d) (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ pow_nonneg (hα _) _) (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (add_le_add (le_rfl : (α p) ^ (2 ^ p.val) ≤ _) hT_low))
      change continuedComp Real.sqrt a_seq d √((α p) ^ (2 ^ p.val) + T) -
          continuedComp Real.sqrt a_seq d √((α p) ^ (2 ^ p.val) + (α ⊤) ^ (2 ^ p.val)) ≤
          continuedComp Real.sqrt (fun _ ↦ 0) d √((α p) ^ (2 ^ p.val) + T) -
          continuedComp Real.sqrt (fun _ ↦ 0) d
            √((α p) ^ (2 ^ p.val) + (α ⊤) ^ (2 ^ p.val)) at hc0
      rw [continuedComp_sqrt_const_zero d (Real.sqrt_nonneg _),
        continuedComp_sqrt_const_zero d (Real.sqrt_nonneg _),
        rpow_sqrt_neg_two_pow d (add_nonneg (pow_nonneg (hα p) _) (listKapAux_nonneg _ _)),
        rpow_sqrt_neg_two_pow d (add_nonneg (pow_nonneg (hα p) _) (pow_nonneg (hα ⊤) _)),
        ← hp_eq] at hc0
      rw [← hp_eq]; exact hc0
    let A := α p
    let C := α ⊤
    let u := (M p1) ^ (2 ^ p.val) * Real.goldenRatio
    have hA0 : 0 ≤ A := hα p
    have hu0 : 0 ≤ u := mul_nonneg (pow_nonneg (hM0 _) _) Real.goldenRatio_pos.le
    have hT_rpow : (A ^ (2 ^ p.val) + T) ^ q ≤ ((A ^ (2 ^ p.val) + C ^ (2 ^ p.val)) + u) ^ q :=
      Real.rpow_le_rpow (add_nonneg (pow_nonneg hA0 _) (listKapAux_nonneg _ _))
        (by dsimp only [u]; linarith) hq_nn
    have hfour := (concaveOn_rpow_neg_two_pow p.2).add_sub_le_add_sub
      (pow_nonneg hA0 (2 ^ p.val)) (le_add_of_nonneg_right (pow_nonneg (hα ⊤) (2 ^ p.val)))
      le_rfl hu0
    change (A ^ 2 ^ p.val + C ^ 2 ^ p.val + u) ^ q - (A ^ 2 ^ p.val + C ^ 2 ^ p.val + 0) ^ q ≤
      (A ^ 2 ^ p.val + u) ^ q - (A ^ 2 ^ p.val + 0) ^ q at hfour
    rw [add_zero, add_zero, pow_two_pow_rpow_neg hA0 p.val] at hfour
    have hφq_ge : 1 ≤ Real.goldenRatio ^ q := Real.one_le_rpow Real.one_lt_goldenRatio.le hq_nn
    have hLD_nn : 0 ≤ L + δ := by linarith
    have hAu_le : A ^ (2 ^ p.val) + u ≤
        2 * ((L + δ) * Real.goldenRatio ^ q) ^ (2 ^ p.val) := by
      have h1 : A ^ (2 ^ p.val) ≤ ((L + δ) * Real.goldenRatio ^ q) ^ (2 ^ p.val) :=
        pow_le_pow_left₀ hA0 (hAp_le.le.trans (le_mul_of_one_le_right hLD_nn hφq_ge)) _
      have h2 : u ≤ ((L + δ) * Real.goldenRatio ^ q) ^ (2 ^ p.val) := by
        dsimp only [u]
        rw [mul_pow, ← Real.rpow_natCast (Real.goldenRatio ^ q) (2 ^ p.val),
          ← Real.rpow_mul Real.goldenRatio_pos.le,
          show q * ((2 ^ p.val : ℕ) : ℝ) = 1 by
            dsimp only [q]; rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) p.val,
              ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero], Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hM0 _) hMp1.le _)
          Real.goldenRatio_pos.le
      linarith
    have hAu_rpow : (A ^ (2 ^ p.val) + u) ^ q ≤ (2 * Real.goldenRatio) ^ q * (L + δ) := by
      have hrp := Real.rpow_le_rpow (add_nonneg (pow_nonneg hA0 _) hu0) hAu_le hq_nn
      rw [Real.mul_rpow zero_le_two (pow_nonneg (mul_nonneg hLD_nn (Real.rpow_nonneg
            Real.goldenRatio_pos.le _)) _),
        pow_two_pow_rpow_neg (mul_nonneg hLD_nn (Real.rpow_nonneg Real.goldenRatio_pos.le _))
          p.val, ← mul_assoc, mul_comm ((2 : ℝ) ^ q) (L + δ), mul_assoc,
        ← Real.mul_rpow zero_le_two Real.goldenRatio_pos.le, mul_comm (L + δ) _] at hrp
      exact hrp
    have hfinal : (2 * Real.goldenRatio) ^ q * (L + δ) - A < ε := by
      have hlt1 : (2 * Real.goldenRatio) ^ q * (L + δ) - (L - δ) =
          ((2 * Real.goldenRatio) ^ q - 1) * (L + δ) + 2 * δ := by ring
      linarith
    linarith

/-- Characterization of transfinite radical convergence via the finite-subset Cauchy criterion:
for any nonnegative sequence `α : OmegaIdx → ℝ`, `KapConverges α ↔ KapFinsetCauchy α`. -/
theorem kapConverges_iff_kapFinsetCauchy {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i) :
    KapConverges α ↔ KapFinsetCauchy α :=
  ⟨kapFinsetCauchy_of_kapConverges hα, kapConverges_of_kapFinsetCauchy hα⟩

/-- Finite-index supremum from convergence: if `0 ≤ α i` for all `i : OmegaIdx` and
`KapConverges α`, then `{α k | k : ℕ+}` admits a least upper bound `M : ℝ`. -/
theorem exists_isLUB_range_pnat_of_kapConverges {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hc : KapConverges α) :
    ∃ M : ℝ, IsLUB {x | ∃ k : ℕ+, x = α k} M := by
  obtain ⟨B, hB⟩ := hc.tendsto.bddAbove_range
  have hbdd : BddAbove {x | ∃ k : ℕ+, x = α k} := by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (le_kapApprox_coe hα (le_rfl : k.val ≤ k.val)).trans (hB ⟨k.val, rfl⟩)
  exact ⟨sSup {x | ∃ k : ℕ+, x = α k}, isLUB_csSup ⟨α (1 : ℕ+), ⟨(1 : ℕ+), rfl⟩⟩ hbdd⟩

/-- Finite-index supremum with explicit `transfiniteUInv` enclosure from convergence: if
`0 ≤ α i` for all `i : OmegaIdx` and `KapConverges α`, then `{α k | k : ℕ+}` admits a least upper
bound `M : ℝ` satisfying the explicit `transfiniteUInv` interval enclosure for every `ε > 0`. -/
theorem exists_isLUB_range_pnat_enclosure_of_kapConverges {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hc : KapConverges α) :
    (∃ M : ℝ, IsLUB {x | ∃ k : ℕ+, x = α k} M) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : Finset OmegaIdx, H.Nonempty ∧
        (0 < maxFinset α H →
          ∀ M : ℝ, IsLUB {x | ∃ k : ℕ+, x = α k} M →
            M ∈ Set.Icc (maxFinset α (H.erase ⊤))
              (maxFinset α H * transfiniteUInv (ε / maxFinset α H + transfiniteU 1))) ∧
        (maxFinset α H = 0 →
          ∀ M : ℝ, IsLUB {x | ∃ k : ℕ+, x = α k} M → M ∈ Set.Icc 0 ε) :=
  exists_isLUB_range_pnat_of_kapFinsetCauchy hα (kapFinsetCauchy_of_kapConverges hα hc)

/-- Witness showing that for `α ≡ 0` and `H = {(1 : OmegaIdx)}`, `maxFinset α H = 0`, so the
degenerate `M_H = 0` enclosure branch is inhabited without dividing by zero. -/
theorem lemma_eleven_zero_maxFinset_witness :
    let α : OmegaIdx → ℝ := fun _ ↦ 0
    let H : Finset OmegaIdx := {((1 : ℕ+) : OmegaIdx)}
    (∀ i, 0 ≤ α i) ∧ KapFinsetCauchy α ∧ H.Nonempty ∧ maxFinset α H = 0 := by
  intro α H
  refine ⟨fun _ ↦ le_rfl, fun ε hε ↦ ⟨∅, fun K _ ↦ ?_⟩,
    ⟨((1 : ℕ+) : OmegaIdx), Finset.mem_singleton_self _⟩, ?_⟩
  · have hK0 : kapFinset α K = 0 := by
      refine le_antisymm ?_ (kapFinset_nonneg α K)
      rw [kapFinset_def]
      have hle := listKapAux_le_mul_goldenRatio (le_rfl : (0 : ℝ) ≤ 0) 0
        ((K.sort (· ≤ ·)).map α)
        (fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact le_rfl)
        (fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact le_rfl)
      simpa only [pow_zero, pow_one, zero_mul] using hle
    simpa [hK0] using hε
  · rw [maxFinset_nonempty α ⟨((1 : ℕ+) : OmegaIdx), Finset.mem_singleton_self _⟩]
    simp [α]

/-! ### 4. Tail suprema necessity and Constructive Herschfeld Convergence Theorem -/

/-- Necessity of tail suprema for convergent transfinite radicals: if `0 ≤ α i` for all
`i : OmegaIdx` and `KapConverges α`, then there exists a sequence `s : ℕ+ → ℝ` such that
`s n = sup_{k ≥ n} α k` for every `n : ℕ+`. -/
theorem exists_nat_tail_isLUB_of_kapConverges {α : OmegaIdx → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hc : KapConverges α) :
    ∃ s : ℕ+ → ℝ, ∀ n : ℕ+, IsLUB {x | ∃ k : ℕ+, n ≤ k ∧ x = α k} (s n) := by
  obtain ⟨B, hB⟩ := hc.tendsto.bddAbove_range
  have hbdd : ∀ n : ℕ+, BddAbove {x | ∃ k : ℕ+, n ≤ k ∧ x = α k} := fun n ↦ by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    exact (le_kapApprox_coe hα (le_rfl : k.val ≤ k.val)).trans (hB ⟨k.val, rfl⟩)
  have hne : ∀ n : ℕ+, ({x | ∃ k : ℕ+, n ≤ k ∧ x = α k} : Set ℝ).Nonempty := fun n ↦
    ⟨α n, ⟨n, le_rfl, rfl⟩⟩
  exact ⟨fun n ↦ sSup {x | ∃ k : ℕ+, n ≤ k ∧ x = α k}, fun n ↦ isLUB_csSup (hne n) (hbdd n)⟩

/-- Ordinary-radical specialization of tail-supremum necessity: if `0 ≤ a k` for all `k : ℕ+` and
`OrdinaryRadicalConverges a`, then there exists a sequence `s : ℕ+ → ℝ` such that
`s n = sup_{k ≥ n} (a k) ^ (2 ^ (-k))` for every `n : ℕ+`. -/
theorem exists_dyadic_tail_isLUB_of_ordinaryRadicalConverges {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hc : OrdinaryRadicalConverges a) :
    ∃ s : ℕ+ → ℝ, ∀ n : ℕ+,
      IsLUB {x | ∃ k : ℕ+, n ≤ k ∧ x = (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))} (s n) := by
  have hkap : KapConverges (ordinaryToKap a) :=
    (ordinaryRadicalConverges_iff_kapConverges ha).mp hc
  obtain ⟨s, hs⟩ := exists_nat_tail_isLUB_of_kapConverges (ordinaryToKap_nonneg ha) hkap
  refine ⟨s, fun n ↦ ?_⟩
  simpa only [ordinaryToKap_coe] using hs n

/-- Constructive Herschfeld's Convergence Theorem: for any nonnegative sequence `a : ℕ+ → ℝ`, the
infinite radical `√(a 1 + √(a 2 + ...))` converges if and only if there exists a sequence
`s : ℕ+ → ℝ` such that `s n = sup_{k ≥ n} (a k) ^ (2 ^ (-k))` for every `n : ℕ+`. -/
theorem constructive_hct_iff {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    OrdinaryRadicalConverges a ↔
      ∃ s : ℕ+ → ℝ, ∀ n : ℕ+,
        IsLUB {x | ∃ k : ℕ+, n ≤ k ∧ x = (a k) ^ ((2 : ℝ) ^ (-(k.val : ℤ)))} (s n) := by
  refine ⟨exists_dyadic_tail_isLUB_of_ordinaryRadicalConverges ha, fun ⟨s, hs⟩ ↦ ?_⟩
  rw [ordinaryRadicalConverges_iff_kapConverges ha]
  refine kapConverges_of_nat_tail_isLUB (ordinaryToKap_nonneg ha) (M := s) fun n ↦ ?_
  simpa only [ordinaryToKap_coe] using hs n

end Papers.arxiv_1907_02700

end
