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

public import PaperLib.Analysis.Convex.ContinuedComposition

import PaperLib.Analysis.Convex.ConcaveExpMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Concave Functions, Continued Arctangents, and Root Concavity

This module formalizes the one-dimensional concave difference inequalities, finite continued
compositions, continued arctangent convergence with explicit truncation error bounds, and root
concavity results from Sections 3–4 and the opening lemma of Section 6 of Ran Gutin,
*Constructive proof of Herschfeld's Convergence Theorem* (`arXiv:1907.02700`, revised
`2020-05-22`). Under the paper's standing convention (Section 2), $\mathbb{R}^+$ denotes the set
of nonnegative real numbers `[0, ∞)` (`Set.Ici (0 : ℝ)`).

1. **Automatic monotonicity and concave increment bounds on `[0, ∞)`**: every concave self-map of
   `[0, ∞)` is automatically nondecreasing (`monotoneOn_of_mapsTo_Ici`), shifted
   increments satisfy `h (x + dx) - h x ≤ h dx - h 0` (`herschfeld_concave_increment_le`), and
   four-point differences satisfy `h (b + u) - h (b + l) ≤ h (s + u) - h (s + l)` for concave `h`
   (`herschfeld_concave_four_point_le`) and strict `<` for strictly concave `h`
   (`herschfeld_strictConcave_four_point_lt`), with equality witnessed by `id`
   (`corollary_one_one_strict_counterexample`).
2. **Monotone concave compositions and finite continued compositions**: composition of a concave
   nondecreasing function with a concave self-map of `[0, ∞)` preserves both concavity and
   monotonicity without separately assuming the inner map is monotone
   (`herschfeld_concave_comp_nondecreasing`); finite continued compositions in both prefix
   form (`Real.continuedComp`) and equal-length tuple form (`finContinuedComp`) reverse
   endpoint differences when additive weights increase (`herschfeld_continuedComp_sub_ge`,
   `herschfeld_finContinuedComp_sub_le`).
3. **Continued arctangents and contractive iteration**: finite-step Cauchy bounds
   (`herschfeld_continued_arctan_step_error_le`), convergence of continued arctangents for
   every nonnegative sequence with uniform error bound `Real.arctan^[n] (Real.pi / 2)`
   (`herschfeld_continued_arctan_converges`), evaluation of the infinite-argument limit
   `lim_{x → ∞} Real.arctan^[n] x = Real.arctan^[n - 1] (Real.pi / 2)` for `n ≥ 1`
   (`herschfeld_tendsto_arctan_iterate_atTop`), vanishing of `Real.arctan^[n] (Real.pi / 2)`
   (`herschfeld_tendsto_iterate_arctan_pi_div_two`), and global iterate convergence to `0` for
   continuous maps satisfying `∀ x ≠ 0, |f x| < |x|`
   (`herschfeld_tendsto_iterate_zero_of_abs_lt`, contrasted with the discontinuous witness
   `herschfeld_not_tendsto_iterate_zero_of_discontinuous`).
4. **Root concavity on `[0, ∞)`**: for every `n : ℕ` with `n > 1` (and more generally every real
   `r > 1`), `x ↦ x ^ (1 / r)` maps `[0, ∞)` into `[0, ∞)` and is strictly concave, concave, and
   nondecreasing on `[0, ∞)` (`herschfeld_strictConcaveOn_root_Ici`,
   `herschfeld_concaveOn_root_Ici`, `herschfeld_mapsTo_root_Ici`,
   `herschfeld_monotoneOn_root_Ici`, `herschfeld_strictConcaveOn_rpow_inv_Ici`,
   `herschfeld_concaveOn_rpow_inv_Ici`).

## Main declarations

* `monotoneOn_of_mapsTo_Ici`
* `herschfeld_concave_increment_le`
* `herschfeld_concave_four_point_le`, `herschfeld_strictConcave_four_point_lt`,
  `corollary_one_one_strict_counterexample`
* `herschfeld_concave_comp_nondecreasing`
* `herschfeld_continuedComp_sub_ge`
* `finContinuedComp`, `finContinuedComp_def`, `finContinuedComp_zero`,
  `finContinuedComp_succ`, `finContinuedComp_comp_val`,
  `finContinuedComp_eq_continuedComp`, `herschfeld_finContinuedComp_sub_le`
* `herschfeld_continued_arctan_step_error_le`, `herschfeld_continued_arctan_converges`,
  `herschfeld_tendsto_arctan_iterate_atTop`,
  `herschfeld_tendsto_iterate_arctan_pi_div_two`,
  `herschfeld_tendsto_iterate_zero_of_abs_lt`,
  `herschfeld_not_tendsto_iterate_zero_of_discontinuous`
* `herschfeld_strictConcaveOn_root_Ici`, `herschfeld_concaveOn_root_Ici`,
  `herschfeld_mapsTo_root_Ici`, `herschfeld_monotoneOn_root_Ici`,
  `herschfeld_strictConcaveOn_rpow_inv_Ici`, `herschfeld_concaveOn_rpow_inv_Ici`

## Source correspondence

Anchored to `constructive-herschfeld.tex` (`arXiv:1907.02700`, revised `2020-05-22`):

* Section 2 and Section 3: standing domain `Set.Ici (0 : ℝ)`
  and automatic monotonicity `monotoneOn_of_mapsTo_Ici`.
* Lemma 1: `herschfeld_concave_increment_le`.
* Corollary 1.1: `herschfeld_concave_four_point_le`,
  `herschfeld_strictConcave_four_point_lt`, `corollary_one_one_strict_counterexample`.
* Lemma 2: `herschfeld_concave_comp_nondecreasing`.
* Lemma 3: `herschfeld_continuedComp_sub_ge`, `finContinuedComp`,
  `finContinuedComp_def`, `finContinuedComp_zero`, `finContinuedComp_succ`,
  `finContinuedComp_comp_val`, `finContinuedComp_eq_continuedComp`,
  `herschfeld_finContinuedComp_sub_le`.
* Section 4:
  `herschfeld_continued_arctan_step_error_le`, `herschfeld_continued_arctan_converges`,
  `herschfeld_tendsto_arctan_iterate_atTop`,
  `herschfeld_tendsto_iterate_arctan_pi_div_two`,
  `herschfeld_tendsto_iterate_zero_of_abs_lt`,
  `herschfeld_not_tendsto_iterate_zero_of_discontinuous`.
* Lemma 4: `herschfeld_strictConcaveOn_root_Ici`,
  `herschfeld_concaveOn_root_Ici`, `herschfeld_mapsTo_root_Ici`,
  `herschfeld_monotoneOn_root_Ici`, `herschfeld_strictConcaveOn_rpow_inv_Ici`,
  `herschfeld_concaveOn_rpow_inv_Ici`.

## Formalization notes

* **Corollary 1.1 (`constructive-herschfeld.tex`, line 195)**:
  the printed statement writes strict `<` (`h (b + u) - h (b + l) < h (s + u) - h (s + l)`) for a
  general concave function `h` with `u > l` and `b > s`, whereas the proof immediately below
  (lines 200–205) establishes and uses the non-strict inequality `≥` (`≤` after swapping sides).
  For affine nondecreasing self-maps of `[0, ∞)` such as `h = id` at `s = 1, b = 2, l = 1, u = 2`,
  both sides equal `1` (`corollary_one_one_strict_counterexample`). Both the non-strict concave
  statement (`herschfeld_concave_four_point_le`, which suffices for Lemma 3) and the strict version
  for strictly concave `h` (`herschfeld_strictConcave_four_point_lt`) are formalized here.
* **Section 4 contractive iteration note (`constructive-herschfeld.tex`, line 267)**: when citing
  Proposition 3.3.4 of Diener (2018) from Bishop-style constructive analysis (where functions on
  intervals are continuous), the informal restatement omits continuity of `f`. For arbitrary
  classical functions `f : ℝ → ℝ` (even self-maps of `[0, ∞)`), `∀ x ≠ 0, |f x| < |x|` alone does
  not imply `f^[n] x → 0` (`herschfeld_not_tendsto_iterate_zero_of_discontinuous`); adding
  `Continuous f` restores the conclusion (`herschfeld_tendsto_iterate_zero_of_abs_lt`), which
  applies directly to `Real.arctan`.
-/

@[expose] public section

namespace Papers.arxiv_1907_02700

open Filter Set Topology Real

/-! ### 1. Automatic monotonicity and concave four-point inequalities on `[0, ∞)` -/


/-- Every concave function `g : ℝ → ℝ` on `[0, ∞)` that maps `[0, ∞)` into `[0, ∞)` is
automatically nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_of_mapsTo_Ici {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g)
    (hmaps : Set.MapsTo g (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ))) :
    MonotoneOn g (Set.Ici (0 : ℝ)) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rcases eq_or_lt_of_le hxy with rfl | hxlt
  · exact le_rfl
  by_contra! hgt
  have hgx : 0 ≤ g x := hmaps hx
  have hgy : 0 ≤ g y := hmaps hy
  let d : ℝ := g x - g y
  have hd_pos : 0 < d := sub_pos.mpr hgt
  have hgx1_pos : 0 < g x + 1 := by linarith
  let a : ℝ := (g y + 1) / (g x + 1)
  let b : ℝ := d / (g x + 1)
  have ha_nonneg : 0 ≤ a := div_nonneg (by linarith) hgx1_pos.le
  have hb_nonneg : 0 ≤ b := div_nonneg hd_pos.le hgx1_pos.le
  have hab : a + b = 1 := by
    dsimp only [a, b, d]
    rw [← add_div, show g y + 1 + (g x - g y) = g x + 1 by ring, div_self hgx1_pos.ne']
  let z : ℝ := x + (g x + 1) / d * (y - x)
  have hyx_pos : 0 < y - x := sub_pos.mpr hxlt
  have hz : z ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ z
    dsimp only [z]
    positivity
  have hgz : 0 ≤ g z := hmaps hz
  have hcomb : a • x + b • z = y := by
    simp only [smul_eq_mul, a, b, z]
    field_simp [hgx1_pos.ne', hd_pos.ne']
    ring
  have hconc := hg.2 hx hz ha_nonneg hb_nonneg hab
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hgx1_pos.le
  have hsimp : (g x + 1) * (a * g x + b * g z) = (g y + 1) * g x + d * g z := by
    dsimp only [a, b]
    field_simp [hgx1_pos.ne']
  rw [hsimp] at hmul
  have hdgz_nonneg : 0 ≤ d * g z := mul_nonneg hd_pos.le hgz
  dsimp only [d] at hmul hdgz_nonneg
  nlinarith



/-- Concave increment inequality on `[0, ∞)`: for any function `h : ℝ → ℝ` concave on `[0, ∞)` and
any `x ≥ 0`, `dx ≥ 0`, one has `h (x + dx) - h x ≤ h dx - h 0`. -/
theorem herschfeld_concave_increment_le {h : ℝ → ℝ}
    (hh : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h) {x dx : ℝ} (hx : 0 ≤ x) (hdx : 0 ≤ dx) :
    h (x + dx) - h x ≤ h dx - h 0 :=
  hh.add_sub_le_sub_zero hx hdx

/-- Non-strict four-point concave difference inequality on `[0, ∞)`: if `h : ℝ → ℝ` is concave on
`[0, ∞)`, `0 ≤ s < b`, and `0 ≤ l < u`, then `h (b + u) - h (b + l) ≤ h (s + u) - h (s + l)`. -/
theorem herschfeld_concave_four_point_le {h : ℝ → ℝ}
    (hh : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h) {s b l u : ℝ}
    (hs : 0 ≤ s) (hsb : s < b) (hl : 0 ≤ l) (hlu : l < u) :
    h (b + u) - h (b + l) ≤ h (s + u) - h (s + l) :=
  hh.add_sub_le_add_sub hs hsb.le hl hlu.le

/-- Strict four-point concave difference inequality on `[0, ∞)`: if `h : ℝ → ℝ` is strictly concave
on `[0, ∞)`, `0 ≤ s < b`, and `0 ≤ l < u`, then `h (b + u) - h (b + l) < h (s + u) - h (s + l)`. -/
theorem herschfeld_strictConcave_four_point_lt {h : ℝ → ℝ}
    (hh : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) h) {s b l u : ℝ}
    (hs : 0 ≤ s) (hsb : s < b) (hl : 0 ≤ l) (hlu : l < u) :
    h (b + u) - h (b + l) < h (s + u) - h (s + l) :=
  hh.add_sub_lt_add_sub hs hsb hl hlu

/-- Counterexample showing that strict inequality `<` fails for general concave nondecreasing
self-maps of `[0, ∞)`: `id` is concave, nondecreasing, and maps `[0, ∞)` to `[0, ∞)`, yet at
`s = 1 < 2 = b` and `l = 1 < 2 = u`, `id (2 + 2) - id (2 + 1) = id (1 + 2) - id (1 + 1)`. -/
theorem corollary_one_one_strict_counterexample :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (id : ℝ → ℝ) ∧
      MonotoneOn (id : ℝ → ℝ) (Set.Ici (0 : ℝ)) ∧
      Set.MapsTo (id : ℝ → ℝ) (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) ∧
      (0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 2 ∧
      ¬ ((id : ℝ → ℝ) ((2 : ℝ) + 2) - id (2 + 1) < id (1 + 2) - id (1 + 1)) := by
  refine ⟨concaveOn_id (convex_Ici 0), monotone_id.monotoneOn _, fun _ hx ↦ hx, ?_, ?_, ?_⟩ <;>
    norm_num

/-! ### 2. Concave monotone compositions and finite continued compositions -/

/-- If `f` and `g` are concave on `[0, ∞)`, `g` maps `[0, ∞)` into `[0, ∞)`, and `f` is
nondecreasing on `[0, ∞)`, then `f ∘ g` is both concave and nondecreasing on `[0, ∞)`. -/
theorem herschfeld_concave_comp_nondecreasing {f g : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (hg : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g)
    (hg_maps : Set.MapsTo g (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    (hfm : MonotoneOn f (Set.Ici (0 : ℝ))) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (f ∘ g) ∧ MonotoneOn (f ∘ g) (Set.Ici (0 : ℝ)) :=
  ⟨hf.comp_monotoneOn_Ici hg hfm hg_maps,
    hfm.comp (monotoneOn_of_mapsTo_Ici hg hg_maps) hg_maps⟩

/-- Nested concave difference inequality for prefix continued compositions: for any concave,
nondecreasing self-map `h` of `[0, ∞)`, sequences `a, b : ℕ → ℝ` with `0 ≤ a k ≤ b k` for `k < n`,
and `0 ≤ l < u`, increasing `a` to `b` shrinks the endpoint difference
`continuedComp h b n u - continuedComp h b n l ≤ continuedComp h a n u - continuedComp h a n l`. -/
theorem herschfeld_continuedComp_sub_ge {h : ℝ → ℝ}
    (hh_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h)
    (hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)))
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    {a b : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, 0 ≤ a k) (hab : ∀ k < n, a k ≤ b k)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    continuedComp h b n u - continuedComp h b n l ≤
      continuedComp h a n u - continuedComp h a n l :=
  continuedComp_sub_le_continuedComp_sub hh_conc hh_mono hh_maps ha hab hl hlu.le

/-- Finite continued additive composition `h (a 0 + h (a 1 + ... + h (a (n - 1) + x) ...))` of a
finite sequence `a : Fin n → ℝ` of length `n` with terminal argument `x`. -/
def finContinuedComp {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) (x : ℝ) : ℝ :=
  Fin.foldr n (fun i acc ↦ h (a i + acc)) x

/-- Unfolding characterization of `finContinuedComp` via `Fin.foldr`. -/
theorem finContinuedComp_def {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) (x : ℝ) :
    finContinuedComp h a x = Fin.foldr n (fun i acc ↦ h (a i + acc)) x :=
  rfl

/-- Base evaluation of `finContinuedComp` on the empty tuple `Fin 0 → ℝ`. -/
@[simp, grind =]
theorem finContinuedComp_zero (h : ℝ → ℝ) (a : Fin 0 → ℝ) (x : ℝ) :
    finContinuedComp h a x = x :=
  rfl

/-- Recursive head-tail step of `finContinuedComp` on `Fin (n + 1) → ℝ`. -/
@[simp, grind =]
theorem finContinuedComp_succ {n : ℕ} (h : ℝ → ℝ) (a : Fin (n + 1) → ℝ) (x : ℝ) :
    finContinuedComp h a x = h (a 0 + finContinuedComp h (fun i ↦ a i.succ) x) :=
  Fin.foldr_succ _ _

/-- Restricting an infinite sequence `a : ℕ → ℝ` to `Fin n` agrees with `Real.continuedComp`. -/
theorem finContinuedComp_comp_val (h : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    finContinuedComp h (fun i : Fin n ↦ a i) x = continuedComp h a n x := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [finContinuedComp_succ, continuedComp_succ, ← ih]
    rfl

/-- Bridge expressing `finContinuedComp` on `a : Fin n → ℝ` in terms of `Real.continuedComp` on
its zero-extended sequence `ℕ → ℝ`. -/
theorem finContinuedComp_eq_continuedComp {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) (x : ℝ) :
    finContinuedComp h a x =
      continuedComp h (fun k ↦ if hk : k < n then a ⟨k, hk⟩ else 0) n x := by
  rw [← finContinuedComp_comp_val]
  congr 1
  ext i
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

/-- Nested concave difference inequality for finite sequences `a, b : Fin n → ℝ` of equal length
`n`: if `h` is concave and nondecreasing on `[0, ∞)` and maps `[0, ∞)` into `[0, ∞)`,
`0 ≤ a i ≤ b i` for all `i : Fin n`, and `0 ≤ l < u`, then
`finContinuedComp h b u - finContinuedComp h b l ≤
  finContinuedComp h a u - finContinuedComp h a l`. -/
theorem herschfeld_finContinuedComp_sub_le {n : ℕ} {h : ℝ → ℝ}
    (hh_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h)
    (hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)))
    (hh_maps : Set.MapsTo h (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    finContinuedComp h b u - finContinuedComp h b l ≤
      finContinuedComp h a u - finContinuedComp h a l := by
  rw [finContinuedComp_eq_continuedComp, finContinuedComp_eq_continuedComp,
    finContinuedComp_eq_continuedComp, finContinuedComp_eq_continuedComp]
  refine herschfeld_continuedComp_sub_ge hh_conc hh_mono hh_maps (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    hl hlu
  · simp only [hk, ↓reduceDIte]
    exact ha ⟨k, hk⟩
  · simp only [hk, ↓reduceDIte]
    exact hab ⟨k, hk⟩

/-! ### 3. Continued arctangents and contractive iteration to zero -/

/-- Finite-step error bound for continued arctangents with nonnegative terms `a k ≥ 0`: for every
`n ≤ m`, the difference `continuedComp Real.arctan a m 0 - continuedComp Real.arctan a n 0` is
nonnegative and bounded above by `Real.arctan^[n] (Real.pi / 2)`. -/
theorem herschfeld_continued_arctan_step_error_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {n m : ℕ} (hnm : n ≤ m) :
    0 ≤ continuedComp Real.arctan a m 0 - continuedComp Real.arctan a n 0 ∧
      continuedComp Real.arctan a m 0 - continuedComp Real.arctan a n 0 ≤
        Real.arctan^[n] (Real.pi / 2) := by
  have hmaps : Set.MapsTo Real.arctan (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
    fun x (hx : 0 ≤ x) ↦ by rw [Set.mem_Ici, ← Real.arctan_zero]; exact Real.arctan_mono hx
  have hmono : MonotoneOn Real.arctan (Set.Ici (0 : ℝ)) := Real.arctan_mono.monotoneOn _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  let tail : ℝ := continuedComp Real.arctan (fun j ↦ a (n + j)) k 0
  have htail_nn : 0 ≤ tail := continuedComp_nonneg hmaps (fun j _ ↦ ha (n + j)) le_rfl
  have htail_le : tail ≤ Real.pi / 2 := by
    dsimp only [tail]
    cases k with
    | zero => exact div_nonneg Real.pi_pos.le zero_le_two
    | succ j => exact (Real.arctan_lt_pi_div_two _).le
  have hsplit : continuedComp Real.arctan a (n + k) 0 = continuedComp Real.arctan a n tail :=
    continuedComp_add Real.arctan a n k 0
  rw [hsplit]
  constructor
  · exact sub_nonneg.mpr (continuedComp_mono_right hmono hmaps (fun j _ ↦ ha j) le_rfl htail_nn)
  · have hupper : continuedComp Real.arctan a n tail ≤
        continuedComp Real.arctan a n (Real.pi / 2) :=
      continuedComp_mono_right hmono hmaps (fun j _ ↦ ha j) htail_nn htail_le
    have hpi_pos : 0 < Real.pi / 2 := div_pos Real.pi_pos two_pos
    have hconc := herschfeld_continuedComp_sub_ge concaveOn_arctan_Ici hmono hmaps
      (a := fun _ ↦ 0) (b := a) (n := n) (fun _ _ ↦ le_rfl) (fun j _ ↦ ha j) le_rfl hpi_pos
    rw [continuedComp_const_zero, continuedComp_const_zero] at hconc
    have hatan_zero : ∀ j : ℕ, Real.arctan^[j] 0 = 0 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, Real.arctan_zero]
    rw [hatan_zero n, sub_zero] at hconc
    linarith

/-- Every continued arctangent with nonnegative terms `a k ≥ 0` converges to a limit
`L ∈ [0, π / 2]`, with truncation error `0 ≤ L - continuedComp Real.arctan a n 0 ≤
  Real.arctan^[n] (Real.pi / 2)` for every `n : ℕ`. -/
theorem herschfeld_continued_arctan_converges {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ∃ L ∈ Set.Icc 0 (Real.pi / 2),
      Tendsto (fun n ↦ continuedComp Real.arctan a n 0) atTop (𝓝 L) ∧
        ∀ n, 0 ≤ L - continuedComp Real.arctan a n 0 ∧
          L - continuedComp Real.arctan a n 0 ≤ Real.arctan^[n] (Real.pi / 2) :=
  exists_tendsto_continuedComp_arctan ha

/-- For every `n ≥ 1`, as `x → ∞`, the `n`-fold iterate `Real.arctan^[n] x` converges to
`Real.arctan^[n - 1] (Real.pi / 2)`. -/
theorem herschfeld_tendsto_arctan_iterate_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ Real.arctan^[n] x) atTop (𝓝 (Real.arctan^[n - 1] (Real.pi / 2))) := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hfun : (fun x : ℝ ↦ Real.arctan^[n] x) =
      (fun y : ℝ ↦ Real.arctan^[n - 1] y) ∘ Real.arctan := by
    ext x
    calc Real.arctan^[n] x = Real.arctan^[(n - 1) + 1] x := by rw [hn_eq]
      _ = Real.arctan^[n - 1] (Real.arctan x) := Function.iterate_succ_apply _ _ _
      _ = ((fun y ↦ Real.arctan^[n - 1] y) ∘ Real.arctan) x := rfl
  rw [hfun]
  have hatan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  exact ((Real.continuous_arctan.iterate (n - 1)).continuousAt).tendsto.comp hatan

/-- The iterated arctangent error bound `Real.arctan^[n] (Real.pi / 2)` converges to `0` as
`n → ∞`. -/
theorem herschfeld_tendsto_iterate_arctan_pi_div_two :
    Tendsto (fun n ↦ Real.arctan^[n] (Real.pi / 2)) atTop (𝓝 0) :=
  tendsto_iterate_arctan_zero (Real.pi / 2)

/-- For any continuous function `f : ℝ → ℝ` satisfying `|f x| < |x|` for all `x ≠ 0`, the iterates
`f^[n] x` converge to `0` as `n → ∞` from every initial point `x : ℝ`. -/
theorem herschfeld_tendsto_iterate_zero_of_abs_lt {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lt : ∀ x ≠ 0, |f x| < |x|) (x : ℝ) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0) :=
  tendsto_iterate_zero_of_abs_lt hf_cont hf_lt x

/-- Discontinuous counterexample on `[0, ∞)` showing that continuity of `f` cannot be dropped in
`herschfeld_tendsto_iterate_zero_of_abs_lt`: there exists `f : ℝ → ℝ` mapping `[0, ∞)` into
`[0, ∞)` such that `|f x| < |x|` for every `x ≠ 0`, yet `f^[n] 2` does not converge to `0`. -/
theorem herschfeld_not_tendsto_iterate_zero_of_discontinuous :
    ∃ f : ℝ → ℝ, Set.MapsTo f (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) ∧
      ¬ Continuous f ∧ (∀ x ≠ 0, |f x| < |x|) ∧
      ¬ Tendsto (fun n ↦ f^[n] 2) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun x ↦ if 1 < x then (x + 1) / 2 else max x 0 / 2
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x (hx : 0 ≤ x)
    change 0 ≤ f x
    dsimp only [f]
    split_ifs with h1
    · linarith
    · positivity
  · intro hcont
    have hinv0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
    have hseq : Tendsto (fun n : ℕ ↦ 1 + (n + 1 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv0
    have hlim1 : Tendsto (fun n : ℕ ↦ f (1 + (n + 1 : ℝ)⁻¹)) atTop (𝓝 (f 1)) :=
      hcont.continuousAt.tendsto.comp hseq
    have hf_seq : ∀ n : ℕ, f (1 + (n + 1 : ℝ)⁻¹) = 1 + (n + 1 : ℝ)⁻¹ / 2 := fun n ↦ by
      have hgt : 1 < 1 + (n + 1 : ℝ)⁻¹ := by
        have hpos : 0 < (n + 1 : ℝ)⁻¹ := by positivity
        linarith
      simp only [f, ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]
      ring
    have hlim2 : Tendsto (fun n : ℕ ↦ f (1 + (n + 1 : ℝ)⁻¹)) atTop (𝓝 1) := by
      rw [funext hf_seq]
      simpa only [add_zero, zero_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hinv0.div_const 2)
    have heq : f 1 = 1 := tendsto_nhds_unique hlim1 hlim2
    simp only [f, lt_irrefl, ↓reduceIte] at heq
    norm_num at heq
  · intro x hx
    dsimp only [f]
    split_ifs with h1
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · rcases lt_or_ge x 0 with hx_neg | hx_nn
      · rw [max_eq_right hx_neg.le, zero_div, abs_zero]
        exact abs_pos.mpr hx
      · rw [max_eq_left hx_nn, abs_div, abs_two]
        exact half_lt_self (abs_pos.mpr hx)
  · have h_gt_one : ∀ n : ℕ, 1 < f^[n] 2 := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        simp only [f, ite_eq_left_iff.mpr fun h ↦ (h ih).elim]
        linarith
    intro hlim
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun n ↦ (h_gt_one n).le
    norm_num at hle

/-! ### 4. Concavity of `n`-th roots and real roots on `[0, ∞)` -/

/-- For every real exponent `r > 1`, the root map `x ↦ x ^ (1 / r)` is strictly concave on
`[0, ∞)`. -/
theorem herschfeld_strictConcaveOn_rpow_inv_Ici {r : ℝ} (hr : 1 < r) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 / r)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  exact strictConcaveOn_rpow (one_div_pos.mpr hr_pos) ((div_lt_one hr_pos).mpr hr)

/-- For every real exponent `r > 1`, the root map `x ↦ x ^ (1 / r)` is concave on `[0, ∞)`. -/
theorem herschfeld_concaveOn_rpow_inv_Ici {r : ℝ} (hr : 1 < r) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 / r)) :=
  (herschfeld_strictConcaveOn_rpow_inv_Ici hr).concaveOn

/-- For every natural number `n > 1`, the root map `x ↦ x ^ (1 / (n : ℝ))` is strictly concave on
`[0, ∞)`. -/
theorem herschfeld_strictConcaveOn_root_Ici {n : ℕ} (hn : 1 < n) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 / (n : ℝ))) :=
  herschfeld_strictConcaveOn_rpow_inv_Ici (Nat.one_lt_cast.mpr hn)

/-- For every natural number `n > 1`, the root map `x ↦ x ^ (1 / (n : ℝ))` is concave on
`[0, ∞)`. -/
theorem herschfeld_concaveOn_root_Ici {n : ℕ} (hn : 1 < n) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 / (n : ℝ))) :=
  (herschfeld_strictConcaveOn_root_Ici hn).concaveOn

/-- For every natural number `n`, the root map `x ↦ x ^ (1 / (n : ℝ))` maps `[0, ∞)` into
`[0, ∞)`. -/
theorem herschfeld_mapsTo_root_Ici (n : ℕ) :
    Set.MapsTo (fun x : ℝ ↦ x ^ (1 / (n : ℝ))) (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  fun _ hx ↦ rpow_nonneg hx _

/-- For every natural number `n > 1`, the root map `x ↦ x ^ (1 / (n : ℝ))` is nondecreasing on
`[0, ∞)`. -/
theorem herschfeld_monotoneOn_root_Ici {n : ℕ} (hn : 1 < n) :
    MonotoneOn (fun x : ℝ ↦ x ^ (1 / (n : ℝ))) (Set.Ici (0 : ℝ)) :=
  monotoneOn_of_mapsTo_Ici (herschfeld_concaveOn_root_Ici hn) (herschfeld_mapsTo_root_Ici n)

end Papers.arxiv_1907_02700

end
