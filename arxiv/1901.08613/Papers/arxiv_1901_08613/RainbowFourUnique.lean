module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kean Fallon, Colin Giles, Hunter Rehm, Simon Wagner, Nathan Warnberg, "Rainbow numbers of [n] for
sum_{i=1}^{k-1} x_i = x_k", arXiv:1901.08613 (Australasian Journal of Combinatorics 77(1) (2020),
1-8), https://arxiv.org/abs/1901.08613. Original paper copyright (c) 2019-2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_1901_08613.Defs
public import Papers.arxiv_1901_08613.GeneralLowerBound

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rainbow Number and Unique Extremal Coloring for $x_1 + x_2 + x_3 = x_4$

Formalizes the remainder of Section 3 of Fallon, Giles, Rehm, Wagner, and
Warnberg, *Rainbow numbers of $[n]$ for $\sum_{i=1}^{k-1} x_i = x_k$* (arXiv:1901.08613;
*Australasian Journal of Combinatorics* 77(1) (2020), 1–8): Proposition 3.4, Lemma 3.5,
and Theorem 3.6.

## Main declarations

- `Papers.arxiv_1901_08613.extremalFourColoring`: the canonical extremal
  $((n + 5) / 2)$-coloring of `[n]` for `n ≥ 5` odd.
- `Papers.arxiv_1901_08613.rainbowNumber_schurEq_four_odd`,
  `Papers.arxiv_1901_08613.unique_ordered_extremal_schurEq_four`,
  `Papers.arxiv_1901_08613.existsUnique_perm_extremal_schurEq_four`,
  `Papers.arxiv_1901_08613.existsUnique_perm_isExtremalColoring_schurEq_four`: Proposition 3.4
  proving $\mathrm{rb}([n], x_1 + x_2 + x_3 = x_4) = \frac{1}{2}(n + 7)$ and uniqueness of the
  extremal coloring (both in ordered normalized form and up to a unique color permutation) for all
  odd $n \ge 5$.
- `Papers.arxiv_1901_08613.ineq_star_upper`, `Papers.arxiv_1901_08613.ineq_star_lower`:
  Inequality `(*)` from the proof of Proposition 3.4.
- `Papers.arxiv_1901_08613.rainbowNumber_schurEq_four_succ_le`: Lemma 3.5 proving
  $\mathrm{rb}([n + 1], x_1 + x_2 + x_3 = x_4) \le \frac{1}{2}(n + 7)$ for odd $n \ge 5$.
- `Papers.arxiv_1901_08613.rainbowNumber_schurEq_four`,
  `Papers.arxiv_1901_08613.rainbowNumber_schurEq_four_real`,
  `Papers.arxiv_1901_08613.rainbowNumber_schurEq_four_intFloor`: Theorem 3.6 proving
  $\mathrm{rb}([n], x_1 + x_2 + x_3 = x_4) = \lfloor \frac{1}{2}(n + 7) \rfloor$ for all
  $n \ge 5$.
- `Papers.arxiv_1901_08613.prop_three_four_ineq_star_index_witness`,
  `Papers.arxiv_1901_08613.propThreeFourLine392Witness`,
  `Papers.arxiv_1901_08613.prop_three_four_line_392_counterexample`: compiling witnesses for
  the proof-step slips at lines 390 and 392 of `main.tex`.

## Source correspondence

- Proposition 3.4 (`main.tex` lines 371–393):
  `extremalFourColoring`, `rainbowNumber_schurEq_four_odd`,
  `unique_ordered_extremal_schurEq_four`, `existsUnique_perm_extremal_schurEq_four`,
  `existsUnique_perm_isExtremalColoring_schurEq_four`, `ineq_star_upper`, `ineq_star_lower`.
- Lemma 3.5 (`main.tex` lines 398–403):
  `rainbowNumber_schurEq_four_succ_le`.
- Theorem 3.6 (`main.tex` lines 409–411):
  `rainbowNumber_schurEq_four`, `rainbowNumber_schurEq_four_real`,
  `rainbowNumber_schurEq_four_intFloor`.

## Formalization notes

- Proposition 3.4 (`main.tex` line 390) invokes Inequality `(*)` (proved for $2 \le j \le
  (n + 3) / 4$) at $j = r - 3 = (n + 3) / 2$, which exceeds $(n + 3) / 4$
  (`prop_three_four_ineq_star_index_witness` at $n = 7$); the upper bound
  $s_{r - j - 1} \le n - j + 2$ holds for all $1 \le j \le r - 2$ directly from
  $s_{r - 2} = n + 1$ and $s_i < s_{i + 1}$ (`ineq_star_upper`).
- Proposition 3.4 (`main.tex` line 392) writes that the color count forces $c(n - 2) = r - 4$ and
  $c(n - 1) = r - 3$; however $n - 2 \in B$, while $[n] \setminus (\{1\} \cup A \cup B) =
  \{n - 1, n\}$, so the forced values are $c(n - 1) = r - 4$ and $c(n) = r - 3$ (refuted at
  $n = 7$ in `prop_three_four_line_392_counterexample`). Also, the $\{s_2 - 1, n - s_2 + 1\}$ pair
  step assumes $s_2 \ge 3$ (for $s_2 = 2$, $c(n - 1) = r - 4 > 2$ directly makes
  $\{1, 2, n - 1, n + 2\}$ rainbow).
- Lemma 3.5 (`main.tex` line 402) cites Theorem 3.6 (written as "Proposition 3.6") instead of
  Proposition 3.4, and Proposition 3.4 (`main.tex` line 377) writes $7 \le k \le n$ in the
  inductive hypothesis while invoking it at $k = 5$ on line 384.
-/

@[expose] public section

namespace Papers.arxiv_1901_08613

/-! ### Canonical extremal coloring and restriction helpers -/

section CanonicalAndRestriction

/-- Canonical extremal coloring of `[n]` (`n ≥ 5` odd) for `x₁ + x₂ + x₃ = x₄`: assigns `0`
(`1` in 1-based colors) to `1 ≤ x < n / 2` and `x - n / 2 + 1` to `n / 2 ≤ x ≤ n`, using
`(n + 5) / 2` colors (`0, ..., (n + 3) / 2`). -/
def extremalFourColoring (n x : ℕ) : Fin ((n + 5) / 2) :=
  let L := n / 2
  if x < L then ⟨0, by omega⟩ else ⟨min (x - L + 1) ((n + 3) / 2), by omega⟩

theorem extremalFourColoring_def (n x : ℕ) :
    extremalFourColoring n x =
      let L := n / 2
      if x < L then ⟨0, by omega⟩ else ⟨min (x - L + 1) ((n + 3) / 2), by omega⟩ :=
  rfl

theorem extremalFourColoring_lt {n x : ℕ} (hx : x < n / 2) :
    extremalFourColoring n x = ⟨0, by omega⟩ := by
  simp [extremalFourColoring, hx]

theorem extremalFourColoring_ge {n x : ℕ} (hn : n % 2 = 1) (hLx : n / 2 ≤ x) (hxn : x ≤ n) :
    extremalFourColoring n x = ⟨x - n / 2 + 1, by omega⟩ := by
  have hnot : ¬ x < n / 2 := not_lt.mpr hLx
  simp only [extremalFourColoring, hnot, ↓reduceIte]
  exact Fin.ext (Nat.min_eq_left (by omega))

/-- For odd `n` and `x ≤ n`, `extremalFourColoring n x` and `lowerBoundColoring n 4 x` have the
same underlying color index. -/
theorem extremalFourColoring_val_eq_lowerBoundColoring {n x : ℕ}
    (hn : n % 2 = 1) (hxn : x ≤ n) :
    (extremalFourColoring n x).1 = (lowerBoundColoring n 4 x).1 := by
  have hL : (minsThreshold (4 - 2) n).toNat = n / 2 := by
    rw [show (4 - 2 : ℕ) = 2 by decide, minsThreshold_two]
    exact Int.toNat_natCast _
  by_cases hx : x < n / 2
  · rw [extremalFourColoring_lt hx, lowerBoundColoring_lt (by omega)]
  · rw [extremalFourColoring_ge hn (not_lt.mp hx) hxn,
      lowerBoundColoring_ge (by omega) hxn]
    simp only [hL]

/-- `extremalFourColoring n` is an exact `((n + 5) / 2)`-coloring of `[n]` for odd `n ≥ 5`. -/
theorem isExactColoring_extremalFourColoring {n : ℕ} (hn5 : 5 ≤ n) (hn : n % 2 = 1) :
    IsExactColoring n ((n + 5) / 2) (extremalFourColoring n) := by
  intro j
  by_cases hj : j.1 = 0
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Fin.ext ?_⟩
    rw [extremalFourColoring_lt (by omega), hj]
  · refine ⟨n / 2 + (j.1 - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
    rw [extremalFourColoring_ge hn (by omega) (by omega)]
    simp only
    omega

/-- `extremalFourColoring n` avoids rainbow solutions to `x₁ + x₂ + x₃ = x₄` in `[n]` for odd
`n ≥ 5`. -/
theorem not_hasRainbowSolution_extremalFourColoring {n : ℕ} (hn5 : 5 ≤ n) (hn : n % 2 = 1) :
    ¬ HasRainbowSolution (schurEq 4) n (extremalFourColoring n) := by
  by_cases h5 : n = 5
  · subst h5
    intro h
    have hsol := h.hasSolution
    rw [hasSolution_schurEq_iff (by decide)] at hsol
    omega
  · have h6 : 4 * (4 - 1) / 2 ≤ n := by omega
    intro h
    apply not_hasRainbowSolution_lowerBoundColoring (k := 4) (n := n) (by decide) h6
    rcases h with ⟨s, hs_sol, hs_inj⟩
    refine ⟨s, hs_sol, fun i j hij ↦ hs_inj (Fin.ext ?_)⟩
    have hi := (Finset.mem_Icc.mp (hs_sol.1 i)).2
    have hj := (Finset.mem_Icc.mp (hs_sol.1 j)).2
    dsimp only [Function.comp_apply] at hij ⊢
    rw [extremalFourColoring_val_eq_lowerBoundColoring hn hi,
      extremalFourColoring_val_eq_lowerBoundColoring hn hj]
    exact congrArg Fin.val hij

/-- `extremalFourColoring n` is ordered (`s₀ < s₁ < ...`) on `[n]` for odd `n ≥ 5`. -/
theorem isOrderedColoring_extremalFourColoring {n : ℕ} (hn5 : 5 ≤ n) (hn : n % 2 = 1) :
    IsOrderedColoring n ((n + 5) / 2) (extremalFourColoring n) := by
  have hex := isExactColoring_extremalFourColoring hn5 hn
  refine ⟨hex, fun i j hij ↦ ?_⟩
  have h_occ : ∀ u : Fin ((n + 5) / 2),
      firstOcc n (extremalFourColoring n) u = if u.1 = 0 then 1 else n / 2 + u.1 - 1 := by
    intro u
    by_cases hu : u.1 = 0
    · simp only [hu, ↓reduceIte]
      have hu0 : u = ⟨0, by omega⟩ := Fin.ext hu
      rw [hu0]
      apply le_antisymm
      · exact firstOcc_le (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          (extremalFourColoring_lt (by omega))
      · exact one_le_firstOcc hex ⟨0, by omega⟩
    · simp only [hu, ↓reduceIte]
      apply le_antisymm
      · refine firstOcc_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Fin.ext ?_)
        rw [extremalFourColoring_ge hn (by omega) (by omega)]
        simp only
        omega
      · by_contra hlt
        have hm := firstOcc_mem_Icc hex u
        have hc := apply_firstOcc hex u
        set a := firstOcc n (extremalFourColoring n) u
        have h1 : 1 ≤ a := (Finset.mem_Icc.mp hm).1
        have h2 : a ≤ n := (Finset.mem_Icc.mp hm).2
        by_cases ha : a < n / 2
        · rw [extremalFourColoring_lt ha] at hc
          exact hu (by simpa using (congrArg Fin.val hc).symm)
        · rw [extremalFourColoring_ge hn (not_lt.mp ha) h2] at hc
          have hval := congrArg Fin.val hc
          simp only at hval
          omega
  rw [h_occ i, h_occ j]
  split_ifs with hi hj hj
  · exact absurd (Fin.ext (hi.trans hj.symm)) (ne_of_lt hij)
  · have : 2 ≤ n / 2 := by omega
    have : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
    omega
  · exact absurd (Fin.ext (by omega : i.1 = j.1)) (ne_of_lt hij)
  · have : i.1 < j.1 := hij
    omega

private lemma rainbow_four_of_all_ne {n r : ℕ} {c : ℕ → Fin r} (a b d e : ℕ)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hd : d ∈ Finset.Icc 1 n) (he : e ∈ Finset.Icc 1 n)
    (hsum : a + b + d = e)
    (hcab : c a ≠ c b) (hcad : c a ≠ c d) (hcae : c a ≠ c e)
    (hcbd : c b ≠ c d) (hcbe : c b ≠ c e) (hcde : c d ≠ c e) :
    HasRainbowSolution (schurEq 4) n c := by
  let s : Fin 4 → ℕ := fun i ↦ match i with | 0 => a | 1 => b | 2 => d | 3 => e
  have hs_mem : ∀ i : Fin 4, s i ∈ Finset.Icc 1 n := by
    intro i
    fin_cases i <;> assumption
  have hcol : Function.Injective (c ∘ s) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [s] at hij
    all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  refine ⟨s, (isSolution_schurEq_four_iff).2 ⟨hs_mem, fun _ _ h ↦ hcol (congrArg c h), hsum⟩,
    hcol⟩

private lemma strictMono_eq_of_endpoints {r : ℕ} {f : Fin r → ℕ} (hf : StrictMono f)
    {i₀ a : ℕ} (hi₀ : i₀ < r) (hr : 0 < r)
    (ha : a ≤ f ⟨i₀, hi₀⟩) (hb : f ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ ≤ a + (r - 1 - i₀)) :
    ∀ j : Fin r, i₀ ≤ j.1 → f j = a + (j.1 - i₀) := by
  have hadd : ∀ i d (hid : i + d < r), f ⟨i, by omega⟩ + d ≤ f ⟨i + d, hid⟩ := by
    intro i d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hid
      have hid' : i + d < r := by omega
      have hlt : f ⟨i + d, hid'⟩ < f ⟨i + (d + 1), hid⟩ :=
        hf (Fin.lt_def.mpr (by simp))
      have := ih hid'
      omega
  intro j hj
  have h1 : f ⟨i₀, hi₀⟩ + (j.1 - i₀) ≤ f j := by
    have h := hadd i₀ (j.1 - i₀) (by omega)
    have hidx : (⟨i₀ + (j.1 - i₀), by omega⟩ : Fin r) = j := Fin.ext (by simp; omega)
    rwa [hidx] at h
  have h2 : f j + (r - 1 - j.1) ≤ f ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
    have h := hadd j.1 (r - 1 - j.1) (by omega)
    have hidx1 : (⟨j.1, j.isLt⟩ : Fin r) = j := Fin.ext rfl
    have hidx2 : (⟨j.1 + (r - 1 - j.1), by omega⟩ : Fin r) =
        ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := Fin.ext (by simp; omega)
    rwa [hidx1, hidx2] at h
  omega

/-- If `1 ≤ m ≤ N` and `c : ℕ → Fin r` attains at least `rainbowNumber (schurEq 4) m` distinct
colors on `{1, ..., m}`, then `c` has a rainbow solution to `schurEq 4` in `[N]`. -/
theorem hasRainbowSolution_of_sub_rainbowNumber_le (m : ℕ) {N r : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    {c : ℕ → Fin r} (hrb : rainbowNumber (schurEq 4) m ≤ ((Finset.Icc 1 m).image c).card) :
    HasRainbowSolution (schurEq 4) N c := by
  classical
  let S : Finset (Fin r) := (Finset.Icc 1 m).image c
  set t := S.card
  have ht_pos : 1 ≤ t := Finset.card_pos.mpr ⟨c 1, Finset.mem_image_of_mem c
    (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)⟩
  let iso : Fin t ≃o S := S.orderIsoOfFin rfl
  let emb : Fin t ↪ Fin r := iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let c_res : ℕ → Fin t := fun x ↦
    if hx : c x ∈ S then iso.symm ⟨c x, hx⟩ else ⟨0, ht_pos⟩
  have h_exact : IsExactColoring m t c_res := by
    intro j
    have hmem : (iso j : Fin r) ∈ S := (iso j).2
    obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hmem
    refine ⟨x, hx, ?_⟩
    have hxS : c x ∈ S := hcx.symm ▸ hmem
    simp only [c_res, hxS, ↓reduceDIte]
    have hsub : (⟨c x, hxS⟩ : S) = iso j := Subtype.ext hcx
    rw [hsub, iso.symm_apply_apply]
  have h_eqOn : Set.EqOn (emb ∘ c_res) c (Set.Icc 1 m) := by
    intro x hx
    have hxS : c x ∈ S := Finset.mem_image_of_mem c (Finset.mem_Icc.mpr hx)
    simp only [Function.comp_apply, c_res, hxS, ↓reduceDIte, emb, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv, Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
      iso.apply_symm_apply]
  have hrb_res := hasRainbowSolution_of_rainbowNumber_le hrb h_exact
  have hrb_emb := hrb_res.comp_injective emb.injective
  exact (hrb_emb.of_eqOn h_eqOn).mono hmN

/-- For an ordered exact `r`-coloring `c` of `[N]` and `m ≤ N`, the colors appearing on `[m]`
form the initial segment `{j : Fin r | j.1 < t}` where `t = ((Icc 1 m).image c).card`. -/
theorem mem_image_Icc_iff_lt_of_isOrdered {m N r : ℕ} (hmN : m ≤ N)
    {c : ℕ → Fin r} (hc : IsOrderedColoring N r c) (j : Fin r) :
    j ∈ (Finset.Icc 1 m).image c ↔ j.1 < ((Finset.Icc 1 m).image c).card := by
  let S : Finset (Fin r) := (Finset.Icc 1 m).image c
  set t := S.card
  have hdown : ∀ u v : Fin r, u ≤ v → v ∈ S → u ∈ S := by
    intro u v huv hv
    obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hv
    have hxN : x ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hmN hx
    have hoccv : firstOcc N c v ≤ x := firstOcc_le hxN hcx
    have hoccu : firstOcc N c u ≤ firstOcc N c v := hc.2.monotone huv
    have h1u : 1 ≤ firstOcc N c u := one_le_firstOcc hc.1 u
    have hxm : x ≤ m := (Finset.mem_Icc.mp hx).2
    refine Finset.mem_image.mpr ⟨firstOcc N c u, Finset.mem_Icc.mpr ⟨h1u, by omega⟩,
      apply_firstOcc hc.1 u⟩
  have hsub : S ⊆ Finset.univ.filter (fun u : Fin r ↦ u.1 < t) := by
    intro u hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have htu : t ≤ u.1 := not_lt.mp hge
    let f : Fin (u.1 + 1) → Fin r := fun a ↦ ⟨a.1, by omega⟩
    have hf_inj : Function.Injective f :=
      fun a b h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
    have himg_sub : (Finset.univ : Finset (Fin (u.1 + 1))).image f ⊆ S := by
      intro w hw
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
      exact hdown (f a) u (Fin.le_def.mpr (by dsimp [f]; omega)) hu
    have hcard := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hcard
    omega
  have htr : t ≤ r := by
    have := Finset.card_le_univ S
    simpa using this
  have hfilt_card : (Finset.univ.filter (fun u : Fin r ↦ u.1 < t)).card = t := by
    let f : Fin t → Fin r := fun a ↦ ⟨a.1, by omega⟩
    have hf_inj : Function.Injective f :=
      fun a b h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
    have heq : Finset.univ.filter (fun u : Fin r ↦ u.1 < t) = Finset.univ.image f := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]; exact a.isLt⟩
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hEq : S = Finset.univ.filter (fun u : Fin r ↦ u.1 < t) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hfilt_card])
  rw [show j ∈ S ↔ j ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < t) from by rw [hEq]]
  simp

/-- For an ordered exact `r`-coloring `c` of `[N]` and `m ≤ N`, `firstOcc N c j ≤ m` holds iff
`j.1 < ((Finset.Icc 1 m).image c).card`. -/
theorem firstOcc_le_iff_lt_card_image {m N r : ℕ} (hmN : m ≤ N)
    {c : ℕ → Fin r} (hc : IsOrderedColoring N r c) (j : Fin r) :
    firstOcc N c j ≤ m ↔ j.1 < ((Finset.Icc 1 m).image c).card := by
  rw [← mem_image_Icc_iff_lt_of_isOrdered hmN hc j]
  constructor
  · intro hle
    exact Finset.mem_image.mpr ⟨firstOcc N c j,
      Finset.mem_Icc.mpr ⟨one_le_firstOcc hc.1 j, hle⟩, apply_firstOcc hc.1 j⟩
  · intro hmem
    obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hmem
    exact (firstOcc_le (Finset.Icc_subset_Icc_right hmN hx) hcx).trans (Finset.mem_Icc.mp hx).2

/-- Restricting an ordered coloring `c` on `[N]` to `[m]` (`m ≤ N`) with `t ≥ 1` colors yields
an ordered exact `t`-coloring `c_res` agreeing in value with `c` on `[m]`. -/
theorem isOrderedColoring_restrict {m N r t : ℕ} (hmN : m ≤ N)
    {c : ℕ → Fin r} (hc : IsOrderedColoring N r c)
    (ht : ((Finset.Icc 1 m).image c).card = t) (ht_pos : 1 ≤ t) :
    let c_res : ℕ → Fin t := fun x ↦ ⟨min (c x).1 (t - 1), by omega⟩
    IsOrderedColoring m t c_res ∧
      (∀ x ∈ Finset.Icc 1 m, (c_res x).1 = (c x).1) ∧
      (¬ HasRainbowSolution (schurEq 4) N c → ¬ HasRainbowSolution (schurEq 4) m c_res) := by
  intro c_res
  have hlt_iff : ∀ j : Fin r, j ∈ (Finset.Icc 1 m).image c ↔ j.1 < t := by
    intro j; rw [← ht]; exact mem_image_Icc_iff_lt_of_isOrdered hmN hc j
  have hval : ∀ x ∈ Finset.Icc 1 m, (c_res x).1 = (c x).1 := by
    intro x hx
    have hmem : c x ∈ (Finset.Icc 1 m).image c := Finset.mem_image_of_mem c hx
    have hlt := (hlt_iff (c x)).mp hmem
    exact Nat.min_eq_left (by omega)
  have ht_le_r : t ≤ r := by
    rw [← ht]
    simpa using Finset.card_le_univ ((Finset.Icc 1 m).image c)
  have hex : IsExactColoring m t c_res := by
    intro j
    have hmem : (⟨j.1, by omega⟩ : Fin r) ∈ (Finset.Icc 1 m).image c :=
      (hlt_iff ⟨j.1, by omega⟩).mpr j.isLt
    obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hmem
    refine ⟨x, hx, Fin.ext ?_⟩
    rw [hval x hx, hcx]
  have hocc_eq : ∀ j : Fin t, firstOcc m c_res j = firstOcc N c ⟨j.1, by omega⟩ := by
    intro j
    apply le_antisymm
    · have hle_m : firstOcc N c ⟨j.1, by omega⟩ ≤ m :=
        (firstOcc_le_iff_lt_card_image hmN hc ⟨j.1, by omega⟩).mpr (by rw [ht]; exact j.isLt)
      have h1 : 1 ≤ firstOcc N c ⟨j.1, by omega⟩ := one_le_firstOcc hc.1 ⟨j.1, by omega⟩
      refine firstOcc_le (Finset.mem_Icc.mpr ⟨h1, hle_m⟩) (Fin.ext ?_)
      rw [hval _ (Finset.mem_Icc.mpr ⟨h1, hle_m⟩), apply_firstOcc hc.1]
    · have ha_mem := firstOcc_mem_Icc hex j
      have ha_N := Finset.Icc_subset_Icc_right hmN ha_mem
      have ha_eq := apply_firstOcc hex j
      have hca : c (firstOcc m c_res j) = ⟨j.1, by omega⟩ := by
        apply Fin.ext
        rw [← hval _ ha_mem, ha_eq]
      exact firstOcc_le ha_N hca
  have hord : IsOrderedColoring m t c_res := by
    refine ⟨hex, fun i j hij ↦ ?_⟩
    rw [hocc_eq i, hocc_eq j]
    exact hc.2 (Fin.lt_def.mpr (by simp only; exact hij))
  refine ⟨hord, hval, fun hno hrm ↦ hno ?_⟩
  rcases hrm with ⟨s, hs_sol, hs_inj⟩
  refine ⟨s, hs_sol.mono hmN, fun i j hij ↦ hs_inj (Fin.ext ?_)⟩
  have hsi := hval (s i) (hs_sol.1 i)
  have hsj := hval (s j) (hs_sol.1 j)
  dsimp only [Function.comp_apply] at hij ⊢
  omega

private lemma eqOn_extremal_of_restrict {m N r : ℕ} (hmN : m ≤ N)
    {c : ℕ → Fin r} (hc : IsOrderedColoring N r c) (hno : ¬ HasRainbowSolution (schurEq 4) N c)
    (ht : ((Finset.Icc 1 m).image c).card = (m + 5) / 2)
    (huniq : ∀ c' : ℕ → Fin ((m + 5) / 2), IsOrderedColoring m ((m + 5) / 2) c' →
      ¬ HasRainbowSolution (schurEq 4) m c' →
        Set.EqOn c' (extremalFourColoring m) (Set.Icc 1 m)) :
    ∀ x ∈ Finset.Icc 1 m, (c x).1 = (extremalFourColoring m x).1 := by
  have hm_pos : 1 ≤ (m + 5) / 2 := by omega
  obtain ⟨hc_res_ord, hval_res, hno_res⟩ := isOrderedColoring_restrict hmN hc ht hm_pos
  have heq := huniq _ hc_res_ord (hno_res hno)
  intro x hx
  exact (hval_res x hx).symm.trans (congrArg Fin.val (heq (Finset.mem_Icc.mp hx)))

private lemma extremalFour_vals {n r : ℕ} (hn5 : 5 ≤ n) (hn_odd : n % 2 = 1) {c : ℕ → Fin r}
    (h_ext : ∀ x ∈ Finset.Icc 1 n, (c x).1 = (extremalFourColoring n x).1) :
    (c 1).1 = 0 ∧ (c (n / 2)).1 = 1 ∧ (c (n / 2 + 1)).1 = 2 := by
  have h1 := h_ext 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [extremalFourColoring_lt (by omega)] at h1
  have hL := h_ext (n / 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [extremalFourColoring_ge hn_odd le_rfl (by omega)] at hL
  have hL1 := h_ext (n / 2 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [extremalFourColoring_ge hn_odd (by omega) (by omega)] at hL1
  simp only at h1 hL hL1
  exact ⟨h1, by omega, by omega⟩

end CanonicalAndRestriction

/-! ### Base cases $n = 5, 7$ and inductive proof of Proposition 3.4 -/

section PropThreeFour

private def PropTarget (n : ℕ) : Prop :=
  rainbowNumber (schurEq 4) n = (n + 7) / 2 ∧
    ∀ c : ℕ → Fin ((n + 5) / 2), IsOrderedColoring n ((n + 5) / 2) c →
      ¬ HasRainbowSolution (schurEq 4) n c →
        Set.EqOn c (extremalFourColoring n) (Set.Icc 1 n)

private lemma propTarget_five : PropTarget 5 := by
  refine ⟨rainbowNumber_schurEq_eq_succ_of_lt (by decide) (by decide), fun c hc _ x hx ↦ ?_⟩
  have h_occ := strictMono_eq_of_endpoints hc.2 (i₀ := 0) (a := 1) (by decide) (by decide)
    (one_le_firstOcc hc.1 ⟨0, by decide⟩) (by simpa using firstOcc_le_n hc.1 ⟨4, by decide⟩)
  rcases hx with ⟨hx1, hx5⟩
  have hx_lt : x - 1 < 5 := by omega
  have hocc_x : firstOcc 5 c ⟨x - 1, hx_lt⟩ = x := by
    rw [h_occ ⟨x - 1, hx_lt⟩ (Nat.zero_le _)]
    simp only
    omega
  have hcx : c x = ⟨x - 1, hx_lt⟩ := by
    have := apply_firstOcc hc.1 ⟨x - 1, hx_lt⟩
    rwa [hocc_x] at this
  apply Fin.ext
  have heq_val : (c x).1 = x - 1 := congrArg Fin.val hcx
  by_cases hx2 : x < 5 / 2
  · have hx1_eq : x = 1 := by omega
    subst hx1_eq
    rw [extremalFourColoring_lt (by omega)]
    exact heq_val
  · rw [extremalFourColoring_ge (by decide) (not_lt.mp hx2) hx5]
    simp only
    omega

private lemma card_image_Icc_seven_le_five_of_two_eq {c : ℕ → Fin 6}
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ Finset.Icc 1 7) (hb₁ : b₁ ∈ Finset.Icc 1 7)
    (ha₂ : a₂ ∈ Finset.Icc 1 7) (hb₂ : b₂ ∈ Finset.Icc 1 7)
    (h1 : c a₁ = c b₁) (h2 : c a₂ = c b₂) (hne1 : a₁ ≠ b₁) (hne2 : a₂ ≠ b₂)
    (hdiff : ({a₁, b₁} : Finset ℕ) ≠ {a₂, b₂}) :
    ((Finset.Icc 1 7).image c).card ≤ 5 := by
  have hb₁_mem : b₁ ∈ (Finset.Icc 1 7).erase a₁ := Finset.mem_erase.mpr ⟨hne1.symm, hb₁⟩
  have hsub1 : (Finset.Icc 1 7).image c = ((Finset.Icc 1 7).erase a₁).image c := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx.2, hxy⟩⟩
    by_cases hxa : x = a₁
    · exact ⟨b₁, ⟨hne1.symm, hb₁⟩, by rw [← hxy, hxa, h1]⟩
    · exact ⟨x, ⟨hxa, hx⟩, hxy⟩
  have hex : ∃ u ∈ (Finset.Icc 1 7).erase a₁, ∃ v ∈ (Finset.Icc 1 7).erase a₁,
      u ≠ v ∧ c u = c v := by
    by_cases ha₂_eq : a₂ = a₁
    · have hb₂_ne : b₂ ≠ b₁ := fun h ↦ hdiff (by rw [ha₂_eq, h])
      exact ⟨b₁, hb₁_mem, b₂, Finset.mem_erase.mpr ⟨by omega, hb₂⟩, hb₂_ne.symm,
        by rw [← h1, ← ha₂_eq, h2]⟩
    · by_cases hb₂_eq : b₂ = a₁
      · have ha₂_ne : a₂ ≠ b₁ := fun h ↦ hdiff (by rw [h, hb₂_eq, Finset.pair_comm])
        exact ⟨b₁, hb₁_mem, a₂, Finset.mem_erase.mpr ⟨by omega, ha₂⟩, ha₂_ne.symm,
          by rw [← h1, ← hb₂_eq, h2]⟩
      · exact ⟨a₂, Finset.mem_erase.mpr ⟨ha₂_eq, ha₂⟩, b₂, Finset.mem_erase.mpr ⟨hb₂_eq, hb₂⟩,
          hne2, h2⟩
  obtain ⟨u, hu, v, hv, huv, hcuv⟩ := hex
  have hsub2 : ((Finset.Icc 1 7).erase a₁).image c =
      (((Finset.Icc 1 7).erase a₁).erase u).image c := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx.2, hxy⟩⟩
    by_cases hxu : x = u
    · exact ⟨v, ⟨huv.symm, Finset.mem_erase.mp hv⟩, by rw [← hxy, hxu, hcuv]⟩
    · exact ⟨x, ⟨hxu, hx⟩, hxy⟩
  rw [hsub1, hsub2]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem ha₁, Nat.card_Icc]

private lemma propTarget_seven : PropTarget 7 := by
  have hrb7 : rainbowNumber (schurEq 4) 7 = 7 := by
    apply le_antisymm
    · refine rainbowNumber_le_of_forall_exact_hasRainbow (by decide) fun c hc ↦ ?_
      have hinj : Set.InjOn c (Finset.Icc 1 7) := by
        refine Finset.injOn_of_card_image_eq ?_
        rw [isExactColoring_iff_image_eq_univ.mp hc, Finset.card_univ, Fintype.card_fin,
          Nat.card_Icc]
      have hne : ∀ {x y : ℕ}, x ∈ Finset.Icc 1 7 → y ∈ Finset.Icc 1 7 → x ≠ y → c x ≠ c y :=
        fun hx hy hxy heq ↦ hxy (hinj hx hy heq)
      exact rainbow_four_of_all_ne 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
        (by decide) (hne (by decide) (by decide) (by decide))
        (hne (by decide) (by decide) (by decide)) (hne (by decide) (by decide) (by decide))
        (hne (by decide) (by decide) (by decide)) (hne (by decide) (by decide) (by decide))
        (hne (by decide) (by decide) (by decide))
    · simpa using le_rainbowNumber_schurEq_four (n := 7) (by decide)
  refine ⟨hrb7, fun c hc hno x hx ↦ ?_⟩
  have hc_card : ((Finset.Icc 1 7).image c).card = 6 := by
    rw [isExactColoring_iff_image_eq_univ.mp hc.1, Finset.card_univ, Fintype.card_fin]
  have hlt : ((Finset.Icc 1 7).image c).card < (Finset.Icc 1 7).card := by
    rw [hc_card, Nat.card_Icc]; decide
  obtain ⟨a, ha, b, hb, hab_ne, hcab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem c hz))
  have huniq : ∀ u v, u ∈ Finset.Icc 1 7 → v ∈ Finset.Icc 1 7 → u ≠ v → c u = c v →
      ({u, v} : Finset ℕ) = {a, b} := by
    intro u v hu hv huv hcuv
    by_contra hdiff
    have hle5 := card_image_Icc_seven_le_five_of_two_eq ha hb hu hv hcab hcuv hab_ne huv
      (Ne.symm hdiff)
    omega
  have h1236 : ∃ u ∈ ({1, 2, 3, 6} : Finset ℕ), ∃ v ∈ ({1, 2, 3, 6} : Finset ℕ),
      u ≠ v ∧ c u = c v := by
    by_contra h
    push Not at h
    exact hno (rainbow_four_of_all_ne 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (h 1 (by decide) 2 (by decide) (by decide))
      (h 1 (by decide) 3 (by decide) (by decide)) (h 1 (by decide) 6 (by decide) (by decide))
      (h 2 (by decide) 3 (by decide) (by decide)) (h 2 (by decide) 6 (by decide) (by decide))
      (h 3 (by decide) 6 (by decide) (by decide)))
  have h1247 : ∃ u ∈ ({1, 2, 4, 7} : Finset ℕ), ∃ v ∈ ({1, 2, 4, 7} : Finset ℕ),
      u ≠ v ∧ c u = c v := by
    by_contra h
    push Not at h
    exact hno (rainbow_four_of_all_ne 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (h 1 (by decide) 2 (by decide) (by decide))
      (h 1 (by decide) 4 (by decide) (by decide)) (h 1 (by decide) 7 (by decide) (by decide))
      (h 2 (by decide) 4 (by decide) (by decide)) (h 2 (by decide) 7 (by decide) (by decide))
      (h 4 (by decide) 7 (by decide) (by decide)))
  rcases h1236 with ⟨u₁, hu₁, v₁, hv₁, huv₁, hcuv₁⟩
  rcases h1247 with ⟨u₂, hu₂, v₂, hv₂, huv₂, hcuv₂⟩
  have hsub1236 : ({1, 2, 3, 6} : Finset ℕ) ⊆ Finset.Icc 1 7 := by decide
  have hsub1247 : ({1, 2, 4, 7} : Finset ℕ) ⊆ Finset.Icc 1 7 := by decide
  have hsub1 : ({a, b} : Finset ℕ) ⊆ {1, 2, 3, 6} := by
    rw [← huniq u₁ v₁ (hsub1236 hu₁) (hsub1236 hv₁) huv₁ hcuv₁]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsub2 : ({a, b} : Finset ℕ) ⊆ {1, 2, 4, 7} := by
    rw [← huniq u₂ v₂ (hsub1247 hu₂) (hsub1247 hv₂) huv₂ hcuv₂]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hinter : ({1, 2, 3, 6} : Finset ℕ) ∩ {1, 2, 4, 7} = {1, 2} := by decide
  have hab_12 : ({a, b} : Finset ℕ) ⊆ {1, 2} := by
    rw [← hinter]
    exact Finset.subset_inter hsub1 hsub2
  have ha12 : a = 1 ∨ a = 2 := by
    simpa using hab_12 (Finset.mem_insert_self a {b})
  have hb12 : b = 1 ∨ b = 2 := by
    simpa using hab_12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hc12 : c 1 = c 2 := by
    rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
    · exact absurd rfl hab_ne
    · exact hcab
    · exact hcab.symm
    · exact absurd rfl hab_ne
  have hc1 : c 1 = 0 := hc.apply_one (by decide) (by decide)
  have hc2 : c 2 = 0 := hc12.symm.trans hc1
  have hocc1 : 3 ≤ firstOcc 7 c 1 := by
    by_contra hlt3
    have h1_le := one_le_firstOcc hc.1 1
    have h_eq12 : firstOcc 7 c 1 = 1 ∨ firstOcc 7 c 1 = 2 := by omega
    have happ := apply_firstOcc hc.1 1
    rcases h_eq12 with h | h <;> rw [h] at happ <;> simp [hc1, hc2] at happ
  have hocc_vals := strictMono_eq_of_endpoints hc.2 (i₀ := 1) (a := 3) (by decide) (by decide)
    hocc1 (by simpa using firstOcc_le_n hc.1 ⟨5, by decide⟩)
  rcases hx with ⟨hx1, hx7⟩
  by_cases hx3 : x < 3
  · rw [extremalFourColoring_lt (by omega)]
    have hx_12 : x = 1 ∨ x = 2 := by omega
    rcases hx_12 with rfl | rfl <;> assumption
  · have hx_lt : x - 2 < 6 := by omega
    have hocc_x : firstOcc 7 c ⟨x - 2, hx_lt⟩ = x := by
      rw [hocc_vals ⟨x - 2, hx_lt⟩ (by simp only; omega)]
      simp only
      omega
    have hcx : c x = ⟨x - 2, hx_lt⟩ := by
      have := apply_firstOcc hc.1 ⟨x - 2, hx_lt⟩
      rwa [hocc_x] at this
    rw [extremalFourColoring_ge (by decide) (not_lt.mp hx3) hx7, hcx]
    apply Fin.ext; simp only; omega

private lemma ind_step_upper {n : ℕ} (hn : 7 ≤ n) (hn_odd : n % 2 = 1)
    (ih : PropTarget n) :
    rainbowNumber (schurEq 4) (n + 2) = (n + 9) / 2 := by
  set r := (n + 9) / 2
  have hrb_n : rainbowNumber (schurEq 4) n = r - 1 := by
    have := ih.1; omega
  apply le_antisymm
  · refine rainbowNumber_le_of_forall_exact_hasRainbow (by omega) fun c hc ↦ ?_
    by_contra hno
    obtain ⟨σ, hσ_ord⟩ := exists_perm_isOrderedColoring hc
    have hno' : ¬ HasRainbowSolution (schurEq 4) (n + 2) (σ ∘ c) :=
      fun h ↦ hno ((hasRainbowSolution_comp_equiv_iff σ).mp h)
    set c' := σ ∘ c
    set t := ((Finset.Icc 1 n).image c').card
    have ht_lt : t < r - 1 := by
      by_contra hge
      exact hno' (hasRainbowSolution_of_sub_rainbowNumber_le n (by omega) (by omega)
        (by rw [hrb_n]; exact not_lt.mp hge))
    have ht_ge : r - 2 ≤ t := by
      have hsub : (Finset.Icc 1 (n + 2)).image c' ⊆
          insert (c' (n + 1)) (insert (c' (n + 2)) ((Finset.Icc 1 n).image c')) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
        by_cases hxn : x ≤ n
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem c' (Finset.mem_Icc.mpr ⟨hx1, hxn⟩)))
        · have hx12 : x = n + 1 ∨ x = n + 2 := by omega
          rcases hx12 with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hcard := Finset.card_le_card hsub
      rw [isExactColoring_iff_image_eq_univ.mp hσ_ord.1, Finset.card_univ,
        Fintype.card_fin] at hcard
      have h2 := Finset.card_insert_le (c' (n + 1))
        (insert (c' (n + 2)) ((Finset.Icc 1 n).image c'))
      have h3 := Finset.card_insert_le (c' (n + 2)) ((Finset.Icc 1 n).image c')
      omega
    have ht_eq : t = (n + 5) / 2 := by omega
    have h_ext := eqOn_extremal_of_restrict (by omega) hσ_ord hno' ht_eq ih.2
    have hocc_n1 : firstOcc (n + 2) c' ⟨r - 2, by omega⟩ = n + 1 := by
      have hge1 : n + 1 ≤ firstOcc (n + 2) c' ⟨r - 2, by omega⟩ := by
        by_contra hlt
        have hle_n : firstOcc (n + 2) c' ⟨r - 2, by omega⟩ ≤ n := by omega
        have hmem := (firstOcc_le_iff_lt_card_image (by omega) hσ_ord ⟨r - 2, by omega⟩).mp hle_n
        simp only at hmem
        dsimp only [t] at ht_lt
        omega
      have hlt_r1 : firstOcc (n + 2) c' ⟨r - 2, by omega⟩ <
          firstOcc (n + 2) c' ⟨r - 1, by omega⟩ :=
        hσ_ord.2 (Fin.lt_def.mpr (by dsimp only; omega))
      have hle_n2 := firstOcc_le_n hσ_ord.1 ⟨r - 1, by omega⟩
      omega
    have hc_n1 : c' (n + 1) = ⟨r - 2, by omega⟩ := by
      have := apply_firstOcc hσ_ord.1 ⟨r - 2, by omega⟩
      rwa [hocc_n1] at this
    obtain ⟨h1_eq, hL_eq, hL1_eq⟩ := extremalFour_vals (by omega) hn_odd h_ext
    have hcn1v : (c' (n + 1)).1 = r - 2 := by simp only [hc_n1]
    apply hno'
    refine rainbow_four_of_all_ne 1 (n / 2) (n / 2 + 1) (n + 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals exact Fin.ne_of_val_ne (by omega)
  · have hcor := le_rainbowNumber_schurEq_four (n := n + 2) (by omega)
    omega

private lemma ind_step_tail_colors {n : ℕ} (hn : 7 ≤ n) (hn_odd : n % 2 = 1)
    (ih : PropTarget n) {c : ℕ → Fin ((n + 7) / 2)}
    (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) (n + 2) c) :
    ((Finset.Icc 1 n).image c).card = (n + 9) / 2 - 3 ∧
      firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1 ∧
      firstOcc (n + 2) c ⟨(n + 9) / 2 - 2, by omega⟩ = n + 2 := by
  set r := (n + 9) / 2
  have hrb_n : rainbowNumber (schurEq 4) n = r - 1 := by
    have := ih.1; omega
  set t := ((Finset.Icc 1 n).image c).card
  have ht_lt : t < r - 1 := by
    by_contra hge
    exact hno (hasRainbowSolution_of_sub_rainbowNumber_le n (by omega) (by omega)
      (by rw [hrb_n]; exact not_lt.mp hge))
  have ht_ge : r - 3 ≤ t := by
    have hsub : (Finset.Icc 1 (n + 2)).image c ⊆
        insert (c (n + 1)) (insert (c (n + 2)) ((Finset.Icc 1 n).image c)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
      by_cases hxn : x ≤ n
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem c (Finset.mem_Icc.mpr ⟨hx1, hxn⟩)))
      · have hx12 : x = n + 1 ∨ x = n + 2 := by omega
        rcases hx12 with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hcard := Finset.card_le_card hsub
    rw [isExactColoring_iff_image_eq_univ.mp hc.1, Finset.card_univ, Fintype.card_fin] at hcard
    have h2 := Finset.card_insert_le (c (n + 1)) (insert (c (n + 2)) ((Finset.Icc 1 n).image c))
    have h3 := Finset.card_insert_le (c (n + 2)) ((Finset.Icc 1 n).image c)
    omega
  have hne_r2 : t ≠ r - 2 := by
    intro ht_eq
    have ht_eq' : ((Finset.Icc 1 n).image c).card = (n + 5) / 2 := by omega
    have h_ext := eqOn_extremal_of_restrict (by omega) hc hno ht_eq' ih.2
    have hocc_gt : n < firstOcc (n + 2) c ⟨r - 2, by omega⟩ := by
      by_contra hle
      have hmem := (firstOcc_le_iff_lt_card_image (by omega) hc ⟨r - 2, by omega⟩).mp
        (not_lt.mp hle)
      simp only at hmem
      dsimp only [t] at ht_lt
      omega
    have hocc_le := firstOcc_le_n hc.1 ⟨r - 2, by omega⟩
    obtain ⟨h1_eq, hL_eq, hL1_eq⟩ := extremalFour_vals (by omega) hn_odd h_ext
    have h2_eq : (c 2).1 = 0 := by
      have h := h_ext 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [extremalFourColoring_lt (by omega)] at h
      simp only at h; exact h
    have h_or : firstOcc (n + 2) c ⟨r - 2, by omega⟩ = n + 1 ∨
        firstOcc (n + 2) c ⟨r - 2, by omega⟩ = n + 2 := by omega
    rcases h_or with h_n1 | h_n2
    · have hcn1v : (c (n + 1)).1 = r - 2 := by
        have := apply_firstOcc hc.1 ⟨r - 2, by omega⟩
        rw [h_n1] at this
        simp only [this]
      apply hno
      refine rainbow_four_of_all_ne 1 (n / 2) (n / 2 + 1) (n + 1)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals exact Fin.ne_of_val_ne (by omega)
    · have hcn2v : (c (n + 2)).1 = r - 2 := by
        have := apply_firstOcc hc.1 ⟨r - 2, by omega⟩
        rw [h_n2] at this
        simp only [this]
      apply hno
      refine rainbow_four_of_all_ne 2 (n / 2) (n / 2 + 1) (n + 2)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals exact Fin.ne_of_val_ne (by omega)
  have ht_eq : t = (n + 9) / 2 - 3 := by omega
  have hocc_gt : n < firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ := by
    by_contra hle
    have hmem := (firstOcc_le_iff_lt_card_image (by omega) hc ⟨(n + 9) / 2 - 3, by omega⟩).mp
      (not_lt.mp hle)
    simp only at hmem
    dsimp only [t] at ht_eq
    omega
  have hlt_tail := hc.2 (Fin.lt_def.mpr (by simp only; omega :
    (⟨(n + 9) / 2 - 3, by omega⟩ : Fin ((n + 7) / 2)).1 <
      (⟨(n + 9) / 2 - 2, by omega⟩ : Fin ((n + 7) / 2)).1))
  have hle_n2 := firstOcc_le_n hc.1 ⟨(n + 9) / 2 - 2, by omega⟩
  exact ⟨ht_eq, by omega, by omega⟩

/-- Upper first-occurrence bound in `[n + 2]` (`n ≥ 7`): if `firstOcc (n + 2) c ⟨r - 3, _⟩ = n + 1`
where `r = (n + 9) / 2`, then `firstOcc (n + 2) c ⟨r - 2 - j, _⟩ ≤ n - j + 2` for all
`1 ≤ j ≤ r - 2`. -/
theorem ineq_star_upper {n : ℕ} (hn : 7 ≤ n)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hocc : firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ (n + 9) / 2 - 2) :
    firstOcc (n + 2) c ⟨(n + 9) / 2 - 2 - j, by omega⟩ ≤ n - j + 2 := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hidx : (⟨(n + 9) / 2 - 2 - 1, by omega⟩ : Fin ((n + 7) / 2)) =
          ⟨(n + 9) / 2 - 3, by omega⟩ := Fin.ext (by simp; omega)
      rw [hidx, hocc]
      omega
    · have ih' := ih (by omega) (by omega)
      have hlt := hc.2 (Fin.lt_def.mpr (by dsimp only; omega :
        (⟨(n + 9) / 2 - 2 - (m + 1), by omega⟩ : Fin ((n + 7) / 2)).1 <
          (⟨(n + 9) / 2 - 2 - m, by omega⟩ : Fin ((n + 7) / 2)).1))
      omega

/-- Auxiliary lower first-occurrence bound for `2 ≤ j ≤ (n + 3) / 4`. -/
private lemma ineq_star_lower_aux {n : ℕ} (hn : 7 ≤ n) (hn_odd : n % 2 = 1)
    (ih : ∀ k, 5 ≤ k → k ≤ n → k % 2 = 1 → PropTarget k)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) (n + 2) c)
    (hocc_n1 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1)
    (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j ≤ (n + 3) / 4) :
    n - 2 * j + 3 ≤ firstOcc (n + 2) c ⟨(n + 9) / 2 - 2 - j, by omega⟩ := by
  set r := (n + 9) / 2
  set kj := n - 2 * j + 2
  have hkj_ge5 : 5 ≤ kj := by omega
  have hkj_le_n : kj ≤ n := by omega
  have hkj_odd : kj % 2 = 1 := by omega
  have ih_kj := ih kj hkj_ge5 hkj_le_n hkj_odd
  have hrb_kj : rainbowNumber (schurEq 4) kj = r - j := by
    have := ih_kj.1; omega
  set t := ((Finset.Icc 1 kj).image c).card
  have ht_lt : t < r - j := by
    by_contra hge
    exact hno (hasRainbowSolution_of_sub_rainbowNumber_le kj (by omega) (by omega)
      (by rw [hrb_kj]; exact not_lt.mp hge))
  have ht_ne : t ≠ r - j - 1 := by
    intro ht_eq
    have ht_eq' : ((Finset.Icc 1 kj).image c).card = (kj + 5) / 2 := by omega
    have h_ext := eqOn_extremal_of_restrict (by omega) hc hno ht_eq' ih_kj.2
    set L := n / 2
    have hL_ge : kj / 2 ≤ L := by omega
    have hL1_le : L + 1 ≤ kj := by omega
    have h1_eq : (c 1).1 = 0 := by
      have h := h_ext 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      rw [extremalFourColoring_lt (by omega)] at h
      simp only at h; exact h
    have hL_eq : (c L).1 = L - kj / 2 + 1 := by
      have h := h_ext L (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [extremalFourColoring_ge hkj_odd hL_ge (by omega)] at h
      simp only [L] at h ⊢; omega
    have hL1_eq : (c (L + 1)).1 = L + 1 - kj / 2 + 1 := by
      have h := h_ext (L + 1) (Finset.mem_Icc.mpr ⟨by omega, hL1_le⟩)
      rw [extremalFourColoring_ge hkj_odd (by omega) hL1_le] at h
      simp only [L] at h ⊢; omega
    have hcn1v : (c (n + 1)).1 = r - 3 := by
      have := apply_firstOcc hc.1 ⟨r - 3, by omega⟩
      rw [hocc_n1] at this
      exact congrArg Fin.val this
    apply hno
    refine rainbow_four_of_all_ne 1 L (L + 1) (n + 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals exact Fin.ne_of_val_ne (by omega)
  have ht_le : t ≤ r - 2 - j := by omega
  by_contra hlt_occ
  have hle_kj : firstOcc (n + 2) c ⟨(n + 9) / 2 - 2 - j, by omega⟩ ≤ kj := by omega
  have hmem := (firstOcc_le_iff_lt_card_image (by omega) hc
    ⟨(n + 9) / 2 - 2 - j, by omega⟩).mp hle_kj
  simp only at hmem
  dsimp only [t, r] at ht_le hmem
  omega

private def middleColors (n : ℕ) : Finset (Fin ((n + 7) / 2)) :=
  Finset.univ.filter fun j ↦ 1 ≤ j.1 ∧ j.1 ≤ (n + 9) / 2 - 4

private def pairColSet (n : ℕ) (c : ℕ → Fin ((n + 7) / 2)) (x : ℕ) :
    Finset (Fin ((n + 7) / 2)) :=
  ({c x, c (n - x)} : Finset (Fin ((n + 7) / 2))) ∩ middleColors n

private lemma middleColors_card {n : ℕ} (hn : 7 ≤ n) (hn_odd : n % 2 = 1) :
    (middleColors n).card = n / 2 + 1 := by
  let f : Fin (n / 2 + 1) → Fin ((n + 7) / 2) := fun i ↦ ⟨i.1 + 1, by omega⟩
  have hf_inj : Function.Injective f :=
    fun i j h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
  have hU_eq : middleColors n = Finset.univ.image f := by
    ext j
    simp only [middleColors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
      fun ⟨i, hi⟩ ↦ by rw [← hi]; dsimp [f]; exact ⟨by omega, by omega⟩⟩
  rw [hU_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

private lemma color_le_r4_of_mem_Icc {n : ℕ} (hn : 7 ≤ n)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hocc_n1 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1) :
    ∀ x ∈ Finset.Icc 1 n, (c x).1 ≤ (n + 9) / 2 - 4 := by
  intro x hx
  have hxN : x ∈ Finset.Icc 1 (n + 2) := Finset.Icc_subset_Icc_right (by omega) hx
  have hlt : x < firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ := by
    rw [hocc_n1]; exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2
  have hclt := Fin.lt_def.mp (hc.color_lt_of_lt_firstOcc hxN hlt)
  dsimp only at hclt
  omega

private lemma ind_step_pair_prop {n : ℕ} (hn : 7 ≤ n)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) (n + 2) c)
    (hocc_n1 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1)
    {x : ℕ} (hx : x ∈ Finset.Icc 2 (n / 2)) :
    c x = ⟨0, by omega⟩ ∨ c (n - x) = ⟨0, by omega⟩ ∨ c x = c (n - x) := by
  have hx_b := Finset.mem_Icc.mp hx
  have hc1 : c 1 = ⟨0, by omega⟩ := hc.apply_one (by omega) (by omega)
  have hc_n1 : c (n + 1) = ⟨(n + 9) / 2 - 3, by omega⟩ := by
    have := apply_firstOcc hc.1 ⟨(n + 9) / 2 - 3, by omega⟩
    rwa [hocc_n1] at this
  have h_le_r4 := color_le_r4_of_mem_Icc hn hc hocc_n1
  by_contra hno_pair
  push Not at hno_pair
  apply hno
  refine rainbow_four_of_all_ne 1 x (n - x) (n + 1)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hc1]; exact Ne.symm hno_pair.1
  · rw [hc1]; exact Ne.symm hno_pair.2.1
  · rw [hc1, hc_n1]; intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · exact hno_pair.2.2
  · have h1 := h_le_r4 x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hc_n1]; intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · have h2 := h_le_r4 (n - x) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hc_n1]; intro h; have hv := congrArg Fin.val h; simp at hv; omega

private lemma pairColSet_card_le_one {n : ℕ} (hn : 7 ≤ n)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) (n + 2) c)
    (hocc_n1 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1)
    {x : ℕ} (hx : x ∈ Finset.Icc 2 (n / 2)) :
    (pairColSet n c x).card ≤ 1 := by
  have hzero : (⟨0, by omega⟩ : Fin ((n + 7) / 2)) ∉ middleColors n := by
    simp [middleColors]
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [pairColSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ind_step_pair_prop hn hc hno hocc_n1 hx with h0 | h0 | heq
  · rw [h0] at ha hb
    rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;>
      first | rfl | exact absurd ha.2 hzero | exact absurd hb.2 hzero
  · rw [h0] at ha hb
    rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;>
      first | rfl | exact absurd ha.2 hzero | exact absurd hb.2 hzero
  · rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;> simp [heq]

private lemma mem_pairUnion_of_mem_Icc {n z : ℕ} (hn : 7 ≤ n)
    {c : ℕ → Fin ((n + 7) / 2)} (hz : z ∈ Finset.Icc 2 (n - 2)) (hcU : c z ∈ middleColors n) :
    c z ∈ (Finset.Icc 2 (n / 2)).biUnion (pairColSet n c) := by
  have hz_b := Finset.mem_Icc.mp hz
  refine Finset.mem_biUnion.mpr ?_
  by_cases hz_L : z ≤ n / 2
  · refine ⟨z, Finset.mem_Icc.mpr ⟨hz_b.1, hz_L⟩, Finset.mem_inter.mpr ⟨?_, hcU⟩⟩
    simp
  · refine ⟨n - z, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_inter.mpr ⟨?_, hcU⟩⟩
    rw [show n - (n - z) = z by omega]; simp

private lemma middleColors_split_card {n : ℕ} (hn : 7 ≤ n) (hn_odd : n % 2 = 1)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) (n + 2) c)
    (hocc_n1 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1) :
    ((Finset.Icc 2 (n / 2)).biUnion (pairColSet n c)).card = n / 2 - 1 ∧
      (({c (n - 1), c n} : Finset (Fin ((n + 7) / 2))) ∩ middleColors n).card = 2 ∧
      Disjoint ((Finset.Icc 2 (n / 2)).biUnion (pairColSet n c))
        (({c (n - 1), c n} : Finset (Fin ((n + 7) / 2))) ∩ middleColors n) := by
  set U_AB := (Finset.Icc 2 (n / 2)).biUnion (pairColSet n c)
  set U_tail := ({c (n - 1), c n} : Finset (Fin ((n + 7) / 2))) ∩ middleColors n
  have hU_card := middleColors_card hn hn_odd
  have hU_AB_card : U_AB.card ≤ n / 2 - 1 := by
    calc U_AB.card ≤ ∑ x ∈ Finset.Icc 2 (n / 2), (pairColSet n c x).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ Finset.Icc 2 (n / 2), 1 :=
          Finset.sum_le_sum fun x hx ↦ pairColSet_card_le_one hn hc hno hocc_n1 hx
      _ = n / 2 - 1 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
  have hU_tail_card : U_tail.card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
  have hc1 : c 1 = ⟨0, by omega⟩ := hc.apply_one (by omega) (by omega)
  have hU_sub : middleColors n ⊆ U_AB ∪ U_tail := by
    intro j hj
    have hocc_j : firstOcc (n + 2) c j ≤ n := by
      have hj_le := (Finset.mem_filter.mp hj).2.2
      have hlt := hc.2 (Fin.lt_def.mpr (by dsimp only; omega :
        j.1 < (⟨(n + 9) / 2 - 3, by omega⟩ : Fin ((n + 7) / 2)).1))
      rw [hocc_n1] at hlt
      omega
    set z := firstOcc (n + 2) c j
    have hcz : c z = j := apply_firstOcc hc.1 j
    have hz1 : z ≠ 1 := by
      intro h; rw [h, hc1] at hcz; have hj1 := (Finset.mem_filter.mp hj).2.1
      rw [← hcz] at hj1; simp at hj1
    have hz_1 : 1 ≤ z := one_le_firstOcc hc.1 j
    by_cases hz_tail : z = n - 1 ∨ z = n
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hj⟩)
      rcases hz_tail with hzn1 | hzn <;> [rw [← hcz, hzn1]; rw [← hcz, hzn]] <;> simp
    · refine Finset.mem_union_left _ ?_
      rw [← hcz]
      exact mem_pairUnion_of_mem_Icc hn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (hcz.symm ▸ hj)
  have hcard := Finset.card_le_card hU_sub
  have hunion := Finset.card_union_le U_AB U_tail
  have hadd := Finset.card_union_add_card_inter U_AB U_tail
  have hinter_zero : (U_AB ∩ U_tail).card = 0 := by omega
  exact ⟨by omega, by omega,
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_zero)⟩

private lemma tail_cn1_ge_three {n : ℕ} (hn : 7 ≤ n)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hU_AB_eq : ((Finset.Icc 2 (n / 2)).biUnion (pairColSet n c)).card = n / 2 - 1)
    (hU_tail_eq : (({c (n - 1), c n} : Finset (Fin ((n + 7) / 2))) ∩ middleColors n).card = 2)
    (h_disj : Disjoint ((Finset.Icc 2 (n / 2)).biUnion (pairColSet n c))
      (({c (n - 1), c n} : Finset (Fin ((n + 7) / 2))) ∩ middleColors n)) :
    3 ≤ (c (n - 1)).1 := by
  set U_AB := (Finset.Icc 2 (n / 2)).biUnion (pairColSet n c)
  set U_tail := ({c (n - 1), c n} : Finset (Fin ((n + 7) / 2))) ∩ middleColors n
  have hcn1_tail : c (n - 1) ∈ U_tail := by
    by_contra hna
    have hsub_b : U_tail ⊆ {c n} := fun w hw ↦ by
      rcases Finset.mem_insert.mp (Finset.inter_subset_left hw) with rfl | hw2
      · exact absurd hw hna
      · exact hw2
    have := (Finset.card_le_card hsub_b).trans (Finset.card_singleton _).le
    omega
  have hcn1_not_AB : c (n - 1) ∉ U_AB := Finset.disjoint_right.mp h_disj hcn1_tail
  have hU_AB_occ : ∀ j ∈ U_AB, firstOcc (n + 2) c j ≤ n - 2 := by
    intro j hj
    obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
    have hx_b := Finset.mem_Icc.mp hx
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hjx).1 with rfl | hj2
    · exact (firstOcc_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) rfl).trans (by omega)
    · rw [Finset.mem_singleton.mp hj2]
      exact (firstOcc_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) rfl).trans (by omega)
  have hc1 : c 1 = ⟨0, by omega⟩ := hc.apply_one (by omega) (by omega)
  have hcn1_U := (Finset.mem_inter.mp hcn1_tail).2
  have hcn1_occ : n - 1 ≤ firstOcc (n + 2) c (c (n - 1)) := by
    by_contra hlt
    set z := firstOcc (n + 2) c (c (n - 1))
    have hcz : c z = c (n - 1) := apply_firstOcc hc.1 (c (n - 1))
    have hz1_le : 1 ≤ z := one_le_firstOcc hc.1 (c (n - 1))
    have hcn1_ge1 : 1 ≤ (c (n - 1)).1 := (Finset.mem_filter.mp hcn1_U).2.1
    have hz_ne1 : z ≠ 1 := by
      intro h; rw [h, hc1] at hcz; rw [← hcz] at hcn1_ge1; simp at hcn1_ge1
    apply hcn1_not_AB
    rw [← hcz]
    exact mem_pairUnion_of_mem_Icc hn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (hcz.symm ▸ hcn1_U)
  have hsub_ico : U_AB.image Fin.val ⊆ Finset.Ico 1 (c (n - 1)).1 := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    have hjU : j ∈ middleColors n := by
      obtain ⟨_, _, hjx⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_inter.mp hjx).2
    have hlt_occ : firstOcc (n + 2) c j < firstOcc (n + 2) c (c (n - 1)) := by
      have := hU_AB_occ j hj; omega
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hjU).2.1, hc.2.lt_iff_lt.mp hlt_occ⟩
  have hcard := Finset.card_le_card hsub_ico
  rw [Finset.card_image_of_injective _ Fin.val_injective, hU_AB_eq, Nat.card_Ico] at hcard
  omega

private lemma pairColSet_card_eq_one_and_disj {n : ℕ} (hn : 7 ≤ n)
    {c : ℕ → Fin ((n + 7) / 2)}
    (hpair_card : ∀ x ∈ Finset.Icc 2 (n / 2), (pairColSet n c x).card ≤ 1)
    (hU_AB_eq : ((Finset.Icc 2 (n / 2)).biUnion (pairColSet n c)).card = n / 2 - 1) :
    (∀ x ∈ Finset.Icc 2 (n / 2), (pairColSet n c x).card = 1) ∧
      (∀ x ∈ Finset.Icc 2 (n / 2), ∀ y ∈ Finset.Icc 2 (n / 2), x ≠ y →
        Disjoint (pairColSet n c x) (pairColSet n c y)) := by
  set U_AB := (Finset.Icc 2 (n / 2)).biUnion (pairColSet n c)
  refine ⟨?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hnot
    have hx₀_le := hpair_card x₀ hx₀
    have hx₀_zero : (pairColSet n c x₀).card = 0 := by omega
    have hsum_lt : ∑ x ∈ Finset.Icc 2 (n / 2), (pairColSet n c x).card ≤ n / 2 - 2 := by
      rw [← Finset.add_sum_erase (Finset.Icc 2 (n / 2)) (fun x ↦ (pairColSet n c x).card) hx₀,
        hx₀_zero, zero_add]
      calc ∑ x ∈ (Finset.Icc 2 (n / 2)).erase x₀, (pairColSet n c x).card
          ≤ ∑ _x ∈ (Finset.Icc 2 (n / 2)).erase x₀, 1 :=
            Finset.sum_le_sum fun x hx ↦ hpair_card x (Finset.mem_of_mem_erase hx)
        _ = n / 2 - 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hx₀, Nat.card_Icc, smul_eq_mul,
            mul_one]; omega
    have hle := Finset.card_biUnion_le (s := Finset.Icc 2 (n / 2)) (t := pairColSet n c)
    change U_AB.card ≤ _ at hle
    omega
  · intro x hx y hy hxy
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨w, hwx, hwy⟩ := hnd
    have hsub : (((Finset.Icc 2 (n / 2)).erase x).biUnion (pairColSet n c)) ∪ pairColSet n c x =
        U_AB := by
      dsimp [U_AB]
      rw [Finset.union_comm, ← Finset.biUnion_insert, Finset.insert_erase hx]
    have hw_er : w ∈ ((Finset.Icc 2 (n / 2)).erase x).biUnion (pairColSet n c) :=
      Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, hwy⟩
    have hcard_er : (((Finset.Icc 2 (n / 2)).erase x).biUnion (pairColSet n c)).card ≤
        n / 2 - 2 := by
      calc _ ≤ ∑ z ∈ (Finset.Icc 2 (n / 2)).erase x, (pairColSet n c z).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ (Finset.Icc 2 (n / 2)).erase x, 1 :=
            Finset.sum_le_sum fun z hz ↦ hpair_card z (Finset.mem_of_mem_erase hz)
        _ = n / 2 - 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hx, Nat.card_Icc, smul_eq_mul,
            mul_one]; omega
    have hadd := Finset.card_union_add_card_inter
      (((Finset.Icc 2 (n / 2)).erase x).biUnion (pairColSet n c)) (pairColSet n c x)
    have hinter_pos : 1 ≤
        ((((Finset.Icc 2 (n / 2)).erase x).biUnion (pairColSet n c)) ∩ pairColSet n c x).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw_er, hwx⟩⟩
    have h1 := hpair_card x hx
    rw [hsub, hU_AB_eq] at hadd
    omega

private lemma ind_step_pair_contradiction {n : ℕ} (hn : 7 ≤ n) (hn_odd : n % 2 = 1)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) (n + 2) c)
    (hocc_n1 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1)
    (hocc_n2 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 2, by omega⟩ = n + 2)
    (hs2_le : firstOcc (n + 2) c ⟨1, by omega⟩ ≤ n / 2) :
    False := by
  set r := (n + 9) / 2
  set L := n / 2
  set s2 := firstOcc (n + 2) c ⟨1, by omega⟩
  have hs2_ge2 : 2 ≤ s2 := by
    have h0 := hc.firstOcc_zero (by omega) (by omega)
    have hlt := hc.2 (Fin.lt_def.mpr (by dsimp only; omega :
      (⟨0, by omega⟩ : Fin ((n + 7) / 2)).1 < (⟨1, by omega⟩ : Fin ((n + 7) / 2)).1))
    omega
  have hc1v : (c 1).1 = 0 := congrArg Fin.val (hc.apply_one (by omega) (by omega))
  have hcs2 : c s2 = ⟨1, by omega⟩ := apply_firstOcc hc.1 ⟨1, by omega⟩
  have hcs2v : (c s2).1 = 1 := congrArg Fin.val hcs2
  have hcn1_v : (c (n + 1)).1 = r - 3 := by
    have := apply_firstOcc hc.1 ⟨r - 3, by omega⟩
    rw [hocc_n1] at this; exact congrArg Fin.val this
  have hcn2_v : (c (n + 2)).1 = r - 2 := by
    have := apply_firstOcc hc.1 ⟨r - 2, by omega⟩
    rw [hocc_n2] at this; exact congrArg Fin.val this
  have h_le_r4 := color_le_r4_of_mem_Icc hn hc hocc_n1
  obtain ⟨hU_AB_eq, hU_tail_eq, h_disj⟩ := middleColors_split_card hn hn_odd hc hno hocc_n1
  have hcn1_ge3 := tail_cn1_ge_three hn hc hU_AB_eq hU_tail_eq h_disj
  have hcn1_lt_r2 : (c (n - 1)).1 < r - 2 := by
    have := h_le_r4 (n - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
  obtain ⟨h_pair_eq1, h_pair_disj⟩ := pairColSet_card_eq_one_and_disj hn
    (fun _ hx ↦ pairColSet_card_le_one hn hc hno hocc_n1 hx) hU_AB_eq
  by_cases hs2_two : s2 = 2
  · have hc2v : (c 2).1 = 1 := by rw [hs2_two] at hcs2v; exact hcs2v
    apply hno
    refine rainbow_four_of_all_ne 1 2 (n - 1) (n + 2)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals exact Fin.ne_of_val_ne (by omega)
  · have hs2_sub1_mem : s2 - 1 ∈ Finset.Icc 2 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hs2_mem : s2 ∈ Finset.Icc 2 L := Finset.mem_Icc.mpr ⟨by omega, hs2_le⟩
    have hc_s2_sub1 : c (s2 - 1) = ⟨0, by omega⟩ := by
      have hlt := hc.color_lt_of_lt_firstOcc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (by omega : s2 - 1 < s2)
      exact Fin.ext (by have := hlt; simp [Fin.lt_def] at this; omega)
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (h_pair_eq1 (s2 - 1) hs2_sub1_mem)
    have hw_mem : w ∈ pairColSet n c (s2 - 1) := by rw [hw]; exact Finset.mem_singleton_self _
    have hw_eq : w = c (n - (s2 - 1)) := by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw_mem).1 with rfl | hw2
      · rw [hc_s2_sub1] at hw_mem; simp [pairColSet, middleColors] at hw_mem
      · exact Finset.mem_singleton.mp hw2
    have hc_ns2p1_U : c (n - s2 + 1) ∈ middleColors n := by
      rw [show n - s2 + 1 = n - (s2 - 1) by omega, ← hw_eq]
      exact (Finset.mem_inter.mp hw_mem).2
    by_cases hc_eq_1 : c (n - s2 + 1) = ⟨1, by omega⟩
    · have h1_in_prev : (⟨1, by omega⟩ : Fin ((n + 7) / 2)) ∈ pairColSet n c (s2 - 1) := by
        rw [← hc_eq_1, show n - s2 + 1 = n - (s2 - 1) by omega, ← hw_eq]; exact hw_mem
      have h1_not_in : (⟨1, by omega⟩ : Fin ((n + 7) / 2)) ∉ pairColSet n c s2 :=
        Finset.disjoint_left.mp (h_pair_disj (s2 - 1) hs2_sub1_mem s2 hs2_mem (by omega)) h1_in_prev
      obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp (h_pair_eq1 s2 hs2_mem)
      have hw'_mem : w' ∈ pairColSet n c s2 := by rw [hw']; exact Finset.mem_singleton_self _
      have hw'_eq : w' = c (n - s2) := by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw'_mem).1 with rfl | hw2
        · exfalso; apply h1_not_in; rw [← hcs2]; exact hw'_mem
        · exact Finset.mem_singleton.mp hw2
      have hc_ns2_U : c (n - s2) ∈ middleColors n := by
        rw [← hw'_eq]; exact (Finset.mem_inter.mp hw'_mem).2
      have hns2_ge2 : 2 ≤ (c (n - s2)).1 := by
        have h1 := (Finset.mem_filter.mp hc_ns2_U).2.1
        have hne1 : (c (n - s2)).1 ≠ 1 := fun h ↦ h1_not_in (by
          rw [show (⟨1, by omega⟩ : Fin ((n + 7) / 2)) = c (n - s2) from Fin.ext h.symm, ← hw'_eq]
          exact hw'_mem)
        omega
      have hc_ns2_le : (c (n - s2)).1 ≤ r - 4 := (Finset.mem_filter.mp hc_ns2_U).2.2
      apply hno
      refine rainbow_four_of_all_ne 1 s2 (n - s2) (n + 1)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals exact Fin.ne_of_val_ne (by omega)
    · have hc_ns2p1_ne0 : (c (n - s2 + 1)).1 ≠ 0 := by
        have := (Finset.mem_filter.mp hc_ns2p1_U).2.1; omega
      have hc_ns2p1_ne1 : (c (n - s2 + 1)).1 ≠ 1 := fun h ↦ hc_eq_1 (Fin.ext h)
      have hc_ns2p1_le : (c (n - s2 + 1)).1 ≤ r - 4 := (Finset.mem_filter.mp hc_ns2p1_U).2.2
      apply hno
      refine rainbow_four_of_all_ne 1 s2 (n - s2 + 1) (n + 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals exact Fin.ne_of_val_ne (by omega)

private lemma ind_step_unique_of_firstOcc_one {n : ℕ} (hn_odd : n % 2 = 1)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hocc_n2 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 2, by omega⟩ = n + 2)
    (hocc_1 : firstOcc (n + 2) c ⟨1, by omega⟩ = (n + 2) / 2) :
    Set.EqOn c (extremalFourColoring (n + 2)) (Set.Icc 1 (n + 2)) := by
  set L' := (n + 2) / 2
  have hn2_odd : (n + 2) % 2 = 1 := by omega
  have h_end : firstOcc (n + 2) c ⟨(n + 7) / 2 - 1, by omega⟩ ≤ L' + ((n + 7) / 2 - 1 - 1) := by
    have hidx : (⟨(n + 7) / 2 - 1, by omega⟩ : Fin ((n + 7) / 2)) =
        ⟨(n + 9) / 2 - 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx, hocc_n2]
    omega
  have hocc_vals := strictMono_eq_of_endpoints hc.2 (i₀ := 1) (a := L') (by omega) (by omega)
    (le_of_eq hocc_1.symm) h_end
  intro x hx
  rcases hx with ⟨hx1, hxn2⟩
  by_cases hxL : x < L'
  · rw [extremalFourColoring_lt hxL]
    have hlt : x < firstOcc (n + 2) c ⟨1, by omega⟩ := by rwa [hocc_1]
    have hclt := hc.color_lt_of_lt_firstOcc (Finset.mem_Icc.mpr ⟨hx1, hxn2⟩) hlt
    exact Fin.ext (by have := hclt; simp [Fin.lt_def] at this; omega)
  · have hj_lt : x - L' + 1 < (n + 7) / 2 := by omega
    have hocc_x : firstOcc (n + 2) c ⟨x - L' + 1, hj_lt⟩ = x := by
      rw [hocc_vals ⟨x - L' + 1, hj_lt⟩ (by simp only; omega)]
      simp only
      omega
    have hcx : c x = ⟨x - L' + 1, hj_lt⟩ := by
      have := apply_firstOcc hc.1 ⟨x - L' + 1, hj_lt⟩
      rwa [hocc_x] at this
    rw [extremalFourColoring_ge hn2_odd (not_lt.mp hxL) hxn2, hcx]

private lemma propTarget_step {m : ℕ} (hm : 7 ≤ m) (hm_odd : m % 2 = 1) (ih_m : PropTarget m) :
    PropTarget (m + 2) := by
  refine ⟨ind_step_upper hm hm_odd ih_m, fun c hc hno ↦ ?_⟩
  obtain ⟨_, hocc_n1, hocc_n2⟩ := ind_step_tail_colors hm hm_odd ih_m hc hno
  have hs2_le_succ : firstOcc (m + 2) c ⟨1, by omega⟩ ≤ m / 2 + 1 := by
    have hstar := ineq_star_upper hm hc hocc_n1 ((m + 9) / 2 - 3) (by omega) (by omega)
    have hidx : (⟨(m + 9) / 2 - 2 - ((m + 9) / 2 - 3), by omega⟩ :
        Fin ((m + 7) / 2)) = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx] at hstar
    omega
  have hs2_eq : firstOcc (m + 2) c ⟨1, by omega⟩ = (m + 2) / 2 := by
    by_contra hne
    have hs2_le : firstOcc (m + 2) c ⟨1, by omega⟩ ≤ m / 2 := by omega
    exact ind_step_pair_contradiction hm hm_odd hc hno hocc_n1 hocc_n2 hs2_le
  exact ind_step_unique_of_firstOcc_one hm_odd hc hocc_n2 hs2_eq

private lemma propTarget_of_odd {n : ℕ} (hn : 5 ≤ n) (hn_odd : n % 2 = 1) : PropTarget n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h5 : n = 5
    · subst h5; exact propTarget_five
    · by_cases h7 : n = 7
      · subst h7; exact propTarget_seven
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        exact propTarget_step (by omega) (by omega) (ih m (by omega) (by omega) (by omega))

/-- Lower first-occurrence bound in `[n + 2]` for `n ≥ 7` odd: any ordered exact
`((n + 7) / 2)`-coloring `c` of `[n + 2]` avoiding rainbow solutions to `schurEq 4` with
`firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, _⟩ = n + 1` satisfies
`n - 2 * j + 3 ≤ firstOcc (n + 2) c ⟨(n + 9) / 2 - 2 - j, _⟩` for all
`2 ≤ j ≤ (n + 3) / 4`. -/
theorem ineq_star_lower {n : ℕ} (hn : 7 ≤ n) (hn_odd : n % 2 = 1)
    {c : ℕ → Fin ((n + 7) / 2)} (hc : IsOrderedColoring (n + 2) ((n + 7) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) (n + 2) c)
    (hocc_n1 : firstOcc (n + 2) c ⟨(n + 9) / 2 - 3, by omega⟩ = n + 1)
    (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j ≤ (n + 3) / 4) :
    n - 2 * j + 3 ≤ firstOcc (n + 2) c ⟨(n + 9) / 2 - 2 - j, by omega⟩ :=
  ineq_star_lower_aux hn hn_odd (fun _ hk _ hk_odd ↦ propTarget_of_odd hk hk_odd)
    hc hno hocc_n1 j hj1 hj2

/-- Exact rainbow number for `x₁ + x₂ + x₃ = x₄` on `[n]` when `n ≥ 5` is odd:
$\mathrm{rb}([n], x_1 + x_2 + x_3 = x_4) = \frac{1}{2}(n + 7)$. -/
theorem rainbowNumber_schurEq_four_odd {n : ℕ} (hn : 5 ≤ n) (hn_odd : n % 2 = 1) :
    rainbowNumber (schurEq 4) n = (n + 7) / 2 :=
  (propTarget_of_odd hn hn_odd).1

/-- Ordered uniqueness for `x₁ + x₂ + x₃ = x₄` on `[n]`: for odd $n \ge 5$, any ordered exact
`((n + 5) / 2)`-coloring of `[n]` avoiding rainbow solutions to `x₁ + x₂ + x₃ = x₄` agrees with
`extremalFourColoring n` on `[n]`. -/
theorem unique_ordered_extremal_schurEq_four {n : ℕ} (hn : 5 ≤ n) (hn_odd : n % 2 = 1)
    {c : ℕ → Fin ((n + 5) / 2)} (hc : IsOrderedColoring n ((n + 5) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) n c) :
    Set.EqOn c (extremalFourColoring n) (Set.Icc 1 n) :=
  (propTarget_of_odd hn hn_odd).2 c hc hno

private lemma isOrderedColoring_of_eqOn {n r : ℕ} {f g : ℕ → Fin r}
    (hfg : Set.EqOn f g (Set.Icc 1 n)) (hg : IsOrderedColoring n r g) :
    IsOrderedColoring n r f := by
  have hf_ex : IsExactColoring n r f := fun j ↦ by
    obtain ⟨x, hx, hgx⟩ := hg.1 j
    exact ⟨x, hx, (hfg (Finset.mem_Icc.mp hx)).trans hgx⟩
  have hocc : firstOcc n f = firstOcc n g := by
    ext j
    simp only [firstOcc_def]
    congr 1
    ext a
    exact and_congr_right fun ha ↦ by rw [hfg (Finset.mem_Icc.mp ha)]
  refine ⟨hf_ex, ?_⟩
  rw [hocc]
  exact hg.2

/-- Uniqueness up to color permutation for `x₁ + x₂ + x₃ = x₄` on `[n]`: for odd $n \ge 5$,
every exact `((n + 5) / 2)`-coloring of `[n]` avoiding rainbow solutions to `x₁ + x₂ + x₃ = x₄`
agrees on `[n]` with `extremalFourColoring n` after a unique color permutation. -/
theorem existsUnique_perm_extremal_schurEq_four {n : ℕ} (hn : 5 ≤ n) (hn_odd : n % 2 = 1)
    {c : ℕ → Fin ((n + 5) / 2)} (hc : IsExactColoring n ((n + 5) / 2) c)
    (hno : ¬ HasRainbowSolution (schurEq 4) n c) :
    ∃! σ : Equiv.Perm (Fin ((n + 5) / 2)),
      Set.EqOn (σ ∘ c) (extremalFourColoring n) (Set.Icc 1 n) := by
  obtain ⟨σ, hσ_ord, hσ_uniq⟩ := existsUnique_perm_isOrderedColoring hc
  have hno_ord : ¬ HasRainbowSolution (schurEq 4) n (σ ∘ c) :=
    fun h ↦ hno ((hasRainbowSolution_comp_equiv_iff σ).mp h)
  refine ⟨σ, unique_ordered_extremal_schurEq_four hn hn_odd hσ_ord hno_ord, fun σ' hσ' ↦ ?_⟩
  exact hσ_uniq σ'
    (isOrderedColoring_of_eqOn hσ' (isOrderedColoring_extremalFourColoring hn hn_odd))

/-- Extremal coloring uniqueness for `x₁ + x₂ + x₃ = x₄` on `[n]`: for odd $n \ge 5$, every
extremal coloring of `[n]` for `x₁ + x₂ + x₃ = x₄` agrees on `[n]` with `extremalFourColoring n`
up to a unique color permutation (comparing `Fin.val`). -/
theorem existsUnique_perm_isExtremalColoring_schurEq_four {n : ℕ} (hn : 5 ≤ n)
    (hn_odd : n % 2 = 1) {c : ℕ → Fin (rainbowNumber (schurEq 4) n - 1)}
    (hc : IsExtremalColoring (schurEq 4) n c) :
    ∃! σ : Equiv.Perm (Fin (rainbowNumber (schurEq 4) n - 1)),
      ∀ x ∈ Set.Icc 1 n, (σ (c x)).1 = (extremalFourColoring n x).1 := by
  have hsz : rainbowNumber (schurEq 4) n - 1 = (n + 5) / 2 := by
    rw [rainbowNumber_schurEq_four_odd hn hn_odd]; omega
  let e : Fin (rainbowNumber (schurEq 4) n - 1) ≃ Fin ((n + 5) / 2) := finCongr hsz
  have hc_ex : IsExactColoring n ((n + 5) / 2) (e ∘ c) := fun j ↦ by
    obtain ⟨x, hx, hxj⟩ := hc.1 (e.symm j)
    exact ⟨x, hx, by simp [hxj]⟩
  have hc_no : ¬ HasRainbowSolution (schurEq 4) n (e ∘ c) :=
    fun h ↦ hc.2 ((hasRainbowSolution_comp_equiv_iff e).mp h)
  obtain ⟨τ, hτ, hτ_uniq⟩ := existsUnique_perm_extremal_schurEq_four hn hn_odd hc_ex hc_no
  refine ⟨(e.trans τ).trans e.symm, fun x hx ↦ ?_, fun σ' hσ' ↦ ?_⟩
  · have htx := congrArg Fin.val (hτ hx)
    simpa [e] using htx
  · have hsub : Set.EqOn (((e.symm.trans σ').trans e) ∘ (e ∘ c)) (extremalFourColoring n)
        (Set.Icc 1 n) := by
      intro x hx
      apply Fin.ext
      simpa [e] using hσ' x hx
    have heq := hτ_uniq ((e.symm.trans σ').trans e) hsub
    ext j
    have hj := congrArg (fun p : Equiv.Perm (Fin ((n + 5) / 2)) ↦ (e.symm (p (e j))).1) heq
    simpa [e] using hj

/-- Even-step upper bound for `x₁ + x₂ + x₃ = x₄`: for odd $n \ge 5$,
$\mathrm{rb}([n + 1], x_1 + x_2 + x_3 = x_4) \le \frac{1}{2}(n + 7)$. -/
theorem rainbowNumber_schurEq_four_succ_le {n : ℕ} (hn : 5 ≤ n) (hn_odd : n % 2 = 1) :
    rainbowNumber (schurEq 4) (n + 1) ≤ (n + 7) / 2 := by
  set r := (n + 7) / 2
  have hrb_n : rainbowNumber (schurEq 4) n = r := rainbowNumber_schurEq_four_odd hn hn_odd
  refine rainbowNumber_le_of_forall_exact_hasRainbow (by omega) fun c hc ↦ ?_
  by_contra hno
  obtain ⟨σ, hσ_ord⟩ := exists_perm_isOrderedColoring hc
  have hno' : ¬ HasRainbowSolution (schurEq 4) (n + 1) (σ ∘ c) :=
    fun h ↦ hno ((hasRainbowSolution_comp_equiv_iff σ).mp h)
  set c' := σ ∘ c
  set t := ((Finset.Icc 1 n).image c').card
  have ht_lt : t < r := by
    by_contra hge
    exact hno' (hasRainbowSolution_of_sub_rainbowNumber_le n (by omega) (by omega)
      (by rw [hrb_n]; exact not_lt.mp hge))
  have ht_ge : r - 1 ≤ t := by
    have hsub : (Finset.Icc 1 (n + 1)).image c' ⊆
        insert (c' (n + 1)) ((Finset.Icc 1 n).image c') := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
      by_cases hxn : x ≤ n
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem c' (Finset.mem_Icc.mpr ⟨hx1, hxn⟩))
      · have hxeq : x = n + 1 := by omega
        subst hxeq
        exact Finset.mem_insert_self _ _
    have hcard := Finset.card_le_card hsub
    rw [isExactColoring_iff_image_eq_univ.mp hσ_ord.1, Finset.card_univ, Fintype.card_fin] at hcard
    have h2 := Finset.card_insert_le (c' (n + 1)) ((Finset.Icc 1 n).image c')
    omega
  have ht_eq : ((Finset.Icc 1 n).image c').card = (n + 5) / 2 := by omega
  have h_ext := eqOn_extremal_of_restrict (by omega) hσ_ord hno' ht_eq
    (fun _ h1 h2 ↦ unique_ordered_extremal_schurEq_four hn hn_odd h1 h2)
  have hocc_n1 : firstOcc (n + 1) c' ⟨r - 1, by omega⟩ = n + 1 := by
    apply le_antisymm (firstOcc_le_n hσ_ord.1 ⟨r - 1, by omega⟩)
    by_contra hlt
    have hle_n : firstOcc (n + 1) c' ⟨r - 1, by omega⟩ ≤ n := by omega
    have hmem := (firstOcc_le_iff_lt_card_image (by omega) hσ_ord ⟨r - 1, by omega⟩).mp hle_n
    simp only at hmem
    dsimp only [t] at ht_lt
    omega
  have hc_n1 : c' (n + 1) = ⟨r - 1, by omega⟩ := by
    have := apply_firstOcc hσ_ord.1 ⟨r - 1, by omega⟩
    rwa [hocc_n1] at this
  obtain ⟨h1_eq, hL_eq, hL1_eq⟩ := extremalFour_vals hn hn_odd h_ext
  have hcn1v : (c' (n + 1)).1 = r - 1 := by simp only [hc_n1]
  apply hno'
  refine rainbow_four_of_all_ne 1 (n / 2) (n / 2 + 1) (n + 1)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals exact Fin.ne_of_val_ne (by omega)

/-- Exact rainbow number for `x₁ + x₂ + x₃ = x₄` on `[n]` for all $n \ge 5$:
$\mathrm{rb}([n], x_1 + x_2 + x_3 = x_4) = \left\lfloor \frac{1}{2}(n + 7) \right\rfloor$. -/
theorem rainbowNumber_schurEq_four {n : ℕ} (hn : 5 ≤ n) :
    rainbowNumber (schurEq 4) n = (n + 7) / 2 := by
  by_cases hn_odd : n % 2 = 1
  · exact rainbowNumber_schurEq_four_odd hn hn_odd
  · apply le_antisymm _ (le_rainbowNumber_schurEq_four hn)
    have hm5 : 5 ≤ n - 1 := by omega
    have hm_odd : (n - 1) % 2 = 1 := by omega
    have hsucc := rainbowNumber_schurEq_four_succ_le hm5 hm_odd
    have heq1 : n - 1 + 1 = n := by omega
    have heq2 : (n - 1 + 7) / 2 = (n + 7) / 2 := by omega
    rw [heq1, heq2] at hsucc
    exact hsucc

/-- Exact rainbow number for `x₁ + x₂ + x₃ = x₄` on `[n]` ($n \ge 5$) in real floor form. -/
theorem rainbowNumber_schurEq_four_real {n : ℕ} (hn : 5 ≤ n) :
    rainbowNumber (schurEq 4) n = ⌊(1 / 2 : ℝ) * ((n : ℝ) + 7)⌋₊ := by
  have h1 := rainbowNumber_schurEq_four hn
  have hfloor : ⌊(1 / 2 : ℝ) * ((n : ℝ) + 7)⌋₊ = (n + 7) / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have : 2 * ((n + 7) / 2) ≤ n + 7 := by omega
      have : (2 : ℝ) * (((n + 7) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 7 := by exact_mod_cast this
      linarith
    · have : n + 7 < 2 * ((n + 7) / 2) + 2 := by omega
      have : (n : ℝ) + 7 < 2 * (((n + 7) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
  rw [h1, hfloor]

/-- Exact rainbow number for `x₁ + x₂ + x₃ = x₄` on `[n]` ($n \ge 5$) in integer floor form. -/
theorem rainbowNumber_schurEq_four_intFloor {n : ℕ} (hn : 5 ≤ n) :
    (rainbowNumber (schurEq 4) n : ℤ) = ⌊(1 / 2 : ℝ) * ((n : ℝ) + 7)⌋ := by
  rw [rainbowNumber_schurEq_four_real hn, Int.natCast_floor_eq_floor (by positivity)]

/-! ### Pairing-configuration witnesses at $n = 7$ -/

/-- Arithmetic witness at `n = 7` (`r = (7 + 9) / 2 = 8`): `r - 3 = 5` exceeds
`(7 + 3) / 4 = 2`. -/
theorem prop_three_four_ineq_star_index_witness :
    let n := 7
    let r := (n + 9) / 2
    (n + 3) / 4 < r - 3 ∧ r - 3 = 5 ∧ (n + 3) / 4 = 2 := by
  decide

/-- Explicit ordered exact `7`-coloring of `[9]` (`n = 7`, `r = 8`, `L = 3`, `A = {2, 3}`,
`B = {4, 5}`) with `s₁ = 2 ∈ A`, `s₅ = 8`, `s₆ = 9`, and non-rainbow `{1, x, 7 - x, 8}` for
every `x ∈ A`, where `n - 2 = 5 ∈ B` has `c(5) = 1 < 3` and `c(6) = 3 ≠ 4`. -/
def propThreeFourLine392Witness (x : ℕ) : Fin 7 :=
  if x ≤ 1 then 0 else if x = 2 then 1 else if x = 3 then 0
  else if x = 4 then 2 else if x = 5 then 1 else if x = 6 then 3
  else if x = 7 then 4 else if x = 8 then 5 else 6

theorem propThreeFourLine392Witness_def (x : ℕ) :
    propThreeFourLine392Witness x =
      if x ≤ 1 then 0 else if x = 2 then 1 else if x = 3 then 0
      else if x = 4 then 2 else if x = 5 then 1 else if x = 6 then 3
      else if x = 7 then 4 else if x = 8 then 5 else 6 :=
  rfl

/-- Verification that `propThreeFourLine392Witness` satisfies every local premise of the pairing
configuration at `n = 7` (`n + 2 = 9`, `r = 8`) while `(c (7 - 2)).1 < (7 + 9) / 2 - 5` and
`(c (7 - 1)).1 ≠ (7 + 9) / 2 - 4` (since `7 - 2 = 5 ∈ B`). -/
theorem prop_three_four_line_392_counterexample :
    IsOrderedColoring 9 7 propThreeFourLine392Witness ∧
      firstOcc 9 propThreeFourLine392Witness 5 = 8 ∧
      firstOcc 9 propThreeFourLine392Witness 6 = 9 ∧
      firstOcc 9 propThreeFourLine392Witness 1 = 2 ∧
      (∀ x ∈ Finset.Icc 2 (7 / 2),
        propThreeFourLine392Witness x = 0 ∨
          propThreeFourLine392Witness (7 - x) = 0 ∨
          propThreeFourLine392Witness x = propThreeFourLine392Witness (7 - x)) ∧
      7 - 2 ∈ Finset.Icc (7 / 2 + 1) (7 - 2) ∧
      (propThreeFourLine392Witness (7 - 2)).1 < (7 + 9) / 2 - 5 ∧
      (propThreeFourLine392Witness (7 - 1)).1 ≠ (7 + 9) / 2 - 4 := by
  let tgt : Fin 7 → ℕ := fun j ↦ match j with
    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 9
  have h_hit : ∀ j : Fin 7,
      tgt j ∈ Finset.Icc 1 9 ∧ propThreeFourLine392Witness (tgt j) = j := by decide
  have hex : IsExactColoring 9 7 propThreeFourLine392Witness := fun j ↦ ⟨tgt j, h_hit j⟩
  have h_min : ∀ j : Fin 7, ∀ z ∈ Finset.Icc 1 9, z < tgt j →
      propThreeFourLine392Witness z ≠ j := by decide
  have hocc : ∀ j : Fin 7, firstOcc 9 propThreeFourLine392Witness j = tgt j := by
    intro j
    apply le_antisymm (firstOcc_le (h_hit j).1 (h_hit j).2)
    by_contra hlt
    exact h_min j _ (firstOcc_mem_Icc hex j) (not_le.mp hlt) (apply_firstOcc hex j)
  have h_mono : ∀ i j : Fin 7, i < j → tgt i < tgt j := by decide
  have hord : IsOrderedColoring 9 7 propThreeFourLine392Witness :=
    ⟨hex, fun i j hij ↦ by rw [hocc i, hocc j]; exact h_mono i j hij⟩
  refine ⟨hord, hocc 5, hocc 6, hocc 1, by decide, by decide, by decide, by decide⟩

end PropThreeFour

end Papers.arxiv_1901_08613
