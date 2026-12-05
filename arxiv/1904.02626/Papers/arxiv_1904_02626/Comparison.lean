module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_1904_02626.LevelsetPyramid

/-!
# Comparison of Zigzag Persistence Diagrams and Box Measures with Refined Homology

This module completes the grid-free comparison between the parametrized zigzag persistence diagrams
and box measures of Carlsson–de Silva–Kališnik–Morozov (CSKM) and the Burghelea–Haller (BH) refined
homology multiplicities and box-quotient vector spaces of a homologically tame real-valued map
$f : X \to \mathbb{R}$ over a field $k$, following Dan Burghelea (`arXiv:1904.02626v2`):
1. Canonical grid-free CSKM barcode multisets $\mathcal{B}^c_r$, $\mathcal{B}^o_r$,
   $\mathcal{B}^{c,o}_r$, $\mathcal{B}^{o,c}_r$, critical-grid independence, endpoint ordering, and
   negative-degree vanishing.
2. Grid-free barcode dimension formulas for closed sublevel and superlevel homology, ambient image
   submodules $\mathbb{I}_a(r)$ and $\mathbb{I}^b(r)$, $F_r(a, b)$, $T_r(a, b)$, $\delta^f_r$, and
   $\gamma^f_r$, plus finiteness of $\mathrm{supp}(\delta^f_r)$ and $\mathrm{supp}(\gamma^f_r)$.
3. CSKM persistence diagrams, finiteness of their supports, and agreement on $\mathbb{R}^2_+$ with
   $\delta^f_r$, $\delta^f_{r + 1} \circ T$, $\gamma^f_r$, and $\gamma^f_r \circ T$.
4. CSKM box measures (finite and `EReal`-extended for $-\infty \le a < b < c < d \le +\infty$),
   equivalence with $[b, c] \subseteq I \subseteq (a, d)$ for $b \le c$, regular-endpoint agreement
   with the literal Equation `(1)` formulas, and dimension identities with the BH box quotients
   $\mathbb{F}_r$ and $\mathbb{T}_r$ for $a \le b \le c \le d$.

## Main declarations

* `cskmClosedBarcodes`, `cskmOpenBarcodes`,
  `cskmClosedOpenBarcodes`, `cskmOpenClosedBarcodes`,
  `cskmClosedBarcodes_eq_gridClosedBarcodes`,
  `cskmOpenBarcodes_eq_gridOpenBarcodes`,
  `cskmClosedOpenBarcodes_eq_gridClosedOpenBarcodes`,
  `cskmOpenClosedBarcodes_eq_gridOpenClosedBarcodes`.
* `finrank_sublevel_eq_cskmBarcodes`,
  `finrank_bhSublevelImage_eq_cskmBarcodes`,
  `finrank_superlevel_eq_cskmBarcodes`,
  `finrank_bhSuperlevelImage_eq_cskmBarcodes`,
  `bhFDim_eq_cskmBarcodes`,
  `bhFDim_eq_cskmClosedBarcodes_of_le`,
  `bhDelta_eq_count_cskmOpenBarcodes_of_gt`,
  `bhDelta_eq_count_cskmClosedBarcodes_of_le`,
  `bhTDim_eq_cskmClosedOpenBarcodes_of_le`,
  `bhTDim_eq_cskmOpenClosedBarcodes_of_ge`,
  `bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt`,
  `bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt`,
  `finite_support_bhDelta`, `finite_support_bhGamma`.
* `cskmDgmClosed`, `cskmDgmClosedOpen`,
  `cskmDgmOpen`, `cskmDgmOpenClosed`,
  `eqOn_cskmDgmClosed_bhDelta`,
  `eqOn_cskmDgmOpen_bhDelta_comp_diagSwap`,
  `eqOn_cskmDgmOpen_sub_one_bhDelta_comp_diagSwap`,
  `eqOn_cskmDgmClosedOpen_bhGamma`,
  `eqOn_cskmDgmOpenClosed_bhGamma_comp_diagSwap`.
* `cskmMuClosed`, `cskmMuClosedOpen`,
  `cskmMuOpen`, `cskmMuOpenClosed`,
  `cskmMuClosedEReal`, `cskmMuClosedOpenEReal`,
  `cskmMuOpenEReal`, `cskmMuOpenClosedEReal`,
  `erealOpenInterval`,
  `cskmMuClosed_eq_card_Icc_subset_Ioo`,
  `cskmMuClosedOpen_eq_card_Icc_subset_Ioo`,
  `cskmMuOpen_eq_card_Icc_subset_Ioo`,
  `cskmMuOpenClosed_eq_card_Icc_subset_Ioo`,
  `cskmMuClosedEReal_eq_card_Icc_subset_erealOpenInterval`,
  `cskmMuClosedOpenEReal_eq_card_Icc_subset_erealOpenInterval`,
  `cskmMuOpenEReal_eq_card_Icc_subset_erealOpenInterval`,
  `cskmMuOpenClosedEReal_eq_card_Icc_subset_erealOpenInterval`,
  `cskmMuClosedOpenPrinted`, `cskmMuOpenPrinted`,
  `cskmMuOpenClosedPrinted`,
  `cskmMuClosed_eq_finrank_bhFBoxQuot`,
  `cskmMuClosedOpen_eq_finrank_bhTUpperBoxQuot`,
  `cskmMuOpenClosed_eq_finrank_bhTLowerBoxQuot`,
  `cskmMuOpen_eq_finrank_bhFBoxQuot`,
  `cskmMuOpen_sub_one_eq_finrank_bhFBoxQuot`.

## Source correspondence

* Section 1 (`main.tex` lines 129–130):
  `finite_support_bhDelta`, `finite_support_bhGamma`.
* Proposition 1.1 (`main.tex` lines 143–152, 354–360) and Proposition 1.2
  (`main.tex` lines 153–160, 352–360): persistence diagram `Set.EqOn` theorems on
  `upperHalfPlane` and box-measure dimension theorems on `bhFBoxQuot`, `bhTUpperBoxQuot`, and
  `bhTLowerBoxQuot`.
* Subsections 2.1–2.2, Equations `(1)`–`(2)` and `(6)`–`(13)` (`main.tex` lines 182–223, 274–348):
  CSKM barcodes, box measures, persistence diagrams, and dimension/multiplicity readouts.
* Note on manuscript typography (`arXiv:1904.02626v2`):
  * Proposition 1.1 (`main.tex` lines 146–148): `(b)` writes $\rho^f_{r - 1} \cdot T$ for
    $\mathrm{Dgm}^\vee(H_r(\mathbb{X}))$, whereas Equation `(7)` gives $\delta^f_{r + 1} \circ T$
    (and $\mathrm{Dgm}^\vee(H_{r - 1}(\mathbb{X})) = \delta^f_r \circ T$); `(c)` and `(d)` print
    $\rho^f_r$ and $\rho^f_{r - 1} \cdot T$ in place of $\gamma^f_r$ and $\gamma^f_r \circ T$
    (compare Section 3, lines 358 and 360).
  * Proposition 1.2 (`main.tex` lines 157–158): `(C)` prints the right-hand side
    $\dim \mathbb{F}_r((c, d] \times [a, b))$ of $\mu^\vee_{H_{r - 1}}$ instead of $\mu^{//}_{H_r}
    = \dim \mathbb{T}_r([c, d) \times [a, b))$ (compare Equations `(5)`, `(12)`, and line 360);
    `(D)` writes $\dim \mathbb{F}_r((c, d] \times [a, b))$ in place of
    $\dim \mathbb{F}_{r + 1}((c, d] \times [a, b))$.
  * Equation `(1)` (`main.tex` lines 208–210): endpoint strictness signs for $\mu^{c,o}_{H_r}$,
    $\mu^o_{H_r}$, and $\mu^{o,c}_{H_r}$ omit boundary critical values relative to
    $[b, c] \subseteq I \subseteq (a, d)$; both `cskmMu*` and `cskmMu*Printed` are formalized along
    with regular-value agreement theorems.
  * Subsection 2.2 (`main.tex` lines 306–310, 334, 345): Equation `(6)` omits `+` and uses strict
    bounds $b < l(I) < r(I) < a$ instead of $b \le l(I) < r(I) \le a$, while Equations `(11)` and
    `(13)` print $\mathcal{B}^o_{r - 1}$ in place of $\mathcal{B}^{c,o}_r$ and
    $\mathcal{B}^{o,c}_r$.
-/

public noncomputable section

universe u

namespace Papers.arxiv_1904_02626

private lemma zigzagBarcode_pyramidZigzagRep_of_lt_zero {X : Type u} [TopologicalSpace X]
    {k : Type u} [Field k] {f : X → ℝ} {m : ℕ} {s : Fin (m + 1) → ℝ} (hg : IsCriticalGrid k f s)
    (γ : StaircasePath m) {r : ℤ} (hr : r < 0) :
    zigzagBarcode γ.dir (pyramidZigzagRep k f s hg.strictMono γ r) = 0 := by
  obtain ⟨B⟩ := exists_zigzagIntervalBasis (isFinDim_pyramidZigzagRep hg γ r)
  rw [← B.toMultiset_eq_zigzagBarcode, Multiset.eq_zero_iff_forall_notMem]
  intro pq hpq
  have hle : pq.1 ≤ pq.2 := by
    rw [B.toMultiset_def, Multiset.mem_map] at hpq; rcases hpq with ⟨b, _, rfl⟩; exact B.end_le b
  have hsub : Subsingleton ((pyramidZigzagRep k f s hg.strictMono γ r).obj
      ((CategoryTheory.Paths.of (TauCeti.OrientedPathQuiver (2 * m + 2) γ.dir)).obj ⟨pq.1⟩)) := by
    rw [pyramidZigzagRep_obj]; exact subsingleton_zSingularHomology_of_lt_zero k _ hr
  have hf := B.finrank_obj pq.1
  rw [Module.finrank_zero_of_subsingleton] at hf
  have hmem : pq ∈ B.toMultiset.filter (fun ab ↦ ab.1 ≤ pq.1 ∧ pq.1 ≤ ab.2) :=
    Multiset.mem_filter.mpr ⟨hpq, le_rfl, hle⟩
  rw [Multiset.card_eq_zero.mp hf.symm] at hmem
  exact Multiset.notMem_zero _ hmem

private lemma Ioo_subset_Iio_iff_of_lt {x y a : ℝ} (hxy : x < y) :
    Set.Ioo x y ⊆ Set.Iio a ↔ y ≤ a := by
  refine ⟨fun h ↦ le_of_not_gt fun hay ↦ ?_, fun h _ hz ↦ lt_of_lt_of_le hz.2 h⟩
  have hlt : max x a < y := max_lt hxy hay
  have ha : (max x a + y) / 2 < a := h ⟨by linarith [le_max_left x a], by linarith⟩
  linarith [le_max_right x a]

private lemma Ioo_subset_Ioi_iff_of_lt {x y b : ℝ} (hxy : x < y) :
    Set.Ioo x y ⊆ Set.Ioi b ↔ b ≤ x := by
  refine ⟨fun h ↦ le_of_not_gt fun hxb ↦ ?_, fun h _ hz ↦ lt_of_le_of_lt h hz.1⟩
  have hlt : x < min y b := lt_min hxy hxb
  have hb : b < (x + min y b) / 2 := h ⟨by linarith, by linarith [min_le_left y b]⟩
  linarith [min_le_right y b]

private lemma finite_support_multiset_count (M : Multiset (ℝ × ℝ)) :
    (Function.support M.count).Finite := by
  classical
  refine M.toFinset.finite_toSet.subset fun p hp ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.count_ne_zero]
  exact Function.mem_support.mp hp

private lemma card_filter_cons {α : Type*} (x : α) (s : Multiset α) (P : α → Prop)
    [DecidablePred P] :
    ((x ::ₘ s).filter P).card = (if P x then 1 else 0) + (s.filter P).card := by
  rw [Multiset.filter_cons, Multiset.card_add]; split_ifs <;> simp

private lemma multiset_alternating_card {α : Type*} (M : Multiset α) (U B L R Box : α → Prop)
    [DecidablePred U] [DecidablePred B] [DecidablePred L] [DecidablePred R] [DecidablePred Box]
    (hpt : ∀ x ∈ M,
      (if U x then (1 : ℤ) else 0) + (if B x then 1 else 0) -
        (if L x then 1 else 0) - (if R x then 1 else 0) = if Box x then 1 else 0) :
    ((M.filter U).card : ℤ) + (M.filter B).card - (M.filter L).card - (M.filter R).card =
      (M.filter Box).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have hx := hpt x (Multiset.mem_cons_self x s)
    have ih' := ih fun y hy ↦ hpt y (Multiset.mem_cons_of_mem hy)
    rw [card_filter_cons, card_filter_cons, card_filter_cons, card_filter_cons, card_filter_cons]
    push_cast; linarith [hx, ih']

private lemma ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℤ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  split_ifs <;> simp_all

private lemma ite_sub_ite_le {x y z : ℝ} (hxy : x ≤ y) :
    (if z ≤ y then (1 : ℤ) else 0) - (if z ≤ x then 1 else 0) =
      if x < z ∧ z ≤ y then 1 else 0 := by
  by_cases h1 : z ≤ y <;> by_cases h2 : z ≤ x <;>
    simp [h1, h2, lt_of_not_ge, not_lt_of_ge]; linarith

private lemma ite_sub_ite_ge {x y z : ℝ} (hxy : x ≤ y) :
    (if x ≤ z then (1 : ℤ) else 0) - (if y ≤ z then 1 else 0) =
      if x ≤ z ∧ z < y then 1 else 0 := by
  by_cases h1 : x ≤ z <;> by_cases h2 : y ≤ z <;>
    simp [h1, h2, lt_of_not_ge, not_lt_of_ge]; linarith

private lemma multiset_closed_rect_card (M : Multiset (ℝ × ℝ)) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    ((M.filter (fun p ↦ p.1 ≤ b ∧ c ≤ p.2)).card : ℤ) +
        (M.filter (fun p ↦ p.1 ≤ a ∧ d ≤ p.2)).card -
        (M.filter (fun p ↦ p.1 ≤ a ∧ c ≤ p.2)).card -
        (M.filter (fun p ↦ p.1 ≤ b ∧ d ≤ p.2)).card =
      (M.filter (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 < d)).card :=
  multiset_alternating_card M _ _ _ _ _ fun p _ ↦ by
    rw [ite_and_mul (p.1 ≤ b), ite_and_mul (p.1 ≤ a), ite_and_mul (p.1 ≤ a), ite_and_mul (p.1 ≤ b)]
    calc _ = ((if p.1 ≤ b then (1 : ℤ) else 0) - (if p.1 ≤ a then 1 else 0)) *
        ((if c ≤ p.2 then 1 else 0) - (if d ≤ p.2 then 1 else 0)) := by ring
      _ = _ := by
        rw [ite_sub_ite_le hab, ite_sub_ite_ge hcd, ← ite_and_mul]; simp only [and_assoc]

/-! ### 1. Canonical grid-free CSKM barcode multisets -/

section BarcodesDefs

variable {X : Type u} [TopologicalSpace X] (f : X → ℝ) (k : Type u) [Field k]
  [IsHomologicallyTame k f]

/-- The multiset $\mathcal{B}^c_r$ of closed degree-$r$ zigzag persistence barcodes of $f$. -/
def cskmClosedBarcodes (r : ℤ) : Multiset (ℝ × ℝ) :=
  gridClosedBarcodes k f
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec.strictMono r

/-- Unfolding identity for `cskmClosedBarcodes`. -/
theorem cskmClosedBarcodes_def (r : ℤ) :
    cskmClosedBarcodes f k r =
      gridClosedBarcodes k f
        (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose
        (IsHomologicallyTame.exists_criticalGrid (k := k)
          (f := f)).choose_spec.choose_spec.strictMono r := by rfl

/-- The multiset $\mathcal{B}^o_r$ of open degree-$r$ zigzag persistence barcodes of $f$. -/
def cskmOpenBarcodes (r : ℤ) : Multiset (ℝ × ℝ) :=
  gridOpenBarcodes k f
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec.strictMono r

/-- Unfolding identity for `cskmOpenBarcodes`. -/
theorem cskmOpenBarcodes_def (r : ℤ) :
    cskmOpenBarcodes f k r =
      gridOpenBarcodes k f
        (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose
        (IsHomologicallyTame.exists_criticalGrid (k := k)
          (f := f)).choose_spec.choose_spec.strictMono r := by rfl

/-- The multiset $\mathcal{B}^{c,o}_r$ of closed-open degree-$r$ zigzag persistence barcodes of
$f$. -/
def cskmClosedOpenBarcodes (r : ℤ) : Multiset (ℝ × ℝ) :=
  gridClosedOpenBarcodes k f
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec.strictMono r

/-- Unfolding identity for `cskmClosedOpenBarcodes`. -/
theorem cskmClosedOpenBarcodes_def (r : ℤ) :
    cskmClosedOpenBarcodes f k r =
      gridClosedOpenBarcodes k f
        (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose
        (IsHomologicallyTame.exists_criticalGrid (k := k)
          (f := f)).choose_spec.choose_spec.strictMono r := by rfl

/-- The multiset $\mathcal{B}^{o,c}_r$ of open-closed degree-$r$ zigzag persistence barcodes of
$f$. -/
def cskmOpenClosedBarcodes (r : ℤ) : Multiset (ℝ × ℝ) :=
  gridOpenClosedBarcodes k f
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec.strictMono r

/-- Unfolding identity for `cskmOpenClosedBarcodes`. -/
theorem cskmOpenClosedBarcodes_def (r : ℤ) :
    cskmOpenClosedBarcodes f k r =
      gridOpenClosedBarcodes k f
        (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose
        (IsHomologicallyTame.exists_criticalGrid (k := k)
          (f := f)).choose_spec.choose_spec.strictMono r := by rfl

end BarcodesDefs

section BarcodesGrid

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ} {k : Type u} [Field k]
  [IsHomologicallyTame k f]

/-- Agreement of `cskmClosedBarcodes` with `gridClosedBarcodes` on any critical grid $s$. -/
theorem cskmClosedBarcodes_eq_gridClosedBarcodes {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) :
    cskmClosedBarcodes f k r = gridClosedBarcodes k f s hg.strictMono r :=
  gridClosedBarcodes_eq_of_isCriticalGrid
    (IsHomologicallyTame.continuous_map (k := k) (f := f))
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec hg r

/-- Agreement of `cskmOpenBarcodes` with `gridOpenBarcodes` on any critical grid $s$. -/
theorem cskmOpenBarcodes_eq_gridOpenBarcodes {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) :
    cskmOpenBarcodes f k r = gridOpenBarcodes k f s hg.strictMono r :=
  gridOpenBarcodes_eq_of_isCriticalGrid
    (IsHomologicallyTame.continuous_map (k := k) (f := f))
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec hg r

/-- Agreement of `cskmClosedOpenBarcodes` with `gridClosedOpenBarcodes` on any critical grid $s$. -/
theorem cskmClosedOpenBarcodes_eq_gridClosedOpenBarcodes {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) :
    cskmClosedOpenBarcodes f k r = gridClosedOpenBarcodes k f s hg.strictMono r :=
  gridClosedOpenBarcodes_eq_of_isCriticalGrid
    (IsHomologicallyTame.continuous_map (k := k) (f := f))
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec hg r

/-- Agreement of `cskmOpenClosedBarcodes` with `gridOpenClosedBarcodes` on any critical grid $s$. -/
theorem cskmOpenClosedBarcodes_eq_gridOpenClosedBarcodes {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) :
    cskmOpenClosedBarcodes f k r = gridOpenClosedBarcodes k f s hg.strictMono r :=
  gridOpenClosedBarcodes_eq_of_isCriticalGrid
    (IsHomologicallyTame.continuous_map (k := k) (f := f))
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec hg r

/-- Every closed barcode $p \in \mathcal{B}^c_r$ has ordered endpoints $p.1 \le p.2$. -/
theorem fst_le_snd_of_mem_cskmClosedBarcodes {r : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ cskmClosedBarcodes f k r) : p.1 ≤ p.2 := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmClosedBarcodes_eq_gridClosedBarcodes hg r, gridClosedBarcodes_def] at hp
  obtain ⟨_, hij, hm⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hm).2]; exact hg.strictMono.monotone (Finset.mem_filter.mp hij).2

/-- Every open barcode $p \in \mathcal{B}^o_r$ has strictly ordered endpoints $p.1 < p.2$. -/
theorem fst_lt_snd_of_mem_cskmOpenBarcodes {r : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ cskmOpenBarcodes f k r) : p.1 < p.2 := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmOpenBarcodes_eq_gridOpenBarcodes hg r, gridOpenBarcodes_def] at hp
  obtain ⟨_, hij, hm⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hm).2]; exact hg.strictMono (Finset.mem_filter.mp hij).2

/-- Every closed-open barcode $p \in \mathcal{B}^{c,o}_r$ has strictly ordered endpoints
$p.1 < p.2$. -/
theorem fst_lt_snd_of_mem_cskmClosedOpenBarcodes {r : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ cskmClosedOpenBarcodes f k r) : p.1 < p.2 := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmClosedOpenBarcodes_eq_gridClosedOpenBarcodes hg r, gridClosedOpenBarcodes_def] at hp
  obtain ⟨_, hij, hm⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hm).2]; exact hg.strictMono (Finset.mem_filter.mp hij).2

/-- Every open-closed barcode $p \in \mathcal{B}^{o,c}_r$ has strictly ordered endpoints
$p.1 < p.2$. -/
theorem fst_lt_snd_of_mem_cskmOpenClosedBarcodes {r : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ cskmOpenClosedBarcodes f k r) : p.1 < p.2 := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmOpenClosedBarcodes_eq_gridOpenClosedBarcodes hg r, gridOpenClosedBarcodes_def] at hp
  obtain ⟨_, hij, hm⟩ := Multiset.mem_sum.mp hp
  rw [(Multiset.mem_replicate.mp hm).2]; exact hg.strictMono (Finset.mem_filter.mp hij).2

end BarcodesGrid

private lemma continuous_of_tame {X : Type u} [TopologicalSpace X] (f : X → ℝ) (k : Type u)
    [Field k] [IsHomologicallyTame k f] : Continuous f :=
  IsHomologicallyTame.continuous_map (k := k) (f := f)

section GridFreeComparison

variable {X : Type u} [TopologicalSpace X] (f : X → ℝ) (k : Type u) [Field k]
  [IsHomologicallyTame k f]

@[simp] theorem cskmClosedBarcodes_of_lt_zero {r : ℤ} (hr : r < 0) :
    cskmClosedBarcodes f k r = 0 := by
  obtain ⟨m, s, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmClosedBarcodes_eq_gridClosedBarcodes hg r, gridClosedBarcodes_def,
    zigzagBarcode_pyramidZigzagRep_of_lt_zero hg (botStaircase m) hr]; simp

@[simp] theorem cskmOpenBarcodes_of_lt_zero {r : ℤ} (hr : r < 0) : cskmOpenBarcodes f k r = 0 := by
  obtain ⟨m, s, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmOpenBarcodes_eq_gridOpenBarcodes hg r, gridOpenBarcodes_def,
    zigzagBarcode_pyramidZigzagRep_of_lt_zero hg (botStaircase m) hr]; simp

@[simp] theorem cskmClosedOpenBarcodes_of_lt_zero {r : ℤ} (hr : r < 0) :
    cskmClosedOpenBarcodes f k r = 0 := by
  obtain ⟨m, s, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmClosedOpenBarcodes_eq_gridClosedOpenBarcodes hg r, gridClosedOpenBarcodes_def,
    zigzagBarcode_pyramidZigzagRep_of_lt_zero hg (botStaircase m) hr]; simp

@[simp] theorem cskmOpenClosedBarcodes_of_lt_zero {r : ℤ} (hr : r < 0) :
    cskmOpenClosedBarcodes f k r = 0 := by
  obtain ⟨m, s, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmOpenClosedBarcodes_eq_gridOpenClosedBarcodes hg r, gridOpenClosedBarcodes_def,
    zigzagBarcode_pyramidZigzagRep_of_lt_zero hg (botStaircase m) hr]; simp

/-! ### 2. Grid-free homological dimension readouts and finite support -/

/-- For $p \in \mathcal{B}^o_r$, $(p.1, p.2) \subseteq (-\infty, a)$ is equivalent to
$p.2 \le a$. -/
theorem cskmOpenBarcodes_filter_Ioo_subset_Iio (r : ℤ) (a : ℝ) :
    @Multiset.filter (ℝ × ℝ) (fun p ↦ Set.Ioo p.1 p.2 ⊆ Set.Iio a) (Classical.decPred _)
        (cskmOpenBarcodes f k r) = (cskmOpenBarcodes f k r).filter (fun p ↦ p.2 ≤ a) :=
  @Multiset.filter_congr _ _ _ (Classical.decPred _) _ _ fun _ hp ↦
    Ioo_subset_Iio_iff_of_lt (fst_lt_snd_of_mem_cskmOpenBarcodes hp)

/-- For $p \in \mathcal{B}^o_r$, $(p.1, p.2) \subseteq (b, \infty)$ is equivalent to
$b \le p.1$. -/
theorem cskmOpenBarcodes_filter_Ioo_subset_Ioi (r : ℤ) (b : ℝ) :
    @Multiset.filter (ℝ × ℝ) (fun p ↦ Set.Ioo p.1 p.2 ⊆ Set.Ioi b) (Classical.decPred _)
        (cskmOpenBarcodes f k r) = (cskmOpenBarcodes f k r).filter (fun p ↦ b ≤ p.1) :=
  @Multiset.filter_congr _ _ _ (Classical.decPred _) _ _ fun _ hp ↦
    Ioo_subset_Ioi_iff_of_lt (fst_lt_snd_of_mem_cskmOpenBarcodes hp)

/-- For $p \in \mathcal{B}^o_r$, $(p.1, p.2) \subseteq (b, a)$ is equivalent to
$b \le p.1 \wedge p.2 \le a$. -/
theorem cskmOpenBarcodes_filter_Ioo_subset_Ioo (r : ℤ) (b a : ℝ) :
    @Multiset.filter (ℝ × ℝ) (fun p ↦ Set.Ioo p.1 p.2 ⊆ Set.Ioo b a) (Classical.decPred _)
        (cskmOpenBarcodes f k r) = (cskmOpenBarcodes f k r).filter (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a) := by
  refine @Multiset.filter_congr _ _ _ (Classical.decPred _) _ _ fun p hp ↦ ?_
  have hlt := fst_lt_snd_of_mem_cskmOpenBarcodes hp
  rw [show Set.Ioo b a = Set.Ioi b ∩ Set.Iio a from rfl, Set.subset_inter_iff,
    Ioo_subset_Ioi_iff_of_lt hlt, Ioo_subset_Iio_iff_of_lt hlt]

/-- Closed sublevel homology dimension $\dim_k H_r(f^{-1}(-\infty, a]; k)$ via CSKM barcodes. -/
theorem finrank_sublevel_eq_cskmBarcodes (r : ℤ) (a : ℝ) :
    Module.finrank k (zSingularHomology k ↥(sublevelSet f a) r) =
      ((cskmClosedBarcodes f k r).filter (fun p ↦ p.1 ≤ a)).card +
        ((cskmClosedOpenBarcodes f k r).filter (fun p ↦ p.1 ≤ a ∧ a < p.2)).card +
        ((cskmOpenBarcodes f k (r - 1)).filter (fun p ↦ p.2 ≤ a)).card := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  simp only [cskmClosedBarcodes_eq_gridClosedBarcodes hg,
    cskmClosedOpenBarcodes_eq_gridClosedOpenBarcodes hg, cskmOpenBarcodes_eq_gridOpenBarcodes hg]
  exact finrank_sublevel_eq_gridBarcodes (continuous_of_tame f k) hg r a

/-- Ambient sublevel homology image dimension $\dim_k \mathbb{I}_a(r)$ via CSKM barcodes. -/
theorem finrank_bhSublevelImage_eq_cskmBarcodes (r : ℤ) (a : ℝ) :
    Module.finrank k ↥(bhSublevelImage f k r a) =
      ((cskmClosedBarcodes f k r).filter (fun p ↦ p.1 ≤ a)).card +
        ((cskmOpenBarcodes f k (r - 1)).filter (fun p ↦ p.2 ≤ a)).card := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  simp only [cskmClosedBarcodes_eq_gridClosedBarcodes hg, cskmOpenBarcodes_eq_gridOpenBarcodes hg]
  exact finrank_bhSublevelImage_eq_gridBarcodes (continuous_of_tame f k) hg r a

/-- Closed superlevel homology dimension $\dim_k H_r(f^{-1}[b, \infty); k)$ via CSKM barcodes. -/
theorem finrank_superlevel_eq_cskmBarcodes (r : ℤ) (b : ℝ) :
    Module.finrank k (zSingularHomology k ↥(superlevelSet f b) r) =
      ((cskmClosedBarcodes f k r).filter (fun p ↦ b ≤ p.2)).card +
        ((cskmOpenClosedBarcodes f k r).filter (fun p ↦ p.1 < b ∧ b ≤ p.2)).card +
        ((cskmOpenBarcodes f k (r - 1)).filter (fun p ↦ b ≤ p.1)).card := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  simp only [cskmClosedBarcodes_eq_gridClosedBarcodes hg,
    cskmOpenClosedBarcodes_eq_gridOpenClosedBarcodes hg, cskmOpenBarcodes_eq_gridOpenBarcodes hg]
  exact finrank_superlevel_eq_gridBarcodes (continuous_of_tame f k) hg r b

/-- Ambient superlevel homology image dimension $\dim_k \mathbb{I}^b(r)$ via CSKM barcodes. -/
theorem finrank_bhSuperlevelImage_eq_cskmBarcodes (r : ℤ) (b : ℝ) :
    Module.finrank k ↥(bhSuperlevelImage f k r b) =
      ((cskmClosedBarcodes f k r).filter (fun p ↦ b ≤ p.2)).card +
        ((cskmOpenBarcodes f k (r - 1)).filter (fun p ↦ b ≤ p.1)).card := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  simp only [cskmClosedBarcodes_eq_gridClosedBarcodes hg, cskmOpenBarcodes_eq_gridOpenBarcodes hg]
  exact finrank_bhSuperlevelImage_eq_gridBarcodes (continuous_of_tame f k) hg r b

/-- For all $a, b \in \mathbb{R}$, $F_r(a, b)$ equals closed $r$-barcodes with $l(I) \le a$ and
$b \le r(I)$ plus open $(r - 1)$-barcodes with $b \le l(I)$ and $r(I) \le a$. -/
theorem bhFDim_eq_cskmBarcodes (r : ℤ) (a b : ℝ) :
    bhFDim f k r a b =
      ((cskmClosedBarcodes f k r).filter (fun p ↦ p.1 ≤ a ∧ b ≤ p.2)).card +
        ((cskmOpenBarcodes f k (r - 1)).filter (fun p ↦ b ≤ p.1 ∧ p.2 ≤ a)).card := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  simp only [cskmClosedBarcodes_eq_gridClosedBarcodes hg, cskmOpenBarcodes_eq_gridOpenBarcodes hg]
  exact bhFDim_eq_gridBarcodes (continuous_of_tame f k) hg r a b

/-- Strictly below the diagonal ($b < a$), $\delta^f_r(a, b)$ equals the multiplicity of $(b, a)$
in $\mathcal{B}^o_{r - 1}$. -/
theorem bhDelta_eq_count_cskmOpenBarcodes_of_gt (r : ℤ) {a b : ℝ} (hba : b < a) :
    bhDelta f k r (a, b) = (cskmOpenBarcodes f k (r - 1)).count (b, a) := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmOpenBarcodes_eq_gridOpenBarcodes hg (r - 1)]
  exact bhDelta_eq_count_gridOpenBarcodes_of_gt (continuous_of_tame f k) hg r hba

/-- Above and on the diagonal ($a \le b$), $F_r(a, b)$ counts closed $r$-barcodes satisfying
$l(I) \le a$ and $b \le r(I)$. -/
theorem bhFDim_eq_cskmClosedBarcodes_of_le (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhFDim f k r a b = ((cskmClosedBarcodes f k r).filter (fun p ↦ p.1 ≤ a ∧ b ≤ p.2)).card := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmClosedBarcodes_eq_gridClosedBarcodes hg r]
  exact bhFDim_eq_gridClosedBarcodes_of_le (continuous_of_tame f k) hg r hab

/-- Above and on the diagonal ($a \le b$), $\delta^f_r(a, b)$ equals the multiplicity of $(a, b)$
in $\mathcal{B}^c_r$. -/
theorem bhDelta_eq_count_cskmClosedBarcodes_of_le (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhDelta f k r (a, b) = (cskmClosedBarcodes f k r).count (a, b) := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmClosedBarcodes_eq_gridClosedBarcodes hg r]
  exact bhDelta_eq_count_gridClosedBarcodes_of_le (continuous_of_tame f k) hg r hab

/-- Above and on the diagonal ($a \le b$), $T_r(a, b)$ counts closed-open $r$-barcodes satisfying
$l(I) \le a < r(I) \le b$. -/
theorem bhTDim_eq_cskmClosedOpenBarcodes_of_le (r : ℤ) {a b : ℝ} (hab : a ≤ b) :
    bhTDim f k r a b =
      ((cskmClosedOpenBarcodes f k r).filter (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ b)).card := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmClosedOpenBarcodes_eq_gridClosedOpenBarcodes hg r]
  exact bhTDim_eq_gridClosedOpenBarcodes_of_le (continuous_of_tame f k) hg r hab

/-- Strictly above the diagonal ($a < b$), $\gamma^f_r(a, b)$ equals the multiplicity of $(a, b)$
in $\mathcal{B}^{c,o}_r$. -/
theorem bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt (r : ℤ) {a b : ℝ} (hab : a < b) :
    bhGamma f k r (a, b) = (cskmClosedOpenBarcodes f k r).count (a, b) := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmClosedOpenBarcodes_eq_gridClosedOpenBarcodes hg r]
  exact bhGamma_eq_count_gridClosedOpenBarcodes_of_lt (continuous_of_tame f k) hg r hab

/-- Below and on the diagonal ($b \le a$), $T_r(a, b)$ counts open-closed $r$-barcodes satisfying
$b \le l(I) < a \le r(I)$. -/
theorem bhTDim_eq_cskmOpenClosedBarcodes_of_ge (r : ℤ) {a b : ℝ} (hba : b ≤ a) :
    bhTDim f k r a b =
      ((cskmOpenClosedBarcodes f k r).filter (fun p ↦ b ≤ p.1 ∧ p.1 < a ∧ a ≤ p.2)).card := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmOpenClosedBarcodes_eq_gridOpenClosedBarcodes hg r]
  exact bhTDim_eq_gridOpenClosedBarcodes_of_ge (continuous_of_tame f k) hg r hba

/-- Strictly below the diagonal ($b < a$), $\gamma^f_r(a, b)$ equals the multiplicity of $(b, a)$
in $\mathcal{B}^{o,c}_r$. -/
theorem bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt (r : ℤ) {a b : ℝ} (hba : b < a) :
    bhGamma f k r (a, b) = (cskmOpenClosedBarcodes f k r).count (b, a) := by
  obtain ⟨_, _, hg⟩ := IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)
  rw [cskmOpenClosedBarcodes_eq_gridOpenClosedBarcodes hg r]
  exact bhGamma_eq_count_gridOpenClosedBarcodes_of_gt (continuous_of_tame f k) hg r hba

/-- Under homological tameness, $\mathrm{supp}(\delta^f_r)$ is finite. -/
theorem finite_support_bhDelta (r : ℤ) : (Function.support (bhDelta f k r)).Finite := by
  classical
  refine ((cskmClosedBarcodes f k r).toFinset ∪
      (cskmOpenBarcodes f k (r - 1)).toFinset.image diagSwap).finite_toSet.subset ?_
  rintro ⟨a, b⟩ hp
  rw [Function.mem_support] at hp; rw [Finset.mem_coe, Finset.mem_union]
  by_cases hab : a ≤ b
  · rw [bhDelta_eq_count_cskmClosedBarcodes_of_le f k r hab, Multiset.count_ne_zero] at hp
    exact Or.inl (Multiset.mem_toFinset.mpr hp)
  · rw [bhDelta_eq_count_cskmOpenBarcodes_of_gt f k r (lt_of_not_ge hab),
      Multiset.count_ne_zero] at hp
    exact Or.inr (Finset.mem_image.mpr ⟨(b, a), Multiset.mem_toFinset.mpr hp,
      diagSwap_apply (b, a)⟩)

/-- Under homological tameness, $\mathrm{supp}(\gamma^f_r)$ is finite. -/
theorem finite_support_bhGamma (r : ℤ) : (Function.support (bhGamma f k r)).Finite := by
  classical
  refine ((cskmClosedOpenBarcodes f k r).toFinset ∪
      (cskmOpenClosedBarcodes f k r).toFinset.image diagSwap).finite_toSet.subset ?_
  rintro ⟨a, b⟩ hp
  rw [Function.mem_support] at hp; rw [Finset.mem_coe, Finset.mem_union]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt f k r hab, Multiset.count_ne_zero] at hp
    exact Or.inl (Multiset.mem_toFinset.mpr hp)
  · exact absurd (bhGamma_diag f k r a) hp
  · rw [bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt f k r hba, Multiset.count_ne_zero] at hp
    exact Or.inr (Finset.mem_image.mpr ⟨(b, a), Multiset.mem_toFinset.mpr hp,
      diagSwap_apply (b, a)⟩)

/-! ### 3. CSKM persistence diagrams and restriction of Burghelea–Haller multiplicities -/

/-- Closed CSKM persistence diagram $\mathrm{Dgm}^\wedge(H_r(\mathbb{X})) = \mathrm{Dgm}^c_r$. -/
def cskmDgmClosed (r : ℤ) (p : ℝ × ℝ) : ℕ := (cskmClosedBarcodes f k r).count p

/-- Unfolding identity for `cskmDgmClosed`. -/
theorem cskmDgmClosed_def (r : ℤ) (p : ℝ × ℝ) :
    cskmDgmClosed f k r p = (cskmClosedBarcodes f k r).count p := by rfl

/-- Closed-open CSKM persistence diagram
$\mathrm{Dgm}^{\backslash\backslash}(H_r(\mathbb{X})) = \mathrm{Dgm}^{c,o}_r$. -/
def cskmDgmClosedOpen (r : ℤ) (p : ℝ × ℝ) : ℕ := (cskmClosedOpenBarcodes f k r).count p

/-- Unfolding identity for `cskmDgmClosedOpen`. -/
theorem cskmDgmClosedOpen_def (r : ℤ) (p : ℝ × ℝ) :
    cskmDgmClosedOpen f k r p = (cskmClosedOpenBarcodes f k r).count p := by rfl

/-- Open CSKM persistence diagram $\mathrm{Dgm}^\vee(H_r(\mathbb{X})) = \mathrm{Dgm}^o_r$. -/
def cskmDgmOpen (r : ℤ) (p : ℝ × ℝ) : ℕ := (cskmOpenBarcodes f k r).count p

/-- Unfolding identity for `cskmDgmOpen`. -/
theorem cskmDgmOpen_def (r : ℤ) (p : ℝ × ℝ) :
    cskmDgmOpen f k r p = (cskmOpenBarcodes f k r).count p := by rfl

/-- Open-closed CSKM persistence diagram
$\mathrm{Dgm}^{//}(H_r(\mathbb{X})) = \mathrm{Dgm}^{o,c}_r$. -/
def cskmDgmOpenClosed (r : ℤ) (p : ℝ × ℝ) : ℕ := (cskmOpenClosedBarcodes f k r).count p

/-- Unfolding identity for `cskmDgmOpenClosed`. -/
theorem cskmDgmOpenClosed_def (r : ℤ) (p : ℝ × ℝ) :
    cskmDgmOpenClosed f k r p = (cskmOpenClosedBarcodes f k r).count p := by rfl

/-- The support of `cskmDgmClosed` is finite. -/
theorem finite_support_cskmDgmClosed (r : ℤ) :
    (Function.support (cskmDgmClosed f k r)).Finite :=
  finite_support_multiset_count (cskmClosedBarcodes f k r)

/-- The support of `cskmDgmClosedOpen` is finite. -/
theorem finite_support_cskmDgmClosedOpen (r : ℤ) :
    (Function.support (cskmDgmClosedOpen f k r)).Finite :=
  finite_support_multiset_count (cskmClosedOpenBarcodes f k r)

/-- The support of `cskmDgmOpen` is finite. -/
theorem finite_support_cskmDgmOpen (r : ℤ) :
    (Function.support (cskmDgmOpen f k r)).Finite :=
  finite_support_multiset_count (cskmOpenBarcodes f k r)

/-- The support of `cskmDgmOpenClosed` is finite. -/
theorem finite_support_cskmDgmOpenClosed (r : ℤ) :
    (Function.support (cskmDgmOpenClosed f k r)).Finite :=
  finite_support_multiset_count (cskmOpenClosedBarcodes f k r)

/-- Strictly below the diagonal ($p.2 < p.1$), `cskmDgmClosed` vanishes. -/
theorem cskmDgmClosed_eq_zero_of_lt (r : ℤ) {p : ℝ × ℝ} (hp : p.2 < p.1) :
    cskmDgmClosed f k r p = 0 := by
  rw [cskmDgmClosed_def, Multiset.count_eq_zero]
  exact fun hm ↦ not_lt_of_ge (fst_le_snd_of_mem_cskmClosedBarcodes hm) hp

/-- Outside $\mathbb{R}^2_+$ ($\neg (p.1 < p.2)$), `cskmDgmClosedOpen` vanishes. -/
theorem cskmDgmClosedOpen_eq_zero_of_not_lt (r : ℤ) {p : ℝ × ℝ} (hp : ¬ p.1 < p.2) :
    cskmDgmClosedOpen f k r p = 0 := by
  rw [cskmDgmClosedOpen_def, Multiset.count_eq_zero]
  exact fun hm ↦ hp (fst_lt_snd_of_mem_cskmClosedOpenBarcodes hm)

/-- Outside $\mathbb{R}^2_+$ ($\neg (p.1 < p.2)$), `cskmDgmOpen` vanishes. -/
theorem cskmDgmOpen_eq_zero_of_not_lt (r : ℤ) {p : ℝ × ℝ} (hp : ¬ p.1 < p.2) :
    cskmDgmOpen f k r p = 0 := by
  rw [cskmDgmOpen_def, Multiset.count_eq_zero]
  exact fun hm ↦ hp (fst_lt_snd_of_mem_cskmOpenBarcodes hm)

/-- Outside $\mathbb{R}^2_+$ ($\neg (p.1 < p.2)$), `cskmDgmOpenClosed` vanishes. -/
theorem cskmDgmOpenClosed_eq_zero_of_not_lt (r : ℤ) {p : ℝ × ℝ} (hp : ¬ p.1 < p.2) :
    cskmDgmOpenClosed f k r p = 0 := by
  rw [cskmDgmOpenClosed_def, Multiset.count_eq_zero]
  exact fun hm ↦ hp (fst_lt_snd_of_mem_cskmOpenClosedBarcodes hm)

@[simp] theorem cskmDgmClosed_of_lt_zero {r : ℤ} (hr : r < 0) (p : ℝ × ℝ) :
    cskmDgmClosed f k r p = 0 := by
  rw [cskmDgmClosed_def, cskmClosedBarcodes_of_lt_zero f k hr, Multiset.count_zero]

@[simp] theorem cskmDgmClosedOpen_of_lt_zero {r : ℤ} (hr : r < 0) (p : ℝ × ℝ) :
    cskmDgmClosedOpen f k r p = 0 := by
  rw [cskmDgmClosedOpen_def, cskmClosedOpenBarcodes_of_lt_zero f k hr, Multiset.count_zero]

@[simp] theorem cskmDgmOpen_of_lt_zero {r : ℤ} (hr : r < 0) (p : ℝ × ℝ) :
    cskmDgmOpen f k r p = 0 := by
  rw [cskmDgmOpen_def, cskmOpenBarcodes_of_lt_zero f k hr, Multiset.count_zero]

@[simp] theorem cskmDgmOpenClosed_of_lt_zero {r : ℤ} (hr : r < 0) (p : ℝ × ℝ) :
    cskmDgmOpenClosed f k r p = 0 := by
  rw [cskmDgmOpenClosed_def, cskmOpenClosedBarcodes_of_lt_zero f k hr, Multiset.count_zero]

/-- Above and on the diagonal ($p.1 \le p.2$), $\mathrm{Dgm}^\wedge(H_r(\mathbb{X}))$ equals
$\delta^f_r(p)$. -/
theorem cskmDgmClosed_eq_bhDelta_of_le (r : ℤ) {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    cskmDgmClosed f k r p = bhDelta f k r p := by
  rcases p with ⟨a, b⟩; rw [cskmDgmClosed_def, bhDelta_eq_count_cskmClosedBarcodes_of_le f k r hp]

/-- Pointwise form of the closed persistence diagram comparison on $\mathbb{R}^2_+$. -/
theorem cskmDgmClosed_apply_of_mem_upperHalfPlane (r : ℤ) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    cskmDgmClosed f k r p = bhDelta f k r p :=
  cskmDgmClosed_eq_bhDelta_of_le f k r (mem_upperHalfPlane_iff.mp hp).le

/-- On $\mathbb{R}^2_+$, $\mathrm{Dgm}^\wedge(H_r(\mathbb{X}))$ agrees with $\delta^f_r$. -/
theorem eqOn_cskmDgmClosed_bhDelta (r : ℤ) :
    Set.EqOn (cskmDgmClosed f k r) (bhDelta f k r) upperHalfPlane :=
  fun _ hp ↦ cskmDgmClosed_apply_of_mem_upperHalfPlane f k r hp

/-- Pointwise form of the degree-$r$ open persistence diagram comparison on $\mathbb{R}^2_+$. -/
theorem cskmDgmOpen_apply_of_mem_upperHalfPlane (r : ℤ) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    cskmDgmOpen f k r p = bhDelta f k (r + 1) (diagSwap p) := by
  rcases p with ⟨a, b⟩
  rw [cskmDgmOpen_def, diagSwap_apply,
    bhDelta_eq_count_cskmOpenBarcodes_of_gt f k (r + 1) (mem_upperHalfPlane_iff.mp hp),
    add_sub_cancel_right]

/-- On $\mathbb{R}^2_+$, $\mathrm{Dgm}^\vee(H_r(\mathbb{X}))$ agrees with
$\delta^f_{r + 1} \circ T$. -/
theorem eqOn_cskmDgmOpen_bhDelta_comp_diagSwap (r : ℤ) :
    Set.EqOn (cskmDgmOpen f k r) (bhDelta f k (r + 1) ∘ diagSwap) upperHalfPlane :=
  fun _ hp ↦ cskmDgmOpen_apply_of_mem_upperHalfPlane f k r hp

/-- Pointwise degree-shifted form of the open persistence diagram comparison on $\mathbb{R}^2_+$. -/
theorem cskmDgmOpen_sub_one_apply_of_mem_upperHalfPlane (r : ℤ) {p : ℝ × ℝ}
    (hp : p ∈ upperHalfPlane) : cskmDgmOpen f k (r - 1) p = bhDelta f k r (diagSwap p) := by
  rcases p with ⟨a, b⟩
  rw [cskmDgmOpen_def, diagSwap_apply,
    bhDelta_eq_count_cskmOpenBarcodes_of_gt f k r (mem_upperHalfPlane_iff.mp hp)]

/-- On $\mathbb{R}^2_+$, $\mathrm{Dgm}^\vee(H_{r - 1}(\mathbb{X}))$ agrees with
$\delta^f_r \circ T$. -/
theorem eqOn_cskmDgmOpen_sub_one_bhDelta_comp_diagSwap (r : ℤ) :
    Set.EqOn (cskmDgmOpen f k (r - 1)) (bhDelta f k r ∘ diagSwap) upperHalfPlane :=
  fun _ hp ↦ cskmDgmOpen_sub_one_apply_of_mem_upperHalfPlane f k r hp

/-- Pointwise form of the closed-open persistence diagram comparison on $\mathbb{R}^2_+$. -/
theorem cskmDgmClosedOpen_apply_of_mem_upperHalfPlane (r : ℤ) {p : ℝ × ℝ}
    (hp : p ∈ upperHalfPlane) : cskmDgmClosedOpen f k r p = bhGamma f k r p := by
  rcases p with ⟨a, b⟩
  rw [cskmDgmClosedOpen_def,
    bhGamma_eq_count_cskmClosedOpenBarcodes_of_lt f k r (mem_upperHalfPlane_iff.mp hp)]

/-- On $\mathbb{R}^2_+$, $\mathrm{Dgm}^{\backslash\backslash}(H_r(\mathbb{X}))$ agrees with
$\gamma^f_r$. -/
theorem eqOn_cskmDgmClosedOpen_bhGamma (r : ℤ) :
    Set.EqOn (cskmDgmClosedOpen f k r) (bhGamma f k r) upperHalfPlane :=
  fun _ hp ↦ cskmDgmClosedOpen_apply_of_mem_upperHalfPlane f k r hp

/-- Pointwise form of the open-closed persistence diagram comparison on $\mathbb{R}^2_+$. -/
theorem cskmDgmOpenClosed_apply_of_mem_upperHalfPlane (r : ℤ) {p : ℝ × ℝ}
    (hp : p ∈ upperHalfPlane) : cskmDgmOpenClosed f k r p = bhGamma f k r (diagSwap p) := by
  rcases p with ⟨a, b⟩
  rw [cskmDgmOpenClosed_def, diagSwap_apply,
    bhGamma_eq_count_cskmOpenClosedBarcodes_of_gt f k r (mem_upperHalfPlane_iff.mp hp)]

/-- On $\mathbb{R}^2_+$, $\mathrm{Dgm}^{//}(H_r(\mathbb{X}))$ agrees with $\gamma^f_r \circ T$. -/
theorem eqOn_cskmDgmOpenClosed_bhGamma_comp_diagSwap (r : ℤ) :
    Set.EqOn (cskmDgmOpenClosed f k r) (bhGamma f k r ∘ diagSwap) upperHalfPlane :=
  fun _ hp ↦ cskmDgmOpenClosed_apply_of_mem_upperHalfPlane f k r hp

/-! ### 4. CSKM box measures, interval-inclusion characterizations, and box-quotient identities -/

/-- Closed CSKM box measure $\mu^\wedge_{H_r}([a, b] \times [c, d]) = \mu^c_r$. -/
def cskmMuClosed (r : ℤ) (a b c d : ℝ) : ℕ :=
  ((cskmClosedBarcodes f k r).filter (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 < d)).card

/-- Unfolding identity for `cskmMuClosed`. -/
theorem cskmMuClosed_def (r : ℤ) (a b c d : ℝ) : cskmMuClosed f k r a b c d =
    ((cskmClosedBarcodes f k r).filter (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 < d)).card := by
  rfl

/-- Closed-open CSKM box measure $\mu^{\backslash\backslash}_{H_r}([a, b] \times [c, d])$. -/
def cskmMuClosedOpen (r : ℤ) (a b c d : ℝ) : ℕ :=
  ((cskmClosedOpenBarcodes f k r).filter (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d)).card

/-- Unfolding identity for `cskmMuClosedOpen`. -/
theorem cskmMuClosedOpen_def (r : ℤ) (a b c d : ℝ) : cskmMuClosedOpen f k r a b c d =
    ((cskmClosedOpenBarcodes f k r).filter
      (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d)).card := by rfl

/-- Open CSKM box measure $\mu^\vee_{H_r}([a, b] \times [c, d]) = \mu^o_r$. -/
def cskmMuOpen (r : ℤ) (a b c d : ℝ) : ℕ :=
  ((cskmOpenBarcodes f k r).filter (fun p ↦ a ≤ p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 ≤ d)).card

/-- Unfolding identity for `cskmMuOpen`. -/
theorem cskmMuOpen_def (r : ℤ) (a b c d : ℝ) : cskmMuOpen f k r a b c d =
    ((cskmOpenBarcodes f k r).filter (fun p ↦ a ≤ p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 ≤ d)).card := by
  rfl

/-- Open-closed CSKM box measure $\mu^{//}_{H_r}([a, b] \times [c, d]) = \mu^{o,c}_r$. -/
def cskmMuOpenClosed (r : ℤ) (a b c d : ℝ) : ℕ :=
  ((cskmOpenClosedBarcodes f k r).filter (fun p ↦ a ≤ p.1 ∧ p.1 < b ∧ c ≤ p.2 ∧ p.2 < d)).card

/-- Unfolding identity for `cskmMuOpenClosed`. -/
theorem cskmMuOpenClosed_def (r : ℤ) (a b c d : ℝ) : cskmMuOpenClosed f k r a b c d =
    ((cskmOpenClosedBarcodes f k r).filter
      (fun p ↦ a ≤ p.1 ∧ p.1 < b ∧ c ≤ p.2 ∧ p.2 < d)).card := by rfl

@[simp] theorem cskmMuClosed_of_lt_zero {r : ℤ} (hr : r < 0) (a b c d : ℝ) :
    cskmMuClosed f k r a b c d = 0 := by
  rw [cskmMuClosed_def, cskmClosedBarcodes_of_lt_zero f k hr]; simp

@[simp] theorem cskmMuClosedOpen_of_lt_zero {r : ℤ} (hr : r < 0) (a b c d : ℝ) :
    cskmMuClosedOpen f k r a b c d = 0 := by
  rw [cskmMuClosedOpen_def, cskmClosedOpenBarcodes_of_lt_zero f k hr]; simp

@[simp] theorem cskmMuOpen_of_lt_zero {r : ℤ} (hr : r < 0) (a b c d : ℝ) :
    cskmMuOpen f k r a b c d = 0 := by
  rw [cskmMuOpen_def, cskmOpenBarcodes_of_lt_zero f k hr]; simp

@[simp] theorem cskmMuOpenClosed_of_lt_zero {r : ℤ} (hr : r < 0) (a b c d : ℝ) :
    cskmMuOpenClosed f k r a b c d = 0 := by
  rw [cskmMuOpenClosed_def, cskmOpenClosedBarcodes_of_lt_zero f k hr]; simp

/-- Whenever $b \le c$, `cskmMuClosed f k r a b c d` counts closed $r$-barcodes satisfying
$[b, c] \subseteq [p.1, p.2] \subseteq (a, d)$. -/
theorem cskmMuClosed_eq_card_Icc_subset_Ioo (r : ℤ) (a : ℝ) {b c : ℝ} (hbc : b ≤ c) (d : ℝ) :
    cskmMuClosed f k r a b c d = (@Multiset.filter (ℝ × ℝ)
      (fun p ↦ Set.Icc b c ⊆ Set.Icc p.1 p.2 ∧ Set.Icc p.1 p.2 ⊆ Set.Ioo a d)
      (Classical.decPred _) (cskmClosedBarcodes f k r)).card := by
  rw [cskmMuClosed_def]
  refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ (Classical.decPred _) _
    fun p hp ↦ ?_)
  have hp_le := fst_le_snd_of_mem_cskmClosedBarcodes hp
  exact ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨fun x hx ↦ ⟨hb.trans hx.1, hx.2.trans hc⟩,
      fun x hx ↦ ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hd⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(h2 ⟨le_rfl, hp_le⟩).1, (h1 ⟨le_rfl, hbc⟩).1, (h1 ⟨hbc, le_rfl⟩).2,
      (h2 ⟨hp_le, le_rfl⟩).2⟩⟩

/-- Whenever $b \le c$, `cskmMuClosedOpen f k r a b c d` counts closed-open $r$-barcodes satisfying
$[b, c] \subseteq [p.1, p.2) \subseteq (a, d)$. -/
theorem cskmMuClosedOpen_eq_card_Icc_subset_Ioo (r : ℤ) (a : ℝ) {b c : ℝ} (hbc : b ≤ c) (d : ℝ) :
    cskmMuClosedOpen f k r a b c d = (@Multiset.filter (ℝ × ℝ)
      (fun p ↦ Set.Icc b c ⊆ Set.Ico p.1 p.2 ∧ Set.Ico p.1 p.2 ⊆ Set.Ioo a d)
      (Classical.decPred _) (cskmClosedOpenBarcodes f k r)).card := by
  rw [cskmMuClosedOpen_def]
  refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ (Classical.decPred _) _
    fun p hp ↦ ?_)
  have hp_lt := fst_lt_snd_of_mem_cskmClosedOpenBarcodes hp
  refine ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨fun x hx ↦ ⟨hb.trans hx.1, lt_of_le_of_lt hx.2 hc⟩,
    fun x hx ↦ ⟨lt_of_lt_of_le ha hx.1, lt_of_lt_of_le hx.2 hd⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hd : p.2 ≤ d := le_of_not_gt fun hdp ↦ by
    have hlt : max p.1 d < p.2 := max_lt hp_lt hdp
    have hm : (max p.1 d + p.2) / 2 < d := (h2 ⟨by linarith [le_max_left p.1 d], by linarith⟩).2
    linarith [le_max_right p.1 d]
  exact ⟨(h2 ⟨le_rfl, hp_lt⟩).1, (h1 ⟨le_rfl, hbc⟩).1, (h1 ⟨hbc, le_rfl⟩).2, hd⟩

/-- Whenever $b \le c$, `cskmMuOpen f k r a b c d` counts open $r$-barcodes satisfying
$[b, c] \subseteq (p.1, p.2) \subseteq (a, d)$. -/
theorem cskmMuOpen_eq_card_Icc_subset_Ioo (r : ℤ) (a : ℝ) {b c : ℝ} (hbc : b ≤ c) (d : ℝ) :
    cskmMuOpen f k r a b c d = (@Multiset.filter (ℝ × ℝ)
      (fun p ↦ Set.Icc b c ⊆ Set.Ioo p.1 p.2 ∧ Set.Ioo p.1 p.2 ⊆ Set.Ioo a d)
      (Classical.decPred _) (cskmOpenBarcodes f k r)).card := by
  rw [cskmMuOpen_def]
  refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ (Classical.decPred _) _
    fun p hp ↦ ?_)
  have hp_lt := fst_lt_snd_of_mem_cskmOpenBarcodes hp
  refine ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨fun x hx ↦ ⟨lt_of_lt_of_le hb hx.1, lt_of_le_of_lt hx.2 hc⟩,
    fun x hx ↦ ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hd⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hsub : Set.Ioo p.1 p.2 ⊆ Set.Ioi a ∩ Set.Iio d := h2
  rw [Set.subset_inter_iff, Ioo_subset_Ioi_iff_of_lt hp_lt, Ioo_subset_Iio_iff_of_lt hp_lt] at hsub
  exact ⟨hsub.1, (h1 ⟨le_rfl, hbc⟩).1, (h1 ⟨hbc, le_rfl⟩).2, hsub.2⟩

/-- Whenever $b \le c$, `cskmMuOpenClosed f k r a b c d` counts open-closed $r$-barcodes satisfying
$[b, c] \subseteq (p.1, p.2] \subseteq (a, d)$. -/
theorem cskmMuOpenClosed_eq_card_Icc_subset_Ioo (r : ℤ) (a : ℝ) {b c : ℝ} (hbc : b ≤ c) (d : ℝ) :
    cskmMuOpenClosed f k r a b c d = (@Multiset.filter (ℝ × ℝ)
      (fun p ↦ Set.Icc b c ⊆ Set.Ioc p.1 p.2 ∧ Set.Ioc p.1 p.2 ⊆ Set.Ioo a d)
      (Classical.decPred _) (cskmOpenClosedBarcodes f k r)).card := by
  rw [cskmMuOpenClosed_def]
  refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ (Classical.decPred _) _
    fun p hp ↦ ?_)
  have hp_lt := fst_lt_snd_of_mem_cskmOpenClosedBarcodes hp
  refine ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨fun x hx ↦ ⟨lt_of_lt_of_le hb hx.1, hx.2.trans hc⟩,
    fun x hx ↦ ⟨lt_of_le_of_lt ha hx.1, lt_of_le_of_lt hx.2 hd⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have ha : a ≤ p.1 := le_of_not_gt fun hap ↦ by
    have hlt : p.1 < min a p.2 := lt_min hap hp_lt
    have hm : a < (p.1 + min a p.2) / 2 := (h2 ⟨by linarith, by linarith [min_le_right a p.2]⟩).1
    linarith [min_le_left a p.2]
  exact ⟨ha, (h1 ⟨le_rfl, hbc⟩).1, (h1 ⟨hbc, le_rfl⟩).2, (h2 ⟨hp_lt, le_rfl⟩).2⟩

/-- Literal endpoint variant $a < l(I) \le b,\; c \le r(I) < d$ of the closed-open barcode count. -/
def cskmMuClosedOpenPrinted (r : ℤ) (a b c d : ℝ) : ℕ :=
  ((cskmClosedOpenBarcodes f k r).filter (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 < d)).card

/-- Unfolding identity for `cskmMuClosedOpenPrinted`. -/
theorem cskmMuClosedOpenPrinted_def (r : ℤ) (a b c d : ℝ) :
    cskmMuClosedOpenPrinted f k r a b c d = ((cskmClosedOpenBarcodes f k r).filter
      (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 < d)).card := by rfl

/-- Regular-endpoint agreement of `cskmMuClosedOpenPrinted` with `cskmMuClosedOpen`. -/
theorem cskmMuClosedOpenPrinted_eq_cskmMuClosedOpen (r : ℤ) (a b c d : ℝ)
    (hreg : ∀ p ∈ cskmClosedOpenBarcodes f k r, p.2 ≠ c ∧ p.2 ≠ d) :
    cskmMuClosedOpenPrinted f k r a b c d = cskmMuClosedOpen f k r a b c d := by
  rw [cskmMuClosedOpenPrinted_def, cskmMuClosedOpen_def]
  refine congrArg Multiset.card (Multiset.filter_congr fun p hp ↦ ?_)
  obtain ⟨hne_c, hne_d⟩ := hreg p hp
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, lt_of_le_of_ne h3 hne_c.symm, h4.le⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3.le, lt_of_le_of_ne h4 hne_d⟩⟩

/-- Literal endpoint variant $a < l(I) < b,\; c < r(I) < d$ of the open barcode count. -/
def cskmMuOpenPrinted (r : ℤ) (a b c d : ℝ) : ℕ :=
  ((cskmOpenBarcodes f k r).filter (fun p ↦ a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d)).card

/-- Unfolding identity for `cskmMuOpenPrinted`. -/
theorem cskmMuOpenPrinted_def (r : ℤ) (a b c d : ℝ) : cskmMuOpenPrinted f k r a b c d =
    ((cskmOpenBarcodes f k r).filter (fun p ↦ a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d)).card := by
  rfl

/-- Regular-endpoint agreement of `cskmMuOpenPrinted` with `cskmMuOpen`. -/
theorem cskmMuOpenPrinted_eq_cskmMuOpen (r : ℤ) (a b c d : ℝ)
    (hreg : ∀ p ∈ cskmOpenBarcodes f k r, p.1 ≠ a ∧ p.2 ≠ d) :
    cskmMuOpenPrinted f k r a b c d = cskmMuOpen f k r a b c d := by
  rw [cskmMuOpenPrinted_def, cskmMuOpen_def]
  refine congrArg Multiset.card (Multiset.filter_congr fun p hp ↦ ?_)
  obtain ⟨hne_a, hne_d⟩ := hreg p hp
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2, h3, h4.le⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨lt_of_le_of_ne h1 hne_a.symm, h2, h3, lt_of_le_of_ne h4 hne_d⟩⟩

/-- Literal endpoint variant $a < l(I) \le b,\; c \le r(I) < d$ of the open-closed barcode count. -/
def cskmMuOpenClosedPrinted (r : ℤ) (a b c d : ℝ) : ℕ :=
  ((cskmOpenClosedBarcodes f k r).filter (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 < d)).card

/-- Unfolding identity for `cskmMuOpenClosedPrinted`. -/
theorem cskmMuOpenClosedPrinted_def (r : ℤ) (a b c d : ℝ) :
    cskmMuOpenClosedPrinted f k r a b c d = ((cskmOpenClosedBarcodes f k r).filter
      (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 < d)).card := by rfl

/-- Regular-endpoint agreement of `cskmMuOpenClosedPrinted` with `cskmMuOpenClosed`. -/
theorem cskmMuOpenClosedPrinted_eq_cskmMuOpenClosed (r : ℤ) (a b c d : ℝ)
    (hreg : ∀ p ∈ cskmOpenClosedBarcodes f k r, p.1 ≠ a ∧ p.1 ≠ b) :
    cskmMuOpenClosedPrinted f k r a b c d = cskmMuOpenClosed f k r a b c d := by
  rw [cskmMuOpenClosedPrinted_def, cskmMuOpenClosed_def]
  refine congrArg Multiset.card (Multiset.filter_congr fun p hp ↦ ?_)
  obtain ⟨hne_a, hne_b⟩ := hreg p hp
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, lt_of_le_of_ne h2 hne_b, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨lt_of_le_of_ne h1 hne_a.symm, h2.le, h3, h4⟩⟩

/-- For $a \le b \le c \le d$, $\mu^\wedge_{H_r}([a, b] \times [c, d])$ equals
$\dim_k \mathbb{F}_r((a, b] \times [c, d))$. -/
theorem cskmMuClosed_eq_finrank_bhFBoxQuot (r : ℤ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) :
    cskmMuClosed f k r a b c d = Module.finrank k (bhFBoxQuot f k r a b c d) := by
  have hcast := cast_finrank_bhFBoxQuot f k r (a := a) (b := b) (c := c) (d := d) hab hcd
  rw [bhFDim_eq_cskmClosedBarcodes_of_le f k r hbc,
    bhFDim_eq_cskmClosedBarcodes_of_le f k r (hab.trans (hbc.trans hcd)),
    bhFDim_eq_cskmClosedBarcodes_of_le f k r (hab.trans hbc),
    bhFDim_eq_cskmClosedBarcodes_of_le f k r (hbc.trans hcd)] at hcast
  have hbox := multiset_closed_rect_card (cskmClosedBarcodes f k r) hab hcd
  rw [cskmMuClosed_def]; omega

/-- For $a \le b \le c \le d$, $\mu^{\backslash\backslash}_{H_r}([a, b] \times [c, d])$ equals
$\dim_k \mathbb{T}_r((a, b] \times (c, d])$. -/
theorem cskmMuClosedOpen_eq_finrank_bhTUpperBoxQuot (r : ℤ) {a b c d : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) :
    cskmMuClosedOpen f k r a b c d = Module.finrank k (bhTUpperBoxQuot f k r hab hbc hcd) := by
  have hac : a ≤ c := hab.trans hbc
  have hcast := cast_finrank_bhTUpperBoxQuot f k r hab hbc hcd
  rw [bhTDim_eq_cskmClosedOpenBarcodes_of_le f k r (hbc.trans hcd),
    bhTDim_eq_cskmClosedOpenBarcodes_of_le f k r hac,
    bhTDim_eq_cskmClosedOpenBarcodes_of_le f k r (hac.trans hcd),
    bhTDim_eq_cskmClosedOpenBarcodes_of_le f k r hbc] at hcast
  have hbox := multiset_alternating_card (cskmClosedOpenBarcodes f k r)
    (fun p ↦ p.1 ≤ b ∧ b < p.2 ∧ p.2 ≤ d) (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ c)
    (fun p ↦ p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ d) (fun p ↦ p.1 ≤ b ∧ b < p.2 ∧ p.2 ≤ c)
    (fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d) fun p _ ↦ by
      have h1 : ∀ {u : ℝ} (hu : u ≤ c), (if p.1 ≤ u ∧ u < p.2 ∧ p.2 ≤ d then (1 : ℤ) else 0) -
          (if p.1 ≤ u ∧ u < p.2 ∧ p.2 ≤ c then 1 else 0) =
          (if p.1 ≤ u then 1 else 0) * (if c < p.2 ∧ p.2 ≤ d then 1 else 0) := fun {u} hu ↦ by
        rw [← ite_and_mul]; by_cases hpu : p.1 ≤ u <;> [skip; simp [hpu]]
        by_cases hup : u < p.2 <;> [simp [hpu, hup, ite_sub_ite_le hcd];
          simp [hpu, hup, show ¬ c < p.2 from fun hc ↦ hup (lt_of_le_of_lt hu hc)]]
      calc _ = ((if p.1 ≤ b ∧ b < p.2 ∧ p.2 ≤ d then (1 : ℤ) else 0) -
            (if p.1 ≤ b ∧ b < p.2 ∧ p.2 ≤ c then 1 else 0)) -
          ((if p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ d then 1 else 0) -
            (if p.1 ≤ a ∧ a < p.2 ∧ p.2 ≤ c then 1 else 0)) := by ring
        _ = _ := by
          rw [h1 hbc, h1 hac, ← sub_mul, ite_sub_ite_le hab, ← ite_and_mul]; simp only [and_assoc]
  rw [cskmMuClosedOpen_def]; omega

/-- For $a \le b \le c \le d$, $\mu^{//}_{H_r}([a, b] \times [c, d])$ equals
$\dim_k \mathbb{T}_r([c, d) \times [a, b))$. -/
theorem cskmMuOpenClosed_eq_finrank_bhTLowerBoxQuot (r : ℤ) {a b c d : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) :
    cskmMuOpenClosed f k r a b c d = Module.finrank k (bhTLowerBoxQuot f k r hab hbc hcd) := by
  have hac : a ≤ c := hab.trans hbc
  have hbd : b ≤ d := hbc.trans hcd
  have hcast := cast_finrank_bhTLowerBoxQuot f k r hab hbc hcd
  rw [bhTDim_eq_cskmOpenClosedBarcodes_of_ge f k r hac,
    bhTDim_eq_cskmOpenClosedBarcodes_of_ge f k r hbd,
    bhTDim_eq_cskmOpenClosedBarcodes_of_ge f k r hbc,
    bhTDim_eq_cskmOpenClosedBarcodes_of_ge f k r (hac.trans hcd)] at hcast
  have hbox := multiset_alternating_card (cskmOpenClosedBarcodes f k r)
    (fun p ↦ a ≤ p.1 ∧ p.1 < c ∧ c ≤ p.2) (fun p ↦ b ≤ p.1 ∧ p.1 < d ∧ d ≤ p.2)
    (fun p ↦ b ≤ p.1 ∧ p.1 < c ∧ c ≤ p.2) (fun p ↦ a ≤ p.1 ∧ p.1 < d ∧ d ≤ p.2)
    (fun p ↦ a ≤ p.1 ∧ p.1 < b ∧ c ≤ p.2 ∧ p.2 < d) fun p _ ↦ by
      have h1 : ∀ {u : ℝ} (hu : b ≤ u), (if a ≤ p.1 ∧ p.1 < u ∧ u ≤ p.2 then (1 : ℤ) else 0) -
          (if b ≤ p.1 ∧ p.1 < u ∧ u ≤ p.2 then 1 else 0) =
          (if a ≤ p.1 ∧ p.1 < b then 1 else 0) * (if u ≤ p.2 then 1 else 0) := fun {u} hu ↦ by
        rw [← ite_and_mul]; by_cases hup : u ≤ p.2 <;> [skip; simp [hup]]
        by_cases hpu : p.1 < u <;> [simp [hup, hpu, ite_sub_ite_ge hab];
          simp [hup, hpu, show ¬ p.1 < b from fun hb ↦ hpu (lt_of_lt_of_le hb hu)]]
      calc _ = ((if a ≤ p.1 ∧ p.1 < c ∧ c ≤ p.2 then (1 : ℤ) else 0) -
            (if b ≤ p.1 ∧ p.1 < c ∧ c ≤ p.2 then 1 else 0)) -
          ((if a ≤ p.1 ∧ p.1 < d ∧ d ≤ p.2 then 1 else 0) -
            (if b ≤ p.1 ∧ p.1 < d ∧ d ≤ p.2 then 1 else 0)) := by ring
        _ = _ := by
          rw [h1 hbc, h1 hbd, ← mul_sub, ite_sub_ite_ge hcd, ← ite_and_mul]; simp only [and_assoc]
  rw [cskmMuOpenClosed_def]; omega

/-- Degree-shifted open box-measure identity: for $a \le b \le c \le d$,
$\mu^\vee_{H_{r - 1}}([a, b] \times [c, d])$ equals $\dim_k \mathbb{F}_r((c, d] \times [a, b))$. -/
theorem cskmMuOpen_sub_one_eq_finrank_bhFBoxQuot (r : ℤ) {a b c d : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) :
    cskmMuOpen f k (r - 1) a b c d = Module.finrank k (bhFBoxQuot f k r c d a b) := by
  have hcast := cast_finrank_bhFBoxQuot f k r (a := c) (b := d) (c := a) (d := b) hcd hab
  rw [bhFDim_eq_cskmBarcodes f k r d a, bhFDim_eq_cskmBarcodes f k r c b,
    bhFDim_eq_cskmBarcodes f k r c a, bhFDim_eq_cskmBarcodes f k r d b] at hcast
  push_cast at hcast
  have hC := multiset_closed_rect_card (cskmClosedBarcodes f k r) hcd hab
  have hC0 : ((cskmClosedBarcodes f k r).filter
      (fun p ↦ c < p.1 ∧ p.1 ≤ d ∧ a ≤ p.2 ∧ p.2 < b)).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun p hp ⟨hc1, _, _, hb2⟩ ↦ by linarith [fst_le_snd_of_mem_cskmClosedBarcodes hp]
  rw [hC0, Nat.cast_zero] at hC
  have hO := multiset_alternating_card (cskmOpenBarcodes f k (r - 1))
    (fun p ↦ a ≤ p.1 ∧ p.2 ≤ d) (fun p ↦ b ≤ p.1 ∧ p.2 ≤ c)
    (fun p ↦ a ≤ p.1 ∧ p.2 ≤ c) (fun p ↦ b ≤ p.1 ∧ p.2 ≤ d)
    (fun p ↦ a ≤ p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 ≤ d) fun p _ ↦ by
      rw [ite_and_mul (a ≤ p.1), ite_and_mul (b ≤ p.1), ite_and_mul (a ≤ p.1),
        ite_and_mul (b ≤ p.1)]
      calc _ = ((if a ≤ p.1 then (1 : ℤ) else 0) - (if b ≤ p.1 then 1 else 0)) *
          ((if p.2 ≤ d then 1 else 0) - (if p.2 ≤ c then 1 else 0)) := by ring
        _ = _ := by
          rw [ite_sub_ite_ge hab, ite_sub_ite_le hcd, ← ite_and_mul]; simp only [and_assoc]
  rw [cskmMuOpen_def]; omega

/-- For $a \le b \le c \le d$, $\mu^\vee_{H_r}([a, b] \times [c, d])$ equals
$\dim_k \mathbb{F}_{r + 1}((c, d] \times [a, b))$. -/
theorem cskmMuOpen_eq_finrank_bhFBoxQuot (r : ℤ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) :
    cskmMuOpen f k r a b c d = Module.finrank k (bhFBoxQuot f k (r + 1) c d a b) := by
  have h := cskmMuOpen_sub_one_eq_finrank_bhFBoxQuot f k (r + 1) hab hbc hcd
  rwa [add_sub_cancel_right] at h

/-! ### 5. Extended `EReal` box measures ($-\infty \le a < b < c < d \le +\infty$) -/

/-- Open real interval $\{x \in \mathbb{R} \mid a < x < d\}$ cut out by extended bounds
$a, d \in \overline{\mathbb{R}}$. -/
def erealOpenInterval (a d : EReal) : Set ℝ :=
  {x : ℝ | a < (x : EReal) ∧ (x : EReal) < d}

/-- Membership characterization for `erealOpenInterval`. -/
@[simp] theorem mem_erealOpenInterval_iff {a d : EReal} {x : ℝ} :
    x ∈ erealOpenInterval a d ↔ a < (x : EReal) ∧ (x : EReal) < d := Iff.rfl

/-- For finite real bounds, `erealOpenInterval` coincides with `Set.Ioo`. -/
@[simp] theorem erealOpenInterval_coe (a d : ℝ) :
    erealOpenInterval (a : EReal) (d : EReal) = Set.Ioo a d := by
  ext x; simp

/-- Extended closed CSKM box measure $\mu^\wedge_{H_r}([a, b] \times [c, d])$ on
$a, b, c, d \in \overline{\mathbb{R}}$. -/
def cskmMuClosedEReal (r : ℤ) (a b c d : EReal) : ℕ :=
  ((cskmClosedBarcodes f k r).filter (fun p ↦
    a < (p.1 : EReal) ∧ (p.1 : EReal) ≤ b ∧ c ≤ (p.2 : EReal) ∧ (p.2 : EReal) < d)).card

/-- Unfolding identity for `cskmMuClosedEReal`. -/
theorem cskmMuClosedEReal_def (r : ℤ) (a b c d : EReal) :
    cskmMuClosedEReal f k r a b c d = ((cskmClosedBarcodes f k r).filter (fun p ↦
      a < (p.1 : EReal) ∧ (p.1 : EReal) ≤ b ∧ c ≤ (p.2 : EReal) ∧ (p.2 : EReal) < d)).card := by
  rfl

/-- Extended closed-open CSKM box measure
$\mu^{\backslash\backslash}_{H_r}([a, b] \times [c, d])$ on
$a, b, c, d \in \overline{\mathbb{R}}$. -/
def cskmMuClosedOpenEReal (r : ℤ) (a b c d : EReal) : ℕ :=
  ((cskmClosedOpenBarcodes f k r).filter (fun p ↦
    a < (p.1 : EReal) ∧ (p.1 : EReal) ≤ b ∧ c < (p.2 : EReal) ∧ (p.2 : EReal) ≤ d)).card

/-- Unfolding identity for `cskmMuClosedOpenEReal`. -/
theorem cskmMuClosedOpenEReal_def (r : ℤ) (a b c d : EReal) :
    cskmMuClosedOpenEReal f k r a b c d = ((cskmClosedOpenBarcodes f k r).filter (fun p ↦
      a < (p.1 : EReal) ∧ (p.1 : EReal) ≤ b ∧ c < (p.2 : EReal) ∧ (p.2 : EReal) ≤ d)).card := by
  rfl

/-- Extended open CSKM box measure $\mu^\vee_{H_r}([a, b] \times [c, d])$ on
$a, b, c, d \in \overline{\mathbb{R}}$. -/
def cskmMuOpenEReal (r : ℤ) (a b c d : EReal) : ℕ :=
  ((cskmOpenBarcodes f k r).filter (fun p ↦
    a ≤ (p.1 : EReal) ∧ (p.1 : EReal) < b ∧ c < (p.2 : EReal) ∧ (p.2 : EReal) ≤ d)).card

/-- Unfolding identity for `cskmMuOpenEReal`. -/
theorem cskmMuOpenEReal_def (r : ℤ) (a b c d : EReal) :
    cskmMuOpenEReal f k r a b c d = ((cskmOpenBarcodes f k r).filter (fun p ↦
      a ≤ (p.1 : EReal) ∧ (p.1 : EReal) < b ∧ c < (p.2 : EReal) ∧ (p.2 : EReal) ≤ d)).card := by
  rfl

/-- Extended open-closed CSKM box measure $\mu^{//}_{H_r}([a, b] \times [c, d])$ on
$a, b, c, d \in \overline{\mathbb{R}}$. -/
def cskmMuOpenClosedEReal (r : ℤ) (a b c d : EReal) : ℕ :=
  ((cskmOpenClosedBarcodes f k r).filter (fun p ↦
    a ≤ (p.1 : EReal) ∧ (p.1 : EReal) < b ∧ c ≤ (p.2 : EReal) ∧ (p.2 : EReal) < d)).card

/-- Unfolding identity for `cskmMuOpenClosedEReal`. -/
theorem cskmMuOpenClosedEReal_def (r : ℤ) (a b c d : EReal) :
    cskmMuOpenClosedEReal f k r a b c d = ((cskmOpenClosedBarcodes f k r).filter (fun p ↦
      a ≤ (p.1 : EReal) ∧ (p.1 : EReal) < b ∧ c ≤ (p.2 : EReal) ∧ (p.2 : EReal) < d)).card := by
  rfl

@[simp] theorem cskmMuClosedEReal_coe (r : ℤ) (a b c d : ℝ) :
    cskmMuClosedEReal f k r a b c d = cskmMuClosed f k r a b c d := by
  simp [cskmMuClosedEReal_def, cskmMuClosed_def]

@[simp] theorem cskmMuClosedOpenEReal_coe (r : ℤ) (a b c d : ℝ) :
    cskmMuClosedOpenEReal f k r a b c d = cskmMuClosedOpen f k r a b c d := by
  simp [cskmMuClosedOpenEReal_def, cskmMuClosedOpen_def]

@[simp] theorem cskmMuOpenEReal_coe (r : ℤ) (a b c d : ℝ) :
    cskmMuOpenEReal f k r a b c d = cskmMuOpen f k r a b c d := by
  simp [cskmMuOpenEReal_def, cskmMuOpen_def]

@[simp] theorem cskmMuOpenClosedEReal_coe (r : ℤ) (a b c d : ℝ) :
    cskmMuOpenClosedEReal f k r a b c d = cskmMuOpenClosed f k r a b c d := by
  simp [cskmMuOpenClosedEReal_def, cskmMuOpenClosed_def]

@[simp] theorem cskmMuClosedEReal_of_lt_zero {r : ℤ} (hr : r < 0) (a b c d : EReal) :
    cskmMuClosedEReal f k r a b c d = 0 := by
  rw [cskmMuClosedEReal_def, cskmClosedBarcodes_of_lt_zero f k hr]; simp

@[simp] theorem cskmMuClosedOpenEReal_of_lt_zero {r : ℤ} (hr : r < 0) (a b c d : EReal) :
    cskmMuClosedOpenEReal f k r a b c d = 0 := by
  rw [cskmMuClosedOpenEReal_def, cskmClosedOpenBarcodes_of_lt_zero f k hr]; simp

@[simp] theorem cskmMuOpenEReal_of_lt_zero {r : ℤ} (hr : r < 0) (a b c d : EReal) :
    cskmMuOpenEReal f k r a b c d = 0 := by
  rw [cskmMuOpenEReal_def, cskmOpenBarcodes_of_lt_zero f k hr]; simp

@[simp] theorem cskmMuOpenClosedEReal_of_lt_zero {r : ℤ} (hr : r < 0) (a b c d : EReal) :
    cskmMuOpenClosedEReal f k r a b c d = 0 := by
  rw [cskmMuOpenClosedEReal_def, cskmOpenClosedBarcodes_of_lt_zero f k hr]; simp

/-- For extended bounds $a, d \in \overline{\mathbb{R}}$ and $b \le c$ in $\mathbb{R}$ (in
particular $-\infty \le a < b < c < d \le +\infty$), `cskmMuClosedEReal` counts closed $r$-barcodes
satisfying $[b, c] \subseteq [p.1, p.2] \subseteq (a, d)$. -/
theorem cskmMuClosedEReal_eq_card_Icc_subset_erealOpenInterval (r : ℤ) (a : EReal) {b c : ℝ}
    (hbc : b ≤ c) (d : EReal) :
    cskmMuClosedEReal f k r a b c d = (@Multiset.filter (ℝ × ℝ)
      (fun p ↦ Set.Icc b c ⊆ Set.Icc p.1 p.2 ∧ Set.Icc p.1 p.2 ⊆ erealOpenInterval a d)
      (Classical.decPred _) (cskmClosedBarcodes f k r)).card := by
  rw [cskmMuClosedEReal_def]
  refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ (Classical.decPred _) _
    fun p hp ↦ ?_)
  have hp_le := fst_le_snd_of_mem_cskmClosedBarcodes hp
  simp only [EReal.coe_le_coe_iff]
  exact ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨fun x hx ↦ ⟨hb.trans hx.1, hx.2.trans hc⟩,
      fun x hx ↦ ⟨lt_of_lt_of_le ha (EReal.coe_le_coe_iff.mpr hx.1),
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hx.2) hd⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(h2 ⟨le_rfl, hp_le⟩).1, (h1 ⟨le_rfl, hbc⟩).1, (h1 ⟨hbc, le_rfl⟩).2,
      (h2 ⟨hp_le, le_rfl⟩).2⟩⟩

/-- For extended bounds $a, d \in \overline{\mathbb{R}}$ and $b \le c$ in $\mathbb{R}$ (in
particular $-\infty \le a < b < c < d \le +\infty$), `cskmMuClosedOpenEReal` counts closed-open
$r$-barcodes satisfying $[b, c] \subseteq [p.1, p.2) \subseteq (a, d)$. -/
theorem cskmMuClosedOpenEReal_eq_card_Icc_subset_erealOpenInterval (r : ℤ) (a : EReal) {b c : ℝ}
    (hbc : b ≤ c) (d : EReal) :
    cskmMuClosedOpenEReal f k r a b c d = (@Multiset.filter (ℝ × ℝ)
      (fun p ↦ Set.Icc b c ⊆ Set.Ico p.1 p.2 ∧ Set.Ico p.1 p.2 ⊆ erealOpenInterval a d)
      (Classical.decPred _) (cskmClosedOpenBarcodes f k r)).card := by
  rw [cskmMuClosedOpenEReal_def]
  refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ (Classical.decPred _) _
    fun p hp ↦ ?_)
  have hp_lt := fst_lt_snd_of_mem_cskmClosedOpenBarcodes hp
  simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff]
  refine ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨fun x hx ↦ ⟨hb.trans hx.1, lt_of_le_of_lt hx.2 hc⟩,
    fun x hx ↦ ⟨lt_of_lt_of_le ha (EReal.coe_le_coe_iff.mpr hx.1),
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hx.2) hd⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hd : (p.2 : EReal) ≤ d := by
    induction d using EReal.rec with
    | bot => exact absurd (h2 ⟨le_rfl, hp_lt⟩).2 (not_lt_bot)
    | coe d₀ =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_not_gt fun hdp ↦ ?_
      have hlt : max p.1 d₀ < p.2 := max_lt hp_lt hdp
      have hm : (((max p.1 d₀ + p.2) / 2 : ℝ) : EReal) < d₀ :=
        (h2 ⟨by linarith [le_max_left p.1 d₀], by linarith⟩).2
      rw [EReal.coe_lt_coe_iff] at hm
      linarith [le_max_right p.1 d₀]
    | top => exact le_top
  exact ⟨(h2 ⟨le_rfl, hp_lt⟩).1, (h1 ⟨le_rfl, hbc⟩).1, (h1 ⟨hbc, le_rfl⟩).2, hd⟩

/-- For extended bounds $a, d \in \overline{\mathbb{R}}$ and $b \le c$ in $\mathbb{R}$ (in
particular $-\infty \le a < b < c < d \le +\infty$), `cskmMuOpenEReal` counts open $r$-barcodes
satisfying $[b, c] \subseteq (p.1, p.2) \subseteq (a, d)$. -/
theorem cskmMuOpenEReal_eq_card_Icc_subset_erealOpenInterval (r : ℤ) (a : EReal) {b c : ℝ}
    (hbc : b ≤ c) (d : EReal) :
    cskmMuOpenEReal f k r a b c d = (@Multiset.filter (ℝ × ℝ)
      (fun p ↦ Set.Icc b c ⊆ Set.Ioo p.1 p.2 ∧ Set.Ioo p.1 p.2 ⊆ erealOpenInterval a d)
      (Classical.decPred _) (cskmOpenBarcodes f k r)).card := by
  rw [cskmMuOpenEReal_def]
  refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ (Classical.decPred _) _
    fun p hp ↦ ?_)
  have hp_lt := fst_lt_snd_of_mem_cskmOpenBarcodes hp
  simp only [EReal.coe_lt_coe_iff]
  refine ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨fun x hx ↦ ⟨lt_of_lt_of_le hb hx.1, lt_of_le_of_lt hx.2 hc⟩,
    fun x hx ↦ ⟨lt_of_le_of_lt ha (EReal.coe_lt_coe_iff.mpr hx.1),
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hx.2) hd⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hmid : (p.1 + p.2) / 2 ∈ Set.Ioo p.1 p.2 := ⟨by linarith, by linarith⟩
  have ha : a ≤ (p.1 : EReal) := by
    induction a using EReal.rec with
    | bot => exact bot_le
    | coe a₀ =>
      rw [EReal.coe_le_coe_iff, ← Ioo_subset_Ioi_iff_of_lt hp_lt]
      exact fun x hx ↦ EReal.coe_lt_coe_iff.mp (h2 hx).1
    | top => exact absurd (h2 hmid).1 (not_top_lt)
  have hd : (p.2 : EReal) ≤ d := by
    induction d using EReal.rec with
    | bot => exact absurd (h2 hmid).2 (not_lt_bot)
    | coe d₀ =>
      rw [EReal.coe_le_coe_iff, ← Ioo_subset_Iio_iff_of_lt hp_lt]
      exact fun x hx ↦ EReal.coe_lt_coe_iff.mp (h2 hx).2
    | top => exact le_top
  exact ⟨ha, (h1 ⟨le_rfl, hbc⟩).1, (h1 ⟨hbc, le_rfl⟩).2, hd⟩

/-- For extended bounds $a, d \in \overline{\mathbb{R}}$ and $b \le c$ in $\mathbb{R}$ (in
particular $-\infty \le a < b < c < d \le +\infty$), `cskmMuOpenClosedEReal` counts open-closed
$r$-barcodes satisfying $[b, c] \subseteq (p.1, p.2] \subseteq (a, d)$. -/
theorem cskmMuOpenClosedEReal_eq_card_Icc_subset_erealOpenInterval (r : ℤ) (a : EReal) {b c : ℝ}
    (hbc : b ≤ c) (d : EReal) :
    cskmMuOpenClosedEReal f k r a b c d = (@Multiset.filter (ℝ × ℝ)
      (fun p ↦ Set.Icc b c ⊆ Set.Ioc p.1 p.2 ∧ Set.Ioc p.1 p.2 ⊆ erealOpenInterval a d)
      (Classical.decPred _) (cskmOpenClosedBarcodes f k r)).card := by
  rw [cskmMuOpenClosedEReal_def]
  refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ (Classical.decPred _) _
    fun p hp ↦ ?_)
  have hp_lt := fst_lt_snd_of_mem_cskmOpenClosedBarcodes hp
  simp only [EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]
  refine ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨fun x hx ↦ ⟨lt_of_lt_of_le hb hx.1, hx.2.trans hc⟩,
    fun x hx ↦ ⟨lt_of_le_of_lt ha (EReal.coe_lt_coe_iff.mpr hx.1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hx.2) hd⟩⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have ha : a ≤ (p.1 : EReal) := by
    induction a using EReal.rec with
    | bot => exact bot_le
    | coe a₀ =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_not_gt fun hap ↦ ?_
      have hlt : p.1 < min a₀ p.2 := lt_min hap hp_lt
      have hm : (a₀ : EReal) < (((p.1 + min a₀ p.2) / 2 : ℝ) : EReal) :=
        (h2 ⟨by linarith, by linarith [min_le_right a₀ p.2]⟩).1
      rw [EReal.coe_lt_coe_iff] at hm
      linarith [min_le_left a₀ p.2]
    | top => exact absurd (h2 ⟨hp_lt, le_rfl⟩).1 (not_top_lt)
  exact ⟨ha, (h1 ⟨le_rfl, hbc⟩).1, (h1 ⟨hbc, le_rfl⟩).2, (h2 ⟨hp_lt, le_rfl⟩).2⟩

/-- On the unbounded outer box $[-\infty, b] \times [c, +\infty]$ with $b \le c$,
`cskmMuClosedEReal` equals `bhFDim f k r b c`. -/
theorem cskmMuClosedEReal_bot_top_eq_bhFDim (r : ℤ) {b c : ℝ} (hbc : b ≤ c) :
    cskmMuClosedEReal f k r ⊥ b c ⊤ = bhFDim f k r b c := by
  rw [cskmMuClosedEReal_def, bhFDim_eq_cskmClosedBarcodes_of_le f k r hbc]
  simp [EReal.bot_lt_coe, EReal.coe_lt_top]

end GridFreeComparison

end Papers.arxiv_1904_02626
