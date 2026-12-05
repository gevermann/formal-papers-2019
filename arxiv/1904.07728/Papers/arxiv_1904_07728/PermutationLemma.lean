module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Anh Pham, "On restricted colorings of
   $(d,s)$-edge colorable graphs", arXiv:1904.07728v2 (2019-05-25),
   https://arxiv.org/abs/1904.07728. Original paper copyright (c) 2019 Lan Anh Pham, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1904_07728.CycleSwaps
public import Papers.arxiv_1904_07728.Families
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Permuted Colorings Lemma (Lemma 2.1) and Counterexample to Literal Condition (c)

Formalization of Lemma 2.1 from Lan Anh Pham, *"On restricted colorings of $(d,s)$-edge colorable
graphs"*, `arXiv:1904.07728v2` (2019-05-25; Section 2, lines 274–406), together with the sharp
repair `> (1 - \tau) s - 1` of condition (c) and a concrete counterexample on $Q_{11}$ disproving
the literal bound `(1 - \tau) s \le |\mathcal{A}(e)|`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_07728.card_perm_filter_forall_mem_le_prod` and
  `Papers.arxiv_1904_07728.card_perm_filter_forall_mem_le`: upper bounds on the number of
  permutations mapping a subset `S` into prescribed color sets `F i`.
* `Papers.arxiv_1904_07728.pow_div_factorial_le_exp` and
  `Papers.arxiv_1904_07728.inv_factorial_le_exp_div_pow`: factorial estimates derived from
  `Real.pow_div_factorial_le_exp`.
* `Papers.arxiv_1904_07728.lemma1`: sharp repaired Lemma 2.1 yielding a color permutation $\rho$
  satisfying `SatisfiesPermutedConditions`.
* `Papers.arxiv_1904_07728.hypercube11_counterexample_lemma1_literal` and
  `Papers.arxiv_1904_07728.not_lemma1_literal`: concrete counterexample on `hypercubeGraph 11` and
  formal disproof of literal Lemma 2.1(c).

## Source correspondence

* Section 2 (`main.tex`, lines 274–406): Lemma 2.1 and probabilistic counting proof.

## Formalization notes

Literal condition (c) in Lemma 2.1 (`(1 - \tau) s \le |\mathcal{A}(e)|`) fails on
`hypercubeGraph 11` ($d = s = 11$, $L \equiv \emptyset$, $\gamma = 2^{-9}$, $\tau = 2^{-7}$,
$\beta = 2^{-11} (2 \cdot 2^{11})^{-2^9 \cdot 11 / 121}$); see `README.md`
(`## Formalization Notes`).
The sharp repaired bound `(1 - \tau) s - 1 < |\mathcal{A}(e)|` holds unconditionally and suffices
for Lemma 2.2.
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph
open scoped Nat

/-! ### Permutation counting and factorial estimates -/

section CombinatorialHelpers

private lemma orderIsoOfFin_val_congr {d k : ℕ} {T₁ T₂ : Finset (Fin d)}
    (h₁ : T₁.card = k) (h₂ : T₂.card = k) (hEq : T₁ = T₂) (j : Fin k) :
    (T₁.orderIsoOfFin h₁ j : Fin d) = (T₂.orderIsoOfFin h₂ j : Fin d) := by
  subst hEq
  rfl

/-- Number of permutations of `Fin d` mapping each `i ∈ S` into `F i` is at most
`(∏ i ∈ S, (F i).card) * (d - S.card)!`. -/
theorem card_perm_filter_forall_mem_le_prod {d : ℕ} (S : Finset (Fin d))
    (F : Fin d → Finset (Fin d)) :
    (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ∀ i ∈ S, ρ i ∈ F i).card ≤
      (∏ i ∈ S, (F i).card) * (d - S.card)! := by
  classical
  let k := d - S.card
  let T := Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ∀ i ∈ S, ρ i ∈ F i
  have hcard_dom : (Finset.univ \ S).card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let eDom : Fin k ≃o (Finset.univ \ S : Finset (Fin d)) :=
    (Finset.univ \ S).orderIsoOfFin hcard_dom
  have hcard_cod : ∀ ρ : Equiv.Perm (Fin d), (Finset.univ \ S.image ρ).card = k := fun ρ ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective S ρ.injective]
  let restrEquiv (ρ : Equiv.Perm (Fin d)) :
      (Finset.univ \ S : Finset (Fin d)) ≃ (Finset.univ \ S.image ρ : Finset (Fin d)) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨ρ x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨y, hyS, hy_eq⟩
        exact (Finset.mem_sdiff.mp hx).2 (ρ.injective hy_eq ▸ hyS)⟩⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨ρ.symm y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        intro hmem
        exact (Finset.mem_sdiff.mp hy).2
          (Finset.mem_image.mpr ⟨ρ.symm y, hmem, ρ.apply_symm_apply y⟩)⟩⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ρ.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ρ.apply_symm_apply y) }
  let eCod (ρ : Equiv.Perm (Fin d)) : Fin k ≃o (Finset.univ \ S.image ρ : Finset (Fin d)) :=
    (Finset.univ \ S.image ρ).orderIsoOfFin (hcard_cod ρ)
  let Φ : T → (∀ i : S, F i.1) × Equiv.Perm (Fin k) := fun ⟨ρ, hρ⟩ ↦
    (fun i ↦ ⟨ρ i.1, (Finset.mem_filter.mp hρ).2 i.1 i.2⟩,
      (eDom.toEquiv.trans (restrEquiv ρ)).trans (eCod ρ).symm.toEquiv)
  have hinj : Function.Injective Φ := by
    rintro ⟨ρ₁, hρ₁⟩ ⟨ρ₂, hρ₂⟩ hEq
    have hfst : (Φ ⟨ρ₁, hρ₁⟩).1 = (Φ ⟨ρ₂, hρ₂⟩).1 := congrArg Prod.fst hEq
    have hsnd : (Φ ⟨ρ₁, hρ₁⟩).2 = (Φ ⟨ρ₂, hρ₂⟩).2 := congrArg Prod.snd hEq
    have hS_eq : ∀ i ∈ S, ρ₁ i = ρ₂ i := fun i hi ↦
      congrArg Subtype.val (congrFun hfst ⟨i, hi⟩)
    have himg : S.image ρ₁ = S.image ρ₂ := Finset.image_congr hS_eq
    have hdiff : Finset.univ \ S.image ρ₁ = Finset.univ \ S.image ρ₂ := by rw [himg]
    apply Subtype.ext
    refine Equiv.ext fun x ↦ ?_
    by_cases hx : x ∈ S
    · exact hS_eq x hx
    · have hx_diff : x ∈ (Finset.univ \ S : Finset (Fin d)) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      let j : Fin k := eDom.symm ⟨x, hx_diff⟩
      have hσj : (Φ ⟨ρ₁, hρ₁⟩).2 j = (Φ ⟨ρ₂, hρ₂⟩).2 j := congrFun (congrArg DFunLike.coe hsnd) j
      have hval₁ : ((eCod ρ₁) ((Φ ⟨ρ₁, hρ₁⟩).2 j) : Fin d) = ρ₁ x := by
        change ((eCod ρ₁) ((eCod ρ₁).symm (restrEquiv ρ₁ (eDom (eDom.symm ⟨x, hx_diff⟩)))) :
          Fin d) = ρ₁ x
        rw [(eCod ρ₁).apply_symm_apply, eDom.apply_symm_apply]
        rfl
      have hval₂ : ((eCod ρ₂) ((Φ ⟨ρ₂, hρ₂⟩).2 j) : Fin d) = ρ₂ x := by
        change ((eCod ρ₂) ((eCod ρ₂).symm (restrEquiv ρ₂ (eDom (eDom.symm ⟨x, hx_diff⟩)))) :
          Fin d) = ρ₂ x
        rw [(eCod ρ₂).apply_symm_apply, eDom.apply_symm_apply]
        rfl
      rw [← hval₁, ← hval₂, hσj]
      exact orderIsoOfFin_val_congr (hcard_cod ρ₁) (hcard_cod ρ₂) hdiff _
  have hle := Fintype.card_le_of_injective Φ hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_perm,
    Fintype.card_fin] at hle
  have hprod : (∏ i : S, Fintype.card (F i.1)) = ∏ i ∈ S, (F i).card := by
    simp only [Fintype.card_coe]
    exact Finset.prod_coe_sort S fun i ↦ (F i).card
  simpa only [T, k, hprod] using hle

/-- If `(F i).card ≤ B` for every `i ∈ S`, then at most `B ^ S.card * (d - S.card)!`
permutations of `Fin d` map each `i ∈ S` into `F i`. -/
theorem card_perm_filter_forall_mem_le {d : ℕ} (S : Finset (Fin d))
    (F : Fin d → Finset (Fin d)) (B : ℕ) (hB : ∀ i ∈ S, (F i).card ≤ B) :
    (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ∀ i ∈ S, ρ i ∈ F i).card ≤
      B ^ S.card * (d - S.card)! := by
  have h1 := card_perm_filter_forall_mem_le_prod S F
  have h2 : (∏ i ∈ S, (F i).card) ≤ B ^ S.card :=
    Finset.prod_le_pow_card S (fun i ↦ (F i).card) B hB
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-- For every `k : ℕ`, `(k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp k`. -/
theorem pow_div_factorial_le_exp (k : ℕ) : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp k :=
  Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k

private lemma exp_natCast_eq_exp_one_pow (k : ℕ) : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, Real.exp_add, ih, pow_succ]

/-- For every positive `k : ℕ`, `((k ! : ℝ))⁻¹ ≤ (Real.exp 1 / k) ^ k`. -/
theorem inv_factorial_le_exp_div_pow {k : ℕ} (hk : 0 < k) :
    ((k ! : ℝ))⁻¹ ≤ (Real.exp 1 / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have hle : (k : ℝ) ^ k / (k ! : ℝ) ≤ (Real.exp 1) ^ k :=
    (pow_div_factorial_le_exp k).trans_eq (exp_natCast_eq_exp_one_pow k)
  rw [div_pow]
  rw [div_eq_mul_inv, mul_comm, ← le_div_iff₀ hpow_pos] at hle
  simpa [div_eq_mul_inv] using hle

end CombinatorialHelpers

/-! ### Repaired Lemma 2.1 (`lemma1`) -/

section LemmaOne

private lemma eq_of_mem_edge_of_color_eq {V K : Type*} {G : SimpleGraph V}
    {col : G.EdgeLabeling K} (hprop : G.IsProperEdgeColoring col) {u : V}
    {e₁ e₂ : G.edgeSet} (hu₁ : u ∈ (e₁ : Sym2 V)) (hu₂ : u ∈ (e₂ : Sym2 V))
    (hcol : col e₁ = col e₂) : e₁ = e₂ := by
  by_contra hne
  exact hprop (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, u, hu₁, hu₂⟩) hcol

private lemma card_incidentEdges_eq_degree {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] (u : V)
    [DecidablePred fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)] :
    (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)).card = G.degree u := by
  classical
  let E_sub := {e : G.edgeSet // u ∈ (e : Sym2 V)}
  have hadj_of_mem : ∀ e : G.edgeSet, u ∈ (e : Sym2 V) →
      ∃ v : V, (e : Sym2 V) = s(u, v) :=
    fun e he ↦ Sym2.mem_iff_exists.mp he
  let equiv : G.neighborSet u ≃ E_sub :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨s(u, v), hv⟩, Sym2.mem_mk_left u v⟩
      invFun := fun ⟨e, he⟩ ↦
        let v := Classical.choose (hadj_of_mem e he)
        have hv_eq : (e : Sym2 V) = s(u, v) := Classical.choose_spec (hadj_of_mem e he)
        ⟨v, by
          have hmem : s(u, v) ∈ G.edgeSet := hv_eq ▸ e.2
          simpa using hmem⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        let e : G.edgeSet := ⟨s(u, v), hv⟩
        have he : u ∈ (e : Sym2 V) := Sym2.mem_mk_left u v
        have hv_eq : (e : Sym2 V) = s(u, Classical.choose (hadj_of_mem e he)) :=
          Classical.choose_spec (hadj_of_mem e he)
        have hpair : s(u, Classical.choose (hadj_of_mem e he)) = s(u, v) := hv_eq.symm
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (G.ne_of_adj hv h)
      right_inv := fun ⟨e, he⟩ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact (Classical.choose_spec (hadj_of_mem e he)).symm }
  have hcard : (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)).card =
      Fintype.card E_sub := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ by simp)
  rw [hcard, ← Fintype.card_congr equiv, G.card_neighborSet_eq_degree u]

private lemma two_mul_card_edgeSet_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * Fintype.card G.edgeSet = Fintype.card V * d := by
  classical
  have hleft : (∑ v : V, ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then 1 else 0) =
      Fintype.card V * d := by
    have hrow : ∀ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then 1 else 0) = d := fun v ↦ by
      rw [← Finset.card_filter]
      exact (card_incidentEdges_eq_degree v).trans (hreg v)
    simp [hrow]
  have hright : (∑ e : G.edgeSet, ∑ v : V, if v ∈ (e : Sym2 V) then 1 else 0) =
      2 * Fintype.card G.edgeSet := by
    have hcol : ∀ e : G.edgeSet, (∑ v : V, if v ∈ (e : Sym2 V) then 1 else 0) = 2 := by
      intro ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ u w =>
        have huw : G.Adj u w := by simpa using he
        have hne : u ≠ w := G.ne_of_adj huw
        have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ (s(u, w) : Sym2 V)) = {u, w} := by
          ext v; simp [Sym2.mem_iff]
        rw [← Finset.card_filter, hfilt, Finset.card_pair hne]
    simp [hcol, mul_comm]
  rw [← hleft, ← hright, Finset.sum_comm]

private lemma satisfies_cond_a_compRight {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {d s : ℕ} {h : G.EdgeLabeling (Fin d)}
    (hG : IsStandardColoring G d s h) {β γ : ℝ} (hβγ : β ≤ γ)
    {L : G.edgeSet → Finset (Fin d)} (hL : IsBetaSparse G d s h β L)
    (ρ : Equiv.Perm (Fin d)) :
    ∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M →
      (Set.ncard {e : G.edgeSet |
        (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
          IsConflictEdge L (h.compRight ρ) e} : ℝ) ≤ γ * s := by
  intro e₀ M hM
  obtain ⟨hreg, -, hprop, -⟩ := isStandardColoring_iff.mp hG
  obtain ⟨c, rfl⟩ := (isStandardMatching_iff_exists_eq hreg hprop).mp hM
  have hsub : {e : G.edgeSet | (e : Sym2 V) ∈ standardMatching h c ∩
      (edgeNeighborhood G 6 e₀).edgeSet ∧ IsConflictEdge L (h.compRight ρ) e} ⊆
      {e : G.edgeSet | (e : Sym2 V) ∈ standardMatching h c ∩
        (edgeNeighborhood G 6 e₀).edgeSet ∧ ρ c ∈ L e} := by
    intro e he
    refine ⟨he.1, ?_⟩
    have hc : h e = c := (mem_standardMatching_iff.mp he.1.1).2
    have hconf : (h.compRight ρ) e ∈ L e := isConflictEdge_iff.mp he.2
    simpa [EdgeLabeling.compRight_apply, hc] using hconf
  have hncard : Set.ncard {e : G.edgeSet | (e : Sym2 V) ∈ standardMatching h c ∩
      (edgeNeighborhood G 6 e₀).edgeSet ∧ IsConflictEdge L (h.compRight ρ) e} ≤
      Set.ncard {e : G.edgeSet | (e : Sym2 V) ∈ standardMatching h c ∩
        (edgeNeighborhood G 6 e₀).edgeSet ∧ ρ c ∈ L e} :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle_beta : (Set.ncard {e : G.edgeSet | (e : Sym2 V) ∈ standardMatching h c ∩
      (edgeNeighborhood G 6 e₀).edgeSet ∧ ρ c ∈ L e} : ℝ) ≤ β * s :=
    (isBetaSparse_iff.mp hL).2.2 e₀ (standardMatching h c) hM (ρ c)
  have hcast : (Set.ncard {e : G.edgeSet | (e : Sym2 V) ∈ standardMatching h c ∩
      (edgeNeighborhood G 6 e₀).edgeSet ∧ IsConflictEdge L (h.compRight ρ) e} : ℝ) ≤ β * s :=
    (Nat.cast_le.mpr hncard).trans hle_beta
  exact hcast.trans (mul_le_mul_of_nonneg_right hβγ (Nat.cast_nonneg s))

private lemma rpow_base_lt_one_of_mul_rpow_lt_one {a b c : ℝ}
    (ha_ge : 1 ≤ a) (hc_pos : 0 < c) (h : a * b ^ c < 1) : b < 1 := by
  by_contra hb_ge
  push Not at hb_ge
  have hpow : 1 ≤ b ^ c := Real.one_le_rpow hb_ge hc_pos.le
  have hmul : 1 ≤ a * b ^ c := by nlinarith
  linarith

private lemma exp_bound_common {a b num : ℝ} {s k : ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hs_pos : 0 < s) (hk_pos : 0 < k)
    (hnum_nonneg : 0 ≤ num) (hnum_le : num ≤ a * s) (hbs_le : b * s ≤ k)
    (hbase_lt : Real.exp 1 * a / b < 1) :
    num ^ k / (k ! : ℝ) ≤ (Real.exp 1 * a / b) ^ (b * s) := by
  have hs_real_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hbs_pos : 0 < b * (s : ℝ) := mul_pos hb_pos hs_real_pos
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have h1 : num ^ k / (k ! : ℝ) ≤ (a * s) ^ k / (k ! : ℝ) := by gcongr
  have h2 : (a * s) ^ k / (k ! : ℝ) ≤ (a * s) ^ k * (Real.exp 1 / k) ^ k := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_factorial_le_exp_div_pow hk_pos) (by positivity)
  have hmul_pow : (a * s) ^ k * (Real.exp 1 / k) ^ k = (Real.exp 1 * a * s / k) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have hbase_pos : 0 < Real.exp 1 * a * s / k := by positivity
  have hbase_le : Real.exp 1 * a * s / k ≤ Real.exp 1 * a / b := by
    have hdiv : (s : ℝ) / k ≤ 1 / b := by
      rw [div_le_div_iff₀ hk_real_pos hb_pos, one_mul, mul_comm (s : ℝ) b]
      exact hbs_le
    calc Real.exp 1 * a * s / k
        = (Real.exp 1 * a) * (s / k) := by ring
      _ ≤ (Real.exp 1 * a) * (1 / b) := by gcongr
      _ = Real.exp 1 * a / b := by ring
  have h3 : (Real.exp 1 * a * s / k) ^ k ≤ (Real.exp 1 * a * s / k) ^ (b * s) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbase_pos (hbase_le.trans hbase_lt.le) hbs_le
  have h4 : (Real.exp 1 * a * s / k) ^ (b * s) ≤ (Real.exp 1 * a / b) ^ (b * s) :=
    Real.rpow_le_rpow hbase_pos.le hbase_le hbs_pos.le
  exact h1.trans (h2.trans (hmul_pow ▸ (h3.trans h4)))

private lemma choose_mul_factorial_le_div (n k : ℕ) :
    ((n.choose k * (n - k)! : ℕ) : ℝ) ≤ (n ! : ℝ) / (k ! : ℝ) := by
  rcases le_or_gt k n with hkn | hnk
  · have hmul : (n.choose k * (n - k)! : ℝ) * (k ! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast (by
        calc n.choose k * (n - k)! * k !
            = n.choose k * k ! * (n - k)! := by ring
          _ = n ! := Nat.choose_mul_factorial_mul_factorial hkn)
    have hk_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [le_div_iff₀ hk_pos, Nat.cast_mul]
    exact hmul.le
  · rw [Nat.choose_eq_zero_of_lt hnk, zero_mul, Nat.cast_zero]
    positivity

private lemma card_badB_le {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {β γ : ℝ} (hγ_pos : 0 < γ)
    {L : G.edgeSet → Finset (Fin d)} (hL : IsBetaSparse G d s h β L) (u : V) :
    ((Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
        γ * (s : ℝ) < (Set.ncard {e : G.edgeSet |
          u ∈ (e : Sym2 V) ∧ IsConflictEdge L (h.compRight ρ) e} : ℝ)).card : ℝ) ≤
      (d ! : ℝ) * ((Nat.floor (β * s) : ℝ) ^ (Nat.floor (γ * s) + 1)) /
        ((Nat.floor (γ * s) + 1)! : ℝ) := by
  classical
  cases nonempty_fintype V
  obtain ⟨hreg, -, hprop, -⟩ := isStandardColoring_iff.mp hG
  obtain ⟨hL1, -, -⟩ := isBetaSparse_iff.mp hL
  let m := Nat.floor (γ * s) + 1
  let B := Nat.floor (β * s)
  let Eu : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)
  let bad := Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
    γ * (s : ℝ) < (Set.ncard {e : G.edgeSet |
      u ∈ (e : Sym2 V) ∧ IsConflictEdge L (h.compRight ρ) e} : ℝ)
  have hEu_card : Eu.card = d := by rw [card_incidentEdges_eq_degree u, hreg u]
  have hbad_sub : bad ⊆ (Eu.powersetCard m).biUnion fun P ↦
      Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ∀ e ∈ P, ρ (h e) ∈ L e := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    let conf : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦
      u ∈ (e : Sym2 V) ∧ IsConflictEdge L (h.compRight ρ) e
    have hconf_ncard : Set.ncard {e : G.edgeSet |
        u ∈ (e : Sym2 V) ∧ IsConflictEdge L (h.compRight ρ) e} = conf.card := by
      have hset : {e : G.edgeSet |
          u ∈ (e : Sym2 V) ∧ IsConflictEdge L (h.compRight ρ) e} = (conf : Set G.edgeSet) := by
        ext e; simp [conf]
      rw [hset, Set.ncard_coe_finset]
    have hlt_real : γ * (s : ℝ) < (conf.card : ℝ) := hconf_ncard ▸ hρ.2
    have hm_le : m ≤ conf.card := by
      by_contra! hlt
      have hle_fl : conf.card ≤ Nat.floor (γ * s) := Nat.lt_succ_iff.mp hlt
      have hle_real : (conf.card : ℝ) ≤ γ * s :=
        (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (mul_nonneg hγ_pos.le (Nat.cast_nonneg s)))
      linarith
    obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hm_le
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨?_, hP_card⟩, ?_⟩
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hP_sub he)).2.1⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
      exact isConflictEdge_iff.mp (Finset.mem_filter.mp (hP_sub he)).2.2
  have hP_bound : ∀ P ∈ Eu.powersetCard m,
      (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ∀ e ∈ P, ρ (h e) ∈ L e).card ≤
        B ^ m * (d - m)! := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    let S := P.image h
    have hinj : Set.InjOn h (P : Set G.edgeSet) := fun e₁ he₁ e₂ he₂ heq ↦
      eq_of_mem_edge_of_color_eq hprop
        (Finset.mem_filter.mp (hP.1 he₁)).2 (Finset.mem_filter.mp (hP.1 he₂)).2 heq
    have hS_card : S.card = m := (Finset.card_image_of_injOn hinj).trans hP.2
    let F : Fin d → Finset (Fin d) := fun c ↦
      if hc : ∃ e ∈ P, h e = c then L (Classical.choose hc) else ∅
    have hF_le : ∀ c ∈ S, (F c).card ≤ B := by
      intro c _; dsimp only [F]; split_ifs
      · exact Nat.le_floor (hL1 _)
      · exact Nat.zero_le _
    have hfilt_sub : (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
        ∀ e ∈ P, ρ (h e) ∈ L e) ⊆
        Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ∀ c ∈ S, ρ c ∈ F c := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ ⊢
      refine ⟨Finset.mem_univ _, fun c hc ↦ ?_⟩
      rcases Finset.mem_image.mp hc with ⟨e, heP, heq⟩
      dsimp only [F]
      split_ifs with hex
      · have hspec := Classical.choose_spec hex
        have hmem : ρ (h (Classical.choose hex)) ∈ L (Classical.choose hex) := hρ.2 _ hspec.1
        rwa [hspec.2] at hmem
      · exact absurd ⟨e, heP, heq⟩ hex
    have hcard_le := (Finset.card_le_card hfilt_sub).trans
      (card_perm_filter_forall_mem_le S F B hF_le)
    rwa [hS_card] at hcard_le
  have hcard_nat : bad.card ≤ d.choose m * (B ^ m * (d - m)!) :=
    (Finset.card_le_card hbad_sub).trans (Finset.card_biUnion_le.trans (by
      calc ∑ P ∈ Eu.powersetCard m,
              (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ∀ e ∈ P, ρ (h e) ∈ L e).card
          ≤ ∑ _ ∈ Eu.powersetCard m, B ^ m * (d - m)! := Finset.sum_le_sum hP_bound
        _ = d.choose m * (B ^ m * (d - m)!) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hEu_card]))
  have hcast : (bad.card : ℝ) ≤ ((d.choose m * (d - m)! : ℕ) : ℝ) * (B : ℝ) ^ m := by
    exact_mod_cast (hcard_nat.trans_eq (by ring))
  have hdiv : ((d.choose m * (d - m)! : ℕ) : ℝ) * (B : ℝ) ^ m ≤
      ((d ! : ℝ) / (m ! : ℝ)) * (B : ℝ) ^ m :=
    mul_le_mul_of_nonneg_right (choose_mul_factorial_le_div d m) (by positivity)
  exact hcast.trans (hdiv.trans_eq (by ring))

private lemma card_badC_le {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    (hs_pos : 0 < s) {β τ : ℝ}
    {L : G.edgeSet → Finset (Fin d)} (hL : IsBetaSparse G d s h β L) (e : G.edgeSet) :
    ((Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
        (allowedCyclesContaining G L (h.compRight ρ) e).ncard ≤
          (1 - τ) * (s : ℝ) - 1).card : ℝ) ≤
      (d ! : ℝ) * ((2 * (Nat.floor (β * s) : ℝ)) ^ (Nat.ceil ((τ - 2 * β) * s))) /
        ((Nat.ceil ((τ - 2 * β) * s))! : ℝ) := by
  classical
  cases nonempty_fintype V
  obtain ⟨-, hs_le, hprop, hcyc⟩ := isStandardColoring_iff.mp hG
  obtain ⟨hL1, hL2, -⟩ := isBetaSparse_iff.mp hL
  let k := Nat.ceil ((τ - 2 * β) * s)
  let B := Nat.floor (β * s)
  let bad := Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
    ((allowedCyclesContaining G L (h.compRight ρ) e).ncard : ℝ) ≤ (1 - τ) * (s : ℝ) - 1
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he_mem
    let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
    have hC_fin : (twoColoredFourCyclesContaining G h e₀).Finite :=
      finite_twoColoredFourCyclesContaining hprop e₀
    have hC_ge : s - 1 ≤ hC_fin.toFinset.card := by
      have hs := hcyc e₀
      have hnc : (twoColoredFourCyclesContaining G h e₀).ncard = hC_fin.toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      omega
    obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq hC_ge
    let Cyc := {C : Set (Sym2 V) // C ∈ C₀}
    have hCyc_mem : ∀ C : Cyc, C.1 ∈ twoColoredFourCyclesContaining G h e₀ := fun C ↦
      hC_fin.mem_toFinset.mp (hC₀_sub C.2)
    have hroot : ∀ C : Cyc, ∃ z t : V,
        u ≠ v ∧ u ≠ z ∧ u ≠ t ∧ v ≠ z ∧ v ≠ t ∧ z ≠ t ∧
        ∃ (hvz : G.Adj v z) (hzt : G.Adj z t) (htu : G.Adj t u),
          C.1 = {s(u, v), s(v, z), s(z, t), s(t, u)} ∧
          h.get u v huv = h.get z t hzt ∧
          h.get v z hvz = h.get t u htu ∧
          h.get u v huv ≠ h.get v z hvz := fun C ↦
      let hmem := mem_twoColoredFourCyclesContaining_iff.mp (hCyc_mem C)
      hmem.1.exists_rooted_of_mem huv hmem.2
    let zC : Cyc → V := fun C ↦ Classical.choose (hroot C)
    let tC : Cyc → V := fun C ↦ Classical.choose (Classical.choose_spec (hroot C))
    have hspec : ∀ C : Cyc,
        u ≠ v ∧ u ≠ zC C ∧ u ≠ tC C ∧ v ≠ zC C ∧ v ≠ tC C ∧ zC C ≠ tC C ∧
        ∃ (hvz : G.Adj v (zC C)) (hzt : G.Adj (zC C) (tC C)) (htu : G.Adj (tC C) u),
          C.1 = {s(u, v), s(v, zC C), s(zC C, tC C), s(tC C, u)} ∧
          h.get u v huv = h.get (zC C) (tC C) hzt ∧
          h.get v (zC C) hvz = h.get (tC C) u htu ∧
          h.get u v huv ≠ h.get v (zC C) hvz := fun C ↦
      Classical.choose_spec (Classical.choose_spec (hroot C))
    let hvz : ∀ C : Cyc, G.Adj v (zC C) := fun C ↦ (hspec C).2.2.2.2.2.2.choose
    let hzt : ∀ C : Cyc, G.Adj (zC C) (tC C) := fun C ↦
      (hspec C).2.2.2.2.2.2.choose_spec.choose
    let htu : ∀ C : Cyc, G.Adj (tC C) u := fun C ↦
      (hspec C).2.2.2.2.2.2.choose_spec.choose_spec.choose
    have hC_eq : ∀ C : Cyc,
        C.1 = {s(u, v), s(v, zC C), s(zC C, tC C), s(tC C, u)} := fun C ↦
      (hspec C).2.2.2.2.2.2.choose_spec.choose_spec.choose_spec.1
    have hc1 : ∀ C : Cyc, h.get u v huv = h.get (zC C) (tC C) (hzt C) := fun C ↦
      (hspec C).2.2.2.2.2.2.choose_spec.choose_spec.choose_spec.2.1
    have hc2 : ∀ C : Cyc, h.get v (zC C) (hvz C) = h.get (tC C) u (htu C) := fun C ↦
      (hspec C).2.2.2.2.2.2.choose_spec.choose_spec.choose_spec.2.2.1
    have hne : ∀ C : Cyc, h.get u v huv ≠ h.get v (zC C) (hvz C) := fun C ↦
      (hspec C).2.2.2.2.2.2.choose_spec.choose_spec.choose_spec.2.2.2
    let e_vz : Cyc → G.edgeSet := fun C ↦ ⟨s(v, zC C), hvz C⟩
    let e_zt : Cyc → G.edgeSet := fun C ↦ ⟨s(zC C, tC C), hzt C⟩
    let e_tu : Cyc → G.edgeSet := fun C ↦ ⟨s(tC C, u), htu C⟩
    let col2 : Cyc → Fin d := fun C ↦ h.get v (zC C) (hvz C)
    have hcol2_inj : Function.Injective col2 := fun C₁ C₂ heq ↦ by
      apply Subtype.ext
      rw [hC_eq C₁, hC_eq C₂]
      exact eq_of_isTwoColoredFourCycle_of_second_color_eq hprop (hc2 C₁) (hc2 C₂) heq
    have hcol2_ne : ∀ C : Cyc, col2 C ≠ h e₀ := fun C heq ↦
      hne C ((EdgeLabeling.get_eq h u v huv).trans heq.symm)
    have he_vz_inj : Function.Injective e_vz := fun C₁ C₂ heq ↦ by
      apply Subtype.ext
      have hne_e : (e_vz C₁ : Sym2 V) ≠ (e₀ : Sym2 V) := by
        intro hpair
        have huz : u ∈ (e_vz C₁ : Sym2 V) := hpair ▸ Sym2.mem_mk_left u v
        simp only [e_vz, Sym2.mem_iff] at huz
        exact huz.elim (hspec C₁).1 (hspec C₁).2.1
      exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop hne_e
        (Sym2.mem_mk_right u v) (Sym2.mem_mk_left v (zC C₁)) (hCyc_mem C₁) (hCyc_mem C₂)
        (by rw [hC_eq C₁]; simp [e_vz]) (by rw [congrArg Subtype.val heq, hC_eq C₂]; simp [e_vz])
    have he_tu_inj : Function.Injective e_tu := fun C₁ C₂ heq ↦ by
      apply Subtype.ext
      have hne_e : (e_tu C₁ : Sym2 V) ≠ (e₀ : Sym2 V) := by
        intro hpair
        have hv_mem : v ∈ (e_tu C₁ : Sym2 V) := hpair ▸ Sym2.mem_mk_right u v
        simp only [e_tu, Sym2.mem_iff] at hv_mem
        exact hv_mem.elim (hspec C₁).2.2.2.2.1 (hspec C₁).1.symm
      exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop hne_e
        (Sym2.mem_mk_left u v) (Sym2.mem_mk_right (tC C₁) u) (hCyc_mem C₁) (hCyc_mem C₂)
        (by rw [hC_eq C₁]; simp [e_tu]) (by rw [congrArg Subtype.val heq, hC_eq C₂]; simp [e_tu])
    have hallow_iff : ∀ (ρ : Equiv.Perm (Fin d)) (C : Cyc),
        IsAllowedCycle G L (h.compRight ρ) C.1 ↔
          ρ (col2 C) ∉ L e₀ ∧ ρ (col2 C) ∉ L (e_zt C) ∧
            ρ (h e₀) ∉ L (e_vz C) ∧ ρ (h e₀) ∉ L (e_tu C) := by
      intro ρ C
      have hprop' := hprop.compRight_of_injective ρ.injective
      have hiff := isAllowedCycle_rooted_iff (L := L) hprop'
        (hspec C).1 (hspec C).2.1 (hspec C).2.2.1 (hspec C).2.2.2.1
        (hspec C).2.2.2.2.1 (hspec C).2.2.2.2.2.1 huv (hvz C) (hzt C) (htu C)
        (by simp [EdgeLabeling.compRight_get, hc1 C])
        (by simp [EdgeLabeling.compRight_get, hc2 C])
        (by simp [EdgeLabeling.compRight_get, ρ.injective.ne (hne C)])
      rw [← hC_eq C] at hiff
      simpa [EdgeLabeling.compRight_get, EdgeLabeling.get_eq, e₀, e_zt, e_vz, e_tu, col2]
        using hiff
    have hcard_Cyc : Fintype.card Cyc = s - 1 := by rw [Fintype.card_coe, hC₀_card]
    have hinc_bound : ∀ (w : V) (f : Cyc → G.edgeSet), Function.Injective f →
        (∀ C : Cyc, w ∈ (f C : Sym2 V)) → ∀ (c' : Fin d),
        ((Finset.univ.filter fun C : Cyc ↦ c' ∈ L (f C)).card : ℝ) ≤ β * s := by
      intro w f hf_inj hw_mem c'
      let src := Finset.univ.filter fun C : Cyc ↦ c' ∈ L (f C)
      let tgt : Finset G.edgeSet := Finset.univ.filter fun e' : G.edgeSet ↦
        w ∈ (e' : Sym2 V) ∧ c' ∈ L e'
      have himg_sub : src.image f ⊆ tgt := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨C, hC, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_mem C, (Finset.mem_filter.mp hC).2⟩
      have hle_nat : src.card ≤ tgt.card := by
        rw [← Finset.card_image_of_injective src hf_inj]
        exact Finset.card_le_card himg_sub
      have hncard_tgt : tgt.card =
          Set.ncard {e' : G.edgeSet | w ∈ (e' : Sym2 V) ∧ c' ∈ L e'} := by
        have hset : (tgt : Set G.edgeSet) =
            {e' : G.edgeSet | w ∈ (e' : Sym2 V) ∧ c' ∈ L e'} := by ext e'; simp [tgt]
        rw [← Set.ncard_coe_finset, hset]
      exact (Nat.cast_le.mpr (hle_nat.trans_eq hncard_tgt)).trans (hL2 w c')
    have hbad_sub : bad ⊆ (Finset.univ : Finset (Fin d)).biUnion fun c' ↦
        ((Finset.univ : Finset Cyc).powersetCard k).biUnion fun S_cyc ↦
          Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
            ρ (h e₀) = c' ∧ ∀ C ∈ S_cyc, ρ (col2 C) ∈ L e₀ ∪ L (e_zt C) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      let A_fin : Finset Cyc :=
        Finset.univ.filter fun C : Cyc ↦ IsAllowedCycle G L (h.compRight ρ) C.1
      have hA_le : (A_fin.card : ℝ) ≤ (1 - τ) * (s : ℝ) - 1 := by
        have hfin_allow : (allowedCyclesContaining G L (h.compRight ρ) e₀).Finite :=
          (finite_twoColoredFourCyclesContaining
            (hprop.compRight_of_injective ρ.injective) e₀).subset
            (allowedCyclesContaining_subset_twoColoredFourCyclesContaining _ _ _ _)
        have hsub_set : (A_fin.image Subtype.val : Finset (Set (Sym2 V))) ⊆
            hfin_allow.toFinset := by
          intro C_val hC_val
          rcases Finset.mem_image.mp hC_val with ⟨C, hCA, rfl⟩
          rw [Set.Finite.mem_toFinset, mem_allowedCyclesContaining_iff]
          exact ⟨(Finset.mem_filter.mp hCA).2,
            (mem_twoColoredFourCyclesContaining_iff.mp (hCyc_mem C)).2⟩
        have hle_nat : A_fin.card ≤ (allowedCyclesContaining G L (h.compRight ρ) e₀).ncard := by
          have h1 := (Finset.card_image_of_injective A_fin Subtype.val_injective).symm.trans_le
            (Finset.card_le_card hsub_set)
          rwa [← Set.ncard_coe_finset hfin_allow.toFinset, Set.Finite.coe_toFinset] at h1
        exact (Nat.cast_le.mpr hle_nat).trans hρ.2
      let Fail : Finset Cyc := Finset.univ \ A_fin
      have hFail_card : (Fail.card : ℝ) ≥ τ * (s : ℝ) := by
        have hsum : Fail.card + A_fin.card = s - 1 := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
            hcard_Cyc]
        have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs_pos, Nat.cast_one]
        have hsum_r : (Fail.card : ℝ) + (A_fin.card : ℝ) = (s : ℝ) - 1 := by
          rw [← hs1]; exact_mod_cast hsum
        linarith
      let Fail1_vz : Finset Cyc := Finset.univ.filter fun C : Cyc ↦ ρ (h e₀) ∈ L (e_vz C)
      let Fail1_tu : Finset Cyc := Finset.univ.filter fun C : Cyc ↦ ρ (h e₀) ∈ L (e_tu C)
      let Fail1 : Finset Cyc := Fail1_vz ∪ Fail1_tu
      have hFail1_vz := hinc_bound v e_vz he_vz_inj (fun C ↦ Sym2.mem_mk_left v (zC C)) (ρ (h e₀))
      have hFail1_tu :=
        hinc_bound u e_tu he_tu_inj (fun C ↦ Sym2.mem_mk_right (tC C) u) (ρ (h e₀))
      have hFail1_card : (Fail1.card : ℝ) ≤ 2 * β * s := by
        have hle : (Fail1.card : ℝ) ≤ (Fail1_vz.card : ℝ) + (Fail1_tu.card : ℝ) := by
          exact_mod_cast Finset.card_union_le Fail1_vz Fail1_tu
        linarith
      let Fail2 : Finset Cyc := Fail \ Fail1
      have hFail2_real : (τ - 2 * β) * (s : ℝ) ≤ (Fail2.card : ℝ) := by
        have hsub_union : Fail ⊆ Fail2 ∪ Fail1 := fun C hC ↦
          if hm : C ∈ Fail1 then Finset.mem_union_right _ hm
          else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hC, hm⟩)
        have hle : (Fail.card : ℝ) ≤ (Fail2.card : ℝ) + (Fail1.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
        linarith
      obtain ⟨S_cyc, hS_sub, hS_card⟩ :=
        Finset.exists_subset_card_eq (Nat.ceil_le.mpr hFail2_real)
      refine Finset.mem_biUnion.mpr ⟨ρ (h e₀), Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨S_cyc, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun C hC ↦ ?_⟩⟩⟩
      have hC_Fail := (Finset.mem_sdiff.mp (hS_sub hC)).1
      have hC_not_Fail1 := (Finset.mem_sdiff.mp (hS_sub hC)).2
      have hnot_allow : ¬ IsAllowedCycle G L (h.compRight ρ) C.1 := fun ha ↦
        (Finset.mem_sdiff.mp hC_Fail).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      have hnot_vz : ρ (h e₀) ∉ L (e_vz C) := fun hm ↦
        hC_not_Fail1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
      have hnot_tu : ρ (h e₀) ∉ L (e_tu C) := fun hm ↦
        hC_not_Fail1 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
      rw [hallow_iff ρ C] at hnot_allow
      by_contra hnot_mem
      rw [Finset.mem_union] at hnot_mem
      push Not at hnot_mem
      exact hnot_allow ⟨hnot_mem.1, hnot_mem.2, hnot_vz, hnot_tu⟩
    have hinner : ∀ (c' : Fin d) (S_cyc : Finset Cyc),
        S_cyc ∈ (Finset.univ : Finset Cyc).powersetCard k →
        (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
          ρ (h e₀) = c' ∧ ∀ C ∈ S_cyc, ρ (col2 C) ∈ L e₀ ∪ L (e_zt C)).card ≤
          (2 * B) ^ k * (d - 1 - k)! := by
      intro c' S_cyc hS_cyc
      rw [Finset.mem_powersetCard] at hS_cyc
      let S_col : Finset (Fin d) := insert (h e₀) (S_cyc.image col2)
      have hnot_mem : h e₀ ∉ S_cyc.image col2 := fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨C, _, heq⟩
        exact hcol2_ne C heq
      have hS_col_card : S_col.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hnot_mem,
          Finset.card_image_of_injective S_cyc hcol2_inj, hS_cyc.2]
      let F : Fin d → Finset (Fin d) := fun c ↦
        if c = h e₀ then {c'}
        else if hc : ∃ C ∈ S_cyc, col2 C = c then L e₀ ∪ L (e_zt (Classical.choose hc))
        else ∅
      have hfilt_sub : (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
          ρ (h e₀) = c' ∧ ∀ C ∈ S_cyc, ρ (col2 C) ∈ L e₀ ∪ L (e_zt C)) ⊆
          Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ∀ c ∈ S_col, ρ c ∈ F c := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ ⊢
        refine ⟨Finset.mem_univ _, fun c hc ↦ ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hc_img
        · simp [F, hρ.2.1]
        · rcases Finset.mem_image.mp hc_img with ⟨C, hC, rfl⟩
          dsimp only [F]
          split_ifs with h1 h2
          · exact absurd h1 (hcol2_ne C)
          · rw [hcol2_inj (Classical.choose_spec h2).2]
            exact hρ.2.2 C hC
          · exact absurd ⟨C, hC, rfl⟩ h2
      have hprod_le : ∏ c ∈ S_col, (F c).card ≤ (2 * B) ^ k := by
        rw [Finset.prod_insert hnot_mem]
        have hF_head : (F (h e₀)).card = 1 := by simp [F]
        have hF_tail : ∀ c ∈ S_cyc.image col2, (F c).card ≤ 2 * B := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨C, hC, rfl⟩
          dsimp only [F]
          split_ifs with h1 h2
          · exact absurd h1 (hcol2_ne C)
          · have hcard1 : (L e₀).card ≤ B := Nat.le_floor (hL1 e₀)
            have hcard2 : (L (e_zt (Classical.choose h2))).card ≤ B := Nat.le_floor (hL1 _)
            exact (Finset.card_union_le _ _).trans (by omega)
          · exact Nat.zero_le _
        have hprod_tail := Finset.prod_le_pow_card (S_cyc.image col2)
          (fun c ↦ (F c).card) (2 * B) hF_tail
        rw [Finset.card_image_of_injective S_cyc hcol2_inj, hS_cyc.2] at hprod_tail
        rw [hF_head, one_mul]
        exact hprod_tail
      have hperm := (Finset.card_le_card hfilt_sub).trans
        (card_perm_filter_forall_mem_le_prod S_col F)
      rw [hS_col_card, show d - (k + 1) = d - 1 - k by omega] at hperm
      exact hperm.trans (Nat.mul_le_mul_right _ hprod_le)
    have hcard_nat : bad.card ≤ d * ((s - 1).choose k * ((2 * B) ^ k * (d - 1 - k)!)) := by
      refine (Finset.card_le_card hbad_sub).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ c' : Fin d, (((Finset.univ : Finset Cyc).powersetCard k).biUnion fun S_cyc ↦
              Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
                ρ (h e₀) = c' ∧ ∀ C ∈ S_cyc, ρ (col2 C) ∈ L e₀ ∪ L (e_zt C)).card
          ≤ ∑ _ : Fin d, ((s - 1).choose k * ((2 * B) ^ k * (d - 1 - k)!)) := by
            refine Finset.sum_le_sum fun c' _ ↦ Finset.card_biUnion_le.trans ?_
            calc ∑ S_cyc ∈ (Finset.univ : Finset Cyc).powersetCard k,
                    (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦
                      ρ (h e₀) = c' ∧ ∀ C ∈ S_cyc, ρ (col2 C) ∈ L e₀ ∪ L (e_zt C)).card
                ≤ ∑ _ ∈ (Finset.univ : Finset Cyc).powersetCard k,
                    ((2 * B) ^ k * (d - 1 - k)!) :=
                  Finset.sum_le_sum fun S_cyc hS ↦ hinner c' S_cyc hS
              _ = (s - 1).choose k * ((2 * B) ^ k * (d - 1 - k)!) := by
                  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
                    Finset.card_univ, hcard_Cyc]
        _ = d * ((s - 1).choose k * ((2 * B) ^ k * (d - 1 - k)!)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
    have hchoose_le : (s - 1).choose k ≤ (d - 1).choose k := Nat.choose_le_choose k (by omega)
    have hd_pos : 0 < d := by omega
    have hcard_nat2 : bad.card ≤ d * ((d - 1).choose k * (d - 1 - k)!) * (2 * B) ^ k := by
      calc bad.card
          ≤ d * ((s - 1).choose k * ((2 * B) ^ k * (d - 1 - k)!)) := hcard_nat
        _ ≤ d * ((d - 1).choose k * ((2 * B) ^ k * (d - 1 - k)!)) := by gcongr
        _ = d * ((d - 1).choose k * (d - 1 - k)!) * (2 * B) ^ k := by ring
    have hcast : (bad.card : ℝ) ≤
        (d : ℝ) * (((d - 1).choose k * (d - 1 - k)! : ℕ) : ℝ) * (2 * (B : ℝ)) ^ k := by
      exact_mod_cast hcard_nat2
    have hdiv : (d : ℝ) * (((d - 1).choose k * (d - 1 - k)! : ℕ) : ℝ) * (2 * (B : ℝ)) ^ k ≤
        (d : ℝ) * (((d - 1)! : ℝ) / (k ! : ℝ)) * (2 * (B : ℝ)) ^ k := by
      have h1 := choose_mul_factorial_le_div (d - 1) k
      gcongr
    have hfact_d : (d : ℝ) * ((d - 1)! : ℝ) = (d ! : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred hd_pos.ne'
    have hEq : (d : ℝ) * (((d - 1)! : ℝ) / (k ! : ℝ)) * (2 * (B : ℝ)) ^ k =
        (d ! : ℝ) * (2 * (B : ℝ)) ^ k / (k ! : ℝ) := by
      calc (d : ℝ) * (((d - 1)! : ℝ) / (k ! : ℝ)) * (2 * (B : ℝ)) ^ k
          = ((d : ℝ) * ((d - 1)! : ℝ)) * (2 * (B : ℝ)) ^ k / (k ! : ℝ) := by ring
        _ = (d ! : ℝ) * (2 * (B : ℝ)) ^ k / (k ! : ℝ) := by rw [hfact_d]
    change (bad.card : ℝ) ≤ (d ! : ℝ) * (2 * (B : ℝ)) ^ k / (k ! : ℝ)
    exact hcast.trans (hdiv.trans_eq hEq)

/-- Sharp repaired Lemma 2.1: given a standard $(d, s)$-edge coloring $h$ and
a $\beta$-sparse list assignment $L$ satisfying the probabilistic condition `hineq`, there
exists a color permutation $\rho$ such that $h \circ \rho$ satisfies conditions $(a), (b)$ and
the sharp repaired condition $(c)$ (`(1 - τ) * s - 1 < |allowed(e)|`). -/
theorem lemma1 {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {β γ τ : ℝ} (hβ_nonneg : 0 ≤ β) (hγ_pos : 0 < γ) (_hγ_lt : γ < 1)
    (hτ_pos : 0 < τ) (_hτ_lt : τ < 1) (hβγ : β ≤ γ) (hτβ : 2 * β < τ)
    {L : G.edgeSet → Finset (Fin d)} (hL : IsBetaSparse G d s h β L)
    (hineq : (Fintype.card V : ℝ) * (Real.exp 1 * β / γ) ^ (γ * s) +
      ((Fintype.card V : ℝ) * d / 2) *
        (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * s) < 1) :
    ∃ ρ : Equiv.Perm (Fin d), SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ) := by
  classical
  obtain ⟨hreg, hs_le, hprop, hcyc⟩ := isStandardColoring_iff.mp hG
  obtain ⟨hL1, -, -⟩ := isBetaSparse_iff.mp hL
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    refine ⟨1, satisfiesPermutedConditions_iff.mpr
      ⟨hprop.compRight_of_injective (Equiv.injective (1 : Equiv.Perm (Fin d))), ?_, ?_, ?_⟩⟩
    · intro e₀; exact isEmptyElim e₀.1.out.1
    · intro u; exact isEmptyElim u
    · intro e; exact isEmptyElim e.1.out.1
  | inr hne =>
    have hs_pos : 0 < s := by
      by_contra! hs0
      have hs_eq : s = 0 := by omega
      have hcard_ge : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
      have hsecond_nonneg : 0 ≤ ((Fintype.card V : ℝ) * d / 2) *
          (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * (s : ℝ)) := by
        have h1 : 0 ≤ (Fintype.card V : ℝ) * d / 2 := by positivity
        have h2 : 0 ≤ (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * (s : ℝ)) :=
          Real.rpow_nonneg (div_nonneg (by positivity) (sub_pos.mpr hτβ).le) _
        exact mul_nonneg h1 h2
      simp only [hs_eq, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at hineq hsecond_nonneg
      linarith
    have hd_pos : 0 < d := lt_of_lt_of_le hs_pos hs_le
    rcases eq_or_lt_of_le hβ_nonneg with rfl | hβ_pos
    · have hL_empty : ∀ e : G.edgeSet, L e = ∅ := fun e ↦ by
        rw [← Finset.card_eq_zero]
        have h0 := hL1 e
        rw [zero_mul] at h0
        exact Nat.le_zero.mp (Nat.cast_le.mp (show ((L e).card : ℝ) ≤ (0 : ℕ) by simpa using h0))
      refine ⟨1, satisfiesPermutedConditions_iff.mpr
        ⟨hprop.compRight_of_injective (Equiv.injective (1 : Equiv.Perm (Fin d))),
          satisfies_cond_a_compRight hG hβγ hL 1, fun u ↦ ?_, fun e ↦ ?_⟩⟩
      · have hEmpty : {e : G.edgeSet |
            u ∈ (e : Sym2 V) ∧ IsConflictEdge L (h.compRight (1 : Equiv.Perm (Fin d))) e} =
            ∅ := by
          ext e
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hconf
          rw [isConflictEdge_iff, hL_empty e] at hconf
          exact Finset.notMem_empty _ hconf
        rw [hEmpty, Set.ncard_empty, Nat.cast_zero]
        exact mul_nonneg hγ_pos.le (Nat.cast_nonneg s)
      · have hsub : twoColoredFourCyclesContaining G h e ⊆
            allowedCyclesContaining G L (h.compRight (1 : Equiv.Perm (Fin d))) e := by
          intro C hC
          rw [mem_twoColoredFourCyclesContaining_iff] at hC
          rw [mem_allowedCyclesContaining_iff]
          have hC1 : IsTwoColoredFourCycle G (h.compRight (1 : Equiv.Perm (Fin d))) C :=
            hC.1.compRight_of_injective (Equiv.injective (1 : Equiv.Perm (Fin d)))
          refine ⟨isAllowedCycle_iff.mpr ⟨hC1, hC1.isProperEdgeColoring_swapCycle
              (hprop.compRight_of_injective (Equiv.injective (1 : Equiv.Perm (Fin d)))),
              fun e' _ hconf ↦ ?_⟩, hC.2⟩
          rw [isConflictEdge_iff, hL_empty e'] at hconf
          exact Finset.notMem_empty _ hconf
        have hfin :
            (allowedCyclesContaining G L (h.compRight (1 : Equiv.Perm (Fin d))) e).Finite :=
          (finite_twoColoredFourCyclesContaining
            (hprop.compRight_of_injective (Equiv.injective (1 : Equiv.Perm (Fin d)))) e).subset
            (allowedCyclesContaining_subset_twoColoredFourCyclesContaining _ _ _ _)
        have hncard_le := Set.ncard_le_ncard hsub hfin
        have hs_le_r : (s : ℝ) - 1 ≤
            (allowedCyclesContaining G L (h.compRight (1 : Equiv.Perm (Fin d))) e).ncard := by
          have hs_nat := hcyc e
          have h1 : s - 1 ≤
              (allowedCyclesContaining G L (h.compRight (1 : Equiv.Perm (Fin d))) e).ncard :=
            (Nat.sub_le_of_le_add hs_nat).trans hncard_le
          have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
            rw [Nat.cast_sub hs_pos, Nat.cast_one]
          rw [← hs1]
          exact_mod_cast h1
        have hτs_pos : 0 < τ * (s : ℝ) := mul_pos hτ_pos (Nat.cast_pos.mpr hs_pos)
        linarith
    · have hV_ge : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
      have he_card_eq : 2 * Fintype.card G.edgeSet = Fintype.card V * d :=
        two_mul_card_edgeSet_eq hreg
      have hedge_ne : G.edgeSet.Nonempty := edgeSet_nonempty_of_isRegularOfDegree hreg hd_pos
      have hedge_pos : 1 ≤ Fintype.card G.edgeSet := by
        obtain ⟨e_val, he_val⟩ := hedge_ne
        exact Fintype.card_pos_iff.mpr ⟨⟨e_val, he_val⟩⟩
      have hedge_real_eq : (Fintype.card G.edgeSet : ℝ) = (Fintype.card V : ℝ) * d / 2 := by
        have hcast : (2 : ℝ) * (Fintype.card G.edgeSet : ℝ) = (Fintype.card V : ℝ) * d := by
          exact_mod_cast he_card_eq
        linarith
      have hedge_ge_one : (1 : ℝ) ≤ (Fintype.card V : ℝ) * d / 2 := by
        rw [← hedge_real_eq]
        exact_mod_cast hedge_pos
      have hterm1_pos : 0 < Real.exp 1 * β / γ := by positivity
      have hterm2_pos : 0 < 2 * Real.exp 1 * β / (τ - 2 * β) :=
        div_pos (by positivity) (sub_pos.mpr hτβ)
      have hpow1_nonneg : 0 ≤ (Fintype.card V : ℝ) * (Real.exp 1 * β / γ) ^ (γ * s) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hterm1_pos.le _)
      have hpow2_nonneg : 0 ≤ ((Fintype.card V : ℝ) * d / 2) *
          (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * s) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hterm2_pos.le _)
      have hbase1_lt : Real.exp 1 * β / γ < 1 :=
        rpow_base_lt_one_of_mul_rpow_lt_one hV_ge
          (mul_pos hγ_pos (Nat.cast_pos.mpr hs_pos)) (by linarith)
      have hbase2_lt : 2 * Real.exp 1 * β / (τ - 2 * β) < 1 :=
        rpow_base_lt_one_of_mul_rpow_lt_one hedge_ge_one
          (mul_pos (sub_pos.mpr hτβ) (Nat.cast_pos.mpr hs_pos)) (by linarith)
      let badB : V → Finset (Equiv.Perm (Fin d)) := fun u ↦
        Finset.univ.filter fun ρ ↦
          γ * (s : ℝ) < (Set.ncard {e : G.edgeSet |
            u ∈ (e : Sym2 V) ∧ IsConflictEdge L (h.compRight ρ) e} : ℝ)
      let badC : G.edgeSet → Finset (Equiv.Perm (Fin d)) := fun e ↦
        Finset.univ.filter fun ρ ↦
          ((allowedCyclesContaining G L (h.compRight ρ) e).ncard : ℝ) ≤ (1 - τ) * (s : ℝ) - 1
      let bad : Finset (Equiv.Perm (Fin d)) :=
        (Finset.univ.biUnion badB) ∪ (Finset.univ.biUnion badC)
      have hbadB_real : ((Finset.univ.biUnion badB).card : ℝ) ≤
          (d ! : ℝ) * ((Fintype.card V : ℝ) * (Real.exp 1 * β / γ) ^ (γ * s)) := by
        have h1 : ((Finset.univ.biUnion badB).card : ℝ) ≤ ∑ u : V, ((badB u).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h2 : ∑ u : V, ((badB u).card : ℝ) ≤
            ∑ _u : V, (d ! : ℝ) * (Real.exp 1 * β / γ) ^ (γ * s) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hbu := card_badB_le hG hγ_pos hL u
          have hexp := exp_bound_common (k := Nat.floor (γ * s) + 1) hβ_pos hγ_pos hs_pos
            (Nat.add_pos_right _ zero_lt_one) (Nat.cast_nonneg _)
            (Nat.floor_le (mul_nonneg hβ_pos.le (Nat.cast_nonneg s)))
            (by rw [Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one (γ * s)).le)
            hbase1_lt
          calc ((badB u).card : ℝ)
              ≤ (d ! : ℝ) * (((Nat.floor (β * s) : ℝ) ^ (Nat.floor (γ * s) + 1)) /
                  ((Nat.floor (γ * s) + 1)! : ℝ)) := by
                rw [← mul_div_assoc]; exact hbu
            _ ≤ (d ! : ℝ) * (Real.exp 1 * β / γ) ^ (γ * s) :=
                mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
        linarith
      have hbadC_real : ((Finset.univ.biUnion badC).card : ℝ) ≤
          (d ! : ℝ) * (((Fintype.card V : ℝ) * d / 2) *
            (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * s)) := by
        have h1 : ((Finset.univ.biUnion badC).card : ℝ) ≤
            ∑ e : G.edgeSet, ((badC e).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h2 : ∑ e : G.edgeSet, ((badC e).card : ℝ) ≤
            ∑ _e : G.edgeSet, (d ! : ℝ) *
              (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * s) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hce := card_badC_le (τ := τ) hG hs_pos hL e
          have hk_pos : 0 < Nat.ceil ((τ - 2 * β) * s) :=
            Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr hτβ) (Nat.cast_pos.mpr hs_pos))
          have hnum_le : 2 * (Nat.floor (β * s) : ℝ) ≤ (2 * β) * s := by
            have := Nat.floor_le (mul_nonneg hβ_pos.le (Nat.cast_nonneg s))
            linarith
          have hbase_eq : Real.exp 1 * (2 * β) / (τ - 2 * β) =
              2 * Real.exp 1 * β / (τ - 2 * β) := by ring
          have hexp := exp_bound_common (by positivity : 0 < 2 * β) (sub_pos.mpr hτβ) hs_pos
            hk_pos (by positivity) hnum_le (Nat.le_ceil _) (hbase_eq ▸ hbase2_lt)
          rw [hbase_eq] at hexp
          calc ((badC e).card : ℝ)
              ≤ (d ! : ℝ) * (((2 * (Nat.floor (β * s) : ℝ)) ^ (Nat.ceil ((τ - 2 * β) * s))) /
                  ((Nat.ceil ((τ - 2 * β) * s))! : ℝ)) := by
                rw [← mul_div_assoc]; exact hce
            _ ≤ (d ! : ℝ) * (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * s) :=
                mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hedge_real_eq] at h2
        linarith
      have hbad_lt : (bad.card : ℝ) < (d ! : ℝ) := by
        have hle_union : (bad.card : ℝ) ≤
            ((Finset.univ.biUnion badB).card : ℝ) + ((Finset.univ.biUnion badC).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        have hfact_pos : (0 : ℝ) < (d ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
        calc (bad.card : ℝ)
            ≤ ((Finset.univ.biUnion badB).card : ℝ) + ((Finset.univ.biUnion badC).card : ℝ) :=
              hle_union
          _ ≤ (d ! : ℝ) * ((Fintype.card V : ℝ) * (Real.exp 1 * β / γ) ^ (γ * s)) +
                (d ! : ℝ) * (((Fintype.card V : ℝ) * d / 2) *
                  (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * s)) :=
              add_le_add hbadB_real hbadC_real
          _ = (d ! : ℝ) * ((Fintype.card V : ℝ) * (Real.exp 1 * β / γ) ^ (γ * s) +
                ((Fintype.card V : ℝ) * d / 2) *
                  (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * s)) := by ring
          _ < (d ! : ℝ) * 1 := mul_lt_mul_of_pos_left hineq hfact_pos
          _ = (d ! : ℝ) := mul_one _
      have hbad_card_lt : bad.card < (Finset.univ : Finset (Equiv.Perm (Fin d))).card := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        exact_mod_cast hbad_lt
      have hgood_ne : (Finset.univ \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      obtain ⟨ρ, hρ⟩ := hgood_ne
      rw [Finset.mem_sdiff] at hρ
      refine ⟨ρ, satisfiesPermutedConditions_iff.mpr
        ⟨hprop.compRight_of_injective ρ.injective,
          satisfies_cond_a_compRight hG hβγ hL ρ, fun u ↦ ?_, fun e ↦ ?_⟩⟩
      · have hm : ρ ∉ badB u := fun hm ↦
          hρ.2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hm⟩))
        simp only [badB, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
        exact hm
      · have hm : ρ ∉ badC e := fun hm ↦
          hρ.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hm⟩))
        simp only [badC, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
        exact hm

end LemmaOne

/-! ### Counterexample and disproof of literal Lemma 2.1(c) -/

section CounterexampleLiteral

/-- Concrete counterexample on $Q_{11}$ (`hypercubeGraph 11`) showing that literal condition (c)
of Lemma 2.1 (`(1 - τ) * s ≤ |allowed(e)|`) fails even for $L \equiv \emptyset$ with all
hypotheses of Lemma 2.1 satisfied, since every edge in a proper $11$-edge coloring belongs to at
most $10 < (1 - 2^{-7}) \cdot 11$ $2$-colored $4$-cycles. -/
theorem hypercube11_counterexample_lemma1_literal :
    let G := hypercubeGraph 11
    let L : G.edgeSet → Finset (Fin 11) := fun _ ↦ ∅
    let γ : ℝ := (2 : ℝ) ^ (-9 : ℤ)
    let τ : ℝ := (2 : ℝ) ^ (-7 : ℤ)
    let β : ℝ := (2 : ℝ) ^ (-11 : ℤ) * ((2 * (2 : ℝ) ^ 11) ^ (-(2 ^ 9 : ℝ) * 11 / 121))
    ∃ h : G.EdgeLabeling (Fin 11),
      IsStandardColoring G 11 11 h ∧
      0 ≤ β ∧ 0 < γ ∧ γ < 1 ∧ 0 < τ ∧ τ < 1 ∧ β ≤ γ ∧ 2 * β < τ ∧
      IsBetaSparse G 11 11 h β L ∧
      (Fintype.card (Fin 11 → Bool) : ℝ) * (Real.exp 1 * β / γ) ^ (γ * 11) +
        ((Fintype.card (Fin 11 → Bool) : ℝ) * 11 / 2) *
          (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * 11) < 1 ∧
      ∀ h' : G.EdgeLabeling (Fin 11),
        G.IsProperEdgeColoring h' →
        ¬ SatisfiesPermutedConditionsLiteral G 11 h γ τ L h' := by
  classical
  dsimp only
  set G := hypercubeGraph 11
  set L : G.edgeSet → Finset (Fin 11) := fun _ ↦ ∅
  set γ : ℝ := (2 : ℝ) ^ (-9 : ℤ)
  set τ : ℝ := (2 : ℝ) ^ (-7 : ℤ)
  set X : ℝ := (2 * (2 : ℝ) ^ 11) ^ (-(2 ^ 9 : ℝ) * 11 / 121)
  set β : ℝ := (2 : ℝ) ^ (-11 : ℤ) * X
  obtain ⟨h, hG⟩ := isDSEdgeColorable_iff.mp (hypercubeGraph_isDSEdgeColorable 11)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos (by norm_num) _
  have hX_lt : X < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hβ_nonneg : 0 ≤ β := by positivity
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hγ_lt : γ < 1 := by norm_num [γ]
  have hτ_pos : 0 < τ := by norm_num [τ]
  have hτ_lt : τ < 1 := by norm_num [τ]
  have hβ_lt_pow : β < (2 : ℝ) ^ (-11 : ℤ) := by
    have : β = (2 : ℝ) ^ (-11 : ℤ) * X := rfl
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-11 : ℤ) by norm_num]
  have hβγ : β ≤ γ := by
    have : (2 : ℝ) ^ (-11 : ℤ) ≤ γ := by norm_num [γ]
    linarith
  have hτβ : 2 * β < τ := by
    have : 2 * (2 : ℝ) ^ (-11 : ℤ) < τ := by norm_num [τ]
    linarith
  have hL : IsBetaSparse G 11 11 h β L := isBetaSparse_iff.mpr ⟨
    fun e ↦ by
      have h0 : (L e).card = 0 := Finset.card_empty
      rw [h0, Nat.cast_zero]
      positivity,
    fun v c ↦ by
      have hE : {e : G.edgeSet | v ∈ (e : Sym2 _) ∧ c ∈ L e} = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he ↦ Finset.notMem_empty c he.2
      rw [hE, Set.ncard_empty, Nat.cast_zero]
      positivity,
    fun e₀ M _ c ↦ by
      have hE : {e : G.edgeSet |
          (e : Sym2 _) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧ c ∈ L e} = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he ↦ Finset.notMem_empty c he.2
      rw [hE, Set.ncard_empty, Nat.cast_zero]
      positivity⟩
  have hcardV : (Fintype.card (Fin 11 → Bool) : ℝ) = 2048 := by simp
  have hterm1 : (Fintype.card (Fin 11 → Bool) : ℝ) * (Real.exp 1 * β / γ) ^ (γ * 11) ≤ 1 / 2 := by
    let a₁ : ℝ := Real.exp 1 * (2 : ℝ) ^ (-11 : ℤ) / γ
    have ha₁_pos : 0 < a₁ := by positivity
    have ha₁_lt : a₁ < 1 := by
      have hexp := Real.exp_one_lt_three
      have hnum : a₁ = Real.exp 1 / 4 := by norm_num [a₁, γ]; ring
      linarith
    have hmul_eq : Real.exp 1 * β / γ = a₁ * X := by simp only [a₁, β]; ring
    have hX_pow : X ^ (γ * 11) = 1 / 4096 := by
      have hX_eq : X = (4096 : ℝ) ^ (-(2 ^ 9 : ℝ) * 11 / 121) := by dsimp [X]; norm_num
      rw [hX_eq, ← Real.rpow_mul (by norm_num)]
      have hexp_eq : (-(2 ^ 9 : ℝ) * 11 / 121) * (γ * 11) = -1 := by norm_num [γ]
      rw [hexp_eq, Real.rpow_neg_one]
      norm_num
    rw [hcardV, hmul_eq, Real.mul_rpow ha₁_pos.le hX_pos.le, hX_pow]
    have ha₁_pow : a₁ ^ (γ * 11) ≤ 1 := Real.rpow_le_one ha₁_pos.le ha₁_lt.le (by positivity)
    calc (2048 : ℝ) * (a₁ ^ (γ * 11) * (1 / 4096))
        ≤ 2048 * (1 * (1 / 4096)) := by gcongr
      _ = 1 / 2 := by norm_num
  have hterm2 : ((Fintype.card (Fin 11 → Bool) : ℝ) * 11 / 2) *
      (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * 11) < 1 / 2 := by
    have hsub_gt : (7 : ℝ) / 1024 < τ - 2 * β := by
      have h1 : 2 * β < 1 / 1024 := by
        have hlt : β < 1 / 2048 := hβ_lt_pow.trans_eq (by norm_num)
        linarith
      have h2 : τ = 8 / 1024 := by norm_num [τ]
      linarith
    have hsub_pos : 0 < τ - 2 * β := by linarith
    let a₂ : ℝ := 2 * Real.exp 1 * (2 : ℝ) ^ (-11 : ℤ) / (τ - 2 * β)
    have ha₂_pos : 0 < a₂ := by positivity
    have ha₂_lt : a₂ < 1 := by
      have hexp := Real.exp_one_lt_three
      have hnum : 2 * Real.exp 1 * (2 : ℝ) ^ (-11 : ℤ) < 3 / 1024 := by
        have hpow : (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 := by norm_num
        rw [hpow]; linarith
      rw [div_lt_one hsub_pos]
      calc 2 * Real.exp 1 * (2 : ℝ) ^ (-11 : ℤ)
          < 3 / 1024 := hnum
        _ < 7 / 1024 := by norm_num
        _ < τ - 2 * β := hsub_gt
    have hmul_eq : 2 * Real.exp 1 * β / (τ - 2 * β) = a₂ * X := by simp only [a₂, β]; ring
    have ha₂_pow : a₂ ^ ((τ - 2 * β) * 11) ≤ 1 :=
      Real.rpow_le_one ha₂_pos.le ha₂_lt.le (by positivity)
    have hX_pow1 : X ^ ((τ - 2 * β) * 11) ≤ X ^ ((77 : ℝ) / 1024) :=
      Real.rpow_le_rpow_of_exponent_ge hX_pos hX_lt.le (by linarith)
    have hX_pow2 : X ^ ((77 : ℝ) / 1024) ≤ (4096 ^ 3 : ℝ)⁻¹ := by
      have hX_eq : X = (4096 : ℝ) ^ (-(2 ^ 9 : ℝ) * 11 / 121) := by dsimp [X]; norm_num
      rw [hX_eq, ← Real.rpow_mul (by norm_num)]
      have hexp_eq : (-(2 ^ 9 : ℝ) * 11 / 121) * ((77 : ℝ) / 1024) = -7 / 2 := by norm_num
      rw [hexp_eq]
      have hle : (4096 : ℝ) ^ (-7 / 2 : ℝ) ≤ (4096 : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hneg3 : (4096 : ℝ) ^ (-3 : ℝ) = (4096 ^ 3 : ℝ)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
      exact hle.trans_eq hneg3
    have hX_pow : X ^ ((τ - 2 * β) * 11) ≤ (4096 ^ 3 : ℝ)⁻¹ := hX_pow1.trans hX_pow2
    have hprod_le : (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * 11) ≤
        (4096 ^ 3 : ℝ)⁻¹ := by
      rw [hmul_eq, Real.mul_rpow ha₂_pos.le hX_pos.le]
      have hX_nonneg : 0 ≤ X ^ ((τ - 2 * β) * 11) := Real.rpow_nonneg hX_pos.le _
      calc a₂ ^ ((τ - 2 * β) * 11) * X ^ ((τ - 2 * β) * 11)
          ≤ 1 * X ^ ((τ - 2 * β) * 11) := mul_le_mul_of_nonneg_right ha₂_pow hX_nonneg
        _ = X ^ ((τ - 2 * β) * 11) := one_mul _
        _ ≤ (4096 ^ 3 : ℝ)⁻¹ := hX_pow
    rw [hcardV]
    have hfinal : (2048 * 11 / 2 : ℝ) * (4096 ^ 3 : ℝ)⁻¹ < 1 / 2 := by norm_num
    nlinarith
  refine ⟨h, hG, hβ_nonneg, hγ_pos, hγ_lt, hτ_pos, hτ_lt, hβγ, hτβ, hL,
    by linarith, fun h' hprop' hLit ↦ ?_⟩
  have hcond_c := (satisfiesPermutedConditionsLiteral_iff.mp hLit).2.2.2
  have : Nonempty (Fin 11 → Bool) := ⟨fun _ ↦ false⟩
  obtain ⟨e_val, he⟩ :=
    edgeSet_nonempty_of_isRegularOfDegree (isRegularOfDegree_hypercubeGraph 11) (by omega)
  let e : G.edgeSet := ⟨e_val, he⟩
  have hallow_le : (allowedCyclesContaining G L h' e).ncard ≤
      (twoColoredFourCyclesContaining G h' e).ncard :=
    Set.ncard_le_ncard (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e)
      (finite_twoColoredFourCyclesContaining hprop' e)
  have htwo_le : (twoColoredFourCyclesContaining G h' e).ncard ≤ 10 := by
    have hle := ncard_twoColoredFourCyclesContaining_le hprop' e
    rw [Fintype.card_fin] at hle
    exact hle
  have hle10 : ((allowedCyclesContaining G L h' e).ncard : ℝ) ≤ 10 := by
    exact_mod_cast (hallow_le.trans htwo_le)
  have hge := hcond_c e
  norm_num [τ] at hge
  linarith

/-- Formal disproof of the literal statement of Lemma 2.1 with condition (c) written as
`(1 - τ) * s ≤ |allowed(e)|` (`SatisfiesPermutedConditionsLiteral`). -/
theorem not_lemma1_literal :
    ¬ (∀ {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
        {d s : ℕ} {h : G.EdgeLabeling (Fin d)}, IsStandardColoring G d s h →
        ∀ {β γ τ : ℝ}, 0 ≤ β → 0 < γ → γ < 1 → 0 < τ → τ < 1 → β ≤ γ → 2 * β < τ →
        ∀ {L : G.edgeSet → Finset (Fin d)}, IsBetaSparse G d s h β L →
        (Fintype.card V : ℝ) * (Real.exp 1 * β / γ) ^ (γ * s) +
          ((Fintype.card V : ℝ) * d / 2) *
            (2 * Real.exp 1 * β / (τ - 2 * β)) ^ ((τ - 2 * β) * s) < 1 →
        ∃ ρ : Equiv.Perm (Fin d),
          SatisfiesPermutedConditionsLiteral G s h γ τ L (h.compRight ρ)) := by
  intro H
  obtain ⟨h, hG, hβ_nonneg, hγ_pos, hγ_lt, hτ_pos, hτ_lt, hβγ, hτβ, hL, hineq, hno⟩ :=
    hypercube11_counterexample_lemma1_literal
  obtain ⟨ρ, hLit⟩ := H hG hβ_nonneg hγ_pos hγ_lt hτ_pos hτ_lt hβγ hτβ hL hineq
  have hprop' := (satisfiesPermutedConditionsLiteral_iff.mp hLit).1
  exact hno (h.compRight ρ) hprop' hLit

end CounterexampleLiteral

end Papers.arxiv_1904_07728
