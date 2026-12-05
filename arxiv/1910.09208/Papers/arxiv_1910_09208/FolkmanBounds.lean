module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1910_09208.PackagedContainer
public import Papers.arxiv_1910_09208.ProbIneq
public import Papers.arxiv_1910_09208.RamseySupersat

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Upper Bounds on Multicolor Folkman Numbers

This module formalizes the container-theoretic upper bound on edge-Folkman numbers for cliques
from Sections 1.3 and 8.1 of Balogh and Samotij, *An efficient container lemma*
(`arXiv:1910.09208v2`):

1. **Folkman hypergraph and uncovered edge sets**: `FolkmanVert`, `folkmanHypergraph` (the
   `n.choose 2`-uniform hypergraph on `{e : Sym2 (Fin N) // ¬ e.IsDiag} × Fin k` encoding
   monochromatic `n`-cliques in `k` colors), `folkmanUncovered` (`X(C)`), and compatibility of
   non-Ramsey subgraphs of `K_N` with independent-set containers.
2. **Container lemma for Folkman numbers** (Lemma 8.2):
   `lemma_containers_for_folkman`, combining `thm_main_packaged_uniformHypergraph` and
   `lemma_supersaturation_ramsey` to cover all strong independent sets of `folkmanHypergraph N n k`
   by at most `exp(p * N^2 / (256 * R^2))` containers `C` each satisfying
   `(N / (4 * R))^2 ≤ #(folkmanUncovered C)`.
3. **Probabilistic alteration and main Folkman bound** (Theorem 1.4): sampling `G(N, p)`
   via `setBer`, bounding expected `(n + 1)`-clique counts with Markov's inequality and container
   compatibility probabilities with `lemma_binomial_tails`, deleting one edge per `(n + 1)`-clique,
   deducing attainment (`exists_isFolkmanGraph_folkmanNumber`), and proving `thm_folkman_ramsey` and
   `thm_folkman` uniformly without small-`n` gaps.

## Main declarations

- `Papers.arxiv_1910_09208.FolkmanVert`: vertex type `{e : Sym2 (Fin N) // ¬ e.IsDiag} × Fin k`
  of the Folkman hypergraph.
- `Papers.arxiv_1910_09208.folkmanHypergraph`: `n.choose 2`-uniform hypergraph of monochromatic
  `K_n` copies in `K_N` across `k` colors.
- `Papers.arxiv_1910_09208.folkmanUncovered`: set `X(C)` of edges of `K_N` receiving no color in
  `C`.
- `Papers.arxiv_1910_09208.lemma_containers_for_folkman`: container family for independent sets
  of `folkmanHypergraph N n k` (Lemma 8.2).
- `Papers.arxiv_1910_09208.exists_isFolkmanGraph_folkmanNumber`: attainment of
  `folkmanNumber n k` for all `1 ≤ n` and `1 ≤ k`.
- `Papers.arxiv_1910_09208.thm_folkman_ramsey`, `Papers.arxiv_1910_09208.thm_folkman`:
  polynomial-in-`R(n; k)` and single-exponential upper bounds on `folkmanNumber n k`
  (Theorem 1.4).
- `Papers.arxiv_1910_09208.folkmanNumber_two_one`,
  `Papers.arxiv_1910_09208.thm_folkman_counterexample_k_eq_one`,
  `Papers.arxiv_1910_09208.ramseyNumber_pow_counterexample_k_eq_one`: exact boundary value
  `F(2; 1) = 2` and `k = 1` sharpness counterexamples.

## Source correspondence

Corresponds to `balogh2020.tex`
(`arXiv:1910.09208v2`):
- Section 8.1: `FolkmanVert`, `folkmanHypergraph`, `folkmanUncovered`,
  `exists_strongIndep_of_not_isEdgeRamsey`.
- Lemma 8.2: `lemma_containers_for_folkman`.
- Theorem 1.4: `exists_isFolkmanGraph_folkmanNumber`, `thm_folkman_ramsey`,
  `thm_folkman`.

## Formalization notes

In Theorem 1.4 (Section 1.3), the chain of inequalities
`F(n; k) ≤ (C k n R(n; k))^(21 n^2) ≤ exp(C k n^3 log k)` (together with the preceding remark
`R(n; k) ≤ k^(k n)`) is stated for all positive integers `n` and `k`. For `k = 1` and `n ≥ 2`,
`log 1 = 0` makes `exp(C * 1 * n^3 * log 1) = 1` and `1^(1 * n) = 1`, whereas
`F(n; 1) = R(n; 1) = n ≥ 2` (for instance `F(2; 1) = R(2; 1) = 2`). Here `thm_folkman_ramsey`
establishes the first inequality for all `1 ≤ n` and `1 ≤ k`, `thm_folkman` proves both
inequalities simultaneously with a single constant `C > 0` for all `1 ≤ n` (`1 ≤ k` for the first
bound and `2 ≤ k` for the exponential bound), and `folkmanNumber_two_one`,
`thm_folkman_counterexample_k_eq_one`, and `ramseyNumber_pow_counterexample_k_eq_one` record the
`k = 1, n = 2` boundary behavior.
-/

public section

namespace Papers.arxiv_1910_09208

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped Finset ProbabilityTheory

/-! ### 1. Off-Diagonal Edge Helpers and the Folkman Hypergraph -/

section FolkmanHypergraph

/-- Vertex type `{e : Sym2 (Fin N) // ¬ e.IsDiag} × Fin k` of the Folkman hypergraph on `K_N` with
`k` edge colors. -/
abbrev FolkmanVert (N k : ℕ) : Type :=
  {e : Sym2 (Fin N) // ¬ e.IsDiag} × Fin k

private lemma card_offDiagSym2 (N : ℕ) :
    Fintype.card {e : Sym2 (Fin N) // ¬ e.IsDiag} = N.choose 2 := by
  have heq : Fintype.card {e : Sym2 (Fin N) // ¬ e.IsDiag} =
      #(⊤ : SimpleGraph (Fin N)).edgeFinset := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun e ↦ ⟨e.1, by simp [e.2]⟩
        invFun := fun e ↦ ⟨e.1,
          (⊤ : SimpleGraph (Fin N)).not_isDiag_of_mem_edgeSet
            (SimpleGraph.mem_edgeFinset.mp e.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma card_folkmanVert (N k : ℕ) :
    Fintype.card (FolkmanVert N k) = N.choose 2 * k := by
  rw [Fintype.card_prod, card_offDiagSym2, Fintype.card_fin]

private def cliqueOffDiagEdges {N : ℕ} (K : Finset (Fin N)) :
    Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
  Finset.univ.filter (fun e ↦ ∀ x ∈ e.1, x ∈ K)

@[simp]
private lemma mem_cliqueOffDiagEdges_iff {N : ℕ} {K : Finset (Fin N)}
    {e : {e : Sym2 (Fin N) // ¬ e.IsDiag}} :
    e ∈ cliqueOffDiagEdges K ↔ ∀ x ∈ e.1, x ∈ K := by
  simp [cliqueOffDiagEdges]

private lemma not_isDiag_map {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {z : Sym2 α} (hz : ¬ z.IsDiag) : ¬ (z.map f).IsDiag := by
  induction z using Sym2.ind with
  | _ a b => simp [hf.ne (mt Sym2.mk_isDiag_iff.mpr hz)]

private lemma card_cliqueOffDiagEdges {N : ℕ} (K : Finset (Fin N)) :
    #(cliqueOffDiagEdges K) = K.card.choose 2 := by
  set m := K.card
  let φ : Fin m ↪o Fin N := K.orderEmbOfFin rfl
  let emb : {e : Sym2 (Fin m) // ¬ e.IsDiag} ↪ {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
    { toFun := fun e ↦ ⟨e.1.map φ, not_isDiag_map φ.injective e.2⟩
      inj' := fun _ _ h ↦ Subtype.ext ((Sym2.map.injective φ.injective) (congrArg Subtype.val h)) }
  have himg : (Finset.univ : Finset {e : Sym2 (Fin m) // ¬ e.IsDiag}).map emb =
      cliqueOffDiagEdges K := by
    ext ⟨e₁, hnd⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_cliqueOffDiagEdges_iff]
    constructor
    · rintro ⟨a, ha⟩ x hx
      have hmap : e₁ = a.1.map φ := (congrArg Subtype.val ha).symm
      rw [hmap] at hx
      rcases Sym2.mem_map.mp hx with ⟨y, _, rfl⟩
      exact K.orderEmbOfFin_mem rfl y
    · intro hK
      induction e₁ using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mpr hnd
        have hrange : Set.range φ = (K : Set (Fin N)) := K.range_orderEmbOfFin rfl
        obtain ⟨a, ha⟩ : ∃ a : Fin m, φ a = u := by
          rw [← Set.mem_range, hrange]; exact hK u (Sym2.mem_mk_left u v)
        obtain ⟨b, hb⟩ : ∃ b : Fin m, φ b = v := by
          rw [← Set.mem_range, hrange]; exact hK v (Sym2.mem_mk_right u v)
        have hab : a ≠ b := fun h ↦ huv (ha ▸ hb ▸ congrArg φ h)
        refine ⟨⟨s(a, b), by simp [hab]⟩, Subtype.ext ?_⟩
        change Sym2.map φ s(a, b) = s(u, v)
        simp [ha, hb]
  rw [← himg, Finset.card_map, Finset.card_univ, card_offDiagSym2]

private lemma cliqueOffDiagEdges_inj {N : ℕ} {K₁ K₂ : Finset (Fin N)}
    (h₁ : 2 ≤ K₁.card) (h₂ : 2 ≤ K₂.card)
    (heq : cliqueOffDiagEdges K₁ = cliqueOffDiagEdges K₂) : K₁ = K₂ := by
  have hsub : ∀ {A B : Finset (Fin N)}, 2 ≤ A.card →
      cliqueOffDiagEdges A ⊆ cliqueOffDiagEdges B → A ⊆ B := by
    intro A B hA hAB x hxA
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega)
    obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hy
    let e : {e : Sym2 (Fin N) // ¬ e.IsDiag} := ⟨s(x, y), by simp [hyx.symm]⟩
    have heA : e ∈ cliqueOffDiagEdges A := mem_cliqueOffDiagEdges_iff.mpr fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    exact (mem_cliqueOffDiagEdges_iff.mp (hAB heA)) x (Sym2.mem_mk_left x y)
  exact Finset.Subset.antisymm (hsub h₁ heq.le) (hsub h₂ heq.ge)

/-- The Folkman `n.choose 2`-uniform hypergraph on `FolkmanVert N k`, whose hyperedges are the
monochromatic `n`-clique edge sets `{e | ∀ x ∈ e.1, x ∈ K} ×ˢ {i}` for `n`-vertex subsets
`K ⊆ Fin N` and colors `i : Fin k`. -/
def folkmanHypergraph (N n k : ℕ) :
    TauCeti.UniformHypergraph (n.choose 2) (FolkmanVert N k) where
  edges := (((Finset.univ : Finset (Fin N)).powersetCard n) ×ˢ
      (Finset.univ : Finset (Fin k))).image
    (fun p ↦ (Finset.univ.filter (fun e : {e : Sym2 (Fin N) // ¬ e.IsDiag} ↦
      ∀ x ∈ e.1, x ∈ p.1)) ×ˢ {p.2})
  edge_card A hA := by
    rcases Finset.mem_image.mp hA with ⟨⟨K, i⟩, hp, rfl⟩
    have hK : K.card = n := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    change #(cliqueOffDiagEdges K ×ˢ {i}) = n.choose 2
    rw [Finset.card_product, card_cliqueOffDiagEdges, hK, Finset.card_singleton, mul_one]

/-- Definitional unfolding of `(folkmanHypergraph N n k).edges`. -/
lemma folkmanHypergraph_edges_def (N n k : ℕ) :
    (folkmanHypergraph N n k).edges =
      (((Finset.univ : Finset (Fin N)).powersetCard n) ×ˢ
        (Finset.univ : Finset (Fin k))).image
      (fun p ↦ (Finset.univ.filter (fun e : {e : Sym2 (Fin N) // ¬ e.IsDiag} ↦
        ∀ x ∈ e.1, x ∈ p.1)) ×ˢ {p.2}) := by rfl

/-- Membership characterization of `(folkmanHypergraph N n k).edges`. -/
@[simp, grind =]
lemma mem_folkmanHypergraph_edges_iff {N n k : ℕ} {A : Finset (FolkmanVert N k)} :
    A ∈ (folkmanHypergraph N n k).edges ↔
      ∃ (K : Finset (Fin N)) (i : Fin k),
        K.card = n ∧
        (Finset.univ.filter (fun e : {e : Sym2 (Fin N) // ¬ e.IsDiag} ↦
          ∀ x ∈ e.1, x ∈ K)) ×ˢ {i} = A := by
  rw [folkmanHypergraph_edges_def, Finset.mem_image]
  exact ⟨fun ⟨⟨K, i⟩, hp, hA⟩ ↦
      ⟨K, i, (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2, hA⟩,
    fun ⟨K, i, hK, hA⟩ ↦ ⟨(K, i), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK⟩, Finset.mem_univ i⟩, hA⟩⟩

/-- The uncovered edge set `X(C) = {e ∈ E(K_N) | ∀ i : Fin k, (e, i) ∉ C}` associated with a vertex
subset `C` of the Folkman hypergraph (Section 8.1). -/
def folkmanUncovered {N k : ℕ} (C : Finset (FolkmanVert N k)) :
    Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
  Finset.univ.filter (fun e ↦ ∀ i : Fin k, (e, i) ∉ C)

/-- Definitional unfolding of `folkmanUncovered`. -/
lemma folkmanUncovered_def {N k : ℕ} (C : Finset (FolkmanVert N k)) :
    folkmanUncovered C = Finset.univ.filter (fun e ↦ ∀ i : Fin k, (e, i) ∉ C) := by rfl

/-- Membership characterization of `folkmanUncovered C`. -/
@[simp, grind =]
lemma mem_folkmanUncovered_iff {N k : ℕ} {C : Finset (FolkmanVert N k)}
    {e : {e : Sym2 (Fin N) // ¬ e.IsDiag}} :
    e ∈ folkmanUncovered C ↔ ∀ i : Fin k, (e, i) ∉ C := by
  simp [folkmanUncovered]

/-- Compatibility characterization (Section 8.1): if `G : SimpleGraph (Fin N)` is
not `k`-color edge-Ramsey for `K_n`, then some `k`-edge-coloring of `G` defines a strong
independent set `I` of `folkmanHypergraph N n k` such that any container `C ⊇ I` has
`folkmanUncovered C` disjoint from `G.edgeSet`. -/
theorem exists_strongIndep_of_not_isEdgeRamsey {N n k : ℕ} (G : SimpleGraph (Fin N))
    (hG : ¬ G.IsEdgeRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin n)))) :
    ∃ I : Finset (FolkmanVert N k),
      (folkmanHypergraph N n k).IsStrongIndep I ∧
      ∀ ⦃C : Finset (FolkmanVert N k)⦄, I ⊆ C →
        ∀ e ∈ folkmanUncovered C, e.1 ∉ G.edgeSet := by
  classical
  rw [SimpleGraph.isEdgeRamsey_iff] at hG
  push Not at hG
  obtain ⟨c, hc⟩ := hG
  let I : Finset (FolkmanVert N k) :=
    G.edgeFinset.attach.image fun (e : {x // x ∈ G.edgeFinset}) ↦
      have he : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
      (⟨e.1, G.not_isDiag_of_mem_edgeSet he⟩, c ⟨e.1, he⟩)
  refine ⟨I, ?_, ?_⟩
  · rw [TauCeti.UniformHypergraph.isStrongIndep_iff]
    intro A hA hAI
    obtain ⟨K, i, hK, rfl⟩ := mem_folkmanHypergraph_edges_iff.mp hA
    let φ : Fin n ↪o Fin N := K.orderEmbOfFin hK
    refine (hc i).false ⟨⟨φ, fun {a b} hab ↦ ?_⟩, φ.injective⟩
    have hφab : φ a ≠ φ b := φ.injective.ne hab
    let e₀ : {e : Sym2 (Fin N) // ¬ e.IsDiag} := ⟨s(φ a, φ b), by simp [hφab]⟩
    have he₀K : e₀ ∈ Finset.univ.filter (fun e : {e : Sym2 (Fin N) // ¬ e.IsDiag} ↦
        ∀ x ∈ e.1, x ∈ K) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact K.orderEmbOfFin_mem hK _
    have hmemI : (e₀, i) ∈ I :=
      hAI (Finset.mem_product.mpr ⟨he₀K, Finset.mem_singleton_self i⟩)
    rcases Finset.mem_image.mp hmemI with ⟨⟨e₁, he₁⟩, -, heq⟩
    have he₁_set : e₁ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he₁
    have he₁_eq : e₁ = s(φ a, φ b) := congrArg Subtype.val (congrArg Prod.fst heq)
    subst he₁_eq
    rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
    exact ⟨he₁_set, congrArg Prod.snd heq⟩
  · intro C hIC e heC hedge
    have he_fin : e.1 ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hedge
    exact (mem_folkmanUncovered_iff.mp heC) (c ⟨e.1, hedge⟩)
      (hIC (Finset.mem_image.mpr ⟨⟨e.1, he_fin⟩, Finset.mem_attach _ _,
        Prod.ext (Subtype.ext rfl) rfl⟩))

end FolkmanHypergraph

/-! ### 2. Containers for the Folkman Hypergraph (Lemma 8.2) -/

section FolkmanContainers

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have hprod : Real.exp (-1 / 6) * Real.exp (1 / 6) = 1 := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1 / 6) ≤ 6 / 5 := by nlinarith [Real.exp_pos (1 / 6 : ℝ)]
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 6
  have hexp6 : (Real.exp (1 / 6)) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  exact (hexp6 ▸ hpow).trans_lt (by norm_num)

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hlog := Real.log_lt_log (Real.exp_pos 1)
    (exp_one_lt_three.trans (by norm_num : (3 : ℝ) < 2 ^ 2))
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma choose_two_le_sq (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hnat : n.choose 2 * 2 ≤ n ^ 2 * 2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_mul_le_self _ 2).trans
      ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans (Nat.le_mul_of_pos_right _ (by decide)))
  exact_mod_cast Nat.le_of_mul_le_mul_right hnat (by decide)

private lemma choose_two_le_half_sq (N : ℕ) : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
  have hnat : N.choose 2 * 2 ≤ N ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1))
  have hR : (N.choose 2 : ℝ) * 2 ≤ (N : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

private lemma quarter_sq_le_choose_two {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / 4 ≤ (N.choose 2 : ℝ) := by
  have h2 : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
  have hnat : N ^ 2 ≤ N.choose 2 * 4 := by
    rw [Nat.choose_two_right]
    have hmul : N * (N - 1) / 2 * 2 = N * (N - 1) := Nat.div_mul_cancel h2
    zify [show 1 ≤ N by omega] at hmul ⊢
    nlinarith
  have hR : (N : ℝ) ^ 2 ≤ (N.choose 2 : ℝ) * 4 := by exact_mod_cast hnat
  linarith

private lemma choose_le_pow_self (N m : ℕ) : (N.choose m : ℝ) ≤ (N : ℝ) ^ m := by
  have hnat : N.choose m ≤ N ^ m :=
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)).trans
      ((mul_comm (N.choose m) m.factorial).trans_le
        ((Nat.descFactorial_eq_factorial_mul_choose N m).symm ▸ Nat.descFactorial_le_pow N m))
  exact_mod_cast hnat

private lemma card_superset_powersetCard_le {N n : ℕ} (U : Finset (Fin N)) (hUn : U.card ≤ n) :
    #(((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun K ↦ U ⊆ K)) ≤
      N ^ (n - U.card) := by
  let complU : Finset (Fin N) := Finset.univ \ U
  have hbij : #(((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun K ↦ U ⊆ K)) =
      #(complU.powersetCard (n - U.card)) := by
    refine Finset.card_bij (fun K _ ↦ K \ U) ?_ ?_ ?_
    · intro K hK
      obtain ⟨hKn, hUK⟩ := Finset.mem_filter.mp hK
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ K)
        Finset.Subset.rfl, by rw [Finset.card_sdiff_of_subset hUK,
          (Finset.mem_powersetCard.mp hKn).2]⟩
    · intro K₁ hK₁ K₂ hK₂ heq
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hK₁).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hK₂).2, heq]
    · intro S hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      have hdisj : Disjoint S U := Finset.disjoint_of_subset_left hSsub Finset.sdiff_disjoint
      refine ⟨S ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hScard]; omega
  rw [hbij, Finset.card_powersetCard]
  have hle1 : complU.card ≤ N := (Finset.card_le_univ complU).trans_eq (Fintype.card_fin N)
  exact (Nat.choose_le_choose _ hle1).trans (by exact_mod_cast choose_le_pow_self N (n - U.card))

private lemma folkmanHypergraph_codegree_bound {N n k t : ℕ} (ht2 : 2 ≤ t)
    (T : Finset (FolkmanVert N k)) (hTcard : T.card = t) :
    (folkmanHypergraph N n k).codegree T = 0 ∨
      ∃ m : ℕ, 3 ≤ m ∧ m ≤ n ∧ t ≤ m.choose 2 ∧
        (folkmanHypergraph N n k).codegree T ≤ N ^ (n - m) := by
  by_cases hzero : (folkmanHypergraph N n k).codegree T = 0
  · exact Or.inl hzero
  · right
    rw [TauCeti.UniformHypergraph.codegree_def] at hzero ⊢
    obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    obtain ⟨hA₀_edge, hTA₀⟩ := Finset.mem_filter.mp hA₀
    obtain ⟨K₀, i₀, hK₀_card, rfl⟩ := mem_folkmanHypergraph_edges_iff.mp hA₀_edge
    have hT_col : ∀ p ∈ T, p.2 = i₀ := fun p hp ↦
      Finset.mem_singleton.mp (Finset.mem_product.mp (hTA₀ hp)).2
    have hinj_fst : Set.InjOn Prod.fst (T : Set (FolkmanVert N k)) := fun p₁ hp₁ p₂ hp₂ heq ↦
      Prod.ext heq ((hT_col p₁ hp₁).trans (hT_col p₂ hp₂).symm)
    let T₁ : Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} := T.image Prod.fst
    have hT₁_card : T₁.card = t := (Finset.card_image_of_injOn hinj_fst).trans hTcard
    let U : Finset (Fin N) := T₁.biUnion (fun e ↦ e.1.toFinset)
    have hT₁_sub : T₁ ⊆ cliqueOffDiagEdges U := fun e he ↦
      mem_cliqueOffDiagEdges_iff.mpr fun x hx ↦
        Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩
    have ht_le_U : t ≤ U.card.choose 2 := by
      rw [← hT₁_card, ← card_cliqueOffDiagEdges U]; exact Finset.card_le_card hT₁_sub
    have hUK₀ : U ⊆ K₀ := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨e, heT₁, hxe⟩
      rcases Finset.mem_image.mp heT₁ with ⟨p, hpT, rfl⟩
      have hpK₀ := (Finset.mem_filter.mp (Finset.mem_product.mp (hTA₀ hpT)).1).2
      exact hpK₀ x (Sym2.mem_toFinset.mp hxe)
    have hU_le_n : U.card ≤ n := (Finset.card_le_card hUK₀).trans_eq hK₀_card
    have h3_le_U : 3 ≤ U.card := by
      by_contra hlt3
      have hch := Nat.choose_le_choose 2 (by omega : U.card ≤ 2)
      have : U.card.choose 2 ≤ 1 := by simpa using hch
      omega
    refine ⟨U.card, h3_le_U, hU_le_n, ht_le_U, ?_⟩
    let supU := ((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun K ↦ U ⊆ K)
    have hsub_img : (folkmanHypergraph N n k).edges.filter (T ⊆ ·) ⊆
        supU.image (fun K ↦ cliqueOffDiagEdges K ×ˢ {i₀}) := by
      intro A hA
      obtain ⟨hA_edge, hTA⟩ := Finset.mem_filter.mp hA
      obtain ⟨K, i, hKcard, rfl⟩ := mem_folkmanHypergraph_edges_iff.mp hA_edge
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hi_eq : i = i₀ :=
        (Finset.mem_singleton.mp (Finset.mem_product.mp (hTA hp₀)).2).symm.trans (hT_col p₀ hp₀)
      subst hi_eq
      refine Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hKcard⟩, ?_⟩, rfl⟩
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨e, heT₁, hxe⟩
      rcases Finset.mem_image.mp heT₁ with ⟨p, hpT, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_product.mp (hTA hpT)).1).2 x
        (Sym2.mem_toFinset.mp hxe)
    exact ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans
      (card_superset_powersetCard_le U hU_le_n)

private lemma two_mul_pred_le_mul {t m n : ℕ} (ht2 : 2 ≤ t) (ht_le : t ≤ m.choose 2)
    (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    2 * (t - 1) ≤ (n + 1) * (m - 2) := by
  have hch2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
  have hstep1 : 2 * (t - 1) ≤ 2 * m.choose 2 - 2 := by omega
  have hstep2 : 2 * m.choose 2 - 2 = (m + 1) * (m - 2) := by
    rw [hch2]
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 2 ≤ m * (m - 1) by nlinarith]
    ring
  exact (hstep1.trans_eq hstep2).trans (Nat.mul_le_mul_right (m - 2) (Nat.add_le_add_right hmn 1))

private lemma folkman_codegree_div_eq {a b c P k B : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (hB : B ≠ 0) :
    a * (P * b) / (k * B) = P * ((a * b * c / B) / (k * c)) := by
  field_simp

private lemma folkman_codegree_packaged_le {N n k t : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hN2 : 2 ≤ N) {q : ℝ} (hq_pos : 0 < q)
    (hq_le_s5 : q ≤ 10 ^ 6 * (n.choose 2 : ℝ) ^ 5)
    (hq_ge : 4 * 10 ^ 6 * (n.choose 2 : ℝ) ^ 5 * (k : ℝ) * (ramseyNumber n k : ℝ) ^ 2 *
      (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) ≤ q)
    (ht2 : 2 ≤ t) (T : Finset (FolkmanVert N k)) (hTcard : T.card = t) :
    ((folkmanHypergraph N n k).codegree T : ℝ) ≤
      (q / (10 ^ 6 * (n.choose 2 : ℝ) ^ 5)) ^ (t - 1) *
        (((N : ℝ) / (2 * (ramseyNumber n k : ℝ))) ^ n) /
        (Fintype.card (FolkmanVert N k) : ℝ) := by
  set R : ℕ := ramseyNumber n k
  set s : ℕ := n.choose 2
  set E : ℝ := ((N : ℝ) / (2 * (R : ℝ))) ^ n
  have hk1 : 1 ≤ k := by omega
  have hR1 : 1 ≤ R := (by omega : 1 ≤ n).trans (le_ramseyNumber hk1)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hR_pos : (0 : ℝ) < R := by positivity
  rcases folkmanHypergraph_codegree_bound ht2 T hTcard with hzero | ⟨m, hm3, hmn, ht_le_m, hcod⟩
  · rw [hzero, Nat.cast_zero]; positivity
  · set ratio : ℝ := q / (10 ^ 6 * (s : ℝ) ^ 5)
    have hratio_pos : 0 < ratio := by
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
      positivity
    have hratio_le1 : ratio ≤ 1 := (div_le_one (by
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
      positivity)).mpr hq_le_s5
    have hbase_rpow : 4 * (k : ℝ) * (R : ℝ) ^ 2 ≤
        ratio * (N : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
      dsimp only [ratio]
      have hmul := mul_le_mul_of_nonneg_right hq_ge
        (Real.rpow_nonneg hN_pos.le ((2 : ℝ) / ((n : ℝ) + 1)))
      have hcancel : (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) *
          (N : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) = 1 := by
        rw [← Real.rpow_add hN_pos, neg_div, neg_add_cancel, Real.rpow_zero]
      rw [mul_assoc, hcancel, mul_one] at hmul
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hpow_n1 : (4 * (k : ℝ) * (R : ℝ) ^ 2) ^ (n + 1) ≤ ratio ^ (n + 1) * (N : ℝ) ^ 2 := by
      have hp1 := pow_le_pow_left₀ (by positivity) hbase_rpow (n + 1)
      rw [mul_pow ratio, ← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) (n + 1),
        ← Real.rpow_mul hN_pos.le] at hp1
      have hexp : (2 : ℝ) / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 2 := by push_cast; field_simp
      rwa [hexp, Real.rpow_two] at hp1
    have h1_le_4kR : 1 ≤ (4 * (k : ℝ) * (R : ℝ) ^ 2) ^ (n + 1) :=
      one_le_pow₀ (by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
        nlinarith)
    have hpow_m2 : (4 * (k : ℝ) * (R : ℝ) ^ 2) ^ (n + 1) ≤
        (ratio ^ (n + 1) * (N : ℝ) ^ 2) ^ (m - 2) :=
      (pow_one _).symm.trans_le ((pow_le_pow_right₀ h1_le_4kR (by omega)).trans
        (pow_le_pow_left₀ (by positivity) hpow_n1 (m - 2)))
    have hratio_mono : ratio ^ ((n + 1) * (m - 2)) ≤ ratio ^ (2 * (t - 1)) :=
      pow_le_pow_of_le_one hratio_pos.le hratio_le1 (two_mul_pred_le_mul ht2 ht_le_m hm3 hmn)
    have hsq_lhs : ((k : ℝ) * (2 * (R : ℝ)) ^ n) ^ 2 ≤
        (4 * (k : ℝ) * (R : ℝ) ^ 2) ^ (n + 1) := by
      have hrew1 : ((k : ℝ) * (2 * (R : ℝ)) ^ n) ^ 2 =
          4 ^ n * (k : ℝ) ^ 2 * (R : ℝ) ^ (2 * n) := by
        have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, mul_pow (2 : ℝ), mul_pow ((2 : ℝ) ^ n), h4, ← pow_mul, mul_comm n 2]
        ring
      have hrew2 : (4 * (k : ℝ) * (R : ℝ) ^ 2) ^ (n + 1) =
          4 ^ (n + 1) * (k : ℝ) ^ (n + 1) * (R : ℝ) ^ (2 * n + 2) := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring_nf
      rw [hrew1, hrew2]
      have h4 : (4 : ℝ) ^ n ≤ 4 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hkp : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hk1) (by omega)
      have hRp : (R : ℝ) ^ (2 * n) ≤ (R : ℝ) ^ (2 * n + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hR1) (by omega)
      gcongr
    have hsq_comb : ((k : ℝ) * (2 * (R : ℝ)) ^ n) ^ 2 ≤
        (ratio ^ (t - 1) * (N : ℝ) ^ (m - 2)) ^ 2 := by
      calc ((k : ℝ) * (2 * (R : ℝ)) ^ n) ^ 2
          ≤ (ratio ^ (n + 1) * (N : ℝ) ^ 2) ^ (m - 2) := hsq_lhs.trans hpow_m2
        _ = ratio ^ ((n + 1) * (m - 2)) * (N : ℝ) ^ (2 * (m - 2)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ ratio ^ (2 * (t - 1)) * (N : ℝ) ^ (2 * (m - 2)) :=
            mul_le_mul_of_nonneg_right hratio_mono (by positivity)
        _ = (ratio ^ (t - 1) * (N : ℝ) ^ (m - 2)) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    have hunsquared : (k : ℝ) * (2 * (R : ℝ)) ^ n ≤ ratio ^ (t - 1) * (N : ℝ) ^ (m - 2) := by
      nlinarith [show 0 ≤ (k : ℝ) * (2 * (R : ℝ)) ^ n by positivity,
        show 0 ≤ ratio ^ (t - 1) * (N : ℝ) ^ (m - 2) by positivity]
    have hvH_eq : (Fintype.card (FolkmanVert N k) : ℝ) = (N.choose 2 : ℝ) * (k : ℝ) := by
      exact_mod_cast card_folkmanVert N k
    have hvH_le : (Fintype.card (FolkmanVert N k) : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ 2 := by
      rw [hvH_eq]; nlinarith [choose_two_le_half_sq N]
    have hvH_pos : 0 < (Fintype.card (FolkmanVert N k) : ℝ) := by
      rw [hvH_eq]
      have : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos hN2
      positivity
    have hcod_R : ((folkmanHypergraph N n k).codegree T : ℝ) ≤ (N : ℝ) ^ (n - m) := by
      exact_mod_cast hcod
    refine hcod_R.trans ?_
    have hEV_ge : E / ((k : ℝ) * (N : ℝ) ^ 2) ≤ E / (Fintype.card (FolkmanVert N k) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hvH_pos hvH_le
    calc (N : ℝ) ^ (n - m)
        = (N : ℝ) ^ (n - m) * ((k : ℝ) * (2 * (R : ℝ)) ^ n) /
            ((k : ℝ) * (2 * (R : ℝ)) ^ n) := by field_simp [hk_pos.ne', hR_pos.ne']
      _ ≤ (N : ℝ) ^ (n - m) * (ratio ^ (t - 1) * (N : ℝ) ^ (m - 2)) /
            ((k : ℝ) * (2 * (R : ℝ)) ^ n) := by gcongr
      _ = ratio ^ (t - 1) * (E / ((k : ℝ) * (N : ℝ) ^ 2)) := by
          have hNpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - m) * (N : ℝ) ^ (m - 2) * (N : ℝ) ^ 2 := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          dsimp only [E]
          rw [div_pow (N : ℝ), hNpow]
          exact folkman_codegree_div_eq (by positivity) hk_pos.ne' (by positivity)
      _ ≤ ratio ^ (t - 1) * E / (Fintype.card (FolkmanVert N k) : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hEV_ge (by positivity)

private lemma folkman_uncovered_lower_of_good {N n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hNR : ramseyNumber n k ≤ N) (C : Finset (FolkmanVert N k))
    (hgood : (C.card : ℝ) ≤
        (1 / (2 * (k : ℝ))) * (Fintype.card (FolkmanVert N k) : ℝ) ∨
      ∃ W ⊆ C,
        (1 - 1 / (16 * (k : ℝ) * (ramseyNumber n k : ℝ) ^ 2)) * (C.card : ℝ) ≤ (W.card : ℝ) ∧
        (#((folkmanHypergraph N n k).induce W).edges : ℝ) <
          ((N : ℝ) / (2 * (ramseyNumber n k : ℝ))) ^ n) :
    ((N : ℝ) / (4 * (ramseyNumber n k : ℝ))) ^ 2 ≤ (#(folkmanUncovered C) : ℝ) := by
  classical
  set R : ℕ := ramseyNumber n k
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hnR : n ≤ R := le_ramseyNumber hk1
  have hN2 : 2 ≤ N := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hvH_eq : (Fintype.card (FolkmanVert N k) : ℝ) = (N.choose 2 : ℝ) * (k : ℝ) := by
    exact_mod_cast card_folkmanVert N k
  by_contra hlt_XC
  push Not at hlt_XC
  rcases hgood with hC_small | ⟨W, hWC, hW_card, hW_edges⟩
  · have hcompl_sub : Finset.univ \ folkmanUncovered C ⊆ C.image Prod.fst := by
      intro e he
      have hnot : ¬ ∀ i : Fin k, (e, i) ∉ C := by
        simpa [mem_folkmanUncovered_iff] using (Finset.mem_sdiff.mp he).2
      push Not at hnot
      obtain ⟨i, hiC⟩ := hnot
      exact Finset.mem_image.mpr ⟨(e, i), hiC, rfl⟩
    have hcard_compl : N.choose 2 - #(folkmanUncovered C) ≤ C.card := by
      have h1 := (Finset.card_le_card hcompl_sub).trans Finset.card_image_le
      rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_offDiagSym2] at h1
    have hle_univ : #(folkmanUncovered C) ≤ N.choose 2 :=
      card_offDiagSym2 N ▸ Finset.card_le_univ _
    have hcard_compl_R : (N.choose 2 : ℝ) - (#(folkmanUncovered C) : ℝ) ≤ (C.card : ℝ) := by
      rw [← Nat.cast_sub hle_univ]; exact_mod_cast hcard_compl
    have hC_half : (C.card : ℝ) ≤ (N.choose 2 : ℝ) / 2 := by
      refine hC_small.trans_eq ?_
      rw [hvH_eq]; field_simp [hk_pos.ne']
    have hXC_ge_eight : (N : ℝ) ^ 2 / 8 ≤ (#(folkmanUncovered C) : ℝ) := by
      linarith [quarter_sq_le_choose_two hN2]
    have h16 : ((N : ℝ) / (4 * (R : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 / 8 := by
      rw [show ((N : ℝ) / (4 * (R : ℝ))) ^ 2 = (N : ℝ) ^ 2 / (16 * (R : ℝ) ^ 2) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
      nlinarith
    linarith
  · set β : ℝ := 1 / (16 * (k : ℝ) * (R : ℝ) ^ 2)
    have hβ_pos : 0 < β := by positivity
    have hXW_diff_sub : folkmanUncovered W \ folkmanUncovered C ⊆ (C \ W).image Prod.fst := by
      intro e he
      obtain ⟨heW, he_notC⟩ := Finset.mem_sdiff.mp he
      rw [mem_folkmanUncovered_iff] at heW he_notC
      push Not at he_notC
      obtain ⟨i, hiC⟩ := he_notC
      exact Finset.mem_image.mpr ⟨(e, i), Finset.mem_sdiff.mpr ⟨hiC, heW i⟩, rfl⟩
    have hCW_card : ((C \ W).card : ℝ) ≤ (N : ℝ) ^ 2 / (32 * (R : ℝ) ^ 2) := by
      have hdiff_R : ((C \ W).card : ℝ) ≤ β * (C.card : ℝ) := by
        have : ((C \ W).card : ℝ) = (C.card : ℝ) - (W.card : ℝ) := by
          rw [Finset.card_sdiff_of_subset hWC, Nat.cast_sub (Finset.card_le_card hWC)]
        linarith
      have hvH_le_half : (Fintype.card (FolkmanVert N k) : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ 2 / 2 := by
        rw [hvH_eq]; nlinarith [choose_two_le_half_sq N]
      calc ((C \ W).card : ℝ)
          ≤ β * (Fintype.card (FolkmanVert N k) : ℝ) :=
            hdiff_R.trans (mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (Finset.card_le_univ C)) hβ_pos.le)
        _ ≤ β * ((k : ℝ) * (N : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hvH_le_half hβ_pos.le
        _ = (N : ℝ) ^ 2 / (32 * (R : ℝ) ^ 2) := by
            dsimp only [β]; field_simp [hk_pos.ne', hR_pos.ne']; ring
    have hXW_lt : (#(folkmanUncovered W) : ℝ) < (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 := by
      have hnat : #(folkmanUncovered W) ≤ #(folkmanUncovered C) + (C \ W).card := by
        have hunion : folkmanUncovered W ⊆
            folkmanUncovered C ∪ (folkmanUncovered W \ folkmanUncovered C) := fun e he ↦
          if heC : e ∈ folkmanUncovered C then Finset.mem_union_left _ heC
          else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, heC⟩)
        exact ((Finset.card_le_card hunion).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add_left ((Finset.card_le_card hXW_diff_sub).trans Finset.card_image_le) _)
      have hR_sum : (#(folkmanUncovered W) : ℝ) ≤
          (#(folkmanUncovered C) : ℝ) + ((C \ W).card : ℝ) := by exact_mod_cast hnat
      have h1 : ((N : ℝ) / (4 * (R : ℝ))) ^ 2 + (N : ℝ) ^ 2 / (32 * (R : ℝ) ^ 2) =
          (3 / 32 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 := by ring
      have hpos_NR : 0 < ((N : ℝ) / (R : ℝ)) ^ 2 := by positivity
      linarith
    let pickColor : {e : Sym2 (Fin N) // ¬ e.IsDiag} → Fin (k + 1) := fun e ↦
      if heW : e ∈ folkmanUncovered W then Fin.last k
      else Fin.castSucc (Classical.choose (by
        rw [mem_folkmanUncovered_iff] at heW; push Not at heW; exact heW))
    let c : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin (k + 1)) :=
      fun e ↦ pickColor ⟨e.1, (⊤ : SimpleGraph (Fin N)).not_isDiag_of_mem_edgeSet e.2⟩
    have hsup := lemma_supersaturation_ramsey hn1 hk1 hNR c
    dsimp only at hsup
    set extraEdges : Finset (Sym2 (Fin N)) :=
      (⊤ : SimpleGraph (Fin N)).edgeFinset.filter
        (fun e ↦ ∃ h : e ∈ (⊤ : SimpleGraph (Fin N)).edgeSet, c ⟨e, h⟩ = Fin.last k)
    set monoCliques : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard n).filter
        (fun S ↦ ∃ i : Fin k, ∀ u ∈ S, ∀ v ∈ S, ∀ h : u ≠ v, c.get u v h = i.castSucc)
    rcases hsup with hextra_ge | hmono_ge
    · have hextra_le : extraEdges.card ≤ #(folkmanUncovered W) := by
        have hsub : extraEdges ⊆ (folkmanUncovered W).image Subtype.val := by
          intro e he
          obtain ⟨_, h, hcol⟩ := Finset.mem_filter.mp he
          let e' : {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
            ⟨e, (⊤ : SimpleGraph (Fin N)).not_isDiag_of_mem_edgeSet h⟩
          refine Finset.mem_image.mpr ⟨e', ?_, rfl⟩
          by_contra hnot
          change pickColor e' = Fin.last k at hcol
          simp only [pickColor, hnot, ↓reduceDIte] at hcol
          exact Fin.castSucc_ne_last _ hcol
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hextra_R : (extraEdges.card : ℝ) ≤ (#(folkmanUncovered W) : ℝ) := by
        exact_mod_cast hextra_le
      linarith
    · let toEdge : ∀ S ∈ monoCliques, Finset (FolkmanVert N k) := fun S hS ↦
        cliqueOffDiagEdges S ×ˢ {Classical.choose (Finset.mem_filter.mp hS).2}
      have hmem_ind : ∀ (S : Finset (Fin N)) (hS : S ∈ monoCliques),
          toEdge S hS ∈ ((folkmanHypergraph N n k).induce W).edges := by
        intro S hS
        have hS_card : S.card = n :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        set iS : Fin k := Classical.choose (Finset.mem_filter.mp hS).2
        have hiS_spec := Classical.choose_spec (Finset.mem_filter.mp hS).2
        rw [TauCeti.UniformHypergraph.mem_induce_edges_iff]
        refine ⟨mem_folkmanHypergraph_edges_iff.mpr ⟨S, iS, hS_card, rfl⟩, ?_⟩
        rintro ⟨⟨e₀, hnd⟩, j⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hp_cl, hp_col⟩
        obtain rfl : j = iS := Finset.mem_singleton.mp hp_col
        induction e₀ using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mpr hnd
          have huS : u ∈ S := mem_cliqueOffDiagEdges_iff.mp hp_cl u (Sym2.mem_mk_left u v)
          have hvS : v ∈ S := mem_cliqueOffDiagEdges_iff.mp hp_cl v (Sym2.mem_mk_right u v)
          have hcol_uv : c.get u v huv = iS.castSucc := hiS_spec u huS v hvS huv
          let e' : {e : Sym2 (Fin N) // ¬ e.IsDiag} := ⟨s(u, v), hnd⟩
          change pickColor e' = iS.castSucc at hcol_uv
          by_cases heW : e' ∈ folkmanUncovered W
          · simp only [pickColor, heW, ↓reduceDIte] at hcol_uv
            exact absurd hcol_uv.symm (Fin.castSucc_ne_last iS)
          · have hex : ∃ i : Fin k, (e', i) ∈ W := by
              rw [mem_folkmanUncovered_iff] at heW; push Not at heW; exact heW
            simp only [pickColor, heW, ↓reduceDIte] at hcol_uv
            have hi_eq : Classical.choose hex = iS := Fin.castSucc_injective _ hcol_uv
            simpa [e', hi_eq] using Classical.choose_spec hex
      have hmono_le_ind : monoCliques.card ≤ #((folkmanHypergraph N n k).induce W).edges := by
        refine Finset.card_le_card_of_injOn
          (fun S ↦ if hS : S ∈ monoCliques then toEdge S hS else ∅)
          (fun S hS ↦ by
            have hSm : S ∈ monoCliques := Finset.mem_coe.mp hS
            simp only [hSm, ↓reduceDIte]
            exact Finset.mem_coe.mpr (hmem_ind S hSm)) ?_
        intro S₁ hS₁ S₂ hS₂ heq
        have hS₁m : S₁ ∈ monoCliques := Finset.mem_coe.mp hS₁
        have hS₂m : S₂ ∈ monoCliques := Finset.mem_coe.mp hS₂
        simp only [hS₁m, hS₂m, ↓reduceDIte] at heq
        have hc1 : S₁.card = n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁m).1).2
        have hc2 : S₂.card = n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂m).1).2
        refine cliqueOffDiagEdges_inj (by omega) (by omega) ?_
        ext e
        constructor <;> intro he
        · have hmem : (e, Classical.choose (Finset.mem_filter.mp hS₁m).2) ∈ toEdge S₁ hS₁m :=
            Finset.mem_product.mpr ⟨he, Finset.mem_singleton_self _⟩
          exact (Finset.mem_product.mp (heq ▸ hmem)).1
        · have hmem : (e, Classical.choose (Finset.mem_filter.mp hS₂m).2) ∈ toEdge S₂ hS₂m :=
            Finset.mem_product.mpr ⟨he, Finset.mem_singleton_self _⟩
          exact (Finset.mem_product.mp (heq.symm ▸ hmem)).1
      have hE_le_half : ((N : ℝ) / (2 * (R : ℝ))) ^ n ≤ (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ n := by
        rw [show (N : ℝ) / (2 * (R : ℝ)) = (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) by ring, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn1
      have hmono_R : (monoCliques.card : ℝ) ≤
          (#((folkmanHypergraph N n k).induce W).edges : ℝ) := by exact_mod_cast hmono_le_ind
      linarith

private lemma folkman_container_exp_le {N n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hN : (100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2) ≤ N) (hN3 : 3 ≤ N)
    {p : ℝ} (hp_pos : 0 < p) (hp_le1 : p ≤ 1)
    (hp_ge : 4 * 10 ^ 16 * ((k * n * ramseyNumber n k : ℕ) : ℝ) ^ 14 *
      (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ) ≤ p) :
    let R := ramseyNumber n k
    let s := n.choose 2
    let α : ℝ := 1 / (2 * (k : ℝ))
    let β : ℝ := 1 / (16 * (k : ℝ) * (R : ℝ) ^ 2)
    let q : ℝ := p / (10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * Real.log (N : ℝ))
    10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
      q * Real.log (Real.exp 1 / q) * (Fintype.card (FolkmanVert N k) : ℝ) ≤
      p * (N : ℝ) ^ 2 / (256 * (R : ℝ) ^ 2) := by
  intro R s α β q
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  have hR0 : 0 < R := by linarith [hn.trans (le_ramseyNumber (by omega : 1 ≤ k))]
  have hs1 : 1 ≤ s := (by decide : 1 ≤ 3).trans (by simpa [s] using Nat.choose_le_choose 2 hn)
  have hbase_pos : 0 < 100 * k * n * R := by positivity
  have hN_pos : (0 : ℝ) < N := by positivity
  have hR_pos : (0 : ℝ) < R := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      (exp_one_lt_three.trans_le (by exact_mod_cast hN3 : (3 : ℝ) ≤ N))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := (div_lt_one (by positivity)).mpr (hp_le1.trans_lt (by
    have hs5 : (1 : ℝ) ≤ (s : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hs1)
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk0)
    have hR4 : (1 : ℝ) ≤ (R : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hR0)
    calc (1 : ℝ) < 10 ^ 10 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * Real.log (N : ℝ) := by gcongr))
  have hvH_le_half : (Fintype.card (FolkmanVert N k) : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ 2 / 2 := by
    rw [show (Fintype.card (FolkmanVert N k) : ℝ) = (N.choose 2 : ℝ) * (k : ℝ) by
      exact_mod_cast card_folkmanVert N k]
    nlinarith [choose_two_le_half_sq N]
  have hlog_eα : Real.log (Real.exp 1 / α) ≤ 2 * (k : ℝ) := by
    have hrew : Real.exp 1 / α = Real.exp 1 * (2 * (k : ℝ)) := by
      dsimp only [α]; rw [one_div, div_inv_eq_mul]
    rw [hrew, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (k : ℝ))]
  have hlog_eq : Real.log (Real.exp 1 / q) ≤ 4 * Real.log (N : ℝ) := by
    have hp_ge_invN : (N : ℝ)⁻¹ ≤ p := by
      have hrpow_ge : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) := by
        rw [← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_
        rw [le_div_iff₀ (by positivity)]; linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
      have hknR1 : (1 : ℝ) ≤ ((k * n * R : ℕ) : ℝ) ^ 14 :=
        one_le_pow₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hk0 hn0) hR0)
      calc (N : ℝ)⁻¹ = 1 * (N : ℝ)⁻¹ := (one_mul _).symm
        _ ≤ (4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14 * Real.log (N : ℝ)) *
              (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) :=
            mul_le_mul (by nlinarith) hrpow_ge (by positivity) (by positivity)
        _ = 4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14 *
              (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ) := by ring
        _ ≤ p := hp_ge
    have hden_le_N : 10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 ≤ (N : ℝ) := by
      have hs5 : (s : ℝ) ^ 5 ≤ (n : ℝ) ^ 10 :=
        (pow_le_pow_left₀ (by positivity) (choose_two_le_sq n) 5).trans_eq (by ring)
      have hN_nat : 10 ^ 10 * n ^ 10 * k ^ 3 * R ^ 4 ≤ N := by
        have hkp : k ^ 3 ≤ k ^ 10 := Nat.pow_le_pow_right hk0 (by omega)
        have hRp : R ^ 4 ≤ R ^ 10 := Nat.pow_le_pow_right hR0 (by omega)
        calc 10 ^ 10 * n ^ 10 * k ^ 3 * R ^ 4
            ≤ 100 ^ 10 * n ^ 10 * k ^ 10 * R ^ 10 := by gcongr; norm_num
          _ = (100 * k * n * R) ^ 10 := by ring
          _ ≤ N := (Nat.pow_le_pow_right hbase_pos (by nlinarith)).trans hN
      exact (by gcongr : 10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 ≤
        10 ^ 10 * (n : ℝ) ^ 10 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4).trans (by exact_mod_cast hN_nat)
    have hlogN_le_N : Real.log (N : ℝ) ≤ (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
    have he_le_N : Real.exp 1 ≤ (N : ℝ) := exp_one_lt_three.le.trans (by exact_mod_cast hN3)
    have heq_le_N4 : Real.exp 1 / q ≤ (N : ℝ) ^ 4 := by
      dsimp only [q]; rw [div_div_eq_mul_div, div_le_iff₀ hp_pos]
      calc Real.exp 1 * (10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * Real.log (N : ℝ))
          = Real.exp 1 * (10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4) *
              Real.log (N : ℝ) := by ring
        _ ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ 4 * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']
        _ ≤ (N : ℝ) ^ 4 * p := mul_le_mul_of_nonneg_left hp_ge_invN (by positivity)
    have hlog4 := Real.log_le_log (div_pos (Real.exp_pos 1) hq_pos) heq_le_N4
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog4
  have hlog_eα_nn : 0 ≤ Real.log (Real.exp 1 / α) := (Real.log_pos
    ((one_lt_div hα_pos).mpr (hα_lt.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])))).le
  have hlog_eq_nn : 0 ≤ Real.log (Real.exp 1 / q) := (Real.log_pos
    ((one_lt_div hq_pos).mpr (hq_lt.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])))).le
  calc 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
        q * Real.log (Real.exp 1 / q) * (Fintype.card (FolkmanVert N k) : ℝ)
      ≤ 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * (2 * (k : ℝ)) *
        q * (4 * Real.log (N : ℝ)) * ((k : ℝ) * (N : ℝ) ^ 2 / 2) := by gcongr
    _ = (64 / 10 ^ 6 : ℝ) * (p * (N : ℝ) ^ 2 / (R : ℝ) ^ 2) := by
        dsimp only [β, q]; field_simp [hs_pos.ne', hk_pos.ne', hR_pos.ne', hlogN_pos.ne']; ring
    _ ≤ p * (N : ℝ) ^ 2 / (256 * (R : ℝ) ^ 2) := by
        rw [show p * (N : ℝ) ^ 2 / (256 * (R : ℝ) ^ 2) =
          (1 / 256 : ℝ) * (p * (N : ℝ) ^ 2 / (R : ℝ) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **Container lemma for Folkman numbers** (Lemma 8.2): for `3 ≤ n`,
`2 ≤ k`, `N ≥ (100 k n R(n; k))^(21 n^2)`, and `p` in the valid Folkman density range, there exists
a container family `𝒞` of size at most `exp(p N^2 / (256 R^2))` covering all strong independent
sets of `folkmanHypergraph N n k` such that `(N / (4 R))^2 ≤ #(folkmanUncovered C)` for every
`C ∈ 𝒞`. -/
theorem lemma_containers_for_folkman {N n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hN : (100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2) ≤ N)
    {p : ℝ}
    (hp_ge : 4 * 10 ^ 16 * ((k * n * ramseyNumber n k : ℕ) : ℝ) ^ 14 *
      (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ) ≤ p)
    (hp_le : p ≤ (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 2)) / (8 * (ramseyNumber n k : ℝ))) :
    ∃ 𝒞 : Finset (Finset (FolkmanVert N k)),
      (𝒞.card : ℝ) ≤ Real.exp (p * (N : ℝ) ^ 2 / (256 * (ramseyNumber n k : ℝ) ^ 2)) ∧
      (∀ I : Finset (FolkmanVert N k),
        (folkmanHypergraph N n k).IsStrongIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
      (∀ C ∈ 𝒞,
        ((N : ℝ) / (4 * (ramseyNumber n k : ℝ))) ^ 2 ≤ ((folkmanUncovered C).card : ℝ)) := by
  classical
  set R : ℕ := ramseyNumber n k
  set s : ℕ := n.choose 2
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  have hnR : n ≤ R := le_ramseyNumber (by omega)
  have hR3 : 3 ≤ R := hn.trans hnR
  have hR0 : 0 < R := by omega
  have hs1 : 1 ≤ s := (by decide : 1 ≤ 3).trans (by simpa [s] using Nat.choose_le_choose 2 hn)
  have hbase_pos : 0 < 100 * k * n * R := by positivity
  have hNR : R ≤ N := by
    calc R = 1 * 1 * 1 * R := by ring
      _ ≤ 100 * k * n * R := Nat.mul_le_mul_right R
          (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hk0) hn0)
      _ ≤ (100 * k * n * R) ^ (21 * n ^ 2) :=
          (pow_one _).symm.trans_le (Nat.pow_le_pow_right hbase_pos (by nlinarith))
      _ ≤ N := hN
  have hN_ge3 : 3 ≤ N := hR3.trans hNR
  have hN_pos : (0 : ℝ) < N := by positivity
  have hR_pos : (0 : ℝ) < R := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      (exp_one_lt_three.trans_le (by exact_mod_cast hN_ge3 : (3 : ℝ) ≤ N))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
  have hp_le1 : p ≤ 1 := by
    have hr1 : (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N))
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    exact hp_le.trans ((div_le_div_of_nonneg_right hr1 (by positivity)).trans
      (div_le_one_of_le₀ (by linarith [show (3 : ℝ) ≤ R by exact_mod_cast hR3]) (by positivity)))
  have hH_ne : (folkmanHypergraph N n k).edges.Nonempty := by
    obtain ⟨K₀, hK₀⟩ : ((Finset.univ : Finset (Fin N)).powersetCard n).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos (hnR.trans hNR)
    exact ⟨_, mem_folkmanHypergraph_edges_iff.mpr
      ⟨K₀, ⟨0, hk0⟩, (Finset.mem_powersetCard.mp hK₀).2, rfl⟩⟩
  have hvH_eq : (Fintype.card (FolkmanVert N k) : ℝ) = (N.choose 2 : ℝ) * (k : ℝ) := by
    exact_mod_cast card_folkmanVert N k
  have hvH_le_half : (Fintype.card (FolkmanVert N k) : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ 2 / 2 := by
    rw [hvH_eq]; nlinarith [choose_two_le_half_sq N]
  have hvH_ge : (k : ℝ) * (N : ℝ) ^ 2 / 4 ≤ (Fintype.card (FolkmanVert N k) : ℝ) := by
    rw [hvH_eq]; nlinarith [quarter_sq_le_choose_two (by omega : 2 ≤ N)]
  set α : ℝ := 1 / (2 * (k : ℝ))
  set β : ℝ := 1 / (16 * (k : ℝ) * (R : ℝ) ^ 2)
  set q : ℝ := p / (10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * Real.log (N : ℝ))
  set E : ℝ := ((N : ℝ) / (2 * (R : ℝ))) ^ n
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
  have hβ_pos : 0 < β := by positivity
  have hβ_lt : β < 1 := (div_lt_one (by positivity)).mpr
    (by nlinarith [show (2 : ℝ) ≤ k by exact_mod_cast hk, show (3 : ℝ) ≤ R by exact_mod_cast hR3])
  have hq_pos : 0 < q := by positivity
  have hqβ : 10 ^ 4 * (s : ℝ) ^ 5 * q ≤ β := by
    dsimp only [q, β]
    have hrew : 10 ^ 4 * (s : ℝ) ^ 5 *
        (p / (10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * Real.log (N : ℝ))) =
        p / (10 ^ 6 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * Real.log (N : ℝ)) := by field_simp [hs_pos.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hk_p : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hk0 : (1 : ℝ) ≤ k) (by omega : 1 ≤ 3)
    have hR_p : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ (by exact_mod_cast hR0) (by omega)
    have h1 : (k : ℝ) * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 4 :=
      mul_le_mul hk_p hR_p (by positivity) (by positivity)
    have hden_ge : 16 * (k : ℝ) * (R : ℝ) ^ 2 ≤
        10 ^ 6 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * Real.log (N : ℝ) :=
      (by nlinarith : 16 * (k : ℝ) * (R : ℝ) ^ 2 ≤
          10 ^ 6 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * 1).trans
        (mul_le_mul_of_nonneg_left hlogN_gt1.le (by positivity))
    exact (mul_le_mul_of_nonneg_right hp_le1 (by positivity)).trans
      (by simpa only [one_mul] using hden_ge)
  have hq_lt : q < 1 := by
    have hs5 : (1 : ℝ) ≤ (s : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hs1)
    nlinarith
  have hpoly14 : (s : ℝ) ^ 10 * (k : ℝ) ^ 4 * (R : ℝ) ^ 6 ≤ ((k * n * R : ℕ) : ℝ) ^ 14 := by
    have hs10 : (s : ℝ) ^ 10 ≤ (n : ℝ) ^ 20 :=
      (pow_le_pow_left₀ (by positivity) (choose_two_le_sq n) 10).trans_eq (by ring)
    have hn6 : (n : ℝ) ^ 6 ≤ (R : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnR) 6
    have hk14 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 14 := pow_le_pow_right₀ (by exact_mod_cast hk0) (by omega)
    have hR14 : (R : ℝ) ^ 12 ≤ (R : ℝ) ^ 14 := pow_le_pow_right₀ (by exact_mod_cast hR0) (by omega)
    calc (s : ℝ) ^ 10 * (k : ℝ) ^ 4 * (R : ℝ) ^ 6
        ≤ (n : ℝ) ^ 20 * (k : ℝ) ^ 14 * (R : ℝ) ^ 6 := by gcongr
      _ = (n : ℝ) ^ 14 * (n : ℝ) ^ 6 * (k : ℝ) ^ 14 * (R : ℝ) ^ 6 := by ring
      _ ≤ (n : ℝ) ^ 14 * (R : ℝ) ^ 6 * (k : ℝ) ^ 14 * (R : ℝ) ^ 6 := by gcongr
      _ = (k : ℝ) ^ 14 * (n : ℝ) ^ 14 * (R : ℝ) ^ 12 := by ring
      _ ≤ (k : ℝ) ^ 14 * (n : ℝ) ^ 14 * (R : ℝ) ^ 14 := by gcongr
      _ = ((k * n * R : ℕ) : ℝ) ^ 14 := by push_cast; ring
  have hq_ge : 4 * 10 ^ 6 * (s : ℝ) ^ 5 * (k : ℝ) * (R : ℝ) ^ 2 *
      (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) ≤ q := by
    dsimp only [q]; rw [le_div_iff₀ (by positivity)]
    calc 4 * 10 ^ 6 * (s : ℝ) ^ 5 * (k : ℝ) * (R : ℝ) ^ 2 *
          (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) *
          (10 ^ 10 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 4 * Real.log (N : ℝ))
        = 4 * 10 ^ 16 * ((s : ℝ) ^ 10 * (k : ℝ) ^ 4 * (R : ℝ) ^ 6) *
            ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ)) := by ring
      _ ≤ 4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14 *
            ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ)) := by gcongr
      _ = 4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14 *
            (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ) := by ring
      _ ≤ p := hp_ge
  have hVE : (Fintype.card (FolkmanVert N k) : ℝ) ≤ E := by
    refine (hvH_le_half.trans (by linarith [show (0 : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ 2 by positivity] :
      (k : ℝ) * (N : ℝ) ^ 2 / 2 ≤ (k : ℝ) * (N : ℝ) ^ 2)).trans ?_
    dsimp only [E]; rw [div_pow, le_div_iff₀ (by positivity)]
    have hk_b : k ≤ 100 * k * n * R :=
      (by ring : k = 1 * k * 1 * 1).trans_le
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) le_rfl) hn0) hR0)
    have h2R_b : 2 * R ≤ 100 * k * n * R :=
      (by ring : 2 * R = 2 * 1 * 1 * R).trans_le
        (Nat.mul_le_mul_right R (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hk0) hn0))
    have hbase_nat : k * (2 * R) ^ n ≤ N ^ (n - 2) := by
      calc k * (2 * R) ^ n
          ≤ (100 * k * n * R) * (100 * k * n * R) ^ n :=
            Nat.mul_le_mul hk_b (Nat.pow_le_pow_left h2R_b n)
        _ = (100 * k * n * R) ^ (n + 1) := (pow_succ' _ n).symm
        _ ≤ N := (Nat.pow_le_pow_right hbase_pos (by nlinarith)).trans hN
        _ ≤ N ^ (n - 2) := (pow_one N).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul_nat : k * N ^ 2 * (2 * R) ^ n ≤ N ^ n := by
      calc k * N ^ 2 * (2 * R) ^ n = k * (2 * R) ^ n * N ^ 2 := by ring
        _ ≤ N ^ (n - 2) * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hbase_nat
        _ = N ^ n := by rw [← pow_add]; congr 1; omega
    exact_mod_cast hmul_nat
  have hαβq : 10 ^ 9 * (s : ℝ) ^ 7 ≤ α * β * q * (Fintype.card (FolkmanVert N k) : ℝ) := by
    have hrpow_N : (N : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ 2 := by
      rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add hN_pos]
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_
      rw [← sub_nonneg, show -(2 : ℝ) / ((n : ℝ) + 1) + 2 - 1 =
        ((n : ℝ) - 1) / ((n : ℝ) + 1) by field_simp; ring]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (by linarith) (by positivity)
    have hN_le_prod : (N : ℝ) ≤ α * β * q * (Fintype.card (FolkmanVert N k) : ℝ) := by
      refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hq_ge (by positivity))
        hvH_ge (by positivity) (by positivity))
      dsimp only [α, β]
      rw [show 1 / (2 * (k : ℝ)) * (1 / (16 * (k : ℝ) * (R : ℝ) ^ 2)) *
          (4 * 10 ^ 6 * (s : ℝ) ^ 5 * (k : ℝ) * (R : ℝ) ^ 2 *
            (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1))) * ((k : ℝ) * (N : ℝ) ^ 2 / 4) =
          (10 ^ 6 / 32 : ℝ) * (s : ℝ) ^ 5 *
            ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ 2) by
        field_simp [hk_pos.ne', hR_pos.ne']; ring]
      have hs5 : (1 : ℝ) ≤ (s : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hs1)
      calc (N : ℝ) = 1 * (N : ℝ) := (one_mul _).symm
        _ ≤ ((10 ^ 6 / 32 : ℝ) * (s : ℝ) ^ 5) *
              ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ 2) :=
            mul_le_mul (by nlinarith) hrpow_N hN_pos.le (by positivity)
    refine le_trans ?_ hN_le_prod
    have hs7 : (s : ℝ) ^ 7 ≤ (n : ℝ) ^ 14 :=
      (pow_le_pow_left₀ (by positivity) (choose_two_le_sq n) 7).trans_eq (by ring)
    have hN_nat : 10 ^ 9 * n ^ 14 ≤ N := by
      have hn_b : n ≤ k * n * R :=
        (by ring : n = 1 * n * 1).trans_le (Nat.mul_le_mul (Nat.mul_le_mul_right n hk0) hR0)
      calc 10 ^ 9 * n ^ 14 ≤ 100 ^ 14 * (k * n * R) ^ 14 :=
            Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hn_b 14)
        _ = (100 * k * n * R) ^ 14 := by ring
        _ ≤ N := (Nat.pow_le_pow_right hbase_pos (by nlinarith)).trans hN
    exact (by gcongr : 10 ^ 9 * (s : ℝ) ^ 7 ≤ 10 ^ 9 * (n : ℝ) ^ 14).trans
      (by exact_mod_cast hN_nat)
  have hDelta : ∀ t : ℕ, 2 ≤ t → t ≤ s → ∀ T : Finset (FolkmanVert N k), T.card = t →
      ((folkmanHypergraph N n k).codegree T : ℝ) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card (FolkmanVert N k) : ℝ) :=
    fun t ht2 _ T hTc ↦ folkman_codegree_packaged_le hn hk (by omega) hq_pos
      (by linarith [show (1 : ℝ) ≤ (s : ℝ) ^ 5 from one_le_pow₀ (by exact_mod_cast hs1)])
      hq_ge ht2 T hTc
  obtain ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_good⟩ :=
    thm_main_packaged_uniformHypergraph hs1 hH_ne hα_pos hα_lt hβ_pos hβ_lt hq_pos hq_lt
      hVE hαβq hqβ hDelta
  exact ⟨𝒞, h𝒞_card.trans (Real.exp_le_exp.mpr
    (folkman_container_exp_le hn hk hN hN_ge3 hp_pos hp_le1 hp_ge)),
    h𝒞_cov, fun C hC ↦ folkman_uncovered_lower_of_good hn hk hNR C (h𝒞_good C hC)⟩

end FolkmanContainers

/-! ### 3. Probabilistic Alteration, Attainment, and Theorem Theorem 1.4 -/

section FolkmanMain

private def graphOfOffDiagSet {N : ℕ} (S : Set {e : Sym2 (Fin N) // ¬ e.IsDiag}) :
    SimpleGraph (Fin N) where
  Adj u v := ∃ h : u ≠ v, (⟨s(u, v), by simp [h]⟩ : {e : Sym2 (Fin N) // ¬ e.IsDiag}) ∈ S
  symm := ⟨fun _ _ ⟨huv, hmem⟩ ↦ ⟨huv.symm, by convert hmem using 1; ext1; exact Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private lemma mem_edgeSet_graphOfOffDiagSet {N : ℕ}
    {S : Set {e : Sym2 (Fin N) // ¬ e.IsDiag}} (e : {e : Sym2 (Fin N) // ¬ e.IsDiag}) :
    e.1 ∈ (graphOfOffDiagSet S).edgeSet ↔ e ∈ S := by
  rcases e with ⟨e₀, hnd⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mpr hnd
    simp [SimpleGraph.mem_edgeSet, graphOfOffDiagSet, huv]

private lemma p_range_nonempty_folkman {N n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hN : (100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2) ≤ N) :
    4 * 10 ^ 16 * ((k * n * ramseyNumber n k : ℕ) : ℝ) ^ 14 *
        (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ) ≤
      (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 2)) / (8 * (ramseyNumber n k : ℝ)) := by
  set R : ℕ := ramseyNumber n k
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  have hnR : n ≤ R := le_ramseyNumber (by omega)
  have hR0 : 0 < R := by omega
  have hbase_pos : 0 < 100 * k * n * R := by positivity
  have hN_ge1 : 1 ≤ N := (Nat.one_le_pow _ _ hbase_pos).trans hN
  have hN_pos : (0 : ℝ) < N := by positivity
  set ε : ℝ := 1 / (10 * (n : ℝ) ^ 2)
  have hlog_bound : Real.log (N : ℝ) ≤ 10 * (n : ℝ) ^ 2 * (N : ℝ) ^ ε := by
    have h1 : ε * Real.log (N : ℝ) ≤ (N : ℝ) ^ ε :=
      (Real.log_rpow hN_pos ε).symm.trans_le
        ((Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ε)).trans (by linarith))
    dsimp only [ε] at h1
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h1
    linarith
  have hexp_gap : 9 / (10 * (n : ℝ) ^ 2) ≤
      (2 : ℝ) / ((n : ℝ) + 1) - (2 : ℝ) / ((n : ℝ) + 2) := by
    rw [show (2 : ℝ) / ((n : ℝ) + 1) - (2 : ℝ) / ((n : ℝ) + 2) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hquad : 0 ≤ ((n : ℝ) - 3) * (11 * (n : ℝ) + 6) := by positivity
    nlinarith
  have hmain_rpow : 32 * 10 ^ 17 * ((k * n * R : ℕ) : ℝ) ^ 16 ≤
      (N : ℝ) ^ (8 / (10 * (n : ℝ) ^ 2)) := by
    have hrpow_N : (((100 * k * n * R : ℕ) : ℝ) ^ (21 * n ^ 2)) ^ (8 / (10 * (n : ℝ) ^ 2)) ≤
        (N : ℝ) ^ (8 / (10 * (n : ℝ) ^ 2)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by positivity)
    have hsimp_exp : (((100 * k * n * R : ℕ) : ℝ) ^ (21 * n ^ 2)) ^ (8 / (10 * (n : ℝ) ^ 2)) =
        ((100 * k * n * R : ℕ) : ℝ) ^ ((168 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast _ (21 * n ^ 2), ← Real.rpow_mul (by positivity)]
      congr 1; have hn_ne : (n : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn_ne]; ring
    have h16_le : ((100 * k * n * R : ℕ) : ℝ) ^ 16 ≤
        ((100 * k * n * R : ℕ) : ℝ) ^ ((168 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast _ 16]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hbase_pos) (by norm_num)
    have hconst : 32 * 10 ^ 17 * ((k * n * R : ℕ) : ℝ) ^ 16 ≤
        ((100 * k * n * R : ℕ) : ℝ) ^ 16 := by
      rw [show ((100 * k * n * R : ℕ) : ℝ) ^ 16 = (100 : ℝ) ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 16 by
        push_cast; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hconst.trans (h16_le.trans (hsimp_exp ▸ hrpow_N))
  rw [le_div_iff₀ (by positivity)]
  have hn2_le : (n : ℝ) ^ 2 ≤ ((k * n * R : ℕ) : ℝ) := by
    exact_mod_cast (show n ^ 2 ≤ k * n * R by
      calc n ^ 2 = 1 * n * n := by ring
        _ ≤ k * n * R := Nat.mul_le_mul (Nat.mul_le_mul_right n hk0) hnR)
  have hR_le : (R : ℝ) ≤ ((k * n * R : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ k * n * R by
      calc R = 1 * 1 * R := by ring
        _ ≤ k * n * R := Nat.mul_le_mul_right R (Nat.mul_le_mul hk0 hn0))
  calc 4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14 *
        (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ) * (8 * (R : ℝ))
      ≤ 4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14 *
          (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) *
          (10 * (n : ℝ) ^ 2 * (N : ℝ) ^ ε) * (8 * (R : ℝ)) := by gcongr
    _ = 32 * 10 ^ 17 * ((k * n * R : ℕ) : ℝ) ^ 14 * (n : ℝ) ^ 2 * (R : ℝ) *
          ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ ε) := by ring
    _ ≤ 32 * 10 ^ 17 * ((k * n * R : ℕ) : ℝ) ^ 14 * ((k * n * R : ℕ) : ℝ) *
          ((k * n * R : ℕ) : ℝ) *
          ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ ε) := by gcongr
    _ = (32 * 10 ^ 17 * ((k * n * R : ℕ) : ℝ) ^ 16) *
          ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ ε) := by ring
    _ ≤ (N : ℝ) ^ (8 / (10 * (n : ℝ) ^ 2)) *
          ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ ε) := by gcongr
    _ = (N : ℝ) ^ (9 / (10 * (n : ℝ) ^ 2) - (2 : ℝ) / ((n : ℝ) + 1)) := by
        dsimp only [ε]; rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 2)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN_ge1) ?_
        rw [neg_div]; linarith

private lemma folkman_expected_cliques_le {N n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hN_pos : (0 : ℝ) < N) :
    let R := ramseyNumber n k
    let p := (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 2)) / (8 * (R : ℝ))
    (N.choose (n + 1) : ℝ) * p ^ (n + 1).choose 2 ≤ p * (N : ℝ) ^ 2 / (64 * (R : ℝ) ^ 2) := by
  intro R p
  have hR3 : 3 ≤ R := hn.trans (le_ramseyNumber (by omega))
  have hR_pos : (0 : ℝ) < R := by positivity
  have hp_pos : 0 < p := by positivity
  refine (mul_le_mul_of_nonneg_right (choose_le_pow_self N (n + 1)) (by positivity)).trans ?_
  have hp_pow_n2 : p ^ (n + 2) * (N : ℝ) ^ 2 = ((8 * (R : ℝ)) ^ (n + 2))⁻¹ := by
    dsimp only [p]
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 2))) (n + 2),
      ← Real.rpow_mul hN_pos.le]
    have hexp : -(2 : ℝ) / ((n : ℝ) + 2) * ((n + 2 : ℕ) : ℝ) = -2 := by push_cast; field_simp
    rw [hexp, Real.rpow_neg hN_pos.le, Real.rpow_two, div_mul_eq_mul_div,
      inv_mul_cancel₀ (by positivity), one_div]
  have h2dvd_n1 : 2 * (n + 1).choose 2 = 2 + (n + 2) * (n - 1) := by
    have hdvd : 2 ∣ (n + 1) * n := by simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm 2, Nat.div_mul_cancel hdvd]
    zify [show 1 ≤ n by omega]; ring
  have hsq_Z : ((N : ℝ) ^ (n + 1) * p ^ (n + 1).choose 2) ^ 2 ≤
      (p * (N : ℝ) ^ 2 / (64 * (R : ℝ) ^ 2)) ^ 2 := by
    have hlhs : ((N : ℝ) ^ (n + 1) * p ^ (n + 1).choose 2) ^ 2 =
        p ^ 2 * (N : ℝ) ^ 4 * (p ^ (n + 2) * (N : ℝ) ^ 2) ^ (n - 1) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ((n + 1).choose 2) 2, h2dvd_n1,
        mul_pow, ← pow_mul, ← pow_mul, show (n + 1) * 2 = 4 + 2 * (n - 1) by omega,
        pow_add (N : ℝ) 4, pow_add p 2]
      ring
    rw [hlhs, hp_pow_n2, inv_pow, ← pow_mul]
    have hden_ge : (64 * (R : ℝ) ^ 2) ^ 2 ≤ (8 * (R : ℝ)) ^ ((n + 2) * (n - 1)) := by
      rw [show (64 * (R : ℝ) ^ 2) ^ 2 = (8 * (R : ℝ)) ^ 4 by ring]
      exact pow_le_pow_right₀ (by linarith [show (3 : ℝ) ≤ R by exact_mod_cast hR3])
        (by nlinarith [show 2 ≤ n - 1 by omega])
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden_ge) (by positivity)).trans_eq
      (by rw [← inv_pow, div_eq_mul_inv]; ring)
  nlinarith [show 0 ≤ (N : ℝ) ^ (n + 1) * p ^ (n + 1).choose 2 by positivity,
    show 0 ≤ p * (N : ℝ) ^ 2 / (64 * (R : ℝ) ^ 2) by positivity]

private lemma exists_isFolkmanGraph_of_ge {N n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hN : (100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2) ≤ N) :
    ∃ G : SimpleGraph (Fin N), IsFolkmanGraph G n k := by
  classical
  set R : ℕ := ramseyNumber n k
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  have hR3 : 3 ≤ R := hn.trans (le_ramseyNumber (by omega))
  have hR0 : 0 < R := by omega
  have hbase_pos : 0 < 100 * k * n * R := by positivity
  have hNR : R ≤ N := by
    calc R = 1 * 1 * 1 * R := by ring
      _ ≤ 100 * k * n * R := Nat.mul_le_mul_right R
          (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hk0) hn0)
      _ ≤ (100 * k * n * R) ^ (21 * n ^ 2) :=
          (pow_one _).symm.trans_le (Nat.pow_le_pow_right hbase_pos (by nlinarith))
      _ ≤ N := hN
  have hN_ge3 : 3 ≤ N := hR3.trans hNR
  have hN_pos : (0 : ℝ) < N := by positivity
  have hR_pos : (0 : ℝ) < R := by positivity
  set p : ℝ := (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 2)) / (8 * (R : ℝ))
  have hp_ge := p_range_nonempty_folkman hn hk hN
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := by
    have hr1 : (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N))
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    exact (div_le_div_of_nonneg_right hr1 (by positivity)).trans
      (div_le_one_of_le₀ (by linarith [show (3 : ℝ) ≤ R by exact_mod_cast hR3]) (by positivity))
  obtain ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_uncov⟩ := lemma_containers_for_folkman hn hk hN hp_ge le_rfl
  let Ω := {e : Sym2 (Fin N) // ¬ e.IsDiag}
  let pI : unitInterval := ⟨p, hp_pos.le, hp_le1⟩
  let μ : Measure (Set Ω) := setBer((Set.univ : Set Ω), pI)
  let cliquesN1 : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard (n + 1)
  have hcl_ne : ∀ K ∈ cliquesN1, (cliqueOffDiagEdges K).Nonempty := fun K hK ↦ by
    rw [← Finset.card_pos, card_cliqueOffDiagEdges, (Finset.mem_powersetCard.mp hK).2]
    exact Nat.choose_pos (by omega)
  let repEdge : Finset (Fin N) → Ω := fun K ↦
    if hK : K ∈ cliquesN1 then Classical.choose (hcl_ne K hK)
    else ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let activeCliques : Set Ω → Finset (Finset (Fin N)) := fun S ↦
    cliquesN1.filter (fun K ↦ ((cliqueOffDiagEdges K : Finset Ω) : Set Ω) ⊆ S)
  let deletedEdges : Set Ω → Finset Ω := fun S ↦ (activeCliques S).image repEdge
  let G' : Set Ω → SimpleGraph (Fin N) := fun S ↦
    graphOfOffDiagSet (S \ ((deletedEdges S : Finset Ω) : Set Ω))
  have hG'_cliqueFree : ∀ S : Set Ω, (G' S).CliqueFree (n + 1) := by
    intro S K ⟨hK_cl, hK_card⟩
    have hK_mem : K ∈ cliquesN1 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK_card⟩
    have hsub_S' : ((cliqueOffDiagEdges K : Finset Ω) : Set Ω) ⊆
        S \ ((deletedEdges S : Finset Ω) : Set Ω) := by
      rintro ⟨e₀, hnd⟩ he
      have he' := mem_cliqueOffDiagEdges_iff.mp (Finset.mem_coe.mp he)
      induction e₀ using Sym2.ind with
      | _ u v =>
        exact (mem_edgeSet_graphOfOffDiagSet ⟨s(u, v), hnd⟩).mp
          (hK_cl (he' u (Sym2.mem_mk_left u v)) (he' v (Sym2.mem_mk_right u v))
            (mt Sym2.mk_isDiag_iff.mpr hnd))
    have hK_act : K ∈ activeCliques S :=
      Finset.mem_filter.mpr ⟨hK_mem, hsub_S'.trans fun _ h ↦ h.1⟩
    have hrep_in : repEdge K ∈ cliqueOffDiagEdges K := by
      simp only [repEdge, hK_mem, ↓reduceDIte]; exact Classical.choose_spec (hcl_ne K hK_mem)
    exact (hsub_S' (Finset.mem_coe.mpr hrep_in)).2
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem repEdge hK_act))
  let Z : Set Ω → ℝ := fun S ↦ ((activeCliques S).card : ℝ)
  have hZ_sum_ind : Z = fun S ↦ ∑ K ∈ cliquesN1,
      ({T : Set Ω | ((cliqueOffDiagEdges K : Finset Ω) : Set Ω) ⊆ T}).indicator
        (fun _ ↦ (1 : ℝ)) S := by
    ext S; simp only [Z, activeCliques, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hsub : ((cliqueOffDiagEdges K : Finset Ω) : Set Ω) ⊆ S <;> simp [hsub]
  have hint_Z_le : ∫ S, Z S ∂μ ≤ p * (N : ℝ) ^ 2 / (64 * (R : ℝ) ^ 2) := by
    have heq : ∫ S, Z S ∂μ = (N.choose (n + 1) : ℝ) * p ^ (n + 1).choose 2 := by
      rw [hZ_sum_ind]; dsimp only
      rw [integral_finsetSum cliquesN1 fun K _ ↦
        (integrable_const (1 : ℝ)).indicator (measurableSet_subset_finset (cliqueOffDiagEdges K))]
      have heach : ∀ K ∈ cliquesN1,
          ∫ S, ({T : Set Ω | ((cliqueOffDiagEdges K : Finset Ω) : Set Ω) ⊆ T}).indicator
            (fun _ ↦ (1 : ℝ)) S ∂μ = p ^ (n + 1).choose 2 := fun K hK ↦ by
        change ∫ S, ({T : Set Ω | ((cliqueOffDiagEdges K : Finset Ω) : Set Ω) ⊆ T}).indicator
          1 S ∂μ = _
        rw [integral_indicator_one (measurableSet_subset_finset (cliqueOffDiagEdges K)),
          setBernoulli_real_subset_finset pI (Set.subset_univ _),
          card_cliqueOffDiagEdges K, (Finset.mem_powersetCard.mp hK).2]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact heq.trans_le (folkman_expected_cliques_le hn hk hN_pos)
  let badZ : Set (Set Ω) := {S : Set Ω | 2 * (∫ T, Z T ∂μ) < Z S}
  let M_low : ℝ := ((N : ℝ) / (4 * (R : ℝ))) ^ 2
  let badC : Finset (FolkmanVert N k) → Set (Set Ω) := fun C ↦
    {S : Set Ω | ((#((folkmanUncovered C).filter (· ∈ S)) : ℕ) : ℝ) ≤
      (1 - (1 / 2 : ℝ)) * M_low * (pI : ℝ)}
  have hbadZ_prob : μ.real badZ < 1 / 2 :=
    setBernoulli_markov_gt_two_mul_lt_half Set.finite_univ pI
      (fun S ↦ by rw [Set.inter_univ]) (fun S ↦ Nat.cast_nonneg _)
  have hbadC_prob : ∀ C ∈ 𝒞, μ.real (badC C) ≤
      Real.exp (-(p * (N : ℝ) ^ 2 / (128 * (R : ℝ) ^ 2))) := fun C hC ↦ by
    have htail : μ.real (badC C) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 * M_low * (pI : ℝ)) / 2) :=
      setBernoulli_card_filter_lower_tail_of_le pI (Set.subset_univ _)
        (by positivity : 0 ≤ M_low) (h𝒞_uncov C hC) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hexp_eq : -((1 / 2 : ℝ) ^ 2 * M_low * (pI : ℝ)) / 2 =
        -(p * (N : ℝ) ^ 2 / (128 * (R : ℝ) ^ 2)) := by dsimp only [M_low, pI]; ring
    exact htail.trans_eq (congrArg Real.exp hexp_eq)
  have hsum_badC : ∑ C ∈ 𝒞, μ.real (badC C) ≤ 1 / 2 := by
    have hpN2_ge : 256 * (R : ℝ) ^ 2 ≤ p * (N : ℝ) ^ 2 := by
      have hrpow_N : (1 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ 2 := by
        rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add hN_pos]
        refine Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) ?_
        rw [show -(2 : ℝ) / ((n : ℝ) + 1) + 2 = (2 * (n : ℝ)) / ((n : ℝ) + 1) by field_simp; ring]
        positivity
      have hlog1 : 1 ≤ Real.log (N : ℝ) := by
        simpa using Real.log_le_log (Real.exp_pos 1)
          (exp_one_lt_three.le.trans (by exact_mod_cast hN_ge3 : (3 : ℝ) ≤ N))
      have hR2_le : (R : ℝ) ^ 2 ≤ ((k * n * R : ℕ) : ℝ) ^ 14 := by
        have hR_le : (R : ℝ) ≤ ((k * n * R : ℕ) : ℝ) := by
          exact_mod_cast (show R ≤ k * n * R by
            calc R = 1 * 1 * R := by ring
              _ ≤ k * n * R := Nat.mul_le_mul_right R (Nat.mul_le_mul hk0 hn0))
        exact (pow_le_pow_left₀ hR_pos.le hR_le 2).trans
          (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hk0 hn0) hR0) (by omega))
      calc 256 * (R : ℝ) ^ 2
          ≤ (4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14) * 1 * 1 := by nlinarith
        _ ≤ (4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14) *
              ((N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) ^ 2) * Real.log (N : ℝ) := by gcongr
        _ = 4 * 10 ^ 16 * ((k * n * R : ℕ) : ℝ) ^ 14 *
              (N : ℝ) ^ (-(2 : ℝ) / ((n : ℝ) + 1)) * Real.log (N : ℝ) * (N : ℝ) ^ 2 := by ring
        _ ≤ p * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hp_ge (sq_nonneg _)
    calc ∑ C ∈ 𝒞, μ.real (badC C)
        ≤ (𝒞.card : ℝ) * Real.exp (-(p * (N : ℝ) ^ 2 / (128 * (R : ℝ) ^ 2))) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hbadC_prob
      _ ≤ Real.exp (p * (N : ℝ) ^ 2 / (256 * (R : ℝ) ^ 2)) *
            Real.exp (-(p * (N : ℝ) ^ 2 / (128 * (R : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right h𝒞_card (Real.exp_pos _).le
      _ = Real.exp (-(p * (N : ℝ) ^ 2 / (256 * (R : ℝ) ^ 2))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr
          (by linarith [(one_le_div (by positivity)).mpr hpN2_ge])
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  by_contra hnone
  push Not at hnone
  have huniv_sub : (Set.univ : Set (Set Ω)) ⊆ badZ ∪ ⋃ C ∈ 𝒞, badC C := by
    intro S _
    have hnot_ramsey := (not_and.mp (isFolkmanGraph_iff.not.mp (hnone (G' S)))) (hG'_cliqueFree S)
    obtain ⟨I_ind, hI_indep, hI_disj⟩ := exists_strongIndep_of_not_isEdgeRamsey (G' S) hnot_ramsey
    obtain ⟨C, hC_mem, hIC⟩ := h𝒞_cov I_ind hI_indep
    by_cases hZ_gt : 2 * (∫ T, Z T ∂μ) < Z S
    · exact Set.mem_union_left _ hZ_gt
    · refine Set.mem_union_right _ (Set.mem_biUnion hC_mem ?_)
      push Not at hZ_gt
      have hsub_del : (folkmanUncovered C).filter (· ∈ S) ⊆ deletedEdges S := fun e he ↦ by
        obtain ⟨heC, heS⟩ := Finset.mem_filter.mp he
        have he_not := (mem_edgeSet_graphOfOffDiagSet e).not.mp (hI_disj hIC e heC)
        by_contra hnd; exact he_not ⟨heS, Finset.mem_coe.not.mpr hnd⟩
      have hcard_Z : (#((folkmanUncovered C).filter (· ∈ S)) : ℝ) ≤ Z S := by
        dsimp only [Z]
        exact_mod_cast (Finset.card_le_card hsub_del).trans Finset.card_image_le
      have h2EZ : 2 * (∫ T, Z T ∂μ) ≤ (1 - (1 / 2 : ℝ)) * M_low * (pI : ℝ) := by
        linarith [show 2 * (p * (N : ℝ) ^ 2 / (64 * (R : ℝ) ^ 2)) =
          (1 - (1 / 2 : ℝ)) * M_low * (pI : ℝ) by dsimp only [M_low, pI]; ring]
      exact hcard_Z.trans (hZ_gt.trans h2EZ)
  have h1_le : 1 ≤ μ.real (badZ ∪ ⋃ C ∈ 𝒞, badC C) := by
    simpa [probReal_univ] using measureReal_mono huniv_sub (measure_ne_top μ _)
  have hunion_lt1 : μ.real (badZ ∪ ⋃ C ∈ 𝒞, badC C) < 1 :=
    calc μ.real (badZ ∪ ⋃ C ∈ 𝒞, badC C)
        ≤ μ.real badZ + μ.real (⋃ C ∈ 𝒞, badC C) := measureReal_union_le _ _
      _ ≤ μ.real badZ + ∑ C ∈ 𝒞, μ.real (badC C) := by
          linarith [measureReal_biUnion_finset_le (μ := μ) 𝒞 badC]
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le hbadZ_prob hsum_badC
      _ = 1 := by norm_num
  linarith

private lemma cliqueFree_top_fin_of_lt {m c : ℕ} (hm : m < c) :
    (⊤ : SimpleGraph (Fin m)).CliqueFree c := by
  intro s hs
  have hle : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)
  have hc := hs.card_eq; omega

/-- **Attainment of `folkmanNumber n k`**: for all positive integers `n` and `k`, there exists a
`(n, k)`-Folkman graph on `Fin (folkmanNumber n k)` (ruling out `sInf ∅ = 0` junk values). -/
theorem exists_isFolkmanGraph_folkmanNumber {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (folkmanNumber n k)), IsFolkmanGraph G n k := by
  have hne : {N : ℕ | ∃ G : SimpleGraph (Fin N), IsFolkmanGraph G n k}.Nonempty := by
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨1, ⊤, isFolkmanGraph_iff.mpr ⟨cliqueFree_top_fin_of_lt (by decide), ?_⟩⟩
      rw [SimpleGraph.isEdgeRamsey_iff]
      exact fun _ ↦ ⟨⟨0, hk⟩, ⟨⟨⟨id, fun hxy ↦ (hxy (Subsingleton.elim _ _)).elim⟩,
        Function.injective_id⟩⟩⟩
    · by_cases hn2 : n = 2
      · subst hn2
        refine ⟨2, ⊤, isFolkmanGraph_iff.mpr ⟨cliqueFree_top_fin_of_lt (by decide), ?_⟩⟩
        rw [SimpleGraph.isEdgeRamsey_iff]
        intro C
        have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
        refine ⟨C ⟨s(0, 1), h01⟩, ⟨⟨⟨id, fun {x y} hxy ↦ ?_⟩, Function.injective_id⟩⟩⟩
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
        refine ⟨hxy, ?_⟩
        fin_cases x <;> fin_cases y
        · exact (hxy rfl).elim
        · rfl
        · exact congrArg C (Subtype.ext Sym2.eq_swap)
        · exact (hxy rfl).elim
      · by_cases hk1 : k = 1
        · subst hk1
          refine ⟨n, ⊤, isFolkmanGraph_iff.mpr ⟨cliqueFree_top_fin_of_lt (by omega), ?_⟩⟩
          rw [← ramseyNumber_le_iff, ramseyNumber_one_right]
        · exact ⟨(100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2),
            exists_isFolkmanGraph_of_ge (by omega) (by omega) le_rfl⟩
  rw [folkmanNumber_def]
  exact Nat.sInf_mem hne

/-- **Polynomial-in-`R(n; k)` upper bound on Folkman numbers** (first inequality of
Theorem 1.4): for all `1 ≤ n` and `1 ≤ k`,
`folkmanNumber n k ≤ (100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2)`. -/
theorem thm_folkman_ramsey {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    folkmanNumber n k ≤ (100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2) := by
  have hR_pos : 1 ≤ ramseyNumber n k := ramseyNumber_pos hn hk
  have hbase_ge : n ≤ 100 * k * n * ramseyNumber n k := by
    calc n = 1 * n * 1 := by ring
      _ ≤ (100 * k) * n * ramseyNumber n k :=
          Nat.mul_le_mul (Nat.mul_le_mul_right n (by omega)) hR_pos
      _ = 100 * k * n * ramseyNumber n k := by ring
  have hpow_ge_n : n ≤ (100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2) :=
    hbase_ge.trans ((Nat.pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by nlinarith)))
  by_cases hn1 : n = 1
  · subst hn1; exact (folkmanNumber_one_left hk).trans hpow_ge_n
  · by_cases hn2 : n = 2
    · subst hn2; exact (folkmanNumber_two_left k).trans hpow_ge_n
    · by_cases hk1 : k = 1
      · subst hk1; exact (folkmanNumber_one_right n).trans hpow_ge_n
      · obtain ⟨G, hG⟩ := exists_isFolkmanGraph_of_ge (by omega : 3 ≤ n) (by omega : 2 ≤ k)
          (le_rfl : (100 * k * n * ramseyNumber n k) ^ (21 * n ^ 2) ≤ _)
        exact folkmanNumber_le_of_exists G hG

/-- **Main upper bound on multicolor Folkman numbers** (Theorem 1.4): there exists an
absolute constant `C > 0` such that:
1. for all `1 ≤ n` and `1 ≤ k`,
   `F(n; k) ≤ (C * k * n * R(n; k)) ^ (21 * n ^ 2)`; and
2. for all `1 ≤ n` and `2 ≤ k`,
   `(C * k * n * R(n; k)) ^ (21 * n ^ 2) ≤ exp(C * k * n ^ 3 * log k)`. -/
theorem thm_folkman :
    ∃ C : ℝ, 0 < C ∧
      (∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
        (folkmanNumber n k : ℝ) ≤
          (C * (k : ℝ) * (n : ℝ) * (ramseyNumber n k : ℝ)) ^ (21 * n ^ 2)) ∧
      (∀ ⦃n k : ℕ⦄, 1 ≤ n → 2 ≤ k →
        (C * (k : ℝ) * (n : ℝ) * (ramseyNumber n k : ℝ)) ^ (21 * n ^ 2) ≤
          Real.exp (C * (k : ℝ) * (n : ℝ) ^ 3 * Real.log (k : ℝ))) := by
  refine ⟨1000, by norm_num, fun n k hn hk ↦ ?_, fun n k hn hk ↦ ?_⟩
  · have hR : (folkmanNumber n k : ℝ) ≤
        ((100 : ℝ) * (k : ℝ) * (n : ℝ) * (ramseyNumber n k : ℝ)) ^ (21 * n ^ 2) := by
      exact_mod_cast thm_folkman_ramsey hn hk
    exact hR.trans (pow_le_pow_left₀ (by positivity)
      (by nlinarith [show 0 ≤ (k : ℝ) * (n : ℝ) * (ramseyNumber n k : ℝ) by positivity]) _)
  · have hR_pos_R : (0 : ℝ) < ramseyNumber n k := by exact_mod_cast ramseyNumber_pos hn (by omega)
    have hk_pos : (0 : ℝ) < k := by positivity
    have hn_pos : (0 : ℝ) < n := by positivity
    have hbase_pos : 0 < (1000 : ℝ) * (k : ℝ) * (n : ℝ) * (ramseyNumber n k : ℝ) := by positivity
    rw [← Real.exp_log (pow_pos hbase_pos (21 * n ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have hlog_prod : Real.log ((1000 : ℝ) * (k : ℝ) * (n : ℝ) * (ramseyNumber n k : ℝ)) =
        Real.log 1000 + Real.log (k : ℝ) + Real.log (n : ℝ) + Real.log (ramseyNumber n k : ℝ) := by
      rw [Real.log_mul (by positivity) hR_pos_R.ne',
        Real.log_mul (by positivity) hn_pos.ne', Real.log_mul (by norm_num) hk_pos.ne']
    have hlog1000 : Real.log 1000 ≤ 10 := by
      have h1000 : (1000 : ℝ) ≤ Real.exp 10 := (by norm_num : (1000 : ℝ) ≤ 2 ^ 10).trans
        ((pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 10).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num))
      exact (Real.log_le_log (by norm_num) h1000).trans_eq (Real.log_exp 10)
    have hk_log_gt1 : 1 ≤ (k : ℝ) * Real.log (k : ℝ) := by
      have hlogk : 1 / 2 ≤ Real.log (k : ℝ) :=
        half_lt_log_two.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
      nlinarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    have hkn_log_ge_n : (n : ℝ) ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
      (one_mul (n : ℝ)).symm.trans_le
        ((mul_le_mul_of_nonneg_right hk_log_gt1 hn_pos.le).trans_eq (by ring))
    have h1_le_knlog : 1 ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
      (by exact_mod_cast hn : (1 : ℝ) ≤ n).trans hkn_log_ge_n
    have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
      (one_mul (Real.log (k : ℝ))).symm.trans_le (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.mul_pos (by omega) hn : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))))
    have hlogn_le : Real.log (n : ℝ) ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
      ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)).trans hkn_log_ge_n
    have hR_pow : (ramseyNumber n k : ℝ) ≤ (k : ℝ) ^ (k * n) := by
      exact_mod_cast ramseyNumber_le_pow hn hk
    have hlogR_le :
        Real.log (ramseyNumber n k : ℝ) ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
      (Real.log_le_log hR_pos_R hR_pow).trans_eq (by rw [Real.log_pow]; push_cast; ring)
    have hk1_R : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    rw [hlog_prod]
    calc ((21 * n ^ 2 : ℕ) : ℝ) *
          (Real.log 1000 + Real.log (k : ℝ) + Real.log (n : ℝ) + Real.log (ramseyNumber n k : ℝ))
        ≤ (21 * (n : ℝ) ^ 2) * (13 * ((k : ℝ) * (n : ℝ) * Real.log (k : ℝ))) := by
          push_cast; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 273 * ((k : ℝ) * (n : ℝ) ^ 3 * Real.log (k : ℝ)) := by ring
      _ ≤ 1000 * (k : ℝ) * (n : ℝ) ^ 3 * Real.log (k : ℝ) := by
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 3)
            (Real.log_nonneg hk1_R)]

/-! ### 4. Boundary Value `F(2; 1) = 2` and `k = 1` Sharpness Counterexamples -/

/-- Exact value `folkmanNumber 2 1 = 2` at `n = 2, k = 1`. -/
theorem folkmanNumber_two_one : folkmanNumber 2 1 = 2 := by
  apply le_antisymm (folkmanNumber_one_right 2)
  obtain ⟨G, hG⟩ := exists_isFolkmanGraph_folkmanNumber (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
  let c : G.EdgeLabeling (Fin 1) := fun _ ↦ 0
  obtain ⟨_, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp (isFolkmanGraph_iff.mp hG).2 c
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- Counterexample showing that the exponential upper bound `exp(C k n^3 log k)` in
Theorem 1.4 cannot hold at `k = 1` (`n = 2`), where `log 1 = 0` forces
`exp(C * 1 * 2^3 * log 1) = 1 < 2 = F(2; 1)`. -/
theorem thm_folkman_counterexample_k_eq_one :
    ¬ ∃ C : ℝ, ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
      (folkmanNumber n k : ℝ) ≤ Real.exp (C * (k : ℝ) * (n : ℝ) ^ 3 * Real.log (k : ℝ)) := by
  rintro ⟨C, hC⟩
  have h21 := hC (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
  rw [folkmanNumber_two_one] at h21
  simp only [Nat.cast_one, Real.log_one, mul_zero, Real.exp_zero] at h21
  norm_num at h21

/-- Counterexample showing that the multinomial power bound `R(n; k) ≤ k ^ (k * n)` remarked in
Section 1.3 requires `2 ≤ k`: at `n = 2, k = 1`, `R(2; 1) = 2 > 1 = 1^2`. -/
theorem ramseyNumber_pow_counterexample_k_eq_one :
    ¬ ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k → ramseyNumber n k ≤ k ^ (k * n) := by
  intro h
  have h21 := h (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
  rw [ramseyNumber_one_right] at h21
  omega

end FolkmanMain

end Papers.arxiv_1910_09208

end
