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

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Upper Bounds on Multicolor Induced Ramsey Numbers

Formalizes Sections 1.3 and 8.2 of Balogh and Samotij, *An efficient container lemma*
(`arXiv:1910.09208v2`, `balogh2020.tex`):

1. **Induced-Ramsey hypergraph** (`InducedRamseyVert`, `inducedHyperedge`,
   `inducedRamseyHypergraph`, `inducedUncovered1`, `inducedUncovered2`): encodes monochromatic
   induced copies of `H` in `K_N` as edges of an `(|V(H)|.choose 2)`-uniform hypergraph on
   `{e : Sym2 (Fin N) // ¬ e.IsDiag} × Fin (k + 1)`.
2. **Container lemma** (`lemma_containers_for_induced_ramsey`, Lemma 8.3): applies
   `thm_main_packaged_uniformHypergraph` and `lemma_supersaturation_ramsey` to obtain at most
   `exp(N^2 / (100 * R^2))` containers with `(N / (4 * R))^2 ≤ #(X_1(C) ∪ X_2(C))` for all
   `3 ≤ n`, `2 ≤ k`, and `N ≥ (10 * n^2 * k * R)^(7 * n)`.
3. **Induced Ramsey bounds** (`exists_isInducedRamsey_inducedRamseyNumber`,
   `thm_induced_ramsey_ramsey`, `thm_induced_ramsey`, Theorem 1.5; boundary counterexample
   `inducedRamseyNumber_top_two_one`, `thm_induced_ramsey_counterexample_k_eq_one`).

## Formalization notes

In Theorem 1.5 (Section 1.3), `R_ind(H; k) ≤ (C n^2 k R(n; k))^(7 n) ≤ exp(C k n^2 log k)` is
stated for all positive integers `k` and `n`-vertex graphs `H`. At `k = 1`, `log 1 = 0` yields
`exp(0) = 1 < 2 = R_ind(K_2; 1)`. Here `thm_induced_ramsey_ramsey` and `thm_induced_ramsey` prove
the first bound for all `1 ≤ k` and the exponential bound for all `2 ≤ k` with a single `C > 0`,
and `thm_induced_ramsey_counterexample_k_eq_one` records the `k = 1, n = 2` boundary behavior.
-/

public section

namespace Papers.arxiv_1910_09208

open SimpleGraph
open scoped Finset

/-! ### 1. Induced-Ramsey Hypergraph, Uncovered Sets, and Compatibility -/

section InducedHypergraph

/-- Vertex type `{e : Sym2 (Fin N) // ¬ e.IsDiag} × Fin (k + 1)` of the induced-Ramsey hypergraph
on `K_N`, where color `0` encodes non-edges of `G` and colors `i.succ` (`i : Fin k`) encode the `k`
edge colors of `G`. -/
abbrev InducedRamseyVert (N k : ℕ) : Type :=
  {e : Sym2 (Fin N) // ¬ e.IsDiag} × Fin (k + 1)

/-- Hyperedge `(φ(E(H)) × {i.succ}) ∪ (φ(E(K_n) \ E(H)) × {0})` associated with an injection
`φ : W ↪ Fin N` and edge color `i : Fin k` (Section 8.2). -/
def inducedHyperedge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {N k : ℕ} (φ : W ↪ Fin N) (i : Fin k) :
    Finset (InducedRamseyVert N k) :=
  (Finset.univ : Finset {p : Sym2 W // ¬ p.IsDiag}).map
    { toFun := fun p ↦
        (⟨p.1.map φ, by
            obtain ⟨p₀, hp₀⟩ := p
            induction p₀ using Sym2.ind with
            | _ a b => simp [φ.injective.ne (mt Sym2.mk_isDiag_iff.mpr hp₀)]⟩,
          if Sym2.lift ⟨fun u v ↦ decide (H.Adj u v), fun u v ↦ by simp [H.adj_comm]⟩ p.1
          then i.succ else 0)
      inj' := fun _ _ h ↦
        Subtype.ext ((Sym2.map.injective φ.injective)
          (congrArg Subtype.val (congrArg Prod.fst h))) }

private lemma card_offDiagSym2_type (W : Type*) [Fintype W] [DecidableEq W] :
    Fintype.card {p : Sym2 W // ¬ p.IsDiag} = (Fintype.card W).choose 2 := by
  have heq : Fintype.card {p : Sym2 W // ¬ p.IsDiag} =
      #(⊤ : SimpleGraph W).edgeFinset := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1, by simp [p.2]⟩
        invFun := fun p ↦ ⟨p.1,
          (⊤ : SimpleGraph W).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp p.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

private lemma card_inducedHyperedge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {N k : ℕ} (φ : W ↪ Fin N) (i : Fin k) :
    #(inducedHyperedge H φ i) = (Fintype.card W).choose 2 := by
  rw [inducedHyperedge, Finset.card_map, Finset.card_univ, card_offDiagSym2_type]

private lemma card_inducedRamseyVert (N k : ℕ) :
    Fintype.card (InducedRamseyVert N k) = N.choose 2 * (k + 1) := by
  rw [Fintype.card_prod, card_offDiagSym2_type (Fin N), Fintype.card_fin, Fintype.card_fin]

/-- The `(|V(H)|.choose 2)`-uniform induced-Ramsey hypergraph on `InducedRamseyVert N k`, whose
hyperedges encode `(φ(E(H)) × {i.succ}) ∪ (φ(E(K_n) \ E(H)) × {0})` over all injections
`φ : W ↪ Fin N` and colors `i : Fin k` (Section 8.2). -/
noncomputable def inducedRamseyHypergraph (N k : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    TauCeti.UniformHypergraph ((Fintype.card W).choose 2) (InducedRamseyVert N k) where
  edges := ((Finset.univ : Finset (W ↪ Fin N)) ×ˢ (Finset.univ : Finset (Fin k))).image
    (fun p ↦ inducedHyperedge H p.1 p.2)
  edge_card A hA := by
    rcases Finset.mem_image.mp hA with ⟨⟨φ, i⟩, _, rfl⟩
    exact card_inducedHyperedge H φ i

/-- Definitional unfolding of `(inducedRamseyHypergraph N k H).edges`. -/
lemma inducedRamseyHypergraph_edges_def (N k : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (inducedRamseyHypergraph N k H).edges =
      ((Finset.univ : Finset (W ↪ Fin N)) ×ˢ (Finset.univ : Finset (Fin k))).image
        (fun p ↦ inducedHyperedge H p.1 p.2) := by rfl

/-- Membership characterization of `(inducedRamseyHypergraph N k H).edges`. -/
@[simp, grind =]
lemma mem_inducedRamseyHypergraph_edges_iff {N k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {A : Finset (InducedRamseyVert N k)} :
    A ∈ (inducedRamseyHypergraph N k H).edges ↔
      ∃ (φ : W ↪ Fin N) (i : Fin k), inducedHyperedge H φ i = A := by
  rw [inducedRamseyHypergraph_edges_def, Finset.mem_image]
  exact ⟨fun ⟨⟨φ, i⟩, _, hA⟩ ↦ ⟨φ, i, hA⟩,
    fun ⟨φ, i, hA⟩ ↦ ⟨(φ, i), Finset.mem_product.mpr ⟨Finset.mem_univ φ, Finset.mem_univ i⟩, hA⟩⟩

/-- Forced-edge set `X_1(C) = {e ∈ E(K_N) | (e, 0) ∉ C}` of a subset `C` of
`InducedRamseyVert N k` (Section 8.2). -/
def inducedUncovered1 {N k : ℕ} (C : Finset (InducedRamseyVert N k)) :
    Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
  Finset.univ.filter (fun e ↦ (e, 0) ∉ C)

/-- Definitional unfolding of `inducedUncovered1`. -/
lemma inducedUncovered1_def {N k : ℕ} (C : Finset (InducedRamseyVert N k)) :
    inducedUncovered1 C = Finset.univ.filter (fun e ↦ (e, 0) ∉ C) := by rfl

/-- Membership characterization of `inducedUncovered1 C`. -/
@[simp, grind =]
lemma mem_inducedUncovered1_iff {N k : ℕ} {C : Finset (InducedRamseyVert N k)}
    {e : {e : Sym2 (Fin N) // ¬ e.IsDiag}} :
    e ∈ inducedUncovered1 C ↔ (e, 0) ∉ C := by
  simp [inducedUncovered1]

/-- Forbidden-edge set `X_2(C) = {e ∈ E(K_N) | ∀ i : Fin k, (e, i.succ) ∉ C}` of a subset `C` of
`InducedRamseyVert N k` (Section 8.2). -/
def inducedUncovered2 {N k : ℕ} (C : Finset (InducedRamseyVert N k)) :
    Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
  Finset.univ.filter (fun e ↦ ∀ i : Fin k, (e, i.succ) ∉ C)

/-- Definitional unfolding of `inducedUncovered2`. -/
lemma inducedUncovered2_def {N k : ℕ} (C : Finset (InducedRamseyVert N k)) :
    inducedUncovered2 C = Finset.univ.filter (fun e ↦ ∀ i : Fin k, (e, i.succ) ∉ C) := by rfl

/-- Membership characterization of `inducedUncovered2 C`. -/
@[simp, grind =]
lemma mem_inducedUncovered2_iff {N k : ℕ} {C : Finset (InducedRamseyVert N k)}
    {e : {e : Sym2 (Fin N) // ¬ e.IsDiag}} :
    e ∈ inducedUncovered2 C ↔ ∀ i : Fin k, (e, i.succ) ∉ C := by
  simp [inducedUncovered2]

/-- Compatibility characterization (Section 8.2): if
`G : SimpleGraph (Fin N)` is not `k`-color induced-Ramsey for `H`, then extending a witnessing
`k`-edge-coloring of `G` by color `0` on non-edges yields a strong independent set `I` of
`inducedRamseyHypergraph N k H` such that every superset `C ⊇ I` satisfies
`X_1(C) ⊆ E(G)` and `X_2(C) ∩ E(G) = ∅`. -/
theorem exists_strongIndep_of_not_isInducedRamsey {N k : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (G : SimpleGraph (Fin N)) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hG : ¬ IsInducedRamsey G H k) :
    ∃ I : Finset (InducedRamseyVert N k),
      (inducedRamseyHypergraph N k H).IsStrongIndep I ∧
      ∀ ⦃C : Finset (InducedRamseyVert N k)⦄, I ⊆ C →
        (∀ e ∈ inducedUncovered1 C, e.1 ∈ G.edgeSet) ∧
        (∀ e ∈ inducedUncovered2 C, e.1 ∉ G.edgeSet) := by
  classical
  rw [isInducedRamsey_iff] at hG
  push Not at hG
  obtain ⟨c, hc⟩ := hG
  let colorOf : {e : Sym2 (Fin N) // ¬ e.IsDiag} → Fin (k + 1) := fun e ↦
    if he : e.1 ∈ G.edgeSet then (c ⟨e.1, he⟩).succ else 0
  let I : Finset (InducedRamseyVert N k) :=
    (Finset.univ : Finset {e : Sym2 (Fin N) // ¬ e.IsDiag}).image (fun e ↦ (e, colorOf e))
  have hmem_I_iff : ∀ (e : {e : Sym2 (Fin N) // ¬ e.IsDiag}) (j : Fin (k + 1)),
      (e, j) ∈ I ↔ colorOf e = j := fun e j ↦ by
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨_, rfl, hj⟩ ↦ hj, fun hj ↦ ⟨e, rfl, hj⟩⟩
  refine ⟨I, ?_, ?_⟩
  · rw [TauCeti.UniformHypergraph.isStrongIndep_iff]
    intro A hA hAI
    obtain ⟨φ, i, rfl⟩ := mem_inducedRamseyHypergraph_edges_iff.mp hA
    have hadj_iff : ∀ {u v : W}, G.Adj (φ u) (φ v) ↔ H.Adj u v := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp
      · let p : {p : Sym2 W // ¬ p.IsDiag} := ⟨s(u, v), by simp [huv]⟩
        let eφ : {e : Sym2 (Fin N) // ¬ e.IsDiag} := ⟨s(φ u, φ v), by simp [φ.injective.ne huv]⟩
        have hmem_edge :
            (eφ, if H.Adj u v then i.succ else 0) ∈ inducedHyperedge H φ i := by
          simp only [inducedHyperedge, Finset.mem_map, Finset.mem_univ, true_and]
          refine ⟨p, Prod.ext (Subtype.ext rfl) ?_⟩
          change (if decide (H.Adj u v) = true then i.succ else 0) = _
          simp only [decide_eq_true_eq]
        have hcol_eq : colorOf eφ = if H.Adj u v then i.succ else 0 :=
          (hmem_I_iff eφ _).mp (hAI hmem_edge)
        dsimp only [colorOf] at hcol_eq
        by_cases hHuv : H.Adj u v
        · simp only [hHuv, ↓reduceIte, iff_true] at hcol_eq ⊢
          by_contra hnotG
          have heφ_not : eφ.1 ∉ G.edgeSet := hnotG
          simp only [heφ_not, ↓reduceDIte] at hcol_eq
          exact Fin.succ_ne_zero i hcol_eq.symm
        · simp only [hHuv, ↓reduceIte, iff_false] at hcol_eq ⊢
          intro hGuv
          have heφ_in : eφ.1 ∈ G.edgeSet := hGuv
          simp only [heφ_in, ↓reduceDIte] at hcol_eq
          exact Fin.succ_ne_zero _ hcol_eq
    let φg : H ↪g G := ⟨φ, hadj_iff⟩
    obtain ⟨u, v, huv, hne_col⟩ := hc i φg
    have hne_uv : u ≠ v := H.ne_of_adj huv
    let p : {p : Sym2 W // ¬ p.IsDiag} := ⟨s(u, v), by simp [hne_uv]⟩
    let eφ : {e : Sym2 (Fin N) // ¬ e.IsDiag} := ⟨s(φ u, φ v), by simp [φ.injective.ne hne_uv]⟩
    have hmem_edge : (eφ, i.succ) ∈ inducedHyperedge H φ i := by
      simp only [inducedHyperedge, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨p, Prod.ext (Subtype.ext rfl) ?_⟩
      change (if decide (H.Adj u v) = true then i.succ else 0) = i.succ
      simp only [decide_eq_true_eq, huv, ↓reduceIte]
    have hcol_eq : colorOf eφ = i.succ := (hmem_I_iff eφ i.succ).mp (hAI hmem_edge)
    have hGuv : G.Adj (φg u) (φg v) := φg.map_rel_iff.mpr huv
    have heφ_in : eφ.1 ∈ G.edgeSet := hGuv
    dsimp only [colorOf] at hcol_eq
    simp only [heφ_in, ↓reduceDIte] at hcol_eq
    exact hne_col (Fin.succ_inj.mp hcol_eq)
  · intro C hIC
    refine ⟨fun e he1 ↦ ?_, fun e he2 hedge ↦ ?_⟩
    · by_contra hnot_edge
      have h0 : colorOf e = 0 := by simp [colorOf, hnot_edge]
      exact (mem_inducedUncovered1_iff.mp he1) (hIC ((hmem_I_iff e 0).mpr h0))
    · have hcol : colorOf e = (c ⟨e.1, hedge⟩).succ := by simp [colorOf, hedge]
      exact (mem_inducedUncovered2_iff.mp he2) (c ⟨e.1, hedge⟩) (hIC ((hmem_I_iff e _).mpr hcol))

end InducedHypergraph

/-! ### 2. Containers for the Induced-Ramsey Hypergraph
(Lemma 8.3) -/

section InducedContainers

private def cliqueOffDiag {N : ℕ} (K : Finset (Fin N)) :
    Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
  Finset.univ.filter (fun e ↦ ∀ x ∈ e.1, x ∈ K)

@[simp]
private lemma mem_cliqueOffDiag_iff {N : ℕ} {K : Finset (Fin N)}
    {e : {e : Sym2 (Fin N) // ¬ e.IsDiag}} :
    e ∈ cliqueOffDiag K ↔ ∀ x ∈ e.1, x ∈ K := by
  simp [cliqueOffDiag]

private lemma not_isDiag_map_ind {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {z : Sym2 α} (hz : ¬ z.IsDiag) : ¬ (z.map f).IsDiag := by
  induction z using Sym2.ind with
  | _ a b => simp [hf.ne (mt Sym2.mk_isDiag_iff.mpr hz)]

private lemma card_cliqueOffDiag {N : ℕ} (K : Finset (Fin N)) :
    #(cliqueOffDiag K) = K.card.choose 2 := by
  set m := K.card
  let φ : Fin m ↪o Fin N := K.orderEmbOfFin rfl
  let emb : {e : Sym2 (Fin m) // ¬ e.IsDiag} ↪ {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
    { toFun := fun e ↦ ⟨e.1.map φ, not_isDiag_map_ind φ.injective e.2⟩
      inj' := fun _ _ h ↦ Subtype.ext ((Sym2.map.injective φ.injective) (congrArg Subtype.val h)) }
  have himg : (Finset.univ : Finset {e : Sym2 (Fin m) // ¬ e.IsDiag}).map emb =
      cliqueOffDiag K := by
    ext ⟨e₁, hnd⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_cliqueOffDiag_iff]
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
        change Sym2.map φ s(a, b) = s(u, v); simp [ha, hb]
  rw [← himg, Finset.card_map, Finset.card_univ, card_offDiagSym2_type (Fin m), Fintype.card_fin]

private lemma cliqueOffDiag_inj {N : ℕ} {K₁ K₂ : Finset (Fin N)}
    (h₁ : 2 ≤ K₁.card) (h₂ : 2 ≤ K₂.card)
    (heq : cliqueOffDiag K₁ = cliqueOffDiag K₂) : K₁ = K₂ := by
  have hsub : ∀ {A B : Finset (Fin N)}, 2 ≤ A.card →
      cliqueOffDiag A ⊆ cliqueOffDiag B → A ⊆ B := by
    intro A B hA hAB x hxA
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega)
    obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hy
    let e : {e : Sym2 (Fin N) // ¬ e.IsDiag} := ⟨s(x, y), by simp [hyx.symm]⟩
    have heA : e ∈ cliqueOffDiag A := mem_cliqueOffDiag_iff.mpr fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    exact (mem_cliqueOffDiag_iff.mp (hAB heA)) x (Sym2.mem_mk_left x y)
  exact Finset.Subset.antisymm (hsub h₁ heq.le) (hsub h₂ heq.ge)

private lemma image_fst_inducedHyperedge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {N k : ℕ} (φ : W ↪ Fin N) (i : Fin k) :
    (inducedHyperedge H φ i).image Prod.fst = cliqueOffDiag (Finset.univ.map φ) := by
  ext ⟨e₀, hnd⟩
  simp only [inducedHyperedge, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and,
    mem_cliqueOffDiag_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, heq⟩ x hx
    have hmap : e₀ = p.1.map φ := (congrArg Subtype.val heq).symm
    rw [hmap] at hx
    rcases Sym2.mem_map.mp hx with ⟨w, _, rfl⟩
    exact ⟨w, rfl⟩
  · intro hsub
    induction e₀ using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mpr hnd
      obtain ⟨a, ha⟩ := hsub u (Sym2.mem_mk_left u v)
      obtain ⟨b, hb⟩ := hsub v (Sym2.mem_mk_right u v)
      subst ha hb
      have hab : a ≠ b := fun h ↦ huv (congrArg φ h)
      let p : {p : Sym2 W // ¬ p.IsDiag} := ⟨s(a, b), by simp [hab]⟩
      refine ⟨(⟨s(φ a, φ b), hnd⟩, if H.Adj a b then i.succ else 0),
        ⟨p, Prod.ext (Subtype.ext rfl) ?_⟩, rfl⟩
      change (if decide (H.Adj a b) = true then i.succ else 0) = _
      simp only [decide_eq_true_eq]

private lemma injOn_fst_inducedHyperedge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {N k : ℕ} (φ : W ↪ Fin N) (i : Fin k) :
    Set.InjOn Prod.fst (inducedHyperedge H φ i : Set (InducedRamseyVert N k)) := by
  intro q₁ hq₁ q₂ hq₂ heq
  simp only [Finset.mem_coe, inducedHyperedge, Finset.mem_map, Finset.mem_univ, true_and]
    at hq₁ hq₂
  rcases hq₁ with ⟨p₁, rfl⟩; rcases hq₂ with ⟨p₂, rfl⟩
  exact congrArg _ (Subtype.ext ((Sym2.map.injective φ.injective) (congrArg Subtype.val heq)))

private lemma exp_one_lt_three_ind : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have hprod : Real.exp (-1 / 6) * Real.exp (1 / 6) = 1 := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1 / 6) ≤ 6 / 5 := by nlinarith [Real.exp_pos (1 / 6 : ℝ)]
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 6
  have hexp6 : (Real.exp (1 / 6)) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  exact (hexp6 ▸ hpow).trans_lt (by norm_num)

private lemma half_lt_log_two_ind : (1 / 2 : ℝ) < Real.log 2 := by
  have hlog := Real.log_lt_log (Real.exp_pos 1)
    (exp_one_lt_three_ind.trans (by norm_num : (3 : ℝ) < 2 ^ 2))
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma choose_two_le_half_sq_ind (N : ℕ) : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
  have hnat : N.choose 2 * 2 ≤ N ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1))
  linarith [show (N.choose 2 : ℝ) * 2 ≤ (N : ℝ) ^ 2 by exact_mod_cast hnat]

private lemma choose_two_le_sq_ind (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
  linarith [choose_two_le_half_sq_ind n, sq_nonneg (n : ℝ)]

private lemma quarter_sq_le_choose_two_ind {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / 4 ≤ (N.choose 2 : ℝ) := by
  have h2 : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
  have hnat : N ^ 2 ≤ N.choose 2 * 4 := by
    rw [Nat.choose_two_right]
    have hmul : N * (N - 1) / 2 * 2 = N * (N - 1) := Nat.div_mul_cancel h2
    zify [show 1 ≤ N by omega] at hmul ⊢
    nlinarith
  have hR : (N : ℝ) ^ 2 ≤ (N.choose 2 : ℝ) * 4 := by exact_mod_cast hnat
  linarith

private lemma card_superset_powersetCard_le_ind {N n : ℕ} (U : Finset (Fin N))
    (hUn : U.card ≤ n) :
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
  exact (Nat.choose_le_choose _ hle1).trans
    ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans
      ((mul_comm _ _).trans_le
        ((Nat.descFactorial_eq_factorial_mul_choose N _).symm ▸ Nat.descFactorial_le_pow N _)))

private lemma two_mul_pred_le_mul_ind {t m n : ℕ} (ht2 : 2 ≤ t) (ht_le : t ≤ m.choose 2)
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

private noncomputable def orderedInducedHypergraph {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (N k : ℕ) :
    TauCeti.UniformHypergraph ((Fintype.card W).choose 2) (InducedRamseyVert N k) where
  edges := ((((Finset.univ : Finset (Fin N)).powersetCard (Fintype.card W)).attach) ×ˢ
      (Finset.univ : Finset (Fin k))).image
    (fun p ↦ inducedHyperedge H ((Fintype.equivFin W).toEmbedding.trans
      (p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2).toEmbedding) p.2)
  edge_card A hA := by
    rcases Finset.mem_image.mp hA with ⟨⟨⟨K, hK⟩, i⟩, _, rfl⟩
    exact card_inducedHyperedge H _ i

private lemma range_canonical_emb {W : Type*} [Fintype W] {N : ℕ}
    (K : Finset (Fin N)) (hK : K ∈ (Finset.univ : Finset (Fin N)).powersetCard (Fintype.card W)) :
    Finset.univ.map ((Fintype.equivFin W).toEmbedding.trans
      (K.orderEmbOfFin (Finset.mem_powersetCard.mp hK).2).toEmbedding) = K := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ K.orderEmbOfFin_mem (Finset.mem_powersetCard.mp hK).2 _, fun hxK ↦ ?_⟩
  have hrange := K.range_orderEmbOfFin (Finset.mem_powersetCard.mp hK).2
  obtain ⟨a, rfl⟩ : ∃ a : Fin (Fintype.card W),
      K.orderEmbOfFin (Finset.mem_powersetCard.mp hK).2 a = x := by
    rw [← Set.mem_range, hrange]; exact hxK
  exact ⟨(Fintype.equivFin W).symm a, by simp⟩

private lemma orderedInducedHypergraph_codegree_bound {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {N k t : ℕ} (ht2 : 2 ≤ t)
    (T : Finset (InducedRamseyVert N k)) (hTcard : T.card = t) :
    (orderedInducedHypergraph H N k).codegree T = 0 ∨
      ∃ m : ℕ, 3 ≤ m ∧ m ≤ Fintype.card W ∧ t ≤ m.choose 2 ∧
        (orderedInducedHypergraph H N k).codegree T ≤ k * N ^ (Fintype.card W - m) := by
  set n := Fintype.card W
  set H_ord := orderedInducedHypergraph H N k
  by_cases hzero : H_ord.codegree T = 0
  · exact Or.inl hzero
  · right
    rw [TauCeti.UniformHypergraph.codegree_def] at hzero ⊢
    obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    obtain ⟨hA₀_edge, hTA₀⟩ := Finset.mem_filter.mp hA₀
    rcases Finset.mem_image.mp hA₀_edge with ⟨⟨⟨K₀, hK₀⟩, i₀⟩, -, rfl⟩
    have hinj_T : Set.InjOn Prod.fst (T : Set (InducedRamseyVert N k)) :=
      (injOn_fst_inducedHyperedge H _ i₀).mono (Finset.coe_subset.mpr hTA₀)
    let T₁ : Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} := T.image Prod.fst
    have hT₁_card : T₁.card = t := (Finset.card_image_of_injOn hinj_T).trans hTcard
    let U : Finset (Fin N) := T₁.biUnion (fun e ↦ e.1.toFinset)
    have hT₁_sub : T₁ ⊆ cliqueOffDiag U := fun e he ↦
      mem_cliqueOffDiag_iff.mpr fun x hx ↦
        Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩
    have ht_le_U : t ≤ U.card.choose 2 := by
      rw [← hT₁_card, ← card_cliqueOffDiag U]; exact Finset.card_le_card hT₁_sub
    have hUK₀ : U ⊆ K₀ := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨e, heT₁, hxe⟩
      rcases Finset.mem_image.mp heT₁ with ⟨p, hpT, rfl⟩
      have hp_img := Finset.mem_image_of_mem Prod.fst (hTA₀ hpT)
      rw [image_fst_inducedHyperedge, range_canonical_emb K₀ hK₀] at hp_img
      exact mem_cliqueOffDiag_iff.mp hp_img x (Sym2.mem_toFinset.mp hxe)
    have hU_le_n : U.card ≤ n :=
      (Finset.card_le_card hUK₀).trans_eq (Finset.mem_powersetCard.mp hK₀).2
    have h3_le_U : 3 ≤ U.card := by
      by_contra hlt3
      have hch := Nat.choose_le_choose 2 (by omega : U.card ≤ 2)
      have : U.card.choose 2 ≤ 1 := by simpa using hch
      omega
    refine ⟨U.card, h3_le_U, hU_le_n, ht_le_U, ?_⟩
    let cliquesN := (Finset.univ : Finset (Fin N)).powersetCard n
    let supU := cliquesN.attach.filter (fun K ↦ U ⊆ K.1)
    have hsub_img : H_ord.edges.filter (T ⊆ ·) ⊆
        (supU ×ˢ (Finset.univ : Finset (Fin k))).image
          (fun p ↦ inducedHyperedge H ((Fintype.equivFin W).toEmbedding.trans
            (p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2).toEmbedding) p.2) := by
      intro A hA
      obtain ⟨hA_edge, hTA⟩ := Finset.mem_filter.mp hA
      rcases Finset.mem_image.mp hA_edge with ⟨⟨⟨K, hK⟩, i⟩, -, rfl⟩
      have hUK : U ⊆ K := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨e, heT₁, hxe⟩
        rcases Finset.mem_image.mp heT₁ with ⟨p, hpT, rfl⟩
        have hp_img := Finset.mem_image_of_mem Prod.fst (hTA hpT)
        rw [image_fst_inducedHyperedge, range_canonical_emb K hK] at hp_img
        exact mem_cliqueOffDiag_iff.mp hp_img x (Sym2.mem_toFinset.mp hxe)
      exact Finset.mem_image.mpr ⟨(⟨K, hK⟩, i), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hUK⟩, Finset.mem_univ i⟩, rfl⟩
    have hcard_supU : #supU = #(cliquesN.filter (fun K ↦ U ⊆ K)) :=
      Finset.card_bij (fun K _ ↦ K.1)
        (fun K hK ↦ Finset.mem_filter.mpr ⟨K.2, (Finset.mem_filter.mp hK).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun K hK ↦ ⟨⟨K, (Finset.mem_filter.mp hK).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hK).2⟩, rfl⟩)
    calc #(H_ord.edges.filter (T ⊆ ·))
        ≤ #(supU ×ˢ (Finset.univ : Finset (Fin k))) :=
          (Finset.card_le_card hsub_img).trans Finset.card_image_le
      _ = k * #(cliquesN.filter (fun K ↦ U ⊆ K)) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hcard_supU, mul_comm]
      _ ≤ k * N ^ (n - U.card) :=
          Nat.mul_le_mul_left k (card_superset_powersetCard_le_ind U hU_le_n)

private lemma induced_codegree_div_eq {a b c P k B : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (hB : B ≠ 0) :
    k * a * (P * b) / (k ^ 2 * B) = P * ((a * b * c / B) / (k * c)) := by
  field_simp

private lemma induced_codegree_packaged_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {N k t : ℕ}
    (hn : 3 ≤ Fintype.card W) (hk : 2 ≤ k)
    (hN : (10 * (Fintype.card W) ^ 2 * k * ramseyNumber (Fintype.card W) k) ^
      (7 * Fintype.card W) ≤ N)
    (ht2 : 2 ≤ t) (T : Finset (InducedRamseyVert N k)) (hTcard : T.card = t) :
    let n := Fintype.card W
    let R := ramseyNumber n k
    let s := n.choose 2
    let q : ℝ := 1 / (10 ^ 9 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5)
    let E : ℝ := ((N : ℝ) / (2 * (R : ℝ))) ^ n
    ((orderedInducedHypergraph H N k).codegree T : ℝ) ≤
      (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E /
        (Fintype.card (InducedRamseyVert N k) : ℝ) := by
  intro n R s q E
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  have hnR : n ≤ R := le_ramseyNumber (by omega)
  have hR3 : 3 ≤ R := hn.trans hnR
  have hR0 : 0 < R := by omega
  have hs1 : 1 ≤ s := by
    have hch := Nat.choose_le_choose 2 hn
    have : 3 ≤ s := by simpa [s] using hch
    omega
  have hbase_pos : 0 < 10 * n ^ 2 * k * R := by positivity
  have hN2 : 2 ≤ N := by
    have h1 : 2 ≤ 10 * n ^ 2 * k * R := by
      calc 2 ≤ 10 * 1 * 1 * 1 := by decide
        _ ≤ 10 * n ^ 2 * k * R := Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow 2 n hn0)) hk0) hR0
    exact h1.trans ((pow_one _).symm.trans_le
      ((Nat.pow_le_pow_right hbase_pos (by omega)).trans hN))
  have hN_pos : (0 : ℝ) < N := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hR_pos : (0 : ℝ) < R := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  rcases orderedInducedHypergraph_codegree_bound H ht2 T hTcard with
    hzero | ⟨m, hm3, hmn, ht_le_m, hcod⟩
  · rw [hzero, Nat.cast_zero]; positivity
  · set ratio : ℝ := q / (10 ^ 6 * (s : ℝ) ^ 5)
    have hratio_pos : 0 < ratio := by positivity
    have hratio_le1 : ratio ≤ 1 := by
      have hs5 : (1 : ℝ) ≤ (s : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hs1)
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk0)
      have hR5' : (1 : ℝ) ≤ (R : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hR0)
      have hq1 : q ≤ 1 := div_le_one_of_le₀ (by
        calc (1 : ℝ) ≤ 10 ^ 9 * 1 * 1 * 1 := by norm_num
          _ ≤ 10 ^ 9 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5 := by gcongr) (by positivity)
      exact div_le_one_of_le₀ (hq1.trans (by linarith)) (by positivity)
    have hinv_le : ratio⁻¹ ≤ 10 ^ 12 * (n : ℝ) ^ 20 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5 := by
      have hinv_eq : ratio⁻¹ = 10 ^ 15 * (s : ℝ) ^ 10 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5 := by
        dsimp only [ratio, q]; field_simp [hs_pos.ne', hk_pos.ne', hR_pos.ne']
      rw [hinv_eq]
      have hs10 : (s : ℝ) ^ 10 ≤ (n : ℝ) ^ 20 / 1024 := by
        calc (s : ℝ) ^ 10 ≤ ((n : ℝ) ^ 2 / 2) ^ 10 :=
              pow_le_pow_left₀ (by positivity) (choose_two_le_half_sq_ind n) 10
          _ = (n : ℝ) ^ 20 / 1024 := by ring
      calc 10 ^ 15 * (s : ℝ) ^ 10 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5
          ≤ 10 ^ 15 * ((n : ℝ) ^ 20 / 1024) * (k : ℝ) ^ 3 * (R : ℝ) ^ 5 := by gcongr
        _ = (10 ^ 15 / 1024 : ℝ) * (n : ℝ) ^ 20 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5 := by ring
        _ ≤ 10 ^ 12 * (n : ℝ) ^ 20 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5 := by gcongr; norm_num
    have hbase_ge : ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) ^ 2 ≤ ratio ^ (n + 1) * (N : ℝ) ^ 2 := by
      rw [← inv_inv (ratio ^ (n + 1)), ← inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1 : (ratio⁻¹) ^ (n + 1) ≤
          (10 ^ 12 : ℝ) ^ (n + 1) * (n : ℝ) ^ (20 * (n + 1)) *
            (k : ℝ) ^ (3 * (n + 1)) * (R : ℝ) ^ (5 * (n + 1)) := by
        refine (pow_le_pow_left₀ (by positivity) hinv_le (n + 1)).trans_eq ?_
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have h2 : ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) ^ 2 =
          4 ^ n * (k : ℝ) ^ 4 * (R : ℝ) ^ (2 * n) := by
        have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, mul_pow (2 : ℝ), mul_pow ((2 : ℝ) ^ n), h4, ← pow_mul (R : ℝ), mul_comm n 2]
        ring
      have hN2_nat : 4 ^ n * (10 ^ 12) ^ (n + 1) * n ^ (20 * (n + 1)) *
          k ^ (3 * (n + 1) + 4) * R ^ (5 * (n + 1) + 2 * n) ≤ N ^ 2 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n from hn)
        have hconst : 4 ^ n * (10 ^ 12) ^ (n + 1) ≤
            10 ^ (14 * n) * 2 ^ (11 * n - 7) * 3 ^ (7 * n - 5) := by
          rw [hd]
          have hL : 4 ^ (d + 3) * (10 ^ 12) ^ (d + 3 + 1) =
              64 * 10 ^ 48 * (4 * 10 ^ 12) ^ d := by
            rw [← pow_mul 10 12, mul_pow, ← pow_mul 10 12 d]
            calc 4 ^ (d + 3) * 10 ^ (12 * (d + 3 + 1))
                = (4 ^ 3 * 4 ^ d) * (10 ^ 48 * 10 ^ (12 * d)) := by
                    rw [pow_add 4 d 3, mul_comm (4 ^ d), show 12 * (d + 3 + 1) = 48 + 12 * d by
                      omega, pow_add]
              _ = 64 * 10 ^ 48 * (4 ^ d * 10 ^ (12 * d)) := by ring
          have hR_eq : 10 ^ (14 * (d + 3)) * 2 ^ (11 * (d + 3) - 7) * 3 ^ (7 * (d + 3) - 5) =
              (10 ^ 42 * 2 ^ 26 * 3 ^ 16) * (10 ^ 14 * 2 ^ 11 * 3 ^ 7) ^ d := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            rw [show 14 * (d + 3) = 42 + 14 * d by omega,
              show 11 * (d + 3) - 7 = 26 + 11 * d by omega,
              show 7 * (d + 3) - 5 = 16 + 7 * d by omega, pow_add, pow_add, pow_add]
            ring
          rw [hL, hR_eq]
          exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) d)
        have hn_p : n ^ (20 * (n + 1)) ≤ (n ^ 2) ^ (14 * n) := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right hn0 (by omega)
        have hk_split : 2 ^ (11 * n - 7) * k ^ (3 * (n + 1) + 4) ≤ k ^ (14 * n) := by
          calc 2 ^ (11 * n - 7) * k ^ (3 * (n + 1) + 4)
              ≤ k ^ (11 * n - 7) * k ^ (3 * (n + 1) + 4) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
            _ = k ^ (14 * n) := by rw [← pow_add]; congr 1; omega
        have hR_split : 3 ^ (7 * n - 5) * R ^ (5 * (n + 1) + 2 * n) ≤ R ^ (14 * n) := by
          calc 3 ^ (7 * n - 5) * R ^ (5 * (n + 1) + 2 * n)
              ≤ R ^ (7 * n - 5) * R ^ (5 * (n + 1) + 2 * n) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR3 _)
            _ = R ^ (14 * n) := by rw [← pow_add]; congr 1; omega
        calc 4 ^ n * (10 ^ 12) ^ (n + 1) * n ^ (20 * (n + 1)) *
              k ^ (3 * (n + 1) + 4) * R ^ (5 * (n + 1) + 2 * n)
            ≤ (10 ^ (14 * n) * 2 ^ (11 * n - 7) * 3 ^ (7 * n - 5)) * (n ^ 2) ^ (14 * n) *
              k ^ (3 * (n + 1) + 4) * R ^ (5 * (n + 1) + 2 * n) := by gcongr
          _ = 10 ^ (14 * n) * (n ^ 2) ^ (14 * n) *
              (2 ^ (11 * n - 7) * k ^ (3 * (n + 1) + 4)) *
              (3 ^ (7 * n - 5) * R ^ (5 * (n + 1) + 2 * n)) := by ring
          _ ≤ 10 ^ (14 * n) * (n ^ 2) ^ (14 * n) * k ^ (14 * n) * R ^ (14 * n) := by gcongr
          _ = ((10 * n ^ 2 * k * R) ^ (7 * n)) ^ 2 := by
              rw [← pow_mul _ (7 * n) 2, show 7 * n * 2 = 14 * n by omega,
                ← mul_pow, ← mul_pow, ← mul_pow]
          _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      calc ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) ^ 2 * (ratio⁻¹) ^ (n + 1)
          ≤ (4 ^ n * (k : ℝ) ^ 4 * (R : ℝ) ^ (2 * n)) *
              ((10 ^ 12 : ℝ) ^ (n + 1) * (n : ℝ) ^ (20 * (n + 1)) *
                (k : ℝ) ^ (3 * (n + 1)) * (R : ℝ) ^ (5 * (n + 1))) := by
            rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 ^ n * (10 ^ 12 : ℝ) ^ (n + 1) * (n : ℝ) ^ (20 * (n + 1)) *
              (k : ℝ) ^ (3 * (n + 1) + 4) * (R : ℝ) ^ (5 * (n + 1) + 2 * n) := by
            rw [pow_add (k : ℝ), pow_add (R : ℝ)]; ring
        _ ≤ (N : ℝ) ^ 2 := by exact_mod_cast hN2_nat
    have h1_le_lhs : 1 ≤ ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) ^ 2 :=
      one_le_pow₀ (by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        have : (1 : ℝ) ≤ (2 * (R : ℝ)) ^ n :=
          one_le_pow₀ (by linarith [show (1 : ℝ) ≤ R by exact_mod_cast hR0])
        nlinarith)
    have hpow_m2 : ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) ^ 2 ≤
        (ratio ^ (n + 1) * (N : ℝ) ^ 2) ^ (m - 2) :=
      (pow_one _).symm.trans_le ((pow_le_pow_right₀ h1_le_lhs (by omega)).trans
        (pow_le_pow_left₀ (by positivity) hbase_ge (m - 2)))
    have hratio_mono : ratio ^ ((n + 1) * (m - 2)) ≤ ratio ^ (2 * (t - 1)) :=
      pow_le_pow_of_le_one hratio_pos.le hratio_le1 (two_mul_pred_le_mul_ind ht2 ht_le_m hm3 hmn)
    have hsq_comb : ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) ^ 2 ≤
        (ratio ^ (t - 1) * (N : ℝ) ^ (m - 2)) ^ 2 := by
      calc ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) ^ 2
          ≤ (ratio ^ (n + 1) * (N : ℝ) ^ 2) ^ (m - 2) := hpow_m2
        _ = ratio ^ ((n + 1) * (m - 2)) * (N : ℝ) ^ (2 * (m - 2)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ ratio ^ (2 * (t - 1)) * (N : ℝ) ^ (2 * (m - 2)) :=
            mul_le_mul_of_nonneg_right hratio_mono (by positivity)
        _ = (ratio ^ (t - 1) * (N : ℝ) ^ (m - 2)) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    have hunsquared : (k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n ≤
        ratio ^ (t - 1) * (N : ℝ) ^ (m - 2) := by
      nlinarith [show 0 ≤ (k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n by positivity,
        show 0 ≤ ratio ^ (t - 1) * (N : ℝ) ^ (m - 2) by positivity]
    have hvH_eq : (Fintype.card (InducedRamseyVert N k) : ℝ) =
        (N.choose 2 : ℝ) * ((k : ℝ) + 1) := by rw [card_inducedRamseyVert]; push_cast; ring
    have hvH_le : (Fintype.card (InducedRamseyVert N k) : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ 2 := by
      rw [hvH_eq]
      have hk1_le : (k : ℝ) + 1 ≤ (3 / 2 : ℝ) * (k : ℝ) := by
        linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
      nlinarith [choose_two_le_half_sq_ind N]
    have hvH_pos : 0 < (Fintype.card (InducedRamseyVert N k) : ℝ) := by
      rw [hvH_eq]
      have : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos hN2
      positivity
    have hcod_R : ((orderedInducedHypergraph H N k).codegree T : ℝ) ≤
        (k : ℝ) * (N : ℝ) ^ (n - m) := by exact_mod_cast hcod
    refine hcod_R.trans ?_
    have hEV_ge : E / ((k : ℝ) * (N : ℝ) ^ 2) ≤
        E / (Fintype.card (InducedRamseyVert N k) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hvH_pos hvH_le
    calc (k : ℝ) * (N : ℝ) ^ (n - m)
        = (k : ℝ) * (N : ℝ) ^ (n - m) * ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) /
            ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) := by field_simp [hk_pos.ne', hR_pos.ne']
      _ ≤ (k : ℝ) * (N : ℝ) ^ (n - m) * (ratio ^ (t - 1) * (N : ℝ) ^ (m - 2)) /
            ((k : ℝ) ^ 2 * (2 * (R : ℝ)) ^ n) := by gcongr
      _ = ratio ^ (t - 1) * (E / ((k : ℝ) * (N : ℝ) ^ 2)) := by
          have hNpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - m) * (N : ℝ) ^ (m - 2) * (N : ℝ) ^ 2 := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          dsimp only [E]
          rw [div_pow (N : ℝ), hNpow]
          exact induced_codegree_div_eq (by positivity) hk_pos.ne' (by positivity)
      _ ≤ ratio ^ (t - 1) * E / (Fintype.card (InducedRamseyVert N k) : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hEV_ge (by positivity)

private lemma induced_uncovered_lower_of_good {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {N k : ℕ}
    (hn : 3 ≤ Fintype.card W) (hk : 2 ≤ k)
    (hNR : ramseyNumber (Fintype.card W) k ≤ N)
    (C : Finset (InducedRamseyVert N k))
    (hgood : (C.card : ℝ) ≤
        (1 / (3 * (k : ℝ))) * (Fintype.card (InducedRamseyVert N k) : ℝ) ∨
      ∃ U_sp ⊆ C,
        (1 - 1 / (16 * (k : ℝ) * (ramseyNumber (Fintype.card W) k : ℝ) ^ 2)) *
          (C.card : ℝ) ≤ (U_sp.card : ℝ) ∧
        (#((orderedInducedHypergraph H N k).induce U_sp).edges : ℝ) <
          ((N : ℝ) / (2 * (ramseyNumber (Fintype.card W) k : ℝ))) ^ Fintype.card W) :
    ((N : ℝ) / (4 * (ramseyNumber (Fintype.card W) k : ℝ))) ^ 2 ≤
      (#(inducedUncovered1 C ∪ inducedUncovered2 C) : ℝ) := by
  classical
  set n : ℕ := Fintype.card W
  set R : ℕ := ramseyNumber n k
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hnR : n ≤ R := le_ramseyNumber hk1
  have hN2 : 2 ≤ N := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hvH_eq : (Fintype.card (InducedRamseyVert N k) : ℝ) =
      (N.choose 2 : ℝ) * ((k : ℝ) + 1) := by rw [card_inducedRamseyVert]; push_cast; ring
  have hk1_le : (k : ℝ) + 1 ≤ (3 / 2 : ℝ) * (k : ℝ) := by
    linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  set XC := inducedUncovered1 C ∪ inducedUncovered2 C
  by_contra hlt_XC
  push Not at hlt_XC
  rcases hgood with hC_small | ⟨U_sp, hUC, hU_card, hU_edges⟩
  · have hcompl_sub : Finset.univ \ XC ⊆ C.image Prod.fst := by
      intro e he
      have hnot1 : e ∉ inducedUncovered1 C :=
        fun h ↦ (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
      rw [mem_inducedUncovered1_iff, Classical.not_not] at hnot1
      exact Finset.mem_image.mpr ⟨(e, 0), hnot1, rfl⟩
    have hcard_compl : N.choose 2 - #XC ≤ C.card := by
      have h1 := (Finset.card_le_card hcompl_sub).trans Finset.card_image_le
      rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_offDiagSym2_type (Fin N), Fintype.card_fin] at h1
    have hle_univ : #XC ≤ N.choose 2 := by
      calc #XC ≤ Fintype.card {e : Sym2 (Fin N) // ¬ e.IsDiag} := Finset.card_le_univ XC
        _ = N.choose 2 := by rw [card_offDiagSym2_type (Fin N), Fintype.card_fin]
    have hcard_compl_R : (N.choose 2 : ℝ) - (#XC : ℝ) ≤ (C.card : ℝ) := by
      rw [← Nat.cast_sub hle_univ]; exact_mod_cast hcard_compl
    have hC_half : (C.card : ℝ) ≤ (N.choose 2 : ℝ) / 2 := by
      calc (C.card : ℝ)
          ≤ (1 / (3 * (k : ℝ))) * ((N.choose 2 : ℝ) * ((k : ℝ) + 1)) := by rwa [hvH_eq] at hC_small
        _ ≤ (1 / (3 * (k : ℝ))) * ((N.choose 2 : ℝ) * ((3 / 2 : ℝ) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hk1_le (Nat.cast_nonneg _)) (by positivity)
        _ = (N.choose 2 : ℝ) / 2 := by field_simp [hk_pos.ne']
    have hXC_ge_eight : (N : ℝ) ^ 2 / 8 ≤ (#XC : ℝ) := by
      linarith [quarter_sq_le_choose_two_ind hN2]
    have h16 : ((N : ℝ) / (4 * (R : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 / 8 := by
      rw [show ((N : ℝ) / (4 * (R : ℝ))) ^ 2 = (N : ℝ) ^ 2 / (16 * (R : ℝ) ^ 2) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
      nlinarith
    linarith
  · set β : ℝ := 1 / (16 * (k : ℝ) * (R : ℝ) ^ 2)
    have hβ_pos : 0 < β := by positivity
    let XW := inducedUncovered1 U_sp ∪ inducedUncovered2 U_sp
    have hXW_diff_sub : XW \ XC ⊆ (C \ U_sp).image Prod.fst := by
      intro e he
      obtain ⟨heW, he_notC⟩ := Finset.mem_sdiff.mp he
      rw [Finset.mem_union] at heW he_notC
      push Not at he_notC
      rcases heW with heW1 | heW2
      · have heC0 : (e, 0) ∈ C := by
          have := he_notC.1; rwa [mem_inducedUncovered1_iff, Classical.not_not] at this
        exact Finset.mem_image.mpr
          ⟨(e, 0), Finset.mem_sdiff.mpr ⟨heC0, mem_inducedUncovered1_iff.mp heW1⟩, rfl⟩
      · have hex : ∃ i : Fin k, (e, i.succ) ∈ C := by
          have := he_notC.2; rw [mem_inducedUncovered2_iff] at this; push Not at this; exact this
        obtain ⟨i, hiC⟩ := hex
        exact Finset.mem_image.mpr
          ⟨(e, i.succ), Finset.mem_sdiff.mpr ⟨hiC, (mem_inducedUncovered2_iff.mp heW2) i⟩, rfl⟩
    have hCW_card : ((C \ U_sp).card : ℝ) ≤ (3 / 64 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 := by
      have hdiff_R : ((C \ U_sp).card : ℝ) ≤ β * (C.card : ℝ) := by
        have : ((C \ U_sp).card : ℝ) = (C.card : ℝ) - (U_sp.card : ℝ) := by
          rw [Finset.card_sdiff_of_subset hUC, Nat.cast_sub (Finset.card_le_card hUC)]
        linarith
      have hvH_le_34 : (Fintype.card (InducedRamseyVert N k) : ℝ) ≤
          (3 / 4 : ℝ) * (k : ℝ) * (N : ℝ) ^ 2 := by
        rw [hvH_eq]; nlinarith [choose_two_le_half_sq_ind N]
      calc ((C \ U_sp).card : ℝ)
          ≤ β * (Fintype.card (InducedRamseyVert N k) : ℝ) :=
            hdiff_R.trans (mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (Finset.card_le_univ C)) hβ_pos.le)
        _ ≤ β * ((3 / 4 : ℝ) * (k : ℝ) * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hvH_le_34 hβ_pos.le
        _ = (3 / 64 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 := by
            dsimp only [β]; field_simp [hk_pos.ne', hR_pos.ne']; ring
    have hXW_lt : (#XW : ℝ) < (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 := by
      have hnat : #XW ≤ #XC + (C \ U_sp).card := by
        have hunion : XW ⊆ XC ∪ (XW \ XC) := fun e he ↦
          if heC : e ∈ XC then Finset.mem_union_left _ heC
          else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, heC⟩)
        exact ((Finset.card_le_card hunion).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add_left ((Finset.card_le_card hXW_diff_sub).trans Finset.card_image_le) _)
      have hR_sum : (#XW : ℝ) ≤ (#XC : ℝ) + ((C \ U_sp).card : ℝ) := by exact_mod_cast hnat
      have h1 : ((N : ℝ) / (4 * (R : ℝ))) ^ 2 + (3 / 64 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 =
          (7 / 64 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 := by ring
      have hpos_NR : 0 < ((N : ℝ) / (R : ℝ)) ^ 2 := by positivity
      linarith
    let pickColor : {e : Sym2 (Fin N) // ¬ e.IsDiag} → Fin (k + 1) := fun e ↦
      if heW : e ∈ XW then Fin.last k
      else Fin.castSucc (Classical.choose (by
        have hnot2 : e ∉ inducedUncovered2 U_sp := fun h2 ↦ heW (Finset.mem_union_right _ h2)
        rw [mem_inducedUncovered2_iff] at hnot2; push Not at hnot2; exact hnot2))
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
    · have hextra_le : extraEdges.card ≤ #XW := by
        refine (Finset.card_le_card (show extraEdges ⊆ XW.image Subtype.val from ?_)).trans
          Finset.card_image_le
        intro e he
        obtain ⟨_, h, hcol⟩ := Finset.mem_filter.mp he
        let e' : {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
          ⟨e, (⊤ : SimpleGraph (Fin N)).not_isDiag_of_mem_edgeSet h⟩
        refine Finset.mem_image.mpr ⟨e', ?_, rfl⟩
        by_contra hnot
        change pickColor e' = Fin.last k at hcol
        simp only [pickColor, hnot, ↓reduceDIte] at hcol
        exact Fin.castSucc_ne_last _ hcol
      linarith [show (extraEdges.card : ℝ) ≤ (#XW : ℝ) by exact_mod_cast hextra_le]
    · let canonicalEmb : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, W ↪ Fin N :=
        fun S hS ↦ (Fintype.equivFin W).toEmbedding.trans
          (S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2).toEmbedding
      let toEdge : ∀ S ∈ monoCliques, Finset (InducedRamseyVert N k) := fun S hS ↦
        inducedHyperedge H (canonicalEmb S (Finset.mem_filter.mp hS).1)
          (Classical.choose (Finset.mem_filter.mp hS).2)
      have hmem_ind : ∀ (S : Finset (Fin N)) (hS : S ∈ monoCliques),
          toEdge S hS ∈ ((orderedInducedHypergraph H N k).induce U_sp).edges := by
        intro S hS
        set hS_cl := (Finset.mem_filter.mp hS).1
        set iS : Fin k := Classical.choose (Finset.mem_filter.mp hS).2
        have hiS_spec := Classical.choose_spec (Finset.mem_filter.mp hS).2
        rw [TauCeti.UniformHypergraph.mem_induce_edges_iff]
        refine ⟨Finset.mem_image.mpr ⟨(⟨S, hS_cl⟩, iS),
          Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ iS⟩, rfl⟩, ?_⟩
        intro q_vert hq_vert
        simp only [toEdge, inducedHyperedge, Finset.mem_map, Finset.mem_univ, true_and] at hq_vert
        rcases hq_vert with ⟨⟨p₀, hnd_p⟩, rfl⟩
        induction p₀ using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := mt Sym2.mk_isDiag_iff.mpr hnd_p
          let φS := canonicalEmb S hS_cl
          have hφab : φS a ≠ φS b := φS.injective.ne hab
          have hrangeS := range_canonical_emb S hS_cl
          have huS : φS a ∈ S := hrangeS ▸ Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
          have hvS : φS b ∈ S := hrangeS ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
          have hcol_uv : c.get (φS a) (φS b) hφab = iS.castSucc :=
            hiS_spec (φS a) huS (φS b) hvS hφab
          let e' : {e : Sym2 (Fin N) // ¬ e.IsDiag} := ⟨s(φS a, φS b), by simp [hφab]⟩
          change pickColor e' = iS.castSucc at hcol_uv
          by_cases heW : e' ∈ XW
          · simp only [pickColor, heW, ↓reduceDIte] at hcol_uv
            exact absurd hcol_uv.symm (Fin.castSucc_ne_last iS)
          · have he0_in : (e', 0) ∈ U_sp := by
              have hnot1 : e' ∉ inducedUncovered1 U_sp := fun h1 ↦ heW (Finset.mem_union_left _ h1)
              rwa [mem_inducedUncovered1_iff, Classical.not_not] at hnot1
            have hex : ∃ j : Fin k, (e', j.succ) ∈ U_sp := by
              have hnot2 : e' ∉ inducedUncovered2 U_sp :=
                fun h2 ↦ heW (Finset.mem_union_right _ h2)
              rw [mem_inducedUncovered2_iff] at hnot2; push Not at hnot2; exact hnot2
            simp only [pickColor, heW, ↓reduceDIte] at hcol_uv
            have hj_eq : Classical.choose hex = iS := Fin.castSucc_injective _ hcol_uv
            have hei_in : (e', iS.succ) ∈ U_sp := hj_eq ▸ Classical.choose_spec hex
            by_cases hH : H.Adj a b
            · simpa [e', φS, hH] using hei_in
            · simpa [e', φS, hH] using he0_in
      have hmono_le_ind : monoCliques.card ≤
          #((orderedInducedHypergraph H N k).induce U_sp).edges := by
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
        have himg := congrArg (fun A ↦ A.image Prod.fst) heq
        rw [image_fst_inducedHyperedge, image_fst_inducedHyperedge,
          range_canonical_emb S₁ (Finset.mem_filter.mp hS₁m).1,
          range_canonical_emb S₂ (Finset.mem_filter.mp hS₂m).1] at himg
        have hc1 : S₁.card = n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁m).1).2
        have hc2 : S₂.card = n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂m).1).2
        exact cliqueOffDiag_inj (by omega) (by omega) himg
      have hE_le_half : ((N : ℝ) / (2 * (R : ℝ))) ^ n ≤ (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ n := by
        rw [show (N : ℝ) / (2 * (R : ℝ)) = (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) by ring, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn1
      linarith [show (monoCliques.card : ℝ) ≤
        (#((orderedInducedHypergraph H N k).induce U_sp).edges : ℝ) by exact_mod_cast hmono_le_ind]

/-- **Container lemma for induced Ramsey numbers** (Lemma 8.3): for any `n`-vertex graph `H` with
`3 ≤ n`, `2 ≤ k`, and `N ≥ (10 * n^2 * k * R(n; k))^(7 * n)`, there exists a container family `𝒞`
of size at most `exp(N^2 / (100 * R(n; k)^2))` covering all strong independent sets of
`inducedRamseyHypergraph N k H` such that `(N / (4 * R(n; k)))^2 ≤ #(X_1(C) ∪ X_2(C))` for every
`C ∈ 𝒞`. -/
theorem lemma_containers_for_induced_ramsey {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {N k : ℕ}
    (hn : 3 ≤ Fintype.card W) (hk : 2 ≤ k)
    (hN : (10 * (Fintype.card W) ^ 2 * k * ramseyNumber (Fintype.card W) k) ^
      (7 * Fintype.card W) ≤ N) :
    ∃ 𝒞 : Finset (Finset (InducedRamseyVert N k)),
      (𝒞.card : ℝ) ≤
        Real.exp ((N : ℝ) ^ 2 / (100 * (ramseyNumber (Fintype.card W) k : ℝ) ^ 2)) ∧
      (∀ I : Finset (InducedRamseyVert N k),
        (inducedRamseyHypergraph N k H).IsStrongIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
      (∀ C ∈ 𝒞,
        ((N : ℝ) / (4 * (ramseyNumber (Fintype.card W) k : ℝ))) ^ 2 ≤
          ((inducedUncovered1 C ∪ inducedUncovered2 C).card : ℝ)) := by
  classical
  set n : ℕ := Fintype.card W
  set R : ℕ := ramseyNumber n k
  set s : ℕ := n.choose 2
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  have hnR : n ≤ R := le_ramseyNumber (by omega)
  have hR3 : 3 ≤ R := hn.trans hnR
  have hR0 : 0 < R := by omega
  have hs1 : 1 ≤ s := (by decide : 1 ≤ 3).trans (by simpa [s] using Nat.choose_le_choose 2 hn)
  have hbase_pos : 0 < 10 * n ^ 2 * k * R := by positivity
  have hN_ge_base : 10 * n ^ 2 * k * R ≤ N :=
    (pow_one _).symm.trans_le ((Nat.pow_le_pow_right hbase_pos (by omega)).trans hN)
  have hNR : R ≤ N := by
    calc R = 1 * 1 * 1 * R := by ring
      _ ≤ 10 * n ^ 2 * k * R := Nat.mul_le_mul_right R
          (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.one_le_pow 2 n hn0)) hk0)
      _ ≤ N := hN_ge_base
  have hN_ge3 : 3 ≤ N := hR3.trans hNR
  have hR_pos : (0 : ℝ) < R := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  let H_ord := orderedInducedHypergraph H N k
  have hH_ord_sub : H_ord.edges ⊆ (inducedRamseyHypergraph N k H).edges := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨⟨⟨K, hK⟩, i⟩, _, rfl⟩
    exact mem_inducedRamseyHypergraph_edges_iff.mpr ⟨_, i, rfl⟩
  have hH_ord_ne : H_ord.edges.Nonempty := by
    obtain ⟨K₀, hK₀⟩ : ((Finset.univ : Finset (Fin N)).powersetCard n).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos (hnR.trans hNR)
    exact ⟨_, Finset.mem_image.mpr ⟨(⟨K₀, hK₀⟩, ⟨0, hk0⟩),
      Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩⟩
  have hvH_eq : (Fintype.card (InducedRamseyVert N k) : ℝ) =
      (N.choose 2 : ℝ) * ((k : ℝ) + 1) := by rw [card_inducedRamseyVert]; push_cast; ring
  have hk1_le : (k : ℝ) + 1 ≤ (3 / 2 : ℝ) * (k : ℝ) := by
    linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have hvH_le : (Fintype.card (InducedRamseyVert N k) : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ 2 := by
    rw [hvH_eq]; nlinarith [choose_two_le_half_sq_ind N,
      show (0 : ℝ) ≤ (k : ℝ) * (N : ℝ) ^ 2 by positivity]
  have hvH_ge : (k : ℝ) * (N : ℝ) ^ 2 / 4 ≤ (Fintype.card (InducedRamseyVert N k) : ℝ) := by
    rw [hvH_eq]; nlinarith [quarter_sq_le_choose_two_ind (by omega : 2 ≤ N)]
  set α : ℝ := 1 / (3 * (k : ℝ))
  set β : ℝ := 1 / (16 * (k : ℝ) * (R : ℝ) ^ 2)
  set q : ℝ := 1 / (10 ^ 9 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5)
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
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hkp : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hk0 : (1 : ℝ) ≤ k) (by omega : 1 ≤ 3)
    have hRp : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 5 := pow_le_pow_right₀ (by exact_mod_cast hR0) (by omega)
    have h1 : (k : ℝ) * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 5 := by gcongr
    have h2 : 16 * ((s : ℝ) ^ 5 * ((k : ℝ) * (R : ℝ) ^ 2)) ≤
        10 ^ 5 * ((s : ℝ) ^ 5 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 5)) := by gcongr; norm_num
    linarith
  have hq_lt : q < 1 := by
    have hs5 : (1 : ℝ) ≤ (s : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hs1)
    nlinarith
  have hVE : (Fintype.card (InducedRamseyVert N k) : ℝ) ≤ E := by
    refine hvH_le.trans ?_
    dsimp only [E]; rw [div_pow, le_div_iff₀ (by positivity)]
    have hk_b : k ≤ 10 * n ^ 2 * k * R := by
      calc k = 1 * 1 * k * 1 := by ring
        _ ≤ 10 * n ^ 2 * k * R := Nat.mul_le_mul
            (Nat.mul_le_mul_right k (Nat.mul_le_mul (by decide) (Nat.one_le_pow 2 n hn0))) hR0
    have h2R_b : 2 * R ≤ 10 * n ^ 2 * k * R := by
      calc 2 * R = 2 * 1 * 1 * R := by ring
        _ ≤ 10 * n ^ 2 * k * R := Nat.mul_le_mul_right R
            (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.one_le_pow 2 n hn0)) hk0)
    have hbase_nat : k * (2 * R) ^ n ≤ N ^ (n - 2) := by
      calc k * (2 * R) ^ n ≤ (10 * n ^ 2 * k * R) * (10 * n ^ 2 * k * R) ^ n :=
            Nat.mul_le_mul hk_b (Nat.pow_le_pow_left h2R_b n)
        _ = (10 * n ^ 2 * k * R) ^ (n + 1) := (pow_succ' _ n).symm
        _ ≤ N := (Nat.pow_le_pow_right hbase_pos (by omega)).trans hN
        _ ≤ N ^ (n - 2) := (pow_one N).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul_nat : k * N ^ 2 * (2 * R) ^ n ≤ N ^ n := by
      calc k * N ^ 2 * (2 * R) ^ n = k * (2 * R) ^ n * N ^ 2 := by ring
        _ ≤ N ^ (n - 2) * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hbase_nat
        _ = N ^ n := by rw [← pow_add]; congr 1; omega
    exact_mod_cast hmul_nat
  have hαβq : 10 ^ 9 * (s : ℝ) ^ 7 ≤ α * β * q * (Fintype.card (InducedRamseyVert N k) : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hvH_ge (by positivity))
    dsimp only [α, β, q]
    rw [show 1 / (3 * (k : ℝ)) * (1 / (16 * (k : ℝ) * (R : ℝ) ^ 2)) *
        (1 / (10 ^ 9 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5)) * ((k : ℝ) * (N : ℝ) ^ 2 / 4) =
        (N : ℝ) ^ 2 / (192 * 10 ^ 9 * (s : ℝ) ^ 5 * (k : ℝ) ^ 4 * (R : ℝ) ^ 7) by
      field_simp [hk_pos.ne', hR_pos.ne', hs_pos.ne']; ring, le_div_iff₀ (by positivity)]
    have hs12 : (s : ℝ) ^ 12 ≤ ((n ^ 2 : ℕ) : ℝ) ^ 12 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (choose_two_le_sq_ind n) 12
    have hN2_nat : 192 * 10 ^ 18 * (n ^ 2) ^ 12 * k ^ 4 * R ^ 7 ≤ N ^ 2 := by
      have h10_p : 192 * 10 ^ 18 ≤ 10 ^ (14 * n) :=
        (by norm_num : 192 * 10 ^ 18 ≤ 10 ^ 42).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hn_p : (n ^ 2) ^ 12 ≤ (n ^ 2) ^ (14 * n) :=
        Nat.pow_le_pow_right (Nat.one_le_pow 2 n hn0) (by omega)
      have hk_p : k ^ 4 ≤ k ^ (14 * n) := Nat.pow_le_pow_right hk0 (by omega)
      have hR_p : R ^ 7 ≤ R ^ (14 * n) := Nat.pow_le_pow_right hR0 (by omega)
      calc 192 * 10 ^ 18 * (n ^ 2) ^ 12 * k ^ 4 * R ^ 7
          ≤ 10 ^ (14 * n) * (n ^ 2) ^ (14 * n) * k ^ (14 * n) * R ^ (14 * n) := by gcongr
        _ = ((10 * n ^ 2 * k * R) ^ (7 * n)) ^ 2 := by
            rw [← pow_mul _ (7 * n) 2, show 7 * n * 2 = 14 * n by omega,
              ← mul_pow, ← mul_pow, ← mul_pow]
        _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
    calc 10 ^ 9 * (s : ℝ) ^ 7 * (192 * 10 ^ 9 * (s : ℝ) ^ 5 * (k : ℝ) ^ 4 * (R : ℝ) ^ 7)
        = 192 * 10 ^ 18 * (s : ℝ) ^ 12 * (k : ℝ) ^ 4 * (R : ℝ) ^ 7 := by ring
      _ ≤ 192 * 10 ^ 18 * ((n ^ 2 : ℕ) : ℝ) ^ 12 * (k : ℝ) ^ 4 * (R : ℝ) ^ 7 := by gcongr
      _ ≤ (N : ℝ) ^ 2 := by exact_mod_cast hN2_nat
  have hDelta : ∀ t : ℕ, 2 ≤ t → t ≤ s → ∀ T : Finset (InducedRamseyVert N k), T.card = t →
      (H_ord.codegree T : ℝ) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E /
          (Fintype.card (InducedRamseyVert N k) : ℝ) :=
    fun t ht2 _ T hTc ↦ induced_codegree_packaged_le H hn hk hN ht2 T hTc
  obtain ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_good⟩ :=
    thm_main_packaged_uniformHypergraph hs1 hH_ord_ne hα_pos hα_lt hβ_pos hβ_lt hq_pos hq_lt
      hVE hαβq hqβ hDelta
  refine ⟨𝒞, ?_, fun I hI ↦ h𝒞_cov I (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr
      fun A hA heI ↦ TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI A (hH_ord_sub hA) heI),
    fun C hC ↦ induced_uncovered_lower_of_good H hn hk hNR C (h𝒞_good C hC)⟩
  refine h𝒞_card.trans (Real.exp_le_exp.mpr ?_)
  have hlog_sqrt : ∀ {x : ℝ}, 0 < x → Real.log x ≤ 2 * Real.sqrt x - 2 := fun {x} hx ↦ by
    have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [← Real.sq_sqrt hx.le, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]
  have hlog_eα : Real.log (Real.exp 1 / α) ≤ 3 * Real.sqrt (k : ℝ) := by
    have hrew : Real.exp 1 / α = Real.exp 1 * 3 * (k : ℝ) := by
      dsimp only [α]; rw [one_div, div_inv_eq_mul]; ring
    rw [hrew, Real.log_mul (by positivity) hk_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
    have h1sk : 1 ≤ Real.sqrt (k : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ k))
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), hlog_sqrt hk_pos]
  have hlog_eq : Real.log (Real.exp 1 / q) ≤ 30 * Real.sqrt (R : ℝ) + 6 * Real.sqrt (k : ℝ) := by
    have hrew : Real.exp 1 / q = Real.exp 1 * 10 ^ 9 * (s : ℝ) ^ 5 * (k : ℝ) ^ 3 * (R : ℝ) ^ 5 := by
      dsimp only [q]; rw [one_div, div_inv_eq_mul]; ring
    rw [hrew, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    have hlog10 : 3 * Real.log 10 ≤ 10 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h10e : (10 : ℝ) ^ 3 ≤ Real.exp 10 := by
        calc (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ zero_le_two h2e 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      have h := (Real.log_le_log (by norm_num) h10e).trans_eq (Real.log_exp 10)
      rw [Real.log_pow] at h; norm_num at h; exact h
    have hlogs : Real.log (s : ℝ) ≤ 2 * Real.log (R : ℝ) := by
      have hsR2 : (s : ℝ) ≤ (R : ℝ) ^ 2 :=
        (choose_two_le_sq_ind n).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnR) 2)
      exact (Real.log_le_log hs_pos hsR2).trans_eq (by rw [Real.log_pow]; norm_num)
    push_cast
    linarith [hlog_sqrt hk_pos, hlog_sqrt hR_pos]
  have hlog_eα_nn : 0 ≤ Real.log (Real.exp 1 / α) :=
    (Real.log_pos ((one_lt_div hα_pos).mpr
      (hα_lt.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])))).le
  have hlog_eq_nn : 0 ≤ Real.log (Real.exp 1 / q) :=
    (Real.log_pos ((one_lt_div hq_pos).mpr
      (hq_lt.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])))).le
  have hprod_log :
      Real.log (Real.exp 1 / α) * Real.log (Real.exp 1 / q) ≤ 51 * (k : ℝ) * (R : ℝ) := by
    have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hR3' : (3 : ℝ) ≤ R := by exact_mod_cast hR3
    have h2_le_s : 2 ≤ Real.sqrt (k : ℝ) * Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_mul hk_pos.le]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hsk_sr : Real.sqrt (k : ℝ) * Real.sqrt (R : ℝ) ≤ (k : ℝ) * (R : ℝ) / 2 := by
      have hsq : (Real.sqrt (k : ℝ) * Real.sqrt (R : ℝ)) ^ 2 = (k : ℝ) * (R : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hR_pos.le]
      nlinarith
    have h1 := mul_le_mul hlog_eα hlog_eq hlog_eq_nn (by positivity)
    have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    nlinarith
  have hcoeff_nn : 0 ≤ 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * q * (k : ℝ) * (N : ℝ) ^ 2 := by positivity
  calc 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
        q * Real.log (Real.exp 1 / q) * (Fintype.card (InducedRamseyVert N k) : ℝ)
      ≤ 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
        q * Real.log (Real.exp 1 / q) * ((k : ℝ) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hvH_le (by positivity)
    _ = (10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * q * (k : ℝ) * (N : ℝ) ^ 2) *
          (Real.log (Real.exp 1 / α) * Real.log (Real.exp 1 / q)) := by ring
    _ ≤ (10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * q * (k : ℝ) * (N : ℝ) ^ 2) * (51 * (k : ℝ) * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_log hcoeff_nn
    _ = (816 / 10 ^ 5 : ℝ) * ((N : ℝ) ^ 2 / (R : ℝ) ^ 2) := by
          dsimp only [β, q]; field_simp [hs_pos.ne', hk_pos.ne', hR_pos.ne']; ring
    _ ≤ (N : ℝ) ^ 2 / (100 * (R : ℝ) ^ 2) := by
          rw [show (N : ℝ) ^ 2 / (100 * (R : ℝ) ^ 2) =
            (1 / 100 : ℝ) * ((N : ℝ) ^ 2 / (R : ℝ) ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end InducedContainers

/-! ### 3. Uniform Random Graph Counting, Attainment, and Theorem Theorem 1.5 -/

section InducedRamseyMain

private def graphOfOffDiagFinset {N : ℕ} (S : Finset {e : Sym2 (Fin N) // ¬ e.IsDiag}) :
    SimpleGraph (Fin N) where
  Adj u v := ∃ h : u ≠ v, (⟨s(u, v), by simp [h]⟩ : {e : Sym2 (Fin N) // ¬ e.IsDiag}) ∈ S
  symm := ⟨fun _ _ ⟨huv, hmem⟩ ↦ ⟨huv.symm, by convert hmem using 1; ext1; exact Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private lemma mem_edgeSet_graphOfOffDiagFinset {N : ℕ}
    {S : Finset {e : Sym2 (Fin N) // ¬ e.IsDiag}} (e : {e : Sym2 (Fin N) // ¬ e.IsDiag}) :
    e.1 ∈ (graphOfOffDiagFinset S).edgeSet ↔ e ∈ S := by
  rcases e with ⟨e₀, hnd⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mpr hnd
    simp [SimpleGraph.mem_edgeSet, graphOfOffDiagFinset, huv]

private lemma card_subset_inter_disjoint_mul_pow_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (X₁ X₂ : Finset Ω) :
    #((Finset.univ : Finset (Finset Ω)).filter (fun S ↦ X₁ ⊆ S ∧ Disjoint X₂ S)) *
      2 ^ #(X₁ ∪ X₂) ≤ 2 ^ Fintype.card Ω := by
  by_cases hdj : Disjoint X₁ X₂
  · let rest : Finset Ω := Finset.univ \ (X₁ ∪ X₂)
    have hbij :
        #((Finset.univ : Finset (Finset Ω)).filter (fun S ↦ X₁ ⊆ S ∧ Disjoint X₂ S)) =
          #(rest.powerset) := by
      refine Finset.card_bij (fun S _ ↦ S \ X₁) ?_ ?_ ?_
      · intro S hS
        obtain ⟨_, hX₁S, hX₂S⟩ := Finset.mem_filter.mp hS
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨hxS, hx_not1⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          Finset.mem_union.not.mpr (not_or.mpr ⟨hx_not1, Finset.disjoint_right.mp hX₂S hxS⟩)⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2.1,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2.1, heq]
      · intro T hT
        have hTrest : T ⊆ rest := Finset.mem_powerset.mp hT
        have hdisj_TX₁ : Disjoint T X₁ := Finset.disjoint_left.mpr fun x hxT hx1 ↦
          (Finset.mem_sdiff.mp (hTrest hxT)).2 (Finset.mem_union_left _ hx1)
        have hdisj_TX₂ : Disjoint X₂ T := Finset.disjoint_left.mpr fun x hx2 hxT ↦
          (Finset.mem_sdiff.mp (hTrest hxT)).2 (Finset.mem_union_right _ hx2)
        exact ⟨T ∪ X₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right,
          Finset.disjoint_union_right.mpr ⟨hdisj_TX₂, hdj.symm⟩⟩,
          Finset.union_sdiff_cancel_right hdisj_TX₁⟩
    rw [hbij, Finset.card_powerset,
      show rest.card = Fintype.card Ω - #(X₁ ∪ X₂) by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ],
      ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ (X₁ ∪ X₂))]
  · have hempty :
        ((Finset.univ : Finset (Finset Ω)).filter (fun S ↦ X₁ ⊆ S ∧ Disjoint X₂ S)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦
        hdj (Finset.disjoint_of_subset_left (Finset.mem_filter.mp hS).2.1
          (Finset.mem_filter.mp hS).2.2.symm)
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

private lemma exists_isInducedRamsey_of_ge {W : Type*} [Fintype W] (H : SimpleGraph W)
    {N k : ℕ} (hn : 3 ≤ Fintype.card W) (hk : 2 ≤ k)
    (hN : (10 * (Fintype.card W) ^ 2 * k * ramseyNumber (Fintype.card W) k) ^
      (7 * Fintype.card W) ≤ N) :
    ∃ G : SimpleGraph (Fin N), IsInducedRamsey G H k := by
  classical
  set n : ℕ := Fintype.card W
  set R : ℕ := ramseyNumber n k
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  have hnR : n ≤ R := le_ramseyNumber (by omega)
  have hR0 : 0 < R := by omega
  have hR_pos : (0 : ℝ) < R := by positivity
  obtain ⟨𝒞, h𝒞_card, h𝒞_cov, h𝒞_uncov⟩ := lemma_containers_for_induced_ramsey H hn hk hN
  let Ω := {e : Sym2 (Fin N) // ¬ e.IsDiag}
  let compatGraphs : Finset (InducedRamseyVert N k) → Finset (Finset Ω) := fun C ↦
    (Finset.univ : Finset (Finset Ω)).filter
      (fun S ↦ inducedUncovered1 C ⊆ S ∧ Disjoint (inducedUncovered2 C) S)
  have hcompat_bound : ∀ C ∈ 𝒞,
      (#(compatGraphs C) : ℝ) / (2 ^ Fintype.card Ω : ℝ) ≤
        Real.exp (-((N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2))) := by
    intro C hC
    set uC := #(inducedUncovered1 C ∪ inducedUncovered2 C)
    have h1R : (#(compatGraphs C) : ℝ) * (2 : ℝ) ^ uC ≤ (2 ^ Fintype.card Ω : ℝ) := by
      exact_mod_cast card_subset_inter_disjoint_mul_pow_le
        (inducedUncovered1 C) (inducedUncovered2 C)
    rw [div_le_iff₀ (by positivity)]
    have h2pow_exp : Real.exp (((N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2))) ≤ (2 : ℝ) ^ uC := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ uC), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two_ind
      linarith [mul_le_mul_of_nonneg_right (h𝒞_uncov C hC) hlog2_pos.le,
        show ((N : ℝ) / (4 * (R : ℝ))) ^ 2 * Real.log 2 =
          (N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2) by ring]
    calc (#(compatGraphs C) : ℝ)
        = ((#(compatGraphs C) : ℝ) * (2 : ℝ) ^ uC) / (2 : ℝ) ^ uC := by
            rw [mul_div_cancel_right₀ _ (by positivity)]
      _ ≤ (2 ^ Fintype.card Ω : ℝ) /
            Real.exp (((N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2))) :=
          div_le_div₀ (by positivity) h1R (Real.exp_pos _) h2pow_exp
      _ = Real.exp (-((N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2))) *
            (2 ^ Fintype.card Ω : ℝ) := by rw [Real.exp_neg, div_eq_inv_mul]
  have hsum_lt1 : (∑ C ∈ 𝒞, (#(compatGraphs C) : ℝ)) < (2 ^ Fintype.card Ω : ℝ) := by
    rw [← div_lt_one (by positivity), Finset.sum_div]
    have hN_ge10R : 10 * R ≤ N := by
      have hbase_pos : 0 < 10 * n ^ 2 * k * R := by positivity
      have h1 : 10 * R ≤ 10 * n ^ 2 * k * R := by
        calc 10 * R = 10 * 1 * 1 * R := by ring
          _ ≤ 10 * n ^ 2 * k * R := Nat.mul_le_mul_right R
              (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.one_le_pow 2 n hn0)) hk0)
      exact h1.trans ((pow_one _).symm.trans_le
        ((Nat.pow_le_pow_right hbase_pos (by omega)).trans hN))
    have hNR_ge100 : (100 : ℝ) ≤ (N : ℝ) ^ 2 / (R : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity), show 100 * (R : ℝ) ^ 2 = (10 * (R : ℝ)) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hN_ge10R) 2
    have hexp_neg :
        (N : ℝ) ^ 2 / (100 * (R : ℝ) ^ 2) -
          (N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2) < 0 := by
      have hlog2 := half_lt_log_two_ind
      have h1 : (N : ℝ) ^ 2 * (1 / 2) / (16 * (R : ℝ) ^ 2) ≤
          (N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2) := by gcongr
      linarith [show (N : ℝ) ^ 2 / (100 * (R : ℝ) ^ 2) -
        (N : ℝ) ^ 2 * (1 / 2) / (16 * (R : ℝ) ^ 2) =
        -(17 / 800 : ℝ) * ((N : ℝ) ^ 2 / (R : ℝ) ^ 2) by ring]
    calc ∑ C ∈ 𝒞, (#(compatGraphs C) : ℝ) / (2 ^ Fintype.card Ω : ℝ)
        ≤ (𝒞.card : ℝ) * Real.exp (-((N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2))) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hcompat_bound
      _ ≤ Real.exp ((N : ℝ) ^ 2 / (100 * (R : ℝ) ^ 2)) *
            Real.exp (-((N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right h𝒞_card (Real.exp_pos _).le
      _ = Real.exp ((N : ℝ) ^ 2 / (100 * (R : ℝ) ^ 2) -
            (N : ℝ) ^ 2 * Real.log 2 / (16 * (R : ℝ) ^ 2)) := by
          rw [← Real.exp_add, ← sub_eq_add_neg]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  by_contra hnone
  push Not at hnone
  have huniv_sub : (Finset.univ : Finset (Finset Ω)) ⊆ 𝒞.biUnion compatGraphs := by
    intro S _
    obtain ⟨I_ind, hI_indep, hI_compat⟩ :=
      exists_strongIndep_of_not_isInducedRamsey (graphOfOffDiagFinset S) H (hnone _)
    obtain ⟨C, hC_mem, hIC⟩ := h𝒞_cov I_ind hI_indep
    obtain ⟨hsub1, hdisj2⟩ := hI_compat hIC
    refine Finset.mem_biUnion.mpr ⟨C, hC_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ S,
      fun e he1 ↦ (mem_edgeSet_graphOfOffDiagFinset e).mp (hsub1 e he1),
      Finset.disjoint_left.mpr fun e he2 heS ↦
        hdisj2 e he2 ((mem_edgeSet_graphOfOffDiagFinset e).mpr heS)⟩⟩
  have hcard_le : 2 ^ Fintype.card Ω ≤ ∑ C ∈ 𝒞, #(compatGraphs C) :=
    (by rw [Finset.card_univ, Fintype.card_finset] : 2 ^ Fintype.card Ω = #Finset.univ).trans_le
      ((Finset.card_le_card huniv_sub).trans Finset.card_biUnion_le)
  linarith [show (2 ^ Fintype.card Ω : ℝ) ≤ ∑ C ∈ 𝒞, (#(compatGraphs C) : ℝ) by
    exact_mod_cast hcard_le]

private lemma inducedRamseyNumber_eq_zero_of_card_eq_zero {W : Type*} [Fintype W]
    (H : SimpleGraph W) {k : ℕ} (hW0 : Fintype.card W = 0) (hk : 1 ≤ k) :
    inducedRamseyNumber H k = 0 := by
  have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
  refine Nat.eq_zero_of_le_zero (inducedRamseyNumber_le_of_exists (⊥ : SimpleGraph (Fin 0)) ?_)
  rw [isInducedRamsey_iff]
  exact fun _ ↦ ⟨⟨0, hk⟩, ⟨⟨isEmptyElim, fun u ↦ isEmptyElim u⟩, fun {u} ↦ isEmptyElim u⟩,
    fun u ↦ isEmptyElim u⟩

/-- **Attainment of `inducedRamseyNumber H k`**: for every finite graph `H` and every positive
integer `k`, there exists a graph `G` on `Fin (inducedRamseyNumber H k)` satisfying
`IsInducedRamsey G H k` (ruling out `sInf ∅ = 0` junk values). -/
theorem exists_isInducedRamsey_inducedRamseyNumber {W : Type*} [Finite W]
    (H : SimpleGraph W) {k : ℕ} (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (inducedRamseyNumber H k)), IsInducedRamsey G H k := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hne : {N : ℕ | ∃ G : SimpleGraph (Fin N), IsInducedRamsey G H k}.Nonempty := by
    by_cases hle2 : Fintype.card W ≤ 2
    · let ι : W ↪ Fin 2 := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb hle2)
      let G : SimpleGraph (Fin 2) := H.map ι
      have hφ : H ↪g G := ⟨ι, fun {u v} ↦ ⟨fun ⟨_, a, b, hab, ha, hb⟩ ↦ by
          obtain rfl := ι.injective ha; obtain rfl := ι.injective hb; exact hab,
        fun huv ↦ ⟨ι.injective.ne (H.ne_of_adj huv), u, v, huv, rfl, rfl⟩⟩⟩
      refine ⟨2, G, isInducedRamsey_iff.mpr fun c ↦
        ⟨if h01 : G.Adj 0 1 then c.get 0 1 h01 else ⟨0, hk⟩, hφ, fun u v huv ↦ ?_⟩⟩
      have hadj : G.Adj (hφ u) (hφ v) := hφ.map_rel_iff.mpr huv
      have hne_uv : hφ u ≠ hφ v := G.ne_of_adj hadj
      have hu : hφ u = 0 ∨ hφ u = 1 := by omega
      have hv : hφ v = 0 ∨ hφ v = 1 := by omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
      · exact (hne_uv (hu0.trans hv0.symm)).elim
      · have h01 : G.Adj 0 1 := hu0 ▸ hv1 ▸ hadj
        simp only [h01, ↓reduceDIte]; change c.get (hφ u) (hφ v) hadj = c.get 0 1 h01
        simp only [SimpleGraph.EdgeLabeling.get, hu0, hv1]
      · have h01 : G.Adj 0 1 := (hu1 ▸ hv0 ▸ hadj).symm
        simp only [h01, ↓reduceDIte]; change c.get (hφ u) (hφ v) hadj = c.get 0 1 h01
        simp only [SimpleGraph.EdgeLabeling.get, hu1, hv0, Sym2.eq_swap]
      · exact (hne_uv (hu1.trans hv1.symm)).elim
    · by_cases hk1_eq : k = 1
      · subst hk1_eq
        let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
        have he : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
        exact ⟨Fintype.card W, H.map e.toEmbedding, isInducedRamsey_iff.mpr
          fun _ ↦ ⟨0, he.toEmbedding, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
      · exact ⟨(10 * (Fintype.card W) ^ 2 * k * ramseyNumber (Fintype.card W) k) ^
            (7 * Fintype.card W),
          exists_isInducedRamsey_of_ge H (by omega) (by omega) le_rfl⟩
  rw [inducedRamseyNumber_def]
  exact Nat.sInf_mem hne

/-- **Polynomial-in-`R(n; k)` upper bound on induced Ramsey numbers** (first inequality of
Theorem 1.5): for every finite graph `H` on `W` (`n = Fintype.card W`) and every `1 ≤ k`,
`inducedRamseyNumber H k ≤ (10 * n^2 * k * ramseyNumber n k) ^ (7 * n)`. -/
theorem thm_induced_ramsey_ramsey {W : Type*} [Fintype W] (H : SimpleGraph W)
    {k : ℕ} (hk : 1 ≤ k) :
    inducedRamseyNumber H k ≤
      (10 * (Fintype.card W) ^ 2 * k * ramseyNumber (Fintype.card W) k) ^
        (7 * Fintype.card W) := by
  set n : ℕ := Fintype.card W
  by_cases hn0 : n = 0
  · rw [inducedRamseyNumber_eq_zero_of_card_eq_zero H hn0 hk]; exact Nat.zero_le _
  · have hn1 : 1 ≤ n := by omega
    have hR_pos : 1 ≤ ramseyNumber n k := ramseyNumber_pos hn1 hk
    have hbase_ge : 2 + n ≤ 10 * n ^ 2 * k * ramseyNumber n k := by
      have hn2 : n ≤ n ^ 2 := by nlinarith
      have h1 : 10 * n ≤ (10 * n ^ 2) * k * ramseyNumber n k :=
        (by nlinarith : 10 * n ≤ (10 * n ^ 2) * 1 * 1).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hR_pos)
      nlinarith
    have hpow_ge : 2 + n ≤ (10 * n ^ 2 * k * ramseyNumber n k) ^ (7 * n) :=
      hbase_ge.trans ((Nat.pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    by_cases hle2 : n ≤ 2
    · exact (inducedRamseyNumber_le_two_of_card_le_two hle2 hk).trans (by omega)
    · by_cases hk1_eq : k = 1
      · subst hk1_eq; exact (inducedRamseyNumber_one_right H).trans (by omega)
      · obtain ⟨G, hG⟩ := exists_isInducedRamsey_of_ge H (by omega : 3 ≤ n) (by omega : 2 ≤ k)
          (le_rfl : (10 * n ^ 2 * k * ramseyNumber n k) ^ (7 * n) ≤ _)
        exact inducedRamseyNumber_le_of_exists G hG

/-- **Main upper bound on multicolor induced Ramsey numbers** (Theorem 1.5):
there exists an absolute constant `C > 0` such that for every finite vertex type `W`
(`n = Fintype.card W`) and every graph `H : SimpleGraph W`:
1. for all `1 ≤ k`,
   `R_ind(H; k) ≤ (C * n ^ 2 * k * R(n; k)) ^ (7 * n)`; and
2. for all `2 ≤ k`,
   `(C * n ^ 2 * k * R(n; k)) ^ (7 * n) ≤ exp(C * k * n ^ 2 * log k)`. -/
theorem thm_induced_ramsey :
    ∃ C : ℝ, 0 < C ∧
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
        let n := Fintype.card W
        (inducedRamseyNumber H k : ℝ) ≤
          (C * (n : ℝ) ^ 2 * (k : ℝ) * (ramseyNumber n k : ℝ)) ^ (7 * n)) ∧
      (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (n : ℕ),
        (C * (n : ℝ) ^ 2 * (k : ℝ) * (ramseyNumber n k : ℝ)) ^ (7 * n) ≤
          Real.exp (C * (k : ℝ) * (n : ℝ) ^ 2 * Real.log (k : ℝ))) := by
  refine ⟨10 ^ 5, by norm_num, fun k hk W _ H ↦ ?_, fun k hk n ↦ ?_⟩
  · dsimp only
    set n := Fintype.card W
    have hR : (inducedRamseyNumber H k : ℝ) ≤
        ((10 : ℝ) * (n : ℝ) ^ 2 * (k : ℝ) * (ramseyNumber n k : ℝ)) ^ (7 * n) := by
      exact_mod_cast thm_induced_ramsey_ramsey H hk
    exact hR.trans (pow_le_pow_left₀ (by positivity)
      (by nlinarith [show 0 ≤ (n : ℝ) ^ 2 * (k : ℝ) * (ramseyNumber n k : ℝ) by positivity]) _)
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := by omega
      have hR_pos_R : (0 : ℝ) < ramseyNumber n k := by
        exact_mod_cast ramseyNumber_pos hn1 (by omega)
      have hk_pos : (0 : ℝ) < k := by positivity
      have hn_pos : (0 : ℝ) < n := by positivity
      have hbase_pos :
          0 < (10 ^ 5 : ℝ) * (n : ℝ) ^ 2 * (k : ℝ) * (ramseyNumber n k : ℝ) := by positivity
      rw [← Real.exp_log (pow_pos hbase_pos (7 * n)), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hlog_prod :
          Real.log ((10 ^ 5 : ℝ) * (n : ℝ) ^ 2 * (k : ℝ) * (ramseyNumber n k : ℝ)) =
            Real.log (10 ^ 5) + 2 * Real.log (n : ℝ) + Real.log (k : ℝ) +
              Real.log (ramseyNumber n k : ℝ) := by
        rw [Real.log_mul (by positivity) hR_pos_R.ne',
          Real.log_mul (by positivity) hk_pos.ne',
          Real.log_mul (by norm_num) (pow_pos hn_pos 2).ne',
          Real.log_pow (n : ℝ) 2, Nat.cast_ofNat]
      have hlog10_5 : Real.log (10 ^ 5) ≤ 17 := by
        have h10_5 : (10 ^ 5 : ℝ) ≤ Real.exp 17 := (by norm_num : (10 ^ 5 : ℝ) ≤ 2 ^ 17).trans
          ((pow_le_pow_left₀ (by norm_num)
            (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 17).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num))
        exact (Real.log_le_log (by norm_num) h10_5).trans_eq (Real.log_exp 17)
      have hk_log_gt1 : 1 ≤ (k : ℝ) * Real.log (k : ℝ) := by
        have hlogk : 1 / 2 ≤ Real.log (k : ℝ) :=
          half_lt_log_two_ind.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
        nlinarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
      have hkn_log_ge_n : (n : ℝ) ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
        (one_mul (n : ℝ)).symm.trans_le
          ((mul_le_mul_of_nonneg_right hk_log_gt1 hn_pos.le).trans_eq (by ring))
      have h1_le_knlog : 1 ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
        (by exact_mod_cast hn1 : (1 : ℝ) ≤ n).trans hkn_log_ge_n
      have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
        (one_mul (Real.log (k : ℝ))).symm.trans_le (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.mul_pos (by omega) hn1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ))
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))))
      have hlogn_le : Real.log (n : ℝ) ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
        ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)).trans hkn_log_ge_n
      have hR_pow : (ramseyNumber n k : ℝ) ≤ (k : ℝ) ^ (k * n) := by
        exact_mod_cast ramseyNumber_le_pow hn1 hk
      have hlogR_le :
          Real.log (ramseyNumber n k : ℝ) ≤ (k : ℝ) * (n : ℝ) * Real.log (k : ℝ) :=
        (Real.log_le_log hR_pos_R hR_pow).trans_eq (by rw [Real.log_pow]; push_cast; ring)
      have hk1_R : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hlog_prod]
      calc ((7 * n : ℕ) : ℝ) *
            (Real.log (10 ^ 5) + 2 * Real.log (n : ℝ) + Real.log (k : ℝ) +
              Real.log (ramseyNumber n k : ℝ))
          ≤ (7 * (n : ℝ)) * (21 * ((k : ℝ) * (n : ℝ) * Real.log (k : ℝ))) := by
            push_cast; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 147 * ((k : ℝ) * (n : ℝ) ^ 2 * Real.log (k : ℝ)) := by ring
        _ ≤ 10 ^ 5 * (k : ℝ) * (n : ℝ) ^ 2 * Real.log (k : ℝ) := by
            linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 2)
              (Real.log_nonneg hk1_R)]

/-! ### 4. Boundary Value `R_ind(K_2; 1) = 2` and `k = 1` Sharpness Counterexample -/

/-- Exact value `inducedRamseyNumber (⊤ : SimpleGraph (Fin 2)) 1 = 2` at `n = 2, k = 1`. -/
theorem inducedRamseyNumber_top_two_one :
    inducedRamseyNumber (⊤ : SimpleGraph (Fin 2)) 1 = 2 := by
  apply le_antisymm
  · simpa using inducedRamseyNumber_one_right (⊤ : SimpleGraph (Fin 2))
  · obtain ⟨G, hG⟩ := exists_isInducedRamsey_inducedRamseyNumber
      (⊤ : SimpleGraph (Fin 2)) (by decide : 1 ≤ 1)
    let c : G.EdgeLabeling (Fin 1) := fun _ ↦ 0
    obtain ⟨_, φ, _⟩ := isInducedRamsey_iff.mp hG c
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective φ φ.injective

/-- Counterexample showing that the exponential upper bound `exp(C k n^2 log k)` in
Theorem 1.5 cannot hold at `k = 1` (`n = 2, H = K_2`), where `log 1 = 0` forces
`exp(C * 1 * 2^2 * log 1) = 1 < 2 = R_ind(K_2; 1)`. -/
theorem thm_induced_ramsey_counterexample_k_eq_one :
    ¬ ∃ C : ℝ, ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (inducedRamseyNumber H k : ℝ) ≤
        Real.exp (C * (k : ℝ) * (n : ℝ) ^ 2 * Real.log (k : ℝ)) := by
  rintro ⟨C, hC⟩
  have h21 := hC (by decide : 1 ≤ 1) 2 (⊤ : SimpleGraph (Fin 2))
  rw [inducedRamseyNumber_top_two_one] at h21
  simp only [Nat.cast_one, Real.log_one, mul_zero, Real.exp_zero] at h21
  norm_num at h21

end InducedRamseyMain

end Papers.arxiv_1910_09208

end
