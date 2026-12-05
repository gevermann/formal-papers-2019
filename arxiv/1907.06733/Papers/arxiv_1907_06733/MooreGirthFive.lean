module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Bonini, Conor Carroll, Uyen Dinh,
   Sydney Dye, Joshua Frederick, Erin Pearse, "Condensed Ricci Curvature of Complete and Strongly
   Regular Graphs", arXiv:1907.06733 (arXiv:1907.06733v1; Involve 13 (2020) 559-576, DOI
   https://doi.org/10.2140/involve.2020.13.559), https://arxiv.org/abs/1907.06733v1. Original paper
   copyright (c) 2019 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

/-!
# Moore Graphs of Girth Five, Hoffman–Singleton Restriction, and Uniqueness for Degree ≤ 3

Formalization of the girth-`4` and girth-`5` parameter characterizations of strongly regular
graphs, the Hoffman–Singleton degree restriction `d ∈ {2, 3, 7, 57}` for strongly regular graphs of
girth `5`, concrete girth-`5` strongly regular graphs (`cycleGraph 5` and `petersenGraph`), and the
uniqueness up to graph isomorphism in degrees `d = 2` and `d = 3` from Bonini, Carroll, Dinh, Dye,
Frederick, and Pearse, *Condensed Ricci Curvature of Complete and Strongly Regular Graphs*
(`arXiv:1907.06733v1`), proved under standard Lean axioms.

## Main declarations

- **Parameter characterizations**: `Papers.arxiv_1907_06733.params_of_girth_five`,
  `Papers.arxiv_1907_06733.params_of_girth_four`.
- **Hoffman–Singleton degree restriction**:
  `Papers.arxiv_1907_06733.degree_mem_hoffmanSingleton_of_girth_five`.
- **Concrete girth-`5` strongly regular graphs**:
  `Papers.arxiv_1907_06733.egirth_cycleGraph_five`,
  `Papers.arxiv_1907_06733.isSRGWith_petersenGraph`,
  `Papers.arxiv_1907_06733.egirth_petersenGraph`.
- **Uniqueness for `d ≤ 3`**:
  `Papers.arxiv_1907_06733.iso_cycleGraph_five_of_girth_five_of_degree_two`,
  `Papers.arxiv_1907_06733.iso_petersenGraph_of_girth_five_of_degree_three`,
  `iso_cycleGraph_five_or_petersenGraph_of_girth_five_of_degree_le_three`.

## Source correspondence

- `CompleteSRGraphRicci.tex`:
  - Section 1 (, lines 108–121, ):
    Hoffman–Singleton classification (`d = 2, 3, 7, 57`), concrete witnesses `C_5` and Petersen,
    and uniqueness in the `d ≤ 3` regime (`\frac{3}{d} - 1 ≥ 0`).
  - Section 4.1 (, lines 475–491): parameter identities `α = 0`, `β = 1`
    in girth `5` and `α = 0`, `2 ≤ β` in girth `4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open SimpleGraph

section HelperLemmas

private lemma commonNeighbors_eq_empty_of_four_le_egirth {V : Type*} {G : SimpleGraph V}
    (hg : 4 ≤ G.egirth) {u v : V} (hadj : G.Adj u v) :
    G.commonNeighbors u v = ∅ := by
  ext z
  simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
  intro huz hvz
  have hzu : G.Adj z u := huz.symm
  let w : G.Walk u u := .cons hadj (.cons hvz (.cons hzu .nil))
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.isPath_def, hadj.ne.symm, hvz.ne, hzu.ne]
    · simp [huz.ne, hvz.ne]
  have hle : (4 : ℕ∞) ≤ 3 := hg.trans (by simpa [w] using hw.egirth_le_length)
  exact absurd hle (by decide)

private lemma card_commonNeighbors_le_one_of_five_le_egirth {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hg : 5 ≤ G.egirth) {u v : V} (hne : u ≠ v) :
    Fintype.card (G.commonNeighbors u v) ≤ 1 := by
  classical
  by_contra! hgt
  obtain ⟨⟨x, hxu, hxv⟩, ⟨y, hyu, hyv⟩, hxy⟩ := Fintype.one_lt_card_iff.mp hgt
  have hxy_ne : x ≠ y := fun h ↦ hxy (Subtype.ext h)
  have hux : G.Adj u x := hxu
  have hxv' : G.Adj x v := hxv.symm
  have hvy : G.Adj v y := hyv
  have hyu' : G.Adj y u := hyu.symm
  let w : G.Walk u u := .cons hux (.cons hxv' (.cons hvy (.cons hyu' .nil)))
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.isPath_def, hne.symm, hxy_ne, hux.ne.symm, hxv'.ne, hvy.ne, hyu'.ne]
    · simp [hne, hxy_ne, hxv'.ne, hyu'.ne.symm, hux.ne.symm]
  have hle : (5 : ℕ∞) ≤ 4 := hg.trans (by simpa [w] using hw.egirth_le_length)
  exact absurd hle (by decide)

private lemma not_mem_commonNeighbors_of_isSRGWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d β : ℕ} (hG : G.IsSRGWith n d 0 β) {u v z : V}
    (hadj : G.Adj u v) (hz : z ∈ G.commonNeighbors u v) : False := by
  have hpos : 0 < Fintype.card (G.commonNeighbors u v) :=
    Fintype.card_pos_iff.mpr ⟨⟨z, hz⟩⟩
  rw [hG.of_adj _ _ hadj] at hpos
  omega

private lemma eq_of_mem_commonNeighbors_of_isSRGWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d α : ℕ} (hG : G.IsSRGWith n d α 1) {u v x y : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hx : x ∈ G.commonNeighbors u v) (hy : y ∈ G.commonNeighbors u v) : x = y := by
  have hsub : Subsingleton (G.commonNeighbors u v) :=
    Fintype.card_le_one_iff_subsingleton.mp (hG.of_not_adj hne hnadj).le
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : G.commonNeighbors u v) ⟨y, hy⟩)

private lemma five_le_egirth_of_isSRGWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d : ℕ} (hG : G.IsSRGWith n d 0 1) : 5 ≤ G.egirth := by
  rw [le_egirth]
  intro a c hc
  by_contra! hlt
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hlt_nat : c.length < 5 := by exact_mod_cast hlt
  have hcases : c.length = 3 ∨ c.length = 4 := by omega
  rcases hcases with hl3 | hl4
  · have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have h20 : G.Adj (c.getVert 2) (c.getVert 0) := by
      have hpen : c.getVert 2 = c.penultimate := by rw [Walk.penultimate, hl3]
      rw [hpen, Walk.getVert_zero]
      exact c.adj_penultimate hc.not_nil
    exact not_mem_commonNeighbors_of_isSRGWith hG h01 ⟨h20.symm, h12⟩
  · have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have h23 : G.Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
    have h30 : G.Adj (c.getVert 3) (c.getVert 0) := by
      have hpen : c.getVert 3 = c.penultimate := by rw [Walk.penultimate, hl4]
      rw [hpen, Walk.getVert_zero]
      exact c.adj_penultimate hc.not_nil
    have h02_ne : c.getVert 0 ≠ c.getVert 2 := fun h ↦ by
      have hinj := hc.getVert_injOn' (by simp [hl4]) (by simp [hl4]) h
      omega
    have h13_ne : c.getVert 1 ≠ c.getVert 3 := fun h ↦ by
      have hinj := hc.getVert_injOn' (by simp [hl4]) (by simp [hl4]) h
      omega
    have hnadj02 : ¬ G.Adj (c.getVert 0) (c.getVert 2) := fun hadj ↦
      not_mem_commonNeighbors_of_isSRGWith hG hadj ⟨h01, h12.symm⟩
    exact h13_ne (eq_of_mem_commonNeighbors_of_isSRGWith hG h02_ne hnadj02
      ⟨h01, h12.symm⟩ ⟨h30.symm, h23⟩)

private lemma exists_cycleGraph_copy_of_egirth_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 2 < k) (hg : G.egirth = (k : ℕ∞)) : Nonempty (Copy (cycleGraph k) G) := by
  have hnot : ¬ G.IsAcyclic := by
    intro hacyc
    rw [hacyc.egirth_eq_top] at hg
    exact absurd hg.symm (by simp)
  obtain ⟨a, c, hc, hcl⟩ := exists_egirth_eq_length.mpr hnot
  have hcl_nat : c.length = k := by
    rw [hg] at hcl
    exact_mod_cast hcl.symm
  exact (cycleGraph_isContained_iff hk).mpr ⟨a, c, hc, hcl_nat⟩

private lemma params_of_four_le_egirth_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d α β L : ℕ} (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β)
    (hL4 : 4 ≤ L) (hg : G.egirth = (L : ℕ∞)) :
    α = 0 ∧ 2 ≤ d ∧ d + 1 < n ∧ G.Connected ∧
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  classical
  have hg4 : 4 ≤ G.egirth := by
    rw [hg]
    exact_mod_cast hL4
  obtain ⟨φ⟩ := exists_cycleGraph_copy_of_egirth_eq (by omega : 2 < L) hg
  have : NeZero L := ⟨by omega⟩
  let i0 : Fin L := ⟨0, by omega⟩
  let i1 : Fin L := ⟨1, by omega⟩
  let i2 : Fin L := ⟨2, by omega⟩
  let il : Fin L := ⟨L - 1, by omega⟩
  have hi01 : i0 + 1 = i1 :=
    Fin.ext (by simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < L)])
  have hi12 : i1 + 1 = i2 :=
    Fin.ext (by simp [i1, i2, Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < L)])
  have hil0 : il + 1 = i0 :=
    Fin.ext (by simp [il, i0, Fin.val_add, show L - 1 + 1 = L by omega])
  have h01 : G.Adj (φ i0) (φ i1) :=
    φ.toHom.map_adj (hi01 ▸ TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ L) i0)
  have h12 : G.Adj (φ i1) (φ i2) :=
    φ.toHom.map_adj (hi12 ▸ TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ L) i1)
  have hl0 : G.Adj (φ il) (φ i0) :=
    φ.toHom.map_adj (hil0 ▸ TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ L) il)
  have hα : α = 0 := by
    have hempty : IsEmpty (G.commonNeighbors (φ i0) (φ i1)) :=
      ⟨fun ⟨z, hz⟩ ↦ by rw [commonNeighbors_eq_empty_of_four_le_egirth hg4 h01] at hz; exact hz⟩
    rw [← hG.of_adj _ _ h01, Fintype.card_eq_zero]
  have h1l_ne : φ i1 ≠ φ il := fun h ↦ by
    have hinj := congrArg Fin.val (φ.injective h)
    simp only [i1, il] at hinj
    omega
  have hd2 : 2 ≤ d := by
    rw [← hG.regular (φ i0), ← G.card_neighborFinset_eq_degree]
    have hsub : {φ i1, φ il} ⊆ G.neighborFinset (φ i0) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact h01
      · exact hl0.symm
    calc 2 = ({φ i1, φ il} : Finset V).card := (Finset.card_pair h1l_ne).symm
      _ ≤ (G.neighborFinset (φ i0)).card := Finset.card_le_card hsub
  have h02_ne : φ i0 ≠ φ i2 := fun h ↦ by
    have hinj := congrArg Fin.val (φ.injective h)
    simp only [i0, i2] at hinj
    omega
  have hn02 : ¬ G.Adj (φ i0) (φ i2) := fun hadj ↦ by
    have hmem : φ i1 ∈ G.commonNeighbors (φ i0) (φ i2) := ⟨h01, h12.symm⟩
    rw [commonNeighbors_eq_empty_of_four_le_egirth hg4 hadj] at hmem
    exact hmem
  have hdn : d + 1 < n := by
    have hsub : insert (φ i0) (insert (φ i2) (G.neighborFinset (φ i0))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnot_mem0 : φ i0 ∉ insert (φ i2) (G.neighborFinset (φ i0)) := by
      simp [h02_ne]
    have hnot_mem2 : φ i2 ∉ G.neighborFinset (φ i0) := by
      simp [mem_neighborFinset, hn02]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_mem0, Finset.card_insert_of_notMem hnot_mem2,
      G.card_neighborFinset_eq_degree, hG.regular (φ i0), Finset.card_univ, hG.card] at hcard
    omega
  exact ⟨hα, hd2, hdn, hG.connected (by omega : 0 < β) hdn, φ i0, φ i2, h02_ne, hn02⟩

private noncomputable def copyToIsoOfCardEqOfDegreeLe {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : Copy H G) (hcard : Fintype.card W = Fintype.card V)
    (hdeg : ∀ w : W, G.degree (f w) ≤ H.degree w) : H ≃g G := by
  classical
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, fun {a b} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_adj hadj⟩⟩
  have hcard_nbr : Fintype.card (H.neighborSet a) = Fintype.card (G.neighborSet (f a)) := by
    rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree]
    exact le_antisymm (f.degree_le a) (hdeg a)
  have hbij_nbr : Function.Bijective (f.mapNeighborSet a) :=
    (Fintype.bijective_iff_injective_and_card (f.mapNeighborSet a)).mpr
      ⟨(f.mapNeighborSet a).injective, hcard_nbr⟩
  obtain ⟨⟨b', hb'⟩, hfb'⟩ := hbij_nbr.2 ⟨f b, hadj⟩
  have hb'_eq : b' = b := f.injective (congrArg Subtype.val hfb')
  exact hb'_eq ▸ hb'

end HelperLemmas

/-! ### 1. Girth 5 and Girth 4 Parameter Characterizations -/

section GirthParameters

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n d α β : ℕ}

/-- A strongly regular graph `G` with parameters `(n, d, α, β)`, `1 ≤ β`, and extended girth `5`
satisfies `α = 0`, `β = 1`, `2 ≤ d`, `n = d ^ 2 + 1`, `d + 1 < n`, and `G.Connected`. -/
theorem params_of_girth_five (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β)
    (hg : G.egirth = 5) :
    α = 0 ∧ β = 1 ∧ 2 ≤ d ∧ n = d ^ 2 + 1 ∧ d + 1 < n ∧ G.Connected := by
  obtain ⟨hα, hd2, hdn, hconn, u, v, huv_ne, hnadj⟩ :=
    params_of_four_le_egirth_eq hG hβ (by decide : 4 ≤ 5) (by exact_mod_cast hg)
  have hg5 : 5 ≤ G.egirth := hg.ge
  have hβ_le : β ≤ 1 := by
    rw [← hG.of_not_adj huv_ne hnadj]
    exact card_commonNeighbors_le_one_of_five_le_egirth hg5 huv_ne
  have hβ_eq : β = 1 := by omega
  have hpar := IsSRGWith.param_eq G hG (by omega : 0 < n)
  rw [hα, hβ_eq] at hpar
  have hpar_int : (d : ℤ) * ((d : ℤ) - 1) = (n : ℤ) - (d : ℤ) - 1 := by
    have h1 : ((d * (d - 0 - 1) : ℕ) : ℤ) = (((n - d - 1) * 1 : ℕ) : ℤ) := by
      exact_mod_cast hpar
    have hd1 : 1 ≤ d - 0 := by omega
    have hnd1 : 1 ≤ n - d := by omega
    rw [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_sub (by omega : 0 ≤ d),
      Nat.cast_mul, Nat.cast_sub hnd1, Nat.cast_sub (by omega : d ≤ n)] at h1
    push_cast at h1
    linarith
  have hn_eq : n = d ^ 2 + 1 := by
    have hn_int : (n : ℤ) = (d : ℤ) ^ 2 + 1 := by linear_combination -hpar_int
    exact_mod_cast hn_int
  exact ⟨hα, hβ_eq, hd2, hn_eq, hdn, hconn⟩

/-- A strongly regular graph `G` with parameters `(n, d, α, β)`, `1 ≤ β`, and extended girth `4`
satisfies `α = 0`, `2 ≤ β`, `2 ≤ d`, `d + 1 < n`, and `G.Connected`. -/
theorem params_of_girth_four (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β)
    (hg : G.egirth = 4) :
    α = 0 ∧ 2 ≤ β ∧ 2 ≤ d ∧ d + 1 < n ∧ G.Connected := by
  obtain ⟨hα, hd2, hdn, hconn, _⟩ :=
    params_of_four_le_egirth_eq hG hβ (by decide : 4 ≤ 4) (by exact_mod_cast hg)
  obtain ⟨φ⟩ := exists_cycleGraph_copy_of_egirth_eq (by decide : 2 < 4) hg
  have h01 : G.Adj (φ 0) (φ 1) := φ.toHom.map_adj (by decide)
  have h12 : G.Adj (φ 1) (φ 2) := φ.toHom.map_adj (by decide)
  have h23 : G.Adj (φ 2) (φ 3) := φ.toHom.map_adj (by decide)
  have h30 : G.Adj (φ 3) (φ 0) := φ.toHom.map_adj (by decide)
  have h02_ne : φ 0 ≠ φ 2 := fun h ↦ absurd (φ.injective h) (by decide)
  have h13_ne : φ 1 ≠ φ 3 := fun h ↦ absurd (φ.injective h) (by decide)
  have hn02 : ¬ G.Adj (φ 0) (φ 2) := fun hadj ↦ by
    have hmem : φ 1 ∈ G.commonNeighbors (φ 0) (φ 2) := ⟨h01, h12.symm⟩
    rw [commonNeighbors_eq_empty_of_four_le_egirth hg.ge hadj] at hmem
    exact hmem
  have h2β : 2 ≤ β := by
    rw [← hG.of_not_adj h02_ne hn02]
    have hsub : (⟨φ 1, ⟨h01, h12.symm⟩⟩ : G.commonNeighbors (φ 0) (φ 2)) ≠
        ⟨φ 3, ⟨h30.symm, h23⟩⟩ := fun h ↦ h13_ne (congrArg Subtype.val h)
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hsub⟩
  exact ⟨hα, h2β, hd2, hdn, hconn⟩

end GirthParameters

/-! ### 2. Hoffman–Singleton Degree Restriction -/

section HoffmanSingleton

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n d α β : ℕ}

/-- **Hoffman–Singleton degree restriction**: any strongly regular graph with parameters
`(n, d, α, β)`, `1 ≤ β`, and extended girth `5` has valency `d ∈ {2, 3, 7, 57}`. -/
theorem degree_mem_hoffmanSingleton_of_girth_five (hG : G.IsSRGWith n d α β)
    (hβ : 1 ≤ β) (hg : G.egirth = 5) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  classical
  obtain ⟨rfl, rfl, hd2, rfl, hdn, _⟩ := params_of_girth_five hG hβ hg
  by_cases hd2_eq : d = 2
  · exact Or.inl hd2_eq
  have hd3 : 3 ≤ d := by omega
  let f : ℕ := G.eigenvalueMultiplicity (srgEigPos d 0 1)
  have hf_eq := hG.eigenvalueMultiplicity_srgEigPos_eq (by omega : 0 < 1) hdn
  have hdisc_pos : 0 < 4 * (d : ℝ) - 3 := by
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    linarith
  have hdisc_eq : srgDiscriminant d 0 1 = 4 * (d : ℝ) - 3 := by
    rw [srgDiscriminant_def]
    norm_num
    ring
  have hsqrt_pos : 0 < Real.sqrt (4 * (d : ℝ) - 3) := Real.sqrt_pos.mpr hdisc_pos
  have hf_mul : (2 * (f : ℝ) - (d : ℝ) ^ 2) * Real.sqrt (4 * (d : ℝ) - 3) =
      (d : ℝ) ^ 2 - 2 * (d : ℝ) := by
    change (f : ℝ) = _ at hf_eq
    rw [hdisc_eq] at hf_eq
    have hn1 : ((d ^ 2 + 1 : ℕ) : ℝ) - 1 = (d : ℝ) ^ 2 := by push_cast; ring
    have hnum : 2 * (d : ℝ) + (d : ℝ) ^ 2 * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) =
        -((d : ℝ) ^ 2 - 2 * (d : ℝ)) := by norm_num; ring
    rw [hn1, hnum, neg_div, sub_neg_eq_add] at hf_eq
    have hf_sub : 2 * (f : ℝ) - (d : ℝ) ^ 2 =
        ((d : ℝ) ^ 2 - 2 * (d : ℝ)) / Real.sqrt (4 * (d : ℝ) - 3) := by
      linarith
    rw [hf_sub, div_mul_cancel₀ _ hsqrt_pos.ne']
  have hk_ne : (2 * (f : ℤ) - (d : ℤ) ^ 2 : ℤ) ≠ 0 := by
    intro hk0
    have hk_real : 2 * (f : ℝ) - (d : ℝ) ^ 2 = 0 := by exact_mod_cast hk0
    rw [hk_real, zero_mul] at hf_mul
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    nlinarith
  have hsq_real : (2 * (f : ℝ) - (d : ℝ) ^ 2) ^ 2 * (4 * (d : ℝ) - 3) =
      ((d : ℝ) ^ 2 - 2 * (d : ℝ)) ^ 2 := by
    have hsq := congrArg (· ^ 2) hf_mul
    rw [mul_pow, Real.sq_sqrt hdisc_pos.le] at hsq
    exact hsq
  have hrat_sq : IsSquare ((4 * d - 3 : ℕ) : ℚ) := by
    let k : ℚ := 2 * (f : ℚ) - (d : ℚ) ^ 2
    have hk_q : k ≠ 0 := by
      dsimp [k]
      exact_mod_cast hk_ne
    refine ⟨((d : ℚ) ^ 2 - 2 * (d : ℚ)) / k, ?_⟩
    have hq_eq : k ^ 2 * (4 * (d : ℚ) - 3) = ((d : ℚ) ^ 2 - 2 * (d : ℚ)) ^ 2 := by
      rw [← Rat.cast_inj (α := ℝ)]
      push_cast [k]
      exact hsq_real
    have hcast : ((4 * d - 3 : ℕ) : ℚ) = 4 * (d : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 4 * d)]
      push_cast
      ring
    rw [hcast]
    field_simp [hk_q]
    linear_combination hq_eq
  obtain ⟨s, hs⟩ := Rat.isSquare_natCast_iff.mp hrat_sq
  have hs_sq : 4 * d - 3 = s ^ 2 := by rw [hs, sq]
  have hd_s : 4 * d = s ^ 2 + 3 := by omega
  have hsqrt_s : Real.sqrt (4 * (d : ℝ) - 3) = (s : ℝ) := by
    have hd_r : 4 * (d : ℝ) = (s : ℝ) ^ 2 + 3 := by exact_mod_cast hd_s
    have hcast : 4 * (d : ℝ) - 3 = (s : ℝ) ^ 2 := by linarith
    rw [hcast, Real.sqrt_sq (Nat.cast_nonneg s)]
  rw [hsqrt_s] at hf_mul
  have hf_int : 2 * (s : ℤ) * (f : ℤ) = ((s : ℤ) + 1) * (d : ℤ) ^ 2 - 2 * (d : ℤ) := by
    have hf_real : 2 * (s : ℝ) * (f : ℝ) = ((s : ℝ) + 1) * (d : ℝ) ^ 2 - 2 * (d : ℝ) := by
      linarith
    exact_mod_cast hf_real
  have hd_int : 4 * (d : ℤ) = (s : ℤ) ^ 2 + 3 := by exact_mod_cast hd_s
  have h15 : (15 : ℤ) = (s : ℤ) * ((s : ℤ) ^ 4 + (s : ℤ) ^ 3 + 6 * (s : ℤ) ^ 2 -
      2 * (s : ℤ) + 9 - 32 * (f : ℤ)) := by
    have hmul : 32 * (s : ℤ) * (f : ℤ) =
        ((s : ℤ) + 1) * (4 * (d : ℤ)) ^ 2 - 8 * (4 * (d : ℤ)) := by
      linear_combination 16 * hf_int
    rw [hd_int] at hmul
    linarith
  have hs_dvd : s ∣ 15 := Int.natCast_dvd_natCast.mp ⟨_, h15⟩
  have hs_cases : s = 3 ∨ s = 5 ∨ s = 15 := by
    have hs_le : s ≤ 15 := Nat.le_of_dvd (by decide) hs_dvd
    have hs_ge : 3 ≤ s := by nlinarith
    have hs_fin : ∀ x : Fin 16, x.val ∣ 15 → 3 ≤ x.val →
        x.val = 3 ∨ x.val = 5 ∨ x.val = 15 := by decide
    exact hs_fin ⟨s, by omega⟩ hs_dvd hs_ge
  rcases hs_cases with rfl | rfl | rfl <;> omega

end HoffmanSingleton

/-! ### 3. Concrete Girth-5 SRGs and Uniqueness for Degree `d ≤ 3` -/

section ConcreteAndUniqueness

/-- The `5`-cycle `cycleGraph 5` has extended girth `5`. -/
theorem egirth_cycleGraph_five : (cycleGraph 5).egirth = 5 := by
  refine le_antisymm ?_ (five_le_egirth_of_isSRGWith isSRGWith_cycleGraph_five)
  simpa using (cycleGraph.isCycle_cycle (n := 2)).egirth_le_length

/-- The Petersen graph `petersenGraph` is strongly regular with parameters `(10, 3, 0, 1)`. -/
theorem isSRGWith_petersenGraph : petersenGraph.IsSRGWith 10 3 0 1 := by
  refine
    { card := by decide
      regular := isRegularOfDegree_petersenGraph
      of_adj := fun u v huv ↦ ?_
      of_not_adj := fun u v hne hnadj ↦ ?_ }
  · rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
    revert u v huv
    decide
  · rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
    revert u v hne hnadj
    decide

/-- The Petersen graph `petersenGraph` has extended girth `5`. -/
theorem egirth_petersenGraph : petersenGraph.egirth = 5 := by
  refine le_antisymm ?_ (five_le_egirth_of_isSRGWith isSRGWith_petersenGraph)
  let w : petersenGraph.Walk (0, false) (0, false) :=
    .cons (by simp : petersenGraph.Adj (0, false) (1, false))
      (.cons (by simp : petersenGraph.Adj (1, false) (2, false))
        (.cons (by simp : petersenGraph.Adj (2, false) (3, false))
          (.cons (by simp : petersenGraph.Adj (3, false) (4, false))
            (.cons (by simp : petersenGraph.Adj (4, false) (0, false)) .nil))))
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.isPath_def]
    · simp
  exact hw.egirth_le_length

/-- Any `2`-regular strongly regular graph with parameters `(n, 2, α, β)`, `1 ≤ β`, and extended
girth `5` is isomorphic to `cycleGraph 5`. -/
theorem iso_cycleGraph_five_of_girth_five_of_degree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n α β : ℕ} (hG : G.IsSRGWith n 2 α β)
    (hβ : 1 ≤ β) (hg : G.egirth = 5) :
    Nonempty (G ≃g cycleGraph 5) := by
  obtain ⟨rfl, rfl, _, rfl, _, _⟩ := params_of_girth_five hG hβ hg
  obtain ⟨φ⟩ := exists_cycleGraph_copy_of_egirth_eq (by decide : 2 < 5) hg
  have hcard : Fintype.card (Fin 5) = Fintype.card V := by
    rw [Fintype.card_fin, hG.card]
    norm_num
  have hdeg : ∀ i : Fin 5, G.degree (φ i) ≤ (cycleGraph 5).degree i := fun i ↦ by
    rw [hG.regular (φ i), cycleGraph_degree_three_le]
  exact ⟨(copyToIsoOfCardEqOfDegreeLe φ hcard hdeg).symm⟩

/-- Any `3`-regular strongly regular graph with parameters `(n, 3, α, β)`, `1 ≤ β`, and extended
girth `5` is isomorphic to `petersenGraph`. -/
theorem iso_petersenGraph_of_girth_five_of_degree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n α β : ℕ} (hG : G.IsSRGWith n 3 α β)
    (hβ : 1 ≤ β) (hg : G.egirth = 5) :
    Nonempty (G ≃g petersenGraph) := by
  classical
  obtain ⟨rfl, rfl, _, rfl, _, _⟩ := params_of_girth_five hG hβ hg
  obtain ⟨φ⟩ := exists_cycleGraph_copy_of_egirth_eq (by decide : 2 < 5) hg
  let v : Fin 5 → V := φ
  have hv_adj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := fun i ↦
    φ.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 5) i)
  have hv_adj_pred : ∀ i : Fin 5, G.Adj (v i) (v (i - 1)) := fun i ↦ by
    simpa using (hv_adj_succ (i - 1)).symm
  have hv_pred_ne_succ : ∀ i : Fin 5, v (i - 1) ≠ v (i + 1) := fun i h ↦ by
    have hfin : ∀ k : Fin 5, k - 1 ≠ k + 1 := by decide
    exact hfin i (φ.injective h)
  have hex_third : ∀ i : Fin 5,
      ∃ u₀ : V, G.neighborFinset (v i) \ {v (i - 1), v (i + 1)} = {u₀} := fun i ↦ by
    rw [← Finset.card_eq_one]
    have hsub : {v (i - 1), v (i + 1)} ⊆ G.neighborFinset (v i) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hv_adj_pred i
      · exact hv_adj_succ i
    rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hG.regular (v i),
      Finset.card_pair (hv_pred_ne_succ i)]
  let u : Fin 5 → V := fun i ↦ Classical.choose (hex_third i)
  have hu_spec : ∀ i : Fin 5,
      G.neighborFinset (v i) \ {v (i - 1), v (i + 1)} = {u i} := fun i ↦
    Classical.choose_spec (hex_third i)
  have hu_adj : ∀ i : Fin 5, G.Adj (v i) (u i) := fun i ↦ by
    have hmem : u i ∈ G.neighborFinset (v i) \ {v (i - 1), v (i + 1)} := by
      rw [hu_spec i]
      exact Finset.mem_singleton_self _
    exact (mem_neighborFinset G (v i) (u i)).mp (Finset.mem_sdiff.mp hmem).1
  have hu_ne_pred : ∀ i : Fin 5, u i ≠ v (i - 1) := fun i h ↦ by
    have hmem : u i ∈ G.neighborFinset (v i) \ {v (i - 1), v (i + 1)} := by
      rw [hu_spec i]
      exact Finset.mem_singleton_self _
    have hnot := (Finset.mem_sdiff.mp hmem).2
    simp [h] at hnot
  have hu_ne_succ : ∀ i : Fin 5, u i ≠ v (i + 1) := fun i h ↦ by
    have hmem : u i ∈ G.neighborFinset (v i) \ {v (i - 1), v (i + 1)} := by
      rw [hu_spec i]
      exact Finset.mem_singleton_self _
    have hnot := (Finset.mem_sdiff.mp hmem).2
    simp [h] at hnot
  have hnbr_cases : ∀ i : Fin 5, ∀ w : V, G.Adj (v i) w →
      w = v (i - 1) ∨ w = v (i + 1) ∨ w = u i := fun i w hw ↦ by
    by_cases hw_pair : w ∈ ({v (i - 1), v (i + 1)} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw_pair
      rcases hw_pair with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hmem : w ∈ G.neighborFinset (v i) \ {v (i - 1), v (i + 1)} :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G (v i) w).mpr hw, hw_pair⟩
      rw [hu_spec i, Finset.mem_singleton] at hmem
      exact Or.inr (Or.inr hmem)
  have hv_nadj_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := fun i hadj ↦
    not_mem_commonNeighbors_of_isSRGWith hG hadj
      ⟨hv_adj_succ i, by simpa [add_assoc] using (hv_adj_succ (i + 1)).symm⟩
  have hv_ne_two : ∀ i : Fin 5, v i ≠ v (i + 2) := fun i h ↦ by
    have hfin : ∀ k : Fin 5, k ≠ k + 2 := by decide
    exact hfin i (φ.injective h)
  have hfin5_cases : ∀ i j : Fin 5,
      j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 2 ∨ i = j + 1 := by decide
  have hu_ne_v : ∀ i j : Fin 5, u i ≠ v j := fun i j hij ↦ by
    rcases hfin5_cases i j with h | h | h | h | h
    · rw [h] at hij
      exact (hu_adj i).ne hij.symm
    · rw [h] at hij
      exact hu_ne_succ i hij
    · rw [h] at hij
      exact hv_nadj_two i (hij ▸ hu_adj i)
    · rw [h] at hij
      exact hv_nadj_two j (hij ▸ (hu_adj (j + 2)).symm)
    · rw [h] at hij
      exact (hu_ne_pred (j + 1)) (by simpa [add_sub_cancel_right] using hij)
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    by_contra hne
    rcases hfin5_cases i j with hji | rfl | rfl | rfl | rfl
    · exact hne hji.symm
    · exact not_mem_commonNeighbors_of_isSRGWith hG (hv_adj_succ i)
        ⟨hu_adj i, hij ▸ hu_adj (i + 1)⟩
    · exact hu_ne_v i (i + 1) <| eq_of_mem_commonNeighbors_of_isSRGWith hG (hv_ne_two i)
        (hv_nadj_two i) ⟨hu_adj i, hij ▸ hu_adj (i + 2)⟩
        ⟨hv_adj_succ i, by simpa [add_assoc] using (hv_adj_succ (i + 1)).symm⟩
    · exact hu_ne_v j (j + 1) <| eq_of_mem_commonNeighbors_of_isSRGWith hG (hv_ne_two j)
        (hv_nadj_two j) ⟨hu_adj j, hij.symm ▸ hu_adj (j + 2)⟩
        ⟨hv_adj_succ j, by simpa [add_assoc] using (hv_adj_succ (j + 1)).symm⟩
    · exact not_mem_commonNeighbors_of_isSRGWith hG (hv_adj_succ j)
        ⟨hu_adj j, hij.symm ▸ hu_adj (j + 1)⟩
  have hu_adj_two : ∀ i : Fin 5, G.Adj (u i) (u (i + 2)) := fun i ↦ by
    have hne : u i ≠ v (i + 2) := hu_ne_v i (i + 2)
    have hnadj : ¬ G.Adj (u i) (v (i + 2)) := fun hadj ↦
      hu_ne_v i (i + 1) <| eq_of_mem_commonNeighbors_of_isSRGWith hG (hv_ne_two i)
        (hv_nadj_two i) ⟨hu_adj i, hadj.symm⟩
        ⟨hv_adj_succ i, by simpa [add_assoc] using (hv_adj_succ (i + 1)).symm⟩
    have hpos : 0 < Fintype.card (G.commonNeighbors (u i) (v (i + 2))) := by
      rw [hG.of_not_adj hne hnadj]
      decide
    obtain ⟨⟨w, hwu, hwv⟩⟩ := Fintype.card_pos_iff.mp hpos
    rcases hnbr_cases (i + 2) w hwv with hw_eq | hw_eq | hw_eq
    · have hw_eq' : w = v (i + 1) := by simpa [add_sub_assoc] using hw_eq
      subst hw_eq'
      exact False.elim
        (not_mem_commonNeighbors_of_isSRGWith hG (hv_adj_succ i) ⟨hu_adj i, hwu.symm⟩)
    · have hw_eq' : w = v (i + 3) := by simpa [add_assoc] using hw_eq
      subst hw_eq'
      have hi_eq : (i + 3) + 2 = i := by
        calc (i + 3) + 2 = i + (3 + 2) := add_assoc i 3 2
          _ = i + 0 := rfl
          _ = i := add_zero i
      have hne30 : v (i + 3) ≠ v i := by simpa [hi_eq] using hv_ne_two (i + 3)
      have hn30 : ¬ G.Adj (v (i + 3)) (v i) := by simpa [hi_eq] using hv_nadj_two (i + 3)
      exact False.elim <| hu_ne_v i (i + 4) <| eq_of_mem_commonNeighbors_of_isSRGWith hG hne30 hn30
        ⟨hwu.symm, hu_adj i⟩ ⟨by simpa [add_assoc] using hv_adj_succ (i + 3),
          by simpa [add_assoc] using (hv_adj_succ (i + 4)).symm⟩
    · exact hw_eq ▸ hwu
  let fFun : Fin 5 × Bool → V := fun x ↦ if x.2 then u x.1 else v x.1
  have hf_inj : Function.Injective fFun := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ h
    cases b₁ <;> cases b₂ <;> dsimp [fFun] at h
    · exact Prod.ext (φ.injective h) rfl
    · exact absurd h.symm (hu_ne_v j i)
    · exact absurd h (hu_ne_v i j)
    · exact Prod.ext (hu_inj h) rfl
  have hf_map : ∀ {x y : Fin 5 × Bool}, petersenGraph.Adj x y → G.Adj (fFun x) (fFun y) := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ h
    rw [petersenGraph_adj] at h
    cases b₁ <;> cases b₂ <;> dsimp [fFun] at h ⊢
    · rcases h with rfl | rfl
      · exact hv_adj_succ i
      · exact (hv_adj_succ j).symm
    · subst h
      exact hu_adj i
    · subst h
      exact (hu_adj i).symm
    · rcases h with rfl | rfl
      · exact hu_adj_two i
      · exact (hu_adj_two j).symm
  let fCopy : Copy petersenGraph G := ⟨⟨fFun, hf_map⟩, hf_inj⟩
  have hcard : Fintype.card (Fin 5 × Bool) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hG.card]
    norm_num
  have hdeg : ∀ x : Fin 5 × Bool, G.degree (fCopy x) ≤ petersenGraph.degree x := fun x ↦ by
    rw [hG.regular (fCopy x), isRegularOfDegree_petersenGraph x]
  exact ⟨(copyToIsoOfCardEqOfDegreeLe fCopy hcard hdeg).symm⟩

/-- Any strongly regular graph with parameters `(n, d, α, β)`, `1 ≤ β`, extended girth `5`, and
degree `d ≤ 3` is isomorphic to either `cycleGraph 5` or `petersenGraph`. -/
theorem iso_cycleGraph_five_or_petersenGraph_of_girth_five_of_degree_le_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n d α β : ℕ}
    (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) (hg : G.egirth = 5) (hd : d ≤ 3) :
    Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g petersenGraph) := by
  obtain ⟨_, _, hd2, _, _, _⟩ := params_of_girth_five hG hβ hg
  have hd_cases : d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl
  · exact Or.inl (iso_cycleGraph_five_of_girth_five_of_degree_two hG hβ hg)
  · exact Or.inr (iso_petersenGraph_of_girth_five_of_degree_three hG hβ hg)

end ConcreteAndUniqueness

end Papers.arxiv_1907_06733
