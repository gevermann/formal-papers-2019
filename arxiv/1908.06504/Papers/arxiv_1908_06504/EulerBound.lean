module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06504.RotationBridge

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Euler Edge Bounds: Lemma 1 and Lemma 5 (Appendix D)

Derives **Lemma 1** (`lemma:main`, Section 2 of `arXiv:1908.06504`), its `2n - 4` corollary, and
**Lemma 5** (Appendix D, `ap:unconnected` of `arXiv:1908.06504`) from the planarization and
rotation-system Euler formula established in `Planarization.lean` and `RotationBridge.lean`.

## Main results

- `lemma_main_plane`, `lemma_main`, `lemma_main_ceil`: `2m + k + 4 ≤ 4n` (equivalently
  `m ≤ 2n - 2 - ⌈k/2⌉`) for connected drawings with `TAR > 60°`.
- `four_le_unboundedCellSize`: `4 ≤ k` for connected drawings on `n ≥ 3` vertices with `TAR > 60°`.
- `cor_two_n_sub_four`: `m ≤ 2n - 4` for connected drawings on `n ≥ 3` vertices with `TAR > 60°`.
- `lemma_disconnected`: for disconnected drawings on `n ≥ 3` vertices with `TAR > 60°`, either
  `m ≤ 2n - 6` or `(n, m) = (3, 1)` (the exception `E0`).
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open scoped Real

section LemmaOneAndLemmaFive

variable {V : Type*}

/-- Plane specialization of **Lemma 1** (`lemma:main` of `arXiv:1908.06504`): for a connected
plane straight-line drawing with `TAR > 60°`, `2m + k + 4 ≤ 4n`. -/
theorem lemma_main_plane [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected)
    (ht : Real.pi / 3 < totalAngularResolution G ν) :
    2 * G.edgeSet.ncard + planeUnboundedCellSize G ν + 4 ≤ 4 * Nat.card V := by
  by_cases he : G.edgeSet.Nonempty
  · have hid := plane_face_excess_identity hP hconn he ht
    omega
  · have hm : G.edgeSet.ncard = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp he, Set.ncard_empty]
    have hk : planeUnboundedCellSize G ν = 0 :=
      planeUnboundedCellSize_eq_zero_of_not_nonempty he
    have hn : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨hconn.nonempty, inferInstance⟩
    omega

/-- **Lemma 1** (`lemma:main` of `arXiv:1908.06504`): for any straight-line drawing `D = (G, ν)`
of a connected finite graph `G` with `n` vertices, `m` edges, unbounded cell size `k`, and
`TAR(D) > 60°`, we have `2m + k + 4 ≤ 4n` (equivalently `m ≤ 2n - 2 - ⌈k/2⌉`). -/
theorem lemma_main [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (hconn : G.Connected)
    (ht : Real.pi / 3 < totalAngularResolution G ν) :
    2 * G.edgeSet.ncard + unboundedCellSize G ν + 4 ≤ 4 * Nat.card V := by
  have ht0 : 0 < totalAngularResolution G ν := lt_trans (by positivity) ht
  have hfin : Finite (PlanarizedVert G ν) := planarizedVert_finite hD ht0
  have hP := planarized_isPlaneStraightLineDrawing hD
  have hconnP := planarized_connected hD ht0 hconn
  have htP : Real.pi / 3 < totalAngularResolution (planarizedGraph G ν) (planarizedPos G ν) :=
    lt_of_lt_of_le ht (planarized_tar_ge hD ht)
  have hbound := lemma_main_plane hP hconnP htP
  have hV := planarized_card_verts hD ht0
  have hE := planarized_card_edges hD ht
  rw [unboundedCellSize_eq_planarized hfin]
  omega

/-- Ceiling form of **Lemma 1** (`lemma:main`): `m + ⌈k/2⌉ + 2 ≤ 2n`. -/
theorem lemma_main_ceil [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (hconn : G.Connected)
    (ht : Real.pi / 3 < totalAngularResolution G ν) :
    G.edgeSet.ncard + (unboundedCellSize G ν + 1) / 2 + 2 ≤ 2 * Nat.card V := by
  have h := lemma_main hD hconn ht
  omega

/-- For any connected graph on `n ≥ 3` vertices with `TAR(D) > 60°`, the unbounded cell size
satisfies `4 ≤ k`. -/
theorem four_le_unboundedCellSize [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (hconn : G.Connected)
    (hn : 3 ≤ Nat.card V) (ht : Real.pi / 3 < totalAngularResolution G ν) :
    4 ≤ unboundedCellSize G ν := by
  have ht0 : 0 < totalAngularResolution G ν := lt_trans (by positivity) ht
  have hfin : Finite (PlanarizedVert G ν) := planarizedVert_finite hD ht0
  have hP := planarized_isPlaneStraightLineDrawing hD
  have hconnP := planarized_connected hD ht0 hconn
  have htP : Real.pi / 3 < totalAngularResolution (planarizedGraph G ν) (planarizedPos G ν) :=
    lt_of_lt_of_le ht (planarized_tar_ge hD ht)
  have hnP : 3 ≤ Nat.card (PlanarizedVert G ν) := by
    rw [planarized_card_verts hD ht0]; omega
  have heP : (planarizedGraph G ν).edgeSet.Nonempty := by
    have : Fintype (PlanarizedVert G ν) := Fintype.ofFinite _
    have hgt1 : 1 < Fintype.card (PlanarizedVert G ν) := by
      rw [← Nat.card_eq_fintype_card]; omega
    have : Nontrivial (PlanarizedVert G ν) := Fintype.one_lt_card_iff_nontrivial.mp hgt1
    obtain ⟨u, v, huv⟩ := exists_pair_ne (PlanarizedVert G ν)
    obtain ⟨w⟩ := hconnP u v
    cases w with
    | nil => exact (huv rfl).elim
    | cons hadj _ => exact ⟨s(u, _), hadj⟩
  rw [unboundedCellSize_eq_planarized hfin, planeUnboundedCellSize_eq_faceSize hP hconnP heP]
  exact four_le_faceSize_of_three_le_card hP hconnP hnP htP _

/-- Corollary of **Lemma 1** (`arXiv:1908.06504`, Section 2): every connected graph on `n ≥ 3`
vertices admitting a drawing with `TAR > 60°` has at most `2n - 4` edges. -/
theorem cor_two_n_sub_four [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (hconn : G.Connected)
    (hn : 3 ≤ Nat.card V) (ht : Real.pi / 3 < totalAngularResolution G ν) :
    G.edgeSet.ncard + 4 ≤ 2 * Nat.card V := by
  have h1 := lemma_main hD hconn ht
  have hk := four_le_unboundedCellSize hD hconn hn ht
  omega

/-- **Lemma 5** (Appendix D, `ap:unconnected` of `arXiv:1908.06504`): for any straight-line
drawing `D = (G, ν)` of a disconnected finite graph `G` with `n ≥ 3` vertices, `m` edges, and
`TAR(D) > 60°`, either `m ≤ 2n - 6` or `(n, m) = (3, 1)` (the exception `E0`). -/
theorem lemma_disconnected [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (hdisc : ¬ G.Connected)
    (hn : 3 ≤ Nat.card V) (ht : Real.pi / 3 < totalAngularResolution G ν) :
    G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨ (Nat.card V = 3 ∧ G.edgeSet.ncard = 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V)).1
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hcc_ge2 : 2 ≤ Fintype.card G.ConnectedComponent := by
    by_contra hlt
    have hle1 : Fintype.card G.ConnectedComponent ≤ 1 := by omega
    have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hle1
    apply hdisc
    refine ⟨fun u v ↦ SimpleGraph.ConnectedComponent.exact
      (Subsingleton.elim (G.connectedComponentMk u) (G.connectedComponentMk v))⟩
  let nC : G.ConnectedComponent → ℕ := fun C ↦ Nat.card C.supp
  let mC : G.ConnectedComponent → ℕ := fun C ↦ C.toSimpleGraph.edgeSet.ncard
  let δ : G.ConnectedComponent → ℕ := fun C ↦ if nC C = 1 then 2 else if nC C = 2 then 3 else 4
  have hsum_V : ∑ C : G.ConnectedComponent, nC C = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hpart : (Finset.univ : Finset V).card =
        ∑ C : G.ConnectedComponent,
          (Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C).card :=
      Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ _
    rw [hpart]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have : Fintype C.supp := Fintype.ofFinite _
    rw [show nC C = Fintype.card C.supp from Nat.card_eq_fintype_card]
    refine Fintype.card_of_subtype (Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C) ?_
    intro v; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hsum_E : ∑ C : G.ConnectedComponent, mC C = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    let E := G.edgeFinset
    have hcomp_eq : ∀ {u v : V}, G.Adj u v →
        G.connectedComponentMk u = G.connectedComponentMk v := fun huv ↦
      SimpleGraph.ConnectedComponent.sound huv.reachable
    have hcard_sig : ∑ C : G.ConnectedComponent, (C.toSimpleGraph.edgeFinset).card = E.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun (p : Σ C : G.ConnectedComponent, Sym2 C.supp) _ ↦
        Sym2.map Subtype.val p.2) ?_ ?_ ?_
      · rintro ⟨C, e⟩ he
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with | _ a b =>
        exact SimpleGraph.mem_edgeFinset.mpr he
      · rintro ⟨C₁, e₁⟩ he₁ ⟨C₂, e₂⟩ he₂ hmap
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeFinset] at he₁ he₂
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        change s(a₁.1, b₁.1) = s(a₂.1, b₂.1) at hmap
        have hC : C₁ = C₂ := by
          rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩
          · have ha1 : G.connectedComponentMk a₁.1 = C₁ := a₁.2
            have ha2 : G.connectedComponentMk a₂.1 = C₂ := a₂.2
            rw [← ha1, ← ha2, h1]
          · have ha1 : G.connectedComponentMk a₁.1 = C₁ := a₁.2
            have hb2 : G.connectedComponentMk b₂.1 = C₂ := b₂.2
            rw [← ha1, ← hb2, h1]
        subst hC
        congr 1
        rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Subtype.ext h1, Subtype.ext h2]
        · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
      · intro e he
        induction e using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        let C := G.connectedComponentMk u
        have hu : u ∈ C.supp := rfl
        have hv : v ∈ C.supp := (hcomp_eq huv).symm
        refine ⟨⟨C, s(⟨u, hu⟩, ⟨v, hv⟩)⟩, ?_, by simp⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
        exact huv
    rw [← hcard_sig]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [show mC C = C.toSimpleGraph.edgeSet.ncard from rfl,
      ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hcomp_bound : ∀ C : G.ConnectedComponent, mC C + δ C ≤ 2 * nC C ∧ 1 ≤ nC C := by
    intro C
    have hconnC : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
    have hposC : 1 ≤ nC C := Nat.card_pos_iff.mpr ⟨hconnC.nonempty, inferInstance⟩
    refine ⟨?_, hposC⟩
    by_cases h1 : nC C = 1
    · have hsub : Subsingleton C.supp := (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx ↦
        ⟨fun a b ↦ (hx a).trans (hx b).symm⟩
      have hm0 : mC C = 0 := by
        have hem : C.toSimpleGraph.edgeSet = ∅ := by
          ext e; induction e using Sym2.ind with | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
          intro hab; exact hab.ne (Subsingleton.elim a b)
        rw [show mC C = C.toSimpleGraph.edgeSet.ncard from rfl, hem, Set.ncard_empty]
      simp [δ, h1, hm0]
    · by_cases h2 : nC C = 2
      · have : Fintype C.supp := Fintype.ofFinite _
        have hcard2 : Fintype.card C.supp = 2 := by rwa [← Nat.card_eq_fintype_card]
        have hm1 : mC C ≤ 1 := by
          obtain ⟨a, b, hab, huniv⟩ : ∃ a b : C.supp, a ≠ b ∧
              (Finset.univ : Finset C.supp) = {a, b} := by
            obtain ⟨a, b, hab, hfin⟩ := Finset.card_eq_two.mp
              (show (Finset.univ : Finset C.supp).card = 2 by rwa [Finset.card_univ])
            exact ⟨a, b, hab, hfin⟩
          have hsub_e : C.toSimpleGraph.edgeFinset ⊆ {s(a, b)} := by
            intro e he
            induction e using Sym2.ind with | _ x y =>
            have hxy := SimpleGraph.mem_edgeFinset.mp he
            have hx : x = a ∨ x = b := by
              have : x ∈ ({a, b} : Finset C.supp) := huniv ▸ Finset.mem_univ x
              simpa using this
            have hy : y = a ∨ y = b := by
              have : y ∈ ({a, b} : Finset C.supp) := huniv ▸ Finset.mem_univ y
              simpa using this
            simp only [Finset.mem_singleton]
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (hxy.ne rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hxy.ne rfl).elim
          rw [show mC C = C.toSimpleGraph.edgeSet.ncard from rfl,
            ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
          exact (Finset.card_le_card hsub_e).trans (by simp)
        have h21 : ¬ (2 = 1) := by decide
        simp only [δ, h2, h21, ↓reduceIte]; omega
      · have h3 : 3 ≤ nC C := by omega
        have hDC : IsStraightLineDrawing C.toSimpleGraph (ν ∘ Subtype.val) :=
          ⟨hD.1.comp Subtype.val_injective, fun u v huv w hw ↦ hD.2 huv w.1 hw⟩
        have htC : Real.pi / 3 < totalAngularResolution C.toSimpleGraph (ν ∘ Subtype.val) := by
          have hle := totalAngularResolution_comap (f := (Subtype.val : C.supp → V)) (G := G)
            (ν := ν) Subtype.val_injective
          exact lt_of_lt_of_le ht hle
        have hb := cor_two_n_sub_four hDC hconnC h3 htC
        simp only [δ, h1, h2, ↓reduceIte]
        exact hb
  have hsum_bound : G.edgeSet.ncard + ∑ C : G.ConnectedComponent, δ C ≤ 2 * Nat.card V := by
    calc G.edgeSet.ncard + ∑ C : G.ConnectedComponent, δ C
        = ∑ C : G.ConnectedComponent, (mC C + δ C) := by rw [← hsum_E, Finset.sum_add_distrib]
      _ ≤ ∑ C : G.ConnectedComponent, 2 * nC C :=
          Finset.sum_le_sum fun C _ ↦ (hcomp_bound C).1
      _ = 2 * ∑ C : G.ConnectedComponent, nC C := by rw [← Finset.mul_sum]
      _ = 2 * Nat.card V := by rw [hsum_V]
  by_cases h6 : 6 ≤ ∑ C : G.ConnectedComponent, δ C
  · left; omega
  · have hδ_ge2 : ∀ C : G.ConnectedComponent, 2 ≤ δ C := fun C ↦ by
      simp only [δ]; split_ifs <;> omega
    have hcard_le2 : Fintype.card G.ConnectedComponent ≤ 2 := by
      have hge : 2 * Fintype.card G.ConnectedComponent ≤ ∑ C : G.ConnectedComponent, δ C := by
        calc 2 * Fintype.card G.ConnectedComponent
            = ∑ _C : G.ConnectedComponent, 2 := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ ≤ ∑ C : G.ConnectedComponent, δ C := Finset.sum_le_sum fun C _ ↦ hδ_ge2 C
      omega
    have hcard2 : Fintype.card G.ConnectedComponent = 2 := by omega
    obtain ⟨C₁, C₂, hne12, huniv⟩ := Finset.card_eq_two.mp
      (show (Finset.univ : Finset G.ConnectedComponent).card = 2 by rwa [Finset.card_univ])
    have hsum_δ : ∑ C : G.ConnectedComponent, δ C = δ C₁ + δ C₂ := by
      rw [huniv, Finset.sum_pair hne12]
    have hsum_V2 : Nat.card V = nC C₁ + nC C₂ := by
      rw [← hsum_V, huniv, Finset.sum_pair hne12]
    have hsum_E2 : G.edgeSet.ncard = mC C₁ + mC C₂ := by
      rw [← hsum_E, huniv, Finset.sum_pair hne12]
    have hn1 := (hcomp_bound C₁).2
    have hn2 := (hcomp_bound C₂).2
    have hm1 := (hcomp_bound C₁).1
    have hm2 := (hcomp_bound C₂).1
    have h3 : nC C₁ + nC C₂ = 3 := by
      by_contra hne3
      have hge4 : 4 ≤ nC C₁ + nC C₂ := by omega
      have : 6 ≤ δ C₁ + δ C₂ := by
        simp only [δ]; split_ifs <;> omega
      omega
    have hE_le1 : mC C₁ + mC C₂ ≤ 1 := by
      simp only [δ] at hm1 hm2
      split_ifs at hm1 hm2 <;> omega
    by_cases hm0 : G.edgeSet.ncard = 0
    · left; omega
    · right; omega

end LemmaOneAndLemmaFive

end Papers.arxiv_1908_06504
