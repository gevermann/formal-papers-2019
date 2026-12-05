module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Bagheri, Alireza Moghadamfar,
   Farzaneh Ramezani, "Concerning Some Properties of Signed Graphs Associated With Specific
   Graphs", arXiv:1909.06819 (v1), https://arxiv.org/abs/1909.06819v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.SimpleSwitching
public import PaperLib.Combinatorics.SignedGraph.SwitchingAction
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.FinCases

/-!
# Complete Signed Graphs: Lower Bound, Orbit Characterization, and `K_5` Classification

This module formalizes all complete-graph results of Y. Bagheri, A. R. Moghaddamfar, and
F. Ramezani, *Concerning Some Properties of Signed Graphs Associated With Specific Graphs*
(`arXiv:1909.06819v1`), on canonical `SimpleGraph.SignedOn`, `SimpleGraph.SwitchingClass`, and
`SimpleGraph.switchingIsoCount` carriers, under standard Lean axioms:

1. **Lower bound for `K_n` (Theorem 3.1, )**: `nonIsoBoundedMaxDegCount` (`ψ(n, Δ)`)
   and `switchingIsoCount_completeGraph_ge`, proving `ψ(n, ⌊n / 4⌋ - 1) ≤ switchingIsoCount K_n`
   for all `n ≥ 4`.
2. **Orbit characterization for `K_V` (Lemma 3.3, )**: `orbit_completeGraph_eq`
   and its specialization `orbit_completeGraph_fin_eq` to `Fin n`.
3. **Classification of signed `K_5` (Theorem 4.1, , Figure 2)**:
   `card_switchingClass_k5`, `switchingClassK5Equiv : SwitchingClass K_5 ≃ Fin 64` via star
   normalization at vertex `0`, the seven explicit Figure 2 representatives `fig2K5 : Fin 7 → ...`,
   their exact `minNegEdges` values `[0, 1, 2, 3, 2, 3, 4]`, pairwise orbit distinctness, exact
   `Aut(K_5)`-orbit sizes `[1, 10, 15, 12, 15, 10, 1]`, and `switchingIsoCount_k5`.

## Main declarations

* `Papers.arxiv_1909_06819.simpleGraphIsoSetoid`,
  `Papers.arxiv_1909_06819.isoClassMaxDegree`,
  `Papers.arxiv_1909_06819.nonIsoBoundedMaxDegCount`,
  `Papers.arxiv_1909_06819.switchingIsoCount_completeGraph_ge`.
* `Papers.arxiv_1909_06819.orbit_completeGraph_eq`,
  `Papers.arxiv_1909_06819.orbit_completeGraph_fin_eq`.
* `Papers.arxiv_1909_06819.card_switchingClass_k5`,
  `Papers.arxiv_1909_06819.switchingClassK5Equiv`,
  `Papers.arxiv_1909_06819.fig2K5`,
  `Papers.arxiv_1909_06819.minNegEdges_fig2K5`,
  `Papers.arxiv_1909_06819.fig2K5_orbit_ne`,
  `Papers.arxiv_1909_06819.card_orbit_fig2K5`,
  `Papers.arxiv_1909_06819.switchingIsoCount_k5`.

## Source correspondence

From `main.tex` (`arXiv:1909.06819v1`):

* Section 3, Theorem 3.1 (, lines 261-284):
  `nonIsoBoundedMaxDegCount`, `switchingIsoCount_completeGraph_ge`.
* Section 3, Lemma 3.3 (, lines 323-332):
  `orbit_completeGraph_eq`, `orbit_completeGraph_fin_eq`.
* Section 4, Theorem 4.1 & Figure 2 (, lines 343-488):
  `card_switchingClass_k5`, `switchingClassK5Equiv`, `fig2K5`, `minNegEdges_fig2K5`,
  `fig2K5_orbit_ne`, `card_orbit_fig2K5`, `switchingIsoCount_k5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1909_06819

open SimpleGraph

/-! ### 1. Lower Bound for `K_n` (Theorem 3.1) -/

section LowerBound

/-- Graph isomorphism as a `Setoid` on `SimpleGraph V`. -/
def simpleGraphIsoSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r G₁ G₂ := Nonempty (G₁ ≃g G₂)
  iseqv :=
    { refl := fun _ ↦ ⟨Iso.refl⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨ψ.comp φ⟩ }

/-- Definitional characterization of `simpleGraphIsoSetoid`. -/
@[simp]
theorem simpleGraphIsoSetoid_iff {V : Type*} (G₁ G₂ : SimpleGraph V) :
    (simpleGraphIsoSetoid V).r G₁ G₂ ↔ Nonempty (G₁ ≃g G₂) := Iff.rfl

/-- Maximum degree lifted to isomorphism classes of simple graphs on `Fin n`. -/
noncomputable def isoClassMaxDegree (n : ℕ) :
    Quotient (simpleGraphIsoSetoid (Fin n)) → ℕ :=
  Quotient.lift
    (fun G : SimpleGraph (Fin n) ↦
      let _ := Classical.decRel G.Adj
      G.maxDegree)
    fun _ _ ⟨φ⟩ ↦ by classical exact φ.maxDegree_eq

/-- Definitional unfolding of `isoClassMaxDegree`. -/
theorem isoClassMaxDegree_def (n : ℕ) :
    isoClassMaxDegree n =
      Quotient.lift
        (fun G : SimpleGraph (Fin n) ↦
          let _ := Classical.decRel G.Adj
          G.maxDegree)
        fun _ _ h ↦ by
          classical
          rcases h with ⟨φ⟩
          exact φ.maxDegree_eq := by
  rw [isoClassMaxDegree]

/-- Evaluation of `isoClassMaxDegree` on an isomorphism class `⟦G⟧`. -/
@[simp]
theorem isoClassMaxDegree_mk (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    isoClassMaxDegree n (Quotient.mk (simpleGraphIsoSetoid (Fin n)) G) = G.maxDegree := by
  rw [isoClassMaxDegree]
  dsimp
  congr 1

/-- The number `ψ(n, Δ)` of isomorphism classes of simple graphs on `n` vertices with maximum
degree at most `Δ`. -/
noncomputable def nonIsoBoundedMaxDegCount (n Δ : ℕ) : ℕ :=
  Nat.card {q : Quotient (simpleGraphIsoSetoid (Fin n)) // isoClassMaxDegree n q ≤ Δ}

/-- Definitional unfolding of `nonIsoBoundedMaxDegCount`. -/
theorem nonIsoBoundedMaxDegCount_def (n Δ : ℕ) :
    nonIsoBoundedMaxDegCount n Δ =
      Nat.card {q : Quotient (simpleGraphIsoSetoid (Fin n)) // isoClassMaxDegree n q ≤ Δ} := by
  rw [nonIsoBoundedMaxDegCount]

private theorem ofNegGraph_isIso_of_iso {n : ℕ} {Γ₁ Γ₂ : SimpleGraph (Fin n)}
    [DecidableRel Γ₁.Adj] [DecidableRel Γ₂.Adj] (φ : Γ₁ ≃g Γ₂) :
    (SignedOn.ofNegGraph (⊤ : SimpleGraph (Fin n)) Γ₁).IsIso
      (SignedOn.ofNegGraph (⊤ : SimpleGraph (Fin n)) Γ₂) := by
  let K : SimpleGraph (Fin n) := ⊤
  let ψ : K ≃g K := SimpleGraph.Iso.completeGraph φ.toEquiv
  refine ⟨ψ, fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : K.Adj u v := K.mem_edgeSet.mp he
    have hmap : ψ.mapEdgeSet ⟨s(u, v), K.mem_edgeSet.mpr huv⟩ =
        ⟨s(φ u, φ v), K.mem_edgeSet.mpr (ψ.map_adj_iff.mpr huv)⟩ := rfl
    change (SignedOn.ofNegGraph K Γ₂).sign (ψ.mapEdgeSet ⟨s(u, v), K.mem_edgeSet.mpr huv⟩) =
      (SignedOn.ofNegGraph K Γ₁).sign ⟨s(u, v), K.mem_edgeSet.mpr huv⟩
    rw [hmap, SignedOn.ofNegGraph_sign, SignedOn.ofNegGraph_sign]
    have hmem : s(φ u, φ v) ∈ Γ₂.edgeSet ↔ s(u, v) ∈ Γ₁.edgeSet := by
      simp only [SimpleGraph.mem_edgeSet, φ.map_adj_iff]
    simp [hmem]

private theorem iso_of_ofNegGraph_isSwitchingIso {n : ℕ} (hn : 4 ≤ n)
    {Γ₁ Γ₂ : SimpleGraph (Fin n)} [DecidableRel Γ₁.Adj] [DecidableRel Γ₂.Adj]
    (hΓ₁ : Γ₁.maxDegree ≤ n / 4 - 1) (hΓ₂ : Γ₂.maxDegree ≤ n / 4 - 1)
    (hsw : (SignedOn.ofNegGraph (⊤ : SimpleGraph (Fin n)) Γ₁).IsSwitchingIso
      (SignedOn.ofNegGraph (⊤ : SimpleGraph (Fin n)) Γ₂)) :
    Nonempty (Γ₁ ≃g Γ₂) := by
  classical
  let K : SimpleGraph (Fin n) := ⊤
  let sg₁ : K.SignedOn := SignedOn.ofNegGraph K Γ₁
  let sg₂ : K.SignedOn := SignedOn.ofNegGraph K Γ₂
  rcases hsw with ⟨sg₃, ⟨θ, rfl⟩, ⟨φ, hφ⟩⟩
  have hsg₁_neg : sg₁.negGraph = Γ₁ := SignedOn.negGraph_ofNegGraph_of_le K le_top
  have hsg₂_neg : sg₂.negGraph = Γ₂ := SignedOn.negGraph_ofNegGraph_of_le K le_top
  have hneg_iso : Γ₁ ≃g (sg₂.switch θ).negGraph :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        change (sg₂.switch θ).negGraph.Adj (φ u) (φ v) ↔ Γ₁.Adj u v
        rw [← hsg₁_neg, SignedOn.negGraph_adj, SignedOn.negGraph_adj]
        constructor
        · rintro ⟨huv, hs⟩
          have huv' : K.Adj u v := φ.map_rel_iff.mp huv
          have hsign := hφ ⟨s(u, v), K.mem_edgeSet.mpr huv'⟩
          have hmap : φ.mapEdgeSet ⟨s(u, v), K.mem_edgeSet.mpr huv'⟩ =
              ⟨s(φ u, φ v), K.mem_edgeSet.mpr huv⟩ := rfl
          change (sg₂.switch θ).sign (φ.mapEdgeSet ⟨s(u, v), K.mem_edgeSet.mpr huv'⟩) =
            sg₁.sign ⟨s(u, v), K.mem_edgeSet.mpr huv'⟩ at hsign
          rw [hmap, hs] at hsign
          exact ⟨huv', hsign.symm⟩
        · rintro ⟨huv', hs⟩
          have huv : K.Adj (φ u) (φ v) := φ.map_adj_iff.mpr huv'
          have hsign := hφ ⟨s(u, v), K.mem_edgeSet.mpr huv'⟩
          have hmap : φ.mapEdgeSet ⟨s(u, v), K.mem_edgeSet.mpr huv'⟩ =
              ⟨s(φ u, φ v), K.mem_edgeSet.mpr huv⟩ := rfl
          change (sg₂.switch θ).sign (φ.mapEdgeSet ⟨s(u, v), K.mem_edgeSet.mpr huv'⟩) =
            sg₁.sign ⟨s(u, v), K.mem_edgeSet.mpr huv'⟩ at hsign
          rw [hmap, hs] at hsign
          exact ⟨huv, hsign⟩ }
  let S : Finset (Fin n) := Finset.univ.filter (fun v ↦ θ v = -1)
  by_cases hS0 : S = ∅
  · have hθ1 : θ = 1 := funext fun v ↦ by
      have hv : v ∉ S := hS0 ▸ Finset.notMem_empty v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases Int.units_eq_one_or (θ v) with h1 | h1
      · exact h1
      · exact absurd h1 hv
    rw [hθ1, SignedOn.switch_one, hsg₂_neg] at hneg_iso
    exact ⟨hneg_iso⟩
  · by_cases hSu : S = Finset.univ
    · have hθneg1 : θ = -1 := funext fun v ↦ by
        have hv : v ∈ S := hSu ▸ Finset.mem_univ v
        simpa [S] using hv
      rw [hθneg1, SignedOn.switch_neg, SignedOn.switch_one, hsg₂_neg] at hneg_iso
      exact ⟨hneg_iso⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
      have hScne : Sᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
        exact hSu
      let θ' : Fin n → ℤˣ := if S.card ≤ n / 2 then θ else -θ
      let S' : Finset (Fin n) := Finset.univ.filter (fun v ↦ θ' v = -1)
      have hsw_eq : sg₂.switch θ' = sg₂.switch θ := by
        dsimp [θ']
        split_ifs with h
        · rfl
        · exact SignedOn.switch_neg sg₂ θ
      have hS'_eq : S' = if S.card ≤ n / 2 then S else Sᶜ := by
        ext v
        dsimp [S', θ']
        split_ifs with h
        · simp [S]
        · simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Pi.neg_apply]
          rcases Int.units_eq_one_or (θ v) with hv | hv <;> simp [hv]
      have hS'ne : S'.Nonempty := by
        rw [hS'_eq]
        split_ifs <;> assumption
      have hS'card : S'.card ≤ n / 2 := by
        rw [hS'_eq]
        split_ifs with h
        · exact h
        · have hsum : S.card + Sᶜ.card = n := by simp [Fintype.card_fin]
          omega
      obtain ⟨v, hv⟩ := hS'ne
      have hθ'v : θ' v = -1 := by
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hv
      have hsub : S'ᶜ ⊆ (sg₂.switch θ').negGraph.neighborFinset v ∪ Γ₂.neighborFinset v := by
        intro w hw
        have hw_not : w ∉ S' := Finset.mem_compl.mp hw
        have hθ'w : θ' w = 1 := by
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hw_not
          rcases Int.units_eq_one_or (θ' w) with h1 | h1
          · exact h1
          · exact absurd h1 hw_not
        have hvw : v ≠ w := fun h ↦ hw_not (h ▸ hv)
        by_cases hΓ₂vw : Γ₂.Adj v w
        · exact Finset.mem_union_right _ ((Γ₂.mem_neighborFinset v w).mpr hΓ₂vw)
        · refine Finset.mem_union_left _ (((sg₂.switch θ').negGraph.mem_neighborFinset v w).mpr ?_)
          have hKvw : K.Adj v w := hvw
          refine ⟨hKvw, ?_⟩
          rw [SignedOn.switch_sign_mk sg₂ θ' hKvw, hθ'v, hθ'w]
          have hsg₂vw : sg₂.sign ⟨s(v, w), K.mem_edgeSet.mpr hKvw⟩ = 1 := by
            simp only [sg₂, SignedOn.ofNegGraph_sign, SimpleGraph.mem_edgeSet, hΓ₂vw,
              ↓reduceIte]
          rw [hsg₂vw]
          decide
      have hcard_le : S'ᶜ.card ≤
          (sg₂.switch θ').negGraph.degree v + Γ₂.degree v := by
        calc S'ᶜ.card
            ≤ ((sg₂.switch θ').negGraph.neighborFinset v ∪ Γ₂.neighborFinset v).card :=
              Finset.card_le_card hsub
          _ ≤ ((sg₂.switch θ').negGraph.neighborFinset v).card +
                (Γ₂.neighborFinset v).card := Finset.card_union_le _ _
          _ = (sg₂.switch θ').negGraph.degree v + Γ₂.degree v := by
              rw [SimpleGraph.card_neighborFinset_eq_degree,
                SimpleGraph.card_neighborFinset_eq_degree]
      have hSc_ge : n - n / 2 ≤ S'ᶜ.card := by
        have hsum : S'.card + S'ᶜ.card = n := by simp [Fintype.card_fin]
        omega
      have hdeg_sw : (sg₂.switch θ').negGraph.degree v ≤ n / 4 - 1 := by
        rw [hsw_eq]
        calc (sg₂.switch θ).negGraph.degree v
            ≤ (sg₂.switch θ).negGraph.maxDegree := SimpleGraph.degree_le_maxDegree _ v
          _ = Γ₁.maxDegree := hneg_iso.maxDegree_eq.symm
          _ ≤ n / 4 - 1 := hΓ₁
      have hdeg_Γ₂ : Γ₂.degree v ≤ n / 4 - 1 :=
        (SimpleGraph.degree_le_maxDegree Γ₂ v).trans hΓ₂
      have hneg_gt : n / 4 < (sg₂.switch θ').negDegree v := by
        rw [SignedOn.negDegree_eq_degree]
        omega
      rw [SignedOn.negDegree_eq_degree] at hneg_gt
      omega

/-- **Theorem 3.1**: for `n ≥ 4`, the number of switching isomorphism classes
of signed complete graphs on `n` vertices is at least `ψ(n, ⌊n / 4⌋ - 1)`. -/
theorem switchingIsoCount_completeGraph_ge {n : ℕ} (hn : 4 ≤ n) :
    nonIsoBoundedMaxDegCount n (n / 4 - 1) ≤ switchingIsoCount (⊤ : SimpleGraph (Fin n)) := by
  classical
  let K : SimpleGraph (Fin n) := ⊤
  let f : {q : Quotient (simpleGraphIsoSetoid (Fin n)) //
      isoClassMaxDegree n q ≤ n / 4 - 1} → K.SwitchingIsoClass :=
    fun q ↦ Quotient.lift
      (fun Γ : SimpleGraph (Fin n) ↦
        Quotient.mk (switchingIsoSetoid K) (SignedOn.ofNegGraph K Γ))
      (fun _ _ h ↦ by
        rcases h with ⟨φ⟩
        exact Quotient.sound
          ⟨SignedOn.ofNegGraph K _, SignedOn.isSwitchingEquiv_refl _,
            ofNegGraph_isIso_of_iso φ⟩)
      q.1
  have hf_inj : Function.Injective f := by
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hfeq
    induction q₁ using Quotient.inductionOn with | h Γ₁ =>
    induction q₂ using Quotient.inductionOn with | h Γ₂ =>
    simp only [isoClassMaxDegree_mk] at hq₁ hq₂
    have hsw : (SignedOn.ofNegGraph K Γ₁).IsSwitchingIso (SignedOn.ofNegGraph K Γ₂) :=
      Quotient.exact hfeq
    obtain ⟨φ⟩ := iso_of_ofNegGraph_isSwitchingIso hn hq₁ hq₂ hsw
    exact Subtype.ext (Quotient.sound ⟨φ⟩)
  have : Finite K.SwitchingIsoClass := by
    have : Finite K.SignedOn := Finite.of_fintype K.SignedOn
    exact Quotient.finite (switchingIsoSetoid K)
  rw [nonIsoBoundedMaxDegCount_def, switchingIsoCount_def]
  exact Nat.card_le_card_of_injective f hf_inj

end LowerBound

/-! ### 2. Orbit Characterization for `K_V` (Lemma 3.3) -/

section OrbitCharacterization

/-- **Lemma 3.3**: the `Aut(K_V)`-orbit of `[K_V, σ]` in `Ω_s(K_V)` consists
precisely of the switching classes `[K_V, σ']` admitting a representative whose negative subgraph
is isomorphic to `(K_V, σ)⁻`. -/
theorem orbit_completeGraph_eq {V : Type*} (sg : (⊤ : SimpleGraph V).SignedOn) :
    MulAction.orbit ((⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V))
      (⟦sg⟧ : (⊤ : SimpleGraph V).SwitchingClass) =
    {c' | ∃ sg' : (⊤ : SimpleGraph V).SignedOn,
      ⟦sg'⟧ = c' ∧ Nonempty (sg'.negGraph ≃g sg.negGraph)} := by
  ext c'
  rw [MulAction.mem_orbit_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ • sg, smul_mk φ sg, SignedOn.nonempty_negGraph_smul_iso φ sg⟩
  · rintro ⟨sg', rfl, ⟨ψ⟩⟩
    let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
      SimpleGraph.Iso.completeGraph ψ.symm.toEquiv
    refine ⟨φ, ?_⟩
    rw [smul_mk]
    apply congrArg (Quotient.mk _)
    rw [SignedOn.ext_negGraph_iff]
    ext u v
    rw [SignedOn.negGraph_adj, SignedOn.negGraph_adj]
    constructor
    · rintro ⟨huv, hsign⟩
      have hsymm : (⊤ : SimpleGraph V).Adj (φ.symm u) (φ.symm v) := φ.symm.map_adj_iff.mpr huv
      rw [SignedOn.smul_sign_mk φ sg huv] at hsign
      have hsg : sg.negGraph.Adj (ψ u) (ψ v) := ⟨hsymm, hsign⟩
      exact ⟨(SignedOn.negGraph_le sg') (ψ.map_rel_iff.mp hsg),
        (ψ.map_rel_iff.mp hsg).2⟩
    · rintro ⟨huv, hsign⟩
      have hsg' : sg'.negGraph.Adj u v := ⟨huv, hsign⟩
      have hsg : sg.negGraph.Adj (ψ u) (ψ v) := ψ.map_rel_iff.mpr hsg'
      refine ⟨huv, ?_⟩
      rw [SignedOn.smul_sign_mk φ sg huv]
      exact hsg.2

/-- Specialization of `orbit_completeGraph_eq` to vertex type `Fin n`. -/
theorem orbit_completeGraph_fin_eq (n : ℕ) (sg : (⊤ : SimpleGraph (Fin n)).SignedOn) :
    MulAction.orbit ((⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin n)))
      (⟦sg⟧ : (⊤ : SimpleGraph (Fin n)).SwitchingClass) =
    {c' | ∃ sg' : (⊤ : SimpleGraph (Fin n)).SignedOn,
      ⟦sg'⟧ = c' ∧ Nonempty (sg'.negGraph ≃g sg.negGraph)} :=
  orbit_completeGraph_eq sg

end OrbitCharacterization

/-! ### 3. Classification of Signed `K_5` (Theorem 4.1, Figure 2) -/

section K5Classification

/-- There are `64 = 2^6` switching equivalence classes on `K_5`. -/
theorem card_switchingClass_k5 :
    Nat.card (SwitchingClass (⊤ : SimpleGraph (Fin 5))) = 64 := by
  rw [card_switchingClass_of_connected connected_top,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

private def nonStarPairBit (u v : Fin 5) : Option ℕ :=
  let a := min u v
  let b := max u v
  if a = 1 ∧ b = 2 then some 0
  else if a = 1 ∧ b = 3 then some 1
  else if a = 1 ∧ b = 4 then some 2
  else if a = 2 ∧ b = 3 then some 3
  else if a = 2 ∧ b = 4 then some 4
  else if a = 3 ∧ b = 4 then some 5
  else none

private lemma nonStarPairBit_comm (u v : Fin 5) :
    nonStarPairBit u v = nonStarPairBit v u := by
  simp [nonStarPairBit, min_comm, max_comm]

/-- Decides whether an unordered pair `{u, v}` on `Fin 5` corresponds to a negative edge in
the star-normalized 6-bit mask `m : Fin 64`. -/
def maskEdgeBool (m : Fin 64) (u v : Fin 5) : Bool :=
  match nonStarPairBit u v with
  | some k => m.val.testBit k
  | none => false

private lemma maskEdgeBool_comm (m : Fin 64) (u v : Fin 5) :
    maskEdgeBool m u v = maskEdgeBool m v u := by
  simp [maskEdgeBool, nonStarPairBit_comm]

/-- Edge sign `±1` assigned to `{u, v}` by the star-normalized 6-bit mask `m : Fin 64`. -/
def maskBitSign (m : Fin 64) (u v : Fin 5) : ℤˣ :=
  if maskEdgeBool m u v then -1 else 1

/-- Symmetry of `maskBitSign` in its vertex arguments. -/
theorem maskBitSign_comm (m : Fin 64) (u v : Fin 5) :
    maskBitSign m u v = maskBitSign m v u := by
  simp [maskBitSign, maskEdgeBool_comm]

/-- Canonical star-normalized signed `K_5` associated with a 6-bit mask `m : Fin 64`
(all edges incident to `0` are `+1`; bit `k` records whether the `k`-th edge on `{1, 2, 3, 4}`
is negative). -/
def maskToSignedK5 (m : Fin 64) : (⊤ : SimpleGraph (Fin 5)).SignedOn where
  sign e := Sym2.lift ⟨maskBitSign m, fun _ _ ↦ maskBitSign_comm m _ _⟩ e.1

/-- Definitional unfolding of `maskToSignedK5`. -/
theorem maskToSignedK5_def (m : Fin 64) :
    maskToSignedK5 m =
      ⟨fun e ↦ Sym2.lift ⟨maskBitSign m, fun _ _ ↦ maskBitSign_comm m _ _⟩ e.1⟩ := by
  rw [maskToSignedK5]

/-- Sign of an edge `s(u, v)` in `maskToSignedK5 m`. -/
@[simp]
theorem maskToSignedK5_sign_mk (m : Fin 64) {u v : Fin 5}
    (h : (⊤ : SimpleGraph (Fin 5)).Adj u v) :
    (maskToSignedK5 m).sign ⟨s(u, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr h⟩ =
      if maskEdgeBool m u v then -1 else 1 := by
  rw [maskToSignedK5_def]
  dsimp only
  rw [Sym2.lift_mk]
  dsimp only [maskBitSign]

private def starNormalizeθ (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn) (v : Fin 5) : ℤˣ :=
  if h : v = 0 then 1
  else sg.sign ⟨s(0, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (Ne.symm h)⟩

/-- Canonical star normalization of a signed `K_5` making all edges incident to vertex `0`
positive. -/
def starNormalize (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn) :
    (⊤ : SimpleGraph (Fin 5)).SignedOn :=
  sg.switch (starNormalizeθ sg)

private lemma starNormalize_star_pos (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn)
    {v : Fin 5} (hv : v ≠ 0) :
    (starNormalize sg).sign ⟨s(0, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr hv.symm⟩ = 1 := by
  rw [starNormalize, SignedOn.switch_sign_mk sg (starNormalizeθ sg) hv.symm]
  simp only [starNormalizeθ, ↓reduceDIte, hv, one_mul]
  exact Int.units_mul_self _

private lemma starNormalize_isSwitchingEquiv (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn) :
    SignedOn.IsSwitchingEquiv sg (starNormalize sg) :=
  ⟨starNormalizeθ sg, rfl⟩

private lemma starNormalize_eq_of_isSwitchingEquiv
    {sg₁ sg₂ : (⊤ : SimpleGraph (Fin 5)).SignedOn} (h : SignedOn.IsSwitchingEquiv sg₁ sg₂) :
    starNormalize sg₁ = starNormalize sg₂ := by
  have hsw : SignedOn.IsSwitchingEquiv (starNormalize sg₁) (starNormalize sg₂) :=
    SignedOn.isSwitchingEquiv_trans
      (SignedOn.isSwitchingEquiv_symm (starNormalize_isSwitchingEquiv sg₁))
      (SignedOn.isSwitchingEquiv_trans h (starNormalize_isSwitchingEquiv sg₂))
  rcases hsw with ⟨θ, hθ⟩
  have hconst : ∀ v : Fin 5, θ v = θ 0 := fun v ↦ by
    by_cases hv : v = 0
    · rw [hv]
    · have hadj : (⊤ : SimpleGraph (Fin 5)).Adj 0 v := Ne.symm hv
      have hs := congrArg
        (fun S : (⊤ : SimpleGraph (Fin 5)).SignedOn ↦
          S.sign ⟨s(0, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr hadj⟩) hθ
      rw [starNormalize_star_pos sg₂ hv, SignedOn.switch_sign_mk _ θ hadj,
        starNormalize_star_pos sg₁ hv, mul_one] at hs
      calc θ v = (θ 0 * θ 0) * θ v := by rw [Int.units_mul_self, one_mul]
        _ = θ 0 * (θ 0 * θ v) := by ac_rfl
        _ = θ 0 := by rw [← hs, mul_one]
  have hθeq : θ = 1 ∨ θ = -1 := by
    rcases Int.units_eq_one_or (θ 0) with h0 | h0
    · exact Or.inl (funext fun v ↦ (hconst v).trans h0)
    · exact Or.inr (funext fun v ↦ (hconst v).trans h0)
  rw [hθ]
  rcases hθeq with rfl | rfl
  · exact (SignedOn.switch_one _).symm
  · rw [SignedOn.switch_neg, SignedOn.switch_one]

/-- Extract the 6-bit canonical mask of a signed `K_5` via star normalization at vertex `0`. -/
def signedK5ToMask (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn) : Fin 64 :=
  let sg' := starNormalize sg
  ⟨(if sg'.sign ⟨s(1, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1 then 1
      else 0) +
    (if sg'.sign ⟨s(1, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1 then 2
      else 0) +
    (if sg'.sign ⟨s(1, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1 then 4
      else 0) +
    (if sg'.sign ⟨s(2, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1 then 8
      else 0) +
    (if sg'.sign ⟨s(2, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1 then 16
      else 0) +
    (if sg'.sign ⟨s(3, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1 then 32
      else 0), by
      have h0 : (if sg'.sign ⟨s(1, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have h1 : (if sg'.sign ⟨s(1, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 2 else 0) ≤ 2 := by split_ifs <;> omega
      have h2 : (if sg'.sign ⟨s(1, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 4 else 0) ≤ 4 := by split_ifs <;> omega
      have h3 : (if sg'.sign ⟨s(2, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 8 else 0) ≤ 8 := by split_ifs <;> omega
      have h4 : (if sg'.sign ⟨s(2, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 16 else 0) ≤ 16 := by split_ifs <;> omega
      have h5 : (if sg'.sign ⟨s(3, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 32 else 0) ≤ 32 := by split_ifs <;> omega
      omega⟩

/-- Definitional unfolding of `signedK5ToMask`. -/
theorem signedK5ToMask_def (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn) :
    signedK5ToMask sg =
      let sg' := starNormalize sg
      ⟨(if sg'.sign ⟨s(1, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 1 else 0) +
        (if sg'.sign ⟨s(1, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 2 else 0) +
        (if sg'.sign ⟨s(1, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 4 else 0) +
        (if sg'.sign ⟨s(2, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 8 else 0) +
        (if sg'.sign ⟨s(2, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 16 else 0) +
        (if sg'.sign ⟨s(3, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
          then 32 else 0), by
          have h0 :
              (if sg'.sign ⟨s(1, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
                then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have h1 :
              (if sg'.sign ⟨s(1, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
                then 2 else 0) ≤ 2 := by split_ifs <;> omega
          have h2 :
              (if sg'.sign ⟨s(1, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
                then 4 else 0) ≤ 4 := by split_ifs <;> omega
          have h3 :
              (if sg'.sign ⟨s(2, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
                then 8 else 0) ≤ 8 := by split_ifs <;> omega
          have h4 :
              (if sg'.sign ⟨s(2, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
                then 16 else 0) ≤ 16 := by split_ifs <;> omega
          have h5 :
              (if sg'.sign ⟨s(3, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1
                then 32 else 0) ≤ 32 := by split_ifs <;> omega
          omega⟩ := by
  rw [signedK5ToMask]

private lemma signedK5ToMask_eq_of_isSwitchingEquiv
    {sg₁ sg₂ : (⊤ : SimpleGraph (Fin 5)).SignedOn} (h : SignedOn.IsSwitchingEquiv sg₁ sg₂) :
    signedK5ToMask sg₁ = signedK5ToMask sg₂ := by
  apply Fin.ext
  dsimp [signedK5ToMask]
  rw [starNormalize_eq_of_isSwitchingEquiv h]

private lemma testBit_pack6 (b0 b1 b2 b3 b4 b5 : Bool) :
    let n := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0) +
      (if b4 then 16 else 0) + (if b5 then 32 else 0)
    n.testBit 0 = b0 ∧ n.testBit 1 = b1 ∧ n.testBit 2 = b2 ∧
    n.testBit 3 = b3 ∧ n.testBit 4 = b4 ∧ n.testBit 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private lemma pack6_eq_self (m : Fin 64) :
    (if m.val.testBit 0 then 1 else 0) + (if m.val.testBit 1 then 2 else 0) +
      (if m.val.testBit 2 then 4 else 0) + (if m.val.testBit 3 then 8 else 0) +
      (if m.val.testBit 4 then 16 else 0) + (if m.val.testBit 5 then 32 else 0) = m.val := by
  fin_cases m <;> decide

private lemma starNormalize_maskToSignedK5 (m : Fin 64) :
    starNormalize (maskToSignedK5 m) = maskToSignedK5 m := by
  have hθ : starNormalizeθ (maskToSignedK5 m) = 1 := by
    funext v
    by_cases hv : v = 0
    · simp [starNormalizeθ, hv]
    · simp only [starNormalizeθ, hv, ↓reduceDIte, Pi.one_apply]
      rw [maskToSignedK5_sign_mk m (Ne.symm hv)]
      simp [maskEdgeBool, nonStarPairBit]
  rw [starNormalize, hθ, SignedOn.switch_one]

private lemma signedK5ToMask_maskToSignedK5 (m : Fin 64) :
    signedK5ToMask (maskToSignedK5 m) = m := by
  apply Fin.ext
  dsimp [signedK5ToMask]
  rw [starNormalize_maskToSignedK5, maskToSignedK5_def]
  dsimp only
  simp only [Sym2.lift_mk, maskBitSign]
  simpa [maskEdgeBool, nonStarPairBit] using pack6_eq_self m

private lemma maskEdgeBool_eq_testBit (m : Fin 64) {u v : Fin 5} (k : ℕ)
    (h : nonStarPairBit u v = some k) :
    maskEdgeBool m u v = m.val.testBit k := by
  simp [maskEdgeBool, h]

private lemma maskEdgeBool_eq_false (m : Fin 64) {u v : Fin 5}
    (h : nonStarPairBit u v = none) :
    maskEdgeBool m u v = false := by
  simp [maskEdgeBool, h]

private lemma maskToSignedK5_signedK5ToMask (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn) :
    maskToSignedK5 (signedK5ToMask sg) = starNormalize sg := by
  refine SignedOn.ext_adj fun u v huv ↦ ?_
  let sg' := starNormalize sg
  have htb := testBit_pack6
    (decide (sg'.sign ⟨s(1, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1))
    (decide (sg'.sign ⟨s(1, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1))
    (decide (sg'.sign ⟨s(1, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1))
    (decide (sg'.sign ⟨s(2, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1))
    (decide (sg'.sign ⟨s(2, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1))
    (decide (sg'.sign ⟨s(3, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ = -1))
  dsimp at htb
  simp only [decide_eq_true_eq] at htb
  dsimp only [sg'] at htb
  let e12 : (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    ⟨s(1, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩
  let e13 : (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    ⟨s(1, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩
  let e14 : (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    ⟨s(1, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩
  let e23 : (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    ⟨s(2, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩
  let e24 : (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    ⟨s(2, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩
  let e34 : (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    ⟨s(3, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩
  have hb0 : (signedK5ToMask sg).val.testBit 0 = decide (sg'.sign e12 = -1) := by
    rw [signedK5ToMask_def]; exact htb.1
  have hb1 : (signedK5ToMask sg).val.testBit 1 = decide (sg'.sign e13 = -1) := by
    rw [signedK5ToMask_def]; exact htb.2.1
  have hb2 : (signedK5ToMask sg).val.testBit 2 = decide (sg'.sign e14 = -1) := by
    rw [signedK5ToMask_def]; exact htb.2.2.1
  have hb3 : (signedK5ToMask sg).val.testBit 3 = decide (sg'.sign e23 = -1) := by
    rw [signedK5ToMask_def]; exact htb.2.2.2.1
  have hb4 : (signedK5ToMask sg).val.testBit 4 = decide (sg'.sign e24 = -1) := by
    rw [signedK5ToMask_def]; exact htb.2.2.2.2.1
  have hb5 : (signedK5ToMask sg).val.testBit 5 = decide (sg'.sign e34 = -1) := by
    rw [signedK5ToMask_def]; exact htb.2.2.2.2.2
  rw [maskToSignedK5_sign_mk _ huv]
  change (if maskEdgeBool (signedK5ToMask sg) u v then -1 else 1) =
    sg'.sign ⟨s(u, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · rw [maskEdgeBool_eq_false _ (by decide)]
    simpa using (starNormalize_star_pos sg (by decide : (1 : Fin 5) ≠ 0)).symm
  · rw [maskEdgeBool_eq_false _ (by decide)]
    simpa using (starNormalize_star_pos sg (by decide : (2 : Fin 5) ≠ 0)).symm
  · rw [maskEdgeBool_eq_false _ (by decide)]
    simpa using (starNormalize_star_pos sg (by decide : (3 : Fin 5) ≠ 0)).symm
  · rw [maskEdgeBool_eq_false _ (by decide)]
    simpa using (starNormalize_star_pos sg (by decide : (4 : Fin 5) ≠ 0)).symm
  · rw [maskEdgeBool_eq_false _ (by decide)]
    have he : (⟨s(1, 0), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) =
      ⟨s(0, 1), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ :=
      Subtype.ext Sym2.eq_swap
    simpa [he] using (starNormalize_star_pos sg (by decide : (1 : Fin 5) ≠ 0)).symm
  · exact absurd rfl huv
  · rw [maskEdgeBool_eq_testBit _ 0 (by decide), hb0]
    change _ = sg'.sign e12
    rcases Int.units_eq_one_or (sg'.sign e12) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_testBit _ 1 (by decide), hb1]
    change _ = sg'.sign e13
    rcases Int.units_eq_one_or (sg'.sign e13) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_testBit _ 2 (by decide), hb2]
    change _ = sg'.sign e14
    rcases Int.units_eq_one_or (sg'.sign e14) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_false _ (by decide)]
    have he : (⟨s(2, 0), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) =
      ⟨s(0, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ :=
      Subtype.ext Sym2.eq_swap
    simpa [he] using (starNormalize_star_pos sg (by decide : (2 : Fin 5) ≠ 0)).symm
  · rw [maskEdgeBool_eq_testBit _ 0 (by decide), hb0]
    have he : (⟨s(2, 1), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) = e12 :=
      Subtype.ext Sym2.eq_swap
    change _ = sg'.sign ⟨s(2, 1), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩
    rw [he]
    rcases Int.units_eq_one_or (sg'.sign e12) with hs | hs <;> simp [hs]
  · exact absurd rfl huv
  · rw [maskEdgeBool_eq_testBit _ 3 (by decide), hb3]
    change _ = sg'.sign e23
    rcases Int.units_eq_one_or (sg'.sign e23) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_testBit _ 4 (by decide), hb4]
    change _ = sg'.sign e24
    rcases Int.units_eq_one_or (sg'.sign e24) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_false _ (by decide)]
    have he : (⟨s(3, 0), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) =
      ⟨s(0, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ :=
      Subtype.ext Sym2.eq_swap
    simpa [he] using (starNormalize_star_pos sg (by decide : (3 : Fin 5) ≠ 0)).symm
  · rw [maskEdgeBool_eq_testBit _ 1 (by decide), hb1]
    have he : (⟨s(3, 1), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) = e13 :=
      Subtype.ext Sym2.eq_swap
    change _ = sg'.sign ⟨s(3, 1), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩
    rw [he]
    rcases Int.units_eq_one_or (sg'.sign e13) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_testBit _ 3 (by decide), hb3]
    have he : (⟨s(3, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) = e23 :=
      Subtype.ext Sym2.eq_swap
    change _ = sg'.sign ⟨s(3, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩
    rw [he]
    rcases Int.units_eq_one_or (sg'.sign e23) with hs | hs <;> simp [hs]
  · exact absurd rfl huv
  · rw [maskEdgeBool_eq_testBit _ 5 (by decide), hb5]
    change _ = sg'.sign e34
    rcases Int.units_eq_one_or (sg'.sign e34) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_false _ (by decide)]
    have he : (⟨s(4, 0), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) =
      ⟨s(0, 4), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr (by decide)⟩ :=
      Subtype.ext Sym2.eq_swap
    simpa [he] using (starNormalize_star_pos sg (by decide : (4 : Fin 5) ≠ 0)).symm
  · rw [maskEdgeBool_eq_testBit _ 2 (by decide), hb2]
    have he : (⟨s(4, 1), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) = e14 :=
      Subtype.ext Sym2.eq_swap
    change _ = sg'.sign ⟨s(4, 1), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩
    rw [he]
    rcases Int.units_eq_one_or (sg'.sign e14) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_testBit _ 4 (by decide), hb4]
    have he : (⟨s(4, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) = e24 :=
      Subtype.ext Sym2.eq_swap
    change _ = sg'.sign ⟨s(4, 2), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩
    rw [he]
    rcases Int.units_eq_one_or (sg'.sign e24) with hs | hs <;> simp [hs]
  · rw [maskEdgeBool_eq_testBit _ 5 (by decide), hb5]
    have he : (⟨s(4, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) = e34 :=
      Subtype.ext Sym2.eq_swap
    change _ = sg'.sign ⟨s(4, 3), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩
    rw [he]
    rcases Int.units_eq_one_or (sg'.sign e34) with hs | hs <;> simp [hs]
  · exact absurd rfl huv

/-- Canonical equivalence between switching classes on `K_5` and 6-bit masks `Fin 64` via
star normalization at vertex `0`. -/
def switchingClassK5Equiv : (⊤ : SimpleGraph (Fin 5)).SwitchingClass ≃ Fin 64 where
  toFun := Quotient.lift signedK5ToMask fun _ _ h ↦
    signedK5ToMask_eq_of_isSwitchingEquiv (signedOn_equiv_iff.mp h)
  invFun m := ⟦maskToSignedK5 m⟧
  left_inv c := Quotient.inductionOn c fun sg ↦ Quotient.sound (by
    rw [signedOn_equiv_iff]
    change SignedOn.IsSwitchingEquiv (maskToSignedK5 (signedK5ToMask sg)) sg
    rw [maskToSignedK5_signedK5ToMask]
    exact SignedOn.isSwitchingEquiv_symm (starNormalize_isSwitchingEquiv sg))
  right_inv := signedK5ToMask_maskToSignedK5

/-- Evaluation of `switchingClassK5Equiv` on a class representative. -/
@[simp]
theorem switchingClassK5Equiv_mk (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn) :
    switchingClassK5Equiv ⟦sg⟧ = signedK5ToMask sg := by
  rw [switchingClassK5Equiv]
  rfl

/-- Evaluation of `switchingClassK5Equiv.symm` on a 6-bit mask `m : Fin 64`. -/
@[simp]
theorem switchingClassK5Equiv_symm_apply (m : Fin 64) :
    switchingClassK5Equiv.symm m = ⟦maskToSignedK5 m⟧ := by
  rw [switchingClassK5Equiv]
  rfl

/-- The seven explicit signed `K_5` representatives from Figure 2 (1)-(7) of `arXiv:1909.06819v1`
(identifying polygon corner `p_k` with `k - 1 : Fin 5`). -/
def fig2K5 : Fin 7 → (⊤ : SimpleGraph (Fin 5)).SignedOn
  | 0 => SignedOn.ofNegFinset ⊤ ∅
  | 1 => SignedOn.ofNegFinset ⊤ {s(0, 1)}
  | 2 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(0, 4)}
  | 3 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(0, 4), s(3, 4)}
  | 4 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(3, 4)}
  | 5 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(0, 4), s(1, 4)}
  | 6 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(0, 4), s(1, 4), s(2, 3)}

/-- Definitional expansion of `fig2K5`. -/
theorem fig2K5_def :
    fig2K5 = fun
      | 0 => SignedOn.ofNegFinset ⊤ ∅
      | 1 => SignedOn.ofNegFinset ⊤ {s(0, 1)}
      | 2 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(0, 4)}
      | 3 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(0, 4), s(3, 4)}
      | 4 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(3, 4)}
      | 5 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(0, 4), s(1, 4)}
      | 6 => SignedOn.ofNegFinset ⊤ {s(0, 1), s(0, 4), s(1, 4), s(2, 3)} := by
  funext x
  fin_cases x <;> rfl

private def figMask : Fin 7 → Fin 64 := ![0, 7, 51, 19, 39, 55, 63]

private lemma signedK5ToMask_fig2K5 (i : Fin 7) :
    signedK5ToMask (fig2K5 i) = figMask i := by
  fin_cases i <;> decide

private def thetaBit (t : Fin 16) (v : Fin 5) : Bool :=
  if v.val == 0 then false else t.val.testBit (v.val - 1)

private def thetaFin16 (t : Fin 16) : Fin 5 → ℤˣ :=
  fun v ↦ if thetaBit t v then -1 else 1

private def switchedNegAdj (m : Fin 64) (t : Fin 16) (u v : Fin 5) : Bool :=
  (u != v) && (maskEdgeBool m u v != xor (thetaBit t u) (thetaBit t v))

private lemma switchedNegAdj_iff (m : Fin 64) (t : Fin 16) (u v : Fin 5) :
    ((maskToSignedK5 m).switch (thetaFin16 t)).negGraph.Adj u v ↔
      switchedNegAdj m t u v = true := by
  rw [SignedOn.negGraph_adj]
  by_cases huv : u = v
  · subst huv; simp [switchedNegAdj]
  · have hadj : (⊤ : SimpleGraph (Fin 5)).Adj u v := huv
    have hiff :
        (∃ h : (⊤ : SimpleGraph (Fin 5)).Adj u v,
          ((maskToSignedK5 m).switch (thetaFin16 t)).sign
            ⟨s(u, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr h⟩ = -1) ↔
        ((maskToSignedK5 m).switch (thetaFin16 t)).sign
          ⟨s(u, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr hadj⟩ = -1 :=
      ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨hadj, hs⟩⟩
    have huv_bne : (u != v) = true := bne_iff_ne.mpr huv
    rw [hiff, SignedOn.switch_sign_mk _ _ hadj, maskToSignedK5_sign_mk _ hadj]
    simp only [switchedNegAdj, huv_bne, Bool.true_and, thetaFin16]
    cases maskEdgeBool m u v <;> cases thetaBit t u <;> cases thetaBit t v <;> decide

private lemma testBit_pack4 (b0 b1 b2 b3 : Bool) :
    let n := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0)
    n.testBit 0 = b0 ∧ n.testBit 1 = b1 ∧ n.testBit 2 = b2 ∧ n.testBit 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma exists_thetaFin16_of_mk_eq {m : Fin 64}
    {sg : (⊤ : SimpleGraph (Fin 5)).SignedOn}
    (h : (⟦sg⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) = ⟦maskToSignedK5 m⟧) :
    ∃ t : Fin 16, sg = (maskToSignedK5 m).switch (thetaFin16 t) := by
  rcases Quotient.exact h.symm with ⟨θ, rfl⟩
  let θ' : Fin 5 → ℤˣ := if θ 0 = 1 then θ else -θ
  have hsw : (maskToSignedK5 m).switch θ = (maskToSignedK5 m).switch θ' := by
    dsimp [θ']
    split_ifs with h0
    · rfl
    · exact (SignedOn.switch_neg _ θ).symm
  have h0 : θ' 0 = 1 := by
    dsimp [θ']
    split_ifs with h1
    · exact h1
    · rcases Int.units_eq_one_or (θ 0) with ha | ha
      · exact absurd ha h1
      · simp [ha]
  let t : Fin 16 :=
    ⟨(if θ' 1 = -1 then 1 else 0) + (if θ' 2 = -1 then 2 else 0) +
      (if θ' 3 = -1 then 4 else 0) + (if θ' 4 = -1 then 8 else 0), by
      have ha : (if θ' 1 = -1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hb : (if θ' 2 = -1 then 2 else 0) ≤ 2 := by split_ifs <;> omega
      have hc : (if θ' 3 = -1 then 4 else 0) ≤ 4 := by split_ifs <;> omega
      have hd : (if θ' 4 = -1 then 8 else 0) ≤ 8 := by split_ifs <;> omega
      omega⟩
  have htb := testBit_pack4 (decide (θ' 1 = -1)) (decide (θ' 2 = -1))
    (decide (θ' 3 = -1)) (decide (θ' 4 = -1))
  dsimp at htb
  simp only [decide_eq_true_eq] at htb
  have hb1 : thetaBit t 1 = decide (θ' 1 = -1) := by
    change t.val.testBit 0 = _
    exact htb.1
  have hb2 : thetaBit t 2 = decide (θ' 2 = -1) := by
    change t.val.testBit 1 = _
    exact htb.2.1
  have hb3 : thetaBit t 3 = decide (θ' 3 = -1) := by
    change t.val.testBit 2 = _
    exact htb.2.2.1
  have hb4 : thetaBit t 4 = decide (θ' 4 = -1) := by
    change t.val.testBit 3 = _
    exact htb.2.2.2
  refine ⟨t, ?_⟩
  rw [hsw]
  congr 1
  funext v
  fin_cases v
  · simp [thetaFin16, thetaBit, h0]
  · simp only [thetaFin16]
    rcases Int.units_eq_one_or (θ' 1) with hv | hv <;> simp [hv, hb1]
  · simp only [thetaFin16]
    rcases Int.units_eq_one_or (θ' 2) with hv | hv <;> simp [hv, hb2]
  · simp only [thetaFin16]
    rcases Int.units_eq_one_or (θ' 3) with hv | hv <;> simp [hv, hb3]
  · simp only [thetaFin16]
    rcases Int.units_eq_one_or (θ' 4) with hv | hv <;> simp [hv, hb4]

private def pairs10 : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private lemma pairs10_nodup : pairs10.Nodup := by decide

private lemma mem_pairs10_iff (p : Fin 5 × Fin 5) : p ∈ pairs10 ↔ p.1 < p.2 := by
  fin_cases p <;> decide

private def edgeCount10 (adj : Fin 5 → Fin 5 → Bool) : ℕ :=
  (pairs10.filter fun p ↦ adj p.1 p.2).length

private def deg5 (adj : Fin 5 → Fin 5 → Bool) (v : Fin 5) : ℕ :=
  ((List.finRange 5).filter fun w ↦ adj v w).length

private def degTwoCount5 (adj : Fin 5 → Fin 5 → Bool) : ℕ :=
  ((List.finRange 5).filter fun v ↦ deg5 adj v == 2).length

private lemma edgeFinset_card_eq_edgeCount10 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (adj : Fin 5 → Fin 5 → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) :
    G.edgeFinset.card = edgeCount10 adj := by
  let pf : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 < p.2 ∧ adj p.1 p.2 = true
  have h1 : G.edgeFinset.card = pf.card := by
    refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun e he ↦ ?_)).symm
    · simp only [pf, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (hadj p.1 p.2).mpr hp.2
    · simp only [pf, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases Sym2.eq_iff.mp h with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · exact Prod.ext h11 h22
      · exfalso
        have hl₁ := hp₁.1
        have hl₂ := hp₂.1
        omega
    · induction e using Sym2.inductionOn with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · refine ⟨(u, v), ?_, rfl⟩
          simp only [pf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hlt, (hadj u v).mp he⟩
        · exact absurd rfl (G.ne_of_adj he)
        · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
          simp only [pf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hgt, (hadj v u).mp he.symm⟩
  have h2 : pf.card = edgeCount10 adj := by
    rw [edgeCount10, ← List.toFinset_card_of_nodup (pairs10_nodup.filter _)]
    congr 1
    ext p
    simp only [pf, List.mem_toFinset, List.mem_filter, mem_pairs10_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  exact h1.trans h2

private lemma degree_eq_deg5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (adj : Fin 5 → Fin 5 → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) (v : Fin 5) :
    G.degree v = deg5 adj v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, deg5,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, hadj, List.mem_toFinset, List.mem_filter,
    List.mem_finRange, true_and]

private lemma degTwo_card_eq_degTwoCount5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (adj : Fin 5 → Fin 5 → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) :
    (Finset.univ.filter fun v : Fin 5 ↦ G.degree v = 2).card = degTwoCount5 adj := by
  rw [degTwoCount5, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    List.mem_finRange, beq_iff_eq, degree_eq_deg5 G adj hadj v]

private def minFold (m : Fin 64) : ℕ :=
  (List.finRange 16).foldl (fun acc t ↦ min acc (edgeCount10 (switchedNegAdj m t))) 10

private lemma foldl_min_le {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a ↦ min acc (f a)) init ≤ init ∧
      ∀ a ∈ l, l.foldl (fun acc a ↦ min acc (f a)) init ≤ f a := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (min init (f x))
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _), h2⟩

private lemma le_foldl_min {α : Type*} (l : List α) (f : α → ℕ) (init k : ℕ)
    (hinit : k ≤ init) (hf : ∀ a ∈ l, k ≤ f a) :
    k ≤ l.foldl (fun acc a ↦ min acc (f a)) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons, forall_eq_or_imp] at hf
    exact ih (min init (f x)) (le_min hinit hf.1) hf.2

private lemma minFold_le_ten (m : Fin 64) : minFold m ≤ 10 :=
  (foldl_min_le (List.finRange 16) (fun t ↦ edgeCount10 (switchedNegAdj m t)) 10).1

private lemma edgeCount10_switchedNegAdj_le_ten (m : Fin 64) (t : Fin 16) :
    edgeCount10 (switchedNegAdj m t) ≤ 10 := by
  calc edgeCount10 (switchedNegAdj m t) ≤ pairs10.length := List.length_filter_le _ _
    _ = 10 := rfl

private lemma exists_minFold_eq (m : Fin 64) :
    ∃ t : Fin 16, edgeCount10 (switchedNegAdj m t) = minFold m := by
  have hmem : ∃ t ∈ List.finRange 16,
      edgeCount10 (switchedNegAdj m t) ≤ minFold m := by
    by_contra hnone
    push Not at hnone
    have hlt : minFold m + 1 ≤ minFold m :=
      le_foldl_min (List.finRange 16) (fun t ↦ edgeCount10 (switchedNegAdj m t)) 10
        (minFold m + 1) ?_ (fun t ht ↦ hnone t ht)
    · omega
    · have h0 := (foldl_min_le (List.finRange 16)
        (fun t ↦ edgeCount10 (switchedNegAdj m t)) 10).2 0 (List.mem_finRange 0)
      have h0le := edgeCount10_switchedNegAdj_le_ten m 0
      have h0gt := hnone 0 (List.mem_finRange 0)
      omega
  obtain ⟨t, _, ht⟩ := hmem
  have hle : minFold m ≤ edgeCount10 (switchedNegAdj m t) :=
    (foldl_min_le (List.finRange 16)
      (fun t ↦ edgeCount10 (switchedNegAdj m t)) 10).2 t (List.mem_finRange t)
  exact ⟨t, Nat.le_antisymm ht hle⟩

private lemma minNegEdges_mask (m : Fin 64) :
    minNegEdges (⟦maskToSignedK5 m⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) =
      minFold m := by
  rw [minNegEdges_def]
  apply le_antisymm
  · obtain ⟨t, ht⟩ := exists_minFold_eq m
    refine Nat.sInf_le ⟨(maskToSignedK5 m).switch (thetaFin16 t), ?_, ?_⟩
    · exact Quotient.sound (SignedOn.isSwitchingEquiv_symm ⟨thetaFin16 t, rfl⟩)
    · rw [← ht]
      exact (edgeFinset_card_eq_edgeCount10 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)).symm
  · refine le_csInf ?_ ?_
    · exact ⟨(maskToSignedK5 m).negGraph.edgeFinset.card, maskToSignedK5 m, rfl, rfl⟩
    · rintro n ⟨sg, hsg, rfl⟩
      obtain ⟨t, rfl⟩ := exists_thetaFin16_of_mk_eq hsg
      rw [edgeFinset_card_eq_edgeCount10 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)]
      exact (foldl_min_le (List.finRange 16)
        (fun t ↦ edgeCount10 (switchedNegAdj m t)) 10).2 t (List.mem_finRange t)

private def HasTwoEdgeDegTwo (c : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) : Prop :=
  ∃ sg : (⊤ : SimpleGraph (Fin 5)).SignedOn,
    ⟦sg⟧ = c ∧ sg.negGraph.edgeFinset.card = 2 ∧ ∃ v : Fin 5, sg.negGraph.degree v = 2

private def HasThreeEdgeThreeDegTwo (c : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) : Prop :=
  ∃ sg : (⊤ : SimpleGraph (Fin 5)).SignedOn,
    ⟦sg⟧ = c ∧ sg.negGraph.edgeFinset.card = 3 ∧
    (Finset.univ.filter fun v : Fin 5 ↦ sg.negGraph.degree v = 2).card = 3

private lemma hasTwoEdgeDegTwo_smul (φ : (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
    {c : (⊤ : SimpleGraph (Fin 5)).SwitchingClass} :
    HasTwoEdgeDegTwo (φ • c) ↔ HasTwoEdgeDegTwo c := by
  suffices h : ∀ (ψ : (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
      (c' : (⊤ : SimpleGraph (Fin 5)).SwitchingClass),
      HasTwoEdgeDegTwo c' → HasTwoEdgeDegTwo (ψ • c') from
    ⟨fun hc ↦ by simpa using h φ⁻¹ (φ • c) hc, h φ c⟩
  rintro ψ c' ⟨sg, rfl, hcard, v, hv⟩
  refine ⟨ψ • sg, smul_mk ψ sg, ?_, ψ v, ?_⟩
  · rw [← hcard]
    exact (SignedOn.negGraphSmulIso ψ sg).card_edgeFinset_eq
  · have hdeg := (SignedOn.negGraphSmulIso ψ sg).degree_eq (ψ v)
    rw [SignedOn.negGraphSmulIso_apply, ψ.symm_apply_apply, hv] at hdeg
    exact hdeg.symm

private lemma hasThreeEdgeThreeDegTwo_smul
    (φ : (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
    {c : (⊤ : SimpleGraph (Fin 5)).SwitchingClass} :
    HasThreeEdgeThreeDegTwo (φ • c) ↔ HasThreeEdgeThreeDegTwo c := by
  suffices h : ∀ (ψ : (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
      (c' : (⊤ : SimpleGraph (Fin 5)).SwitchingClass),
      HasThreeEdgeThreeDegTwo c' → HasThreeEdgeThreeDegTwo (ψ • c') from
    ⟨fun hc ↦ by simpa using h φ⁻¹ (φ • c) hc, h φ c⟩
  rintro ψ c' ⟨sg, rfl, hcard, hcnt⟩
  refine ⟨ψ • sg, smul_mk ψ sg, ?_, ?_⟩
  · rw [← hcard]
    exact (SignedOn.negGraphSmulIso ψ sg).card_edgeFinset_eq
  · rw [← hcnt]
    refine Finset.card_bij (fun w _ ↦ ψ.symm w) (fun w hw ↦ ?_)
      (fun w₁ _ w₂ _ h ↦ ψ.symm.injective h) (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hdeg := (SignedOn.negGraphSmulIso ψ sg).degree_eq w
      rw [SignedOn.negGraphSmulIso_apply, hw] at hdeg
      exact hdeg
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨ψ w, ?_, ψ.symm_apply_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdeg := (SignedOn.negGraphSmulIso ψ sg).degree_eq (ψ w)
      rw [SignedOn.negGraphSmulIso_apply, ψ.symm_apply_apply, hw] at hdeg
      exact hdeg.symm

private def has2Deg2Bool (m : Fin 64) : Bool :=
  (List.finRange 16).any fun t ↦
    (edgeCount10 (switchedNegAdj m t) == 2) && (0 < degTwoCount5 (switchedNegAdj m t))

private def has3Deg2Bool (m : Fin 64) : Bool :=
  (List.finRange 16).any fun t ↦
    (edgeCount10 (switchedNegAdj m t) == 3) && (degTwoCount5 (switchedNegAdj m t) == 3)

private lemma hasTwoEdgeDegTwo_mask (m : Fin 64) :
    HasTwoEdgeDegTwo (⟦maskToSignedK5 m⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) ↔
      has2Deg2Bool m = true := by
  rw [has2Deg2Bool, List.any_eq_true]
  constructor
  · rintro ⟨sg, hsg, hcard, v, hv⟩
    obtain ⟨t, rfl⟩ := exists_thetaFin16_of_mk_eq hsg
    refine ⟨t, List.mem_finRange t, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rwa [← edgeFinset_card_eq_edgeCount10 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)]
    · rw [← degTwo_card_eq_degTwoCount5 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)]
      exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩
  · rintro ⟨t, _, ht⟩
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    refine ⟨(maskToSignedK5 m).switch (thetaFin16 t),
      Quotient.sound (SignedOn.isSwitchingEquiv_symm ⟨thetaFin16 t, rfl⟩), ?_, ?_⟩
    · rw [edgeFinset_card_eq_edgeCount10 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)]
      exact ht.1
    · rw [← degTwo_card_eq_degTwoCount5 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)] at ht
      obtain ⟨v, hv⟩ := Finset.card_pos.mp ht.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨v, hv⟩

private lemma hasThreeEdgeThreeDegTwo_mask (m : Fin 64) :
    HasThreeEdgeThreeDegTwo (⟦maskToSignedK5 m⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) ↔
      has3Deg2Bool m = true := by
  rw [has3Deg2Bool, List.any_eq_true]
  constructor
  · rintro ⟨sg, hsg, hcard, hcnt⟩
    obtain ⟨t, rfl⟩ := exists_thetaFin16_of_mk_eq hsg
    refine ⟨t, List.mem_finRange t, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    rw [edgeFinset_card_eq_edgeCount10 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)] at hcard
    rw [degTwo_card_eq_degTwoCount5 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)] at hcnt
    exact ⟨hcard, hcnt⟩
  · rintro ⟨t, _, ht⟩
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ht
    refine ⟨(maskToSignedK5 m).switch (thetaFin16 t),
      Quotient.sound (SignedOn.isSwitchingEquiv_symm ⟨thetaFin16 t, rfl⟩), ?_, ?_⟩
    · rw [edgeFinset_card_eq_edgeCount10 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)]
      exact ht.1
    · rw [degTwo_card_eq_degTwoCount5 _ (switchedNegAdj m t) (switchedNegAdj_iff m t)]
      exact ht.2

private def orbitIdx (m : Fin 64) : Fin 7 :=
  match minFold m with
  | 0 => 0
  | 1 => 1
  | 2 => if has2Deg2Bool m then 2 else 4
  | 3 => if has3Deg2Bool m then 5 else 3
  | _ => 6

private noncomputable def classInvariant (c : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) :
    Fin 7 := by
  classical
  exact match minNegEdges c with
    | 0 => 0
    | 1 => 1
    | 2 => if HasTwoEdgeDegTwo c then 2 else 4
    | 3 => if HasThreeEdgeThreeDegTwo c then 5 else 3
    | _ => 6

private lemma classInvariant_smul (φ : (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
    (c : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) :
    classInvariant (φ • c) = classInvariant c := by
  classical
  dsimp [classInvariant]
  rw [minNegEdges_smul, hasTwoEdgeDegTwo_smul, hasThreeEdgeThreeDegTwo_smul]

private lemma classInvariant_mask (m : Fin 64) :
    classInvariant (⟦maskToSignedK5 m⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) =
      orbitIdx m := by
  classical
  dsimp [classInvariant, orbitIdx]
  rw [minNegEdges_mask]
  split
  · rfl
  · rfl
  · simp [hasTwoEdgeDegTwo_mask]
  · simp [hasThreeEdgeThreeDegTwo_mask]
  · rfl

private def actBit (π : Equiv.Perm (Fin 5)) (m : Fin 64) (u v : Fin 5) : Bool :=
  xor (maskEdgeBool m (π.symm u) (π.symm v))
    (xor (maskEdgeBool m (π.symm 0) (π.symm u)) (maskEdgeBool m (π.symm 0) (π.symm v)))

private def actMask (π : Equiv.Perm (Fin 5)) (m : Fin 64) : Fin 64 :=
  ⟨(if actBit π m 1 2 then 1 else 0) + (if actBit π m 1 3 then 2 else 0) +
    (if actBit π m 1 4 then 4 else 0) + (if actBit π m 2 3 then 8 else 0) +
    (if actBit π m 2 4 then 16 else 0) + (if actBit π m 3 4 then 32 else 0), by
    have h0 : (if actBit π m 1 2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : (if actBit π m 1 3 then 2 else 0) ≤ 2 := by split_ifs <;> omega
    have h2 : (if actBit π m 1 4 then 4 else 0) ≤ 4 := by split_ifs <;> omega
    have h3 : (if actBit π m 2 3 then 8 else 0) ≤ 8 := by split_ifs <;> omega
    have h4 : (if actBit π m 2 4 then 16 else 0) ≤ 16 := by split_ifs <;> omega
    have h5 : (if actBit π m 3 4 then 32 else 0) ≤ 32 := by split_ifs <;> omega
    omega⟩

private lemma starNormalize_sign_nonZero (sg : (⊤ : SimpleGraph (Fin 5)).SignedOn)
    {u v : Fin 5} (hu : u ≠ 0) (hv : v ≠ 0) (huv : (⊤ : SimpleGraph (Fin 5)).Adj u v) :
    (starNormalize sg).sign ⟨s(u, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ =
      sg.sign ⟨s(0, u), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr hu.symm⟩ *
        sg.sign ⟨s(u, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ *
        sg.sign ⟨s(0, v), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr hv.symm⟩ := by
  rw [starNormalize, SignedOn.switch_sign_mk _ _ huv]
  simp [starNormalizeθ, hu, hv]

private lemma units_mul3_eq_neg_one_iff (b1 b2 b3 : Bool) :
    (if b1 then (-1 : ℤˣ) else 1) * (if b2 then -1 else 1) * (if b3 then -1 else 1) = -1 ↔
      xor b2 (xor b1 b3) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma signedK5ToMask_smul (π : Equiv.Perm (Fin 5)) (m : Fin 64) :
    signedK5ToMask (SimpleGraph.Iso.completeGraph π • maskToSignedK5 m) = actMask π m := by
  let φ := SimpleGraph.Iso.completeGraph π
  let sg := φ • maskToSignedK5 m
  have hbit : ∀ (u v : Fin 5) (hu : u ≠ 0) (hv : v ≠ 0)
      (huv : (⊤ : SimpleGraph (Fin 5)).Adj u v),
      ((starNormalize sg).sign ⟨s(u, v),
        (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr huv⟩ = -1) ↔ actBit π m u v = true := by
    intro u v hu hv huv
    rw [starNormalize_sign_nonZero sg hu hv huv]
    have h0u := SignedOn.smul_sign_mk φ (maskToSignedK5 m) hu.symm
    have huv' := SignedOn.smul_sign_mk φ (maskToSignedK5 m) huv
    have h0v := SignedOn.smul_sign_mk φ (maskToSignedK5 m) hv.symm
    change sg.sign ⟨s(0, u), _⟩ = _ at h0u
    change sg.sign ⟨s(u, v), _⟩ = _ at huv'
    change sg.sign ⟨s(0, v), _⟩ = _ at h0v
    rw [h0u, huv', h0v, maskToSignedK5_sign_mk _ (φ.symm.map_adj_iff.mpr hu.symm),
      maskToSignedK5_sign_mk _ (φ.symm.map_adj_iff.mpr huv),
      maskToSignedK5_sign_mk _ (φ.symm.map_adj_iff.mpr hv.symm)]
    simp only [actBit]
    have hφs : ∀ w : Fin 5, φ.symm w = π.symm w := fun _ ↦ rfl
    rw [hφs 0, hφs u, hφs v]
    exact units_mul3_eq_neg_one_iff _ _ _
  apply Fin.ext
  dsimp [signedK5ToMask, actMask]
  have h12 := hbit 1 2 (by decide) (by decide) (by decide)
  have h13 := hbit 1 3 (by decide) (by decide) (by decide)
  have h14 := hbit 1 4 (by decide) (by decide) (by decide)
  have h23 := hbit 2 3 (by decide) (by decide) (by decide)
  have h24 := hbit 2 4 (by decide) (by decide) (by decide)
  have h34 := hbit 3 4 (by decide) (by decide) (by decide)
  simp only [sg, φ, h12, h13, h14, h23, h24, h34]

private def send2 (a b x y : Fin 5) : Equiv.Perm (Fin 5) :=
  let s1 := Equiv.swap a x
  Equiv.swap (s1 b) y * s1

private def send3 (a b c x y z : Fin 5) : Equiv.Perm (Fin 5) :=
  let p := send2 a b x y
  Equiv.swap (p c) z * p

private def send4 (a b c d x y z w : Fin 5) : Equiv.Perm (Fin 5) :=
  let p := send3 a b c x y z
  Equiv.swap (p d) w * p

private def edgeList (adj : Fin 5 → Fin 5 → Bool) : List (Fin 5 × Fin 5) :=
  pairs10.filter fun p ↦ adj p.1 p.2

private def nbrs5 (adj : Fin 5 → Fin 5 → Bool) (v : Fin 5) : List (Fin 5) :=
  (List.finRange 5).filter fun w ↦ adj v w

private def findDeg2 (adj : Fin 5 → Fin 5 → Bool) : Fin 5 :=
  ((List.finRange 5).find? fun v ↦ deg5 adj v == 2).getD 0

private def witnessPerm (m : Fin 64) : Equiv.Perm (Fin 5) :=
  let mu := minFold m
  match mu with
  | 0 => 1
  | 1 =>
    let t := ((List.finRange 16).find? fun t ↦ edgeCount10 (switchedNegAdj m t) == 1).getD 0
    match edgeList (switchedNegAdj m t) with
    | (a, b) :: _ => send2 a b 0 1
    | _ => 1
  | 2 =>
    if has2Deg2Bool m then
      let t := ((List.finRange 16).find? fun t ↦
        (edgeCount10 (switchedNegAdj m t) == 2) && (0 < degTwoCount5 (switchedNegAdj m t))).getD 0
      let adj := switchedNegAdj m t
      let v := findDeg2 adj
      match nbrs5 adj v with
      | a :: b :: _ => send3 v a b 0 1 4
      | _ => 1
    else
      let t := ((List.finRange 16).find? fun t ↦ edgeCount10 (switchedNegAdj m t) == 2).getD 0
      match edgeList (switchedNegAdj m t) with
      | (a, b) :: (c, d) :: _ => send4 a b c d 0 1 3 4
      | _ => 1
  | 3 =>
    if has3Deg2Bool m then
      let t := ((List.finRange 16).find? fun t ↦
        (edgeCount10 (switchedNegAdj m t) == 3) && (degTwoCount5 (switchedNegAdj m t) == 3)).getD 0
      let adj := switchedNegAdj m t
      let v := findDeg2 adj
      match nbrs5 adj v with
      | a :: b :: _ => send3 v a b 0 1 4
      | _ => 1
    else
      let t := ((List.finRange 16).find? fun t ↦ edgeCount10 (switchedNegAdj m t) == 3).getD 0
      let adj := switchedNegAdj m t
      let v := findDeg2 adj
      let nv := nbrs5 adj v
      let w := (nv.find? fun x ↦ deg5 adj x == 2).getD 0
      let a := (nv.find? fun x ↦ x != w).getD 0
      let b := ((nbrs5 adj w).find? fun x ↦ x != v).getD 0
      send4 v a w b 0 1 4 3
  | _ => 1

private lemma actMask_witnessPerm_eq (m : Fin 64) :
    actMask (witnessPerm m) m = figMask (orbitIdx m) := by
  fin_cases m <;> decide

private lemma minNegEdges_figMask_vec :
    (fun i : Fin 7 ↦ minFold (figMask i)) = ![0, 1, 2, 3, 2, 3, 4] := by
  decide

private lemma orbitIdx_figMask (i : Fin 7) : orbitIdx (figMask i) = i := by
  fin_cases i <;> decide

/-- Exact minimum negative-edge invariant `μ[K_5, σ_i]` for the seven Figure 2 signed graphs:
`[0, 1, 2, 3, 2, 3, 4]`. -/
theorem minNegEdges_fig2K5 (i : Fin 7) :
    minNegEdges (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) =
      ![0, 1, 2, 3, 2, 3, 4] i := by
  have hmk : (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) =
      ⟦maskToSignedK5 (figMask i)⟧ := by
    rw [← signedK5ToMask_fig2K5 i]
    exact (switchingClassK5Equiv.left_inv ⟦fig2K5 i⟧).symm
  rw [hmk, minNegEdges_mask]
  exact congrFun minNegEdges_figMask_vec i

/-- Pairwise orbit distinctness of the seven Figure 2 signed `K_5` graphs under `Aut(K_5)`. -/
theorem fig2K5_orbit_ne {i j : Fin 7} (hij : i ≠ j) :
    MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
      (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) ≠
    MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
      (⟦fig2K5 j⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) := by
  intro heq
  have hmem : (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) ∈
      MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
        (⟦fig2K5 j⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) := by
    rw [← heq]
    exact MulAction.mem_orbit_self _
  rcases MulAction.mem_orbit_iff.mp hmem with ⟨φ, hφ⟩
  have hinv := congrArg classInvariant hφ
  rw [classInvariant_smul] at hinv
  have hci : ∀ k : Fin 7,
      classInvariant (⟦fig2K5 k⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) = k := fun k ↦ by
    have hmk : (⟦fig2K5 k⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) =
        ⟦maskToSignedK5 (figMask k)⟧ := by
      rw [← signedK5ToMask_fig2K5 k]
      exact (switchingClassK5Equiv.left_inv ⟦fig2K5 k⟧).symm
    rw [hmk, classInvariant_mask, orbitIdx_figMask]
  rw [hci j, hci i] at hinv
  exact hij hinv.symm

private lemma mem_orbit_fig2K5_iff (i : Fin 7)
    (c : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) :
    c ∈ MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
        (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) ↔
      orbitIdx (switchingClassK5Equiv c) = i := by
  have hci : classInvariant (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) = i := by
    have hmk : (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) =
        ⟦maskToSignedK5 (figMask i)⟧ := by
      rw [← signedK5ToMask_fig2K5 i]
      exact (switchingClassK5Equiv.left_inv ⟦fig2K5 i⟧).symm
    rw [hmk, classInvariant_mask, orbitIdx_figMask]
  constructor
  · intro hc
    rcases MulAction.mem_orbit_iff.mp hc with ⟨φ, rfl⟩
    have hc1 := classInvariant_smul φ (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)
    rw [hci] at hc1
    have hc2 := classInvariant_mask (switchingClassK5Equiv
      (φ • (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)))
    rw [← switchingClassK5Equiv_symm_apply, Equiv.symm_apply_apply, hc1] at hc2
    exact hc2.symm
  · intro hc
    let m := switchingClassK5Equiv c
    have hc_eq : c = ⟦maskToSignedK5 m⟧ := (switchingClassK5Equiv.left_inv c).symm
    let φ := SimpleGraph.Iso.completeGraph (witnessPerm m)
    have hact : φ • c = ⟦fig2K5 i⟧ := by
      apply switchingClassK5Equiv.injective
      rw [hc_eq, smul_mk, switchingClassK5Equiv_mk, signedK5ToMask_smul,
        actMask_witnessPerm_eq, hc, switchingClassK5Equiv_mk, signedK5ToMask_fig2K5]
    exact MulAction.mem_orbit_iff.mpr ⟨φ⁻¹, by rw [← hact, inv_smul_smul]⟩

private lemma orbitIdx_filter_card :
    (fun i : Fin 7 ↦ (Finset.univ.filter fun m : Fin 64 ↦ orbitIdx m = i).card) =
      ![1, 10, 15, 12, 15, 10, 1] := by
  decide

/-- Exact `Aut(K_5)`-orbit sizes `[1, 10, 15, 12, 15, 10, 1]` of the seven Figure 2 signed
graphs on `K_5`. -/
theorem card_orbit_fig2K5 (i : Fin 7) :
    Nat.card (MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
      (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass)) =
    ![1, 10, 15, 12, 15, 10, 1] i := by
  let e : MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
      (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) ≃
      {m : Fin 64 // orbitIdx m = i} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨switchingClassK5Equiv c, (mem_orbit_fig2K5_iff i c).mp hc⟩
      invFun := fun ⟨m, hm⟩ ↦ ⟨switchingClassK5Equiv.symm m,
        (mem_orbit_fig2K5_iff i _).mpr (by rw [Equiv.apply_symm_apply]; exact hm)⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (switchingClassK5Equiv.left_inv c)
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (switchingClassK5Equiv.right_inv m) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrFun orbitIdx_filter_card i

/-- **Theorem 4.1**: there are exactly `7` switching isomorphism classes of
signed graphs on `K_5`. -/
theorem switchingIsoCount_k5 :
    switchingIsoCount (⊤ : SimpleGraph (Fin 5)) = 7 := by
  rw [switchingIsoCount_eq_card_orbitQuotient]
  let f : Fin 7 → Quotient (MulAction.orbitRel
      ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
      (⊤ : SimpleGraph (Fin 5)).SwitchingClass) :=
    fun i ↦ Quotient.mk _ ⟦fig2K5 i⟧
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun q ↦ ?_⟩
    · by_contra hne
      have horb : MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
          (⟦fig2K5 i⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) =
          MulAction.orbit ((⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 5)))
          (⟦fig2K5 j⟧ : (⊤ : SimpleGraph (Fin 5)).SwitchingClass) := by
        rcases MulAction.mem_orbit_iff.mp (Quotient.exact hij) with ⟨φ, hφ⟩
        ext c'
        rw [MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
        constructor
        · rintro ⟨ψ, rfl⟩
          exact ⟨ψ * φ, by rw [mul_smul, hφ]⟩
        · rintro ⟨ψ, rfl⟩
          exact ⟨ψ * φ⁻¹, by rw [mul_smul, ← hφ, inv_smul_smul]⟩
      exact fig2K5_orbit_ne hne horb
    · induction q using Quotient.inductionOn with | h c =>
      let i := orbitIdx (switchingClassK5Equiv c)
      refine ⟨i, Quotient.sound ?_⟩
      exact (MulAction.orbitRel _ _).symm
        (MulAction.orbitRel_apply.mpr ((mem_orbit_fig2K5_iff i c).mpr rfl))
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_fin]

end K5Classification

end Papers.arxiv_1909_06819
