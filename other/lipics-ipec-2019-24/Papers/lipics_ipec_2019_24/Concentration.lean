module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_24.Defs
public import Papers.lipics_ipec_2019_24.RandomGraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.1: Concentration of Extension Counts in $\mathbf{X}_{\Delta, n}$

This module formalizes Section 6.1 of Rosenthal (IPEC 2019) completely unconditionally under
standard Lean axioms:

1. **Algebraic properties of `Δ`, `Δ_U^*(A)`, and `Γ_U(A)`**:
   - **Lemma 6.4** (`ThresholdWeighting.delta_add_delta` in `Defs.lean`): modularity
     `Δ(A) + Δ(B) = Δ(A ⊓ B) + Δ(A ⊔ B)`.
   - **Definitions 6.2 & 6.5**: `deltaStar Δ U A := min_{A ≤ H ≤ U} Δ(H)`,
     `gamma Δ U A := ⨅ {H ∈ [A, U] | Δ(H) = Δ_U^*(A)}`, and `IsBase Δ U A ↔ Δ(A) = Δ_U^*(A)`.
   - **Lemma 6.6** (`delta_gamma`, `le_gamma`, `gamma_le`): `Δ(Γ_U(A)) = Δ_U^*(A)` and
     `A ≤ Γ_U(A) ≤ U`.
   - **Lemma 6.7** (`isBase_gamma_of_le`): if `A ≤ Γ_U(A) ≤ U' ≤ U`, then `Γ_U(A)` is a `U'`-base.
   - **Lemma 6.8** (`gamma_mono`): if `A ≤ B ≤ U`, then `Γ_U(A) ≤ Γ_U(B)`.
2. **Unified `r`-th Moment Extension Concentration (`expected_extensions_pow_le`,
   `prob_extensions_ge_le`)**:
   for ANY `A ≤ U`, ANY `𝒜 : SubAssignment Δ n A`, and ANY `r ≥ 1`,
   `𝔼_{X ~ X_{Δ,n}}[|extensions X hAU 𝒜|^r] ≤ (|[A, U]| · r^{|V(U)|} · n^{Δ(U) - Δ_U^*(A)})^r`,
   yielding `Pr(|extensions X hAU 𝒜| ≥ 2 · |[A, U]| · r^{|V(U)|} · n^{Δ(U) - Δ_U^*(A)}) ≤ 2^{-r}`.
   With `r = ⌈(log n)^2⌉ + 1`, this yields `n^{-ω(1)}` failure probability with an explicit
   polylogarithmic factor `O_G((log n)^{2 |V(U)|})` simultaneously for BOTH:
   - **Lemma 6.9** (`lemma_6_9`): if `Γ_U(A) = U`, `|extensions X hAU 𝒜| ≤ Õ(1)` w.h.p.
   - **Lemma 6.10** (`lemma_6_10`): if `A` is a `U`-base,
     `|extensions X hAU 𝒜| ≤ Õ(n^{Δ(U) - Δ(A)})` w.h.p.
3. **Definition 6.2 (`IsGoodGraph`) and Theorem 6.3 (`theorem_6_3`)**:
   a host graph `X` is `K`-good if for all `A ≤ U ≤ G`, `𝒜 ∈ Sub_n(A)`, and `v ∈ V(U) \ V(A)`,
   at most `K · n^{Δ_U^*(A ∪ {v}) - Δ_U^*(A)}` values `i ∈ [partSize Δ n v]` extend `𝒜 ∪ {v ↦ i}`
   to `U`. With `K(n) = goodBound G n = Õ(1)`, `X_{Δ,n}` is `K(n)`-good with probability
   `1 - n^{-ω(1)}` (failure probability `≤ n^{-s}` for every `s : ℕ` and all large `n`).
-/

open SimpleGraph
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

variable {V : Type*} [Fintype V]

/-! ### Part 1: Definitions 6.2 & 6.5 and Algebraic Lemmas 6.6–6.8 -/

section DeltaStarAndGamma

private lemma finite_subgraph {W : Type*} [Finite W] {G : SimpleGraph W} : Finite G.Subgraph :=
  Finite.of_injective (fun H : G.Subgraph => (H.verts, H.Adj))
    (fun _ _ h => SimpleGraph.Subgraph.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

/-- The finite set of all subgraphs of `G`. -/
noncomputable def allSubgraphs (G : SimpleGraph V) : Finset G.Subgraph :=
  let _ : Finite G.Subgraph := finite_subgraph
  (Set.toFinite (Set.univ : Set G.Subgraph)).toFinset

lemma mem_allSubgraphs {G : SimpleGraph V} (H : G.Subgraph) : H ∈ allSubgraphs G := by
  unfold allSubgraphs
  simp

/-- Finite set of all subgraphs `H : G.Subgraph` in the interval `[A, U]` (`A ≤ H ≤ U`). -/
noncomputable def subgraphInterval {G : SimpleGraph V} (A U : G.Subgraph) :
    Finset G.Subgraph :=
  @Finset.filter G.Subgraph (fun H => A ≤ H ∧ H ≤ U) (Classical.decPred _) (allSubgraphs G)

lemma mem_subgraphInterval {G : SimpleGraph V} {A U H : G.Subgraph} :
    H ∈ subgraphInterval A U ↔ A ≤ H ∧ H ≤ U := by
  classical
  unfold subgraphInterval
  simp [mem_allSubgraphs]

lemma subgraphInterval_nonempty {G : SimpleGraph V} {A U : G.Subgraph} (hAU : A ≤ U) :
    (subgraphInterval A U).Nonempty :=
  ⟨A, mem_subgraphInterval.mpr ⟨le_rfl, hAU⟩⟩

/-- **Definition 6.2**: `Δ_U^*(A) = min_{A ≤ H ≤ U} Δ(H)` (defined as `0` when `¬ A ≤ U`). -/
noncomputable def deltaStar {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (U A : G.Subgraph) : ℝ :=
  @dite ℝ ((subgraphInterval A U).Nonempty) (Classical.propDecidable _)
    (fun h => ((subgraphInterval A U).image Δ.delta).min' (h.image _))
    (fun _ => 0)

lemma deltaStar_le {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A H : G.Subgraph} (hAH : A ≤ H) (hHU : H ≤ U) :
    deltaStar Δ U A ≤ Δ.delta H := by
  classical
  have hne : (subgraphInterval A U).Nonempty := subgraphInterval_nonempty (hAH.trans hHU)
  unfold deltaStar
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_subgraphInterval.mpr ⟨hAH, hHU⟩))

lemma exists_mem_delta_eq_deltaStar {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A : G.Subgraph} (hAU : A ≤ U) :
    ∃ H : G.Subgraph, A ≤ H ∧ H ≤ U ∧ Δ.delta H = deltaStar Δ U A := by
  classical
  have hne : (subgraphInterval A U).Nonempty := subgraphInterval_nonempty hAU
  unfold deltaStar
  simp only [hne, ↓reduceDIte]
  have hmem := Finset.min'_mem ((subgraphInterval A U).image Δ.delta) (hne.image _)
  obtain ⟨H, hH, hHeq⟩ := Finset.mem_image.mp hmem
  rw [mem_subgraphInterval] at hH
  exact ⟨H, hH.1, hH.2, hHeq⟩

lemma le_deltaStar {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A : G.Subgraph} (hAU : A ≤ U) {c : ℝ}
    (hc : ∀ H : G.Subgraph, A ≤ H → H ≤ U → c ≤ Δ.delta H) :
    c ≤ deltaStar Δ U A := by
  obtain ⟨H, hAH, hHU, hEq⟩ := exists_mem_delta_eq_deltaStar Δ hAU
  rw [← hEq]
  exact hc H hAH hHU

lemma deltaStar_mono {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A B : G.Subgraph} (hAB : A ≤ B) (hBU : B ≤ U) :
    deltaStar Δ U A ≤ deltaStar Δ U B := by
  obtain ⟨H, hBH, hHU, hEq⟩ := exists_mem_delta_eq_deltaStar Δ hBU
  rw [← hEq]
  exact deltaStar_le Δ (hAB.trans hBH) hHU

lemma deltaStar_self {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (U : G.Subgraph) :
    deltaStar Δ U U = Δ.delta U :=
  le_antisymm (deltaStar_le Δ le_rfl le_rfl)
    (le_deltaStar Δ le_rfl fun H hUH hHU => by rw [le_antisymm hHU hUH])

lemma deltaStar_bot {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (U : G.Subgraph) :
    deltaStar Δ U ⊥ = 0 :=
  le_antisymm ((deltaStar_le Δ le_rfl bot_le).trans_eq Δ.delta_bot)
    (le_deltaStar Δ bot_le fun H _ _ => Δ.delta_nonneg' H)

/-- The minimizer family `{H ∈ [A, U] | Δ(H) = Δ_U^*(A)}`. -/
noncomputable def deltaStarMinimizers {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (U A : G.Subgraph) : Finset G.Subgraph :=
  @Finset.filter G.Subgraph (fun H => Δ.delta H = deltaStar Δ U A) (Classical.decPred _)
    (subgraphInterval A U)

lemma mem_deltaStarMinimizers {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A H : G.Subgraph} :
    H ∈ deltaStarMinimizers Δ U A ↔ A ≤ H ∧ H ≤ U ∧ Δ.delta H = deltaStar Δ U A := by
  classical
  unfold deltaStarMinimizers
  simp [mem_subgraphInterval, and_assoc]

lemma deltaStarMinimizers_nonempty {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A : G.Subgraph} (hAU : A ≤ U) :
    (deltaStarMinimizers Δ U A).Nonempty := by
  obtain ⟨H, h1, h2, h3⟩ := exists_mem_delta_eq_deltaStar Δ hAU
  exact ⟨H, (mem_deltaStarMinimizers Δ).mpr ⟨h1, h2, h3⟩⟩

/-- **Definition 6.5**: `Γ_U(A) = ⋂ {H ∈ [A, U] | Δ(H) = Δ_U^*(A)}`. -/
noncomputable def gamma {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (U A : G.Subgraph) : G.Subgraph :=
  (deltaStarMinimizers Δ U A).inf id

/-- **Definition 6.5**: `A` is a `U`-base if `A ≤ U` and `Δ(A) = Δ_U^*(A)`. -/
@[expose] def IsBase {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (U A : G.Subgraph) : Prop :=
  A ≤ U ∧ Δ.delta A = deltaStar Δ U A

lemma le_gamma {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A : G.Subgraph} :
    A ≤ gamma Δ U A := by
  unfold gamma
  exact Finset.le_inf fun H hH => ((mem_deltaStarMinimizers Δ).mp hH).1

lemma gamma_le {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A : G.Subgraph} (hAU : A ≤ U) :
    gamma Δ U A ≤ U := by
  obtain ⟨H, hH⟩ := deltaStarMinimizers_nonempty Δ hAU
  exact (Finset.inf_le (f := id) hH).trans ((mem_deltaStarMinimizers Δ).mp hH).2.1

lemma gamma_le_of_mem_minimizers {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A H : G.Subgraph}
    (hAH : A ≤ H) (hHU : H ≤ U) (hΔ : Δ.delta H = deltaStar Δ U A) :
    gamma Δ U A ≤ H :=
  Finset.inf_le (f := id) ((mem_deltaStarMinimizers Δ).mpr ⟨hAH, hHU, hΔ⟩)

/-- **Lemma 6.6 (closure under intersection + attainment)**:
if `A ≤ U`, then `Δ(Γ_U(A)) = Δ_U^*(A)` and `A ≤ Γ_U(A) ≤ U`. -/
theorem delta_gamma {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A : G.Subgraph} (hAU : A ≤ U) :
    Δ.delta (gamma Δ U A) = deltaStar Δ U A := by
  classical
  have hclosed : ∀ B C : G.Subgraph,
      B ∈ deltaStarMinimizers Δ U A → C ∈ deltaStarMinimizers Δ U A →
      B ⊓ C ∈ deltaStarMinimizers Δ U A := by
    intro B C hB hC
    obtain ⟨hAB, hBU, hΔB⟩ := (mem_deltaStarMinimizers Δ).mp hB
    obtain ⟨hAC, hCU, hΔC⟩ := (mem_deltaStarMinimizers Δ).mp hC
    have hinf_ge : A ≤ B ⊓ C := le_inf hAB hAC
    have hinf_le : B ⊓ C ≤ U := inf_le_left.trans hBU
    have hsup_ge : A ≤ B ⊔ C := hAB.trans le_sup_left
    have hsup_le : B ⊔ C ≤ U := sup_le hBU hCU
    have hmod := Δ.delta_add_delta B C
    have hle1 : deltaStar Δ U A ≤ Δ.delta (B ⊓ C) := deltaStar_le Δ hinf_ge hinf_le
    have hle2 : deltaStar Δ U A ≤ Δ.delta (B ⊔ C) := deltaStar_le Δ hsup_ge hsup_le
    exact (mem_deltaStarMinimizers Δ).mpr ⟨hinf_ge, hinf_le, by linarith⟩
  have hmem_inf : ∀ S : Finset G.Subgraph, S.Nonempty →
      (∀ H ∈ S, H ∈ deltaStarMinimizers Δ U A) →
      S.inf id ∈ deltaStarMinimizers Δ U A := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hne; simp at hne
    | @insert H S' _ ih =>
      intro _ hsub
      rcases S'.eq_empty_or_nonempty with rfl | hS'ne
      · simpa using hsub H (Finset.mem_insert_self H ∅)
      · rw [Finset.inf_insert]
        exact hclosed H (S'.inf id) (hsub H (Finset.mem_insert_self H S'))
          (ih hS'ne fun K hK => hsub K (Finset.mem_insert_of_mem hK))
  have hgam := hmem_inf (deltaStarMinimizers Δ U A) (deltaStarMinimizers_nonempty Δ hAU)
    (fun _ h => h)
  exact ((mem_deltaStarMinimizers Δ).mp hgam).2.2

/-- **Lemma 6.7**: if `A ≤ Γ_U(A) ≤ U' ≤ U`, then `Γ_U(A)` is a `U'`-base. -/
theorem isBase_gamma_of_le {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U U' A : G.Subgraph}
    (hAU : A ≤ U) (hGU' : gamma Δ U A ≤ U') (hU'U : U' ≤ U) :
    IsBase Δ U' (gamma Δ U A) := by
  refine ⟨hGU', le_antisymm ?_ (deltaStar_le Δ le_rfl hGU')⟩
  rw [delta_gamma Δ hAU]
  exact le_deltaStar Δ hGU' fun H hGH hHU' =>
    deltaStar_le Δ ((le_gamma Δ).trans hGH) (hHU'.trans hU'U)

/-- **Lemma 6.8**: if `A ≤ B ≤ U`, then `Γ_U(A) ≤ Γ_U(B)`. -/
theorem gamma_mono {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A B : G.Subgraph} (hAB : A ≤ B) (hBU : B ≤ U) :
    gamma Δ U A ≤ gamma Δ U B := by
  have hAU : A ≤ U := hAB.trans hBU
  let GA := gamma Δ U A
  let GB := gamma Δ U B
  have hA_inf : A ≤ GA ⊓ GB := le_inf (le_gamma Δ) (hAB.trans (le_gamma Δ))
  have hinf_U : GA ⊓ GB ≤ U := inf_le_left.trans (gamma_le Δ hAU)
  have hB_sup : B ≤ GA ⊔ GB := (le_gamma Δ).trans le_sup_right
  have hsup_U : GA ⊔ GB ≤ U := sup_le (gamma_le Δ hAU) (gamma_le Δ hBU)
  have hmod := Δ.delta_add_delta GA GB
  have hΔGA : Δ.delta GA = deltaStar Δ U A := delta_gamma Δ hAU
  have hΔGB : Δ.delta GB = deltaStar Δ U B := delta_gamma Δ hBU
  have hle_inf : deltaStar Δ U A ≤ Δ.delta (GA ⊓ GB) := deltaStar_le Δ hA_inf hinf_U
  have hle_sup : deltaStar Δ U B ≤ Δ.delta (GA ⊔ GB) := deltaStar_le Δ hB_sup hsup_U
  have hEq_inf : Δ.delta (GA ⊓ GB) = deltaStar Δ U A := by linarith
  have hGA_le_inf : GA ≤ GA ⊓ GB := gamma_le_of_mem_minimizers Δ hA_inf hinf_U hEq_inf
  exact hGA_le_inf.trans inf_le_right

/-- Characterization of `Γ_U(A) = U` (Lemma 6.9 hypothesis): `Γ_U(A) = U` iff
`Δ(H) > Δ(U)` for all `A ≤ H < U`. -/
lemma gamma_eq_self_iff {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A : G.Subgraph} (hAU : A ≤ U) :
    gamma Δ U A = U ↔ ∀ H : G.Subgraph, A ≤ H → H < U → Δ.delta U < Δ.delta H := by
  constructor
  · intro hEq H hAH hHU
    have hle : Δ.delta U ≤ Δ.delta H := by
      rw [← hEq, delta_gamma Δ hAU]
      exact deltaStar_le Δ hAH hHU.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hmin : Δ.delta H = deltaStar Δ U A := by
        rw [← heq, ← delta_gamma Δ hAU, hEq]
      have hU_le_H : U ≤ H := hEq ▸ gamma_le_of_mem_minimizers Δ hAH hHU.le hmin
      exact not_lt_of_ge hU_le_H hHU
  · intro hstrict
    refine le_antisymm (gamma_le Δ hAU) ?_
    by_contra hnot
    have hlt : gamma Δ U A < U := lt_of_le_of_ne (gamma_le Δ hAU) (fun h => hnot h.ge)
    have h1 := hstrict (gamma Δ U A) (le_gamma Δ) hlt
    have h2 : Δ.delta (gamma Δ U A) ≤ Δ.delta U := by
      rw [delta_gamma Δ hAU]
      exact deltaStar_le Δ hAU le_rfl
    linarith

/-- Self-stability of `Γ`: `Γ_{Γ_U(A)}(A) = Γ_U(A)`. -/
lemma gamma_gamma_eq_gamma {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) {U A : G.Subgraph} (hAU : A ≤ U) :
    gamma Δ (gamma Δ U A) A = gamma Δ U A := by
  rw [gamma_eq_self_iff Δ (le_gamma Δ)]
  intro H hAH hHG
  have hHU : H ≤ U := hHG.le.trans (gamma_le Δ hAU)
  have hle : Δ.delta (gamma Δ U A) ≤ Δ.delta H := by
    rw [delta_gamma Δ hAU]
    exact deltaStar_le Δ hAH hHU
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hmin : Δ.delta H = deltaStar Δ U A := by
      rw [← heq, delta_gamma Δ hAU]
    have hle' : gamma Δ U A ≤ H := gamma_le_of_mem_minimizers Δ hAH hHU hmin
    exact not_lt_of_ge hle' hHG

end DeltaStarAndGamma

/-! ### Part 2: Extensions and the Unified $r$-th Moment Concentration Theorem -/

section ExtensionMoments

variable [DecidableEq V]

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' hnot ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hnot]
    have hun : ∑ b ∈ t a ∪ s'.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s'.biUnion t, f b := by
      have hdisj : Disjoint (t a) (s'.biUnion t \ t a) := Finset.disjoint_sdiff
      have hEq : t a ∪ s'.biUnion t = t a ∪ (s'.biUnion t \ t a) := by
        ext x; simp [or_iff_not_imp_left]
      rw [hEq, Finset.sum_union hdisj]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun b _ _ => hf b)
    linarith

/-- Restriction of a `U`-assignment `φ : SubAssignment Δ n U` to a subgraph `A ≤ U`. -/
@[expose] def restrictAssign {G : SimpleGraph V}
    {Δ : ThresholdWeighting G} {n : ℕ} {A U : G.Subgraph} (hAU : A ≤ U)
    (φ : SubAssignment Δ n U) : SubAssignment Δ n A :=
  fun u => φ ⟨u.1, mem_subgraphVertsFinset.mpr (hAU.1 (mem_subgraphVertsFinset.mp u.2))⟩

/-- Potential `U`-extensions of `𝒜 : SubAssignment Δ n A` (all `φ : SubAssignment Δ n U`
restricting to `𝒜`). -/
noncomputable def potExtensions {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) {A U : G.Subgraph} (hAU : A ≤ U)
    (𝒜 : SubAssignment Δ n A) : Finset (SubAssignment Δ n U) :=
  @Finset.filter (SubAssignment Δ n U) (fun φ => restrictAssign hAU φ = 𝒜)
    (Classical.decPred _) Finset.univ

lemma mem_potExtensions {G : SimpleGraph V}
    {Δ : ThresholdWeighting G} {n : ℕ} {A U : G.Subgraph} (hAU : A ≤ U)
    {𝒜 : SubAssignment Δ n A} {φ : SubAssignment Δ n U} :
    φ ∈ potExtensions Δ n hAU 𝒜 ↔ restrictAssign hAU φ = 𝒜 := by
  classical
  unfold potExtensions
  simp

/-- Actual `U`-extensions of `𝒜` in host graph `X`: elements `φ ∈ subCopies X U` extending `𝒜`. -/
noncomputable def extensions {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n) {A U : G.Subgraph} (hAU : A ≤ U)
    (𝒜 : SubAssignment Δ n A) : Finset (SubAssignment Δ n U) :=
  @Finset.filter (SubAssignment Δ n U) (fun φ => IsSubCopy X U φ)
    (Classical.decPred _) (potExtensions Δ n hAU 𝒜)

lemma mem_extensions_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n) {A U : G.Subgraph} (hAU : A ≤ U)
    {𝒜 : SubAssignment Δ n A} {φ : SubAssignment Δ n U} :
    φ ∈ extensions X hAU 𝒜 ↔ restrictAssign hAU φ = 𝒜 ∧ IsSubCopy X U φ := by
  classical
  unfold extensions
  simp [mem_potExtensions]

omit [DecidableEq V] in
lemma slotOf_restrict {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {A U : G.Subgraph} (hAU : A ≤ U)
    (φ : SubAssignment Δ n U) (e : subgraphEdgesFinset A) :
    slotOf Δ n A (restrictAssign hAU φ) e =
      slotOf Δ n U φ ⟨e.1, mem_subgraphEdgesFinset.mpr
        (Subgraph.edgeSet_mono hAU (mem_subgraphEdgesFinset.mp e.2))⟩ := by
  have heA : e.1 ∈ A.edgeSet := mem_subgraphEdgesFinset.mp e.2
  have hmk := mk_edgeFst_edgeSnd e.1
  have hadjA : A.Adj (edgeFst e.1) (edgeSnd e.1) := by rwa [← hmk, Subgraph.mem_edgeSet] at heA
  have h1A : edgeFst e.1 ∈ subgraphVertsFinset A := mem_subgraphVertsFinset.mpr (A.edge_vert hadjA)
  have h2A : edgeSnd e.1 ∈ subgraphVertsFinset A :=
    mem_subgraphVertsFinset.mpr (A.edge_vert hadjA.symm)
  have h1U : edgeFst e.1 ∈ subgraphVertsFinset U :=
    mem_subgraphVertsFinset.mpr (hAU.1 (A.edge_vert hadjA))
  have h2U : edgeSnd e.1 ∈ subgraphVertsFinset U :=
    mem_subgraphVertsFinset.mpr (hAU.1 (A.edge_vert hadjA.symm))
  refine Sigma.ext (Subtype.ext (by rw [slotOf_edge, slotOf_edge])) (heq_of_eq ?_)
  refine Prod.ext ?_ ?_
  · rw [slotOf_fst Δ n A _ e h1A, slotOf_fst Δ n U _ _ h1U]; rfl
  · rw [slotOf_snd Δ n A _ e h2A, slotOf_snd Δ n U _ _ h2U]; rfl

lemma requiredSlots_subset_of_restrict {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {A U : G.Subgraph} (hAU : A ≤ U)
    {φ : SubAssignment Δ n U} :
    requiredSlots Δ n A (restrictAssign hAU φ) ⊆ requiredSlots Δ n U φ := by
  classical
  intro s hs
  rw [requiredSlots_eq_image] at hs ⊢
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
  rw [slotOf_restrict hAU φ e]
  exact Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩

/-- Product-probability factorization when adding a new slot set `T` to an existing set `S`. -/
lemma prod_slots_union_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (S T : Finset (EdgeSlot G Δ n)) :
    (∏ s ∈ S ∪ T, (n : ℝ) ^ (-Δ.β s.1.1)) =
      (∏ s ∈ S, (n : ℝ) ^ (-Δ.β s.1.1)) * (∏ s ∈ T \ S, (n : ℝ) ^ (-Δ.β s.1.1)) := by
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ T = S ∪ (T \ S) := by ext x; simp [or_iff_not_imp_left]
  rw [hunion, Finset.prod_union hdisj]

omit [DecidableEq V] in
private lemma mem_WVerts_of_eq {G : SimpleGraph V}
    {Δ : ThresholdWeighting G} {n : ℕ} {U : G.Subgraph}
    (WVerts : ∀ v : V, Finset (Fin (partSize Δ n v)))
    (φ : SubAssignment Δ n U) {x y : V} (hxy : x = y)
    (hx : x ∈ subgraphVertsFinset U) (hy : y ∈ subgraphVertsFinset U)
    (h : φ ⟨x, hx⟩ ∈ WVerts x) : φ ⟨y, hy⟩ ∈ WVerts y := by
  subst hxy
  exact h

/-- **Single-step intersection bound for the `r`-th moment induction**:
given any finite set of previously visited vertex-values `WVerts` (with at most `r` values per
part `v`) and edge-slots `WEdges` containing all of `𝒜`'s vertices and edges, summing
`∏_{s ∈ requiredSlots(φ) \ WEdges} n^{-β(s)}` over all `φ ∈ potExtensions Δ n hAU 𝒜` is bounded
by `|(subgraphInterval A U)| · r^{|V(U)|} · n^{Δ(U) - Δ_U^*(A)}`. -/
private theorem moment_step_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {A U : G.Subgraph} (hAU : A ≤ U)
    (𝒜 : SubAssignment Δ n A) (r : ℕ) (hr : 1 ≤ r)
    (WVerts : ∀ v : V, Finset (Fin (partSize Δ n v)))
    (WEdges : Finset (EdgeSlot G Δ n))
    (hWVerts_card : ∀ v : V, (WVerts v).card ≤ r)
    (hWVerts_A : ∀ u : subgraphVertsFinset A, 𝒜 u ∈ WVerts u.1)
    (hWEdges_A : requiredSlots Δ n A 𝒜 ⊆ WEdges)
    (hWEdges_closed : ∀ s ∈ WEdges,
      s.2.1 ∈ WVerts (edgeFst s.1.1) ∧ s.2.2 ∈ WVerts (edgeSnd s.1.1)) :
    ∑ φ ∈ potExtensions Δ n hAU 𝒜,
        (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1)) ≤
      ((subgraphInterval A U).card : ℝ) * ((r : ℝ) ^ (subgraphVertsFinset U).card) *
        (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Intersection subgraph `interSub φ ∈ [A, U]`.
  let interSub (φ : SubAssignment Δ n U) : G.Subgraph :=
    { verts := {v : V | ∃ hv : v ∈ subgraphVertsFinset U, φ ⟨v, hv⟩ ∈ WVerts v}
      Adj := fun u v =>
        ∃ he : s(u, v) ∈ subgraphEdgesFinset U, slotOf Δ n U φ ⟨s(u, v), he⟩ ∈ WEdges
      adj_sub := fun ⟨he, _⟩ => U.adj_sub (mem_subgraphEdgesFinset.mp he)
      edge_vert := by
        intro u v ⟨he, hslot⟩
        have hcl := hWEdges_closed _ hslot
        have heU : s(u, v) ∈ U.edgeSet := mem_subgraphEdgesFinset.mp he
        have hmk := mk_edgeFst_edgeSnd s(u, v)
        have hadjU : U.Adj (edgeFst s(u, v)) (edgeSnd s(u, v)) := by
          rwa [← hmk, Subgraph.mem_edgeSet] at heU
        have h1U : edgeFst s(u, v) ∈ subgraphVertsFinset U :=
          mem_subgraphVertsFinset.mpr (U.edge_vert hadjU)
        have h2U : edgeSnd s(u, v) ∈ subgraphVertsFinset U :=
          mem_subgraphVertsFinset.mpr (U.edge_vert hadjU.symm)
        have huU : u ∈ subgraphVertsFinset U :=
          mem_subgraphVertsFinset.mpr (U.edge_vert (mem_subgraphEdgesFinset.mp he))
        have hmem : u ∈ s(edgeFst s(u, v), edgeSnd s(u, v)) := by
          rw [hmk]; exact Sym2.mem_mk_left u v
        rw [Sym2.mem_iff] at hmem
        rcases hmem with hu | hu
        · refine ⟨huU, mem_WVerts_of_eq WVerts φ hu.symm h1U huU ?_⟩
          exact hcl.1
        · refine ⟨huU, mem_WVerts_of_eq WVerts φ hu.symm h2U huU ?_⟩
          exact hcl.2
      symm := ⟨by
        intro u v ⟨he, hslot⟩
        have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
        refine ⟨hswap ▸ he, ?_⟩
        convert hslot using 2
        exact Subtype.ext hswap⟩ }
  -- Verify `interSub φ ∈ subgraphInterval A U` for every `φ ∈ potExtensions Δ n hAU 𝒜`.
  have hinter_mem : ∀ φ ∈ potExtensions Δ n hAU 𝒜, interSub φ ∈ subgraphInterval A U := by
    intro φ hφ
    rw [mem_potExtensions] at hφ
    rw [mem_subgraphInterval]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro v hvA
      have hvA' : v ∈ subgraphVertsFinset A := mem_subgraphVertsFinset.mpr hvA
      have hvU' : v ∈ subgraphVertsFinset U := mem_subgraphVertsFinset.mpr (hAU.1 hvA)
      refine ⟨hvU', ?_⟩
      have hEq : φ ⟨v, hvU'⟩ = 𝒜 ⟨v, hvA'⟩ := congrFun hφ ⟨v, hvA'⟩
      rw [hEq]
      exact hWVerts_A ⟨v, hvA'⟩
    · intro u v huvA
      have heA : s(u, v) ∈ subgraphEdgesFinset A := mem_subgraphEdgesFinset.mpr huvA
      have heU : s(u, v) ∈ subgraphEdgesFinset U := mem_subgraphEdgesFinset.mpr (hAU.2 huvA)
      refine ⟨heU, hWEdges_A ?_⟩
      rw [← hφ, requiredSlots_eq_image]
      refine Finset.mem_image.mpr ⟨⟨s(u, v), heA⟩, Finset.mem_attach _ _, ?_⟩
      exact slotOf_restrict hAU φ ⟨s(u, v), heA⟩
    · intro v ⟨hvU, _⟩
      exact mem_subgraphVertsFinset.mp hvU
    · intro u v ⟨heU, _⟩
      exact mem_subgraphEdgesFinset.mp heU
  -- Exact edge-probability product for `φ` with `interSub φ = H`: equals `n^{-(β(U) - β(H))}`!
  have hslot_prod : ∀ φ : SubAssignment Δ n U,
      (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1)) =
        (n : ℝ) ^ (-(betaSum Δ.β U - betaSum Δ.β (interSub φ))) := by
    intro φ
    have hfilt : requiredSlots Δ n U φ \ WEdges =
        ((subgraphEdgesFinset U).attach.filter
          (fun e => slotOf Δ n U φ e ∉ WEdges)).image (slotOf Δ n U φ) := by
      ext s
      simp only [Finset.mem_sdiff, requiredSlots_eq_image, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨e, rfl⟩, hs⟩; exact ⟨e, hs, rfl⟩
      · rintro ⟨e, hs, rfl⟩; exact ⟨⟨e, rfl⟩, hs⟩
    have hinj : Set.InjOn (slotOf Δ n U φ)
        (((subgraphEdgesFinset U).attach.filter
          (fun e => slotOf Δ n U φ e ∉ WEdges)) : Set _) := by
      intro e₁ _ e₂ _ hEq
      have h1 : e₁.1 = e₂.1 := by
        have := congrArg (fun s : EdgeSlot G Δ n => s.1.1) hEq
        rwa [slotOf_edge, slotOf_edge] at this
      exact Subtype.ext h1
    rw [hfilt, Finset.prod_image hinj]
    have hsub_e : ((subgraphEdgesFinset U).attach.filter
          (fun e => slotOf Δ n U φ e ∉ WEdges)).image Subtype.val =
        subgraphEdgesFinset U \ subgraphEdgesFinset (interSub φ) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨e', he'⟩, hnot, rfl⟩
        refine ⟨he', ?_⟩
        intro hmem
        rw [mem_subgraphEdgesFinset] at hmem
        induction e' using Sym2.ind with
        | _ u v =>
          obtain ⟨_, hslot⟩ := hmem
          exact hnot hslot
      · rintro ⟨heU, hnot⟩
        refine ⟨⟨e, heU⟩, ?_, rfl⟩
        intro hslot
        apply hnot
        rw [mem_subgraphEdgesFinset]
        induction e using Sym2.ind with
        | _ u v => exact ⟨heU, hslot⟩
    have hprod_eq :
        ∏ e ∈ (subgraphEdgesFinset U).attach.filter (fun e => slotOf Δ n U φ e ∉ WEdges),
            (n : ℝ) ^ (-Δ.β (slotOf Δ n U φ e).1.1) =
          ∏ e ∈ subgraphEdgesFinset U \ subgraphEdgesFinset (interSub φ),
            (n : ℝ) ^ (-Δ.β e) := by
      rw [← hsub_e, Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
      refine Finset.prod_congr rfl fun e _ => by rw [slotOf_edge]
    rw [hprod_eq, ← Real.rpow_sum_of_pos hn_pos]
    congr 1
    have hsub_edges : subgraphEdgesFinset (interSub φ) ⊆ subgraphEdgesFinset U := by
      intro e he
      rw [mem_subgraphEdgesFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v => exact mem_subgraphEdgesFinset.mp he.1
    rw [betaSum_def, betaSum_def, Finset.sum_neg_distrib, ← Finset.sum_sdiff hsub_edges]
    ring
  -- Group `φ ∈ potExtensions Δ n hAU 𝒜` by `H = interSub φ ∈ subgraphInterval A U`!
  have hfiber_sum :
      ∑ φ ∈ potExtensions Δ n hAU 𝒜,
          (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1)) =
        ∑ H ∈ subgraphInterval A U,
          ∑ φ ∈ (potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H),
            (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1)) :=
    (Finset.sum_fiberwise_of_maps_to hinter_mem _).symm
  rw [hfiber_sum]
  calc ∑ H ∈ subgraphInterval A U,
        ∑ φ ∈ (potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H),
          (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1))
      ≤ ∑ _H ∈ subgraphInterval A U,
          ((r : ℝ) ^ (subgraphVertsFinset U).card) * (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A) := by
        refine Finset.sum_le_sum fun H hH => ?_
        obtain ⟨hAH, hHU⟩ := mem_subgraphInterval.mp hH
        have hconst :
            ∑ φ ∈ (potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H),
              (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1)) =
            (((potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H)).card : ℝ) *
              (n : ℝ) ^ (-(betaSum Δ.β U - betaSum Δ.β H)) := by
          have hterm : ∀ φ ∈ (potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H),
              (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1)) =
                (n : ℝ) ^ (-(betaSum Δ.β U - betaSum Δ.β H)) := by
            intro φ hφ
            rw [hslot_prod φ, (Finset.mem_filter.mp hφ).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        let allowed (u : subgraphVertsFinset U) : Finset (Fin (partSize Δ n u.1)) :=
          if u.1 ∈ subgraphVertsFinset H then WVerts u.1 else Finset.univ
        have hsub_pi : (potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H) ⊆
            Fintype.piFinset allowed := by
          intro φ hφ
          rw [Fintype.mem_piFinset]
          intro u
          dsimp only [allowed]
          split_ifs with huH
          · have hEq : interSub φ = H := (Finset.mem_filter.mp hφ).2
            have hu_in : u.1 ∈ (interSub φ).verts := by
              rw [hEq]; exact mem_subgraphVertsFinset.mp huH
            obtain ⟨_, hmem⟩ := hu_in
            exact hmem
          · exact Finset.mem_univ _
        have hcard_le : (((potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H)).card : ℝ) ≤
            ((r : ℝ) ^ (subgraphVertsFinset U).card) *
              (n : ℝ) ^ (alphaSum Δ.α U - alphaSum Δ.α H) := by
          have hc1 : ((potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H)).card ≤
              ∏ u : subgraphVertsFinset U, (allowed u).card := by
            calc ((potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H)).card
                ≤ (Fintype.piFinset allowed).card := Finset.card_le_card hsub_pi
              _ = ∏ u : subgraphVertsFinset U, (allowed u).card := Fintype.card_piFinset allowed
          have hc2 : (∏ u : subgraphVertsFinset U, ((allowed u).card : ℝ)) ≤
              ∏ u : subgraphVertsFinset U,
                (if u.1 ∈ subgraphVertsFinset H then (r : ℝ) else (n : ℝ) ^ (Δ.α u.1)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun u _ => ?_
            dsimp only [allowed]
            split_ifs with huH
            · exact_mod_cast hWVerts_card u.1
            · rw [Finset.card_univ, Fintype.card_fin]
              exact partSize_le_rpow Δ n u.1
          have hsubV : subgraphVertsFinset H ⊆ subgraphVertsFinset U := fun v hv =>
            mem_subgraphVertsFinset.mpr (hHU.1 (mem_subgraphVertsFinset.mp hv))
          have hprod_eval :
              (∏ u : subgraphVertsFinset U,
                  (if u.1 ∈ subgraphVertsFinset H then (r : ℝ) else (n : ℝ) ^ (Δ.α u.1))) =
                (r : ℝ) ^ (subgraphVertsFinset H).card *
                  (n : ℝ) ^ (alphaSum Δ.α U - alphaSum Δ.α H) := by
            have hattach :
                (∏ u : subgraphVertsFinset U,
                    (if u.1 ∈ subgraphVertsFinset H then (r : ℝ) else (n : ℝ) ^ (Δ.α u.1))) =
                  ∏ v ∈ subgraphVertsFinset U,
                    (if v ∈ subgraphVertsFinset H then (r : ℝ) else (n : ℝ) ^ (Δ.α v)) := by
              rw [← Finset.prod_attach (subgraphVertsFinset U)]
              rfl
            rw [hattach]
            have hunionV : subgraphVertsFinset U =
                subgraphVertsFinset H ∪ (subgraphVertsFinset U \ subgraphVertsFinset H) :=
              (Finset.union_sdiff_of_subset hsubV).symm
            rw [hunionV, Finset.prod_union Finset.disjoint_sdiff]
            congr 1
            · have h1 : ∀ v ∈ subgraphVertsFinset H,
                  (if v ∈ subgraphVertsFinset H then (r : ℝ) else (n : ℝ) ^ (Δ.α v)) = (r : ℝ) :=
                fun v hv => ite_eq_left_iff.mpr fun h => (h hv).elim
              rw [Finset.prod_congr rfl h1, Finset.prod_const]
            · have h2 : ∀ v ∈ subgraphVertsFinset U \ subgraphVertsFinset H,
                  (if v ∈ subgraphVertsFinset H then (r : ℝ) else (n : ℝ) ^ (Δ.α v)) =
                    (n : ℝ) ^ (Δ.α v) :=
                fun v hv => ite_eq_right_iff.mpr fun h => ((Finset.mem_sdiff.mp hv).2 h).elim
              rw [Finset.prod_congr rfl h2, ← Real.rpow_sum_of_pos hn_pos]
              congr 1
              rw [alphaSum_def, alphaSum_def, ← Finset.sum_sdiff hsubV]
              ring
          have hr_pow_le : (r : ℝ) ^ (subgraphVertsFinset H).card ≤
              (r : ℝ) ^ (subgraphVertsFinset U).card :=
            pow_le_pow_right₀ (by exact_mod_cast hr) (Finset.card_le_card hsubV)
          have hcast1 : (((potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H)).card : ℝ) ≤
              ∏ u : subgraphVertsFinset U, ((allowed u).card : ℝ) := by
            exact_mod_cast hc1
          calc (((potExtensions Δ n hAU 𝒜).filter (fun φ => interSub φ = H)).card : ℝ)
              ≤ ∏ u : subgraphVertsFinset U, ((allowed u).card : ℝ) := hcast1
            _ ≤ (r : ℝ) ^ (subgraphVertsFinset H).card *
                  (n : ℝ) ^ (alphaSum Δ.α U - alphaSum Δ.α H) := hc2.trans_eq hprod_eval
            _ ≤ (r : ℝ) ^ (subgraphVertsFinset U).card *
                  (n : ℝ) ^ (alphaSum Δ.α U - alphaSum Δ.α H) :=
                mul_le_mul_of_nonneg_right hr_pow_le (Real.rpow_nonneg hn_pos.le _)
        have hcomb := mul_le_mul_of_nonneg_right hcard_le
          (Real.rpow_nonneg hn_pos.le (-(betaSum Δ.β U - betaSum Δ.β H)))
        refine hcomb.trans ?_
        rw [mul_assoc, ← Real.rpow_add hn_pos]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
        have hΔle : deltaStar Δ U A ≤ Δ.delta H := deltaStar_le Δ hAH hHU
        rw [ThresholdWeighting.delta_def] at hΔle ⊢
        linarith
    _ = ((subgraphInterval A U).card : ℝ) * ((r : ℝ) ^ (subgraphVertsFinset U).card) *
          (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Unified $r$-th Moment Bound**: for any `A ≤ U`, any `𝒜 : SubAssignment Δ n A`, any `n ≥ 1`,
and any `r ≥ 1`,
`𝔼_{X ~ X_{Δ,n}}[|extensions X hAU 𝒜|^r] ≤ (|[A, U]| · r^{|V(U)|} · n^{Δ(U) - Δ_U^*(A)})^r`. -/
theorem expected_extensions_pow_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {A U : G.Subgraph} (hAU : A ≤ U)
    (𝒜 : SubAssignment Δ n A) (r : ℕ) (hr : 1 ≤ r) :
    ∑ X : HostGraph G Δ n,
        (thresholdRandomGraph G Δ n hn X).toReal * ((extensions X hAU 𝒜).card : ℝ) ^ r ≤
      (((subgraphInterval A U).card : ℝ) * ((r : ℝ) ^ (subgraphVertsFinset U).card) *
        (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A)) ^ r := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℝ := ((subgraphInterval A U).card : ℝ) * ((r : ℝ) ^ (subgraphVertsFinset U).card) *
      (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A)
  have hM_nn : 0 ≤ M := by positivity
  let Tuples (k : ℕ) := Finset.univ.filter
    (fun f : Fin k → SubAssignment Δ n U => ∀ i, f i ∈ potExtensions Δ n hAU 𝒜)
  let tupleSlots {k : ℕ} (f : Fin k → SubAssignment Δ n U) : Finset (EdgeSlot G Δ n) :=
    Finset.univ.biUnion fun i => requiredSlots Δ n U (f i)
  have hmoment_eq :
      ∑ X : HostGraph G Δ n,
          (thresholdRandomGraph G Δ n hn X).toReal * ((extensions X hAU 𝒜).card : ℝ) ^ r =
        ∑ f ∈ Tuples r, ∏ s ∈ tupleSlots f, (n : ℝ) ^ (-Δ.β s.1.1) := by
    have hpow : ∀ X : HostGraph G Δ n,
        ((extensions X hAU 𝒜).card : ℝ) ^ r =
          ∑ f ∈ Tuples r, if ∀ s ∈ tupleSlots f, X s = true then (1 : ℝ) else 0 := by
      intro X
      have hcard_eq : (extensions X hAU 𝒜).card ^ r =
          ((Tuples r).filter fun f => ∀ s ∈ tupleSlots f, X s = true).card := by
        calc (extensions X hAU 𝒜).card ^ r
            = Fintype.card (Fin r → extensions X hAU 𝒜) := by
              rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
          _ = Fintype.card ((Tuples r).filter fun f => ∀ s ∈ tupleSlots f, X s = true) :=
              Fintype.card_congr
                { toFun := fun g =>
                    ⟨fun i => (g i).1, Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
                        (mem_potExtensions hAU).mpr ((mem_extensions_iff X hAU).mp (g i).2).1⟩,
                      fun s hs => by
                        obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp hs
                        exact ((mem_extensions_iff X hAU).mp (g i).2).2 s hsi⟩⟩
                  invFun := fun ⟨f, hf⟩ i =>
                    ⟨f i, (mem_extensions_iff X hAU).mpr
                      ⟨(mem_potExtensions hAU).mp
                        ((Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i),
                      fun s hs => (Finset.mem_filter.mp hf).2 s
                        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩)⟩⟩
                  left_inv := fun g => by ext i; rfl
                  right_inv := fun ⟨f, hf⟩ => by ext i; rfl }
          _ = ((Tuples r).filter fun f => ∀ s ∈ tupleSlots f, X s = true).card :=
              Fintype.card_coe _
      rw [← Nat.cast_pow, hcard_eq, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    simp_rw [hpow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => prob_slots_eq_prod Δ n hn (tupleSlots f)
  rw [hmoment_eq]
  have hind : ∀ k : ℕ, k ≤ r →
      ∑ f ∈ Tuples k, (∏ s ∈ tupleSlots f, (n : ℝ) ^ (-Δ.β s.1.1)) ≤ M ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hT0 : Tuples 0 = {Fin.elim0} := by
        ext f; simp only [Tuples, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro _; ext i; exact i.elim0
        · intro _ i; exact i.elim0
      rw [hT0, Finset.sum_singleton]
      have hS0 : tupleSlots (Fin.elim0 : Fin 0 → SubAssignment Δ n U) = ∅ := by
        ext s; simp [tupleSlots]
      rw [hS0, Finset.prod_empty, pow_zero]
    | succ k ih =>
      intro hk
      let pairEquiv : (Fin (k + 1) → SubAssignment Δ n U) ≃
          (Fin k → SubAssignment Δ n U) × SubAssignment Δ n U :=
        { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun ⟨f₀, φ⟩ => by
            ext i
            · simp [Fin.snoc]
            · simp [Fin.snoc] }
      have hsplit_sum :
          ∑ f ∈ Tuples (k + 1), (∏ s ∈ tupleSlots f, (n : ℝ) ^ (-Δ.β s.1.1)) =
            ∑ f₀ ∈ Tuples k, ∑ φ ∈ potExtensions Δ n hAU 𝒜,
              ∏ s ∈ tupleSlots f₀ ∪ requiredSlots Δ n U φ, (n : ℝ) ^ (-Δ.β s.1.1) := by
        rw [← Finset.sum_product']
        refine Finset.sum_nbij pairEquiv ?_ ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_product]
          have hf' := (Finset.mem_filter.mp hf).2
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hf' i.castSucc⟩,
            hf' (Fin.last k)⟩
        · intro f₁ _ f₂ _ hEq; exact pairEquiv.injective hEq
        · rintro ⟨f₀, φ⟩ hp
          rw [Finset.mem_coe, Finset.mem_product] at hp
          refine ⟨pairEquiv.symm (f₀, φ), ?_, pairEquiv.apply_symm_apply _⟩
          rw [Finset.mem_coe]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [pairEquiv, Fin.snoc] using hp.2
          · simpa [pairEquiv, Fin.snoc] using (Finset.mem_filter.mp hp.1).2 j
        · intro f _
          have hun : tupleSlots f =
              tupleSlots (pairEquiv f).1 ∪ requiredSlots Δ n U (pairEquiv f).2 := by
            ext s
            simp only [tupleSlots, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              pairEquiv, Equiv.coe_fn_mk]
            constructor
            · rintro ⟨i, hi⟩
              revert hi
              refine Fin.lastCases (fun hi => Or.inr hi) (fun j hi => Or.inl ⟨j, hi⟩) i
            · rintro (⟨j, hj⟩ | hl)
              · exact ⟨j.castSucc, hj⟩
              · exact ⟨Fin.last k, hl⟩
          rw [hun]
      rw [hsplit_sum]
      calc ∑ f₀ ∈ Tuples k, ∑ φ ∈ potExtensions Δ n hAU 𝒜,
              ∏ s ∈ tupleSlots f₀ ∪ requiredSlots Δ n U φ, (n : ℝ) ^ (-Δ.β s.1.1)
          ≤ ∑ f₀ ∈ Tuples k, (∏ s ∈ tupleSlots f₀, (n : ℝ) ^ (-Δ.β s.1.1)) * M := by
            refine Finset.sum_le_sum fun f₀ hf₀ => ?_
            simp_rw [prod_slots_union_eq Δ n (tupleSlots f₀), ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_
              (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hn_pos.le _)
            let WVerts (v : V) : Finset (Fin (partSize Δ n v)) :=
              (if hv : v ∈ subgraphVertsFinset A then ({𝒜 ⟨v, hv⟩} : Finset _) else ∅) ∪
              (if hv : v ∈ subgraphVertsFinset U then
                Finset.univ.image (fun i : Fin k => (f₀ i ⟨v, hv⟩ : Fin (partSize Δ n v)))
              else ∅)
            let WEdges : Finset (EdgeSlot G Δ n) := requiredSlots Δ n A 𝒜 ∪ tupleSlots f₀
            have hWV_card : ∀ v : V, (WVerts v).card ≤ r := by
              intro v
              rcases k with _ | k'
              · dsimp only [WVerts]
                have h2 : (if hv : v ∈ subgraphVertsFinset U then
                    Finset.univ.image (fun i : Fin 0 => (f₀ i ⟨v, hv⟩ : Fin (partSize Δ n v)))
                    else (∅ : Finset (Fin (partSize Δ n v)))) = ∅ := by
                  split_ifs <;> simp
                rw [h2, Finset.union_empty]
                split_ifs
                · simp [hr]
                · simp
              · dsimp only [WVerts]
                by_cases hvU : v ∈ subgraphVertsFinset U
                · have hsub1 : (if hv : v ∈ subgraphVertsFinset A then ({𝒜 ⟨v, hv⟩} : Finset _)
                      else ∅) ⊆
                      Finset.univ.image
                        (fun i : Fin (k' + 1) => (f₀ i ⟨v, hvU⟩ : Fin (partSize Δ n v))) := by
                    split_ifs with hvA
                    · intro x hx
                      rw [Finset.mem_singleton] at hx
                      subst hx
                      refine Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos k'⟩, Finset.mem_univ _, ?_⟩
                      have hf0 := (mem_potExtensions hAU).mp
                        ((Finset.mem_filter.mp hf₀).2 ⟨0, Nat.succ_pos k'⟩)
                      exact congrFun hf0 ⟨v, hvA⟩
                    · exact Finset.empty_subset _
                  simp only [hvU, ↓reduceDIte]
                  rw [Finset.union_eq_right.mpr hsub1]
                  exact (Finset.card_image_le).trans (by simp; omega)
                · have hvA : v ∉ subgraphVertsFinset A := fun h =>
                    hvU (mem_subgraphVertsFinset.mpr (hAU.1 (mem_subgraphVertsFinset.mp h)))
                  simp only [hvA, hvU, ↓reduceDIte, Finset.union_empty, Finset.card_empty]
                  omega
            have hWV_A : ∀ u : subgraphVertsFinset A, 𝒜 u ∈ WVerts u.1 := fun u =>
              Finset.mem_union_left _ (by
                split_ifs with h
                · exact Finset.mem_singleton_self _
                · exact (h u.2).elim)
            have hWE_A : requiredSlots Δ n A 𝒜 ⊆ WEdges := Finset.subset_union_left
            have hWE_cl : ∀ s ∈ WEdges,
                s.2.1 ∈ WVerts (edgeFst s.1.1) ∧ s.2.2 ∈ WVerts (edgeSnd s.1.1) := by
              intro s hs
              rcases Finset.mem_union.mp hs with hsA | hsf0
              · rw [requiredSlots_eq_image] at hsA
                obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hsA
                have heA : e.1 ∈ A.edgeSet := mem_subgraphEdgesFinset.mp e.2
                have hmk := mk_edgeFst_edgeSnd e.1
                rw [← hmk, Subgraph.mem_edgeSet] at heA
                have h1 : edgeFst e.1 ∈ subgraphVertsFinset A :=
                  mem_subgraphVertsFinset.mpr (A.edge_vert heA)
                have h2 : edgeSnd e.1 ∈ subgraphVertsFinset A :=
                  mem_subgraphVertsFinset.mpr (A.edge_vert heA.symm)
                exact ⟨hWV_A ⟨edgeFst e.1, h1⟩, hWV_A ⟨edgeSnd e.1, h2⟩⟩
              · obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp hsf0
                rw [requiredSlots_eq_image] at hsi
                obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hsi
                have heU : e.1 ∈ U.edgeSet := mem_subgraphEdgesFinset.mp e.2
                have hmk := mk_edgeFst_edgeSnd e.1
                rw [← hmk, Subgraph.mem_edgeSet] at heU
                have h1 : edgeFst e.1 ∈ subgraphVertsFinset U :=
                  mem_subgraphVertsFinset.mpr (U.edge_vert heU)
                have h2 : edgeSnd e.1 ∈ subgraphVertsFinset U :=
                  mem_subgraphVertsFinset.mpr (U.edge_vert heU.symm)
                refine ⟨Finset.mem_union_right _ ?_, Finset.mem_union_right _ ?_⟩
                · split_ifs with h
                  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
                  · exact (h h1).elim
                · split_ifs with h
                  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
                  · exact (h h2).elim
            have hprod_le : ∀ φ ∈ potExtensions Δ n hAU 𝒜,
                (∏ s ∈ requiredSlots Δ n U φ \ tupleSlots f₀, (n : ℝ) ^ (-Δ.β s.1.1)) ≤
                  ∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1) := by
              intro φ _
              have hsub : requiredSlots Δ n U φ \ WEdges ⊆
                  requiredSlots Δ n U φ \ tupleSlots f₀ :=
                Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_right
              have hun : requiredSlots Δ n U φ \ tupleSlots f₀ =
                  (requiredSlots Δ n U φ \ WEdges) ∪
                    ((requiredSlots Δ n U φ \ tupleSlots f₀) \
                      (requiredSlots Δ n U φ \ WEdges)) :=
                (Finset.union_sdiff_of_subset hsub).symm
              rw [hun, Finset.prod_union Finset.disjoint_sdiff]
              have hle1 : ∏ s ∈ (requiredSlots Δ n U φ \ tupleSlots f₀) \
                    (requiredSlots Δ n U φ \ WEdges), (n : ℝ) ^ (-Δ.β s.1.1) ≤ 1 := by
                refine Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg hn_pos.le _) fun s _ => ?_
                have h1 : (n : ℝ) ^ (-Δ.β s.1.1) ≤ (n : ℝ) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
                    (neg_nonpos.mpr (Δ.β_nonneg s.1.1))
                simpa using h1
              calc (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1)) *
                      (∏ s ∈ (requiredSlots Δ n U φ \ tupleSlots f₀) \
                        (requiredSlots Δ n U φ \ WEdges), (n : ℝ) ^ (-Δ.β s.1.1))
                  ≤ (∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1)) * 1 :=
                    mul_le_mul_of_nonneg_left hle1
                      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hn_pos.le _)
                _ = ∏ s ∈ requiredSlots Δ n U φ \ WEdges, (n : ℝ) ^ (-Δ.β s.1.1) := mul_one _
            exact (Finset.sum_le_sum hprod_le).trans
              (moment_step_bound Δ n hn hAU 𝒜 r hr WVerts WEdges hWV_card hWV_A hWE_A hWE_cl)
        _ = (∑ f₀ ∈ Tuples k, ∏ s ∈ tupleSlots f₀, (n : ℝ) ^ (-Δ.β s.1.1)) * M :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ M ^ k * M := mul_le_mul_of_nonneg_right (ih (by omega)) hM_nn
        _ = M ^ (k + 1) := by rw [pow_succ]
  exact hind r le_rfl

/-- **Unified Concentration Inequality for Extension Counts** (gives both Lemma 6.9 & Lemma 6.10):
for any `A ≤ U`, `𝒜 : SubAssignment Δ n A`, `n ≥ 1`, and `r ≥ 1`, letting
`B := 2 · |[A, U]| · r^{|V(U)|}`,
`Pr_{X ~ X_{Δ,n}}(|extensions X hAU 𝒜| ≥ B · n^{Δ(U) - Δ_U^*(A)}) ≤ (1 / 2)^r`. -/
theorem prob_extensions_ge_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {A U : G.Subgraph} (hAU : A ≤ U)
    (𝒜 : SubAssignment Δ n A) (r : ℕ) (hr : 1 ≤ r) :
    let B : ℝ := 2 * ((subgraphInterval A U).card : ℝ) * ((r : ℝ) ^ (subgraphVertsFinset U).card)
    ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
        B * (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A) ≤ ((extensions X hAU 𝒜).card : ℝ))
        (Classical.decPred _) Finset.univ,
      (thresholdRandomGraph G Δ n hn X).toReal ≤ (1 / 2 : ℝ) ^ r := by
  classical
  dsimp only
  let M : ℝ := ((subgraphInterval A U).card : ℝ) * ((r : ℝ) ^ (subgraphVertsFinset U).card) *
      (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A)
  have hIcc_pos : 0 < (subgraphInterval A U).card :=
    Finset.Nonempty.card_pos (subgraphInterval_nonempty hAU)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hI_pos : (0 : ℝ) < ((subgraphInterval A U).card : ℝ) := Nat.cast_pos.mpr hIcc_pos
    exact mul_pos (mul_pos hI_pos (pow_pos hr_pos _)) (Real.rpow_pos_of_pos hn_pos _)
  have h2M_pos : 0 < (2 * M) ^ r := pow_pos (by linarith) r
  have hsub : Finset.univ.filter (fun X : HostGraph G Δ n =>
        2 * ((subgraphInterval A U).card : ℝ) * ((r : ℝ) ^ (subgraphVertsFinset U).card) *
          (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A) ≤ ((extensions X hAU 𝒜).card : ℝ)) ⊆
      Finset.univ.filter (fun X : HostGraph G Δ n =>
        (2 * M) ^ r ≤ ((extensions X hAU 𝒜).card : ℝ) ^ r) := by
    intro X hX
    rw [Finset.mem_filter] at hX ⊢
    refine ⟨Finset.mem_univ X, ?_⟩
    have h2M : 2 * M ≤ ((extensions X hAU 𝒜).card : ℝ) := by
      dsimp only [M]; linarith [hX.2]
    exact pow_le_pow_left₀ (by positivity) h2M r
  have hratio : M ^ r / (2 * M) ^ r = (1 / 2 : ℝ) ^ r := by
    rw [← div_pow, mul_comm (2 : ℝ), div_mul_eq_div_div, div_self hM_pos.ne']
  calc ∑ X ∈ Finset.univ.filter (fun X : HostGraph G Δ n =>
          2 * ((subgraphInterval A U).card : ℝ) * ((r : ℝ) ^ (subgraphVertsFinset U).card) *
            (n : ℝ) ^ (Δ.delta U - deltaStar Δ U A) ≤ ((extensions X hAU 𝒜).card : ℝ)),
        (thresholdRandomGraph G Δ n hn X).toReal
      ≤ ∑ X ∈ Finset.univ.filter (fun X : HostGraph G Δ n =>
          (2 * M) ^ r ≤ ((extensions X hAU 𝒜).card : ℝ) ^ r),
        (thresholdRandomGraph G Δ n hn X).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ENNReal.toReal_nonneg)
    _ ≤ (∑ X : HostGraph G Δ n,
          (thresholdRandomGraph G Δ n hn X).toReal * ((extensions X hAU 𝒜).card : ℝ) ^ r) /
          (2 * M) ^ r :=
        pmf_markov (thresholdRandomGraph G Δ n hn)
          (fun X => ((extensions X hAU 𝒜).card : ℝ) ^ r) (fun _ => by positivity) h2M_pos
    _ ≤ M ^ r / (2 * M) ^ r :=
        div_le_div_of_nonneg_right (expected_extensions_pow_le Δ n hn hAU 𝒜 r hr) h2M_pos.le
    _ = (1 / 2 : ℝ) ^ r := hratio

/-- Explicit polylogarithmic slack exponent `rLog n := ⌈(Real.log n)^2⌉₊ + 1`. -/
noncomputable def rLog (n : ℕ) : ℕ := Nat.ceil ((Real.log (n : ℝ)) ^ 2) + 1

lemma rLog_def (n : ℕ) : rLog n = Nat.ceil ((Real.log (n : ℝ)) ^ 2) + 1 := by rfl

lemma one_le_rLog (n : ℕ) : 1 ≤ rLog n := Nat.le_add_left 1 _

/-- For every `C ≥ 0` and `s : ℕ`, `C · (1 / 2)^{rLog n} ≤ n^{-s}` for all sufficiently large `n`
(i.e. `(1 / 2)^{rLog n} = n^{-ω(1)}`). -/
theorem half_pow_rLog_eventually_le (C : ℝ) (hC : 0 ≤ C) (s : ℕ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      C * (1 / 2 : ℝ) ^ (rLog n) ≤ (n : ℝ) ^ (-(s : ℝ)) := by
  let L : ℝ := max 1 ((s : ℝ) / Real.log 2 + Real.log (C + 1) / Real.log 2 + 1)
  let N₀ : ℕ := max 2 (Nat.ceil (Real.exp L))
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_le : Real.exp L ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hlog_ge : L ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp L]
    exact Real.log_le_log (Real.exp_pos L) hexp_le
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_ge
  have hr_ge : (Real.log (n : ℝ)) ^ 2 ≤ (rLog n : ℝ) := by
    unfold rLog
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (Nat.ceil ((Real.log (n : ℝ)) ^ 2) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hhalf_eq : (1 / 2 : ℝ) ^ (rLog n) = Real.exp (-(rLog n : ℝ) * Real.log 2) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num),
      ← Real.exp_neg]
    congr 1; ring
  have hns_eq : (n : ℝ) ^ (-(s : ℝ)) = Real.exp (-(s : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hC_le : C ≤ Real.exp (Real.log (C + 1)) := by
    rw [Real.exp_log (by linarith)]; linarith
  have hexp_ineq : Real.log (C + 1) + (-(rLog n : ℝ) * Real.log 2) ≤
      -(s : ℝ) * Real.log (n : ℝ) := by
    have hL2 : (s : ℝ) / Real.log 2 + Real.log (C + 1) / Real.log 2 + 1 ≤ Real.log (n : ℝ) :=
      (le_max_right _ _).trans hlog_ge
    have hmul : (s : ℝ) + Real.log (C + 1) + Real.log 2 ≤ Real.log 2 * Real.log (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hL2 hlog2_pos.le
      have hring : Real.log 2 * ((s : ℝ) / Real.log 2 + Real.log (C + 1) / Real.log 2 + 1) =
          (s : ℝ) + Real.log (C + 1) + Real.log 2 := by
        field_simp [hlog2_pos.ne']
      linarith
    have h1 : Real.log (n : ℝ) * ((s : ℝ) + Real.log (C + 1)) ≤
        Real.log 2 * (Real.log (n : ℝ)) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
      nlinarith
    have hlogC_nn : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
    have h2 : Real.log (C + 1) ≤ Real.log (n : ℝ) * Real.log (C + 1) := by nlinarith
    have h3 : Real.log 2 * (Real.log (n : ℝ)) ^ 2 ≤ (rLog n : ℝ) * Real.log 2 := by nlinarith
    nlinarith
  calc C * (1 / 2 : ℝ) ^ (rLog n)
      ≤ Real.exp (Real.log (C + 1)) * Real.exp (-(rLog n : ℝ) * Real.log 2) := by
        rw [hhalf_eq]
        exact mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
    _ = Real.exp (Real.log (C + 1) + (-(rLog n : ℝ) * Real.log 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(s : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_ineq
    _ = (n : ℝ) ^ (-(s : ℝ)) := hns_eq.symm

/-- **Lemma 6.9 (Rosenthal IPEC 2019)**: if `A ≤ U` and `Γ_U(A) = U`, then for every
`𝒜 : SubAssignment Δ n A`, with probability at least `1 - (1/2)^{rLog n}` (`= 1 - n^{-ω(1)}`),
`|extensions X hAU 𝒜| ≤ 2 · |[A, U]| · (rLog n)^{|V(U)|}` (`= Õ(1)`). -/
theorem lemma_6_9 {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {A U : G.Subgraph} (hAU : A ≤ U)
    (hgam : gamma Δ U A = U) (𝒜 : SubAssignment Δ n A) :
    let B : ℝ := 2 * ((subgraphInterval A U).card : ℝ) *
      ((rLog n : ℝ) ^ (subgraphVertsFinset U).card)
    ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
        B ≤ ((extensions X hAU 𝒜).card : ℝ)) (Classical.decPred _) Finset.univ,
      (thresholdRandomGraph G Δ n hn X).toReal ≤ (1 / 2 : ℝ) ^ (rLog n) := by
  have hstar : deltaStar Δ U A = Δ.delta U := by
    rw [← delta_gamma Δ hAU, hgam]
  have h := prob_extensions_ge_le Δ n hn hAU 𝒜 (rLog n) (one_le_rLog n)
  simpa [hstar, sub_self, Real.rpow_zero, mul_one] using h

/-- **Lemma 6.10 (Rosenthal IPEC 2019)**: if `A` is a `U`-base, then for every
`𝒜 : SubAssignment Δ n A`, with probability at least `1 - (1/2)^{rLog n}` (`= 1 - n^{-ω(1)}`),
`|extensions X hAU 𝒜| ≤ 2 · |[A, U]| · (rLog n)^{|V(U)|} · n^{Δ(U) - Δ(A)}`
(`= Õ(n^{Δ(U) - Δ(A)})`). -/
theorem lemma_6_10 {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {A U : G.Subgraph}
    (hbase : IsBase Δ U A) (𝒜 : SubAssignment Δ n A) :
    let B : ℝ := 2 * ((subgraphInterval A U).card : ℝ) *
      ((rLog n : ℝ) ^ (subgraphVertsFinset U).card)
    ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
        B * (n : ℝ) ^ (Δ.delta U - Δ.delta A) ≤ ((extensions X hbase.1 𝒜).card : ℝ))
        (Classical.decPred _) Finset.univ,
      (thresholdRandomGraph G Δ n hn X).toReal ≤ (1 / 2 : ℝ) ^ (rLog n) := by
  have h := prob_extensions_ge_le Δ n hn hbase.1 𝒜 (rLog n) (one_le_rLog n)
  simpa [hbase.2] using h

end ExtensionMoments

/-! ### Part 3: Definition 6.2 (`IsGoodGraph`) and Theorem 6.3 -/

section GoodGraphAndTheorem63

variable [DecidableEq V]

/-- Single-vertex subgraph `A ⊔ singleVertSubgraph G v` extending `A` by vertex `v`. -/
@[expose] def addVertexSubgraph {G : SimpleGraph V} (A : G.Subgraph) (v : V) : G.Subgraph :=
  A ⊔ singleVertSubgraph G v

omit [Fintype V] [DecidableEq V] in
lemma addVertexSubgraph_eq {G : SimpleGraph V} (A : G.Subgraph) (v : V) :
    addVertexSubgraph A v = A ⊔ singleVertSubgraph G v := rfl

omit [Fintype V] [DecidableEq V] in
lemma le_addVertexSubgraph {G : SimpleGraph V} (A : G.Subgraph) (v : V) :
    A ≤ addVertexSubgraph A v := le_sup_left

omit [Fintype V] [DecidableEq V] in
lemma addVertexSubgraph_le {G : SimpleGraph V} {A U : G.Subgraph} (hAU : A ≤ U)
    {v : V} (hv : v ∈ U.verts) : addVertexSubgraph A v ≤ U := by
  refine sup_le hAU ⟨?_, ?_⟩
  · intro x hx
    rw [singleVertSubgraph_verts, Set.mem_singleton_iff] at hx
    exact hx ▸ hv
  · intro x y hxy
    exact ((singleVertSubgraph_adj G v x y).mp hxy).elim

/-- The set of values `i : Fin (partSize Δ n v)` such that `𝒜 ∪ {v ↦ i}` extends to `U` in `X`. -/
@[expose] noncomputable def extendingValues {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    {A U : G.Subgraph} (hAU : A ≤ U) (𝒜 : SubAssignment Δ n A)
    {v : V} (hvU : v ∈ U.verts) : Finset (Fin (partSize Δ n v)) := by
  classical
  exact (extensions X hAU 𝒜).image fun φ => φ ⟨v, mem_subgraphVertsFinset.mpr hvU⟩

lemma extendingValues_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} (X : HostGraph G Δ n)
    {A U : G.Subgraph} (hAU : A ≤ U) (𝒜 : SubAssignment Δ n A)
    {v : V} (hvU : v ∈ U.verts) :
    extendingValues X hAU 𝒜 hvU =
      (extensions X hAU 𝒜).image fun φ => φ ⟨v, mem_subgraphVertsFinset.mpr hvU⟩ := rfl

/-- **Definition 6.2**: a host graph `X : HostGraph G Δ n` is `K`-good if for all `A ≤ U ≤ G`,
all `𝒜 : SubAssignment Δ n A`, and all `v ∈ V(U) \ V(A)`, at most
`K · n^{Δ_U^*(A ∪ {v}) - Δ_U^*(A)}` values `i ∈ [partSize Δ n v]` extend `𝒜 ∪ {v ↦ i}` to `U`. -/
@[expose] def IsGoodGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (K : ℝ) (X : HostGraph G Δ n) : Prop :=
  ∀ (U A : G.Subgraph) (hAU : A ≤ U) (𝒜 : SubAssignment Δ n A)
    (v : V) (hvU : v ∈ U.verts), v ∉ A.verts →
    ((extendingValues X hAU 𝒜 hvU).card : ℝ) ≤
      K * (n : ℝ) ^ (deltaStar Δ U (addVertexSubgraph A v) - deltaStar Δ U A)

/-- Explicit polylogarithmic goodness threshold `goodBound G n = O_G((log n)^{4 |V(G)|})`. -/
@[expose] noncomputable def goodBound (G : SimpleGraph V) (n : ℕ) : ℝ :=
  4 * (((allSubgraphs G).card : ℝ) ^ 2) * ((rLog n : ℝ) ^ (2 * Fintype.card V))

omit [DecidableEq V] in
lemma goodBound_eq (G : SimpleGraph V) (n : ℕ) :
    goodBound G n = 4 * (((allSubgraphs G).card : ℝ) ^ 2) *
      ((rLog n : ℝ) ^ (2 * Fintype.card V)) := rfl

/-- **Theorem 6.3 (explicit non-asymptotic bound)**: for all `n ≥ 1`,
`Pr(¬ IsGoodGraph Δ n (goodBound G n) X) ≤ |Sub(G)|^2 · n^{|V(G)|} · (1/2)^{rLog n}`. -/
theorem prob_not_isGoodGraph_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) :
    ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
        ¬ IsGoodGraph Δ n (goodBound G n) X) (Classical.decPred _) Finset.univ,
      (thresholdRandomGraph G Δ n hn X).toReal ≤
    (((allSubgraphs G).card : ℝ) ^ 2) * ((n : ℝ) ^ (Fintype.card V)) *
      (1 / 2 : ℝ) ^ (rLog n) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast one_le_rLog n
  let pairB (H₁ H₂ : G.Subgraph) : ℝ :=
    2 * ((subgraphInterval H₁ H₂).card : ℝ) * ((rLog n : ℝ) ^ (subgraphVertsFinset H₂).card)
  let BadPair (p : G.Subgraph × G.Subgraph) (X : HostGraph G Δ n) : Prop :=
    ∃ (h : p.1 ≤ p.2) (φ : SubAssignment Δ n p.1),
      pairB p.1 p.2 * (n : ℝ) ^ (Δ.delta p.2 - deltaStar Δ p.2 p.1) ≤
        ((extensions X h φ).card : ℝ)
  -- Step 1: If NO `BadPair p X` holds, then `IsGoodGraph Δ n (goodBound G n) X` holds!
  have hgood_of_nobad : ∀ X : HostGraph G Δ n,
      (∀ p : G.Subgraph × G.Subgraph, ¬ BadPair p X) →
      IsGoodGraph Δ n (goodBound G n) X := by
    intro X hnobad U A hAU 𝒜 v hvU _
    let Av := addVertexSubgraph A v
    have hAvU : Av ≤ U := addVertexSubgraph_le hAU hvU
    let GA := gamma Δ U A
    let GAv := gamma Δ U Av
    have hA_GA : A ≤ GA := le_gamma Δ
    have hGA_GAv : GA ≤ GAv := gamma_mono Δ (le_addVertexSubgraph A v) hAvU
    have hGAv_U : GAv ≤ U := gamma_le Δ hAvU
    have hA_GAv : A ≤ GAv := hA_GA.trans hGA_GAv
    have hv_GAv : v ∈ GAv.verts :=
      (le_gamma Δ : Av ≤ GAv).1 (Set.mem_union_right _ (by simp [singleVertSubgraph_verts]))
    have hcard_val_le : (extendingValues X hAU 𝒜 hvU).card ≤ (extensions X hA_GAv 𝒜).card := by
      have hsub : extendingValues X hAU 𝒜 hvU ⊆
          (extensions X hA_GAv 𝒜).image
            (fun ψ => ψ ⟨v, mem_subgraphVertsFinset.mpr hv_GAv⟩) := by
        intro i hi
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hi
        rw [mem_extensions_iff] at hφ
        refine Finset.mem_image.mpr ⟨restrictAssign hGAv_U φ, ?_, rfl⟩
        rw [mem_extensions_iff]
        refine ⟨?_, fun s hs => hφ.2 s (requiredSlots_subset_of_restrict hGAv_U hs)⟩
        funext u
        exact congrFun hφ.1 u
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hpart_le : (extensions X hA_GAv 𝒜).card ≤
        ∑ γ ∈ extensions X hA_GA 𝒜, (extensions X hGA_GAv γ).card := by
      have hmaps : ∀ ψ ∈ extensions X hA_GAv 𝒜,
          restrictAssign hGA_GAv ψ ∈ extensions X hA_GA 𝒜 := by
        intro ψ hψ
        rw [mem_extensions_iff] at hψ ⊢
        refine ⟨?_, fun s hs => hψ.2 s (requiredSlots_subset_of_restrict hGA_GAv hs)⟩
        funext u; exact congrFun hψ.1 u
      have hfib := Finset.card_eq_sum_card_fiberwise hmaps
      rw [hfib]
      refine Finset.sum_le_sum fun γ _ => Finset.card_le_card fun ψ hψ => ?_
      obtain ⟨hψ1, hψ2⟩ := Finset.mem_filter.mp hψ
      exact (mem_extensions_iff X hGA_GAv).mpr ⟨hψ2, ((mem_extensions_iff X hA_GAv).mp hψ1).2⟩
    have h1 : ((extensions X hA_GA 𝒜).card : ℝ) ≤ pairB A GA := by
      have hnb := hnobad (A, GA)
      dsimp only [BadPair] at hnb
      push Not at hnb
      have hlt := hnb hA_GA 𝒜
      have hst : deltaStar Δ GA A = Δ.delta GA := by
        rw [← delta_gamma Δ hA_GA, gamma_gamma_eq_gamma Δ hAU]
      rw [hst, sub_self, Real.rpow_zero, mul_one] at hlt
      exact hlt.le
    have h2 : ∀ γ ∈ extensions X hA_GA 𝒜,
        ((extensions X hGA_GAv γ).card : ℝ) ≤
          pairB GA GAv * (n : ℝ) ^ (deltaStar Δ U Av - deltaStar Δ U A) := by
      intro γ _
      have hnb := hnobad (GA, GAv)
      dsimp only [BadPair] at hnb
      push Not at hnb
      have hlt := hnb hGA_GAv γ
      have hbase := isBase_gamma_of_le Δ hAU hGA_GAv hGAv_U
      rw [← hbase.2, delta_gamma Δ hAU, delta_gamma Δ hAvU] at hlt
      exact hlt.le
    have hB_le : pairB A GA * pairB GA GAv ≤ goodBound G n := by
      dsimp only [pairB, goodBound]
      have hI1 : ((subgraphInterval A GA).card : ℝ) ≤ ((allSubgraphs G).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun H _ => mem_allSubgraphs H)
      have hI2 : ((subgraphInterval GA GAv).card : ℝ) ≤ ((allSubgraphs G).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun H _ => mem_allSubgraphs H)
      have hr1 : (rLog n : ℝ) ^ (subgraphVertsFinset GA).card ≤
          (rLog n : ℝ) ^ (Fintype.card V) :=
        pow_le_pow_right₀ hr_ge1 (Finset.card_le_univ _)
      have hr2 : (rLog n : ℝ) ^ (subgraphVertsFinset GAv).card ≤
          (rLog n : ℝ) ^ (Fintype.card V) :=
        pow_le_pow_right₀ hr_ge1 (Finset.card_le_univ _)
      have hmul_eq : (rLog n : ℝ) ^ (Fintype.card V) * (rLog n : ℝ) ^ (Fintype.card V) =
          (rLog n : ℝ) ^ (2 * Fintype.card V) := by
        rw [← pow_add, two_mul]
      have h12 : ((subgraphInterval A GA).card : ℝ) * ((subgraphInterval GA GAv).card : ℝ) ≤
          ((allSubgraphs G).card : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hI1 hI2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hr12 : (rLog n : ℝ) ^ (subgraphVertsFinset GA).card *
            (rLog n : ℝ) ^ (subgraphVertsFinset GAv).card ≤
          (rLog n : ℝ) ^ (2 * Fintype.card V) := by
        rw [← hmul_eq]
        exact mul_le_mul hr1 hr2 (by positivity) (by positivity)
      have hprod_le := mul_le_mul h12 hr12 (by positivity) (by positivity)
      linarith
    calc ((extendingValues X hAU 𝒜 hvU).card : ℝ)
        ≤ ((extensions X hA_GAv 𝒜).card : ℝ) := by exact_mod_cast hcard_val_le
      _ ≤ ∑ γ ∈ extensions X hA_GA 𝒜, ((extensions X hGA_GAv γ).card : ℝ) := by
          exact_mod_cast hpart_le
      _ ≤ ∑ _γ ∈ extensions X hA_GA 𝒜,
            pairB GA GAv * (n : ℝ) ^ (deltaStar Δ U Av - deltaStar Δ U A) :=
          Finset.sum_le_sum h2
      _ = ((extensions X hA_GA 𝒜).card : ℝ) *
            (pairB GA GAv * (n : ℝ) ^ (deltaStar Δ U Av - deltaStar Δ U A)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ pairB A GA * (pairB GA GAv * (n : ℝ) ^ (deltaStar Δ U Av - deltaStar Δ U A)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (pairB A GA * pairB GA GAv) * (n : ℝ) ^ (deltaStar Δ U Av - deltaStar Δ U A) := by
          ring
      _ ≤ goodBound G n * (n : ℝ) ^ (deltaStar Δ U Av - deltaStar Δ U A) :=
          mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hn_pos.le _)
  -- Step 2: Union bound over all pairs `p ∈ allSubgraphs G ×ˢ allSubgraphs G` and `φ`.
  let allPairs : Finset (G.Subgraph × G.Subgraph) := allSubgraphs G ×ˢ allSubgraphs G
  have hsub_union :
      @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
          ¬ IsGoodGraph Δ n (goodBound G n) X) (Classical.decPred _) Finset.univ ⊆
        allPairs.biUnion fun p =>
          @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n => BadPair p X)
            (Classical.decPred _) Finset.univ := by
    intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hnot
    refine hX (hgood_of_nobad X fun p hbad => ?_)
    exact hnot p ⟨Finset.mem_product.mpr ⟨mem_allSubgraphs p.1, mem_allSubgraphs p.2⟩, hbad⟩
  have hpair_prob : ∀ p : G.Subgraph × G.Subgraph,
      ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n => BadPair p X)
          (Classical.decPred _) Finset.univ,
        (thresholdRandomGraph G Δ n hn X).toReal ≤
      ((n : ℝ) ^ (Fintype.card V)) * (1 / 2 : ℝ) ^ (rLog n) := by
    rintro ⟨H₁, H₂⟩
    by_cases h12 : H₁ ≤ H₂
    · have hsub_φ :
          @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n => BadPair (H₁, H₂) X)
              (Classical.decPred _) Finset.univ ⊆
            Finset.univ.biUnion fun φ : SubAssignment Δ n H₁ =>
              @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
                pairB H₁ H₂ * (n : ℝ) ^ (Δ.delta H₂ - deltaStar Δ H₂ H₁) ≤
                  ((extensions X h12 φ).card : ℝ)) (Classical.decPred _) Finset.univ := by
        intro X hX
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
        obtain ⟨_, φ, hφ⟩ := hX
        exact Finset.mem_biUnion.mpr ⟨φ, Finset.mem_univ φ,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hφ⟩
      have hcard_sub : (Fintype.card (SubAssignment Δ n H₁) : ℝ) ≤ (n : ℝ) ^ (Fintype.card V) := by
        rw [Fintype.card_pi, Nat.cast_prod]
        calc ∏ u : subgraphVertsFinset H₁, ((Fintype.card (Fin (partSize Δ n u.1))) : ℝ)
            = ∏ u : subgraphVertsFinset H₁, (partSize Δ n u.1 : ℝ) := by
              refine Finset.prod_congr rfl fun u _ => by rw [Fintype.card_fin]
          _ ≤ ∏ _u : subgraphVertsFinset H₁, (n : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun u _ => ?_
              exact (partSize_le_rpow Δ n u.1).trans
                ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Δ.α_le_one u.1)).trans_eq
                  (Real.rpow_one _))
          _ = (n : ℝ) ^ (subgraphVertsFinset H₁).card := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          _ ≤ (n : ℝ) ^ (Fintype.card V) :=
              pow_le_pow_right₀ (by exact_mod_cast hn) (Finset.card_le_univ _)
      calc ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n => BadPair (H₁, H₂) X)
              (Classical.decPred _) Finset.univ,
              (thresholdRandomGraph G Δ n hn X).toReal
          ≤ ∑ X ∈ Finset.univ.biUnion (fun φ : SubAssignment Δ n H₁ =>
              @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
                pairB H₁ H₂ * (n : ℝ) ^ (Δ.delta H₂ - deltaStar Δ H₂ H₁) ≤
                  ((extensions X h12 φ).card : ℝ)) (Classical.decPred _) Finset.univ),
              (thresholdRandomGraph G Δ n hn X).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_φ (fun _ _ _ => ENNReal.toReal_nonneg)
        _ ≤ ∑ φ : SubAssignment Δ n H₁,
              ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
                pairB H₁ H₂ * (n : ℝ) ^ (Δ.delta H₂ - deltaStar Δ H₂ H₁) ≤
                  ((extensions X h12 φ).card : ℝ)) (Classical.decPred _) Finset.univ,
              (thresholdRandomGraph G Δ n hn X).toReal :=
            sum_biUnion_le _ _ _ (fun _ => ENNReal.toReal_nonneg)
        _ ≤ ∑ _φ : SubAssignment Δ n H₁, (1 / 2 : ℝ) ^ (rLog n) :=
            Finset.sum_le_sum fun φ _ => prob_extensions_ge_le Δ n hn h12 φ (rLog n) (one_le_rLog n)
        _ = (Fintype.card (SubAssignment Δ n H₁) : ℝ) * (1 / 2 : ℝ) ^ (rLog n) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (Fintype.card V) * (1 / 2 : ℝ) ^ (rLog n) :=
            mul_le_mul_of_nonneg_right hcard_sub (by positivity)
    · have hemp : @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n => BadPair (H₁, H₂) X)
          (Classical.decPred _) Finset.univ = ∅ := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h, _⟩; exact h12 h
      rw [hemp, Finset.sum_empty]
      positivity
  calc ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
          ¬ IsGoodGraph Δ n (goodBound G n) X) (Classical.decPred _) Finset.univ,
          (thresholdRandomGraph G Δ n hn X).toReal
      ≤ ∑ X ∈ allPairs.biUnion (fun p =>
          @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n => BadPair p X)
            (Classical.decPred _) Finset.univ),
          (thresholdRandomGraph G Δ n hn X).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ => ENNReal.toReal_nonneg)
    _ ≤ ∑ p ∈ allPairs,
          ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n => BadPair p X)
            (Classical.decPred _) Finset.univ,
          (thresholdRandomGraph G Δ n hn X).toReal :=
        sum_biUnion_le _ _ _ (fun _ => ENNReal.toReal_nonneg)
    _ ≤ ∑ _p ∈ allPairs, ((n : ℝ) ^ (Fintype.card V)) * (1 / 2 : ℝ) ^ (rLog n) :=
        Finset.sum_le_sum fun p _ => hpair_prob p
    _ = (((allSubgraphs G).card : ℝ) ^ 2) * ((n : ℝ) ^ (Fintype.card V)) *
          (1 / 2 : ℝ) ^ (rLog n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp only [allPairs]
        rw [Finset.card_product]
        push_cast; ring

/-- **Theorem 6.3 (`w.h.p.` form)**: for every `s : ℕ`, there exists `N₀ ≥ 2` such that for all
`n ≥ N₀`, the probability that `X_{Δ,n}` fails to be `goodBound G n`-good is at most `n^{-s}`. -/
theorem theorem_6_3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (s : ℕ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ (hn : 1 ≤ n),
      ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
          ¬ IsGoodGraph Δ n (goodBound G n) X) (Classical.decPred _) Finset.univ,
        (thresholdRandomGraph G Δ n hn X).toReal ≤ (n : ℝ) ^ (-(s : ℝ)) := by
  classical
  let C : ℝ := ((allSubgraphs G).card : ℝ) ^ 2
  obtain ⟨N₀, hN2, hN⟩ := half_pow_rLog_eventually_le C (by positivity) (s + Fintype.card V)
  refine ⟨N₀, hN2, fun n hn hn1 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := prob_not_isGoodGraph_le Δ n hn1
  have h2 := hN n hn
  calc ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
            ¬ IsGoodGraph Δ n (goodBound G n) X) (Classical.decPred _) Finset.univ,
          (thresholdRandomGraph G Δ n hn1 X).toReal
      ≤ (C * (1 / 2 : ℝ) ^ (rLog n)) * ((n : ℝ) ^ (Fintype.card V)) := by
        dsimp only [C]; linarith [h1]
    _ ≤ (n : ℝ) ^ (-((s + Fintype.card V : ℕ) : ℝ)) * ((n : ℝ) ^ (Fintype.card V)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (n : ℝ) ^ (-(s : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring

end GoodGraphAndTheorem63

end

end Papers.lipics_ipec_2019_24
