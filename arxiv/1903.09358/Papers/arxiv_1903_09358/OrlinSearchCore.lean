module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.OrlinAugBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orlin Hungarian Search Invariants and Acyclic Path Extraction (Section 4.2)

Provides the shared combinatorial invariant `OrlinStateInv`, priority-relaxation search-tree
invariant `OrlinSearchInv`, dual-update preservation, and acyclic augmenting-path extraction
(preserving Lemma 4.1 `lemma_supp_acyclic`) used by both the star-BCP implementation
(`OrlinStar.lean`, for `r ≤ √n`) and the single-BCP implementation (`Transportation.lean`, for
`r > √n`).

## Main definitions

* `orlinAliveB`: alive demand vertices `{ b | demandB b ≤ -(3 / 4) * Δ }`.
* `OrlinStateInv`: state invariant maintained across all augmentations, contractions, and scales.
* `OrlinSearchInv`: invariant of the Hungarian search forest `X`, `E_new`, `πA`, `πB`, `globalShift`
  with priority relaxation of all edges in `F = F_C ∪ orlinSupp f`.

## Main results

* `orlinSearchInv_init`: initializes the search from the `F`-closure of active excess supernodes.
* `orlinSearchInv_step`: advances the search along a min-reduced-cost forward arc `(a₀, b₀)`
  while preserving `IsZeroOptimal` and acyclicity of `F ∪ E_new`.
* `orlinSearchInv_extract_path`: extracts a simple admissible `IsContractedAugPath` whose
  augmentation preserves `OrlinStateInv` (including acyclicity of `F_C ∪ orlinSupp f'`).
* `orlinStateInv_scale_half`, `orlinStateInv_scale_aggressive`, `orlinStateInv_contract_many`:
  preservation of `OrlinStateInv` across scale lowering and batch edge contraction.
-/

namespace Papers.arxiv_1903_09358

public section

variable {r n : ℕ}

/-! ### Alive Demand Vertices and Orlin State Invariant -/

/-- Set of alive demand vertices at scale `Δ`: those with `demandB b ≤ -(3 / 4) * Δ`.
Since `Δ` only decreases across scales, `orlinAliveB sd Δ` only grows, so no alive vertex ever
becomes dead again (`main.tex:1207-1210`). -/
noncomputable def orlinAliveB (sd : SupplyDemand (Fin r) (Fin n)) (Δ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun b => (sd.demandB b : ℝ) ≤ -(3 / 4 : ℝ) * Δ

theorem mem_aliveB {sd : SupplyDemand (Fin r) (Fin n)} {Δ : ℝ} {b : Fin n} :
    b ∈ orlinAliveB sd Δ ↔ (sd.demandB b : ℝ) ≤ -(3 / 4 : ℝ) * Δ := by
  unfold orlinAliveB; simp

theorem aliveB_mono {sd : SupplyDemand (Fin r) (Fin n)} {Δ₁ Δ₂ : ℝ} (h : Δ₂ ≤ Δ₁) :
    orlinAliveB sd Δ₁ ⊆ orlinAliveB sd Δ₂ := fun b hb => by
  rw [mem_aliveB] at hb ⊢; linarith

/-- Active excess supernodes at scale `Δ`: `orlinSetImb sd f z ≥ (3 / 4) * Δ`. -/
noncomputable def activeExcessSuper (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ) :
    Finset (Finset (Fin r ⊕ Fin n)) :=
  (bipComps F_C).filter fun z => (3 / 4 : ℝ) * Δ ≤ orlinSetImb sd f z

/-- Active deficit supernodes at scale `Δ`: `orlinSetImb sd f z ≤ -(3 / 4) * Δ`. -/
noncomputable def activeDeficitSuper (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ) :
    Finset (Finset (Fin r ⊕ Fin n)) :=
  (bipComps F_C).filter fun z => orlinSetImb sd f z ≤ -(3 / 4 : ℝ) * Δ

theorem mem_activeExcessSuper {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)}
    {f : Fin r → Fin n → ℝ} {Δ : ℝ} {z : Finset (Fin r ⊕ Fin n)} :
    z ∈ activeExcessSuper sd F_C f Δ ↔
      z ∈ bipComps F_C ∧ (3 / 4 : ℝ) * Δ ≤ orlinSetImb sd f z := by
  unfold activeExcessSuper; simp

theorem mem_activeDeficitSuper {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)}
    {f : Fin r → Fin n → ℝ} {Δ : ℝ} {z : Finset (Fin r ⊕ Fin n)} :
    z ∈ activeDeficitSuper sd F_C f Δ ↔
      z ∈ bipComps F_C ∧ orlinSetImb sd f z ≤ -(3 / 4 : ℝ) * Δ := by
  unfold activeDeficitSuper; simp

/-- Full state invariant maintained across Orlin augmentations, contractions, and scale updates. -/
structure OrlinStateInv (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ)
    (πA : Fin r → ℝ) (πB : Fin n → ℝ) (Δ globalShift : ℝ) : Prop where
  pos_Δ : 0 < Δ
  nn_f : ∀ a b, 0 ≤ f a b
  int_f : ∃ k : Fin r → Fin n → ℕ, ∀ a b, f a b = (k a b : ℝ) * Δ
  zero_C : ∀ e ∈ F_C, f e.1 e.2 = 0
  acyc : (bipGraph (F_C ∪ orlinSupp f)).IsAcyclic
  opt : IsZeroOptimal c f F_C πA πB
  alive_supp : ∀ e ∈ F_C ∪ orlinSupp f, e.2 ∈ orlinAliveB sd Δ
  potA_le : ∀ a, πA a ≤ globalShift
  dead_potB : ∀ b, b ∉ orlinAliveB sd Δ → πB b = globalShift

theorem orlinStateInv_init {c : Fin r × Fin n → ℝ} (hc : ∀ e, 0 ≤ c e)
    (sd : SupplyDemand (Fin r) (Fin n)) (hr : 0 < r) :
    OrlinStateInv c sd ∅ (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
      (∑ a : Fin r, (sd.supplyA a : ℝ)) 0 := by
  have hpos : 0 < ∑ a : Fin r, (sd.supplyA a : ℝ) := by
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun a _ => by exact_mod_cast sd.supplyA_pos a) hne
  have hsupp0 : orlinSupp (fun (_ : Fin r) (_ : Fin n) => (0 : ℝ)) = ∅ := by
    ext ⟨a, b⟩; simp [mem_orlinSupp]
  refine ⟨hpos, fun _ _ => le_rfl, ⟨fun _ _ => 0, fun _ _ => by simp⟩,
    fun _ h => by simp at h, ?_, ⟨fun a b => by simpa using hc (a, b), fun a b h => by
      rcases h with h1 | h2
      · linarith
      · simp at h2⟩, ?_, fun _ => le_rfl, fun _ _ => rfl⟩
  · rw [hsupp0, Finset.empty_union]; exact isAcyclic_bipGraph_empty
  · rw [hsupp0, Finset.empty_union]; intro e he; simp at he

/-! ### Supernode Shortcut Lemma -/

/-- Any supernode chain `IsSuperChain F_C zS P zT` can be shortcut to a simple supernode chain
`P'` using a subset of arcs of `P`. -/
theorem superChain_shortcut {F_C : Finset (Fin r × Fin n)} :
    ∀ (m : ℕ) (zS zT : Finset (Fin r ⊕ Fin n)) (P : List (OrlinArc r n)),
      P.length ≤ m → IsSuperChain F_C zS P zT →
      ∃ P' : List (OrlinArc r n),
        IsSuperChain F_C zS P' zT ∧ (superChain F_C zS P').Nodup ∧ ∀ e ∈ P', e ∈ P := by
  intro m
  induction m with
  | zero =>
    intro zS zT P hlen hch
    cases P with
    | nil => exact ⟨[], hch, by simp [superChain_nil], fun _ h => h⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro zS zT P hlen hch
    cases P with
    | nil => exact ⟨[], hch, by simp [superChain_nil], fun _ h => h⟩
    | cons e rest =>
      obtain ⟨ht, hrest⟩ := (isSuperChain_cons_iff _ _ _ _ _).mp hch
      obtain ⟨Q, hQch, hQnd, hQsub⟩ :=
        ih (bipComp F_C e.head) zT rest (by simp at hlen; omega) hrest
      by_cases hmem : zS ∈ superChain F_C (bipComp F_C e.head) Q
      · -- Extract the suffix of `Q` starting at the occurrence of `zS`.
        suffices hex : ∀ (z₁ : Finset (Fin r ⊕ Fin n)) (R : List (OrlinArc r n)),
            IsSuperChain F_C z₁ R zT → (superChain F_C z₁ R).Nodup →
            zS ∈ superChain F_C z₁ R →
            ∃ R' : List (OrlinArc r n),
              IsSuperChain F_C zS R' zT ∧ (superChain F_C zS R').Nodup ∧ ∀ x ∈ R', x ∈ R by
          obtain ⟨Q', h1, h2, h3⟩ := hex (bipComp F_C e.head) Q hQch hQnd hmem
          exact ⟨Q', h1, h2, fun x hx => List.mem_cons_of_mem e (hQsub x (h3 x hx))⟩
        intro z₁ R
        induction R generalizing z₁ with
        | nil =>
          intro hRch hRnd hRm
          rw [superChain_nil] at hRm
          simp only [List.mem_singleton] at hRm
          subst hRm
          exact ⟨[], hRch, hRnd, fun _ h => h⟩
        | cons e' R' ihR =>
          intro hRch hRnd hRm
          rw [superChain_cons] at hRm hRnd
          rcases List.mem_cons.mp hRm with rfl | htail
          · exact ⟨e' :: R', hRch, by rwa [superChain_cons], fun _ h => h⟩
          · obtain ⟨_, hR'ch⟩ := (isSuperChain_cons_iff _ _ _ _ _).mp hRch
            have hR'nd : (superChain F_C (bipComp F_C e'.head) R').Nodup :=
              (List.nodup_cons.mp hRnd).2
            obtain ⟨R'', h1, h2, h3⟩ := ihR (bipComp F_C e'.head) hR'ch hR'nd htail
            exact ⟨R'', h1, h2, fun x hx => List.mem_cons_of_mem e' (h3 x hx)⟩
      · refine ⟨e :: Q, (isSuperChain_cons_iff _ _ _ _ _).mpr ⟨ht, hQch⟩, ?_, fun x hx => ?_⟩
        · rw [superChain_cons, List.nodup_cons]
          exact ⟨hmem, hQnd⟩
        · rcases List.mem_cons.mp hx with rfl | hxQ
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem e (hQsub x hxQ)

/-- A simple supernode chain automatically has distinct underlying edges
`(P.map OrlinArc.edge).Nodup`. -/
theorem nodup_edges_of_nodup_super {F_C : Finset (Fin r × Fin n)}
    {zS zT : Finset (Fin r ⊕ Fin n)} {P : List (OrlinArc r n)}
    (hch : IsSuperChain F_C zS P zT) (hnd : (superChain F_C zS P).Nodup) :
    (P.map OrlinArc.edge).Nodup := by
  induction P generalizing zS with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨ht, hrest⟩ := (isSuperChain_cons_iff _ _ _ _ _).mp hch
    rw [superChain_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hrest hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨e', he'_mem, he'_eq⟩
    have hmem_both : ∀ (z₁ : Finset (Fin r ⊕ Fin n)) (Q : List (OrlinArc r n)),
        IsSuperChain F_C z₁ Q zT → ∀ x ∈ Q,
          bipComp F_C x.tail ∈ superChain F_C z₁ Q ∧ bipComp F_C x.head ∈ superChain F_C z₁ Q := by
      intro z₁ Q
      induction Q generalizing z₁ with
      | nil => intro _ _ hx; simp at hx
      | cons y Q' ihQ =>
        intro hQ x hx
        obtain ⟨hyt, hyrest⟩ := (isSuperChain_cons_iff _ _ _ _ _).mp hQ
        rw [superChain_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hyt]
          refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ ?_⟩
          cases Q' with
          | nil => rw [superChain_nil]; exact List.mem_cons_self
          | cons _ _ => rw [superChain_cons]; exact List.mem_cons_self
        · obtain ⟨h1, h2⟩ := ihQ (bipComp F_C y.head) hyrest x hx'
          exact ⟨List.mem_cons_of_mem z₁ h1, List.mem_cons_of_mem z₁ h2⟩
    obtain ⟨he't, he'h⟩ := hmem_both (bipComp F_C e.head) rest hrest e' he'_mem
    -- Since `e'.edge = e.edge`, `{e'.tail, e'.head} = {e.tail, e.head}`, so `e.tail` matches one!
    have htail_in : zS ∈ superChain F_C (bipComp F_C e.head) rest := by
      rw [← ht]
      cases e <;> cases e'
      · simp only [OrlinArc.edge_fwd] at he'_eq
        simp only [OrlinArc.tail_fwd] at he't ⊢
        rcases Prod.mk.inj he'_eq with ⟨rfl, rfl⟩; exact he't
      · simp only [OrlinArc.edge_fwd, OrlinArc.edge_bwd] at he'_eq
        simp only [OrlinArc.head_bwd] at he'h
        simp only [OrlinArc.tail_fwd]
        rcases Prod.mk.inj he'_eq with ⟨rfl, rfl⟩; exact he'h
      · simp only [OrlinArc.edge_bwd, OrlinArc.edge_fwd] at he'_eq
        simp only [OrlinArc.head_fwd] at he'h
        simp only [OrlinArc.tail_bwd]
        rcases Prod.mk.inj he'_eq with ⟨rfl, rfl⟩; exact he'h
      · simp only [OrlinArc.edge_bwd] at he'_eq
        simp only [OrlinArc.tail_bwd] at he't ⊢
        rcases Prod.mk.inj he'_eq with ⟨rfl, rfl⟩; exact he't
    exact hnd.1 htail_in

/-! ### Projection of `F`-Walks into Residual Arc Lists -/

private theorem walk_in_F_to_arcs {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    (hzero : ∀ e ∈ F_C, f e.1 e.2 = 0) :
    ∀ {u v : Fin r ⊕ Fin n}, (bipGraph (F_C ∪ orlinSupp f)).Walk u v →
      ∃ P : List (OrlinArc r n),
        IsSuperChain F_C (bipComp F_C u) P (bipComp F_C v) ∧
        (∀ e ∈ P, e.edge ∈ orlinSupp f ∧ e.edge ∉ F_C) := by
  intro u v w
  induction w with
  | nil => exact ⟨[], (isSuperChain_nil_iff _ _ _).mpr rfl, fun _ h => by simp at h⟩
  | @cons x y z hxy w' ih =>
    obtain ⟨Q, hQch, hQin⟩ := ih
    rw [bipGraph_adj_iff_mem] at hxy
    rcases hxy with ⟨a, b, rfl, rfl, hm⟩ | ⟨a, b, rfl, rfl, hm⟩
    · rcases Finset.mem_union.mp hm with hC | hS
      · have hEq : bipComp F_C (.inl a) = bipComp F_C (.inr b) :=
          bipComp_eq_iff.mpr (SimpleGraph.Adj.reachable (bipGraph_adj_inl_inr.mpr hC))
        exact ⟨Q, hEq ▸ hQch, hQin⟩
      · have hnotC : (a, b) ∉ F_C := fun hC => by
          have h0 := hzero (a, b) hC
          have hpos := mem_orlinSupp.mp hS
          linarith
        exact ⟨.fwd a b :: Q, (isSuperChain_cons_iff _ _ _ _ _).mpr ⟨rfl, hQch⟩, fun e he => by
          rcases List.mem_cons.mp he with rfl | heQ
          · exact ⟨hS, hnotC⟩
          · exact hQin e heQ⟩
    · rcases Finset.mem_union.mp hm with hC | hS
      · have hEq : bipComp F_C (.inr b) = bipComp F_C (.inl a) :=
          bipComp_eq_iff.mpr (SimpleGraph.Adj.reachable (bipGraph_adj_inr_inl.mpr hC))
        exact ⟨Q, hEq ▸ hQch, hQin⟩
      · have hnotC : (a, b) ∉ F_C := fun hC => by
          have h0 := hzero (a, b) hC
          have hpos := mem_orlinSupp.mp hS
          linarith
        exact ⟨.bwd a b :: Q, (isSuperChain_cons_iff _ _ _ _ _).mpr ⟨rfl, hQch⟩, fun e he => by
          rcases List.mem_cons.mp he with rfl | heQ
          · exact ⟨hS, hnotC⟩
          · exact hQin e heQ⟩

private theorem isSuperChain_append {F_C : Finset (Fin r × Fin n)}
    {z₁ z₂ z₃ : Finset (Fin r ⊕ Fin n)} {P Q : List (OrlinArc r n)}
    (h1 : IsSuperChain F_C z₁ P z₂) (h2 : IsSuperChain F_C z₂ Q z₃) :
    IsSuperChain F_C z₁ (P ++ Q) z₃ := by
  induction P generalizing z₁ with
  | nil => rw [(isSuperChain_nil_iff _ _ _).mp h1]; exact h2
  | cons e rest ih =>
    obtain ⟨ht, hrest⟩ := (isSuperChain_cons_iff _ _ _ _ _).mp h1
    exact (isSuperChain_cons_iff _ _ _ _ _).mpr ⟨ht, ih hrest⟩

/-! ### Hungarian Search Forest Invariant (Priority Relaxation of `F`) -/

/-- Reachability witness from an active excess supernode to `v` using `orlinSupp f` (either
direction) and `E_new` (forward only). -/
def HasAugTrail (sd : SupplyDemand (Fin r) (Fin n)) (F_C : Finset (Fin r × Fin n))
    (f : Fin r → Fin n → ℝ) (E_new : Finset (Fin r × Fin n)) (Δ : ℝ) (v : Fin r ⊕ Fin n) : Prop :=
  ∃ zS ∈ activeExcessSuper sd F_C f Δ, ∃ P : List (OrlinArc r n),
    IsSuperChain F_C zS P (bipComp F_C v) ∧
    (∀ e ∈ P, e.edge ∉ F_C) ∧
    (∀ a b, .fwd a b ∈ P → (a, b) ∈ orlinSupp f ∨ (a, b) ∈ E_new) ∧
    (∀ a b, .bwd a b ∈ P → (a, b) ∈ orlinSupp f)

/-- Invariant of the Hungarian search forest (`X`, `E_new`, `πA`, `πB`, `globalShift`) over a fixed
flow state `(F_C, f, Δ)` with priority relaxation of all edges in `F = F_C ∪ orlinSupp f`. -/
structure OrlinSearchInv (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ)
    (X : Finset (Fin r ⊕ Fin n)) (E_new : Finset (Fin r × Fin n))
    (πA : Fin r → ℝ) (πB : Fin n → ℝ) (globalShift : ℝ) : Prop where
  state : OrlinStateInv c sd F_C f πA πB Δ globalShift
  X_closed_F : ∀ u ∈ X, ∀ v, (bipGraph (F_C ∪ orlinSupp f)).Adj u v → v ∈ X
  X_has_excess : ∀ z ∈ activeExcessSuper sd F_C f Δ, z ⊆ X
  X_trail : ∀ v ∈ X, HasAugTrail sd F_C f E_new Δ v
  E_new_in_X : ∀ e ∈ E_new, (.inl e.1 : Fin r ⊕ Fin n) ∈ X ∧ (.inr e.2 : Fin r ⊕ Fin n) ∈ X
  E_new_disj : Disjoint (F_C ∪ orlinSupp f) E_new
  E_new_acyc : (bipGraph ((F_C ∪ orlinSupp f) ∪ E_new)).IsAcyclic
  E_new_adm : ∀ e ∈ E_new, c e - πA e.1 + πB e.2 = 0
  E_new_alive : ∀ e ∈ E_new, e.2 ∈ orlinAliveB sd Δ

/-- `A`-side vertices currently in `X`. -/
def searchXA (X : Finset (Fin r ⊕ Fin n)) : Finset (Fin r) :=
  Finset.univ.filter fun a => (.inl a : Fin r ⊕ Fin n) ∈ X

/-- `B`-side vertices currently in `X`. -/
def searchXB (X : Finset (Fin r ⊕ Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b => (.inr b : Fin r ⊕ Fin n) ∈ X

@[simp]
theorem mem_searchXA {X : Finset (Fin r ⊕ Fin n)} {a : Fin r} :
    a ∈ searchXA X ↔ (.inl a : Fin r ⊕ Fin n) ∈ X := by
  unfold searchXA; simp

@[simp]
theorem mem_searchXB {X : Finset (Fin r ⊕ Fin n)} {b : Fin n} :
    b ∈ searchXB X ↔ (.inr b : Fin r ⊕ Fin n) ∈ X := by
  unfold searchXB; simp

/-- Initial visited set `X_0`: the `F`-closure of all active excess supernodes. -/
noncomputable def initSearchX (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ) (Δ : ℝ) : Finset (Fin r ⊕ Fin n) :=
  have := Classical.decPred fun v : Fin r ⊕ Fin n =>
    ∃ u : Fin r ⊕ Fin n, bipComp F_C u ∈ activeExcessSuper sd F_C f Δ ∧
      (bipGraph (F_C ∪ orlinSupp f)).Reachable u v
  Finset.univ.filter fun v =>
    ∃ u : Fin r ⊕ Fin n, bipComp F_C u ∈ activeExcessSuper sd F_C f Δ ∧
      (bipGraph (F_C ∪ orlinSupp f)).Reachable u v

theorem mem_initSearchX {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ} {v : Fin r ⊕ Fin n} :
    v ∈ initSearchX sd F_C f Δ ↔
      ∃ u : Fin r ⊕ Fin n, bipComp F_C u ∈ activeExcessSuper sd F_C f Δ ∧
        (bipGraph (F_C ∪ orlinSupp f)).Reachable u v := by
  classical
  unfold initSearchX
  simp

theorem orlinSearchInv_init {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {Δ globalShift : ℝ}
    (hst : OrlinStateInv c sd F_C f πA πB Δ globalShift) :
    OrlinSearchInv c sd F_C f Δ (initSearchX sd F_C f Δ) ∅ πA πB globalShift := by
  refine ⟨hst, ?_, ?_, ?_, fun _ h => by simp at h, Finset.disjoint_empty_right _,
    by simpa using hst.acyc, fun _ h => by simp at h, fun _ h => by simp at h⟩
  · intro u hu v huv
    simp only [initSearchX, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with ⟨u₀, hu₀, hreach⟩
    exact ⟨u₀, hu₀, hreach.trans (SimpleGraph.Adj.reachable huv)⟩
  · intro z hz v hv
    simp only [initSearchX, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases mem_bipComps.mp (mem_activeExcessSuper.mp hz).1 with ⟨u₀, rfl⟩
    have hEq : bipComp F_C v = bipComp F_C u₀ := bipComp_eq_of_mem hv
    exact ⟨v, hEq ▸ hz, .rfl⟩
  · intro v hv
    simp only [initSearchX, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨u₀, hu₀, ⟨w⟩⟩
    obtain ⟨P, hPch, hPin⟩ := walk_in_F_to_arcs hst.zero_C w
    exact ⟨bipComp F_C u₀, hu₀, P, hPch, fun e he => (hPin e he).2,
      fun a b h => Or.inl (hPin (.fwd a b) h).1, fun a b h => (hPin (.bwd a b) h).1⟩

/-- If there is an active excess supernode, then `searchXA X` is nonempty. -/
theorem searchXA_nonempty_of_excess {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {X : Finset (Fin r ⊕ Fin n)} {E_new : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {globalShift : ℝ}
    (hinv : OrlinSearchInv c sd F_C f Δ X E_new πA πB globalShift)
    (hex : (activeExcessSuper sd F_C f Δ).Nonempty) :
    (searchXA X).Nonempty := by
  obtain ⟨zS, hzS⟩ := hex
  have hzS_mem := (mem_activeExcessSuper.mp hzS).1
  have hzS_act := (mem_activeExcessSuper.mp hzS).2
  have hsub := hinv.X_has_excess zS hzS
  by_cases ha : ∃ a : Fin r, (.inl a : Fin r ⊕ Fin n) ∈ zS
  · rcases ha with ⟨a, ha⟩
    exact ⟨a, mem_searchXA.mpr (hsub ha)⟩
  · push Not at ha
    rcases mem_bipComps.mp hzS_mem with ⟨v₀, rfl⟩
    cases v₀ with
    | inl a => exact absurd (mem_bipComp_self F_C (.inl a)) (ha a)
    | inr b =>
      -- `bipComp F_C (.inr b)` contains no `inl` vertex, so it must be `{.inr b}`.
      have hsing : bipComp F_C (.inr b) = {.inr b} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hw
          rcases mem_bipComp.mp hw with ⟨p⟩
          cases p with
          | nil => rfl
          | @cons _ y _ hby _ =>
            rw [bipGraph_adj_iff_mem] at hby
            rcases hby with ⟨_, _, h1, _, _⟩ | ⟨a, b', h1, rfl, hC⟩
            · cases h1
            · cases h1
              exact absurd (mem_bipComp.mpr (SimpleGraph.Adj.reachable
                (bipGraph_adj_inr_inl.mpr hC))) (ha a)
        · rintro rfl; exact mem_bipComp_self F_C (.inr b)
      rw [hsing, orlinSetImb_eq_sum, Finset.sum_singleton, orlinVertImb_inr] at hzS_act
      have hpos_sum : 0 < ∑ a : Fin r, f a b := by
        have hneg : (sd.demandB b : ℝ) < 0 := by exact_mod_cast sd.demandB_neg b
        have hΔ := hinv.state.pos_Δ
        linarith
      have hex_a : ∃ a : Fin r, 0 < f a b := by
        by_contra hno; push Not at hno
        have h0 : ∑ a : Fin r, f a b ≤ 0 := Finset.sum_nonpos fun a _ => hno a
        linarith
      rcases hex_a with ⟨a, hpos⟩
      have hadj : (bipGraph (F_C ∪ orlinSupp f)).Adj (.inr b) (.inl a) :=
        bipGraph_adj_inr_inl.mpr (Finset.mem_union_right F_C (mem_orlinSupp.mpr hpos))
      have hb_in : (.inr b : Fin r ⊕ Fin n) ∈ X := hsub (mem_bipComp_self F_C (.inr b))
      exact ⟨a, mem_searchXA.mpr (hinv.X_closed_F _ hb_in _ hadj)⟩

/-- If there is an active deficit supernode disjoint from `X`, then `orlinAliveB sd Δ \ searchXB X`
is nonempty. -/
theorem aliveB_sdiff_searchXB_nonempty_of_deficit {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {Δ : ℝ} {X : Finset (Fin r ⊕ Fin n)} {E_new : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {globalShift : ℝ}
    (hinv : OrlinSearchInv c sd F_C f Δ X E_new πA πB globalShift)
    (hdef : ∃ zT ∈ activeDeficitSuper sd F_C f Δ, Disjoint zT X) :
    (orlinAliveB sd Δ \ searchXB X).Nonempty := by
  obtain ⟨zT, hzT, hdisj⟩ := hdef
  have hzT_mem := (mem_activeDeficitSuper.mp hzT).1
  have hzT_act := (mem_activeDeficitSuper.mp hzT).2
  by_cases hb : ∃ b : Fin n, (.inr b : Fin r ⊕ Fin n) ∈ zT
  · rcases hb with ⟨b, hb⟩
    have hb_notX : b ∉ searchXB X := fun hm =>
      Finset.disjoint_left.mp hdisj hb (mem_searchXB.mp hm)
    have hb_alive : b ∈ orlinAliveB sd Δ := by
      by_cases hinc : ∃ a : Fin r, (a, b) ∈ F_C ∪ orlinSupp f
      · rcases hinc with ⟨a, ha⟩
        exact hinv.state.alive_supp (a, b) ha
      · push Not at hinc
        -- `b` has no incident edges in `F_C ∪ orlinSupp f`, so `zT = {.inr b}` and `f _ b = 0`.
        rcases mem_bipComps.mp hzT_mem with ⟨v₀, rfl⟩
        have hEq : bipComp F_C v₀ = bipComp F_C (.inr b) := (bipComp_eq_of_mem hb).symm
        have hsing : bipComp F_C (.inr b) = {.inr b} := by
          ext w
          simp only [Finset.mem_singleton]
          constructor
          · intro hw
            rcases mem_bipComp.mp hw with ⟨p⟩
            cases p with
            | nil => rfl
            | @cons _ y _ hby _ =>
              rw [bipGraph_adj_iff_mem] at hby
              rcases hby with ⟨_, _, h1, _, _⟩ | ⟨a, b', h1, rfl, hC⟩
              · cases h1
              · cases h1
                exact absurd (Finset.mem_union_left _ hC) (hinc a)
          · rintro rfl; exact mem_bipComp_self F_C (.inr b)
        rw [hEq, hsing, orlinSetImb_eq_sum, Finset.sum_singleton, orlinVertImb_inr] at hzT_act
        have hf0 : ∀ a : Fin r, f a b = 0 := fun a => by
          by_contra hne
          have hpos : 0 < f a b := lt_of_le_of_ne (hinv.state.nn_f a b) (Ne.symm hne)
          exact hinc a (Finset.mem_union_right _ (mem_orlinSupp.mpr hpos))
        simp only [hf0, Finset.sum_const_zero, add_zero] at hzT_act
        exact mem_aliveB.mpr hzT_act
    exact ⟨b, Finset.mem_sdiff.mpr ⟨hb_alive, hb_notX⟩⟩
  · push Not at hb
    rcases mem_bipComps.mp hzT_mem with ⟨v₀, rfl⟩
    cases v₀ with
    | inr b => exact absurd (mem_bipComp_self F_C (.inr b)) (hb b)
    | inl a =>
      have hsing : bipComp F_C (.inl a) = {.inl a} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hw
          rcases mem_bipComp.mp hw with ⟨p⟩
          cases p with
          | nil => rfl
          | @cons _ y _ hay _ =>
            rw [bipGraph_adj_iff_mem] at hay
            rcases hay with ⟨a', b, h1, rfl, hC⟩ | ⟨_, _, h1, _, _⟩
            · cases h1
              exact absurd (mem_bipComp.mpr (SimpleGraph.Adj.reachable
                (bipGraph_adj_inl_inr.mpr hC))) (hb b)
            · cases h1
        · rintro rfl; exact mem_bipComp_self F_C (.inl a)
      rw [hsing, orlinSetImb_eq_sum, Finset.sum_singleton, orlinVertImb_inl] at hzT_act
      have hpos_sum : 0 < ∑ b : Fin n, f a b := by
        have hposA : (0 : ℝ) < (sd.supplyA a : ℝ) := by exact_mod_cast sd.supplyA_pos a
        have hΔ := hinv.state.pos_Δ
        linarith
      have hex_b : ∃ b : Fin n, 0 < f a b := by
        by_contra hno; push Not at hno
        have h0 : ∑ b : Fin n, f a b ≤ 0 := Finset.sum_nonpos fun b _ => hno b
        linarith
      rcases hex_b with ⟨b, hpos⟩
      have he_mem : (a, b) ∈ F_C ∪ orlinSupp f :=
        Finset.mem_union_right F_C (mem_orlinSupp.mpr hpos)
      have hb_alive : b ∈ orlinAliveB sd Δ := hinv.state.alive_supp (a, b) he_mem
      have hb_notX : b ∉ searchXB X := by
        intro hm
        have hadj : (bipGraph (F_C ∪ orlinSupp f)).Adj (.inr b) (.inl a) :=
          bipGraph_adj_inr_inl.mpr he_mem
        have ha_inX : (.inl a : Fin r ⊕ Fin n) ∈ X :=
          hinv.X_closed_F _ (mem_searchXB.mp hm) _ hadj
        exact Finset.disjoint_left.mp hdisj (mem_bipComp_self F_C (.inl a)) ha_inX
      exact ⟨b, Finset.mem_sdiff.mpr ⟨hb_alive, hb_notX⟩⟩

/-- Dual shift + forest-growth step along a min-reduced-cost forward arc `(a₀, b₀)` from
`searchXA X` to `orlinAliveB sd Δ \ searchXB X`. -/
theorem orlinSearchInv_step {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {X : Finset (Fin r ⊕ Fin n)} {E_new : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {globalShift : ℝ}
    (hinv : OrlinSearchInv c sd F_C f Δ X E_new πA πB globalShift)
    {a₀ : Fin r} {b₀ : Fin n}
    (ha₀ : a₀ ∈ searchXA X) (hb₀ : b₀ ∈ orlinAliveB sd Δ \ searchXB X)
    (hmin : ∀ a ∈ searchXA X, ∀ b ∈ orlinAliveB sd Δ \ searchXB X,
      c (a₀, b₀) - πA a₀ + πB b₀ ≤ c (a, b) - πA a + πB b) :
    let δ := c (a₀, b₀) - πA a₀ + πB b₀
    let πA' := fun a => if a ∈ searchXA X then πA a + δ else πA a
    let πB' := fun b => if b ∈ searchXB X ∨ b ∉ orlinAliveB sd Δ then πB b + δ else πB b
    let X' := X ∪ bipComp (F_C ∪ orlinSupp f) (.inr b₀)
    let E_new' := insert (a₀, b₀) E_new
    0 ≤ δ ∧
    OrlinSearchInv c sd F_C f Δ X' E_new' πA' πB' (globalShift + δ) := by
  classical
  dsimp only
  set F := F_C ∪ orlinSupp f
  set δ := c (a₀, b₀) - πA a₀ + πB b₀
  set πA' : Fin r → ℝ := fun a => if a ∈ searchXA X then πA a + δ else πA a
  set πB' : Fin n → ℝ := fun b => if b ∈ searchXB X ∨ b ∉ orlinAliveB sd Δ then πB b + δ else πB b
  set X' := X ∪ bipComp F (.inr b₀)
  set E_new' := insert (a₀, b₀) E_new
  have hδ : 0 ≤ δ := hinv.state.opt.1 a₀ b₀
  have hb₀_alive : b₀ ∈ orlinAliveB sd Δ := (Finset.mem_sdiff.mp hb₀).1
  have hb₀_notX : (.inr b₀ : Fin r ⊕ Fin n) ∉ X := fun h =>
    (Finset.mem_sdiff.mp hb₀).2 (mem_searchXB.mpr h)
  have ha₀_inX : (.inl a₀ : Fin r ⊕ Fin n) ∈ X := mem_searchXA.mp ha₀
  -- Every edge of `F` has `a ∈ searchXA X ↔ b ∈ searchXB X`.
  have hF_iff : ∀ a b, (a, b) ∈ F → (a ∈ searchXA X ↔ b ∈ searchXB X) := fun a b hm =>
    ⟨fun ha => mem_searchXB.mpr (hinv.X_closed_F _ (mem_searchXA.mp ha) _
        (bipGraph_adj_inl_inr.mpr hm)),
     fun hb => mem_searchXA.mpr (hinv.X_closed_F _ (mem_searchXB.mp hb) _
        (bipGraph_adj_inr_inl.mpr hm))⟩
  -- `IsZeroOptimal` is preserved by `(πA', πB')`.
  have hopt' : IsZeroOptimal c f F_C πA' πB' := by
    refine ⟨fun a b => ?_, fun a b h => ?_⟩
    · have hnn := hinv.state.opt.1 a b
      by_cases ha : a ∈ searchXA X
      · by_cases hb : b ∈ searchXB X ∨ b ∉ orlinAliveB sd Δ
        · simp only [πA', πB', ha, hb, ↓reduceIte]; linarith
        · push Not at hb
          have hmb : b ∈ orlinAliveB sd Δ \ searchXB X := Finset.mem_sdiff.mpr ⟨hb.2, hb.1⟩
          have hm := hmin a ha b hmb
          simp only [πA', πB', ha, hb.1, hb.2, not_true_eq_false, or_self, ↓reduceIte]
          linarith
      · by_cases hb : b ∈ searchXB X ∨ b ∉ orlinAliveB sd Δ
        · simp only [πA', πB', ha, hb, ↓reduceIte]; linarith
        · simp only [πA', πB', ha, hb, ↓reduceIte]; exact hnn
    · have hmF : (a, b) ∈ F := by
        rcases h with hpos | hC
        · exact Finset.mem_union_right F_C (mem_orlinSupp.mpr hpos)
        · exact Finset.mem_union_left _ hC
      have h0 := hinv.state.opt.2 a b h
      have hbalive : b ∈ orlinAliveB sd Δ := hinv.state.alive_supp (a, b) hmF
      have hiff := hF_iff a b hmF
      by_cases ha : a ∈ searchXA X
      · have hb : b ∈ searchXB X := hiff.mp ha
        simp only [πA', πB', ha, hb, true_or, ↓reduceIte]; linarith
      · have hb : b ∉ searchXB X := fun hb => ha (hiff.mpr hb)
        simp only [πA', πB', ha, hb, hbalive, not_true_eq_false, or_self, ↓reduceIte]; exact h0
  have hst' : OrlinStateInv c sd F_C f πA' πB' Δ (globalShift + δ) :=
    ⟨hinv.state.pos_Δ, hinv.state.nn_f, hinv.state.int_f, hinv.state.zero_C, hinv.state.acyc,
      hopt', hinv.state.alive_supp, fun a => by
        dsimp only [πA']; split_ifs <;> linarith [hinv.state.potA_le a],
      fun b hb => by
        simp only [πB', hb, not_false_eq_true, or_true, ↓reduceIte]
        rw [hinv.state.dead_potB b hb]⟩
  -- `X` is closed under `F ∪ E_new`, so `.inl a₀` and `.inr b₀` are not reachable in `F ∪ E_new`.
  have hX_closed_all : ∀ u ∈ X, ∀ v, (bipGraph (F ∪ E_new)).Adj u v → v ∈ X := by
    intro u hu v huv
    rw [bipGraph_adj_iff_mem] at huv
    rcases huv with ⟨a, b, rfl, rfl, hm⟩ | ⟨a, b, rfl, rfl, hm⟩
    · rcases Finset.mem_union.mp hm with hF | hE
      · exact hinv.X_closed_F _ hu _ (bipGraph_adj_inl_inr.mpr hF)
      · exact (hinv.E_new_in_X (a, b) hE).2
    · rcases Finset.mem_union.mp hm with hF | hE
      · exact hinv.X_closed_F _ hu _ (bipGraph_adj_inr_inl.mpr hF)
      · exact (hinv.E_new_in_X (a, b) hE).1
  have hnot_reach : ¬(bipGraph (F ∪ E_new)).Reachable (.inl a₀) (.inr b₀) := by
    rintro ⟨w⟩
    suffices hstay : ∀ {u v}, (bipGraph (F ∪ E_new)).Walk u v → u ∈ X → v ∈ X from
      hb₀_notX (hstay w ha₀_inX)
    intro u v p
    induction p with
    | nil => intro h; exact h
    | @cons x y z hxy _ ih => intro hx; exact ih (hX_closed_all x hx y hxy)
  have hnot_in_F : (a₀, b₀) ∉ F := fun hm =>
    hb₀_notX (hinv.X_closed_F _ ha₀_inX _ (bipGraph_adj_inl_inr.mpr hm))
  have hacyc' : (bipGraph (F ∪ E_new')).IsAcyclic := by
    have heq : F ∪ E_new' = insert (a₀, b₀) (F ∪ E_new) := by
      ext x; simp only [E_new', Finset.mem_union, Finset.mem_insert]; tauto
    rw [heq]
    exact isAcyclic_bipGraph_insert hinv.E_new_acyc hnot_reach
  have htrail' : ∀ v ∈ X', HasAugTrail sd F_C f E_new' Δ v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvX | hvC
    · obtain ⟨zS, hzS, P, hPch, hPunc, hPfwd, hPbwd⟩ := hinv.X_trail v hvX
      exact ⟨zS, hzS, P, hPch, hPunc,
        fun a b h => (hPfwd a b h).imp id (fun hm => Finset.mem_insert_of_mem hm), hPbwd⟩
    · obtain ⟨zS, hzS, Pa, hPach, hPaunc, hPafwd, hPabwd⟩ := hinv.X_trail (.inl a₀) ha₀_inX
      rcases mem_bipComp.mp hvC with ⟨w⟩
      obtain ⟨Pb, hPbch, hPbin⟩ := walk_in_F_to_arcs hinv.state.zero_C w
      have hnotC : (a₀, b₀) ∉ F_C := fun hC => hnot_in_F (Finset.mem_union_left _ hC)
      refine ⟨zS, hzS, Pa ++ (.fwd a₀ b₀ :: Pb), ?_, ?_, ?_, ?_⟩
      · exact isSuperChain_append hPach ((isSuperChain_cons_iff _ _ _ _ _).mpr ⟨rfl, hPbch⟩)
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hPaunc e h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hnotC
          · exact (hPbin e h3).2
      · intro a b h
        rcases List.mem_append.mp h with h1 | h2
        · exact (hPafwd a b h1).imp id (fun hm => Finset.mem_insert_of_mem hm)
        · rcases List.mem_cons.mp h2 with hEq | h3
          · injection hEq with ha hb; subst ha; subst hb
            exact Or.inr (Finset.mem_insert_self _ _)
          · exact Or.inl (hPbin (.fwd a b) h3).1
      · intro a b h
        rcases List.mem_append.mp h with h1 | h2
        · exact hPabwd a b h1
        · rcases List.mem_cons.mp h2 with hEq | h3
          · cases hEq
          · exact (hPbin (.bwd a b) h3).1
  refine ⟨hδ, ⟨hst', ?_, ?_, htrail', ?_, ?_, hacyc', ?_, ?_⟩⟩
  · intro u hu v huv
    rcases Finset.mem_union.mp hu with huX | huC
    · exact Finset.mem_union_left _ (hinv.X_closed_F u huX v huv)
    · exact Finset.mem_union_right _
        (mem_bipComp.mpr ((mem_bipComp.mp huC).trans (SimpleGraph.Adj.reachable huv)))
  · intro z hz
    exact (hinv.X_has_excess z hz).trans Finset.subset_union_left
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨Finset.mem_union_left _ ha₀_inX, Finset.mem_union_right _ (mem_bipComp_self F _)⟩
    · exact ⟨Finset.mem_union_left _ (hinv.E_new_in_X e he').1,
        Finset.mem_union_left _ (hinv.E_new_in_X e he').2⟩
  · exact Finset.disjoint_insert_right.mpr ⟨hnot_in_F, hinv.E_new_disj⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · have hb₀_not : ¬(b₀ ∈ searchXB X ∨ b₀ ∉ orlinAliveB sd Δ) := by
        push Not; exact ⟨(Finset.mem_sdiff.mp hb₀).2, hb₀_alive⟩
      simp only [πA', πB', ha₀, hb₀_not, ↓reduceIte]; ring
    · have h0 := hinv.E_new_adm e he'
      have ha_in : e.1 ∈ searchXA X := mem_searchXA.mpr (hinv.E_new_in_X e he').1
      have hb_in : e.2 ∈ searchXB X := mem_searchXB.mpr (hinv.E_new_in_X e he').2
      simp only [πA', πB', ha_in, hb_in, true_or, ↓reduceIte]; linarith
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact hb₀_alive
    · exact hinv.E_new_alive e he'

/-- **Acyclic Augmenting-Path Extraction (Preserving Lemma 4.1)**:
Once `X` intersects some active deficit supernode `zT`, extracts a simple admissible augmenting
path `(P, zS, zT)` such that `IsContractedAugPath` holds AND pushing `Δ` along `P` preserves
`OrlinStateInv` (including `(bipGraph (F_C ∪ orlinSupp f')).IsAcyclic`). -/
theorem orlinSearchInv_extract_path {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {X : Finset (Fin r ⊕ Fin n)} {E_new : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {globalShift : ℝ}
    (hinv : OrlinSearchInv c sd F_C f Δ X E_new πA πB globalShift)
    (hhit : ∃ zT ∈ activeDeficitSuper sd F_C f Δ, ∃ v ∈ zT, v ∈ X) :
    ∃ (P : List (OrlinArc r n)) (zS zT : Finset (Fin r ⊕ Fin n)),
      IsContractedAugPath c sd F_C f πA πB Δ P zS zT ∧
      OrlinStateInv c sd F_C (pushPath Δ f P) πA πB Δ globalShift := by
  obtain ⟨zT, hzT, v, hv_zT, hv_X⟩ := hhit
  have hzT_mem := (mem_activeDeficitSuper.mp hzT).1
  have hzT_act := (mem_activeDeficitSuper.mp hzT).2
  have hv_comp : bipComp F_C v = zT := by
    rcases mem_bipComps.mp hzT_mem with ⟨w, rfl⟩
    exact bipComp_eq_of_mem hv_zT
  obtain ⟨zS, hzS, P₀, hP₀ch, hP₀unc, hP₀fwd, hP₀bwd⟩ := hinv.X_trail v hv_X
  rw [hv_comp] at hP₀ch
  obtain ⟨P, hPch, hPnd, hPsub⟩ := superChain_shortcut P₀.length zS zT P₀ le_rfl hP₀ch
  have hP_unc : ∀ e ∈ P, e.edge ∉ F_C := fun e he => hP₀unc e (hPsub e he)
  have hP_in_all : ∀ e ∈ P, e.edge ∈ orlinSupp f ∪ E_new := fun e he => by
    cases e with
    | fwd a b =>
      rcases hP₀fwd a b (hPsub _ he) with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ h2
    | bwd a b => exact Finset.mem_union_left _ (hP₀bwd a b (hPsub _ he))
  have hP_nd_edges : (P.map OrlinArc.edge).Nodup := nodup_edges_of_nodup_super hPch hPnd
  have hP_adm : ∀ e ∈ P, c e.edge - πA e.edge.1 + πB e.edge.2 = 0 := fun e he => by
    rcases Finset.mem_union.mp (hP_in_all e he) with hS | hE
    · exact hinv.state.opt.2 e.edge.1 e.edge.2 (Or.inl (mem_orlinSupp.mp hS))
    · exact hinv.E_new_adm e.edge hE
  have hP_bwd_cap : ∀ a b, .bwd a b ∈ P → Δ ≤ f a b := fun a b hm => by
    have hS : (a, b) ∈ orlinSupp f := hP₀bwd a b (hPsub _ hm)
    have hpos : 0 < f a b := mem_orlinSupp.mp hS
    obtain ⟨k, hk⟩ := hinv.state.int_f
    rw [hk] at hpos ⊢
    have hΔ := hinv.state.pos_Δ
    have hk_pos : 1 ≤ k a b := by
      by_contra h0
      have hk0 : k a b = 0 := by omega
      rw [hk0] at hpos; simp at hpos
    have hkR : (1 : ℝ) ≤ (k a b : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  have haug : IsContractedAugPath c sd F_C f πA πB Δ P zS zT :=
    ⟨(mem_activeExcessSuper.mp hzS).1, hzT_mem, (mem_activeExcessSuper.mp hzS).2, hzT_act,
      hPch, hPnd, hP_nd_edges, hP_unc, hP_adm, hP_bwd_cap⟩
  obtain ⟨hnn', hzero', hint', hopt'⟩ := pushPath_preserves_flow hinv.state.pos_Δ haug
    hinv.state.zero_C hinv.state.int_f hinv.state.opt
  -- Support of `pushPath Δ f P` is contained in `orlinSupp f ∪ E_new`.
  have hsupp_sub : orlinSupp (pushPath Δ f P) ⊆ orlinSupp f ∪ E_new := by
    intro e he
    have hpos : 0 < pushPath Δ f P e.1 e.2 := mem_orlinSupp.mp he
    by_cases hmem : e ∈ P.map OrlinArc.edge
    · rcases List.mem_map.mp hmem with ⟨arc, harc, rfl⟩
      exact hP_in_all arc harc
    · -- If `e` is not touched by `P`, `pushPath Δ f P e.1 e.2 = f e.1 e.2`.
      have hstay : ∀ (Q : List (OrlinArc r n)) (g : Fin r → Fin n → ℝ),
          e ∉ Q.map OrlinArc.edge → pushPath Δ g Q e.1 e.2 = g e.1 e.2 := by
        intro Q
        induction Q with
        | nil => intro g _; simp
        | cons x Q' ihQ =>
          intro g hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          rw [pushPath_cons, ihQ _ hnot.2, pushArc_of_ne Δ g x e.1 e.2 hnot.1]
      rw [hstay P f hmem] at hpos
      exact Finset.mem_union_left _ (mem_orlinSupp.mpr hpos)
  have hsub_all : F_C ∪ orlinSupp (pushPath Δ f P) ⊆ (F_C ∪ orlinSupp f) ∪ E_new := by
    intro e he
    rcases Finset.mem_union.mp he with hC | hS
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hC)
    · rcases Finset.mem_union.mp (hsupp_sub hS) with hS0 | hE
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hS0)
      · exact Finset.mem_union_right _ hE
  have hacyc' : (bipGraph (F_C ∪ orlinSupp (pushPath Δ f P))).IsAcyclic :=
    isAcyclic_bipGraph_mono hsub_all hinv.E_new_acyc
  have halive' : ∀ e ∈ F_C ∪ orlinSupp (pushPath Δ f P), e.2 ∈ orlinAliveB sd Δ := fun e he => by
    rcases Finset.mem_union.mp (hsub_all he) with hF | hE
    · exact hinv.state.alive_supp e hF
    · exact hinv.E_new_alive e hE
  exact ⟨P, zS, zT, haug, ⟨hinv.state.pos_Δ, hnn', hint', hzero', hacyc', hopt', halive',
    hinv.state.potA_le, hinv.state.dead_potB⟩⟩

/-! ### Preservation of `OrlinStateInv` Across Scale Updates and Contractions -/

theorem orlinStateInv_scale_half {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {Δ globalShift : ℝ}
    (hst : OrlinStateInv c sd F_C f πA πB Δ globalShift) :
    OrlinStateInv c sd F_C f πA πB (Δ / 2) globalShift := by
  have hle : Δ / 2 ≤ Δ := by linarith [hst.pos_Δ]
  obtain ⟨k, hk⟩ := hst.int_f
  refine ⟨by linarith [hst.pos_Δ], hst.nn_f,
    ⟨fun a b => 2 * k a b, fun a b => by rw [hk]; push_cast; ring⟩,
    hst.zero_C, hst.acyc, hst.opt,
    fun e he => aliveB_mono hle (hst.alive_supp e he),
    hst.potA_le, fun b hb => hst.dead_potB b (fun h => hb (aliveB_mono hle h))⟩

theorem orlinStateInv_scale_aggressive {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {Δ Δ' globalShift : ℝ}
    (hst : OrlinStateInv c sd F_C f πA πB Δ globalShift)
    (hemp : orlinSupp f = ∅) (hpos' : 0 < Δ') (hle : Δ' ≤ Δ) :
    OrlinStateInv c sd F_C f πA πB Δ' globalShift := by
  have hf0 : ∀ a b, f a b = 0 := fun a b => by
    by_contra hne
    have hpos : 0 < f a b := lt_of_le_of_ne (hst.nn_f a b) (Ne.symm hne)
    have hm : (a, b) ∈ orlinSupp f := mem_orlinSupp.mpr hpos
    rw [hemp] at hm; simp at hm
  refine ⟨hpos', hst.nn_f, ⟨fun _ _ => 0, fun a b => by simp [hf0 a b]⟩,
    hst.zero_C, hst.acyc, hst.opt,
    fun e he => aliveB_mono hle (hst.alive_supp e he),
    hst.potA_le, fun b hb => hst.dead_potB b (fun h => hb (aliveB_mono hle h))⟩

/-- Batch edge contraction of `D ⊆ orlinSupp f`: leaves `F_C ∪ orlinSupp f` **identically
unchanged** and preserves `OrlinStateInv`. -/
theorem orlinStateInv_contract_many {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C D : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {Δ globalShift : ℝ}
    (hst : OrlinStateInv c sd F_C f πA πB Δ globalShift) (hD : D ⊆ orlinSupp f) :
    let f' := fun a b => if (a, b) ∈ D then 0 else f a b
    (F_C ∪ D) ∪ orlinSupp f' = F_C ∪ orlinSupp f ∧
    OrlinStateInv c sd (F_C ∪ D) f' πA πB Δ globalShift := by
  dsimp only
  set f' : Fin r → Fin n → ℝ := fun a b => if (a, b) ∈ D then 0 else f a b
  have hF_eq : (F_C ∪ D) ∪ orlinSupp f' = F_C ∪ orlinSupp f := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, mem_orlinSupp, f']
    constructor
    · rintro ((hC | hDm) | hpos)
      · exact Or.inl hC
      · exact Or.inr (mem_orlinSupp.mp (hD hDm))
      · split_ifs at hpos with hDm
        · linarith
        · exact Or.inr hpos
    · rintro (hC | hpos)
      · exact Or.inl (Or.inl hC)
      · by_cases hDm : (a, b) ∈ D
        · exact Or.inl (Or.inr hDm)
        · exact Or.inr (by simp [hDm, hpos])
  obtain ⟨k, hk⟩ := hst.int_f
  refine ⟨hF_eq, ⟨hst.pos_Δ, fun a b => ?_, ?_, fun e he => ?_, hF_eq.symm ▸ hst.acyc, ?_,
    fun e he => hst.alive_supp e (hF_eq ▸ he), hst.potA_le, hst.dead_potB⟩⟩
  · dsimp only [f']
    split_ifs
    · exact le_rfl
    · exact hst.nn_f a b
  · refine ⟨fun a b => if (a, b) ∈ D then 0 else k a b, fun a b => ?_⟩
    dsimp only [f']
    split_ifs <;> simp [hk]
  · rcases Finset.mem_union.mp he with hC | hDm
    · dsimp only [f']
      split_ifs
      · rfl
      · exact hst.zero_C e hC
    · simp [f', hDm]
  · refine ⟨hst.opt.1, fun a b h => ?_⟩
    rcases h with hpos | hCD
    · dsimp only [f'] at hpos
      split_ifs at hpos
      · linarith
      · exact hst.opt.2 a b (Or.inl hpos)
    · rcases Finset.mem_union.mp hCD with hC | hDm
      · exact hst.opt.2 a b (Or.inr hC)
      · exact hst.opt.2 a b (Or.inl (mem_orlinSupp.mp (hD hDm)))

end

end Papers.arxiv_1903_09358
