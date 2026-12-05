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

public import Papers.lipics_ipec_2019_24.PairedTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 8): Completion of Lemma 6.15 (`lemma_6_15`)

This module completes **Lemma 6.15** of Rosenthal (IPEC 2019) using `genTreeBits`,
`mapGenAtDepth`, `graftCircuit` (`UnionCircuit`), and `ValidPairedTree`, `maskPairInitCircuit`,
`matchPairDetCircuit`, `RandAC0.hashGenChildren`, `RandAC0.mapGenAtDepth_validPaired_failProb_le`
(`PairedTree`):

1. **Canonical union orderings and `treeShape` identities** (`UnionShape`).
2. **Bottom-up pruning (`pruneGenRootCircuit`), child-count bounds, and deterministic grafting lift
   (`eval_mapGenAtDepth_graft_valid`)**.
3. **Top-down matching loop** and **bottom-up pruning/hashing loop** along `A = V(H) ∩ V(H')`.
4. **Lemma 6.15 (`lemma_6_15`)**: combining `lemma_6_14` reorderings, top-down matching,
   bottom-up pruning/hashing, and leaf grafting yields a constant-depth randomized AC⁰ circuit
   computing `T(H ⊔ H', πU)` from `(T(H, π), T(H', π'))` in
   `Õ(n^{max(Δ(H), Δ(H'), Δ(H ⊔ H')) + 2})` wires with failure probability
   `Õ(n^{max(Δ(H), Δ(H'), Δ(H ⊔ H')) + 2}) · (1/2)^{rLog n}` on every good `X`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Part 1: Union Vertex-Ordering Split and `treeShape` Identities -/

section UnionShape

omit [Fintype V] [DecidableEq V] in
lemma isVertOrdering_union_split {G : SimpleGraph V} {H H' : G.Subgraph}
    {π π' : List V} (hπ : IsVertOrdering H π) (hπ' : IsVertOrdering H' π') :
    let A := π.filter fun v => @decide (v ∈ H'.verts) (Classical.propDecidable _)
    let B := π.filter fun v => @decide (v ∉ H'.verts) (Classical.propDecidable _)
    let C := π'.filter fun v => @decide (v ∉ H.verts) (Classical.propDecidable _)
    IsVertOrdering H (A ++ B) ∧
    IsVertOrdering H' (A ++ C) ∧
    IsVertOrdering (H ⊔ H') (A ++ B ++ C) ∧
    (∀ v ∈ A, v ∈ H.verts ∧ v ∈ H'.verts) ∧
    (∀ v ∈ B, v ∈ H.verts ∧ v ∉ H'.verts) ∧
    (∀ v ∈ C, v ∈ H'.verts ∧ v ∉ H.verts) ∧
    (∀ v : V, v ∈ H.verts → v ∈ H'.verts → v ∈ A) := by
  intro A B C
  have hA_mem : ∀ v, v ∈ A ↔ v ∈ H.verts ∧ v ∈ H'.verts := fun v => by
    simp [A, List.mem_filter, hπ.2 v]
  have hB_mem : ∀ v, v ∈ B ↔ v ∈ H.verts ∧ v ∉ H'.verts := fun v => by
    simp [B, List.mem_filter, hπ.2 v]
  have hC_mem : ∀ v, v ∈ C ↔ v ∈ H'.verts ∧ v ∉ H.verts := fun v => by
    simp [C, List.mem_filter, hπ'.2 v]
  have hA_nd : A.Nodup := hπ.1.filter _
  have hB_nd : B.Nodup := hπ.1.filter _
  have hC_nd : C.Nodup := hπ'.1.filter _
  have hAB_nd : (A ++ B).Nodup := List.nodup_append.mpr ⟨hA_nd, hB_nd, by
    rintro v hvA _ hvB rfl
    exact ((hB_mem v).mp hvB).2 ((hA_mem v).mp hvA).2⟩
  have hAC_nd : (A ++ C).Nodup := List.nodup_append.mpr ⟨hA_nd, hC_nd, by
    rintro v hvA _ hvC rfl
    exact ((hC_mem v).mp hvC).2 ((hA_mem v).mp hvA).1⟩
  have hABC_nd : (A ++ B ++ C).Nodup := List.nodup_append.mpr ⟨hAB_nd, hC_nd, by
    rintro v hvAB _ hvC rfl
    rcases List.mem_append.mp hvAB with hvA | hvB
    · exact ((hC_mem v).mp hvC).2 ((hA_mem v).mp hvA).1
    · exact ((hC_mem v).mp hvC).2 ((hB_mem v).mp hvB).1⟩
  refine ⟨⟨hAB_nd, fun v => ?_⟩, ⟨hAC_nd, fun v => ?_⟩, ⟨hABC_nd, fun v => ?_⟩,
    fun v hv => (hA_mem v).mp hv, fun v hv => (hB_mem v).mp hv,
    fun v hv => (hC_mem v).mp hv, fun v h1 h2 => (hA_mem v).mpr ⟨h1, h2⟩⟩
  · rw [List.mem_append, hA_mem, hB_mem]; by_cases h : v ∈ H'.verts <;> simp [h]
  · rw [List.mem_append, hA_mem, hC_mem]; by_cases h : v ∈ H.verts <;> simp [h]
  · rw [List.mem_append, List.mem_append, hA_mem, hB_mem, hC_mem, Subgraph.verts_sup, Set.mem_union]
    by_cases h1 : v ∈ H.verts <;> by_cases h2 : v ∈ H'.verts <;> simp [h1, h2]

omit [DecidableEq V] in
lemma branchCap_sup_le_min {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n) {H H' : G.Subgraph}
    {A B C : List V} (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C))
    (i : Fin A.length) :
    branchCap Δ n (H ⊔ H') (A ++ B ++ C) ⟨i.val, by simp; omega⟩ ≤
      min (branchCap Δ n H (A ++ B) ⟨i.val, by simp; omega⟩)
          (branchCap Δ n H' (A ++ C) ⟨i.val, by simp; omega⟩) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgb0 : (0 : ℝ) ≤ goodBound G n := by linarith [goodBound_ge_one G n]
  have hpref_eq : ∀ (k : ℕ), k ≤ A.length →
      prefixSubgraph G (A ++ B ++ C) k = prefixSubgraph G A k ∧
      prefixSubgraph G (A ++ B) k = prefixSubgraph G A k ∧
      prefixSubgraph G (A ++ C) k = prefixSubgraph G A k := fun k hk => by
    have h1 : (A ++ B ++ C).take k = A.take k := by
      rw [List.append_assoc, List.take_append_of_le_length hk]
    have h2 : (A ++ B).take k = A.take k := List.take_append_of_le_length hk
    have h3 : (A ++ C).take k = A.take k := List.take_append_of_le_length hk
    refine ⟨Subgraph.ext (by simp only [prefixSubgraph_verts, h1]) rfl,
      Subgraph.ext (by simp only [prefixSubgraph_verts, h2]) rfl,
      Subgraph.ext (by simp only [prefixSubgraph_verts, h3]) rfl⟩
  have hp0 := hpref_eq i.val (by omega)
  have hp1 := hpref_eq (i.val + 1) (by omega)
  have hphi1 : phiExp Δ (H ⊔ H') (A ++ B ++ C) ⟨i.val, by simp; omega⟩ ≤
      phiExp Δ H (A ++ B) ⟨i.val, by simp; omega⟩ := by
    rw [phiExp_eq, phiExp_eq]
    rw [hp0.1, hp1.1, hp0.2.1, hp1.2.1]
    exact deltaStar_sub_le_of_le Δ (prefixSubgraph_le_of_le G A (Nat.le_succ i.val))
      (hp1.2.1 ▸ prefixSubgraph_le_subgraph hAB (i.val + 1)) le_sup_left
  have hphi2 : phiExp Δ (H ⊔ H') (A ++ B ++ C) ⟨i.val, by simp; omega⟩ ≤
      phiExp Δ H' (A ++ C) ⟨i.val, by simp; omega⟩ := by
    rw [phiExp_eq, phiExp_eq]
    rw [hp0.1, hp1.1, hp0.2.2, hp1.2.2]
    exact deltaStar_sub_le_of_le Δ (prefixSubgraph_le_of_le G A (Nat.le_succ i.val))
      (hp1.2.2 ▸ prefixSubgraph_le_subgraph hAC (i.val + 1)) le_sup_right
  refine le_min ?_ ?_
  · rw [branchCap_eq, branchCap_eq]
    refine max_le (le_max_left _ _) ((Nat.ceil_mono ?_).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hphi1) hgb0
  · rw [branchCap_eq, branchCap_eq]
    refine max_le (le_max_left _ _) ((Nat.ceil_mono ?_).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hphi2) hgb0

omit [DecidableEq V] in
lemma treeShape_sup_eq {G : SimpleGraph V}
    (Δ : ThresholdWeighting G) (n : ℕ) {H H' : G.Subgraph}
    {A B C : List V} (hAB : IsVertOrdering H (A ++ B)) (hAC : IsVertOrdering H' (A ++ C))
    (hABC : IsVertOrdering (H ⊔ H') (A ++ B ++ C))
    (hA_sh : ∀ v : V, v ∈ H.verts → v ∈ H'.verts → v ∈ A)
    (hB_disj : ∀ v ∈ B, v ∉ H'.verts) (hC_disj : ∀ v ∈ C, v ∉ H.verts) :
    treeShape Δ n (H ⊔ H') (A ++ B ++ C) =
      (treeShape Δ n (H ⊔ H') (A ++ B ++ C)).take A.length ++
      (treeShape Δ n H (A ++ B)).drop A.length ++
      (treeShape Δ n H' (A ++ C)).drop A.length := by
  have hinter_take : ∀ k, A.length ≤ k →
      H.verts ∩ H'.verts ⊆ (prefixSubgraph G (A ++ B ++ C) k).verts := by
    intro k hk v ⟨hvH, hvH'⟩
    have hvA : v ∈ A := hA_sh v hvH hvH'
    change v ∈ (A ++ B ++ C).take k
    rw [List.append_assoc, List.take_append]
    exact List.mem_append_left _ (by rwa [List.take_of_length_le hk])
  have hinf_B : ∀ k, A.length ≤ k → k ≤ A.length + B.length →
      prefixSubgraph G (A ++ B ++ C) k ⊓ H = prefixSubgraph G (A ++ B) k ∧
      prefixSubgraph G (A ++ B ++ C) k ⊓ H' = prefixSubgraph G A A.length := by
    intro k hk1 hk2
    have ht1 : (A ++ B ++ C).take k = (A ++ B).take k :=
      List.take_append_of_le_length (by simpa using hk2)
    constructor
    · refine Subgraph.ext ?_ (funext fun u => funext fun v => propext (by simp))
      ext v
      simp only [Subgraph.verts_inf, Set.mem_inter_iff, prefixSubgraph_verts, Set.mem_ofPred_eq,
        ht1]
      exact ⟨fun h => h.1, fun h => ⟨h, (hAB.2 v).mp (List.mem_of_mem_take h)⟩⟩
    · refine Subgraph.ext ?_ (funext fun u => funext fun v => propext (by simp))
      ext v
      simp only [Subgraph.verts_inf, Set.mem_inter_iff, prefixSubgraph_verts, Set.mem_ofPred_eq,
        ht1, List.take_length]
      constructor
      · rintro ⟨hvAB, hvH'⟩
        rcases List.mem_append.mp (List.mem_of_mem_take hvAB) with hvA | hvB
        · exact hvA
        · exact (hB_disj v hvB hvH').elim
      · intro hvA
        have hv_in : v ∈ (A ++ B).take k := by
          rw [List.take_append]; exact List.mem_append_left _ (by rwa [List.take_of_length_le hk1])
        have hvH : v ∈ H.verts := (hAB.2 v).mp (List.mem_append_left _ hvA)
        have hvH' : v ∈ H'.verts := (hAC.2 v).mp (List.mem_append_left _ hvA)
        exact ⟨hv_in, hvH'⟩
  have hinf_C : ∀ k, A.length + B.length ≤ k → k ≤ A.length + B.length + C.length →
      prefixSubgraph G (A ++ B ++ C) k ⊓ H = prefixSubgraph G (A ++ B) (A.length + B.length) ∧
      prefixSubgraph G (A ++ B ++ C) k ⊓ H' = prefixSubgraph G (A ++ C) (k - B.length) := by
    intro k hk1 hk2
    have htake : (A ++ B ++ C).take k = A ++ B ++ C.take (k - (A.length + B.length)) := by
      rw [List.take_append, List.take_of_length_le (by simpa using hk1)]
      simp
    have htakeC : (A ++ C).take (k - B.length) = A ++ C.take (k - (A.length + B.length)) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      congr 2; omega
    constructor
    · refine Subgraph.ext ?_ (funext fun u => funext fun v => propext (by simp))
      ext v
      simp only [Subgraph.verts_inf, Set.mem_inter_iff, prefixSubgraph_verts, Set.mem_ofPred_eq,
        htake, List.mem_append]
      have hAB_len : (A ++ B).take (A.length + B.length) = A ++ B := by
        rw [← List.length_append, List.take_length]
      rw [hAB_len, List.mem_append]
      constructor
      · rintro ⟨(hvA | hvB) | hvC, hvH⟩
        · exact Or.inl hvA
        · exact Or.inr hvB
        · exact (hC_disj v (List.mem_of_mem_take hvC) hvH).elim
      · rintro (hvA | hvB)
        · exact ⟨Or.inl (Or.inl hvA), (hAB.2 v).mp (List.mem_append_left _ hvA)⟩
        · exact ⟨Or.inl (Or.inr hvB), (hAB.2 v).mp (List.mem_append_right _ hvB)⟩
    · refine Subgraph.ext ?_ (funext fun u => funext fun v => propext (by simp))
      ext v
      simp only [Subgraph.verts_inf, Set.mem_inter_iff, prefixSubgraph_verts, Set.mem_ofPred_eq,
        htake, htakeC, List.mem_append]
      constructor
      · rintro ⟨(hvA | hvB) | hvC, hvH'⟩
        · exact Or.inl hvA
        · exact (hB_disj v hvB hvH').elim
        · exact Or.inr hvC
      · rintro (hvA | hvC)
        · exact ⟨Or.inl (Or.inl hvA), (hAC.2 v).mp (List.mem_append_left _ hvA)⟩
        · exact ⟨Or.inr hvC, (hAC.2 v).mp (List.mem_append_right _ (List.mem_of_mem_take hvC))⟩
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp
  · have hi_lt : i < A.length + B.length + C.length := by
      simp only [treeShape_length, List.length_append] at hi1; omega
    have hL1 : ((treeShape Δ n (H ⊔ H') (A ++ B ++ C)).take A.length).length = A.length := by
      simp
    have hL2 : ((treeShape Δ n H (A ++ B)).drop A.length).length = B.length := by
      simp
    by_cases h1 : i < A.length
    · rw [List.getElem_append_left (by rw [List.length_append, hL1, hL2]; omega),
        List.getElem_append_left (by omega), List.getElem_take]
    · by_cases h2 : i < A.length + B.length
      · rw [List.getElem_append_left (by rw [List.length_append, hL1, hL2]; omega),
          List.getElem_append_right (by omega), List.getElem_drop]
        have hEqIdx :
            A.length + (i - ((treeShape Δ n (H ⊔ H') (A ++ B ++ C)).take A.length).length) =
              i := by rw [hL1]; omega
        simp only [treeShape_getElem, branchWidth_eq, branchCap_eq]
        congr 3
        refine congrArg (fun x => goodBound G n * (n : ℝ) ^ x) ?_
        change phiExp Δ (H ⊔ H') (A ++ B ++ C) ⟨i, by simp; omega⟩ =
          phiExp Δ H (A ++ B) ⟨A.length + (i - ((treeShape Δ n (H ⊔ H')
            (A ++ B ++ C)).take A.length).length), by rw [hEqIdx]; simp; omega⟩
        rw [phiExp_eq, phiExp_eq]
        have hsup1 := deltaStar_sup_eq_add_sub Δ (prefixSubgraph_le_subgraph hABC (i + 1))
          (fun _ _ h => h) (hinter_take (i + 1) (by omega))
        have hsup0 := deltaStar_sup_eq_add_sub Δ (prefixSubgraph_le_subgraph hABC i)
          (fun _ _ h => h) (hinter_take i (by omega))
        have hi1_inf := hinf_B (i + 1) (by omega) (by omega)
        have hi0_inf := hinf_B i (by omega) (by omega)
        dsimp only []
        rw [hEqIdx, hsup1, hsup0, hi1_inf.1, hi1_inf.2, hi0_inf.1, hi0_inf.2]
        ring
      · rw [List.getElem_append_right (by rw [List.length_append, hL1, hL2]; omega),
          List.getElem_drop]
        have hEqIdx : A.length + (i - ((treeShape Δ n (H ⊔ H') (A ++ B ++ C)).take A.length ++
            (treeShape Δ n H (A ++ B)).drop A.length).length) = i - B.length := by
          rw [List.length_append, hL1, hL2]; omega
        simp only [treeShape_getElem, branchWidth_eq, branchCap_eq]
        congr 3
        refine congrArg (fun x => goodBound G n * (n : ℝ) ^ x) ?_
        change phiExp Δ (H ⊔ H') (A ++ B ++ C) ⟨i, by simp; omega⟩ =
          phiExp Δ H' (A ++ C) ⟨A.length + (i - ((treeShape Δ n (H ⊔ H')
            (A ++ B ++ C)).take A.length ++
            (treeShape Δ n H (A ++ B)).drop A.length).length), by rw [hEqIdx]; simp; omega⟩
        rw [phiExp_eq, phiExp_eq]
        have hsup1 := deltaStar_sup_eq_add_sub Δ (prefixSubgraph_le_subgraph hABC (i + 1))
          (fun _ _ h => h) (hinter_take (i + 1) (by omega))
        have hsup0 := deltaStar_sup_eq_add_sub Δ (prefixSubgraph_le_subgraph hABC i)
          (fun _ _ h => h) (hinter_take i (by omega))
        have hi1_inf := hinf_C (i + 1) (by omega) (by omega)
        have hi0_inf := hinf_C i (by omega) (by omega)
        have hidx1 : i + 1 - B.length = i - B.length + 1 := by omega
        dsimp only []
        rw [hEqIdx, hsup1, hsup0, hi1_inf.1, hi1_inf.2, hi0_inf.1, hi0_inf.2, hidx1]
        ring

end UnionShape

/-! ### Part 2: Bottom-Up Pruning, Child-Count Bounds, and Deterministic Grafting Lift -/

section PruneAndGraft

/-- Deterministic pruning circuit for a `genTreeBits w leafBits (l :: bs)` node:
computes `hasLive := OR_{i : Fin l} (child i 0)` and masks the root word by `hasLive` (leaving
children unchanged since if `hasLive = false`, all children are already all-false by `GenTreeOK`).
Depth `≤ 2`, wire count `= l + 2 * (w + 1)`. -/
def pruneGenRootCircuit (w leafBits l : ℕ) (bs : List ℕ) (hl : 0 < leafBits) :
    AC0Circuit (genTreeBits w leafBits (l :: bs)) (genTreeBits w leafBits (l :: bs)) :=
  let sub := genTreeBits w leafBits bs
  let inBits := genTreeBits w leafBits (l :: bs)
  let hasLive : AC0Circuit inBits 1 :=
    orCircuit fun i : Fin l =>
      Fin.natAdd (w + 1) (finProdFinEquiv (i, ⟨0, genTreeBits_pos w leafBits hl bs⟩))
  let rootIn : AC0Circuit inBits (w + 1) :=
    Circuit.wiring Unbounded.signature fun c => Fin.castAdd (l * sub) c
  let newRoot : AC0Circuit inBits (w + 1) :=
    (maskBitsCircuit (w + 1)).comp (hasLive.append rootIn)
  let kidsW : AC0Circuit inBits (l * sub) :=
    Circuit.wiring Unbounded.signature fun p => Fin.natAdd (w + 1) p
  newRoot.append kidsW

lemma depth_pruneGenRootCircuit_le (w leafBits l : ℕ) (bs : List ℕ) (hl : 0 < leafBits) :
    (pruneGenRootCircuit w leafBits l bs hl).depth ≤ 2 := by
  let sub := genTreeBits w leafBits bs
  let inBits := w + 1 + l * sub
  let hasLive : AC0Circuit inBits 1 :=
    orCircuit fun i : Fin l =>
      Fin.natAdd (w + 1) (finProdFinEquiv (i, ⟨0, genTreeBits_pos w leafBits hl bs⟩))
  let rootIn : AC0Circuit inBits (w + 1) :=
    Circuit.wiring Unbounded.signature fun c => Fin.castAdd (l * sub) c
  let newRoot : AC0Circuit inBits (w + 1) :=
    (maskBitsCircuit (w + 1)).comp (hasLive.append rootIn)
  let kidsW : AC0Circuit inBits (l * sub) :=
    Circuit.wiring Unbounded.signature fun p => Fin.natAdd (w + 1) p
  change (newRoot.append kidsW).depth ≤ 2
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · dsimp only [newRoot]
    refine (Circuit.depth_comp_le _ _).trans ?_
    have h1 := depth_maskBitsCircuit_le (w + 1)
    have h2 : (hasLive.append rootIn).depth ≤ 1 :=
      (Circuit.depth_append_le _ _).trans
        (max_le (depth_orCircuit _).le
          ((show rootIn.depth = 0 from depth_wiring_eq_zero _).le.trans (by omega)))
    omega
  · rw [show kidsW.depth = 0 from depth_wiring_eq_zero _]; omega

lemma wireCount_pruneGenRootCircuit (w leafBits l : ℕ) (bs : List ℕ) (hl : 0 < leafBits) :
    wireCount (pruneGenRootCircuit w leafBits l bs hl) = l + 2 * (w + 1) := by
  let sub := genTreeBits w leafBits bs
  let inBits := w + 1 + l * sub
  let hasLive : AC0Circuit inBits 1 :=
    orCircuit fun i : Fin l =>
      Fin.natAdd (w + 1) (finProdFinEquiv (i, ⟨0, genTreeBits_pos w leafBits hl bs⟩))
  let rootIn : AC0Circuit inBits (w + 1) :=
    Circuit.wiring Unbounded.signature fun c => Fin.castAdd (l * sub) c
  let newRoot : AC0Circuit inBits (w + 1) :=
    (maskBitsCircuit (w + 1)).comp (hasLive.append rootIn)
  let kidsW : AC0Circuit inBits (l * sub) :=
    Circuit.wiring Unbounded.signature fun p => Fin.natAdd (w + 1) p
  change wireCount (newRoot.append kidsW) = l + 2 * (w + 1)
  rw [wireCount_append, show wireCount kidsW = 0 from wireCount_wiring _]
  dsimp only [newRoot]
  rw [wireCount_comp, wireCount_maskBitsCircuit, wireCount_append,
    show wireCount hasLive = l from wireCount_orCircuit _,
    show wireCount rootIn = 0 from wireCount_wiring _]
  omega

private lemma eval_pruneGenRootCircuit_root (w leafBits l : ℕ) (bs : List ℕ) (hl : 0 < leafBits)
    (t : Fin (genTreeBits w leafBits (l :: bs)) → Bool) (c : Fin (w + 1)) :
    genRootWord (ac0Eval (pruneGenRootCircuit w leafBits l bs hl) t) c =
      ((decide (∃ i : Fin l, genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true)) &&
        genRootWord t c) := by
  let sub := genTreeBits w leafBits bs
  let inBits := w + 1 + l * sub
  let t0 : Fin inBits → Bool := t
  let hasLive : AC0Circuit inBits 1 :=
    orCircuit fun i : Fin l =>
      Fin.natAdd (w + 1) (finProdFinEquiv (i, ⟨0, genTreeBits_pos w leafBits hl bs⟩))
  let rootIn : AC0Circuit inBits (w + 1) :=
    Circuit.wiring Unbounded.signature fun c' => Fin.castAdd (l * sub) c'
  let newRoot : AC0Circuit inBits (w + 1) :=
    (maskBitsCircuit (w + 1)).comp (hasLive.append rootIn)
  let kidsW : AC0Circuit inBits (l * sub) :=
    Circuit.wiring Unbounded.signature fun p => Fin.natAdd (w + 1) p
  change ac0Eval (newRoot.append kidsW) t0 (Fin.castAdd (l * sub) c) = _
  rw [ac0Eval_eq]
  rw [Circuit.eval_append, Fin.append_left]
  dsimp only [newRoot]
  rw [Circuit.eval_comp]
  have hinp : (hasLive.append rootIn).eval Unbounded.interpretation t0 =
      Fin.append (fun _ : Fin 1 =>
          decide (∃ i : Fin l, genChild t i ⟨0, genTreeBits_pos w leafBits hl bs⟩ = true))
        (genRootWord t) := by
    funext q
    refine Fin.addCases (fun a => ?_) (fun b => ?_) q
    · fin_cases a
      rw [Circuit.eval_append, Fin.append_left, Fin.append_left]
      exact eval_orCircuit _ t0 0
    · rw [Circuit.eval_append, Fin.append_right, Fin.append_right]
      simp only [rootIn, Circuit.eval_wiring]; rfl
  change ac0Eval (maskBitsCircuit (w + 1)) _ c = _
  rw [hinp, eval_maskBitsCircuit]

private lemma eval_pruneGenRootCircuit_child (w leafBits l : ℕ) (bs : List ℕ) (hl : 0 < leafBits)
    (t : Fin (genTreeBits w leafBits (l :: bs)) → Bool) (i : Fin l) :
    genChild (ac0Eval (pruneGenRootCircuit w leafBits l bs hl) t) i = genChild t i := by
  funext k
  let sub := genTreeBits w leafBits bs
  let inBits := w + 1 + l * sub
  let t0 : Fin inBits → Bool := t
  let hasLive : AC0Circuit inBits 1 :=
    orCircuit fun j : Fin l =>
      Fin.natAdd (w + 1) (finProdFinEquiv (j, ⟨0, genTreeBits_pos w leafBits hl bs⟩))
  let rootIn : AC0Circuit inBits (w + 1) :=
    Circuit.wiring Unbounded.signature fun c' => Fin.castAdd (l * sub) c'
  let newRoot : AC0Circuit inBits (w + 1) :=
    (maskBitsCircuit (w + 1)).comp (hasLive.append rootIn)
  let kidsW : AC0Circuit inBits (l * sub) :=
    Circuit.wiring Unbounded.signature fun p => Fin.natAdd (w + 1) p
  change ac0Eval (newRoot.append kidsW) t0 (Fin.natAdd (w + 1) (finProdFinEquiv (i, k))) = _
  rw [ac0Eval_eq]
  rw [Circuit.eval_append, Fin.append_right]
  simp only [kidsW, Circuit.eval_wiring]; rfl

lemma eval_pruneGenRootCircuit_allFalse (w leafBits l : ℕ) (bs : List ℕ) (hl : 0 < leafBits)
    (t : Fin (genTreeBits w leafBits (l :: bs)) → Bool) (ht : ∀ k, t k = false)
    (idx : Fin (genTreeBits w leafBits (l :: bs))) :
    ac0Eval (pruneGenRootCircuit w leafBits l bs hl) t idx = false := by
  refine Fin.addCases (m := w + 1) (n := l * genTreeBits w leafBits bs)
    (fun c => ?_) (fun p => ?_) idx
  · change genRootWord (ac0Eval (pruneGenRootCircuit w leafBits l bs hl) t) c = false
    rw [eval_pruneGenRootCircuit_root, show genRootWord t c = false from ht _, Bool.and_false]
  · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    change genChild (ac0Eval (pruneGenRootCircuit w leafBits l bs hl) t) i k = false
    rw [eval_pruneGenRootCircuit_child]; exact ht _

lemma validPairedTree_root_iff_of_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w : ℕ} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ} {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsTop) → Bool}
    (hv : ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ 0 remTop bsTop t) :
    t ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop⟩ = true ↔
      ExtendsTo X (H ⊔ H') ρ := by
  cases remTop <;> cases bsTop
  · exact hv.2 rfl
  · exact hv.elim
  · exact hv.elim
  · exact hv.2.2.1 rfl

lemma extendsTo_exists_update {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {K : G.Subgraph}
    {ρ : PartialAssign Δ n} {v : V} (hv : v ∈ K.verts) (hext : ExtendsTo X K ρ) :
    ∃ x : Fin (partSize Δ n v), ExtendsTo X K (Function.update ρ v (some x)) := by
  obtain ⟨φ, hφ, ha⟩ := hext
  refine ⟨φ ⟨v, mem_subgraphVertsFinset.mpr hv⟩, φ, hφ, fun u hu y hru => ?_⟩
  by_cases huv : u = v
  · subst huv; simp only [Function.update_self, Option.some.injEq] at hru; exact hru
  · rw [Function.update_of_ne huv] at hru; exact ha u hu y hru

lemma eval_pruneGenRootCircuit_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w l : ℕ} {v : V} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n} (hv_mem : v ∈ (H ⊔ H').verts) (hnone : ρ v = none)
    {t : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) (l :: bsTop)) → Bool}
    (hv : ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ 1 (v :: remTop) (l :: bsTop) t) :
    let out := ac0Eval (pruneGenRootCircuit w (treeBits w tail₁ + treeBits w tail₂) l bsTop
      (Nat.add_pos_left (treeBits_pos w tail₁) _)) t
    (out ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) (l :: bsTop)⟩ = true →
      pairedRootWord out = pairedRootWord t) ∧
    ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ 0 (v :: remTop) (l :: bsTop) out := by
  intro out
  have hch_eq : ∀ i : Fin l, genChild out i = genChild t i :=
    eval_pruneGenRootCircuit_child w _ l bsTop _ t
  rcases hv with ⟨hok, hrf, _, hch, huniq, hcomp⟩
  by_cases hlive : ∃ i : Fin l,
      genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop⟩ =
        true
  · have hroot_eq : genRootWord out = genRootWord t := by
      funext c
      rw [eval_pruneGenRootCircuit_root, decide_eq_true hlive, Bool.true_and]
    have hroot_true : genRootWord t 0 = true := by
      by_contra hnt
      obtain ⟨i₀, hi₀⟩ := hlive
      have hf : genChild t i₀ ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _)
          bsTop⟩ = false := hok.2.2 (Bool.eq_false_iff.mpr hnt) _
      rw [hf] at hi₀; exact Bool.noConfusion hi₀
    obtain ⟨i₀, hi₀⟩ := hlive
    obtain ⟨x₀, _, _, _, hvx₀⟩ := hch i₀ hi₀
    have hext_upd : ExtendsTo X (H ⊔ H') (Function.update ρ v (some x₀)) :=
      (validPairedTree_root_iff_of_zero hvx₀).mp hi₀
    have hext : ExtendsTo X (H ⊔ H') ρ := extendsTo_of_update hnone hext_upd
    have hok_out : GenTreeOK w (treeBits w tail₁ + treeBits w tail₂)
        (Nat.add_pos_left (treeBits_pos w tail₁) _) (l :: bsTop) out := by
      refine ⟨hroot_eq ▸ hok.1, fun i => (hch_eq i).symm ▸ hok.2.1 i, fun h0 => ?_⟩
      rw [hroot_eq, hroot_true] at h0; exact Bool.noConfusion h0
    refine ⟨fun _ => hroot_eq, hok_out, hroot_eq ▸ hrf,
      fun _ => by rw [hroot_eq, hroot_true]; exact iff_of_true rfl hext, ?_, ?_, ?_⟩
    · intro i hi; rw [hch_eq i] at hi ⊢; exact hch i hi
    · intro i₁ i₂ h1 h2 hEq
      rw [hch_eq i₁] at h1 hEq; rw [hch_eq i₂] at h2 hEq
      exact huniq i₁ i₂ h1 h2 hEq
    · intro x hx; obtain ⟨i, hi, hrx⟩ := hcomp x hx
      exact ⟨i, (hch_eq i).symm ▸ hi, (hch_eq i).symm ▸ hrx⟩
  · have hno_live : ∀ i : Fin l,
        genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop⟩ =
          false := fun i => Bool.eq_false_iff.mpr fun h => hlive ⟨i, h⟩
    have hout_false : ∀ idx, out idx = false := by
      intro idx
      refine Fin.addCases (m := w + 1) (n := l * genTreeBits w _ bsTop)
        (fun c => ?_) (fun p => ?_) idx
      · change genRootWord out c = false
        rw [eval_pruneGenRootCircuit_root, decide_eq_false hlive, Bool.false_and]
      · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
        change genChild out i k = false
        rw [hch_eq i]
        exact genTreeOK_bit0_false (hok.2.1 i) (hno_live i) k
    have hnot_ext : ¬ ExtendsTo X (H ⊔ H') ρ := by
      intro hext
      obtain ⟨x, hx⟩ := extendsTo_exists_update hv_mem hext
      obtain ⟨i, hi, _⟩ := hcomp x hx
      exact hlive ⟨i, hi⟩
    have h0f : genRootWord out 0 = false := hout_false _
    refine ⟨fun h0 => by rw [hout_false _] at h0; exact Bool.noConfusion h0,
      allFalse_genTreeOK w _ _ (l :: bsTop) out hout_false,
      fun _ => hnot_ext, fun _ => by simp [h0f, hnot_ext], ?_, ?_, ?_⟩
    · intro i hi
      rw [show genChild out i _ = false from hout_false _] at hi; exact Bool.noConfusion hi
    · intro i₁ _ h1
      rw [show genChild out i₁ _ = false from hout_false _] at h1; exact Bool.noConfusion h1
    · intro x hx; exact (hnot_ext (extendsTo_of_update hnone hx)).elim

private lemma validPairedTree_card_children_le_of_pred {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {exactFrom b : ℕ} {v : V} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits (vertWordBits n)
      (treeBits (vertWordBits n) tail₁ + treeBits (vertWordBits n) tail₂) (b :: bsTop)) → Bool}
    (hv : ValidPairedTree X H H' (vertWordBits n) rem₁ rem₂ tail₁ tail₂ ρ exactFrom
      (v :: remTop) (b :: bsTop) t)
    (P : Fin (partSize Δ n v) → Prop)
    (hP : ∀ i : Fin b,
      genChild t i ⟨0, genTreeBits_pos (vertWordBits n) _
        (Nat.add_pos_left (treeBits_pos (vertWordBits n) tail₁) _) bsTop⟩ = true →
      ∃ x : Fin (partSize Δ n v),
        pairedRootWord (genChild t i) = encodeNatWord (vertWordBits n) x.val ∧ P x) :
    (Finset.univ.filter fun i : Fin b =>
        genChild t i ⟨0, genTreeBits_pos (vertWordBits n) _
          (Nat.add_pos_left (treeBits_pos (vertWordBits n) tail₁) _) bsTop⟩ = true).card ≤
      (@Finset.filter (Fin (partSize Δ n v)) P (Classical.decPred _) Finset.univ).card := by
  classical
  let w := vertWordBits n
  let S₁ := Finset.univ.filter fun i : Fin b =>
    genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w tail₁) _) bsTop⟩ = true
  let S₂ := @Finset.filter (Fin (partSize Δ n v)) P (Classical.decPred _) Finset.univ
  have huniq := hv.2.2.2.2.1
  let f : {i // i ∈ S₁} → {x // x ∈ S₂} := fun ⟨i, hi⟩ =>
    let hi' := (Finset.mem_filter.mp hi).2
    let h := hP i hi'
    ⟨Classical.choose h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec h).2⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
    have h1 := Classical.choose_spec (hP i₁ (Finset.mem_filter.mp hi₁).2)
    have h2 := Classical.choose_spec (hP i₂ (Finset.mem_filter.mp hi₂).2)
    have hval : Classical.choose (hP i₁ (Finset.mem_filter.mp hi₁).2) =
        Classical.choose (hP i₂ (Finset.mem_filter.mp hi₂).2) := congrArg Subtype.val hEq
    have hword : pairedRootWord (genChild t i₁) = pairedRootWord (genChild t i₂) :=
      h1.1.trans (by rw [hval]; exact h2.1.symm)
    exact Subtype.ext (huniq i₁ i₂ (Finset.mem_filter.mp hi₁).2
      (Finset.mem_filter.mp hi₂).2 hword)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj

lemma validPairedTree_card_children_le_left {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {exactFrom b : ℕ} {v : V} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits (vertWordBits n)
      (treeBits (vertWordBits n) tail₁ + treeBits (vertWordBits n) tail₂) (b :: bsTop)) → Bool}
    (hv : ValidPairedTree X H H' (vertWordBits n) rem₁ rem₂ tail₁ tail₂ ρ exactFrom
      (v :: remTop) (b :: bsTop) t) :
    (Finset.univ.filter fun i : Fin b =>
        genChild t i ⟨0, genTreeBits_pos (vertWordBits n) _
          (Nat.add_pos_left (treeBits_pos (vertWordBits n) tail₁) _) bsTop⟩ = true).card ≤
      (@Finset.filter (Fin (partSize Δ n v))
        (fun x => ExtendsTo X H (Function.update ρ v (some x)))
        (Classical.decPred _) Finset.univ).card :=
  validPairedTree_card_children_le_of_pred hv _ fun i hi => by
    obtain ⟨x, hw, hx, _, _⟩ := hv.2.2.2.1 i hi
    exact ⟨x, hw, hx⟩

lemma validPairedTree_card_children_le_right {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {exactFrom b : ℕ} {v : V} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits (vertWordBits n)
      (treeBits (vertWordBits n) tail₁ + treeBits (vertWordBits n) tail₂) (b :: bsTop)) → Bool}
    (hv : ValidPairedTree X H H' (vertWordBits n) rem₁ rem₂ tail₁ tail₂ ρ exactFrom
      (v :: remTop) (b :: bsTop) t) :
    (Finset.univ.filter fun i : Fin b =>
        genChild t i ⟨0, genTreeBits_pos (vertWordBits n) _
          (Nat.add_pos_left (treeBits_pos (vertWordBits n) tail₁) _) bsTop⟩ = true).card ≤
      (@Finset.filter (Fin (partSize Δ n v))
        (fun x => ExtendsTo X H' (Function.update ρ v (some x)))
        (Classical.decPred _) Finset.univ).card :=
  validPairedTree_card_children_le_of_pred hv _ fun i hi => by
    obtain ⟨x, hw, _, hx, _⟩ := hv.2.2.2.1 i hi
    exact ⟨x, hw, hx⟩

lemma validPairedTree_card_children_le_sup {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {b : ℕ} {v : V} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ}
    {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits (vertWordBits n)
      (treeBits (vertWordBits n) tail₁ + treeBits (vertWordBits n) tail₂) (b :: bsTop)) → Bool}
    (hv : ValidPairedTree X H H' (vertWordBits n) rem₁ rem₂ tail₁ tail₂ ρ 0
      (v :: remTop) (b :: bsTop) t) :
    (Finset.univ.filter fun i : Fin b =>
        genChild t i ⟨0, genTreeBits_pos (vertWordBits n) _
          (Nat.add_pos_left (treeBits_pos (vertWordBits n) tail₁) _) bsTop⟩ = true).card ≤
      (@Finset.filter (Fin (partSize Δ n v))
        (fun x => ExtendsTo X (H ⊔ H') (Function.update ρ v (some x)))
        (Classical.decPred _) Finset.univ).card :=
  validPairedTree_card_children_le_of_pred hv _ fun i hi => by
    obtain ⟨x, hw, _, _, ht⟩ := hv.2.2.2.1 i hi
    exact ⟨x, hw, (validPairedTree_root_iff_of_zero ht).mp hi⟩

/-- At the end of top-down matching, all shared vertices `V(H) ∩ V(H')` are assigned at the leaves,
so `ValidPairedLeaf` automatically upgrades to `exactFrom = remTop.length` (i.e. exact at the
leaves)! -/
lemma validPairedTree_exactFrom_length {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w k : ℕ} {rem₁ rem₂ remTop : List V} {tail₁ tail₂ bsTop : List ℕ} {ρ : PartialAssign Δ n}
    {t : Fin (genTreeBits w (treeBits w tail₁ + treeBits w tail₂) bsTop) → Bool}
    (hsh : ∀ z : V, z ∈ H.verts → z ∈ H'.verts → ρ z ≠ none ∨ z ∈ remTop)
    (hv : ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ k remTop bsTop t) :
    ValidPairedTree X H H' w rem₁ rem₂ tail₁ tail₂ ρ remTop.length remTop bsTop t := by
  induction remTop generalizing bsTop ρ k with
  | nil =>
    cases bsTop with
    | cons _ _ => exact hv.elim
    | nil =>
      refine ⟨hv.1, fun _ => ?_⟩
      have hsh' : ∀ z : V, z ∈ H.verts → z ∈ H'.verts → ρ z ≠ none := fun z h1 h2 =>
        (hsh z h1 h2).resolve_right (by simp)
      let t' : Fin (treeBits w tail₁ + treeBits w tail₂) → Bool := t
      by_cases h0 : t' ⟨0, Nat.add_pos_left (treeBits_pos w tail₁) _⟩ = true
      · have hl : ValidPairedLeaf X H H' w ρ rem₁ rem₂ tail₁ tail₂ t' := hv.1
        rw [validPairedLeaf_iff] at hl
        rw [ite_eq_left_iff.mpr fun h => (h h0).elim] at hl
        have hH : ExtendsTo X H ρ := (validSubtree_root_iff hl.1).mp h0
        have hH' : ExtendsTo X H' ρ := (validSubtree_root_iff hl.2.1).mp hl.2.2
        exact iff_of_true h0 ((extendsTo_sup_iff X H H' ρ hsh').mpr ⟨hH, hH'⟩)
      · have hl : ValidPairedLeaf X H H' w ρ rem₁ rem₂ tail₁ tail₂ t' := hv.1
        rw [validPairedLeaf_iff] at hl
        rw [ite_eq_right_iff.mpr fun h => (h0 h).elim] at hl
        exact iff_of_false h0 hl.2
  | cons v remTop' ih =>
    cases bsTop with
    | nil => exact hv.elim
    | cons b bsTop' =>
      rcases hv with ⟨hok, hrf, _, hch, huniq, hcomp⟩
      refine ⟨hok, hrf, fun h => by simp at h, ?_, huniq, hcomp⟩
      intro i hi
      obtain ⟨x, hrx, hxH, hxH', hvx⟩ := hch i hi
      refine ⟨x, hrx, hxH, hxH', ?_⟩
      simpa only [List.length_cons, Nat.add_sub_cancel] using ih (fun z h1 h2 => by
        by_cases hzv : z = v
        · subst hzv; left; simp
        · rcases hsh z h1 h2 with hne | hmem
          · left; simpa [hzv] using hne
          · right; exact (List.mem_cons.mp hmem).resolve_left hzv) hvx

lemma allFalse_validSubtree {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {K : G.Subgraph}
    {w : ℕ} {ρ : PartialAssign Δ n} {rem : List V} {bs : List ℕ}
    (hlen : rem.length = bs.length) (hnd : rem.Nodup)
    (hnone : ∀ v ∈ rem, ρ v = none) (hnot : ¬ ExtendsTo X K ρ)
    {t : Fin (treeBits w bs) → Bool} (hf : ∀ idx, t idx = false) :
    ValidSubtree X K w ρ rem bs t := by
  induction rem generalizing bs ρ with
  | nil =>
    cases bs with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨fun _ idx => hf idx, ?_⟩
      change t ⟨0, treeBits_pos w []⟩ = true ↔ ExtendsTo X K ρ
      rw [hf]
      simp [hnot]
  | cons v rem' ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      have h0 : treeRootWord t 0 = false := hf _
      refine ⟨allFalse_treeOK w (b :: bs') t hf, by simp [h0, hnot], ?_, ?_, ?_⟩
      · intro i hi; rw [show treeChild t i _ = false from hf _] at hi; exact Bool.noConfusion hi
      · intro i₁ _ hi₁
        rw [show treeChild t i₁ _ = false from hf _] at hi₁; exact Bool.noConfusion hi₁
      · intro x hx
        exact (hnot (extendsTo_of_update (hnone v List.mem_cons_self) hx)).elim

private lemma genTreeBits_nil_eq (w l : ℕ) : l = genTreeBits w l [] := rfl

private lemma genTreeBits_drop_length_eq (w l : ℕ) (bs : List ℕ) :
    l = genTreeBits w l (bs.drop bs.length) := by rw [List.drop_length]; rfl

/-- Apply `graftCircuit w bsB bsC` at all leaves of a `genTreeBits` tree of top shape `bsTop`. -/
def graftLeavesCircuit (w : ℕ) (bsTop bsB bsC : List ℕ) :
    AC0Circuit (genTreeBits w (treeBits w bsB + treeBits w bsC) bsTop)
      (genTreeBits w (treeBits w (bsB ++ bsC)) (bsTop.take bsTop.length ++ [])) :=
  mapGenAtDepth w (treeBits w bsB + treeBits w bsC) (treeBits w (bsB ++ bsC)) bsTop.length bsTop []
    (castCircuit (genTreeBits_drop_length_eq w _ bsTop) (genTreeBits_nil_eq w _)
      (graftCircuit w bsB bsC))

lemma depth_graftLeavesCircuit_le (w : ℕ) (bsTop bsB bsC : List ℕ) :
    (graftLeavesCircuit w bsTop bsB bsC).depth ≤ 1 := by
  dsimp only [graftLeavesCircuit]
  refine (depth_mapGenAtDepth_le _ _ _ _ _ _ _).trans ?_
  rw [depth_castCircuit]
  exact depth_graftCircuit_le w bsB bsC

lemma wireCount_graftLeavesCircuit_le (w : ℕ) (bsTop bsB bsC : List ℕ) :
    wireCount (graftLeavesCircuit w bsTop bsB bsC) ≤
      bsTop.prod * (2 * bsB.prod * treeBits w bsC) := by
  dsimp only [graftLeavesCircuit]
  rw [wireCount_mapGenAtDepth, List.take_length, wireCount_castCircuit]
  exact Nat.mul_le_mul_left _ (wireCount_graftCircuit_le w bsB bsC)

/-- Deterministic lifting of `graftCircuit` through `mapGenAtDepth` along `A`:
converts any `exactFrom = 0` `ValidPairedTree` along `A` into a `ValidSubtree` of `H ⊔ H'` along
`A ++ B ++ C`, preserving root words. -/
lemma eval_mapGenAtDepth_graft_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ThresholdWeighting G} {n : ℕ} {X : HostGraph G Δ n} {H H' : G.Subgraph}
    {w : ℕ} {remTop B C : List V} {bsTop bsB bsC : List ℕ} {ρ : PartialAssign Δ n}
    (hTopLen : remTop.length = bsTop.length)
    (hBLen : B.length = bsB.length) (hCLen : C.length = bsC.length)
    (hnd : (remTop ++ B ++ C).Nodup)
    (hsh : ∀ z : V, z ∈ H.verts → z ∈ H'.verts → ρ z ≠ none ∨ z ∈ remTop)
    (hnone : ∀ v ∈ remTop ++ B ++ C, ρ v = none)
    (hB_disj : ∀ v ∈ B, v ∉ H'.verts) (hC_disj : ∀ v ∈ C, v ∉ H.verts)
    {t : Fin (genTreeBits w (treeBits w bsB + treeBits w bsC) bsTop) → Bool}
    (hv : ValidPairedTree X H H' w B C bsB bsC ρ 0 remTop bsTop t) :
    let out : Fin (treeBits w (bsTop ++ bsB ++ bsC)) → Bool := fun idx =>
      ac0Eval (graftLeavesCircuit w bsTop bsB bsC) t
        (Fin.cast (by rw [List.take_length, List.append_nil, genTreeBits_treeBits,
          List.append_assoc]) idx)
    treeRootWord out = pairedRootWord t ∧
    ValidSubtree X (H ⊔ H') w ρ (remTop ++ B ++ C) (bsTop ++ bsB ++ bsC) out := by
  induction remTop generalizing bsTop ρ with
  | nil =>
    cases bsTop with
    | cons _ _ => simp at hTopLen
    | nil =>
      intro out
      let t' : Fin (treeBits w bsB + treeBits w bsC) → Bool := t
      have hout_eq : out =
          ac0Eval (graftCircuit w bsB bsC) (Fin.append (pairFst t') (pairSnd t')) := by
        funext idx
        change ac0Eval (castCircuit (genTreeBits_drop_length_eq w _ []) (genTreeBits_nil_eq w _)
          (graftCircuit w bsB bsC)) t _ = _
        refine (eval_castCircuit (genTreeBits_drop_length_eq w _ []) (genTreeBits_nil_eq w _)
          (graftCircuit w bsB bsC) t _).trans ?_
        congr 1
        funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · rw [Fin.append_left]; rfl
        · rw [Fin.append_right]; rfl
      have hsh' : ∀ z : V, z ∈ H.verts → z ∈ H'.verts → ρ z ≠ none := fun z h1 h2 =>
        (hsh z h1 h2).resolve_right (by simp)
      by_cases h0 : t' ⟨0, Nat.add_pos_left (treeBits_pos w bsB) _⟩ = true
      · have hl : ValidPairedLeaf X H H' w ρ B C bsB bsC t' := hv.1
        rw [validPairedLeaf_iff] at hl
        rw [ite_eq_left_iff.mpr fun h => (h h0).elim] at hl
        rw [hout_eq]
        exact eval_graftCircuit_valid hsh' hB_disj hC_disj hl.1 hl.2.1 (fun _ => hl.2.2)
      · have hl : ValidPairedLeaf X H H' w ρ B C bsB bsC t' := hv.1
        rw [validPairedLeaf_iff] at hl
        rw [ite_eq_right_iff.mpr fun h => (h0 h).elim] at hl
        have hf : ∀ idx, out idx = false := by
          intro idx; rw [hout_eq]
          exact eval_graftCircuit_allFalse w bsB bsC (pairFst t') (pairSnd t') (fun k => hl.1 _) idx
        refine ⟨funext fun c => ?_,
          allFalse_validSubtree (by simp [hBLen, hCLen]) (by simpa using hnd)
            (fun v hv' => hnone v (by simpa using hv')) hl.2 hf⟩
        have hall_root : ∀ (bs : List ℕ) (u : Fin (treeBits w bs) → Bool),
            (∀ idx, u idx = false) → treeRootWord u c = false := fun bs u hu => by
          cases bs <;> exact hu _
        have h1 : treeRootWord out c = false := hall_root (bsB ++ bsC) out hf
        have h2 : pairedRootWord t c = false := hall_root bsB (pairFst t') (fun _ => hl.1 _)
        rw [h1, h2]
  | cons v remTop' ih =>
    cases bsTop with
    | nil => simp at hTopLen
    | cons b bsTop' =>
      intro out
      have hTopLen' : remTop'.length = bsTop'.length := by simpa using hTopLen
      have hEqSub : treeBits w (bsTop' ++ bsB ++ bsC) =
          genTreeBits w (treeBits w (bsB ++ bsC)) (bsTop'.take bsTop'.length ++ []) := by
        rw [List.take_length, List.append_nil, genTreeBits_treeBits, List.append_assoc]
      have hroot_eq : treeRootWord out = genRootWord t := by
        funext c
        have hr := congrFun (eval_mapGenAtDepth_succ_root w (treeBits w bsB + treeBits w bsC)
          (treeBits w (bsB ++ bsC)) bsTop'.length b bsTop' []
          (castCircuit (genTreeBits_drop_length_eq w _ (b :: bsTop')) (genTreeBits_nil_eq w _)
            (graftCircuit w bsB bsC)) t) c
        refine Eq.trans ?_ hr
        dsimp only [out, graftLeavesCircuit]
        rw [treeRootWord_cons, genRootWord_apply]
        congr 1
      have hch_eq : ∀ i : Fin b, treeChild out i = fun idx =>
          ac0Eval (graftLeavesCircuit w bsTop' bsB bsC) (genChild t i) (Fin.cast hEqSub idx) := by
        intro i; funext k
        have hc := congrFun (eval_mapGenAtDepth_succ_child w (treeBits w bsB + treeBits w bsC)
          (treeBits w (bsB ++ bsC)) bsTop'.length b bsTop' []
          (castCircuit (genTreeBits_drop_length_eq w _ (b :: bsTop')) (genTreeBits_nil_eq w _)
            (graftCircuit w bsB bsC)) t i)
          (Fin.cast hEqSub k)
        refine Eq.trans ?_ hc
        dsimp only [out, graftLeavesCircuit]
        rw [treeChild_apply, genChild_apply]
        congr 1; apply Fin.ext
        dsimp only [Fin.cast, Fin.natAdd, finProdFinEquiv, Equiv.coe_fn_mk]
        congr 1; congr 1; exact congrArg (· * i.val) hEqSub
      rcases hv with ⟨hok, _, hex, hch, huniq, hcomp⟩
      have hnd' : (remTop' ++ B ++ C).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
      have hv_notin : v ∉ remTop' ++ B ++ C := (List.nodup_cons.mp (by simpa using hnd)).1
      have hch_false : ∀ i : Fin b,
          genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w bsB) _) bsTop'⟩ =
            false → ∀ k, treeChild out i k = false := by
        intro i hif k
        rw [hch_eq i]
        have hdrop : treeBits w bsB + treeBits w bsC =
            genTreeBits w (treeBits w bsB + treeBits w bsC) (bsTop'.drop bsTop'.length) := by
          rw [List.drop_length]; rfl
        have hout_eq : treeBits w (bsB ++ bsC) =
            genTreeBits w (treeBits w (bsB ++ bsC)) [] := rfl
        let Rdet := RandAC0.det (castCircuit hdrop hout_eq (graftCircuit w bsB bsC))
        have hnull : ∀ u, (∀ j, u j = false) → ∀ (_ : PUnit) j,
            ac0Eval (Rdet.circ ()) u j = false := by
          intro u hu _ j
          have hev := eval_castCircuit hdrop hout_eq (graftCircuit w bsB bsC) u j
          refine hev.trans ?_
          let u' : Fin (treeBits w bsB + treeBits w bsC) → Bool := fun q => u (Fin.cast hdrop q)
          have hu_eq : u' = Fin.append (pairFst u') (pairSnd u') := by
            funext q; refine Fin.addCases (fun _ => by rw [Fin.append_left]; rfl)
              (fun _ => by rw [Fin.append_right]; rfl) q
          change ac0Eval (graftCircuit w bsB bsC) u' (Fin.cast hout_eq.symm j) = false
          rw [hu_eq]
          exact eval_graftCircuit_allFalse w bsB bsC (pairFst u') (pairSnd u') (fun _ => hu _) _
        exact RandAC0.mapGenAtDepth_allFalse w _ _ bsTop'.length bsTop' [] Rdet hnull
          (genChild t i) (genTreeOK_bit0_false (hok.2.1 i) hif) () _
      have hch_live : ∀ i : Fin b,
          genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w bsB) _) bsTop'⟩ =
            true →
          treeRootWord (treeChild out i) = pairedRootWord (genChild t i) ∧
          ∃ x : Fin (partSize Δ n v),
            treeRootWord (treeChild out i) = encodeNatWord w x.val ∧
            ValidSubtree X (H ⊔ H') w (Function.update ρ v (some x))
              (remTop' ++ B ++ C) (bsTop' ++ bsB ++ bsC) (treeChild out i) := by
        intro i hi
        obtain ⟨x, hrx, _, _, hvx⟩ := hch i hi
        have ⟨hro, hvo⟩ := ih hTopLen' hnd'
          (fun z h1 h2 => by
            by_cases hzv : z = v
            · subst hzv; left; simp
            · rcases hsh z h1 h2 with hne | hmem
              · left; simpa [hzv] using hne
              · right; exact (List.mem_cons.mp hmem).resolve_left hzv)
          (fun u hu => by
            have hne : u ≠ v := fun h => hv_notin (h ▸ hu)
            rw [Function.update_of_ne hne]
            exact hnone u (List.mem_cons_of_mem v hu))
          hvx
        rw [hch_eq i]
        exact ⟨hro, x, hro.trans hrx, hvo⟩
      have hch_b0 : ∀ i : Fin b,
          treeChild out i ⟨0, treeBits_pos w (bsTop' ++ bsB ++ bsC)⟩ =
            genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w bsB) _)
              bsTop'⟩ := by
        intro i
        by_cases hi : genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w bsB) _)
            bsTop'⟩ = true
        · obtain ⟨_, x, hrx, _⟩ := hch_live i hi
          rw [hi, ← treeRootWord_bit0 (treeChild out i), hrx, encodeNatWord_zero]
        · have hif : genChild t i ⟨0, genTreeBits_pos w _ (Nat.add_pos_left (treeBits_pos w bsB) _)
              bsTop'⟩ = false := Bool.eq_false_iff.mpr hi
          rw [hif, hch_false i hif]
      have hok_out : TreeOK w (b :: (bsTop' ++ bsB ++ bsC)) out := by
        refine ⟨hroot_eq ▸ hok.1, fun i => ?_, fun h0 idx => ?_⟩
        · by_cases hi : genChild t i ⟨0, genTreeBits_pos w _
              (Nat.add_pos_left (treeBits_pos w bsB) _) bsTop'⟩ = true
          · obtain ⟨_, _, _, hvx⟩ := hch_live i hi; exact validSubtree_treeOK hvx
          · exact allFalse_treeOK w _ _ (hch_false i (Bool.eq_false_iff.mpr hi))
        · have ht0 : genRootWord t 0 = false := hroot_eq ▸ h0
          have htall := hok.2.2 ht0
          refine Fin.addCases (m := w + 1) (n := b * treeBits w (bsTop' ++ bsB ++ bsC))
            (fun c => ?_) (fun p => ?_) idx
          · change treeRootWord out c = false; rw [hroot_eq]; exact htall _
          · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
            change treeChild out i k = false
            exact hch_false i (htall _) k
      refine ⟨hroot_eq, hok_out, hroot_eq.symm ▸ hex rfl, ?_, ?_, ?_⟩
      · intro i hi; rw [hch_b0 i] at hi; exact (hch_live i hi).2
      · intro i₁ i₂ h1 h2 hEq
        rw [hch_b0 i₁] at h1; rw [hch_b0 i₂] at h2
        rw [(hch_live i₁ h1).1, (hch_live i₂ h2).1] at hEq
        exact huniq i₁ i₂ h1 h2 hEq
      · intro x hx
        obtain ⟨i, hi, hri⟩ := hcomp x hx
        exact ⟨i, by rw [hch_b0 i]; exact hi, ((hch_live i hi).1).trans hri⟩

end PruneAndGraft


end

end Papers.lipics_ipec_2019_24
