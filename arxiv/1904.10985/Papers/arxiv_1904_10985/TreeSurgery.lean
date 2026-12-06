module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_10985.LOCC
import Papers.arxiv_1904_10985.MatrixSum
import Papers.arxiv_1904_10985.POVMExtremal
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Root-subtree surgery and post-measurement ensembles for fine-grained LOCC protocols

This module provides the protocol-tree surgery primitives shared by the first compression method
(`FirstMethod`) and the infinite-depth exact-success-probability mixing construction
(`MainResults`):

- `trivialLeafProtocol`: a 0-round protocol whose root is immediately a leaf.
- `subtree P k`: the continuation LOCC protocol of `P` conditioned on root outcome `k`, with
  exact Gram-matrix and `successProb` decompositions.
- `glueRoot p₀ o₀ nextD A hA Q`: glues a root measurement `(p₀, nextD, A)` to continuation
  protocols `Q k`, preserving depth, width, local dimension bounds, termination, and computing
  `successProb` branch-by-branch.
- `postEnsemble`: the normalized post-measurement state ensemble conditioned on a positive-prob
  local Kraus outcome `A` on party `p₀`.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder
open Matrix Finset

section TreeSurgery

/-! ### 0. List and `submatrix` cast helpers -/

private theorem dropLast_append_singleton (u : List ℕ) (k : ℕ) :
    (u ++ [k]).dropLast = u := by
  simp [List.dropLast_append_of_ne_nil]

private theorem getLast_append_singleton (u : List ℕ) (k : ℕ) (h : u ++ [k] ≠ []) :
    (u ++ [k]).getLast h = k :=
  List.getLast_append_singleton u

private theorem multiIdx_val_eq_of_eq {m : ℕ} {d : Fin m → ℕ} (y : MultiIdx d)
    {p q : Fin m} (h : p = q) : (y p).val = (y q).val := by
  subst h; rfl

private theorem submatrix_cast_eq_zero_iff {r₁ r₂ c₁ c₂ : ℕ} (hr : r₁ = r₂) (hc : c₁ = c₂)
    (M : Matrix (Fin r₂) (Fin c₂) ℂ) :
    M.submatrix (Fin.cast hr) (Fin.cast hc) = 0 ↔ M = 0 := by
  subst hr; subst hc; rfl

/-! ### 1. Trivial 0-round leaf protocol -/

/-- A trivial 0-round protocol whose root is immediately a leaf emitting `o₀`. -/
def trivialLeafProtocol {m : ℕ} (d₀ : Fin m → ℕ) {O : Type*} (p₀ : Fin m) (o₀ : O) :
    FineGrainedLOCC m d₀ O where
  isLeaf _ := true
  outcome _ := o₀
  party _ := p₀
  nextDim _ _ := 0
  kraus _ _ := 0
  completeness _ hv := Bool.noConfusion hv

theorem trivialLeafProtocol_hasDepthAtMost {m : ℕ} (d₀ : Fin m → ℕ) {O : Type*}
    (p₀ : Fin m) (o₀ : O) (ℓ : ℕ) : (trivialLeafProtocol d₀ p₀ o₀).HasDepthAtMost ℓ :=
  (FineGrainedLOCC.hasDepthAtMost_iff _ _).mpr fun _ _ _ => rfl

theorem trivialLeafProtocol_hasWidthAtMost {m : ℕ} (d₀ : Fin m → ℕ) {O : Type*}
    (p₀ : Fin m) (o₀ : O) (B : ℕ → ℕ) : (trivialLeafProtocol d₀ p₀ o₀).HasWidthAtMost B :=
  (FineGrainedLOCC.hasWidthAtMost_iff _ _).mpr fun _ _ hv => Bool.noConfusion hv

theorem trivialLeafProtocol_dims_le {m : ℕ} {d₀ M : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (hd₀ : ∀ j, d₀ j ≤ M j) (v : List ℕ) (j : Fin m) :
    (trivialLeafProtocol d₀ p₀ o₀).dims v j ≤ M j := by
  induction v with
  | nil => exact hd₀ j
  | cons a rest ih =>
    change Function.update ((trivialLeafProtocol d₀ p₀ o₀).dims rest) p₀ 0 j ≤ M j
    by_cases h : j = p₀
    · subst h; simp
    · simpa [h] using ih

/-! ### 2. Root-subtree extraction (`subtree`) -/

/-- Helper: dimensions along the `k`-th root subtree agree with `P.dims (v ++ [k])`. -/
theorem subtree_dimsOf {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (k : ℕ) (v : List ℕ) :
    dimsOf (Function.update d₀ (P.party []) (P.nextDim [] k))
      (fun u => P.party (u ++ [k])) (fun u j => P.nextDim (u ++ [k]) j) v =
      P.dims (v ++ [k]) := by
  induction v with
  | nil => rfl
  | cons a rest ih =>
    rw [List.cons_append]
    change Function.update (dimsOf (Function.update d₀ (P.party []) (P.nextDim [] k))
        (fun u => P.party (u ++ [k])) (fun u j => P.nextDim (u ++ [k]) j) rest)
        (P.party (rest ++ [k])) (P.nextDim (rest ++ [k]) a) =
      Function.update (P.dims (rest ++ [k])) (P.party (rest ++ [k])) (P.nextDim (rest ++ [k]) a)
    rw [ih]

/-- The continuation protocol of `P` conditioned on root measurement outcome `k`. -/
noncomputable def subtree {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (k : ℕ) :
    FineGrainedLOCC m (Function.update d₀ (P.party []) (P.nextDim [] k)) O where
  isLeaf u := P.isLeaf (u ++ [k])
  outcome u := P.outcome (u ++ [k])
  party u := P.party (u ++ [k])
  nextDim u j := P.nextDim (u ++ [k]) j
  kraus u j := (P.kraus (u ++ [k]) j).submatrix (Fin.cast rfl)
    (Fin.cast (congrFun (subtree_dimsOf P k u) (P.party (u ++ [k]))))
  completeness u hu := by
    let e := Fin.cast (congrFun (subtree_dimsOf P k u) (P.party (u ++ [k])))
    let L : Matrix (Fin (P.dims (u ++ [k]) (P.party (u ++ [k]))))
        (Fin (P.dims (u ++ [k]) (P.party (u ++ [k])))) ℂ →ₗ[ℝ]
        Matrix (Fin (dimsOf (Function.update d₀ (P.party []) (P.nextDim [] k))
          (fun w => P.party (w ++ [k])) (fun w j => P.nextDim (w ++ [k]) j) u
          (P.party (u ++ [k]))))
          (Fin (dimsOf (Function.update d₀ (P.party []) (P.nextDim [] k))
            (fun w => P.party (w ++ [k])) (fun w j => P.nextDim (w ++ [k]) j) u
            (P.party (u ++ [k])))) ℂ :=
      { toFun := fun M => M.submatrix e e
        map_add' := fun A B => by ext a b; simp
        map_smul' := fun c A => by ext a b; simp }
    have h1 := (P.completeness (u ++ [k]) hu).map L L.continuous_of_finiteDimensional
    have hL1 : L 1 = 1 := by
      ext a b
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, submatrix_apply, Matrix.one_apply,
        e, Fin.cast_inj]
    rw [hL1] at h1
    refine h1.congr_fun fun j => ?_
    ext a b
    simp only [L, e, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      conjTranspose_apply, submatrix_apply, Fin.cast_eq_self]

theorem subtree_dims {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (k : ℕ) (u : List ℕ) :
    (subtree P k).dims u = P.dims (u ++ [k]) :=
  subtree_dimsOf P k u

theorem subtree_outcome {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (k : ℕ) (u : List ℕ) :
    (subtree P k).outcome u = P.outcome (u ++ [k]) := by rfl

theorem subtree_isLeaf {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (k : ℕ) (u : List ℕ) :
    (subtree P k).isLeaf u = P.isLeaf (u ++ [k]) := by rfl

theorem subtree_party {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (k : ℕ) (u : List ℕ) :
    (subtree P k).party u = P.party (u ++ [k]) := by rfl

theorem subtree_isActive {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (hroot : P.isLeaf [] = false) (k : ℕ) (u : List ℕ) :
    (subtree P k).IsActive u ↔ P.IsActive (u ++ [k]) := by
  induction u with
  | nil =>
    rw [List.nil_append, FineGrainedLOCC.isActive_cons]
    exact ⟨fun _ => ⟨P.isActive_nil, hroot⟩, fun _ => (subtree P k).isActive_nil⟩
  | cons a rest ih =>
    rw [List.cons_append, FineGrainedLOCC.isActive_cons, FineGrainedLOCC.isActive_cons,
      subtree_isLeaf]
    exact and_congr ih Iff.rfl

theorem subtree_isLeafNode {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (hroot : P.isLeaf [] = false) (k : ℕ) (u : List ℕ) :
    (subtree P k).IsLeafNode u ↔ P.IsLeafNode (u ++ [k]) :=
  and_congr (subtree_isActive P hroot k u) (by rw [subtree_isLeaf])

theorem subtree_hasDepthAtMost {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (hroot : P.isLeaf [] = false) {ℓ : ℕ}
    (hℓ : P.HasDepthAtMost (ℓ + 1)) (k : ℕ) : (subtree P k).HasDepthAtMost ℓ :=
  (FineGrainedLOCC.hasDepthAtMost_iff _ _).mpr fun u hlen hu => by
    rw [subtree_isLeaf]
    exact (FineGrainedLOCC.hasDepthAtMost_iff _ _).mp hℓ (u ++ [k]) (by simp [hlen])
      ((subtree_isActive P hroot k u).mp hu)

theorem subtree_hasWidthAtMost {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (hroot : P.isLeaf [] = false) {B : ℕ → ℕ}
    (hW : P.HasWidthAtMost B) (k : ℕ) : (subtree P k).HasWidthAtMost B :=
  (FineGrainedLOCC.hasWidthAtMost_iff _ _).mpr fun u hu hnl => by
    have huP : P.IsActive (u ++ [k]) := (subtree_isActive P hroot k u).mp hu
    have hnlP : P.isLeaf (u ++ [k]) = false := by rwa [← subtree_isLeaf]
    obtain ⟨hf, hc⟩ := (FineGrainedLOCC.hasWidthAtMost_iff _ _).mp hW (u ++ [k]) huP hnlP
    have hset : {j : ℕ | (subtree P k).kraus u j ≠ 0} = {j : ℕ | P.kraus (u ++ [k]) j ≠ 0} := by
      ext j
      simp only [Set.mem_ofPred_eq, ne_eq]
      exact not_congr (submatrix_cast_eq_zero_iff rfl
        (congrFun (subtree_dimsOf P k u) (P.party (u ++ [k]))) (P.kraus (u ++ [k]) j))
    have hdim : (subtree P k).dims u ((subtree P k).party u) =
        P.dims (u ++ [k]) (P.party (u ++ [k])) := by
      rw [subtree_party, subtree_dims]
    rw [hset, hdim]
    exact ⟨hf, hc⟩

theorem subtree_cumKraus_eq {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (k : ℕ) (u : List ℕ) :
    ((subtree P k).cumKraus u).submatrix
        (fun x j => Fin.cast (congrFun (subtree_dims P k u) j).symm (x j)) id *
      localOp (P.party []) (P.kraus [] k) = P.cumKraus (u ++ [k]) := by
  induction u with
  | nil =>
    rw [FineGrainedLOCC.cumKraus_nil]
    let e0 : MultiIdx (P.dims ([] ++ [k])) ≃ MultiIdx ((subtree P k).dims []) :=
      Equiv.piCongrRight fun j => finCongr (congrFun (subtree_dims P k []) j).symm
    ext y x
    rw [Matrix.mul_apply]
    simp only [submatrix_apply, id_eq, Matrix.one_apply]
    have hRHS : P.cumKraus ([] ++ [k]) y x = localOp (P.party []) (P.kraus [] k) y x := by
      change P.cumKraus [k] y x = _
      rw [FineGrainedLOCC.cumKraus_cons, FineGrainedLOCC.cumKraus_nil, Matrix.mul_one]
    have he0 : (fun j => Fin.cast (congrFun (subtree_dims P k []) j).symm (y j)) = e0 y := by
      funext j; rfl
    rw [hRHS, he0, Finset.sum_eq_single (e0 y)]
    · simp only [↓reduceIte, one_mul]
      have hy : e0 y = y := by funext j; exact Fin.ext rfl
      rw [hy]
    · intro z _ hzy
      rw [ite_eq_right_iff.mpr fun h => absurd h.symm hzy, zero_mul]
    · intro h; exact absurd (Finset.mem_univ (e0 y)) h
  | cons a rest ih =>
    have hRHS : P.cumKraus ((a :: rest) ++ [k]) =
        localOp (P.party (rest ++ [k])) (P.kraus (rest ++ [k]) a) * P.cumKraus (rest ++ [k]) := by
      change P.cumKraus (a :: (rest ++ [k])) = _
      rw [FineGrainedLOCC.cumKraus_cons]
    rw [hRHS, ← ih, ← Matrix.mul_assoc]
    congr 1
    let ev : MultiIdx (P.dims (rest ++ [k])) ≃ MultiIdx ((subtree P k).dims rest) :=
      Equiv.piCongrRight fun j => finCongr (congrFun (subtree_dims P k rest) j).symm
    ext y x
    rw [submatrix_apply, id_eq, FineGrainedLOCC.cumKraus_cons, Matrix.mul_apply, Matrix.mul_apply,
      ← ev.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hev : (fun j => Fin.cast (congrFun (subtree_dims P k rest) j).symm (z j)) = ev z := by
      funext j; rfl
    rw [submatrix_apply, id_eq, hev]
    congr 1
    rw [localOp_apply, localOp_apply]
    by_cases h1 : (splitPartyUpdate ((subtree P k).dims rest) ((subtree P k).party rest)
        ((subtree P k).nextDim rest a)
        (fun j => Fin.cast (congrFun (subtree_dims P k (a :: rest)) j).symm (y j))).2 =
      (splitParty ((subtree P k).dims rest) ((subtree P k).party rest) (ev z)).2
    · have h2 : (splitPartyUpdate (P.dims (rest ++ [k])) (P.party (rest ++ [k]))
          (P.nextDim (rest ++ [k]) a) y).2 =
        (splitParty (P.dims (rest ++ [k])) (P.party (rest ++ [k])) z).2 := by
        funext j
        have hj := congrFun h1 ⟨j.1, by simpa [subtree_party] using j.2⟩
        have hj' := congrArg Fin.val hj
        simp only [splitPartyUpdate_snd, splitParty_snd] at hj' ⊢
        exact Fin.ext hj'
      simp only [h1, h2, ↓reduceIte]
      change P.kraus (rest ++ [k]) a _ _ = P.kraus (rest ++ [k]) a _ _
      apply congr_arg₂ (P.kraus (rest ++ [k]) a)
      · exact Fin.ext (by
          change ((splitPartyUpdate ((subtree P k).dims rest) ((subtree P k).party rest)
            ((subtree P k).nextDim rest a) _).1).val =
            ((splitPartyUpdate (P.dims (rest ++ [k])) (P.party (rest ++ [k]))
              (P.nextDim (rest ++ [k]) a) y).1).val
          rw [splitPartyUpdate_fst, splitPartyUpdate_fst]; rfl)
      · exact Fin.ext (by
          change ((splitParty ((subtree P k).dims rest) ((subtree P k).party rest)
            (ev z)).1).val = ((splitParty (P.dims (rest ++ [k])) (P.party (rest ++ [k])) z).1).val
          rw [splitParty_fst, splitParty_fst]; rfl)
    · have h2 : ¬ (splitPartyUpdate (P.dims (rest ++ [k])) (P.party (rest ++ [k]))
          (P.nextDim (rest ++ [k]) a) y).2 =
        (splitParty (P.dims (rest ++ [k])) (P.party (rest ++ [k])) z).2 := by
        intro h2eq; apply h1
        funext j
        have hj := congrFun h2eq ⟨j.1, by simpa [subtree_party] using j.2⟩
        have hj' := congrArg Fin.val hj
        simp only [splitPartyUpdate_snd, splitParty_snd] at hj' ⊢
        exact Fin.ext hj'
      simp only [h1, h2, ↓reduceIte]

theorem subtree_cumKraus_gram {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) (k : ℕ) (u : List ℕ) :
    ((subtree P k).cumKraus u * localOp (P.party []) (P.kraus [] k))ᴴ *
      ((subtree P k).cumKraus u * localOp (P.party []) (P.kraus [] k)) =
      (P.cumKraus (u ++ [k]))ᴴ * P.cumKraus (u ++ [k]) := by
  rw [← subtree_cumKraus_eq P k u]
  let e : MultiIdx (P.dims (u ++ [k])) ≃ MultiIdx ((subtree P k).dims u) :=
    Equiv.piCongrRight fun j => finCongr (congrFun (subtree_dims P k u) j).symm
  have hmul : ∀ (y : MultiIdx (P.dims (u ++ [k]))) (x : MultiIdx d₀),
      (((subtree P k).cumKraus u).submatrix
          (fun z j => Fin.cast (congrFun (subtree_dims P k u) j).symm (z j)) id *
        localOp (P.party []) (P.kraus [] k)) y x =
        ((subtree P k).cumKraus u * localOp (P.party []) (P.kraus [] k)) (e y) x := fun y x => by
    simp only [Matrix.mul_apply, submatrix_apply, id_eq]
    have hey : (fun j => Fin.cast (congrFun (subtree_dims P k u) j).symm (y j)) = e y := by
      funext j; rfl
    rw [hey]
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, hmul]
  exact (e.sum_comp fun z =>
    star (((subtree P k).cumKraus u * localOp (P.party []) (P.kraus [] k)) z a) *
      ((subtree P k).cumKraus u * localOp (P.party []) (P.kraus [] k)) z b).symm

/-- One-round decomposition of `P.successProb S` when the root of `P` is an internal node. -/
theorem successProb_eq_tsum_subtree {m n : ℕ} {d₀ : Fin m → ℕ}
    (P : FineGrainedLOCC m d₀ (Fin n)) (hroot : P.isLeaf [] = false)
    (S : StateEnsemble m d₀ n) :
    P.successProb S = ∑' k : ℕ, ∑' u : {u : List ℕ // (subtree P k).IsLeafNode u},
      S.prob ((subtree P k).outcome u.1) *
        ((subtree P k).cumCP u.1 (localOp (P.party []) (P.kraus [] k) *
          S.state ((subtree P k).outcome u.1) *
          (localOp (P.party []) (P.kraus [] k))ᴴ)).trace.re := by
  have hne_of_leaf : ∀ v : {v : List ℕ // P.IsLeafNode v}, v.1 ≠ [] := fun v h0 => by
    have ht := v.2.2; rw [h0, hroot] at ht; exact Bool.noConfusion ht
  let e : (Σ k : ℕ, {u : List ℕ // (subtree P k).IsLeafNode u}) ≃
      {v : List ℕ // P.IsLeafNode v} :=
    { toFun := fun ⟨k, u⟩ => ⟨u.1 ++ [k], (subtree_isLeafNode P hroot k u.1).mp u.2⟩
      invFun := fun v =>
        ⟨v.1.getLast (hne_of_leaf v), v.1.dropLast,
          (subtree_isLeafNode P hroot _ _).mpr
            (by simpa only [List.dropLast_append_getLast (hne_of_leaf v)] using v.2)⟩
      left_inv := fun ⟨k, u⟩ => by
        dsimp only
        refine Sigma.ext (getLast_append_singleton u.1 k _) ?_
        apply (Subtype.heq_iff_coe_eq (fun _ => by
          change (subtree P ((u.1 ++ [k]).getLast _)).IsLeafNode _ ↔ (subtree P k).IsLeafNode _
          rw [getLast_append_singleton u.1 k _])).mpr
        exact dropLast_append_singleton u.1 k
      right_inv := fun v => Subtype.ext (List.dropLast_append_getLast (hne_of_leaf v)) }
  have hterm : ∀ (k : ℕ) (u : {u : List ℕ // (subtree P k).IsLeafNode u}),
      S.prob ((subtree P k).outcome u.1) *
        ((subtree P k).cumCP u.1 (localOp (P.party []) (P.kraus [] k) *
          S.state ((subtree P k).outcome u.1) *
          (localOp (P.party []) (P.kraus [] k))ᴴ)).trace.re =
      S.prob (P.outcome (u.1 ++ [k])) *
        (P.cumCP (u.1 ++ [k]) (S.state (P.outcome (u.1 ++ [k])))).trace.re := fun k u => by
    rw [subtree_outcome]
    congr 2
    simp only [FineGrainedLOCC.cumCP_apply]
    have hL : (subtree P k).cumKraus u.1 * (localOp (P.party []) (P.kraus [] k) *
        S.state (P.outcome (u.1 ++ [k])) * (localOp (P.party []) (P.kraus [] k))ᴴ) *
        ((subtree P k).cumKraus u.1)ᴴ =
      ((subtree P k).cumKraus u.1 * localOp (P.party []) (P.kraus [] k)) *
        S.state (P.outcome (u.1 ++ [k])) *
        ((subtree P k).cumKraus u.1 * localOp (P.party []) (P.kraus [] k))ᴴ := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hL, Matrix.trace_mul_comm (((subtree P k).cumKraus u.1 *
        localOp (P.party []) (P.kraus [] k)) * S.state (P.outcome (u.1 ++ [k]))),
      Matrix.trace_mul_comm (P.cumKraus (u.1 ++ [k]) * S.state (P.outcome (u.1 ++ [k]))),
      ← Matrix.mul_assoc ((subtree P k).cumKraus u.1 * localOp (P.party []) (P.kraus [] k))ᴴ,
      ← Matrix.mul_assoc (P.cumKraus (u.1 ++ [k]))ᴴ, subtree_cumKraus_gram]
  have hsig : Summable (fun p : Σ k : ℕ, {u : List ℕ // (subtree P k).IsLeafNode u} =>
      S.prob (P.outcome (p.2.1 ++ [p.1])) *
        (P.cumCP (p.2.1 ++ [p.1]) (S.state (P.outcome (p.2.1 ++ [p.1])))).trace.re) :=
    (e.summable_iff.mpr (P.summable_successProb S)).congr fun _ => rfl
  have hfib : ∀ k : ℕ,
      Summable (fun u : {u : List ℕ // (subtree P k).IsLeafNode u} =>
        S.prob (P.outcome (u.1 ++ [k])) *
          (P.cumCP (u.1 ++ [k]) (S.state (P.outcome (u.1 ++ [k])))).trace.re) := fun k => by
    let g : {u : List ℕ // (subtree P k).IsLeafNode u} → {v : List ℕ // P.IsLeafNode v} :=
      fun u => ⟨u.1 ++ [k], (subtree_isLeafNode P hroot k u.1).mp u.2⟩
    have hg : Function.Injective g := fun x y h =>
      Subtype.ext (List.append_inj_left' (congrArg Subtype.val h) rfl)
    exact ((P.summable_successProb S).comp_injective hg).congr fun _ => rfl
  have hstep : P.successProb S =
      ∑' p : Σ k : ℕ, {u : List ℕ // (subtree P k).IsLeafNode u},
        S.prob (P.outcome (p.2.1 ++ [p.1])) *
          (P.cumCP (p.2.1 ++ [p.1]) (S.state (P.outcome (p.2.1 ++ [p.1])))).trace.re := by
    rw [P.successProb_eq_tsum S]
    exact (e.tsum_eq fun v => S.prob (P.outcome v.1) *
      (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re).symm
  rw [hstep, hsig.tsum_sigma' hfib]
  refine tsum_congr fun k => tsum_congr fun u => (hterm k u).symm

/-! ### 3. Root gluing (`glueRoot`) -/

/-- Glue a root measurement `(p₀, nextD, A)` with continuation protocols `Q k` at depth `≥ 1`. -/
noncomputable def glueRoot {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) :
    FineGrainedLOCC m d₀ O :=
  let isLeafG : List ℕ → Bool := fun v =>
    if h : v = [] then false else (Q (v.getLast h)).isLeaf v.dropLast
  let outcomeG : List ℕ → O := fun v =>
    if h : v = [] then o₀ else (Q (v.getLast h)).outcome v.dropLast
  let partyG : List ℕ → Fin m := fun v =>
    if h : v = [] then p₀ else (Q (v.getLast h)).party v.dropLast
  let nextDimG : List ℕ → ℕ → ℕ := fun v j =>
    if h : v = [] then nextD j else (Q (v.getLast h)).nextDim v.dropLast j
  have hdims_app : ∀ k u, dimsOf d₀ partyG nextDimG (u ++ [k]) = (Q k).dims u := fun k u => by
    induction u with
    | nil =>
      change Function.update d₀ (partyG []) (nextDimG [] k) = Function.update d₀ p₀ (nextD k)
      rfl
    | cons a rest ih =>
      have hne : rest ++ [k] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      change Function.update (dimsOf d₀ partyG nextDimG (rest ++ [k]))
          (partyG (rest ++ [k])) (nextDimG (rest ++ [k]) a) = _
      rw [ih]
      simp only [partyG, nextDimG, hne, ↓reduceDIte, dropLast_append_singleton]
      have hgl : (rest ++ [k]).getLast hne = k := getLast_append_singleton rest k hne
      generalize (rest ++ [k]).getLast hne = k' at hgl ⊢
      subst hgl; rfl
  have hdims_ne : ∀ (v : List ℕ) (h : v ≠ []),
      dimsOf d₀ partyG nextDimG v = (Q (v.getLast h)).dims v.dropLast := fun v h => by
    have h1 := hdims_app (v.getLast h) v.dropLast
    rwa [List.dropLast_append_getLast h] at h1
  { isLeaf := isLeafG
    outcome := outcomeG
    party := partyG
    nextDim := nextDimG
    kraus := fun v j =>
      if h : v = [] then
        (A j).submatrix (Fin.cast (by subst h; rfl)) (Fin.cast (by subst h; rfl))
      else
        ((Q (v.getLast h)).kraus v.dropLast j).submatrix
          (Fin.cast (by simp only [nextDimG, h, ↓reduceDIte]))
          (Fin.cast (by rw [hdims_ne v h]; simp only [partyG, h, ↓reduceDIte]))
    completeness := fun v hv => by
      by_cases h : v = []
      · subst h
        refine hA.congr_fun fun j => ?_
        ext a b
        simp only [↓reduceDIte, Matrix.mul_apply, conjTranspose_apply, submatrix_apply,
          Fin.cast_eq_self]
        rfl
      · have hu : (Q (v.getLast h)).isLeaf v.dropLast = false := by
          simpa only [isLeafG, h, ↓reduceDIte] using hv
        have hcomp := (Q (v.getLast h)).completeness v.dropLast hu
        let e : Fin (dimsOf d₀ partyG nextDimG v (partyG v)) ≃
            Fin ((Q (v.getLast h)).dims v.dropLast ((Q (v.getLast h)).party v.dropLast)) :=
          finCongr (by rw [hdims_ne v h]; simp only [partyG, h, ↓reduceDIte])
        let L : Matrix (Fin ((Q (v.getLast h)).dims v.dropLast
              ((Q (v.getLast h)).party v.dropLast)))
            (Fin ((Q (v.getLast h)).dims v.dropLast
              ((Q (v.getLast h)).party v.dropLast))) ℂ →ₗ[ℝ]
            Matrix (Fin (dimsOf d₀ partyG nextDimG v (partyG v)))
              (Fin (dimsOf d₀ partyG nextDimG v (partyG v))) ℂ :=
          { toFun := fun M => M.submatrix e e
            map_add' := fun X Y => by ext a b; simp
            map_smul' := fun c X => by ext a b; simp }
        have h1 := hcomp.map L L.continuous_of_finiteDimensional
        have hL1 : L 1 = 1 := by
          ext a b
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, submatrix_apply, Matrix.one_apply,
            Equiv.apply_eq_iff_eq]
        rw [hL1] at h1
        refine h1.congr_fun fun j => ?_
        ext a b
        simp only [L, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte,
          Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
        let er : Fin (nextDimG v j) ≃ Fin ((Q (v.getLast h)).nextDim v.dropLast j) :=
          finCongr (by simp only [nextDimG, h, ↓reduceDIte])
        rw [← er.sum_comp]
        refine Finset.sum_congr rfl fun r _ => rfl }

theorem glueRoot_isLeaf_nil {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) :
    (glueRoot p₀ o₀ nextD A hA Q).isLeaf [] = false := by rfl

theorem glueRoot_isLeaf_append {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) :
    (glueRoot p₀ o₀ nextD A hA Q).isLeaf (u ++ [k]) = (Q k).isLeaf u := by
  have hne : u ++ [k] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  change (if h : u ++ [k] = [] then false
      else (Q ((u ++ [k]).getLast h)).isLeaf (u ++ [k]).dropLast) = (Q k).isLeaf u
  simp only [hne, ↓reduceDIte, dropLast_append_singleton]
  have hgl : (u ++ [k]).getLast hne = k := getLast_append_singleton u k hne
  generalize (u ++ [k]).getLast hne = k' at hgl ⊢
  subst hgl; rfl

theorem glueRoot_outcome_append {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) :
    (glueRoot p₀ o₀ nextD A hA Q).outcome (u ++ [k]) = (Q k).outcome u := by
  have hne : u ++ [k] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  change (if h : u ++ [k] = [] then o₀ else (Q ((u ++ [k]).getLast h)).outcome (u ++ [k]).dropLast)
    = (Q k).outcome u
  simp only [hne, ↓reduceDIte, dropLast_append_singleton]
  have hgl : (u ++ [k]).getLast hne = k := getLast_append_singleton u k hne
  generalize (u ++ [k]).getLast hne = k' at hgl ⊢
  subst hgl; rfl

theorem glueRoot_party_nil {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) :
    (glueRoot p₀ o₀ nextD A hA Q).party [] = p₀ := by rfl

theorem glueRoot_party_append {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) :
    (glueRoot p₀ o₀ nextD A hA Q).party (u ++ [k]) = (Q k).party u := by
  have hne : u ++ [k] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  change (if h : u ++ [k] = [] then p₀ else (Q ((u ++ [k]).getLast h)).party (u ++ [k]).dropLast)
    = (Q k).party u
  simp only [hne, ↓reduceDIte, dropLast_append_singleton]
  have hgl : (u ++ [k]).getLast hne = k := getLast_append_singleton u k hne
  generalize (u ++ [k]).getLast hne = k' at hgl ⊢
  subst hgl; rfl

theorem glueRoot_nextDim_append {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) (j : ℕ) :
    (glueRoot p₀ o₀ nextD A hA Q).nextDim (u ++ [k]) j = (Q k).nextDim u j := by
  have hne : u ++ [k] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  change (if h : u ++ [k] = [] then nextD j
    else (Q ((u ++ [k]).getLast h)).nextDim (u ++ [k]).dropLast j) = (Q k).nextDim u j
  simp only [hne, ↓reduceDIte, dropLast_append_singleton]
  have hgl : (u ++ [k]).getLast hne = k := getLast_append_singleton u k hne
  generalize (u ++ [k]).getLast hne = k' at hgl ⊢
  subst hgl; rfl

theorem glueRoot_dims {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) :
    (glueRoot p₀ o₀ nextD A hA Q).dims (u ++ [k]) = (Q k).dims u := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    change Function.update ((glueRoot p₀ o₀ nextD A hA Q).dims (rest ++ [k]))
        ((glueRoot p₀ o₀ nextD A hA Q).party (rest ++ [k]))
        ((glueRoot p₀ o₀ nextD A hA Q).nextDim (rest ++ [k]) a) = _
    rw [ih, glueRoot_party_append, glueRoot_nextDim_append]

private theorem glueRoot_kraus_append {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) (j : ℕ) :
    (glueRoot p₀ o₀ nextD A hA Q).kraus (u ++ [k]) j =
      ((Q k).kraus u j).submatrix
        (Fin.cast (glueRoot_nextDim_append p₀ o₀ nextD A hA Q k u j))
        (Fin.cast (show (glueRoot p₀ o₀ nextD A hA Q).dims (u ++ [k])
            ((glueRoot p₀ o₀ nextD A hA Q).party (u ++ [k])) = (Q k).dims u ((Q k).party u) by
          rw [glueRoot_dims, glueRoot_party_append])) := by
  have hne : u ++ [k] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (M : Matrix (Fin a₂) (Fin b₂) ℂ) (x : Fin a₁) (y : Fin b₁),
      M.submatrix (Fin.cast ha) (Fin.cast hb) x y = M (Fin.cast ha x) (Fin.cast hb y) :=
    fun _ _ _ _ _ => rfl
  ext x y
  change (if h : u ++ [k] = [] then _ else
    ((Q ((u ++ [k]).getLast h)).kraus (u ++ [k]).dropLast j).submatrix
      (Fin.cast _) (Fin.cast _)) x y = _
  simp only [hne, ↓reduceDIte, submatrix_apply]
  have hk_eq : (u ++ [k]).getLast hne = k := List.getLast_append_singleton u
  have hu_eq : (u ++ [k]).dropLast = u := dropLast_append_singleton u k
  generalize_proofs hr1 hc1
  revert hr1 hc1
  rw [hk_eq, hu_eq]
  intro hr1 hc1
  rfl

theorem glueRoot_dims_le {m : ℕ} {d₀ M : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O)
    (hd₀ : ∀ j, d₀ j ≤ M j) (hQ : ∀ k u j, (Q k).dims u j ≤ M j) (v : List ℕ) (j : Fin m) :
    (glueRoot p₀ o₀ nextD A hA Q).dims v j ≤ M j := by
  by_cases h : v = []
  · subst h; exact hd₀ j
  · rw [← List.dropLast_append_getLast h, glueRoot_dims]
    exact hQ _ _ j

theorem glueRoot_isActive_append {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) :
    (glueRoot p₀ o₀ nextD A hA Q).IsActive (u ++ [k]) ↔ (Q k).IsActive u := by
  induction u with
  | nil =>
    change (glueRoot p₀ o₀ nextD A hA Q).IsActive [k] ↔ True
    rw [FineGrainedLOCC.isActive_cons]
    exact ⟨fun _ => trivial,
      fun _ => ⟨(glueRoot p₀ o₀ nextD A hA Q).isActive_nil,
        glueRoot_isLeaf_nil p₀ o₀ nextD A hA Q⟩⟩
  | cons a rest ih =>
    rw [List.cons_append, FineGrainedLOCC.isActive_cons, FineGrainedLOCC.isActive_cons,
      glueRoot_isLeaf_append]
    exact and_congr ih Iff.rfl

theorem glueRoot_isLeafNode_append {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) :
    (glueRoot p₀ o₀ nextD A hA Q).IsLeafNode (u ++ [k]) ↔ (Q k).IsLeafNode u :=
  and_congr (glueRoot_isActive_append p₀ o₀ nextD A hA Q k u)
    (by rw [glueRoot_isLeaf_append])

theorem glueRoot_hasDepthAtMost {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) {ℓ : ℕ}
    (hQ : ∀ k, (Q k).HasDepthAtMost ℓ) :
    (glueRoot p₀ o₀ nextD A hA Q).HasDepthAtMost (ℓ + 1) :=
  (FineGrainedLOCC.hasDepthAtMost_iff _ _).mpr fun v hlen hv => by
    have hne : v ≠ [] := fun h0 => by simp [h0] at hlen
    rw [← List.dropLast_append_getLast hne] at hlen hv ⊢
    rw [glueRoot_isLeaf_append]
    rw [List.length_append, List.length_singleton] at hlen
    have hu_len : v.dropLast.length = ℓ := by omega
    have hu_act := (glueRoot_isActive_append p₀ o₀ nextD A hA Q _ _).mp hv
    exact (FineGrainedLOCC.hasDepthAtMost_iff _ _).mp (hQ _) _ hu_len hu_act

theorem glueRoot_hasWidthAtMost {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (B : ℕ → ℕ)
    (hA_fin : {k : ℕ | A k ≠ 0}.Finite)
    (hA_card : {k : ℕ | A k ≠ 0}.ncard ≤ B (d₀ p₀))
    (hQ : ∀ k, (Q k).HasWidthAtMost B) :
    (glueRoot p₀ o₀ nextD A hA Q).HasWidthAtMost B :=
  (FineGrainedLOCC.hasWidthAtMost_iff _ _).mpr fun v hv hnotleaf => by
    by_cases h : v = []
    · subst h
      have hset : {k : ℕ | (glueRoot p₀ o₀ nextD A hA Q).kraus [] k ≠ 0} = {k : ℕ | A k ≠ 0} := by
        ext k
        simp only [Set.mem_ofPred_eq, ne_eq, glueRoot, ↓reduceDIte]
        exact not_congr (submatrix_cast_eq_zero_iff rfl rfl (A k))
      rw [hset]
      exact ⟨hA_fin, hA_card⟩
    · rw [← List.dropLast_append_getLast h] at hv hnotleaf ⊢
      let k := v.getLast h
      let u := v.dropLast
      have hu_act : (Q k).IsActive u := (glueRoot_isActive_append p₀ o₀ nextD A hA Q k u).mp hv
      have hu_nl : (Q k).isLeaf u = false := by
        rwa [glueRoot_isLeaf_append] at hnotleaf
      obtain ⟨hf, hc⟩ := (FineGrainedLOCC.hasWidthAtMost_iff _ _).mp (hQ k) u hu_act hu_nl
      have hset : {j : ℕ | (glueRoot p₀ o₀ nextD A hA Q).kraus (u ++ [k]) j ≠ 0} =
          {j : ℕ | (Q k).kraus u j ≠ 0} := by
        ext j
        simp only [Set.mem_ofPred_eq, ne_eq, glueRoot_kraus_append]
        exact not_congr (submatrix_cast_eq_zero_iff _ _ ((Q k).kraus u j))
      have hdim : (glueRoot p₀ o₀ nextD A hA Q).dims (u ++ [k])
          ((glueRoot p₀ o₀ nextD A hA Q).party (u ++ [k])) = (Q k).dims u ((Q k).party u) := by
        rw [glueRoot_dims, glueRoot_party_append]
      rw [hset, hdim]
      exact ⟨hf, hc⟩

theorem glueRoot_cumKraus_eq {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) :
    ((glueRoot p₀ o₀ nextD A hA Q).cumKraus (u ++ [k])).submatrix
        (fun x j => Fin.cast (congrFun (glueRoot_dims p₀ o₀ nextD A hA Q k u) j).symm (x j)) id =
      (Q k).cumKraus u * localOp p₀ (A k) := by
  let G := glueRoot p₀ o₀ nextD A hA Q
  induction u with
  | nil =>
    rw [FineGrainedLOCC.cumKraus_nil, Matrix.one_mul]
    ext y x
    rw [submatrix_apply, id_eq]
    have hLHS : G.cumKraus ([] ++ [k])
        (fun j => Fin.cast (congrFun (glueRoot_dims p₀ o₀ nextD A hA Q k []) j).symm (y j)) x =
        localOp (G.party []) (G.kraus [] k)
          (fun j => Fin.cast (congrFun (glueRoot_dims p₀ o₀ nextD A hA Q k []) j).symm (y j))
          x := by
      change G.cumKraus [k] _ x = _
      rw [FineGrainedLOCC.cumKraus_cons, FineGrainedLOCC.cumKraus_nil, Matrix.mul_one]
    rw [hLHS, localOp_apply, localOp_apply]
    by_cases h1 : (splitPartyUpdate (G.dims []) (G.party []) (G.nextDim [] k)
        (fun j => Fin.cast (congrFun (glueRoot_dims p₀ o₀ nextD A hA Q k []) j).symm (y j))).2 =
      (splitParty (G.dims []) (G.party []) x).2
    · have h2 : (splitPartyUpdate d₀ p₀ (nextD k) y).2 = (splitParty d₀ p₀ x).2 := by
        funext j
        have hj := congrFun h1 ⟨j.1, by simpa [G, glueRoot_party_nil] using j.2⟩
        have hj' := congrArg Fin.val hj
        simp only [splitPartyUpdate_snd, splitParty_snd] at hj' ⊢
        exact Fin.ext hj'
      simp only [h1, h2, ↓reduceIte]
      change A k _ _ = A k _ _
      apply congr_arg₂ (A k)
      · exact Fin.ext (by
          change ((splitPartyUpdate (G.dims []) (G.party []) (G.nextDim [] k) _).1).val =
            ((splitPartyUpdate d₀ p₀ (nextD k) y).1).val
          simp only [splitPartyUpdate_fst]
          exact multiIdx_val_eq_of_eq y (glueRoot_party_nil p₀ o₀ nextD A hA Q))
      · exact Fin.ext (by
          change ((splitParty (G.dims []) (G.party []) x).1).val =
            ((splitParty d₀ p₀ x).1).val
          simp only [splitParty_fst]
          exact multiIdx_val_eq_of_eq x (glueRoot_party_nil p₀ o₀ nextD A hA Q))
    · have h2 : ¬ (splitPartyUpdate d₀ p₀ (nextD k) y).2 = (splitParty d₀ p₀ x).2 := by
        intro h2eq; apply h1
        funext j
        have hj := congrFun h2eq ⟨j.1, by simpa [G, glueRoot_party_nil] using j.2⟩
        have hj' := congrArg Fin.val hj
        simp only [splitPartyUpdate_snd, splitParty_snd] at hj' ⊢
        exact Fin.ext hj'
      simp only [h1, h2, ↓reduceIte]
  | cons a rest ih =>
    rw [FineGrainedLOCC.cumKraus_cons, Matrix.mul_assoc, ← ih]
    let ev : MultiIdx ((Q k).dims rest) ≃ MultiIdx (G.dims (rest ++ [k])) :=
      Equiv.piCongrRight fun j =>
        finCongr (congrFun (glueRoot_dims p₀ o₀ nextD A hA Q k rest) j).symm
    have hGcons : G.cumKraus ((a :: rest) ++ [k]) =
        localOp (G.party (rest ++ [k])) (G.kraus (rest ++ [k]) a) * G.cumKraus (rest ++ [k]) := by
      change G.cumKraus (a :: (rest ++ [k])) = _
      rw [FineGrainedLOCC.cumKraus_cons]
    ext y x
    rw [submatrix_apply, id_eq, hGcons, Matrix.mul_apply, Matrix.mul_apply, ← ev.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hev : (fun j => Fin.cast (congrFun (glueRoot_dims p₀ o₀ nextD A hA Q k rest) j).symm
        (z j)) = ev z := by funext j; rfl
    rw [submatrix_apply, id_eq, hev]
    congr 1
    rw [localOp_apply, localOp_apply]
    by_cases h1 : (splitPartyUpdate (G.dims (rest ++ [k])) (G.party (rest ++ [k]))
        (G.nextDim (rest ++ [k]) a)
        (fun j => Fin.cast (congrFun (glueRoot_dims p₀ o₀ nextD A hA Q k (a :: rest)) j).symm
          (y j))).2 =
      (splitParty (G.dims (rest ++ [k])) (G.party (rest ++ [k])) (ev z)).2
    · have h2 : (splitPartyUpdate ((Q k).dims rest) ((Q k).party rest) ((Q k).nextDim rest a) y).2 =
        (splitParty ((Q k).dims rest) ((Q k).party rest) z).2 := by
        funext j
        have hj := congrFun h1 ⟨j.1, by simpa [G, glueRoot_party_append] using j.2⟩
        have hj' := congrArg Fin.val hj
        simp only [splitPartyUpdate_snd, splitParty_snd] at hj' ⊢
        exact Fin.ext hj'
      simp only [h1, h2, ↓reduceIte]
      rw [glueRoot_kraus_append, submatrix_apply]
      have hp : G.party (rest ++ [k]) = (Q k).party rest :=
        glueRoot_party_append p₀ o₀ nextD A hA Q k rest
      apply congr_arg₂ ((Q k).kraus rest a)
      · exact Fin.ext (by
          simp only [splitPartyUpdate_fst]
          exact multiIdx_val_eq_of_eq y hp)
      · exact Fin.ext (by
          simp only [splitParty_fst]
          exact multiIdx_val_eq_of_eq z hp)
    · have h2 : ¬ (splitPartyUpdate ((Q k).dims rest) ((Q k).party rest)
          ((Q k).nextDim rest a) y).2 =
        (splitParty ((Q k).dims rest) ((Q k).party rest) z).2 := by
        intro h2eq; apply h1
        funext j
        have hj := congrFun h2eq ⟨j.1, by simpa [G, glueRoot_party_append] using j.2⟩
        have hj' := congrArg Fin.val hj
        simp only [splitPartyUpdate_snd, splitParty_snd] at hj' ⊢
        exact Fin.ext hj'
      simp only [h1, h2, ↓reduceIte]

theorem glueRoot_cumKraus_gram {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) (k : ℕ) (u : List ℕ) :
    ((glueRoot p₀ o₀ nextD A hA Q).cumKraus (u ++ [k]))ᴴ *
      (glueRoot p₀ o₀ nextD A hA Q).cumKraus (u ++ [k]) =
      ((Q k).cumKraus u * localOp p₀ (A k))ᴴ * ((Q k).cumKraus u * localOp p₀ (A k)) := by
  rw [← glueRoot_cumKraus_eq p₀ o₀ nextD A hA Q k u]
  let e : MultiIdx ((Q k).dims u) ≃ MultiIdx ((glueRoot p₀ o₀ nextD A hA Q).dims (u ++ [k])) :=
    Equiv.piCongrRight fun j =>
      finCongr (congrFun (glueRoot_dims p₀ o₀ nextD A hA Q k u) j).symm
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
  exact (e.sum_comp fun z =>
    star ((glueRoot p₀ o₀ nextD A hA Q).cumKraus (u ++ [k]) z a) *
      (glueRoot p₀ o₀ nextD A hA Q).cumKraus (u ++ [k]) z b).symm

/-- Leaf equivalence between a glued protocol and the disjoint union of its continuation leaves. -/
private noncomputable def glueRootLeafEquiv {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O) :
    (Σ k : ℕ, {u : List ℕ // (Q k).IsLeafNode u}) ≃
      {v : List ℕ // (glueRoot p₀ o₀ nextD A hA Q).IsLeafNode v} :=
  have hne : ∀ v : {v : List ℕ // (glueRoot p₀ o₀ nextD A hA Q).IsLeafNode v}, v.1 ≠ [] :=
    fun v h0 => by
      have ht := v.2.2; rw [h0, glueRoot_isLeaf_nil] at ht; exact Bool.noConfusion ht
  { toFun := fun p =>
      ⟨p.2.1 ++ [p.1], (glueRoot_isLeafNode_append p₀ o₀ nextD A hA Q p.1 p.2.1).mpr p.2.2⟩
    invFun := fun v =>
      ⟨v.1.getLast (hne v), v.1.dropLast,
        (glueRoot_isLeafNode_append p₀ o₀ nextD A hA Q _ _).mp
          (by simpa only [List.dropLast_append_getLast (hne v)] using v.2)⟩
    left_inv := fun ⟨k, u⟩ => by
      dsimp only
      refine Sigma.ext (getLast_append_singleton u.1 k _) ?_
      apply (Subtype.heq_iff_coe_eq (fun _ => by
        change (Q ((u.1 ++ [k]).getLast _)).IsLeafNode _ ↔ (Q k).IsLeafNode _
        rw [getLast_append_singleton u.1 k _])).mpr
      exact dropLast_append_singleton u.1 k
    right_inv := fun v => Subtype.ext (List.dropLast_append_getLast (hne v)) }

private theorem continuous_trace_re {ι : Type*} [Fintype ι] :
    Continuous (fun M : Matrix ι ι ℂ => M.trace.re) := by
  have h : (fun M : Matrix ι ι ℂ => M.trace.re) = fun M => (∑ i : ι, M i i).re := by
    funext M; simp [Matrix.trace, Matrix.diag]
  rw [h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp (continuous_apply i))

private theorem continuous_mul_trace_re {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    Continuous (fun M : Matrix ι ι ℂ => (M * B).trace.re) := by
  have h : (fun M : Matrix ι ι ℂ => (M * B).trace.re) =
      fun M => (∑ i : ι, ∑ j : ι, M i j * B j i).re := by
    funext M; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      Continuous.mul (f := fun M : Matrix ι ι ℂ => M i j)
        ((continuous_apply j).comp (continuous_apply i)) continuous_const)

private theorem continuous_conj_trace_re {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℂ) :
    Continuous (fun M : Matrix ι ι ℂ => (Bᴴ * M * B).trace.re) := by
  have h : (fun M : Matrix ι ι ℂ => (Bᴴ * M * B).trace.re) =
      fun M => (∑ k : κ, ∑ i : ι, (∑ j : ι, Bᴴ k j * M j i) * B i k).re := by
    funext M; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun i _ =>
      Continuous.mul
        (continuous_finsetSum _ fun j _ =>
          Continuous.mul continuous_const
            (g := fun M : Matrix ι ι ℂ => M j i)
            ((continuous_apply i).comp (continuous_apply j)))
        continuous_const)

/-- Gluing terminating continuation protocols under a complete root measurement produces a
terminating protocol. -/
theorem glueRoot_terminates {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (p₀ : Fin m) (o₀ : O) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) O)
    (hQ : ∀ k, (Q k).Terminates) :
    (glueRoot p₀ o₀ nextD A hA Q).Terminates := by
  let G := glueRoot p₀ o₀ nextD A hA Q
  refine (G.terminates_iff_tsum_trace_eq_card).mpr ?_
  let e := glueRootLeafEquiv p₀ o₀ nextD A hA Q
  let trL : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →+ ℝ :=
    { toFun := fun M => M.trace.re
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.trace_add] }
  have hG_tr_sum : Summable (fun v : {v : List ℕ // G.IsLeafNode v} =>
      ((G.cumKraus v.1)ᴴ * G.cumKraus v.1).trace.re) :=
    (G.summable_leaf_cumKraus_gram.map trL continuous_trace_re).congr fun _ => rfl
  have hsig : Summable (fun p : Σ k : ℕ, {u : List ℕ // (Q k).IsLeafNode u} =>
      ((G.cumKraus (p.2.1 ++ [p.1]))ᴴ * G.cumKraus (p.2.1 ++ [p.1])).trace.re) :=
    (e.summable_iff.mpr hG_tr_sum).congr fun _ => rfl
  have hfib : ∀ k : ℕ,
      HasSum (fun u : {u : List ℕ // (Q k).IsLeafNode u} =>
        ((G.cumKraus (u.1 ++ [k]))ᴴ * G.cumKraus (u.1 ++ [k])).trace.re)
        (((A k)ᴴ * A k * reducedState p₀ 1).trace.re) := fun k => by
    let Lk : Matrix (MultiIdx (Function.update d₀ p₀ (nextD k)))
        (MultiIdx (Function.update d₀ p₀ (nextD k))) ℂ →+ ℝ :=
      { toFun := fun M => ((localOp p₀ (A k))ᴴ * M * localOp p₀ (A k)).trace.re
        map_zero' := by simp
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add] }
    have h1 := ((FineGrainedLOCC.terminates_iff _).mp (hQ k)).map Lk
      (continuous_conj_trace_re (localOp p₀ (A k)))
    have hLk1 : Lk 1 = ((A k)ᴴ * A k * reducedState p₀ 1).trace.re := by
      have hm : (localOp p₀ (A k))ᴴ * (1 : Matrix _ _ ℂ) * localOp p₀ (A k) =
          localOpSame p₀ ((A k)ᴴ * A k) := by
        rw [Matrix.mul_one, localOp_conjTranspose_mul]
      have ht : (localOpSame p₀ ((A k)ᴴ * A k) * 1).trace =
          ((A k)ᴴ * A k * reducedState p₀ 1).trace :=
        trace_localOpSame_mul p₀ ((A k)ᴴ * A k) 1
      change ((localOp p₀ (A k))ᴴ * (1 : Matrix _ _ ℂ) * localOp p₀ (A k)).trace.re = _
      rw [hm, ← Matrix.mul_one (localOpSame p₀ ((A k)ᴴ * A k)), ht]
    rw [hLk1] at h1
    refine h1.congr_fun fun u => ?_
    change ((G.cumKraus (u.1 ++ [k]))ᴴ * G.cumKraus (u.1 ++ [k])).trace.re =
      ((localOp p₀ (A k))ᴴ * (((Q k).cumKraus u.1)ᴴ * (Q k).cumKraus u.1) *
        localOp p₀ (A k)).trace.re
    have hgram := glueRoot_cumKraus_gram p₀ o₀ nextD A hA Q k u.1
    have hmat : (G.cumKraus (u.1 ++ [k]))ᴴ * G.cumKraus (u.1 ++ [k]) =
        (localOp p₀ (A k))ᴴ * (((Q k).cumKraus u.1)ᴴ * (Q k).cumKraus u.1) *
          localOp p₀ (A k) := by
      rw [hgram, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    exact congrArg (fun M => M.trace.re) hmat
  have houter : HasSum (fun k : ℕ => ((A k)ᴴ * A k * reducedState p₀ 1).trace.re)
      (Fintype.card (MultiIdx d₀) : ℝ) := by
    let L0 : Matrix (Fin (d₀ p₀)) (Fin (d₀ p₀)) ℂ →+ ℝ :=
      { toFun := fun M => (M * reducedState p₀ 1).trace.re
        map_zero' := by simp
        map_add' := fun X Y => by simp [Matrix.add_mul, Matrix.trace_add] }
    have h1 := hA.map L0 (continuous_mul_trace_re (reducedState p₀ 1))
    have hL01 : L0 1 = (Fintype.card (MultiIdx d₀) : ℝ) := by
      simp only [L0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.one_mul, trace_reducedState,
        Matrix.trace_one, Complex.natCast_re]
    exact hL01 ▸ h1
  have hstep : (∑' v : {v : List ℕ // G.IsLeafNode v},
      ((G.cumKraus v.1)ᴴ * G.cumKraus v.1).trace.re) =
      ∑' p : Σ k : ℕ, {u : List ℕ // (Q k).IsLeafNode u},
        ((G.cumKraus (p.2.1 ++ [p.1]))ᴴ * G.cumKraus (p.2.1 ++ [p.1])).trace.re :=
    (e.tsum_eq fun v => ((G.cumKraus v.1)ᴴ * G.cumKraus v.1).trace.re).symm
  calc (∑' v : {v : List ℕ // G.IsLeafNode v}, ((G.cumKraus v.1)ᴴ * G.cumKraus v.1).trace.re)
      = ∑' p : Σ k : ℕ, {u : List ℕ // (Q k).IsLeafNode u},
          ((G.cumKraus (p.2.1 ++ [p.1]))ᴴ * G.cumKraus (p.2.1 ++ [p.1])).trace.re := hstep
    _ = ∑' k : ℕ, ∑' u : {u : List ℕ // (Q k).IsLeafNode u},
          ((G.cumKraus (u.1 ++ [k]))ᴴ * G.cumKraus (u.1 ++ [k])).trace.re :=
        hsig.tsum_sigma' fun k => (hfib k).summable
    _ = ∑' k : ℕ, ((A k)ᴴ * A k * reducedState p₀ 1).trace.re :=
        by exact tsum_congr fun k => (hfib k).tsum_eq
    _ = (Fintype.card (MultiIdx d₀) : ℝ) := houter.tsum_eq

theorem glueRoot_successProb {m n : ℕ} {d₀ : Fin m → ℕ}
    (p₀ : Fin m) (o₀ : Fin n) (nextD : ℕ → ℕ)
    (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ p₀)) ℂ)
    (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
    (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) (Fin n))
    (S : StateEnsemble m d₀ n) :
    (glueRoot p₀ o₀ nextD A hA Q).successProb S =
      ∑' k : ℕ, ∑' u : {u : List ℕ // (Q k).IsLeafNode u},
        S.prob ((Q k).outcome u.1) *
          ((Q k).cumCP u.1 (localOp p₀ (A k) * S.state ((Q k).outcome u.1) *
            (localOp p₀ (A k))ᴴ)).trace.re := by
  let G := glueRoot p₀ o₀ nextD A hA Q
  let e := glueRootLeafEquiv p₀ o₀ nextD A hA Q
  have hterm : ∀ (k : ℕ) (u : {u : List ℕ // (Q k).IsLeafNode u}),
      S.prob (G.outcome (u.1 ++ [k])) *
        (G.cumCP (u.1 ++ [k]) (S.state (G.outcome (u.1 ++ [k])))).trace.re =
      S.prob ((Q k).outcome u.1) *
        ((Q k).cumCP u.1 (localOp p₀ (A k) * S.state ((Q k).outcome u.1) *
          (localOp p₀ (A k))ᴴ)).trace.re := fun k u => by
    rw [glueRoot_outcome_append]
    congr 2
    simp only [FineGrainedLOCC.cumCP_apply]
    have hR : (Q k).cumKraus u.1 * (localOp p₀ (A k) * S.state ((Q k).outcome u.1) *
        (localOp p₀ (A k))ᴴ) * ((Q k).cumKraus u.1)ᴴ =
      ((Q k).cumKraus u.1 * localOp p₀ (A k)) * S.state ((Q k).outcome u.1) *
        ((Q k).cumKraus u.1 * localOp p₀ (A k))ᴴ := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hR, Matrix.trace_mul_comm (G.cumKraus (u.1 ++ [k]) * S.state ((Q k).outcome u.1)),
      Matrix.trace_mul_comm (((Q k).cumKraus u.1 * localOp p₀ (A k)) * S.state ((Q k).outcome u.1)),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, glueRoot_cumKraus_gram]
  have hsig : Summable (fun p : Σ k : ℕ, {u : List ℕ // (Q k).IsLeafNode u} =>
      S.prob (G.outcome (p.2.1 ++ [p.1])) *
        (G.cumCP (p.2.1 ++ [p.1]) (S.state (G.outcome (p.2.1 ++ [p.1])))).trace.re) :=
    (e.summable_iff.mpr (G.summable_successProb S)).congr fun _ => rfl
  have hfib : ∀ k : ℕ, Summable (fun u : {u : List ℕ // (Q k).IsLeafNode u} =>
      S.prob (G.outcome (u.1 ++ [k])) *
        (G.cumCP (u.1 ++ [k]) (S.state (G.outcome (u.1 ++ [k])))).trace.re) := fun k => by
    let g : {u : List ℕ // (Q k).IsLeafNode u} → {v : List ℕ // G.IsLeafNode v} :=
      fun u => ⟨u.1 ++ [k], (glueRoot_isLeafNode_append p₀ o₀ nextD A hA Q k u.1).mpr u.2⟩
    have hg : Function.Injective g := fun x y h =>
      Subtype.ext (List.append_inj_left' (congrArg Subtype.val h) rfl)
    exact ((G.summable_successProb S).comp_injective hg).congr fun _ => rfl
  have hstep : G.successProb S =
      ∑' p : Σ k : ℕ, {u : List ℕ // (Q k).IsLeafNode u},
        S.prob (G.outcome (p.2.1 ++ [p.1])) *
          (G.cumCP (p.2.1 ++ [p.1]) (S.state (G.outcome (p.2.1 ++ [p.1])))).trace.re := by
    rw [G.successProb_eq_tsum S]
    exact (e.tsum_eq fun v => S.prob (G.outcome v.1) *
      (G.cumCP v.1 (S.state (G.outcome v.1))).trace.re).symm
  rw [hstep, hsig.tsum_sigma' hfib]
  exact tsum_congr fun k => tsum_congr fun u => hterm k u

/-! ### 4. Post-measurement normalized state ensembles -/

/-- The normalized post-measurement ensemble `S_A` conditioned on applying local Kraus operator `A`
on party `p₀`, assuming outcome probability `q = tr(L_A S.avgState L_Aᴴ) > 0`. -/
noncomputable def postEnsemble {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (p₀ : Fin m) {r : ℕ}
    (A : Matrix (Fin r) (Fin (d₀ p₀)) ℂ)
    (hq : 0 < (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re) :
    StateEnsemble m (Function.update d₀ p₀ r) n :=
  have hcard_pos : 0 < Fintype.card (MultiIdx (Function.update d₀ p₀ r)) := by
    by_contra h0
    push Not at h0
    have hempty : IsEmpty (MultiIdx (Function.update d₀ p₀ r)) :=
      Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
    have htr0 : (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace = 0 := by simp [Matrix.trace]
    rw [htr0, Complex.zero_re] at hq
    exact lt_irrefl 0 hq
  let d' : ℝ := (Fintype.card (MultiIdx (Function.update d₀ p₀ r)) : ℝ)
  have hd'_pos : 0 < d' := Nat.cast_pos.mpr hcard_pos
  let ρ_def : Matrix (MultiIdx (Function.update d₀ p₀ r))
      (MultiIdx (Function.update d₀ p₀ r)) ℂ := d'⁻¹ • 1
  have hρ_def : Cslib.Quantum.IsDensityMatrix ρ_def :=
    ⟨posSemidef_real_smul Matrix.PosSemidef.one (inv_nonneg.mpr hd'_pos.le), by
      rw [Matrix.trace_smul, Complex.real_smul, Matrix.trace_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hd'_pos.ne', Complex.ofReal_one]⟩
  let M : Fin n → Matrix (MultiIdx (Function.update d₀ p₀ r))
      (MultiIdx (Function.update d₀ p₀ r)) ℂ := fun i =>
    localOp p₀ A * S.state i * (localOp p₀ A)ᴴ
  have hM_psd : ∀ i, (M i).PosSemidef := fun i =>
    (S.isDensity i).posSemidef.mul_mul_conjTranspose_same (localOp p₀ A)
  have hsum_tr : ∑ i : Fin n, S.prob i * (M i).trace.re =
      (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re := by
    let φ := Cslib.Quantum.densityConj (localOp p₀ A)
    have h1 : φ S.avgState = ∑ i : Fin n, S.prob i • M i := by
      rw [S.avgState_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul_of_tower, Cslib.Quantum.densityConj_apply]
    rw [← Cslib.Quantum.densityConj_apply (localOp p₀ A) S.avgState, h1, Matrix.trace_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  { prob := fun i => S.prob i * (M i).trace.re /
      (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re
    state := fun i => if (M i).trace.re = 0 then ρ_def else ((M i).trace.re)⁻¹ • M i
    prob_nonneg := fun i => div_nonneg
      (mul_nonneg (S.prob_nonneg i) (Complex.nonneg_iff.mp (hM_psd i).trace_nonneg).1) hq.le
    sum_prob_le_one := by
      rw [← Finset.sum_div, hsum_tr, div_self hq.ne']
    isDensity := fun i => by
      split_ifs with h0
      · exact hρ_def
      · have hpos : 0 < (M i).trace.re :=
          lt_of_le_of_ne (Complex.nonneg_iff.mp (hM_psd i).trace_nonneg).1 (Ne.symm h0)
        refine ⟨posSemidef_real_smul (hM_psd i) (inv_nonneg.mpr hpos.le), ?_⟩
        rw [Matrix.trace_smul, Complex.real_smul,
          ← IsHermitian.ofReal_re_trace (hM_psd i).isHermitian,
          Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one] }

theorem postEnsemble_isNormalized {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (p₀ : Fin m) {r : ℕ}
    (A : Matrix (Fin r) (Fin (d₀ p₀)) ℂ)
    (hq : 0 < (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re) :
    (postEnsemble S p₀ A hq).IsNormalized := by
  rw [StateEnsemble.isNormalized_iff]
  change ∑ i : Fin n, S.prob i * (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ).trace.re /
      (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re = 1
  rw [← Finset.sum_div]
  have hsum : ∑ i : Fin n, S.prob i * (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ).trace.re =
      (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re := by
    let φ := Cslib.Quantum.densityConj (localOp p₀ A)
    have h1 : φ S.avgState =
        ∑ i : Fin n, S.prob i • (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ) := by
      rw [S.avgState_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul_of_tower, Cslib.Quantum.densityConj_apply]
    rw [← Cslib.Quantum.densityConj_apply (localOp p₀ A) S.avgState, h1, Matrix.trace_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  rw [hsum, div_self hq.ne']

/-- Relates `q * Q.successProb (postEnsemble S p₀ A hq)` to the unnormalized post-measurement
branch sum. -/
theorem mul_postEnsemble_successProb {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (p₀ : Fin m) {r : ℕ}
    (A : Matrix (Fin r) (Fin (d₀ p₀)) ℂ)
    (hq : 0 < (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re)
    (Q : FineGrainedLOCC m (Function.update d₀ p₀ r) (Fin n)) :
    (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re *
        Q.successProb (postEnsemble S p₀ A hq) =
      ∑' u : {u : List ℕ // Q.IsLeafNode u},
        S.prob (Q.outcome u.1) *
          (Q.cumCP u.1 (localOp p₀ A * S.state (Q.outcome u.1) * (localOp p₀ A)ᴴ)).trace.re := by
  let q := (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re
  rw [Q.successProb_eq_tsum (postEnsemble S p₀ A hq), ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  let i := Q.outcome u.1
  let M := localOp p₀ A * S.state i * (localOp p₀ A)ᴴ
  have hM_psd : M.PosSemidef :=
    (S.isDensity i).posSemidef.mul_mul_conjTranspose_same (localOp p₀ A)
  change q * ((S.prob i * M.trace.re / q) *
    (Q.cumCP u.1 (if M.trace.re = 0 then _ else (M.trace.re)⁻¹ • M)).trace.re) =
    S.prob i * (Q.cumCP u.1 M).trace.re
  by_cases htr0 : M.trace.re = 0
  · have hM0 : M = 0 := by
      by_contra hne
      exact absurd htr0 (posSemidef_re_trace_pos hM_psd hne).ne'
    simp [hM0]
  · simp only [htr0, ↓reduceIte, LinearMap.map_smul_of_tower, Matrix.trace_smul,
      Complex.smul_re, smul_eq_mul]
    have hqne : q ≠ 0 := hq.ne'
    field_simp [hqne, htr0]

/-- When `tr(L_A S.avgState L_Aᴴ) = 0`, every continuation protocol `Q` contributes `0`. -/
theorem postBranch_eq_zero_of_prob_zero {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (p₀ : Fin m) {r : ℕ}
    (A : Matrix (Fin r) (Fin (d₀ p₀)) ℂ)
    (hq0 : (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re = 0)
    (Q : FineGrainedLOCC m (Function.update d₀ p₀ r) (Fin n)) :
    (∑' u : {u : List ℕ // Q.IsLeafNode u},
      S.prob (Q.outcome u.1) *
        (Q.cumCP u.1 (localOp p₀ A * S.state (Q.outcome u.1) * (localOp p₀ A)ᴴ)).trace.re) = 0 := by
  have hterm0 : ∀ i : Fin n,
      S.prob i • (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ) = 0 := fun i => by
    have hM_psd : (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ).PosSemidef :=
      (S.isDensity i).posSemidef.mul_mul_conjTranspose_same (localOp p₀ A)
    have hps_psd : (S.prob i • (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ)).PosSemidef :=
      posSemidef_real_smul hM_psd (S.prob_nonneg i)
    have hle : (S.prob i • (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ)).trace.re ≤
        (localOp p₀ A * S.avgState * (localOp p₀ A)ᴴ).trace.re := by
      let φ := Cslib.Quantum.densityConj (localOp p₀ A)
      have h1 : (φ S.avgState).trace.re =
          ∑ k : Fin n, (S.prob k • (localOp p₀ A * S.state k * (localOp p₀ A)ᴴ)).trace.re := by
        rw [S.avgState_eq_sum, map_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.map_smul_of_tower, Cslib.Quantum.densityConj_apply]
      rw [← Cslib.Quantum.densityConj_apply (localOp p₀ A) S.avgState, h1]
      exact Finset.single_le_sum (fun k _ =>
        (Complex.nonneg_iff.mp (posSemidef_real_smul
          ((S.isDensity k).posSemidef.mul_mul_conjTranspose_same _)
          (S.prob_nonneg k)).trace_nonneg).1)
        (Finset.mem_univ i)
    have hge : 0 ≤ (S.prob i • (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ)).trace.re :=
      (Complex.nonneg_iff.mp hps_psd.trace_nonneg).1
    have htr0 : (S.prob i • (localOp p₀ A * S.state i * (localOp p₀ A)ᴴ)).trace.re = 0 := by
      linarith
    by_contra hne
    exact absurd htr0 (posSemidef_re_trace_pos hps_psd hne).ne'
  trans (∑' _ : {u : List ℕ // Q.IsLeafNode u}, (0 : ℝ))
  · refine tsum_congr fun u => ?_
    have h1 := hterm0 (Q.outcome u.1)
    have h2 : S.prob (Q.outcome u.1) *
        (Q.cumCP u.1 (localOp p₀ A * S.state (Q.outcome u.1) * (localOp p₀ A)ᴴ)).trace.re =
        (Q.cumCP u.1 (S.prob (Q.outcome u.1) •
          (localOp p₀ A * S.state (Q.outcome u.1) * (localOp p₀ A)ᴴ))).trace.re := by
      rw [LinearMap.map_smul_of_tower, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    rw [h2, h1, map_zero, Matrix.trace_zero, Complex.zero_re]
  · exact tsum_zero

end TreeSurgery

end Papers.arxiv_1904_10985
