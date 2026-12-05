module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Jokić, Ivica Nakić, "On Structured
   Lyapunov Functions and Dissipativity in Interconnected LTI Systems", arXiv:1905.05854 (v1),
   https://arxiv.org/abs/1905.05854v1, DOI: https://doi.org/10.1109/TAC.2019.2915751. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_05854.Defs
public import Papers.arxiv_1905_05854.NetworkDefs
public import Papers.arxiv_1905_05854.NetworkPartitions

import Papers.arxiv_1905_05854.TwoSystems
import Papers.arxiv_1905_05854.TwoSystemsRank

/-!
# Acyclic Dynamical Network Dissipativity Separation and Single-Node Network Cuts

This module establishes the network-level dissipativity separation theorems for Andrej Jokić and
Ivica Nakić, *On Structured Lyapunov Functions and Dissipativity in Interconnected LTI Systems*
(`arXiv:1905.05854v1`), under standard Lean axioms:

1. **Open acyclic network separation (`open_acyclic_network_separation`)**: Strong induction on
   the edge count of an acyclic open dynamical network decomposing global exogenous strict
   dissipativity with block-diagonal storage into interconnection-neutral edge supplies and local
   node strict dissipativity.
2. **Acyclic autonomous network equivalence (`acyclic_network_additive_lyapunov_fixedP_iff`,
   `acyclic_network_additive_lyapunov_iff`, `acyclic_network_additive_lyapunov_iff_zeroD`)**:
   Equivalence between admitting an additive quadratic Lyapunov function and existence of
   interconnection-neutral edge supply functions rendering every node strictly dissipative with
   the same local storage matrices.
3. **Single-node separation in arbitrary (possibly cyclic) networks
   (`network_single_node_separation_rank`, `network_single_node_separation_zeroD`)**: Separation
   between any single node and the complement of the network across bundled cut signals.
-/

public section

open Matrix SimpleGraph

namespace Papers.arxiv_1905_05854

/-! ### 1. Private Reindexing, Block-Diagonal, and Graph-Isomorphism Helpers -/

private lemma blockDiagonal'_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ι → Type*} [∀ i, Fintype (n i)] (M : ∀ i, Matrix (m i) (n i) ℝ)
    (v : (Σ i, n i) → ℝ) (i : ι) (a : m i) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨i, a⟩ = (M i *ᵥ (fun b ↦ v ⟨i, b⟩)) a := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Matrix.blockDiagonal'_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · exact fun j _ hji ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul]

private lemma dotProduct_blockDiagonal'_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (M : ∀ i, Matrix (m i) (n i) ℝ) (u : (Σ i, m i) → ℝ) (v : (Σ i, n i) → ℝ) :
    u ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ v) =
      ∑ i : ι, (fun a ↦ u ⟨i, a⟩) ⬝ᵥ (M i *ᵥ (fun b ↦ v ⟨i, b⟩)) := by
  simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, blockDiagonal'_mulVec_apply]

private lemma reindex_mulVec_apply {m n l o : Type*} [Fintype n] [Fintype o]
    (e_m : m ≃ l) (e_n : n ≃ o) (M : Matrix m n ℝ) (v : o → ℝ) (i : l) :
    (Matrix.reindex e_m e_n M *ᵥ v) i = (M *ᵥ (v ∘ e_n)) (e_m.symm i) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct]
  simpa using Equiv.sum_comp e_n.symm (fun k ↦ M (e_m.symm i) k * v (e_n k))

private lemma reindex_dotProduct_mulVec {m n l o : Type*} [Fintype m] [Fintype n]
    [Fintype l] [Fintype o] (e_m : m ≃ l) (e_n : n ≃ o) (M : Matrix m n ℝ)
    (u : l → ℝ) (v : o → ℝ) :
    u ⬝ᵥ (Matrix.reindex e_m e_n M *ᵥ v) = (u ∘ e_m) ⬝ᵥ (M *ᵥ (v ∘ e_n)) := by
  simp only [dotProduct, reindex_mulVec_apply]
  simpa using Equiv.sum_comp e_m.symm (fun a ↦ u (e_m a) * (M *ᵥ (v ∘ e_n)) a)

private lemma reindex_mul_reindex {m n p m' n' p' : Type*} [Fintype n] [Fintype n']
    (e_m : m ≃ m') (e_n : n ≃ n') (e_p : p ≃ p') (M : Matrix m n ℝ) (N : Matrix n p ℝ) :
    Matrix.reindex e_m e_n M * Matrix.reindex e_n e_p N = Matrix.reindex e_m e_p (M * N) :=
  Matrix.ext fun a c ↦ Equiv.sum_comp e_n.symm (fun k ↦ M (e_m.symm a) k * N k (e_p.symm c))

private lemma reindex_one {m m' : Type*} [DecidableEq m] [DecidableEq m'] (e : m ≃ m') :
    Matrix.reindex e e (1 : Matrix m m ℝ) = 1 := by
  ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]

private lemma isUnit_reindex_of {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (e : m ≃ m') {M : Matrix m m ℝ} (hM : IsUnit M) :
    IsUnit (Matrix.reindex e e M) := by
  rcases hM with ⟨u, hu⟩
  exact ⟨⟨Matrix.reindex e e M, Matrix.reindex e e (↑u⁻¹ : Matrix m m ℝ),
    by rw [reindex_mul_reindex, ← hu, u.mul_inv, reindex_one],
    by rw [reindex_mul_reindex, ← hu, u.inv_mul, reindex_one]⟩, rfl⟩

private lemma isUnit_reindex_iff {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (e : m ≃ m') (M : Matrix m m ℝ) :
    IsUnit (Matrix.reindex e e M) ↔ IsUnit M :=
  ⟨fun h ↦ by
    have h1 : Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := by
      ext a b; simp [Matrix.reindex_apply]
    exact h1 ▸ isUnit_reindex_of e.symm h, isUnit_reindex_of e⟩

private lemma reindex_inv {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (e : m ≃ m') (M : Matrix m m ℝ) :
    (Matrix.reindex e e M)⁻¹ = Matrix.reindex e e M⁻¹ := by
  by_cases hM : IsUnit M
  · exact Matrix.inv_eq_right_inv (by
      rw [reindex_mul_reindex, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hM),
        reindex_one])
  · have hM' : ¬ IsUnit (Matrix.reindex e e M) := fun h ↦ hM ((isUnit_reindex_iff e M).1 h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (fun h ↦ hM ((Matrix.isUnit_iff_isUnit_det _).2 h)),
      Matrix.nonsing_inv_apply_not_isUnit _ (fun h ↦ hM' ((Matrix.isUnit_iff_isUnit_det _).2 h))]
    ext a b; simp [Matrix.reindex_apply]

private lemma reindex_one_sub_inv {p p' : Type*} [Fintype p] [Fintype p']
    [DecidableEq p] [DecidableEq p'] (ep : p ≃ p') (M : Matrix p p ℝ) :
    (1 - Matrix.reindex ep ep M)⁻¹ = Matrix.reindex ep ep (1 - M)⁻¹ := by
  rw [← reindex_inv]; congr 1
  ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, ep.symm.injective.eq_iff]

private lemma surjective_mulVec_reindex {m n m' n' : Type*} [Fintype n] [Fintype n']
    (e_m : m ≃ m') (e_n : n ≃ n') {M : Matrix m n ℝ} (hM : Function.Surjective M.mulVec) :
    Function.Surjective (Matrix.reindex e_m e_n M).mulVec := fun y' ↦ by
  obtain ⟨x, hx⟩ := hM (y' ∘ e_m)
  refine ⟨x ∘ e_n.symm, ?_⟩
  ext a'
  rw [reindex_mulVec_apply]
  have hcomp : (x ∘ e_n.symm) ∘ e_n = x := by ext b; simp
  rw [hcomp, hx]
  simp

private lemma quadraticSupply_reindex_symm {ι_d ι_z ι_d' ι_z' : Type*}
    [Finite ι_d] [Finite ι_z] [Finite ι_d'] [Finite ι_z']
    (e_d : ι_d ≃ ι_d') (e_z : ι_z ≃ ι_z') (s : QuadraticSupply ι_d ι_z) :
    (s.reindex e_d e_z).reindex e_d.symm e_z.symm = s := by
  have : Fintype ι_d := Fintype.ofFinite ι_d
  have : Fintype ι_z := Fintype.ofFinite ι_z
  have : Fintype ι_d' := Fintype.ofFinite ι_d'
  have : Fintype ι_z' := Fintype.ofFinite ι_z'
  exact QuadraticSupply.ext_of_eval fun d z ↦ by
    rw [QuadraticSupply.reindex_eval, QuadraticSupply.reindex_eval]
    have hd : (d ∘ e_d.symm) ∘ e_d = d := by ext a; simp
    have hz : (z ∘ e_z.symm) ∘ e_z = z := by ext a; simp
    rw [hd, hz]

private lemma quadraticSupply_reindex_trans {ι_d₁ ι_z₁ ι_d₂ ι_z₂ ι_d₃ ι_z₃ : Type*}
    [Finite ι_d₁] [Finite ι_z₁] [Finite ι_d₂] [Finite ι_z₂] [Finite ι_d₃] [Finite ι_z₃]
    (e_d₁ : ι_d₁ ≃ ι_d₂) (e_z₁ : ι_z₁ ≃ ι_z₂) (e_d₂ : ι_d₂ ≃ ι_d₃) (e_z₂ : ι_z₂ ≃ ι_z₃)
    (s : QuadraticSupply ι_d₁ ι_z₁) :
    (s.reindex e_d₁ e_z₁).reindex e_d₂ e_z₂ = s.reindex (e_d₁.trans e_d₂) (e_z₁.trans e_z₂) := by
  have : Fintype ι_d₁ := Fintype.ofFinite ι_d₁
  have : Fintype ι_z₁ := Fintype.ofFinite ι_z₁
  have : Fintype ι_d₂ := Fintype.ofFinite ι_d₂
  have : Fintype ι_z₂ := Fintype.ofFinite ι_z₂
  have : Fintype ι_d₃ := Fintype.ofFinite ι_d₃
  have : Fintype ι_z₃ := Fintype.ofFinite ι_z₃
  exact QuadraticSupply.ext_of_eval fun d z ↦ by
    simp [QuadraticSupply.reindex_eval, Function.comp_def]

private lemma edgeSet_ncard_eq_of_iso {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have himg : Sym2.map φ '' G₁.edgeSet = G₂.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      refine ⟨?_, fun h ↦ ⟨s(φ.symm a, φ.symm b), φ.map_rel_iff.1 (by simpa using h), by simp⟩⟩
      rintro ⟨e', he', hfe⟩
      induction e' using Sym2.ind with | _ x y =>
        rcases Sym2.eq_iff.1 (by simpa using hfe) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact φ.map_rel_iff.2 he'
        · exact (φ.map_rel_iff.2 he').symm
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

/-! ### 2. Base Case and Unique-Cut Complement Alignment -/

private lemma open_network_separation_no_edges
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} {W : Ω → Ω → Type*} {D_ext Z_ext : Ω → Type*}
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableRel net.undirectedGraph.Adj]
    (hno : ∀ i j, ¬ net.undirectedGraph.Adj i j)
    (hwp : net.IsWellPosed)
    (s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i))
    (P : ∀ i, Matrix (X i) (X i) ℝ)
    (hdiss : net.closedLoopLTI.IsStrictlyDissipative
      (net.totalExtSupply s_ext) (Matrix.blockDiagonal' P)) (i : Ω) :
    (net.nodeOpenLTI i).IsStrictlyDissipative
      (net.nodeOpenSupply i (fun _ _ ↦ QuadraticSupply.zero) s_ext) (P i) := by
  rw [OpenDynamicalNetwork.isStrictlyDissipative_nodeOpenLTI_iff]
  have hPsymm : (P i).IsSymm := by
    ext a b
    simpa [Matrix.transpose_apply, Matrix.blockDiagonal'_apply] using
      congrFun (congrFun hdiss.isSymm.eq ⟨i, a⟩) ⟨i, b⟩
  refine ⟨hPsymm, fun xi v di hne ↦ ?_⟩
  have hne' : xi ≠ 0 ∨ di ≠ 0 := by
    rcases hne with hx | ⟨j, _⟩ | hd
    · exact Or.inl hx
    · exact False.elim (hno i j.1 j.2)
    · exact Or.inr hd
  let x : (Σ k, X k) → ℝ := fun p ↦ if h : p.1 = i then xi (h ▸ p.2) else 0
  let d : (Σ k, D_ext k) → ℝ := fun p ↦ if h : p.1 = i then di (h ▸ p.2) else 0
  have hxd : x ≠ 0 ∨ d ≠ 0 :=
    hne'.elim (fun hx ↦ Or.inl fun h0 ↦ hx (by ext a; simpa [x] using congrFun h0 ⟨i, a⟩))
      (fun hd ↦ Or.inr fun h0 ↦ hd (by ext a; simpa [d] using congrFun h0 ⟨i, a⟩))
  have hlt := (LTISystem.isStrictlyDissipative_iff.1 hdiss).2 x d hxd
  have hcl := net.toDynamicalNetwork.closedLoopMatrix_mulVec hwp x
  have hxi : (fun a ↦ x ⟨i, a⟩) = xi := by ext a; simp [x]
  have hdi : (fun a ↦ d ⟨i, a⟩) = di := by ext a; simp [d]
  have hABi : (fun a ↦ (net.closedLoopLTI.A *ᵥ x + net.closedLoopLTI.B *ᵥ d) ⟨i, a⟩) =
      net.A i *ᵥ xi + net.E_ext i *ᵥ di := by
    ext a
    rw [Pi.add_apply, OpenDynamicalNetwork.closedLoopLTI_A, OpenDynamicalNetwork.closedLoopLTI_B,
      hcl.2 i a, blockDiagonal'_mulVec_apply, Pi.add_apply, hxi, hdi, Finset.sum_eq_zero,
      Pi.zero_apply, add_zero]
    · rfl
    · intro j hj; exact False.elim (hno i j (Finset.mem_filter.1 hj).2)
  have hLHS : x ⬝ᵥ (Matrix.blockDiagonal' P *ᵥ
        (net.closedLoopLTI.A *ᵥ x + net.closedLoopLTI.B *ᵥ d)) =
      xi ⬝ᵥ (P i *ᵥ (net.A i *ᵥ xi + net.E_ext i *ᵥ di)) := by
    rw [dotProduct_blockDiagonal'_mulVec, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [hxi, hABi]
    · intro k _ hki
      have hxk : (fun a ↦ x ⟨k, a⟩) = 0 := by ext a; simp [x, hki]
      simp [hxk]
  have hRHS : (net.totalExtSupply s_ext).eval d
        (net.closedLoopLTI.C *ᵥ x + net.closedLoopLTI.D *ᵥ d) =
      (s_ext i).eval di (net.F_ext i *ᵥ xi + net.L_ext i *ᵥ di) := by
    rw [OpenDynamicalNetwork.totalExtSupply_eval,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [hdi]; congr 1; ext a
      simp [OpenDynamicalNetwork.closedLoopLTI_C, OpenDynamicalNetwork.closedLoopLTI_D,
        blockDiagonal'_mulVec_apply, hxi, hdi]
    · intro k _ hki
      have hxk : (fun a ↦ x ⟨k, a⟩) = 0 := by ext a; simp [x, hki]
      have hdk : (fun a ↦ d ⟨k, a⟩) = 0 := by ext a; simp [d, hki]
      have hzk : (fun a ↦ (net.closedLoopLTI.C *ᵥ x + net.closedLoopLTI.D *ᵥ d) ⟨k, a⟩) = 0 := by
        ext a
        simp [OpenDynamicalNetwork.closedLoopLTI_C, OpenDynamicalNetwork.closedLoopLTI_D,
          blockDiagonal'_mulVec_apply, hxk, hdk]
      rw [hdk, hzk, QuadraticSupply.eval_zero]
  have hsumB : (∑ j : {j // net.undirectedGraph.Adj i j}, net.B i j.1 *ᵥ v j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ False.elim (hno i j.1 j.2)
  have hsumS : (∑ j : {j // net.undirectedGraph.Adj i j},
      (QuadraticSupply.zero : QuadraticSupply (W j.1 i) (W i j.1)).eval (v j)
        (net.C i j.1 *ᵥ xi + net.D i j.1 *ᵥ v j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ False.elim (hno i j.1 j.2)
  rw [hLHS, hRHS] at hlt
  rw [hsumB, add_zero, hsumS, zero_add]
  exact hlt

private lemma groupSide₂_reindexPort_eq_groupSide₁_compl_of_unique_cut
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} {W : Ω → Ω → Type*} {D_ext Z_ext : Ω → Type*}
    [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    (S : Set Ω) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ Sᶜ)]
    {u v : Ω} (hu : u ∈ S) (hv : v ∉ S) (hadj : net.undirectedGraph.Adj u v)
    (huniq₁ : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v)
    (huniq₂ : ∀ a b, net.undirectedGraph.Adj a b → a ∈ Sᶜ → b ∉ Sᶜ → a = v ∧ b = u) :
    let e₁₂ := cutPort₁₂UniqueEquiv net.toDynamicalNetwork S hu hv hadj huniq₁
    let e₂₁ := cutPort₂₁UniqueEquiv net.toDynamicalNetwork S hu hv hadj huniq₁
    let e₂₁' := cutPort₂₁UniqueEquiv net.toDynamicalNetwork Sᶜ hv (not_not.2 hu) hadj.symm huniq₂
    let e₁₂' := cutPort₁₂UniqueEquiv net.toDynamicalNetwork Sᶜ hv (not_not.2 hu) hadj.symm huniq₂
    (net.groupSide₂ S).reindexPort (e₁₂.trans e₂₁'.symm) (e₂₁.trans e₁₂'.symm) =
      net.groupSide₁ Sᶜ := by
  intro e₁₂ e₂₁ e₂₁' e₁₂'
  have hev_symm (b : W u v) :
      (e₁₂.trans e₂₁'.symm).symm ⟨⟨(⟨v, hv⟩, ⟨u, not_not.2 hu⟩), hadj.symm⟩, b⟩ =
        ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩, b⟩ := by
    rw [Equiv.symm_trans_apply, Equiv.symm_symm,
      ← cutPort₂₁UniqueEquiv_symm_apply net.toDynamicalNetwork Sᶜ hv (not_not.2 hu)
        hadj.symm huniq₂ b]
    change e₁₂.symm (e₂₁' (e₂₁'.symm b)) = _
    rw [Equiv.apply_symm_apply]
    exact cutPort₁₂UniqueEquiv_symm_apply net.toDynamicalNetwork S hu hv hadj huniq₁ b
  have hew_symm (a : W v u) :
      (e₂₁.trans e₁₂'.symm).symm ⟨⟨(⟨v, hv⟩, ⟨u, not_not.2 hu⟩), hadj.symm⟩, a⟩ =
        ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩, a⟩ := by
    rw [Equiv.symm_trans_apply, Equiv.symm_symm,
      ← cutPort₁₂UniqueEquiv_symm_apply net.toDynamicalNetwork Sᶜ hv (not_not.2 hu)
        hadj.symm huniq₂ a]
    change e₂₁.symm (e₁₂' (e₁₂'.symm a)) = _
    rw [Equiv.apply_symm_apply]
    exact cutPort₂₁UniqueEquiv_symm_apply net.toDynamicalNetwork S hu hv hadj huniq₁ a
  refine TwoPortLTI.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [TwoPortLTI.reindexPort_A, OpenDynamicalNetwork.groupSide₂_A,
      OpenDynamicalNetwork.groupSide₁_A]
    congr!
  · ext ⟨j, a⟩ ⟨e', b⟩
    rcases huniq₂ e'.1.1.1 e'.1.2.1 e'.2 e'.1.1.2 e'.1.2.2 with ⟨h1, h2⟩
    have he' : e' = ⟨(⟨v, hv⟩, ⟨u, not_not.2 hu⟩), hadj.symm⟩ := by ext <;> assumption
    subst he'
    rw [TwoPortLTI.reindexPort_B, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, hev_symm, OpenDynamicalNetwork.groupSide₂_B_apply,
      OpenDynamicalNetwork.groupSide₁_B_apply]
  · rw [TwoPortLTI.reindexPort_E, OpenDynamicalNetwork.groupSide₂_E,
      OpenDynamicalNetwork.groupSide₁_E]
    rfl
  · ext ⟨e', a⟩ ⟨j, b⟩
    rcases huniq₂ e'.1.1.1 e'.1.2.1 e'.2 e'.1.1.2 e'.1.2.2 with ⟨h1, h2⟩
    have he' : e' = ⟨(⟨v, hv⟩, ⟨u, not_not.2 hu⟩), hadj.symm⟩ := by ext <;> assumption
    subst he'
    rw [TwoPortLTI.reindexPort_C, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, hew_symm, OpenDynamicalNetwork.groupSide₂_C_apply,
      OpenDynamicalNetwork.groupSide₁_C_apply]
  · ext ⟨e₁', a⟩ ⟨e₂', b⟩
    rcases huniq₂ e₁'.1.1.1 e₁'.1.2.1 e₁'.2 e₁'.1.1.2 e₁'.1.2.2 with ⟨h1, h2⟩
    have he₁' : e₁' = ⟨(⟨v, hv⟩, ⟨u, not_not.2 hu⟩), hadj.symm⟩ := by ext <;> assumption
    rcases huniq₂ e₂'.1.1.1 e₂'.1.2.1 e₂'.2 e₂'.1.1.2 e₂'.1.2.2 with ⟨h3, h4⟩
    have he₂' : e₂' = ⟨(⟨v, hv⟩, ⟨u, not_not.2 hu⟩), hadj.symm⟩ := by ext <;> assumption
    subst he₁'; subst he₂'
    rw [TwoPortLTI.reindexPort_D, Matrix.reindex_apply, Matrix.submatrix_apply,
      hew_symm, hev_symm]
    simp [OpenDynamicalNetwork.groupSide₂_D, OpenDynamicalNetwork.groupSide₁_D,
      Matrix.blockDiagonal'_apply]
  · rw [TwoPortLTI.reindexPort_F, OpenDynamicalNetwork.groupSide₂_F,
      OpenDynamicalNetwork.groupSide₁_F]
    rfl
  · ext a b
    simp [TwoPortLTI.reindexPort_K, OpenDynamicalNetwork.groupSide₂_K,
      OpenDynamicalNetwork.groupSide₁_K, Matrix.reindex_apply]
  · rw [TwoPortLTI.reindexPort_L, OpenDynamicalNetwork.groupSide₂_L,
      OpenDynamicalNetwork.groupSide₁_L]
    rfl

/-! ### 3. Strong-Induction Core in Universe `Type 0` -/

private theorem open_acyclic_network_separation_type0 (m : ℕ) :
    ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω]
      {X : Ω → Type} {W : Ω → Ω → Type} {D_ext Z_ext : Ω → Type}
      [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
      [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
      (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
      [DecidableRel net.undirectedGraph.Adj],
      net.undirectedGraph.edgeSet.ncard = m →
      net.undirectedGraph.IsAcyclic →
      (net.HasFullRowRankC ∨ net.HasZeroFeedthrough) →
      net.IsWellPosed →
      ∀ (s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i))
        (P : ∀ i, Matrix (X i) (X i) ℝ),
      net.closedLoopLTI.IsStrictlyDissipative
        (net.totalExtSupply s_ext) (Matrix.blockDiagonal' P) →
      ∃ s : ∀ a b, QuadraticSupply (W b a) (W a b),
        (∀ i, (net.nodeOpenLTI i).IsStrictlyDissipative
          (net.nodeOpenSupply i s s_ext) (P i)) ∧
        (∀ i j, net.undirectedGraph.Adj i j → (s i j).IsNeutral (s j i)) := by
  refine Nat.strong_induction_on m fun m ih ↦ ?_
  intro Ω _ _ X W D_ext Z_ext _ _ _ _ _ net _ hm hacyc hcase hwp s_ext P hdiss
  classical
  by_cases hedge : net.undirectedGraph.edgeSet.Nonempty
  · rcases hedge with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
      have hadj : net.undirectedGraph.Adj u v := (SimpleGraph.mem_edgeSet _).1 he
      let S₁ : Set Ω := {k | (net.undirectedGraph.deleteEdges {s(u, v)}).Reachable u k}
      obtain ⟨hu, hv, huniq₁, huniq₂, _, _, hlt₁, hlt₂⟩ := acyclic_bridge_partition hacyc hadj
      have huniq₂' : ∀ a b, net.undirectedGraph.Adj a b → a ∈ S₁ᶜ → b ∉ S₁ᶜ → a = v ∧ b = u :=
        fun a b hab ha hb ↦ huniq₂ a b hab ha (not_not.1 hb)
      have hgroup :=
        (isStrictlyDissipative_closedLoopLTI_iff_groupSide net S₁ hwp s_ext P).1 hdiss
      have hsep : ∃ (s₁_cut : QuadraticSupply (CutPort₂₁ net.toDynamicalNetwork S₁)
            (CutPort₁₂ net.toDynamicalNetwork S₁))
          (s₂_cut : QuadraticSupply (CutPort₁₂ net.toDynamicalNetwork S₁)
            (CutPort₂₁ net.toDynamicalNetwork S₁)),
          s₁_cut.IsNeutral s₂_cut ∧
          (net.groupSide₁ S₁).toLTISystem.IsStrictlyDissipative
            (s₁_cut.directSum (QuadraticSupply.sigmaDirectSum fun i : {i // i ∈ S₁} ↦ s_ext i.1))
            (Matrix.blockDiagonal' fun i : {i // i ∈ S₁} ↦ P i.1) ∧
          (net.groupSide₂ S₁).toLTISystem.IsStrictlyDissipative
            (s₂_cut.directSum (QuadraticSupply.sigmaDirectSum fun i : {i // i ∉ S₁} ↦ s_ext i.1))
            (Matrix.blockDiagonal' fun i : {i // i ∉ S₁} ↦ P i.1) := by
        rcases hcase with hC | hD
        · have hC' := (DynamicalNetwork.hasFullRowRankC_iff _).1 hC
          exact open_separation_theorem (net.groupSide₁ S₁) (net.groupSide₂ S₁)
            (fullRowRank_groupSide₁_C_of_unique_cut net S₁ hu hv hadj huniq₁ (hC' u v hadj))
            (fullRowRank_groupSide₂_C_of_unique_cut net S₁ hu hv hadj huniq₁ (hC' v u hadj.symm))
            (isWellPosedPair_groupSide net S₁ hwp) _ _ _ _ hgroup
        · exact proposition_rank_open (net.groupSide₁ S₁) (net.groupSide₂ S₁)
            (groupSide₁_D_eq_zero net S₁ hD) (groupSide₂_D_eq_zero net S₁ hD) _ _ _ _ hgroup
      obtain ⟨s₁_cut, s₂_cut, hneut_cut, hdiss₁_cut, hdiss₂_cut⟩ := hsep
      let e₂₁ := cutPort₂₁UniqueEquiv net.toDynamicalNetwork S₁ hu hv hadj huniq₁
      let e₁₂ := cutPort₁₂UniqueEquiv net.toDynamicalNetwork S₁ hu hv hadj huniq₁
      let e₂₁' := cutPort₂₁UniqueEquiv net.toDynamicalNetwork S₁ᶜ hv (not_not.2 hu)
        hadj.symm huniq₂'
      let e₁₂' := cutPort₁₂UniqueEquiv net.toDynamicalNetwork S₁ᶜ hv (not_not.2 hu)
        hadj.symm huniq₂'
      let s_uv : QuadraticSupply (W v u) (W u v) := s₁_cut.reindex e₂₁ e₁₂
      let s_vu : QuadraticSupply (W u v) (W v u) := s₂_cut.reindex e₁₂ e₂₁
      have hneut_uv : s_uv.IsNeutral s_vu :=
        (QuadraticSupply.isNeutral_reindex_iff e₂₁ e₁₂ s₁_cut s₂_cut).2 hneut_cut
      have hdiss₁_ind := induceCut₁_closedLoopLTI_strictlyDissipative_of_unique_cut net S₁
        hu hv hadj huniq₁ s_uv s_ext P (by rwa [quadraticSupply_reindex_symm])
      have hdiss₂_side1 : (net.groupSide₁ S₁ᶜ).toLTISystem.IsStrictlyDissipative
          ((s_vu.reindex e₂₁'.symm e₁₂'.symm).directSum
            (QuadraticSupply.sigmaDirectSum fun i : {i // i ∈ S₁ᶜ} ↦ s_ext i.1))
          (Matrix.blockDiagonal' fun i : {i // i ∈ S₁ᶜ} ↦ P i.1) := by
        have hre := (isStrictlyDissipative_reindexPort_toLTISystem_iff
          (e₁₂.trans e₂₁'.symm) (e₂₁.trans e₁₂'.symm) (net.groupSide₂ S₁) s₂_cut
          (QuadraticSupply.sigmaDirectSum fun i : {i // i ∉ S₁} ↦ s_ext i.1)
          (Matrix.blockDiagonal' fun i : {i // i ∉ S₁} ↦ P i.1)).2 hdiss₂_cut
        rw [groupSide₂_reindexPort_eq_groupSide₁_compl_of_unique_cut net S₁ hu hv hadj huniq₁
          huniq₂', ← quadraticSupply_reindex_trans] at hre
        exact hre
      have hdiss₂_ind := induceCut₁_closedLoopLTI_strictlyDissipative_of_unique_cut net S₁ᶜ
        hv (not_not.2 hu) hadj.symm huniq₂' s_vu s_ext P hdiss₂_side1
      have hcard₁ : (net.induceCut₁ S₁).undirectedGraph.edgeSet.ncard < m := by
        rw [edgeSet_ncard_eq_of_iso (net.induceCut₁GraphIso S₁), ← hm]; exact hlt₁
      have hcard₂ : (net.induceCut₁ S₁ᶜ).undirectedGraph.edgeSet.ncard < m := by
        rw [edgeSet_ncard_eq_of_iso (net.induceCut₁GraphIso S₁ᶜ), ← hm]; exact hlt₂
      have hcase₁ : (net.induceCut₁ S₁).HasFullRowRankC ∨
          (net.induceCut₁ S₁).HasZeroFeedthrough :=
        hcase.elim (Or.inl ∘ net.induceCut₁_hasFullRowRankC S₁)
          (Or.inr ∘ net.induceCut₁_hasZeroFeedthrough S₁)
      have hcase₂ : (net.induceCut₁ S₁ᶜ).HasFullRowRankC ∨
          (net.induceCut₁ S₁ᶜ).HasZeroFeedthrough :=
        hcase.elim (Or.inl ∘ net.induceCut₁_hasFullRowRankC S₁ᶜ)
          (Or.inr ∘ net.induceCut₁_hasZeroFeedthrough S₁ᶜ)
      obtain ⟨s₁, hs₁_diss, hs₁_neut⟩ := ih _ hcard₁ _ (net.induceCut₁ S₁) rfl
        (net.induceCut₁_isAcyclic S₁ hacyc) hcase₁ (net.induceCut₁_isWellPosed S₁ hwp)
        _ (fun i : {i // i ∈ S₁} ↦ P i.1) hdiss₁_ind
      obtain ⟨s₂, hs₂_diss, hs₂_neut⟩ := ih _ hcard₂ _ (net.induceCut₁ S₁ᶜ) rfl
        (net.induceCut₁_isAcyclic S₁ᶜ hacyc) hcase₂ (net.induceCut₁_isWellPosed S₁ᶜ hwp)
        _ (fun i : {i // i ∈ S₁ᶜ} ↦ P i.1) hdiss₂_ind
      let s : ∀ a b : Ω, QuadraticSupply (W b a) (W a b) := fun a b ↦
        if ha : a ∈ S₁ then
          if hb : b ∈ S₁ then s₁ ⟨a, ha⟩ ⟨b, hb⟩
          else if hau : a = u then if hbv : b = v then hau ▸ hbv ▸ s_uv else QuadraticSupply.zero
          else QuadraticSupply.zero
        else
          if hb : b ∈ S₁ then
            if hav : a = v then if hbu : b = u then hav ▸ hbu ▸ s_vu else QuadraticSupply.zero
            else QuadraticSupply.zero
          else s₂ ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨s, fun i ↦ ?_, fun a b hab ↦ ?_⟩
      · by_cases hi : i ∈ S₁
        · refine nodeOpenLTI_strictlyDissipative_of_induceCut₁ net S₁ s s_ext
            (fun k ↦ P k.1) ⟨i, hi⟩ ?_
          convert hs₁_diss ⟨i, hi⟩ using 2
          · funext a b; simp [s, a.2, b.2]
          · funext k; congr 1; congr 1; funext j; simp [s, k.2, j.1.2]
        · refine nodeOpenLTI_strictlyDissipative_of_induceCut₁ net S₁ᶜ s s_ext
            (fun k ↦ P k.1) ⟨i, hi⟩ ?_
          convert hs₂_diss ⟨i, hi⟩ using 2
          · funext a b; have ha : a.1 ∉ S₁ := a.2; have hb : b.1 ∉ S₁ := b.2; simp [s, ha, hb]
          · funext k; congr 1; congr 1; funext j
            have hk : k.1 ∉ S₁ := k.2; have hj : j.1.1 ∈ S₁ := not_not.1 j.1.2
            simp [s, hk, hj]
      · by_cases ha : a ∈ S₁ <;> by_cases hb : b ∈ S₁
        · simpa [s, ha, hb] using hs₁_neut ⟨a, ha⟩ ⟨b, hb⟩
            ((net.induceCut₁_undirectedGraph_adj S₁ ⟨a, ha⟩ ⟨b, hb⟩).2 hab)
        · rcases huniq₁ a b hab ha hb with ⟨rfl, rfl⟩
          simpa [s, ha, hb] using hneut_uv
        · rcases huniq₂ a b hab ha hb with ⟨rfl, rfl⟩
          simpa [s, ha, hb] using hneut_uv.symm
        · simpa [s, ha, hb] using hs₂_neut ⟨a, ha⟩ ⟨b, hb⟩
            ((net.induceCut₁_undirectedGraph_adj S₁ᶜ ⟨a, ha⟩ ⟨b, hb⟩).2 hab)
  · have hno : ∀ i j, ¬ net.undirectedGraph.Adj i j := fun i j hij ↦
      hedge ⟨s(i, j), (SimpleGraph.mem_edgeSet _).2 hij⟩
    exact ⟨fun _ _ ↦ QuadraticSupply.zero,
      fun i ↦ open_network_separation_no_edges net hno hwp s_ext P hdiss i,
      fun i j hij ↦ False.elim (hno i j hij)⟩

/-! ### 4. Open Acyclic Network Separation Theorem -/

/-- Open acyclic network dissipativity separation theorem.

If an open dynamical network over an acyclic undirected graph is well-posed, satisfies either the
full row-rank output condition (`HasFullRowRankC`) or zero direct feed-through
(`HasZeroFeedthrough`), and its closed-loop exogenous system is strictly dissipative with respect
to an additive exogenous supply and block-diagonal storage `diag(P_i)`, then there exist
interconnection-neutral quadratic edge supplies making every open node subsystem strictly
dissipative with the same local storage matrix `P_i`. -/
theorem open_acyclic_network_separation
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} {W : Ω → Ω → Type*} {D_ext Z_ext : Ω → Type*}
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    [∀ i, Fintype (D_ext i)] [∀ i, Fintype (Z_ext i)]
    (net : OpenDynamicalNetwork Ω X W D_ext Z_ext)
    [DecidableRel net.undirectedGraph.Adj]
    (hacyc : net.undirectedGraph.IsAcyclic)
    (hcase : net.HasFullRowRankC ∨ net.HasZeroFeedthrough)
    (hwp : net.IsWellPosed)
    (s_ext : ∀ i, QuadraticSupply (D_ext i) (Z_ext i))
    (P : ∀ i, Matrix (X i) (X i) ℝ)
    (hdiss : net.closedLoopLTI.IsStrictlyDissipative
      (net.totalExtSupply s_ext) (Matrix.blockDiagonal' P)) :
    ∃ s : ∀ a b, QuadraticSupply (W b a) (W a b),
      (∀ i, (net.nodeOpenLTI i).IsStrictlyDissipative
        (net.nodeOpenSupply i s s_ext) (P i)) ∧
      (∀ i j, net.undirectedGraph.Adj i j → (s i j).IsNeutral (s j i)) := by
  classical
  let Ω' : Type := Fin (Fintype.card Ω)
  let eΩ : Ω' ≃ Ω := (Fintype.equivFin Ω).symm
  let X' : Ω' → Type := fun i' ↦ Fin (Fintype.card (X (eΩ i')))
  let W' : Ω' → Ω' → Type := fun i' j' ↦ Fin (Fintype.card (W (eΩ i') (eΩ j')))
  let D_ext' : Ω' → Type := fun i' ↦ Fin (Fintype.card (D_ext (eΩ i')))
  let Z_ext' : Ω' → Type := fun i' ↦ Fin (Fintype.card (Z_ext (eΩ i')))
  let eX : ∀ i', X (eΩ i') ≃ X' i' := fun i' ↦ Fintype.equivFin (X (eΩ i'))
  let eW : ∀ i' j', W (eΩ i') (eΩ j') ≃ W' i' j' :=
    fun i' j' ↦ Fintype.equivFin (W (eΩ i') (eΩ j'))
  let eD : ∀ i', D_ext (eΩ i') ≃ D_ext' i' := fun i' ↦ Fintype.equivFin (D_ext (eΩ i'))
  let eZ : ∀ i', Z_ext (eΩ i') ≃ Z_ext' i' := fun i' ↦ Fintype.equivFin (Z_ext (eΩ i'))
  let net' : OpenDynamicalNetwork Ω' X' W' D_ext' Z_ext' :=
    { E := fun i' j' ↦ net.E (eΩ i') (eΩ j')
      loopless := fun i' ↦ net.loopless (eΩ i')
      empty_of_not_adj := fun i' j' h ↦
        have := net.empty_of_not_adj (eΩ i') (eΩ j') h
        (eW i' j').symm.isEmpty
      A := fun i' ↦ Matrix.reindex (eX i') (eX i') (net.A (eΩ i'))
      B := fun i' j' ↦ Matrix.reindex (eX i') (eW j' i') (net.B (eΩ i') (eΩ j'))
      C := fun i' j' ↦ Matrix.reindex (eW i' j') (eX i') (net.C (eΩ i') (eΩ j'))
      D := fun i' j' ↦ Matrix.reindex (eW i' j') (eW j' i') (net.D (eΩ i') (eΩ j'))
      E_ext := fun i' ↦ Matrix.reindex (eX i') (eD i') (net.E_ext (eΩ i'))
      F_ext := fun i' ↦ Matrix.reindex (eZ i') (eX i') (net.F_ext (eΩ i'))
      L_ext := fun i' ↦ Matrix.reindex (eZ i') (eD i') (net.L_ext (eΩ i')) }
  have hAdj' (i' j' : Ω') :
      net'.undirectedGraph.Adj i' j' ↔ net.undirectedGraph.Adj (eΩ i') (eΩ j') := by
    simp [net']
  let gIso : net'.undirectedGraph ≃g net.undirectedGraph := ⟨eΩ, fun {a b} ↦ (hAdj' a b).symm⟩
  have hacyc' : net'.undirectedGraph.IsAcyclic := gIso.isAcyclic_iff.2 hacyc
  have hwp' : net'.IsWellPosed := (DynamicalNetwork.isWellPosed_iff _).2 fun i' j' hij ↦ by
    have h1 := (DynamicalNetwork.isWellPosed_iff _).1 hwp (eΩ i') (eΩ j') ((hAdj' i' j').1 hij)
    have hmat : 1 - net'.D i' j' * net'.D j' i' =
        Matrix.reindex (eW i' j') (eW i' j')
          (1 - net.D (eΩ i') (eΩ j') * net.D (eΩ j') (eΩ i')) := by
      dsimp only [net']
      rw [reindex_mul_reindex]
      ext a b; simp [Matrix.reindex_apply, Matrix.one_apply, (eW i' j').symm.injective.eq_iff]
    rw [hmat, isUnit_reindex_iff]
    exact h1
  have hcase' : net'.HasFullRowRankC ∨ net'.HasZeroFeedthrough := by
    rcases hcase with hC | hD
    · exact Or.inl ((DynamicalNetwork.hasFullRowRankC_iff _).2 fun i' j' hij ↦
        surjective_mulVec_reindex (eW i' j') (eX i')
          ((DynamicalNetwork.hasFullRowRankC_iff _).1 hC (eΩ i') (eΩ j') ((hAdj' i' j').1 hij)))
    · exact Or.inr ((DynamicalNetwork.hasZeroFeedthrough_iff _).2 fun i' j' hij ↦ by
        have h0 := (DynamicalNetwork.hasZeroFeedthrough_iff _).1 hD (eΩ i') (eΩ j')
          ((hAdj' i' j').1 hij)
        ext a b; simp [net', Matrix.reindex_apply, h0])
  let s_ext' : ∀ i', QuadraticSupply (D_ext' i') (Z_ext' i') :=
    fun i' ↦ (s_ext (eΩ i')).reindex (eD i') (eZ i')
  let P' : ∀ i', Matrix (X' i') (X' i') ℝ :=
    fun i' ↦ Matrix.reindex (eX i') (eX i') (P (eΩ i'))
  let eSigX : (Σ i, X i) ≃ (Σ i', X' i') :=
    (Equiv.sigmaCongrLeft eΩ).symm.trans (Equiv.sigmaCongrRight eX)
  let eSigD : (Σ i, D_ext i) ≃ (Σ i', D_ext' i') :=
    (Equiv.sigmaCongrLeft eΩ).symm.trans (Equiv.sigmaCongrRight eD)
  let eSigZ : (Σ i, Z_ext i) ≃ (Σ i', Z_ext' i') :=
    (Equiv.sigmaCongrLeft eΩ).symm.trans (Equiv.sigmaCongrRight eZ)
  have heSigX_symm (i' : Ω') (a' : X' i') : eSigX.symm ⟨i', a'⟩ = ⟨eΩ i', (eX i').symm a'⟩ := rfl
  have heSigD_symm (i' : Ω') (a' : D_ext' i') :
      eSigD.symm ⟨i', a'⟩ = ⟨eΩ i', (eD i').symm a'⟩ := rfl
  have heSigZ_symm (i' : Ω') (a' : Z_ext' i') :
      eSigZ.symm ⟨i', a'⟩ = ⟨eΩ i', (eZ i').symm a'⟩ := rfl
  have hcl_eq : net'.closedLoopLTI = net.closedLoopLTI.reindex eSigX eSigD eSigZ := by
    refine LTISystem.ext ?_ ?_ ?_ ?_
    · ext ⟨i', a'⟩ ⟨k', b'⟩
      rw [OpenDynamicalNetwork.closedLoopLTI_A, LTISystem.reindex_A,
        OpenDynamicalNetwork.closedLoopLTI_A, Matrix.reindex_apply, Matrix.submatrix_apply,
        heSigX_symm, heSigX_symm, DynamicalNetwork.closedLoopMatrix_def,
        DynamicalNetwork.closedLoopMatrix_def]
      simp only [Matrix.add_apply, Matrix.blockDiagonal'_apply, Matrix.of_apply]
      congr 1
      · by_cases hik : i' = k'
        · subst hik
          have hsum : (∑ j' : Ω', net'.B i' j' * (1 - net'.D j' i' * net'.D i' j')⁻¹ *
                net'.D j' i' * net'.C i' j') =
              Matrix.reindex (eX i') (eX i')
                (∑ j : Ω, net.B (eΩ i') j * (1 - net.D j (eΩ i') * net.D (eΩ i') j)⁻¹ *
                  net.D j (eΩ i') * net.C (eΩ i') j) := by
            have hterm (j' : Ω') :
                net'.B i' j' * (1 - net'.D j' i' * net'.D i' j')⁻¹ * net'.D j' i' *
                  net'.C i' j' =
                Matrix.reindex (eX i') (eX i')
                  (net.B (eΩ i') (eΩ j') * (1 - net.D (eΩ j') (eΩ i') * net.D (eΩ i') (eΩ j'))⁻¹ *
                    net.D (eΩ j') (eΩ i') * net.C (eΩ i') (eΩ j')) := by
              dsimp only [net']
              rw [reindex_mul_reindex, reindex_one_sub_inv, reindex_mul_reindex,
                reindex_mul_reindex, reindex_mul_reindex]
            simp_rw [hterm]
            ext r c
            simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
            exact Equiv.sum_comp eΩ (fun j ↦ ((net.B (eΩ i') j *
              (1 - net.D j (eΩ i') * net.D (eΩ i') j)⁻¹ * net.D j (eΩ i') *
              net.C (eΩ i') j : Matrix (X (eΩ i')) (X (eΩ i')) ℝ)
                ((eX i').symm r) ((eX i').symm c)))
          simp only [↓reduceDIte]
          rw [hsum]
          simp [net', Matrix.reindex_apply]
        · have hik' : eΩ i' ≠ eΩ k' := fun h ↦ hik (eΩ.injective h)
          simp [hik, hik']
      · have hoff : net'.B i' k' * (1 - net'.D k' i' * net'.D i' k')⁻¹ * net'.C k' i' =
            Matrix.reindex (eX i') (eX k')
              (net.B (eΩ i') (eΩ k') * (1 - net.D (eΩ k') (eΩ i') * net.D (eΩ i') (eΩ k'))⁻¹ *
                net.C (eΩ k') (eΩ i')) := by
          dsimp only [net']
          rw [reindex_mul_reindex, reindex_one_sub_inv, reindex_mul_reindex, reindex_mul_reindex]
        rw [hoff, Matrix.reindex_apply, Matrix.submatrix_apply]
    · ext ⟨i', a'⟩ ⟨k', b'⟩
      rw [OpenDynamicalNetwork.closedLoopLTI_B, LTISystem.reindex_B,
        OpenDynamicalNetwork.closedLoopLTI_B, Matrix.reindex_apply, Matrix.submatrix_apply,
        heSigX_symm, heSigD_symm, Matrix.blockDiagonal'_apply, Matrix.blockDiagonal'_apply]
      by_cases hik : i' = k'
      · subst hik; simp [net', Matrix.reindex_apply]
      · have hik' : eΩ i' ≠ eΩ k' := fun h ↦ hik (eΩ.injective h)
        simp [hik, hik']
    · ext ⟨i', a'⟩ ⟨k', b'⟩
      rw [OpenDynamicalNetwork.closedLoopLTI_C, LTISystem.reindex_C,
        OpenDynamicalNetwork.closedLoopLTI_C, Matrix.reindex_apply, Matrix.submatrix_apply,
        heSigZ_symm, heSigX_symm, Matrix.blockDiagonal'_apply, Matrix.blockDiagonal'_apply]
      by_cases hik : i' = k'
      · subst hik; simp [net', Matrix.reindex_apply]
      · have hik' : eΩ i' ≠ eΩ k' := fun h ↦ hik (eΩ.injective h)
        simp [hik, hik']
    · ext ⟨i', a'⟩ ⟨k', b'⟩
      rw [OpenDynamicalNetwork.closedLoopLTI_D, LTISystem.reindex_D,
        OpenDynamicalNetwork.closedLoopLTI_D, Matrix.reindex_apply, Matrix.submatrix_apply,
        heSigZ_symm, heSigD_symm, Matrix.blockDiagonal'_apply, Matrix.blockDiagonal'_apply]
      by_cases hik : i' = k'
      · subst hik; simp [net', Matrix.reindex_apply]
      · have hik' : eΩ i' ≠ eΩ k' := fun h ↦ hik (eΩ.injective h)
        simp [hik, hik']
  have hP_eq :
      Matrix.blockDiagonal' P' = Matrix.reindex eSigX eSigX (Matrix.blockDiagonal' P) := by
    ext ⟨i', a'⟩ ⟨k', b'⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, heSigX_symm, heSigX_symm,
      Matrix.blockDiagonal'_apply, Matrix.blockDiagonal'_apply]
    by_cases hik : i' = k'
    · subst hik; simp [P', Matrix.reindex_apply]
    · have hik' : eΩ i' ≠ eΩ k' := fun h ↦ hik (eΩ.injective h)
      simp [hik, hik']
  have heSigD_apply (i' : Ω') (a : D_ext (eΩ i')) : eSigD ⟨eΩ i', a⟩ = ⟨i', eD i' a⟩ := by
    simpa [Equiv.symm_apply_apply] using congrArg eSigD (heSigD_symm i' (eD i' a)).symm
  have heSigZ_apply (i' : Ω') (a : Z_ext (eΩ i')) : eSigZ ⟨eΩ i', a⟩ = ⟨i', eZ i' a⟩ := by
    simpa [Equiv.symm_apply_apply] using congrArg eSigZ (heSigZ_symm i' (eZ i' a)).symm
  have hsup_eq : net'.totalExtSupply s_ext' = (net.totalExtSupply s_ext).reindex eSigD eSigZ := by
    apply QuadraticSupply.ext_of_eval; intro d' z'
    rw [OpenDynamicalNetwork.totalExtSupply_eval, QuadraticSupply.reindex_eval,
      OpenDynamicalNetwork.totalExtSupply_eval]
    rw [← Equiv.sum_comp eΩ]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [QuadraticSupply.reindex_eval]
    congr 1 <;> ext a <;> simp [Function.comp_apply, heSigD_apply, heSigZ_apply]
  have hdiss' : net'.closedLoopLTI.IsStrictlyDissipative
      (net'.totalExtSupply s_ext') (Matrix.blockDiagonal' P') := by
    rw [hcl_eq, hsup_eq, hP_eq, LTISystem.isStrictlyDissipative_reindex_iff]
    exact hdiss
  obtain ⟨s', hs'_diss, hs'_neut⟩ := open_acyclic_network_separation_type0
    net'.undirectedGraph.edgeSet.ncard Ω' net' rfl hacyc' hcase' hwp' s_ext' P' hdiss'
  let s_pull (a b : Ω) (a' b' : Ω') (ha : eΩ a' = a) (hb : eΩ b' = b) :
      QuadraticSupply (W b a) (W a b) :=
    ha ▸ hb ▸ (s' a' b').reindex (eW b' a').symm (eW a' b').symm
  let s : ∀ a b : Ω, QuadraticSupply (W b a) (W a b) :=
    fun a b ↦ s_pull a b (eΩ.symm a) (eΩ.symm b) (eΩ.apply_symm_apply a) (eΩ.apply_symm_apply b)
  have hs_eq (a' b' : Ω') :
      s (eΩ a') (eΩ b') = (s' a' b').reindex (eW b' a').symm (eW a' b').symm := by
    have hgen : ∀ (a₁ b₁ : Ω') (ha : eΩ a₁ = eΩ a') (hb : eΩ b₁ = eΩ b'),
        s_pull (eΩ a') (eΩ b') a₁ b₁ ha hb =
          (s' a' b').reindex (eW b' a').symm (eW a' b').symm := by
      intro a₁ b₁ ha hb
      cases eΩ.injective ha; cases eΩ.injective hb; rfl
    exact hgen _ _ _ _
  refine ⟨s, fun i ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨i', rfl⟩ := eΩ.surjective i
    have h' := (OpenDynamicalNetwork.isStrictlyDissipative_nodeOpenLTI_iff
      net' i' s' s_ext' (P' i')).1 (hs'_diss i')
    rw [OpenDynamicalNetwork.isStrictlyDissipative_nodeOpenLTI_iff]
    have hPsymm : (P (eΩ i')).IsSymm := by
      ext a b
      simpa [P', Matrix.transpose_apply, Matrix.reindex_apply] using
        congrFun (congrFun h'.1.eq (eX i' a)) (eX i' b)
    refine ⟨hPsymm, fun x v d hne ↦ ?_⟩
    let x' : X' i' → ℝ := x ∘ (eX i').symm
    let v' : ∀ j' : {j' // net'.undirectedGraph.Adj i' j'}, W' j'.1 i' → ℝ :=
      fun j' ↦ v ⟨eΩ j'.1, (hAdj' i' j'.1).1 j'.2⟩ ∘ (eW j'.1 i').symm
    let d' : D_ext' i' → ℝ := d ∘ (eD i').symm
    have hne' : x' ≠ 0 ∨ (∃ j', v' j' ≠ 0) ∨ d' ≠ 0 := by
      rcases hne with hx | ⟨⟨j, hj⟩, hv⟩ | hd
      · exact Or.inl fun h0 ↦ hx (by ext a; simpa [x'] using congrFun h0 (eX i' a))
      · obtain ⟨j', rfl⟩ := eΩ.surjective j
        exact Or.inr (Or.inl ⟨⟨j', (hAdj' i' j').2 hj⟩,
          fun h0 ↦ hv (by ext a; simpa [v'] using congrFun h0 (eW j' i' a))⟩)
      · exact Or.inr (Or.inr fun h0 ↦ hd (by ext a; simpa [d'] using congrFun h0 (eD i' a)))
    have hlt := h'.2 x' v' d' hne'
    have hcomp_x : x' ∘ eX i' = x := by ext a; simp [x']
    have hcomp_d : d' ∘ eD i' = d := by ext a; simp [d']
    have hcomp_v (j' : {j' // net'.undirectedGraph.Adj i' j'}) :
        v' j' ∘ eW j'.1 i' = v ⟨eΩ j'.1, (hAdj' i' j'.1).1 j'.2⟩ := by
      ext a; simp [v']
    have hLHS : x' ⬝ᵥ (P' i' *ᵥ (net'.A i' *ᵥ x' +
          (∑ j' : {j' // net'.undirectedGraph.Adj i' j'}, net'.B i' j'.1 *ᵥ v' j') +
          net'.E_ext i' *ᵥ d')) =
        x ⬝ᵥ (P (eΩ i') *ᵥ (net.A (eΩ i') *ᵥ x +
          (∑ j : {j // net.undirectedGraph.Adj (eΩ i') j}, net.B (eΩ i') j.1 *ᵥ v j) +
          net.E_ext (eΩ i') *ᵥ d)) := by
      rw [reindex_dotProduct_mulVec, hcomp_x]; congr 2; ext a
      simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply]
      have hA_a : (net'.A i' *ᵥ x') (eX i' a) = (net.A (eΩ i') *ᵥ x) a := by
        change (Matrix.reindex (eX i') (eX i') (net.A (eΩ i')) *ᵥ x') (eX i' a) = _
        rw [reindex_mulVec_apply, Equiv.symm_apply_apply, hcomp_x]
      have hE_a : (net'.E_ext i' *ᵥ d') (eX i' a) = (net.E_ext (eΩ i') *ᵥ d) a := by
        change (Matrix.reindex (eX i') (eD i') (net.E_ext (eΩ i')) *ᵥ d') (eX i' a) = _
        rw [reindex_mulVec_apply, Equiv.symm_apply_apply, hcomp_d]
      rw [hA_a, hE_a]
      congr 2
      refine Finset.sum_bij (fun j' _ ↦ ⟨eΩ j'.1, (hAdj' i' j'.1).1 j'.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Subtype.ext (eΩ.injective (congrArg Subtype.val h)))
        (fun j _ ↦ ⟨⟨eΩ.symm j.1, (hAdj' i' (eΩ.symm j.1)).2 (by simpa using j.2)⟩,
          Finset.mem_univ _, Subtype.ext (eΩ.apply_symm_apply j.1)⟩)
        fun j' _ ↦ ?_
      change
        (Matrix.reindex (eX i') (eW j'.1 i') (net.B (eΩ i') (eΩ j'.1)) *ᵥ v' j') (eX i' a) = _
      rw [reindex_mulVec_apply, Equiv.symm_apply_apply, hcomp_v j']
    have hRHS_ext : (s_ext' i').eval d' (net'.F_ext i' *ᵥ x' + net'.L_ext i' *ᵥ d') =
        (s_ext (eΩ i')).eval d (net.F_ext (eΩ i') *ᵥ x + net.L_ext (eΩ i') *ᵥ d) := by
      rw [QuadraticSupply.reindex_eval, hcomp_d]
      congr 1; ext a
      change (Matrix.reindex (eZ i') (eX i') (net.F_ext (eΩ i')) *ᵥ x') (eZ i' a) +
        (Matrix.reindex (eZ i') (eD i') (net.L_ext (eΩ i')) *ᵥ d') (eZ i' a) = _
      rw [reindex_mulVec_apply, reindex_mulVec_apply, Equiv.symm_apply_apply,
        hcomp_x, hcomp_d, Pi.add_apply]
    have hRHS_sum : (∑ j' : {j' // net'.undirectedGraph.Adj i' j'},
          (s' i' j'.1).eval (v' j') (net'.C i' j'.1 *ᵥ x' + net'.D i' j'.1 *ᵥ v' j')) =
        ∑ j : {j // net.undirectedGraph.Adj (eΩ i') j},
          (s (eΩ i') j.1).eval (v j) (net.C (eΩ i') j.1 *ᵥ x + net.D (eΩ i') j.1 *ᵥ v j) := by
      refine Finset.sum_bij (fun j' _ ↦ ⟨eΩ j'.1, (hAdj' i' j'.1).1 j'.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Subtype.ext (eΩ.injective (congrArg Subtype.val h)))
        (fun j _ ↦ ⟨⟨eΩ.symm j.1, (hAdj' i' (eΩ.symm j.1)).2 (by simpa using j.2)⟩,
          Finset.mem_univ _, Subtype.ext (eΩ.apply_symm_apply j.1)⟩)
        fun j' _ ↦ ?_
      rw [hs_eq i' j'.1, QuadraticSupply.reindex_eval]
      congr 1
      ext a
      change (Matrix.reindex (eW i' j'.1) (eX i') (net.C (eΩ i') (eΩ j'.1)) *ᵥ x') a +
        (Matrix.reindex (eW i' j'.1) (eW j'.1 i') (net.D (eΩ i') (eΩ j'.1)) *ᵥ v' j') a = _
      rw [reindex_mulVec_apply, reindex_mulVec_apply, hcomp_x, hcomp_v j']
      rfl
    rwa [hLHS, hRHS_sum, hRHS_ext] at hlt
  · obtain ⟨a', rfl⟩ := eΩ.surjective a
    obtain ⟨b', rfl⟩ := eΩ.surjective b
    rw [hs_eq a' b', hs_eq b' a', QuadraticSupply.isNeutral_reindex_iff]
    exact hs'_neut a' b' ((hAdj' a' b').2 hab)

/-! ### 5. Acyclic Autonomous Dynamical Network Equivalence -/

/-- Fixed-storage equivalence for acyclic dynamical networks: given positive-definite local
storage matrices `P_i`, the network admits the additive quadratic Lyapunov function
`∑_i x_iᵀ P_i x_i` if and only if there exist interconnection-neutral edge quadratic supply
functions making each local subsystem `G_i` strictly dissipative with the same storage `P_i`. -/
theorem acyclic_network_additive_lyapunov_fixedP_iff
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} {W : Ω → Ω → Type*}
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    [DecidableRel net.undirectedGraph.Adj]
    (hacyc : net.undirectedGraph.IsAcyclic)
    (hcase : net.HasFullRowRankC ∨ net.HasZeroFeedthrough)
    (hwp : net.IsWellPosed)
    {P : ∀ i, Matrix (X i) (X i) ℝ} (hP : ∀ i, (P i).PosDef) :
    net.AdmitsAdditiveLyapunovWith P ↔
      ∃ s : ∀ a b, QuadraticSupply (W b a) (W a b),
        (∀ i, (net.nodeLTI i).IsStrictlyDissipative (net.sumEdgeSupply i s) (P i)) ∧
        (∀ i j, net.undirectedGraph.Adj i j → (s i j).IsNeutral (s j i)) := by
  refine ⟨fun hlyap ↦ ?_, fun ⟨s, hdiss, hneut⟩ ↦
    OpenDynamicalNetwork.DynamicalNetwork.admitsAdditiveLyapunovWith_of_neutral_supplies
      net hwp hP hdiss hneut⟩
  have hdiss :=
    (OpenDynamicalNetwork.isStrictlyDissipative_toOpen_closedLoopLTI_iff net hP).2 hlyap
  obtain ⟨s, hs_diss, hs_neut⟩ := open_acyclic_network_separation net.toOpen hacyc hcase hwp
    (fun _ ↦ QuadraticSupply.zero) P hdiss
  exact ⟨s, fun i ↦
    (OpenDynamicalNetwork.isStrictlyDissipative_toOpen_nodeOpenLTI_iff net i s (P i)).1
      (hs_diss i), hs_neut⟩

/-- Main acyclic dynamical network characterization: under acyclicity, well-posedness, and either
full row-rank output matrices `C_{ij}` or zero direct feed-through `D_{ij} = 0`, a dynamical
network admits an additive quadratic Lyapunov function if and only if there exist
positive-definite local storage matrices `P_i` and interconnection-neutral edge quadratic supply
functions rendering every node strictly dissipative. -/
theorem acyclic_network_additive_lyapunov_iff
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} {W : Ω → Ω → Type*}
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    [DecidableRel net.undirectedGraph.Adj]
    (hacyc : net.undirectedGraph.IsAcyclic)
    (hcase : net.HasFullRowRankC ∨ net.HasZeroFeedthrough)
    (hwp : net.IsWellPosed) :
    net.AdmitsAdditiveLyapunov ↔
      ∃ (P : ∀ i, Matrix (X i) (X i) ℝ) (s : ∀ a b, QuadraticSupply (W b a) (W a b)),
        (∀ i, (P i).PosDef) ∧
        (∀ i, (net.nodeLTI i).IsStrictlyDissipative (net.sumEdgeSupply i s) (P i)) ∧
        (∀ i j, net.undirectedGraph.Adj i j → (s i j).IsNeutral (s j i)) := by
  rw [DynamicalNetwork.admitsAdditiveLyapunov_iff]
  refine ⟨fun ⟨P, hlyap⟩ ↦ ?_, fun ⟨P, s, hP, hdiss, hneut⟩ ↦
    ⟨P, (acyclic_network_additive_lyapunov_fixedP_iff net hacyc hcase hwp hP).2
      ⟨s, hdiss, hneut⟩⟩⟩
  have hP : ∀ i, (P i).PosDef :=
    ((DynamicalNetwork.admitsAdditiveLyapunovWith_iff net P).1 hlyap).1
  obtain ⟨s, hdiss, hneut⟩ :=
    (acyclic_network_additive_lyapunov_fixedP_iff net hacyc hcase hwp hP).1 hlyap
  exact ⟨P, s, hP, hdiss, hneut⟩

/-- Zero-feedthrough specialization of the acyclic dynamical network characterization, omitting
the well-posedness hypothesis since zero feed-through automatically ensures well-posedness. -/
theorem acyclic_network_additive_lyapunov_iff_zeroD
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} {W : Ω → Ω → Type*}
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    [DecidableRel net.undirectedGraph.Adj]
    (hacyc : net.undirectedGraph.IsAcyclic)
    (hD : net.HasZeroFeedthrough) :
    net.AdmitsAdditiveLyapunov ↔
      ∃ (P : ∀ i, Matrix (X i) (X i) ℝ) (s : ∀ a b, QuadraticSupply (W b a) (W a b)),
        (∀ i, (P i).PosDef) ∧
        (∀ i, (net.nodeLTI i).IsStrictlyDissipative (net.sumEdgeSupply i s) (P i)) ∧
        (∀ i j, net.undirectedGraph.Adj i j → (s i j).IsNeutral (s j i)) :=
  acyclic_network_additive_lyapunov_iff net hacyc (Or.inr hD)
    (DynamicalNetwork.IsWellPosed.of_hasZeroFeedthrough net hD)

/-! ### 6. Single-Node Separation in Arbitrary (Possibly Cyclic) Networks -/

/-- Single-node dissipativity separation for an arbitrary (possibly cyclic) well-posed dynamical
network under full row-rank bundled cut output matrices: grouping `{i}` against `Ω \ {i}` yields
interconnection-neutral quadratic supplies on the bundled cut signals separating node `i` from the
rest of the network with the same additive storage matrices. -/
theorem network_single_node_separation_rank
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} {W : Ω → Ω → Type*}
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    [DecidableRel net.undirectedGraph.Adj]
    (i : Ω)
    (hwp : net.IsWellPosed)
    (hC₁ : Function.Surjective (net.groupAutoSide₁ {i}).C.mulVec)
    (hC₂ : Function.Surjective (net.groupAutoSide₂ {i}).C.mulVec)
    {P : ∀ k, Matrix (X k) (X k) ℝ}
    (hlyap : net.AdmitsAdditiveLyapunovWith P) :
    ∃ (s₁ : QuadraticSupply (CutPort₂₁ net {i}) (CutPort₁₂ net {i}))
      (s₂ : QuadraticSupply (CutPort₁₂ net {i}) (CutPort₂₁ net {i})),
      s₁.IsNeutral s₂ ∧
      (net.groupAutoSide₁ {i}).IsStrictlyDissipative s₁
        (Matrix.blockDiagonal' fun k : {k // k ∈ ({i} : Set Ω)} ↦ P k.1) ∧
      (net.groupAutoSide₂ {i}).IsStrictlyDissipative s₂
        (Matrix.blockDiagonal' fun k : {k // k ∉ ({i} : Set Ω)} ↦ P k.1) := by
  have hwp_pair := isWellPosedAutoPair_groupAutoSide net {i} hwp
  have hlyap_pair := (admitsAdditiveLyapunovWith_iff_groupAutoSide net {i} hwp P).1 hlyap
  obtain ⟨s₁, s₂, hneut, h₁, h₂⟩ := autonomous_separation_corollary
    (net.groupAutoSide₁ {i}) (net.groupAutoSide₂ {i}) hC₁ hC₂ (by convert hwp_pair) _ _
    (by convert hlyap_pair)
  exact ⟨s₁, s₂, by convert hneut, by convert h₁, by convert h₂⟩

/-- Zero-feedthrough single-node dissipativity separation for an arbitrary (possibly cyclic)
dynamical network without acyclicity or rank assumptions: grouping `{i}` against `Ω \ {i}` yields
interconnection-neutral quadratic supplies on the bundled cut signals separating node `i` from the
rest of the network with the same additive storage matrices. -/
theorem network_single_node_separation_zeroD
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} {W : Ω → Ω → Type*}
    [∀ i, Fintype (X i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
    (net : DynamicalNetwork Ω X W)
    [DecidableRel net.undirectedGraph.Adj]
    (i : Ω)
    (hD : net.HasZeroFeedthrough)
    {P : ∀ k, Matrix (X k) (X k) ℝ}
    (hlyap : net.AdmitsAdditiveLyapunovWith P) :
    ∃ (s₁ : QuadraticSupply (CutPort₂₁ net {i}) (CutPort₁₂ net {i}))
      (s₂ : QuadraticSupply (CutPort₁₂ net {i}) (CutPort₂₁ net {i})),
      s₁.IsNeutral s₂ ∧
      (net.groupAutoSide₁ {i}).IsStrictlyDissipative s₁
        (Matrix.blockDiagonal' fun k : {k // k ∈ ({i} : Set Ω)} ↦ P k.1) ∧
      (net.groupAutoSide₂ {i}).IsStrictlyDissipative s₂
        (Matrix.blockDiagonal' fun k : {k // k ∉ ({i} : Set Ω)} ↦ P k.1) := by
  have hwp : net.IsWellPosed := DynamicalNetwork.IsWellPosed.of_hasZeroFeedthrough net hD
  have hlyap_pair := (admitsAdditiveLyapunovWith_iff_groupAutoSide net {i} hwp P).1 hlyap
  obtain ⟨s₁, s₂, hneut, h₁, h₂⟩ := proposition_rank_auto
    (net.groupAutoSide₁ {i}) (net.groupAutoSide₂ {i})
    (groupAutoSide₁_D_eq_zero net {i} hD) (groupAutoSide₂_D_eq_zero net {i} hD) _ _
    (by convert hlyap_pair)
  exact ⟨s₁, s₂, by convert hneut, by convert h₁, by convert h₂⟩

end Papers.arxiv_1905_05854
