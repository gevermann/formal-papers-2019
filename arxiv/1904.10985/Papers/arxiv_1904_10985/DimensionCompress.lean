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
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Normed

/-!
# Effective local dimension compression for fine-grained LOCC protocols

This module proves that any fine-grained LOCC protocol `P`—even if intermediate local Kraus
operators attach arbitrarily large local ancillas—has an equivalent protocol `P'` whose local
dimensions satisfy `P'.dims v j ≤ d₀ j` at every vertex `v`, with identical tree topology,
non-increasing local width, and identical cumulative Gram matrices (hence identical termination
and state-discrimination success probability on every ensemble). This justifies the global width
bounds `2^ℓ d^{2ℓ}` (Theorem 1) and `d^{2ℓ}` (Theorem 7) without assuming `nextDim ≤ d₀` a priori.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix Finset

namespace FineGrainedLOCC

variable {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}

/-- Recursive state for `exists_dimensionCompressed`: at each node `v`, records compressed local
dimensions `r v j ≤ d₀ j` and per-party isometries `V v j`. -/
private structure CompNode (P : FineGrainedLOCC m d₀ O) (v : List ℕ) where
  r : Fin m → ℕ
  hr_le : ∀ j, r j ≤ d₀ j
  iso : ∀ j : Fin m, Matrix (Fin (P.dims v j)) (Fin (r j)) ℂ
  hiso : ∀ j, (iso j)ᴴ * iso j = 1

/-- Construct the compressed node state inductively down the protocol tree by factoring
`P.kraus v k * iso (P.party v) = W * B` with `r' ≤ r (P.party v) ≤ d₀ (P.party v)`. -/
private noncomputable def compNodeOf (P : FineGrainedLOCC m d₀ O) :
    ∀ v : List ℕ, CompNode P v
  | [] =>
    { r := d₀
      hr_le := fun _ => le_rfl
      iso := fun _ => 1
      hiso := fun _ => by simp }
  | k :: v =>
    let cn := compNodeOf P v
    let p := P.party v
    let hfac := exists_rank_isometry_factorization (P.kraus v k * cn.iso p)
    let r' := hfac.choose
    let W := hfac.choose_spec.choose
    let hr'_le : r' ≤ cn.r p := by
      dsimp only [r']
      simpa only [Fintype.card_fin] using hfac.choose_spec.choose_spec.choose_spec.1
    let hW_iso : Wᴴ * W = 1 := hfac.choose_spec.choose_spec.choose_spec.2.2.1
    { r := Function.update cn.r p r'
      hr_le := fun j => by
        by_cases h : j = p
        · subst h; simpa using hr'_le.trans (cn.hr_le p)
        · simp [h, cn.hr_le j]
      iso := fun j =>
        if h : j = p then
          W.submatrix
            (Fin.cast (by
              change Function.update (P.dims v) p (P.nextDim v k) j = _
              rw [h, Function.update_self]))
            (Fin.cast (by rw [h, Function.update_self]))
        else
          (cn.iso j).submatrix
            (Fin.cast (by
              change Function.update (P.dims v) p (P.nextDim v k) j = _
              rw [Function.update_of_ne h]))
            (Fin.cast (Function.update_of_ne h _ _))
      hiso := fun j => by
        by_cases h : j = p
        · subst h
          simp only [↓reduceDIte]
          ext a b
          have h1 := congrFun (congrFun hW_iso (Fin.cast (Function.update_self p r' cn.r) a))
            (Fin.cast (Function.update_self p r' cn.r) b)
          simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.one_apply,
            Fin.cast_inj] at h1 ⊢
          rw [← Equiv.sum_comp (finCongr (Function.update_self p (P.nextDim v k) (P.dims v)))] at h1
          exact h1
        · simp only [h, ↓reduceDIte]
          ext a b
          have h1 := congrFun (congrFun (cn.hiso j) (Fin.cast (Function.update_of_ne h r' cn.r) a))
            (Fin.cast (Function.update_of_ne h r' cn.r) b)
          simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.one_apply,
            Fin.cast_inj] at h1 ⊢
          rw [← Equiv.sum_comp
            (finCongr (Function.update_of_ne h (P.nextDim v k) (P.dims v)))] at h1
          exact h1 }

/-- **Effective local dimension compression**: every fine-grained LOCC protocol `P` (even if its
intermediate Kraus operators attach arbitrarily large local ancillas) has a dimension-compressed
equivalent `P'` with the same tree topology (`isLeaf`, `outcome`, `party`), non-increasing local
dimensions `P'.dims v j ≤ d₀ j` at every vertex `v`, zero-preserving Kraus operators (so width
per measurement does not increase), and identical cumulative Gram matrices
`(P'.cumKraus v)ᴴ * P'.cumKraus v = (P.cumKraus v)ᴴ * P.cumKraus v` (hence identical termination
and identical `successProb` on every ensemble). -/
theorem exists_dimensionCompressed (P : FineGrainedLOCC m d₀ O) :
    ∃ P' : FineGrainedLOCC m d₀ O,
      P'.isLeaf = P.isLeaf ∧
      P'.outcome = P.outcome ∧
      P'.party = P.party ∧
      (∀ v j, P'.dims v j ≤ d₀ j) ∧
      (∀ v k, P.kraus v k = 0 → P'.kraus v k = 0) ∧
      (∀ v, (P'.cumKraus v)ᴴ * P'.cumKraus v = (P.cumKraus v)ᴴ * P.cumKraus v) := by
  classical
  let nextD : List ℕ → ℕ → ℕ := fun v k =>
    (exists_rank_isometry_factorization (P.kraus v k * (compNodeOf P v).iso (P.party v))).choose
  have hdims_eq : ∀ v, dimsOf d₀ P.party nextD v = (compNodeOf P v).r := by
    intro v
    induction v with
    | nil => rfl
    | cons k v ih =>
      rw [dimsOf_cons, ih]; rfl
  let kraus' : ∀ (v : List ℕ) (k : ℕ),
      Matrix (Fin (nextD v k)) (Fin (dimsOf d₀ P.party nextD v (P.party v))) ℂ := fun v k =>
    let hfac := exists_rank_isometry_factorization (P.kraus v k * (compNodeOf P v).iso (P.party v))
    let B := hfac.choose_spec.choose_spec.choose
    B.submatrix id (Fin.cast (congrFun (hdims_eq v) (P.party v)))
  have hgram' : ∀ v k, (kraus' v k)ᴴ * kraus' v k =
      (((compNodeOf P v).iso (P.party v))ᴴ * ((P.kraus v k)ᴴ * P.kraus v k) *
        (compNodeOf P v).iso (P.party v)).submatrix
        (Fin.cast (congrFun (hdims_eq v) (P.party v)))
        (Fin.cast (congrFun (hdims_eq v) (P.party v))) := fun v k => by
    let hfac := exists_rank_isometry_factorization (P.kraus v k * (compNodeOf P v).iso (P.party v))
    let B := hfac.choose_spec.choose_spec.choose
    have hBB : Bᴴ * B = ((compNodeOf P v).iso (P.party v))ᴴ * ((P.kraus v k)ᴴ * P.kraus v k) *
        (compNodeOf P v).iso (P.party v) := by
      rw [hfac.choose_spec.choose_spec.choose_spec.2.2.2.2, conjTranspose_mul, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mul_assoc (P.kraus v k)ᴴ]
    rw [← hBB]
    ext a b
    simp only [kraus', B, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    rfl
  let P' : FineGrainedLOCC m d₀ O :=
    { isLeaf := P.isLeaf
      outcome := P.outcome
      party := P.party
      nextDim := nextD
      kraus := kraus'
      completeness := fun v hv => by
        let V := (compNodeOf P v).iso (P.party v)
        let e := Fin.cast (congrFun (hdims_eq v) (P.party v))
        let L : Matrix (Fin (P.dims v (P.party v))) (Fin (P.dims v (P.party v))) ℂ →ₗ[ℝ]
            Matrix (Fin (dimsOf d₀ P.party nextD v (P.party v)))
              (Fin (dimsOf d₀ P.party nextD v (P.party v))) ℂ :=
          { toFun := fun M => (Vᴴ * M * V).submatrix e e
            map_add' := fun A B => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c A => by ext i j; simp [Matrix.mul_smul, Matrix.smul_mul] }
        have h1 := (P.completeness v hv).map L L.continuous_of_finiteDimensional
        have hL1 : L 1 = 1 := by
          ext i j
          simp only [L, V, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, submatrix_apply,
            (compNodeOf P v).hiso (P.party v), Matrix.one_apply, e, Fin.cast_inj]
        rw [hL1] at h1
        exact h1.congr_fun fun k => hgram' v k }
  have hcum_rel : ∀ v : List ℕ,
      P.cumKraus v =
        prodOp (compNodeOf P v).iso *
          (P'.cumKraus v).submatrix
            (fun x j => Fin.cast (congrFun (hdims_eq v) j).symm (x j)) id := by
    intro v
    induction v with
    | nil =>
      rw [cumKraus_nil, cumKraus_nil]
      ext a b
      rw [Matrix.mul_apply]
      simp only [compNodeOf, prodOp_apply, submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hza
        have hex : ∃ j, a j ≠ z j := by
          by_contra hall; push Not at hall; exact hza (funext hall).symm
        obtain ⟨j, hj⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    | cons k v ih =>
      rw [cumKraus_cons, ih, ← Matrix.mul_assoc]
      let hfac :=
        exists_rank_isometry_factorization (P.kraus v k * (compNodeOf P v).iso (P.party v))
      let B := hfac.choose_spec.choose_spec.choose
      have hWB :
          hfac.choose_spec.choose * B = P.kraus v k * (compNodeOf P v).iso (P.party v) :=
        hfac.choose_spec.choose_spec.choose_spec.2.2.2.1
      have hstep := localOp_mul_prodOp (d := P.dims v) (r := (compNodeOf P v).r) (P.party v)
        (compNodeOf P v).iso (P.kraus v k) hfac.choose_spec.choose B hWB.symm
      rw [hstep, Matrix.mul_assoc]
      dsimp only [compNodeOf]
      congr 1
      let ev : MultiIdx (compNodeOf P v).r ≃ MultiIdx (P'.dims v) :=
        Equiv.piCongrRight fun j => finCongr (congrFun (hdims_eq v) j).symm
      ext y x
      rw [Matrix.mul_apply, submatrix_apply, cumKraus_cons, Matrix.mul_apply, ← ev.sum_comp]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [submatrix_apply, id_eq, ev]
      congr 1
      rw [localOp_apply, localOp_apply]
      simp only [P', kraus', B, submatrix_apply, id_eq]
      split_ifs with h1 h2 h2
      · apply congr_arg₂ B
        · exact Fin.ext (by simp only [splitPartyUpdate_fst]; rfl)
        · exact Fin.ext (by
            simp only [splitParty_fst, Fin.val_cast, Equiv.piCongrRight_apply,
              Pi.map_apply, finCongr_apply])
      · exfalso; apply h2
        funext j
        have hj := congrFun h1 j
        apply Fin.ext
        have hj' := congrArg Fin.val hj
        simp only [splitPartyUpdate_snd, splitParty_snd, Equiv.piCongrRight_apply,
          Pi.map_apply, finCongr_apply, Fin.val_cast] at hj' ⊢
        exact hj'
      · exfalso; apply h1
        funext j
        have hj := congrFun h2 j
        apply Fin.ext
        have hj' := congrArg Fin.val hj
        simp only [splitPartyUpdate_snd, splitParty_snd, Equiv.piCongrRight_apply,
          Pi.map_apply, finCongr_apply, Fin.val_cast] at hj' ⊢
        exact hj'
      · rfl
  refine ⟨P', rfl, rfl, rfl, fun v j => by
    change dimsOf d₀ P.party nextD v j ≤ d₀ j
    rw [hdims_eq v]
    exact (compNodeOf P v).hr_le j, ?_, ?_⟩
  · intro v k h0
    have h0' : (kraus' v k)ᴴ * kraus' v k = 0 := by
      rw [hgram' v k, h0, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul]; rfl
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [h0', Matrix.trace_zero])
  · intro v
    rw [hcum_rel v, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (prodOp (compNodeOf P v).iso)ᴴ,
      prodOp_conjTranspose_mul_self _ (compNodeOf P v).hiso, Matrix.one_mul]
    let e : MultiIdx (compNodeOf P v).r ≃ MultiIdx (P'.dims v) :=
      Equiv.piCongrRight fun j => finCongr (congrFun (hdims_eq v) j).symm
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact (e.sum_comp fun z => star (P'.cumKraus v z a) * P'.cumKraus v z b).symm

end FineGrainedLOCC

end Papers.arxiv_1904_10985
