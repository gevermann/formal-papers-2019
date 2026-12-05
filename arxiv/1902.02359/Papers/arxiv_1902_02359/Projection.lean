module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Joel J. Wallman, Joseph
   Emerson, "Clifford recompilation for faster classical simulation of quantum circuits",
   arXiv:1902.02359, https://arxiv.org/abs/1902.02359, DOI:
   https://doi.org/10.22331/q-2019-08-05-170. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_1902_02359.Extent

/-!
# Clifford Projection Theorem and Identity-Tensor Invariance (`arXiv:1902.02359`)

This module proves the **Clifford Projection Theorem**: for every $(n+1)$-qubit Clifford unitary
$C \in \mathcal{C}_{n+1}$, its $(0,0)$-block
$M = (I^{\otimes n} \otimes \bra{0}) C (I^{\otimes n} \otimes \ket{0})$ satisfies
$\Omega(M) \le 1$. As an immediate corollary, we obtain exact identity-tensor invariance
$\Omega(A \otimes I^{\otimes k}) = \Omega(A)$ (`main.tex:493, 516`).
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

theorem isNonScalarPauli_pauliZAt {n : ℕ} (q : Fin n) : IsNonScalarPauli (pauliZAt q) := by
  rw [isNonScalarPauli_iff]
  right
  intro h0
  have hq := congrFun h0 q
  simp [pauliZAt_eq] at hq

theorem anticommute_symm {n : ℕ} {P Q : PauliOp (Fin n)} (h : Anticommute P Q) :
    Anticommute Q P := by
  rw [anticommute_iff_symplecticInner_eq_one] at h ⊢
  rw [PauliOp.symplecticInner_def] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem anticommute_iff_toMatrix_mul {n : ℕ} (P Q : PauliOp (Fin n)) :
    Anticommute P Q ↔ P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) := by
  constructor
  · exact toMatrix_mul_of_anticommute
  · intro h
    rcases commute_or_anticommute P Q with hc | ha
    · exfalso
      have hcomm : P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix := by
        rw [← PauliOp.toMatrix_mul, hc.eq, PauliOp.toMatrix_mul]
      have hneg : Q.toMatrix * P.toMatrix = 0 := by
        ext u v
        have huv := congrFun (congrFun (hcomm.symm.trans h) u) v
        simp only [Matrix.neg_apply, Matrix.zero_apply] at huv ⊢
        linear_combination (1 / 2 : ℂ) * huv
      have hprod := PauliOp.toMatrix_mul Q P
      rw [hneg] at hprod
      have hunit := unitary_mul_conjTranspose (pauliUnitary (Q * P))
      rw [coe_pauliUnitary, hprod, Matrix.zero_mul] at hunit
      have h00 := congrFun (congrFun hunit 0) 0
      simp at h00
    · exact ha

private lemma fin_snoc_eq_iff {n : ℕ} (u v : Fin n → ZMod 2) (a b : ZMod 2) :
    (Fin.snoc u a : Fin (n + 1) → ZMod 2) = Fin.snoc v b ↔ u = v ∧ a = b := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ by simpa using congrFun h i.castSucc,
      by simpa using congrFun h (Fin.last n)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ### 2. Clifford Projection Theorem and Identity-Tensor Invariance (`main.tex:493, 516`) -/

/-- The $(0,0)$-block $(I^{\otimes n} \otimes \bra{0}) A (I^{\otimes n} \otimes \ket{0})$ of an
$(n+1)$-qubit matrix $A$. -/
def projZeroBlock {n : ℕ} (A : QubitMatrix (n + 1)) : QubitMatrix n :=
  Matrix.of fun u v ↦ A (Fin.snoc u 0) (Fin.snoc v 0)

theorem projZeroBlock_apply {n : ℕ} (A : QubitMatrix (n + 1)) (u v : Fin n → ZMod 2) :
    projZeroBlock A u v = A (Fin.snoc u 0) (Fin.snoc v 0) := by
  rfl

theorem projZeroBlock_smul {n : ℕ} (c : ℂ) (A : QubitMatrix (n + 1)) :
    projZeroBlock (c • A) = c • projZeroBlock A := by
  ext u v; rfl

theorem projZeroBlock_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QubitMatrix (n + 1)) :
    projZeroBlock (∑ i ∈ s, f i) = ∑ i ∈ s, projZeroBlock (f i) := by
  ext u v; simp [projZeroBlock_apply]

theorem projZeroBlock_qubitKron_one {n : ℕ} (A : QubitMatrix n) :
    projZeroBlock (qubitKron A (1 : QubitMatrix 1)) = A := by
  ext u v
  rw [projZeroBlock_apply, qubitKron_apply]
  have h1 : (splitBits n 1 (Fin.snoc u (0 : ZMod 2))).1 = u := by
    rw [splitBits_fst]; funext i
    change (Fin.snoc u (0 : ZMod 2) : Fin (n + 1) → ZMod 2) i.castSucc = u i
    simp
  have h2 : (splitBits n 1 (Fin.snoc v (0 : ZMod 2))).1 = v := by
    rw [splitBits_fst]; funext i
    change (Fin.snoc v (0 : ZMod 2) : Fin (n + 1) → ZMod 2) i.castSucc = v i
    simp
  have h3 : (splitBits n 1 (Fin.snoc u (0 : ZMod 2))).2 =
      (splitBits n 1 (Fin.snoc v (0 : ZMod 2))).2 := by
    rw [splitBits_snd, splitBits_snd]; funext j; fin_cases j
    change (Fin.snoc u (0 : ZMod 2) : Fin (n + 1) → ZMod 2) (Fin.last n) =
      (Fin.snoc v (0 : ZMod 2) : Fin (n + 1) → ZMod 2) (Fin.last n)
    simp
  rw [h1, h2, h3, Matrix.one_apply_eq, mul_one]

/-- Helper: extracting the $(a,b)$ $n$-qubit block of an $(n+1)$-qubit matrix. -/
private def blockOf {n : ℕ} (A : QubitMatrix (n + 1)) (a b : ZMod 2) : QubitMatrix n :=
  Matrix.of fun u v ↦ A (Fin.snoc u a) (Fin.snoc v b)

private lemma blockOf_mul {n : ℕ} (A B : QubitMatrix (n + 1)) (a b : ZMod 2) :
    blockOf (A * B) a b = blockOf A a 0 * blockOf B 0 b + blockOf A a 1 * blockOf B 1 b := by
  ext u v
  simp only [blockOf, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  let e : (Fin (n + 1) → ZMod 2) ≃ (Fin n → ZMod 2) × ZMod 2 :=
    { toFun := fun w ↦ (Fin.init w, w (Fin.last n))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun w ↦ Fin.snoc_init_self w
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [Fin.init]) (by simp) }
  rw [Fintype.sum_equiv e _
    (fun p : (Fin n → ZMod 2) × ZMod 2 ↦
      A (Fin.snoc u a) (Fin.snoc p.1 p.2) * B (Fin.snoc p.1 p.2) (Fin.snoc v b))
    (fun w ↦ by simp [e]), Fintype.sum_prod_type_right]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma blockOf_conjTranspose {n : ℕ} (A : QubitMatrix (n + 1)) (a b : ZMod 2) :
    blockOf Aᴴ a b = (blockOf A b a)ᴴ := by
  ext u v; rfl

private lemma blockOf_one {n : ℕ} (a b : ZMod 2) :
    blockOf (1 : QubitMatrix (n + 1)) a b = if a = b then 1 else 0 := by
  ext u v
  simp only [blockOf, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.one_apply]
    refine if_congr (by simp) rfl rfl
  · simp only [hab, ↓reduceIte, Matrix.zero_apply]
    have hne : (Fin.snoc u a : Fin (n + 1) → ZMod 2) ≠ Fin.snoc v b := fun h ↦
      hab ((fin_snoc_eq_iff u v a b).mp h).2
    simp [hne]

private lemma blockOf_pauliZLast {n : ℕ} (a b : ZMod 2) :
    blockOf (pauliZAt (Fin.last n)).toMatrix a b =
      if a = b then ((-1 : ℂ) ^ a.val) • (1 : QubitMatrix n) else 0 := by
  ext u v
  simp only [blockOf, Matrix.of_apply, pauliZAt_eq, PauliOp.toMatrix_apply,
    PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero,
    one_mul, add_zero]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      have hprod : (∏ q : Fin (n + 1),
          (-1 : ℂ) ^ ((Pi.single (M := fun _ ↦ ZMod 2) (Fin.last n) 1 q) *
            (Fin.snoc u a : Fin (n + 1) → ZMod 2) q).val) =
          (-1 : ℂ) ^ a.val := by
        rw [Finset.prod_eq_single (Fin.last n)]
        · simp
        · intro q _ hq; simp [Pi.single_eq_of_ne hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp [hprod]
    · have hne : (Fin.snoc u a : Fin (n + 1) → ZMod 2) ≠ Fin.snoc v a := fun h ↦
        huv ((fin_snoc_eq_iff u v a a).mp h).1
      simp [huv, hne]
  · simp only [hab, ↓reduceIte, Matrix.zero_apply]
    have hne : (Fin.snoc u a : Fin (n + 1) → ZMod 2) ≠ Fin.snoc v b := fun h ↦
      hab ((fin_snoc_eq_iff u v a b).mp h).2
    simp [hne]

private def pauliInit {n : ℕ} (P : PauliOp (Fin (n + 1))) : PauliOp (Fin n) :=
  ⟨P.phase, Fin.init P.xVec, Fin.init P.zVec⟩

private lemma blockOf_pauli_xLast_zero {n : ℕ} {P : PauliOp (Fin (n + 1))}
    (hx : P.xVec (Fin.last n) = 0) (a b : ZMod 2) :
    blockOf P.toMatrix a b =
      if a = b then ((-1 : ℂ) ^ (P.zVec (Fin.last n) * a).val) • (pauliInit P).toMatrix else 0 := by
  have hsnoc_add : ∀ v : Fin n → ZMod 2,
      (Fin.snoc v b : Fin (n + 1) → ZMod 2) + P.xVec = Fin.snoc (v + Fin.init P.xVec) b := by
    intro v; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [hx]
    · simp [Fin.init]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    ext u v
    simp only [blockOf, Matrix.of_apply, PauliOp.toMatrix_apply, pauliInit, Matrix.smul_apply,
      smul_eq_mul, hsnoc_add v]
    have hiff : (Fin.snoc u a : Fin (n + 1) → ZMod 2) = Fin.snoc (v + Fin.init P.xVec) a ↔
        u = v + Fin.init P.xVec := by
      rw [fin_snoc_eq_iff]; simp
    by_cases huv : u = v + Fin.init P.xVec
    · have h1 := hiff.mpr huv
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), ite_eq_left_iff.mpr (fun h ↦ (h huv).elim)]
      rw [Fin.prod_univ_castSucc]
      have hcast : (∏ i : Fin n, (-1 : ℂ) ^ (P.zVec i.castSucc *
          (Fin.snoc v a : Fin (n + 1) → ZMod 2) i.castSucc).val) =
          ∏ i : Fin n, (-1 : ℂ) ^ (Fin.init P.zVec i * v i).val :=
        Finset.prod_congr rfl fun i _ ↦ by simp [Fin.init]
      rw [hcast, Fin.snoc_last]; ring
    · have h1 : (Fin.snoc u a : Fin (n + 1) → ZMod 2) ≠ Fin.snoc (v + Fin.init P.xVec) a :=
        fun h ↦ huv (hiff.mp h)
      simp [h1, huv]
  · simp only [hab, ↓reduceIte]
    ext u v
    simp only [blockOf, Matrix.of_apply, PauliOp.toMatrix_apply, Matrix.zero_apply, hsnoc_add v]
    have hne : (Fin.snoc u a : Fin (n + 1) → ZMod 2) ≠ Fin.snoc (v + Fin.init P.xVec) b :=
      fun h ↦ hab ((fin_snoc_eq_iff u (v + Fin.init P.xVec) a b).mp h).2
    simp [hne]

private lemma blockOf_pauli_xLast_one {n : ℕ} {P : PauliOp (Fin (n + 1))}
    (hx : P.xVec (Fin.last n) = 1) (a b : ZMod 2) :
    blockOf P.toMatrix a b =
      if a ≠ b then ((-1 : ℂ) ^ (P.zVec (Fin.last n) * b).val) • (pauliInit P).toMatrix else 0 := by
  have hsnoc_add : ∀ v : Fin n → ZMod 2,
      (Fin.snoc v b : Fin (n + 1) → ZMod 2) + P.xVec = Fin.snoc (v + Fin.init P.xVec) (b + 1) := by
    intro v; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [hx]
    · simp [Fin.init]
  have hab_iff : a ≠ b ↔ a = b + 1 := (by decide : ∀ x y : ZMod 2, x ≠ y ↔ x = y + 1) a b
  by_cases hab : a ≠ b
  · have ha1 : a = b + 1 := hab_iff.mp hab
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hab).elim)]
    ext u v
    simp only [blockOf, Matrix.of_apply, PauliOp.toMatrix_apply, pauliInit, Matrix.smul_apply,
      smul_eq_mul, hsnoc_add v]
    have hiff : (Fin.snoc u a : Fin (n + 1) → ZMod 2) = Fin.snoc (v + Fin.init P.xVec) (b + 1) ↔
        u = v + Fin.init P.xVec := by
      rw [ha1, fin_snoc_eq_iff]; simp
    by_cases huv : u = v + Fin.init P.xVec
    · have h1 := hiff.mpr huv
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), ite_eq_left_iff.mpr (fun h ↦ (h huv).elim)]
      rw [Fin.prod_univ_castSucc]
      have hcast : (∏ i : Fin n, (-1 : ℂ) ^ (P.zVec i.castSucc *
          (Fin.snoc v b : Fin (n + 1) → ZMod 2) i.castSucc).val) =
          ∏ i : Fin n, (-1 : ℂ) ^ (Fin.init P.zVec i * v i).val :=
        Finset.prod_congr rfl fun i _ ↦ by simp [Fin.init]
      rw [hcast, Fin.snoc_last]; ring
    · have h1 : (Fin.snoc u a : Fin (n + 1) → ZMod 2) ≠ Fin.snoc (v + Fin.init P.xVec) (b + 1) :=
        fun h ↦ huv (hiff.mp h)
      simp [h1, huv]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hab h).elim)]
    ext u v
    simp only [blockOf, Matrix.of_apply, PauliOp.toMatrix_apply, Matrix.zero_apply, hsnoc_add v]
    have hne : (Fin.snoc u a : Fin (n + 1) → ZMod 2) ≠ Fin.snoc (v + Fin.init P.xVec) (b + 1) :=
      fun h ↦ hab (hab_iff.mpr ((fin_snoc_eq_iff u (v + Fin.init P.xVec) a (b + 1)).mp h).2)
    simp [hne]

private def pauliSnoc {n : ℕ} (P : PauliOp (Fin n)) (zLast : ZMod 2) : PauliOp (Fin (n + 1)) :=
  ⟨P.phase, Fin.snoc P.xVec 0, Fin.snoc P.zVec zLast⟩

private lemma blockOf_pauliSnoc {n : ℕ} (P : PauliOp (Fin n)) (zLast a b : ZMod 2) :
    blockOf (pauliSnoc P zLast).toMatrix a b =
      if a = b then ((-1 : ℂ) ^ (zLast * a).val) • P.toMatrix else 0 := by
  have hx : (pauliSnoc P zLast).xVec (Fin.last n) = 0 := by simp [pauliSnoc]
  rw [blockOf_pauli_xLast_zero hx]
  have hinit : pauliInit (pauliSnoc P zLast) = P := by
    ext i <;> simp [pauliInit, pauliSnoc]
  have hz : (pauliSnoc P zLast).zVec (Fin.last n) = zLast := by simp [pauliSnoc]
  rw [hinit, hz]

/-- **Clifford Projection Theorem** (`main.tex:493, 516`):
for every $C \in \mathcal{C}_{n+1}$, its $(0,0)$-block
$M = (I^{\otimes n} \otimes \bra{0}) C (I^{\otimes n} \otimes \ket{0})$ satisfies
$\Omega(M) \le 1$. -/
theorem clifford_proj_extent_le_one {n : ℕ} (C : CliffordGroup (n + 1)) :
    cliffordExtent n (projZeroBlock (C.1 : QubitMatrix (n + 1))) ≤ 1 := by
  set M : QubitMatrix n := blockOf (C.1 : QubitMatrix (n + 1)) 0 0
  set N : QubitMatrix n := blockOf (C.1 : QubitMatrix (n + 1)) 1 0
  set M' : QubitMatrix n := blockOf (C.1 : QubitMatrix (n + 1)) 0 1
  set N' : QubitMatrix n := blockOf (C.1 : QubitMatrix (n + 1)) 1 1
  have hM_eq : projZeroBlock (C.1 : QubitMatrix (n + 1)) = M := rfl
  rw [hM_eq]
  have hunitL : Mᴴ * M + Nᴴ * N = 1 := by
    have h := congrArg (fun X ↦ blockOf X 0 0) (unitary_conjTranspose_mul C.1)
    rw [blockOf_mul, blockOf_conjTranspose, blockOf_conjTranspose, blockOf_one] at h
    simpa [M, N] using h
  have hunitR : M * Mᴴ + M' * M'ᴴ = 1 := by
    have h := congrArg (fun X ↦ blockOf X 0 0) (unitary_mul_conjTranspose C.1)
    rw [blockOf_mul, blockOf_conjTranspose, blockOf_conjTranspose, blockOf_one] at h
    simpa [M, M'] using h
  -- Conjugate $Z_{\text{last}}$ by $C^\dagger$:
  obtain ⟨Q, hQh, hQeq⟩ := clifford_conj_hermitian C⁻¹ (isHermitianPauli_pauliZAt (Fin.last n))
  have hCQ : (C.1 : QubitMatrix (n + 1)) * Q.toMatrix =
      (pauliZAt (Fin.last n)).toMatrix * (C.1 : QubitMatrix (n + 1)) := by
    have h1 : (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix *
        (C.1 : QubitMatrix (n + 1)) = Q.toMatrix := by
      simpa [Subgroup.coe_inv, coe_unitary_inv, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose] using hQeq
    calc
      (C.1 : QubitMatrix (n + 1)) * Q.toMatrix
          = (C.1 : QubitMatrix (n + 1)) * ((C.1 : QubitMatrix (n + 1))ᴴ *
              (pauliZAt (Fin.last n)).toMatrix * (C.1 : QubitMatrix (n + 1))) := by rw [← h1]
      _ = ((C.1 : QubitMatrix (n + 1)) * (C.1 : QubitMatrix (n + 1))ᴴ) *
            ((pauliZAt (Fin.last n)).toMatrix * (C.1 : QubitMatrix (n + 1))) := by
            simp only [Matrix.mul_assoc]
      _ = (pauliZAt (Fin.last n)).toMatrix * (C.1 : QubitMatrix (n + 1)) := by
            rw [unitary_mul_conjTranspose, Matrix.one_mul]
  have hQ_ns : IsNonScalarPauli Q := by
    have h1 := clifford_conj_nonScalar_hermitian C⁻¹ (isHermitianPauli_pauliZAt (Fin.last n))
      (isNonScalarPauli_pauliZAt (Fin.last n))
    obtain ⟨Q', _, hns', hQ'eq⟩ := h1
    have : Q = Q' := PauliOp.toMatrix_injective (hQeq.symm.trans hQ'eq)
    rwa [this]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  by_cases hQx : Q.xVec (Fin.last n) = 0
  · -- $[Q, Z_{\text{last}}] = 0$: $Q = \mathrm{diag}(P_0, \epsilon P_0)$
    set P₀ : PauliOp (Fin n) := pauliInit Q
    have hP₀_herm : IsHermitianPauli P₀ := by
      have hQ00 := blockOf_pauli_xLast_zero hQx 0 0
      have hQ2 := toMatrix_mul_self_of_hermitian hQh
      have hblk := congrArg (fun X ↦ blockOf X 0 0) hQ2
      rw [blockOf_mul, blockOf_pauli_xLast_zero hQx 0 0, blockOf_pauli_xLast_zero hQx 0 1,
        blockOf_pauli_xLast_zero hQx 1 0, blockOf_one] at hblk
      simp only [↓reduceIte, h01, h10, mul_zero, ZMod.val_zero, pow_zero, one_smul,
        add_zero] at hblk
      exact (isHermitianPauli_iff P₀).mpr
        (PauliOp.toMatrix_injective (by simpa [PauliOp.toMatrix_mul]))
    have hMP₀ : M * P₀.toMatrix = M := by
      have h := congrArg (fun X ↦ blockOf X 0 0) hCQ
      rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_zero hQx 0 0,
        blockOf_pauli_xLast_zero hQx 1 0, blockOf_pauliZLast 0 0, blockOf_pauliZLast 0 1] at h
      simpa [M, P₀, h01, h10] using h
    have hNP₀ : N * P₀.toMatrix = -N := by
      have h := congrArg (fun X ↦ blockOf X 1 0) hCQ
      rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_zero hQx 0 0,
        blockOf_pauli_xLast_zero hQx 1 0, blockOf_pauliZLast 1 0, blockOf_pauliZLast 1 1] at h
      simpa [N, P₀, h01, h10, hv1] using h
    by_cases hP₀_ns : IsNonScalarPauli P₀
    · -- **Case 4**: $P_0$ non-scalar Hermitian!
      -- Step 4.1: Conjugate $I \otimes Z = Z_{\text{last}}$ by $C$:
      obtain ⟨S, hSh, hSns, hSeq⟩ := clifford_conj_nonScalar_hermitian C
        (isHermitianPauli_pauliZAt (Fin.last n)) (isNonScalarPauli_pauliZAt (Fin.last n))
      have hSC : S.toMatrix * (C.1 : QubitMatrix (n + 1)) =
          (C.1 : QubitMatrix (n + 1)) * (pauliZAt (Fin.last n)).toMatrix := by
        calc
          S.toMatrix * (C.1 : QubitMatrix (n + 1))
              = ((C.1 : QubitMatrix (n + 1)) * (pauliZAt (Fin.last n)).toMatrix *
                  (C.1 : QubitMatrix (n + 1))ᴴ) * (C.1 : QubitMatrix (n + 1)) := by rw [← hSeq]
          _ = (C.1 : QubitMatrix (n + 1)) * (pauliZAt (Fin.last n)).toMatrix := by
                simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
      have hSx : S.xVec (Fin.last n) = 0 := by
        have hcommSQ : Commute S (pauliZAt (Fin.last n)) := by
          have hcommQ : Commute Q (pauliZAt (Fin.last n)) := by
            rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def,
              Finset.sum_eq_single (Fin.last n)]
            · simp [PauliOp.symplecticVec_apply, pauliZAt_eq, hQx]
            · intro q _ hq; simp [PauliOp.symplecticVec_apply, pauliZAt_eq, Pi.single_eq_of_ne hq]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hCZ : (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix =
              Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
            calc
              (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix
                  = (C.1 : QubitMatrix (n + 1))ᴴ * ((pauliZAt (Fin.last n)).toMatrix *
                      (C.1 : QubitMatrix (n + 1))) * (C.1 : QubitMatrix (n + 1))ᴴ := by
                      simp only [Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.mul_one]
              _ = (C.1 : QubitMatrix (n + 1))ᴴ * ((C.1 : QubitMatrix (n + 1)) * Q.toMatrix) *
                    (C.1 : QubitMatrix (n + 1))ᴴ := by rw [hCQ]
              _ = Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
                    simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
          apply PauliOp.toMatrix_injective
          rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
          calc
            S.toMatrix * (pauliZAt (Fin.last n)).toMatrix
                = (C.1 : QubitMatrix (n + 1)) * (pauliZAt (Fin.last n)).toMatrix *
                    ((C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix) := by
                    rw [← hSeq, Matrix.mul_assoc]
            _ = (C.1 : QubitMatrix (n + 1)) * ((pauliZAt (Fin.last n)).toMatrix * Q.toMatrix) *
                  (C.1 : QubitMatrix (n + 1))ᴴ := by
                  rw [hCZ]; simp only [Matrix.mul_assoc]
            _ = (C.1 : QubitMatrix (n + 1)) * (Q.toMatrix * (pauliZAt (Fin.last n)).toMatrix) *
                  (C.1 : QubitMatrix (n + 1))ᴴ := by
                  rw [← PauliOp.toMatrix_mul, hcommQ.symm.eq, PauliOp.toMatrix_mul]
            _ = (pauliZAt (Fin.last n)).toMatrix * S.toMatrix := by
                  rw [← Matrix.mul_assoc, hCQ, Matrix.mul_assoc, ← hSeq]
                  simp only [Matrix.mul_assoc]
        have hsi :=
          (PauliOp.commute_iff_symplecticInner_eq_zero S (pauliZAt (Fin.last n))).mp hcommSQ
        rw [PauliOp.symplecticInner_def, Finset.sum_eq_single (Fin.last n)] at hsi
        · simpa [PauliOp.symplecticVec_apply, pauliZAt_eq] using hsi
        · intro q _ hq; simp [PauliOp.symplecticVec_apply, pauliZAt_eq, Pi.single_eq_of_ne hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      set S₀ : PauliOp (Fin n) := pauliInit S
      have hS₀_herm : IsHermitianPauli S₀ := by
        have hblk := congrArg (fun X ↦ blockOf X 0 0) (toMatrix_mul_self_of_hermitian hSh)
        rw [blockOf_mul, blockOf_pauli_xLast_zero hSx 0 0, blockOf_pauli_xLast_zero hSx 0 1,
          blockOf_pauli_xLast_zero hSx 1 0, blockOf_one] at hblk
        simp only [↓reduceIte, h01, h10, mul_zero, ZMod.val_zero, pow_zero, one_smul,
          add_zero] at hblk
        exact (isHermitianPauli_iff S₀).mpr
          (PauliOp.toMatrix_injective (by simpa [PauliOp.toMatrix_mul]))
      have hS₀M : S₀.toMatrix * M = M := by
        have h := congrArg (fun X ↦ blockOf X 0 0) hSC
        rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_zero hSx 0 0,
          blockOf_pauli_xLast_zero hSx 0 1, blockOf_pauliZLast 0 0, blockOf_pauliZLast 1 0] at h
        simpa [M, S₀, h01, h10] using h
      have hS₀N : ((-1 : ℂ) ^ (S.zVec (Fin.last n)).val) • (S₀.toMatrix * N) = N := by
        have h := congrArg (fun X ↦ blockOf X 1 0) hSC
        rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_zero hSx 1 0,
          blockOf_pauli_xLast_zero hSx 1 1, blockOf_pauliZLast 0 0, blockOf_pauliZLast 1 0] at h
        simpa [N, S₀, h01, h10, Matrix.smul_mul] using h
      -- Step 4.2: Pick $A_0$ anticommuting with $P_0$; conjugate $A_0 \otimes I$ by $C$:
      obtain ⟨A₀, hA₀_herm, hA₀_anti⟩ := exists_anticommuting_hermitian hP₀_ns
      let A : PauliOp (Fin (n + 1)) := pauliSnoc A₀ 0
      have hA_herm : IsHermitianPauli A := by
        have h2 := toMatrix_mul_self_of_hermitian hA₀_herm
        rw [isHermitianPauli_iff]
        apply PauliOp.toMatrix_injective
        rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_one]
        ext u v
        have h := congrArg (fun X ↦ X (Fin.init u) (Fin.init v)) h2
        -- Simpler: check `(A * A).toMatrix` blockwise!
        have hblk : ∀ a b : ZMod 2, blockOf (A.toMatrix * A.toMatrix) a b =
            blockOf (1 : QubitMatrix (n + 1)) a b := by
          intro a b
          rw [blockOf_mul, blockOf_pauliSnoc, blockOf_pauliSnoc, blockOf_pauliSnoc,
            blockOf_pauliSnoc, blockOf_one]
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · subst ha hb; simp [h2]
          · have hb1 : b = 1 := by revert b hb; decide
            subst ha hb1; simp [h01]
          · have ha1 : a = 1 := by revert a ha; decide
            subst ha1 hb; simp [h10]
          · have ha1 : a = 1 := by revert a ha; decide
            have hb1 : b = 1 := by revert b hb; decide
            subst ha1 hb1; simp [h01, h10, h2]
        have heq := congrFun (congrFun (hblk (u (Fin.last n)) (v (Fin.last n))) (Fin.init u))
          (Fin.init v)
        have hu : Fin.snoc (Fin.init u) (u (Fin.last n)) = u := Fin.snoc_init_self u
        have hv : Fin.snoc (Fin.init v) (v (Fin.last n)) = v := Fin.snoc_init_self v
        simp only [blockOf, Matrix.of_apply] at heq
        rw [hu, hv] at heq
        exact heq
      have hAQ_anti : Anticommute A Q := by
        have h1 := (anticommute_iff_symplecticInner_eq_one A₀ P₀).mp (anticommute_symm hA₀_anti)
        rw [anticommute_iff_symplecticInner_eq_one, PauliOp.symplecticInner_def,
          Fin.sum_univ_castSucc]
        simp only [PauliOp.symplecticVec_apply]
        have hlast : A.xVec (Fin.last n) * Q.zVec (Fin.last n) +
            A.zVec (Fin.last n) * Q.xVec (Fin.last n) = 0 := by
          simp [A, pauliSnoc, hQx]
        rw [hlast, add_zero]
        simpa [A, pauliSnoc, P₀, pauliInit, Fin.init, PauliOp.symplecticInner_def,
          PauliOp.symplecticVec_apply] using h1
      obtain ⟨R, hRh, hReq⟩ := clifford_conj_hermitian C hA_herm
      have hRC : R.toMatrix * (C.1 : QubitMatrix (n + 1)) =
          (C.1 : QubitMatrix (n + 1)) * A.toMatrix := by
        calc
          R.toMatrix * (C.1 : QubitMatrix (n + 1))
              = ((C.1 : QubitMatrix (n + 1)) * A.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ) *
                  (C.1 : QubitMatrix (n + 1)) := by rw [← hReq]
          _ = (C.1 : QubitMatrix (n + 1)) * A.toMatrix := by
                simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
      have hRx : R.xVec (Fin.last n) = 1 := by
        have hantiRZ : Anticommute R (pauliZAt (Fin.last n)) := by
          rw [anticommute_iff_toMatrix_mul]
          have hCZ : (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix =
              Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
            calc
              (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix
                  = (C.1 : QubitMatrix (n + 1))ᴴ * ((pauliZAt (Fin.last n)).toMatrix *
                      (C.1 : QubitMatrix (n + 1))) * (C.1 : QubitMatrix (n + 1))ᴴ := by
                      simp only [Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.mul_one]
              _ = (C.1 : QubitMatrix (n + 1))ᴴ * ((C.1 : QubitMatrix (n + 1)) * Q.toMatrix) *
                    (C.1 : QubitMatrix (n + 1))ᴴ := by rw [hCQ]
              _ = Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
                    simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
          calc
            R.toMatrix * (pauliZAt (Fin.last n)).toMatrix
                = (C.1 : QubitMatrix (n + 1)) * (A.toMatrix * Q.toMatrix) *
                    (C.1 : QubitMatrix (n + 1))ᴴ := by
                    rw [← hReq, Matrix.mul_assoc, hCZ]; simp only [Matrix.mul_assoc]
            _ = -((C.1 : QubitMatrix (n + 1)) * (Q.toMatrix * A.toMatrix) *
                    (C.1 : QubitMatrix (n + 1))ᴴ) := by
                    rw [toMatrix_mul_of_anticommute hAQ_anti, Matrix.mul_neg, Matrix.neg_mul]
            _ = -((pauliZAt (Fin.last n)).toMatrix * R.toMatrix) := by
                    rw [← Matrix.mul_assoc, hCQ, Matrix.mul_assoc, ← hReq]
                    simp only [Matrix.mul_assoc]
        have hsi := (anticommute_iff_symplecticInner_eq_one R (pauliZAt (Fin.last n))).mp hantiRZ
        rw [PauliOp.symplecticInner_def, Finset.sum_eq_single (Fin.last n)] at hsi
        · simpa [pauliZAt_eq] using hsi
        · intro q _ hq; simp [pauliZAt_eq, Pi.single_eq_of_ne hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      set R₀ : PauliOp (Fin n) := pauliInit R
      have hR₀N : ((-1 : ℂ) ^ (R.zVec (Fin.last n)).val) • (R₀.toMatrix * N) = M * A₀.toMatrix := by
        have h := congrArg (fun X ↦ blockOf X 0 0) hRC
        rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_one hRx 0 0,
          blockOf_pauli_xLast_one hRx 0 1, blockOf_pauliSnoc, blockOf_pauliSnoc] at h
        simpa [M, N, R₀, h01, Matrix.smul_mul] using h
      have hR₀M : R₀.toMatrix * M = N * A₀.toMatrix := by
        have h := congrArg (fun X ↦ blockOf X 1 0) hRC
        rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_one hRx 1 0,
          blockOf_pauli_xLast_one hRx 1 1, blockOf_pauliSnoc, blockOf_pauliSnoc] at h
        simpa [M, N, R₀, h10] using h
      -- Step 4.3: Construct Pauli $B_0$ so that $B_0 N$ is orthogonal to $M$ on the left:
      have hB0_exists : ∃ B₀ : PauliOp (Fin n),
          IsHermitianPauli B₀ ∧ S₀.toMatrix * (B₀.toMatrix * N) = -(B₀.toMatrix * N) := by
        by_cases hSz : S.zVec (Fin.last n) = 0
        · -- Then $S_0 N = N$, and $S_0$ must be non-scalar (else $S = \pm I$, impossible):
          have hS₀_ns : IsNonScalarPauli S₀ := by
            rw [isNonScalarPauli_iff]
            by_contra h0
            push Not at h0
            rcases h0 with ⟨hx0, hz0⟩
            apply (isNonScalarPauli_iff S).mp hSns |> fun h ↦ by
              rcases h with hxS | hzS
              · apply hxS; ext i; refine Fin.lastCases hSx (fun j ↦ congrFun hx0 j) i
              · apply hzS; ext i; refine Fin.lastCases hSz (fun j ↦ congrFun hz0 j) i
          obtain ⟨B₀, hB₀_h, hB₀_anti⟩ := exists_anticommuting_hermitian hS₀_ns
          refine ⟨B₀, hB₀_h, ?_⟩
          rw [← Matrix.mul_assoc, toMatrix_mul_of_anticommute hB₀_anti,
            Matrix.neg_mul, Matrix.mul_assoc]
          have hSN' : S₀.toMatrix * N = N := by simpa [hSz] using hS₀N
          rw [hSN']
        · have hSz1 : S.zVec (Fin.last n) = 1 :=
            (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hSz
          refine ⟨1, isHermitianPauli_one, ?_⟩
          simp only [PauliOp.toMatrix_one, Matrix.one_mul]
          have hSN' : -(S₀.toMatrix * N) = N := by
            rw [hSz1, hv1, pow_one, neg_one_smul] at hS₀N
            exact hS₀N
          calc S₀.toMatrix * N = -(-(S₀.toMatrix * N)) := (neg_neg _).symm
            _ = -N := congrArg Neg.neg hSN'
      obtain ⟨B₀, hB₀_herm, hS₀B₀N⟩ := hB0_exists
      set U_mat : QubitMatrix n := M + B₀.toMatrix * N
      have hMBN : Mᴴ * (B₀.toMatrix * N) = 0 := by
        have hM_star : Mᴴ * S₀.toMatrix = Mᴴ := by
          have h := congrArg Matrix.conjTranspose hS₀M
          rw [Matrix.conjTranspose_mul,
            (isHermitianPauli_iff_matrix_isHermitian S₀).mp hS₀_herm] at h
          exact h
        have hneg : Mᴴ * (B₀.toMatrix * N) = -(Mᴴ * (B₀.toMatrix * N)) := by
          calc
            Mᴴ * (B₀.toMatrix * N) = (Mᴴ * S₀.toMatrix) * (B₀.toMatrix * N) := by rw [hM_star]
            _ = Mᴴ * (S₀.toMatrix * (B₀.toMatrix * N)) := by rw [Matrix.mul_assoc]
            _ = -(Mᴴ * (B₀.toMatrix * N)) := by rw [hS₀B₀N, Matrix.mul_neg]
        ext u v
        have huv := congrFun (congrFun hneg u) v
        simp only [Matrix.neg_apply, Matrix.zero_apply] at huv ⊢
        linear_combination (1 / 2 : ℂ) * huv
      have hBNM : (B₀.toMatrix * N)ᴴ * M = 0 := by
        have h := congrArg Matrix.conjTranspose hMBN
        simpa [Matrix.conjTranspose_mul] using h
      have hU_unit : U_mat ∈ QubitUnitary n := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        simp only [U_mat]
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          hMBN, hBNM, add_zero, zero_add, Matrix.conjTranspose_mul,
          (isHermitianPauli_iff_matrix_isHermitian B₀).mp hB₀_herm]
        calc
          Mᴴ * M + Nᴴ * B₀.toMatrix * (B₀.toMatrix * N)
              = Mᴴ * M + Nᴴ * (B₀.toMatrix * B₀.toMatrix) * N := by simp only [Matrix.mul_assoc]
          _ = Mᴴ * M + Nᴴ * N := by rw [toMatrix_mul_self_of_hermitian hB₀_herm, Matrix.mul_one]
          _ = 1 := hunitL
      let U : QubitUnitary n := ⟨U_mat, hU_unit⟩
      -- Express $U = M + D_0 M A_0$ where $D_0 = B_0 R_0$ (a Pauli!):
      set D₀ : PauliOp (Fin n) := B₀ * R₀
      have hU_eq_D : U_mat = M + D₀.toMatrix * M * A₀.toMatrix := by
        have hN_eq : N = R₀.toMatrix * M * A₀.toMatrix := by
          calc
            N = N * (A₀.toMatrix * A₀.toMatrix) := by
                  rw [toMatrix_mul_self_of_hermitian hA₀_herm, Matrix.mul_one]
            _ = (N * A₀.toMatrix) * A₀.toMatrix := by rw [← Matrix.mul_assoc]
            _ = R₀.toMatrix * M * A₀.toMatrix := by rw [hR₀M]
        simp only [U_mat, D₀, PauliOp.toMatrix_mul]
        rw [hN_eq]; simp only [Matrix.mul_assoc]
      have hD₀M_neg : S₀.toMatrix * (D₀.toMatrix * M * A₀.toMatrix) =
          -(D₀.toMatrix * M * A₀.toMatrix) := by
        have hN_eq : D₀.toMatrix * M * A₀.toMatrix = B₀.toMatrix * N := by
          have : U_mat - M = B₀.toMatrix * N := by simp [U_mat]
          have h2 : U_mat - M = D₀.toMatrix * M * A₀.toMatrix := by rw [hU_eq_D]; simp
          exact h2.symm.trans this
        rw [hN_eq]; exact hS₀B₀N
      -- Show $U \in \mathcal{C}_n$:
      have hU_cliff : U ∈ CliffordGroup n := by
        -- First check conjugation of $A_0$:
        have hUA0 : ∃ K : PauliOp (Fin n),
            U_mat * A₀.toMatrix * U_matᴴ = K.toMatrix := by
          have hD2 : D₀.toMatrix * D₀.toMatrix = (1 : QubitMatrix n) ∨
              D₀.toMatrix * D₀.toMatrix = -(1 : QubitMatrix n) := by
            have hph : (D₀ * D₀).xVec = 0 ∧ (D₀ * D₀).zVec = 0 := by
              have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
              constructor <;> ext i <;> simp [PauliOp.xVec_mul, PauliOp.zVec_mul, h2]
            have hdd : (D₀ * D₀).phase = 0 ∨ (D₀ * D₀).phase = 2 := by
              simp only [PauliOp.phase_mul]
              have : ∀ a b : ZMod 4, a + a + 2 * b = 0 ∨ a + a + 2 * b = 2 := by decide
              exact this D₀.phase ((∑ q, D₀.zVec q * D₀.xVec q).val : ZMod 4)
            have hmat : (D₀ * D₀).toMatrix =
                (Complex.I ^ (D₀ * D₀).phase.val) • (1 : QubitMatrix n) := by
              ext u v
              by_cases huv : u = v
              · subst huv; simp [PauliOp.toMatrix_apply, hph.1, hph.2]
              · simp [PauliOp.toMatrix_apply, hph.1, huv]
            rw [← PauliOp.toMatrix_mul, hmat]
            rcases hdd with h0 | h2
            · left; rw [h0]; simp
            · right; rw [h2, (by decide : (2 : ZMod 4).val = 2), Complex.I_sq]; simp
          have hleft : U_mat * A₀.toMatrix = M * A₀.toMatrix + D₀.toMatrix * M := by
            rw [hU_eq_D, Matrix.add_mul, Matrix.mul_assoc,
              toMatrix_mul_self_of_hermitian hA₀_herm, Matrix.mul_one]
          rcases hD2 with hDpos | hDneg
          · refine ⟨D₀, ?_⟩
            have hmul : U_mat * A₀.toMatrix = D₀.toMatrix * U_mat := by
              rw [hleft, hU_eq_D, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
                hDpos, Matrix.one_mul, add_comm]
            rw [hmul, Matrix.mul_assoc]
            change D₀.toMatrix * ((U : QubitMatrix n) * (U : QubitMatrix n)ᴴ) = _
            rw [unitary_mul_conjTranspose, Matrix.mul_one]
          · refine ⟨D₀ * S₀, ?_⟩
            have hmul : U_mat * A₀.toMatrix = (D₀ * S₀).toMatrix * U_mat := by
              rw [hleft, hU_eq_D, Matrix.mul_add, PauliOp.toMatrix_mul D₀ S₀, Matrix.mul_assoc,
                Matrix.mul_assoc, hS₀M, hD₀M_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
                ← Matrix.mul_assoc, hDneg, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul,
                neg_neg, add_comm]
            rw [hmul, Matrix.mul_assoc]
            change (D₀ * S₀).toMatrix * ((U : QubitMatrix n) * (U : QubitMatrix n)ᴴ) = _
            rw [unitary_mul_conjTranspose, Matrix.mul_one]
        -- Next check conjugation of any $P$ commuting with $P_0$:
        have hUcomm : ∀ P : PauliOp (Fin n), Commute P P₀ →
            ∃ K : PauliOp (Fin n), U_mat * P.toMatrix * U_matᴴ = K.toMatrix := by
          intro P hcomm
          let Ps : PauliOp (Fin (n + 1)) := pauliSnoc P 0
          have hcommQ : Commute Ps Q := by
            rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def,
              Fin.sum_univ_castSucc]
            simp only [PauliOp.symplecticVec_apply]
            have hlast : Ps.xVec (Fin.last n) * Q.zVec (Fin.last n) +
                Ps.zVec (Fin.last n) * Q.xVec (Fin.last n) = 0 := by
              simp [Ps, pauliSnoc, hQx]
            rw [hlast, add_zero]
            have h1 := (PauliOp.commute_iff_symplecticInner_eq_zero P P₀).mp hcomm
            simpa [Ps, pauliSnoc, P₀, pauliInit, Fin.init, PauliOp.symplecticInner_def,
              PauliOp.symplecticVec_apply] using h1
          obtain ⟨W, hWeq⟩ := isClifford_iff.mp (mem_cliffordGroup_iff.mp C.2) Ps
          have hWx : W.xVec (Fin.last n) = 0 := by
            have hcommWZ : Commute W (pauliZAt (Fin.last n)) := by
              have hCZ : (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix =
                  Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
                calc
                  (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix
                      = (C.1 : QubitMatrix (n + 1))ᴴ * ((pauliZAt (Fin.last n)).toMatrix *
                          (C.1 : QubitMatrix (n + 1))) * (C.1 : QubitMatrix (n + 1))ᴴ := by
                          simp only [Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.mul_one]
                  _ = (C.1 : QubitMatrix (n + 1))ᴴ * ((C.1 : QubitMatrix (n + 1)) * Q.toMatrix) *
                        (C.1 : QubitMatrix (n + 1))ᴴ := by rw [hCQ]
                  _ = Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
                        simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
              apply PauliOp.toMatrix_injective
              rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
              calc
                W.toMatrix * (pauliZAt (Fin.last n)).toMatrix
                    = (C.1 : QubitMatrix (n + 1)) * (Ps.toMatrix * Q.toMatrix) *
                        (C.1 : QubitMatrix (n + 1))ᴴ := by
                        rw [← hWeq, Matrix.mul_assoc, hCZ]; simp only [Matrix.mul_assoc]
                _ = (C.1 : QubitMatrix (n + 1)) * (Q.toMatrix * Ps.toMatrix) *
                      (C.1 : QubitMatrix (n + 1))ᴴ := by
                      rw [← PauliOp.toMatrix_mul, hcommQ.eq, PauliOp.toMatrix_mul]
                _ = (pauliZAt (Fin.last n)).toMatrix * W.toMatrix := by
                      rw [← Matrix.mul_assoc, hCQ, Matrix.mul_assoc, ← hWeq]
                      simp only [Matrix.mul_assoc]
            have hsi :=
              (PauliOp.commute_iff_symplecticInner_eq_zero W (pauliZAt (Fin.last n))).mp hcommWZ
            rw [PauliOp.symplecticInner_def, Finset.sum_eq_single (Fin.last n)] at hsi
            · simpa [pauliZAt_eq] using hsi
            · intro q _ hq; simp [pauliZAt_eq, Pi.single_eq_of_ne hq]
            · intro h; exact (h (Finset.mem_univ _)).elim
          set W₀ : PauliOp (Fin n) := pauliInit W
          have hMP : M * P.toMatrix = W₀.toMatrix * M := by
            have hWC : W.toMatrix * (C.1 : QubitMatrix (n + 1)) =
                (C.1 : QubitMatrix (n + 1)) * Ps.toMatrix := by
              rw [← hWeq]; simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
            have h := congrArg (fun X ↦ blockOf X 0 0) hWC
            rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_zero hWx 0 0,
              blockOf_pauli_xLast_zero hWx 0 1, blockOf_pauliSnoc, blockOf_pauliSnoc] at h
            simpa [M, W₀, h01, h10] using h.symm
          have hsign_mul : ∀ X Y : PauliOp (Fin n),
              X.toMatrix * Y.toMatrix = Y.toMatrix * X.toMatrix ∨
                X.toMatrix * Y.toMatrix = -(Y.toMatrix * X.toMatrix) := fun X Y ↦ by
            rcases commute_or_anticommute X Y with hc | ha
            · left; rw [← PauliOp.toMatrix_mul, hc.eq, PauliOp.toMatrix_mul]
            · right; exact toMatrix_mul_of_anticommute ha
          have hDWM : D₀.toMatrix * (W₀.toMatrix * M * A₀.toMatrix) =
              (D₀.toMatrix * W₀.toMatrix) * M * A₀.toMatrix := by
            simp only [Matrix.mul_assoc]
          rcases hsign_mul A₀ P with hAP | hAP <;> rcases hsign_mul D₀ W₀ with hDW | hDW
          · refine ⟨W₀, ?_⟩
            have hmul : U_mat * P.toMatrix = W₀.toMatrix * U_mat := by
              rw [hU_eq_D, Matrix.add_mul, hMP, Matrix.mul_assoc, Matrix.mul_assoc, hAP,
                ← Matrix.mul_assoc M, hMP, hDWM, hDW, Matrix.mul_assoc, Matrix.mul_assoc,
                ← Matrix.mul_add, Matrix.mul_assoc]
            rw [hmul, Matrix.mul_assoc]
            change W₀.toMatrix * ((U : QubitMatrix n) * (U : QubitMatrix n)ᴴ) = _
            rw [unitary_mul_conjTranspose, Matrix.mul_one]
          · refine ⟨W₀ * S₀, ?_⟩
            have hmul : U_mat * P.toMatrix = (W₀ * S₀).toMatrix * U_mat := by
              rw [PauliOp.toMatrix_mul W₀ S₀, Matrix.mul_assoc, hU_eq_D, Matrix.mul_add, hS₀M,
                hD₀M_neg, Matrix.mul_add, Matrix.mul_neg, Matrix.add_mul, hMP, Matrix.mul_assoc,
                Matrix.mul_assoc, hAP, ← Matrix.mul_assoc M, hMP, hDWM, hDW, Matrix.neg_mul,
                Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
            rw [hmul, Matrix.mul_assoc]
            change (W₀ * S₀).toMatrix * ((U : QubitMatrix n) * (U : QubitMatrix n)ᴴ) = _
            rw [unitary_mul_conjTranspose, Matrix.mul_one]
          · refine ⟨W₀ * S₀, ?_⟩
            have hmul : U_mat * P.toMatrix = (W₀ * S₀).toMatrix * U_mat := by
              rw [PauliOp.toMatrix_mul W₀ S₀, Matrix.mul_assoc, hU_eq_D, Matrix.mul_add, hS₀M,
                hD₀M_neg, Matrix.mul_add, Matrix.mul_neg, Matrix.add_mul, hMP, Matrix.mul_assoc,
                Matrix.mul_assoc, hAP, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc M, hMP,
                hDWM, hDW, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
            rw [hmul, Matrix.mul_assoc]
            change (W₀ * S₀).toMatrix * ((U : QubitMatrix n) * (U : QubitMatrix n)ᴴ) = _
            rw [unitary_mul_conjTranspose, Matrix.mul_one]
          · refine ⟨W₀, ?_⟩
            have hmul : U_mat * P.toMatrix = W₀.toMatrix * U_mat := by
              rw [hU_eq_D, Matrix.add_mul, hMP, Matrix.mul_assoc, Matrix.mul_assoc, hAP,
                Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc M, hMP, hDWM, hDW,
                Matrix.neg_mul, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc,
                ← Matrix.mul_add, Matrix.mul_assoc]
            rw [hmul, Matrix.mul_assoc]
            change W₀.toMatrix * ((U : QubitMatrix n) * (U : QubitMatrix n)ᴴ) = _
            rw [unitary_mul_conjTranspose, Matrix.mul_one]
        rw [mem_cliffordGroup_iff, isClifford_iff]
        intro P
        rcases commute_or_anticommute P P₀ with hc | ha
        · exact hUcomm P hc
        · have hc' : Commute (P * A₀) P₀ := by
            rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
            have h1 := (anticommute_iff_symplecticInner_eq_one P P₀).mp ha
            have h2 := (anticommute_iff_symplecticInner_eq_one A₀ P₀).mp (anticommute_symm hA₀_anti)
            rw [PauliOp.symplecticInner_def] at h1 h2
            simp only [PauliOp.symplecticVec_apply] at h1 h2 ⊢
            have hsum : (∑ i : Fin n, ((P * A₀).xVec i * P₀.zVec i + (P * A₀).zVec i * P₀.xVec i)) =
                (∑ i : Fin n, (P.xVec i * P₀.zVec i + P.zVec i * P₀.xVec i)) +
                (∑ i : Fin n, (A₀.xVec i * P₀.zVec i + A₀.zVec i * P₀.xVec i)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by
                simp only [PauliOp.xVec_mul, PauliOp.zVec_mul, Pi.add_apply]; ring
            rw [hsum, h1, h2]; decide
          obtain ⟨K₁, hK₁⟩ := hUcomm (P * A₀) hc'
          obtain ⟨K₂, hK₂⟩ := hUA0
          refine ⟨K₁ * K₂, ?_⟩
          rw [PauliOp.toMatrix_mul, ← hK₁, ← hK₂]
          have hPeq : P.toMatrix = (P * A₀).toMatrix * A₀.toMatrix := by
            rw [PauliOp.toMatrix_mul, Matrix.mul_assoc,
              toMatrix_mul_self_of_hermitian hA₀_herm, Matrix.mul_one]
          rw [hPeq]
          change U_mat * ((P * A₀).toMatrix * A₀.toMatrix) * U_matᴴ = _
          calc
            U_mat * ((P * A₀).toMatrix * A₀.toMatrix) * U_matᴴ
                = U_mat * (P * A₀).toMatrix * ((U : QubitMatrix n)ᴴ * (U : QubitMatrix n)) *
                    A₀.toMatrix * U_matᴴ := by
                    rw [unitary_conjTranspose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by
                    change U_mat * (P * A₀).toMatrix * (U_matᴴ * U_mat) * A₀.toMatrix * U_matᴴ = _
                    simp only [Matrix.mul_assoc]
      -- Now $M = \frac{1}{2} U + \frac{1}{2} (U P_0)$!
      have hM_decomp : M = ((1 / 2 : ℂ)) • U_mat + ((1 / 2 : ℂ)) • (U_mat * P₀.toMatrix) := by
        have hUP : U_mat * P₀.toMatrix = M - B₀.toMatrix * N := by
          simp only [U_mat, Matrix.add_mul, hMP₀, Matrix.mul_assoc, hNP₀, Matrix.mul_neg]
          abel
        rw [hUP]
        ext u v
        simp only [U_mat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      let d : CliffordDecomp n M :=
        ⟨2, ![((1 / 2 : ℂ)), ((1 / 2 : ℂ))],
          ![⟨U, hU_cliff⟩, ⟨U * pauliUnitary P₀,
            (CliffordGroup n).mul_mem hU_cliff (pauliUnitary_mem_cliffordGroup P₀)⟩], by
          rw [Fin.sum_univ_two]; simpa [U] using hM_decomp⟩
      calc cliffordExtent n M ≤ d.l1Norm := cliffordExtent_le d
        _ = 1 := by
              simp only [CliffordDecomp.l1Norm_eq, d, Fin.sum_univ_two, Matrix.cons_val_zero,
                Matrix.cons_val_one, one_div, norm_inv, Complex.norm_ofNat]
              norm_num
    · -- **Cases 1 & 2**: $P_0$ is scalar ($\pm I$), so $Q = \pm Z_{\text{last}}$!
      have hP₀_sc : P₀.xVec = 0 ∧ P₀.zVec = 0 := by
        rw [isNonScalarPauli_iff] at hP₀_ns; push Not at hP₀_ns; exact hP₀_ns
      have hP₀_pm : P₀.toMatrix = 1 ∨ P₀.toMatrix = -1 := by
        have hph : (P₀ * P₀).phase = 0 :=
          congrArg PauliOp.phase ((isHermitianPauli_iff P₀).mp hP₀_herm)
        simp only [PauliOp.phase_mul, hP₀_sc.1, hP₀_sc.2] at hph
        have hcases : P₀.phase = 0 ∨ P₀.phase = 2 := by
          have : ∀ a : ZMod 4, a + a = 0 → a = 0 ∨ a = 2 := by decide
          exact this P₀.phase (by simpa using hph)
        have hdiag : P₀.toMatrix = (Complex.I ^ P₀.phase.val) • (1 : QubitMatrix n) := by
          ext u v
          by_cases huv : u = v
          · subst huv; simp [PauliOp.toMatrix_apply, hP₀_sc.1, hP₀_sc.2]
          · simp [PauliOp.toMatrix_apply, hP₀_sc.1, huv]
        rw [hdiag]
        rcases hcases with h0 | h2
        · left; rw [h0]; simp
        · right; rw [h2, (by decide : (2 : ZMod 4).val = 2), Complex.I_sq]; simp
      rcases hP₀_pm with h1 | hm1
      · -- **Case 2** ($P_0 = I$): $N = 0$, $M$ is unitary and Clifford!
        have hN0 : N = 0 := by
          rw [h1, Matrix.mul_one] at hNP₀
          ext u v
          have huv := congrFun (congrFun hNP₀ u) v
          simp only [Matrix.neg_apply, Matrix.zero_apply] at huv ⊢
          linear_combination (1 / 2 : ℂ) * huv
        have hM_unit : M ∈ QubitUnitary n := by
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
          simpa [hN0] using hunitL
        let U : QubitUnitary n := ⟨M, hM_unit⟩
        have hU_cliff : U ∈ CliffordGroup n := by
          rw [mem_cliffordGroup_iff, isClifford_iff]
          intro P
          let Ps : PauliOp (Fin (n + 1)) := pauliSnoc P 0
          have hcommQ : Commute Ps Q := by
            rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def,
              Fin.sum_univ_castSucc]
            have h0 : ∀ i : Fin n, Q.xVec i.castSucc = 0 ∧ Q.zVec i.castSucc = 0 := fun i ↦
              ⟨congrFun hP₀_sc.1 i, congrFun hP₀_sc.2 i⟩
            simp [Ps, pauliSnoc, hQx, fun i ↦ (h0 i).1, fun i ↦ (h0 i).2]
          obtain ⟨W, hWeq⟩ := isClifford_iff.mp (mem_cliffordGroup_iff.mp C.2) Ps
          have hWx : W.xVec (Fin.last n) = 0 := by
            have hcommWZ : Commute W (pauliZAt (Fin.last n)) := by
              have hCZ : (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix =
                  Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
                calc
                  (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix
                      = (C.1 : QubitMatrix (n + 1))ᴴ * ((pauliZAt (Fin.last n)).toMatrix *
                          (C.1 : QubitMatrix (n + 1))) * (C.1 : QubitMatrix (n + 1))ᴴ := by
                          simp only [Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.mul_one]
                  _ = (C.1 : QubitMatrix (n + 1))ᴴ * ((C.1 : QubitMatrix (n + 1)) * Q.toMatrix) *
                        (C.1 : QubitMatrix (n + 1))ᴴ := by rw [hCQ]
                  _ = Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
                        simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
              apply PauliOp.toMatrix_injective
              rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
              calc
                W.toMatrix * (pauliZAt (Fin.last n)).toMatrix
                    = (C.1 : QubitMatrix (n + 1)) * (Ps.toMatrix * Q.toMatrix) *
                        (C.1 : QubitMatrix (n + 1))ᴴ := by
                        rw [← hWeq, Matrix.mul_assoc, hCZ]; simp only [Matrix.mul_assoc]
                _ = (C.1 : QubitMatrix (n + 1)) * (Q.toMatrix * Ps.toMatrix) *
                      (C.1 : QubitMatrix (n + 1))ᴴ := by
                      rw [← PauliOp.toMatrix_mul, hcommQ.eq, PauliOp.toMatrix_mul]
                _ = (pauliZAt (Fin.last n)).toMatrix * W.toMatrix := by
                      rw [← Matrix.mul_assoc, hCQ, Matrix.mul_assoc, ← hWeq]
                      simp only [Matrix.mul_assoc]
            have hsi :=
              (PauliOp.commute_iff_symplecticInner_eq_zero W (pauliZAt (Fin.last n))).mp hcommWZ
            rw [PauliOp.symplecticInner_def, Finset.sum_eq_single (Fin.last n)] at hsi
            · simpa [pauliZAt_eq] using hsi
            · intro q _ hq; simp [pauliZAt_eq, Pi.single_eq_of_ne hq]
            · intro h; exact (h (Finset.mem_univ _)).elim
          refine ⟨pauliInit W, ?_⟩
          have hWC : W.toMatrix * (C.1 : QubitMatrix (n + 1)) =
              (C.1 : QubitMatrix (n + 1)) * Ps.toMatrix := by
            rw [← hWeq]; simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
          have h := congrArg (fun X ↦ blockOf X 0 0) hWC
          rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_zero hWx 0 0,
            blockOf_pauli_xLast_zero hWx 0 1, blockOf_pauliSnoc, blockOf_pauliSnoc] at h
          have hMP : M * P.toMatrix = (pauliInit W).toMatrix * M := by
            simpa [M, h01, h10] using h.symm
          change M * P.toMatrix * Mᴴ = _
          rw [hMP, Matrix.mul_assoc]
          change (pauliInit W).toMatrix * ((U : QubitMatrix n) * (U : QubitMatrix n)ᴴ) = _
          rw [unitary_mul_conjTranspose, Matrix.mul_one]
        have heq := cliffordExtent_clifford_eq_one ⟨U, hU_cliff⟩
        exact le_of_eq heq
      · -- **Case 1** ($P_0 = -I$): $M = 0$!
        have hM0 : M = 0 := by
          rw [hm1, Matrix.mul_neg, Matrix.mul_one] at hMP₀
          ext u v
          have huv := congrFun (congrFun hMP₀ u) v
          simp only [Matrix.neg_apply, Matrix.zero_apply] at huv ⊢
          linear_combination -(1 / 2 : ℂ) * huv
        rw [hM0, cliffordExtent_zero]; norm_num
  · -- **Case 3**: $\{Q, Z_{\text{last}}\} = 0$, i.e. $Q_x(\text{last}) = 1$!
    have hQx1 : Q.xVec (Fin.last n) = 1 :=
      (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hQx
    set Q₀ : PauliOp (Fin n) := pauliInit Q
    have hMQ : M' * Q₀.toMatrix = M := by
      have h0 := congrArg (fun X ↦ blockOf X 0 0) hCQ
      rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_one hQx1 0 0,
        blockOf_pauli_xLast_one hQx1 1 0, blockOf_pauliZLast 0 0, blockOf_pauliZLast 0 1] at h0
      simpa [M, M', Q₀, h10] using h0
    have hMM' : M * Mᴴ = M' * M'ᴴ := by
      rw [← hMQ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₀.toMatrix]
      have hQ0u : Q₀.toMatrix * Q₀.toMatrixᴴ = 1 := by
        have h := unitary_mul_conjTranspose (pauliUnitary Q₀)
        simp only [coe_pauliUnitary] at h
        exact h
      rw [hQ0u, Matrix.one_mul]
    set U_mat : QubitMatrix n := (Real.sqrt 2 : ℂ) • M
    have hU_unit : U_mat ∈ QubitUnitary n := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hstar : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
      simp only [U_mat, Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [hsq2]
      have h2M : (2 : ℂ) • (M * Mᴴ) = 1 := by
        rw [two_smul, ← hunitR, hMM']
      exact h2M
    let U : QubitUnitary n := ⟨U_mat, hU_unit⟩
    have hU_cliff : U ∈ CliffordGroup n := by
      rw [mem_cliffordGroup_iff, isClifford_iff]
      intro P
      -- Choose $z_{\text{last}} \in \{0, 1\}$ so that `pauliSnoc P zLast` commutes with $Q$:
      let zLast : ZMod 2 := PauliOp.symplecticInner P.symplecticVec Q₀.symplecticVec
      let Ps : PauliOp (Fin (n + 1)) := pauliSnoc P zLast
      have hcommQ : Commute Ps Q := by
        rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def,
          Fin.sum_univ_castSucc]
        simp only [PauliOp.symplecticVec_apply]
        have hlast : Ps.xVec (Fin.last n) * Q.zVec (Fin.last n) +
            Ps.zVec (Fin.last n) * Q.xVec (Fin.last n) = zLast := by
          simp [Ps, pauliSnoc, hQx1]
        have hhead : (∑ i : Fin n, (Ps.xVec i.castSucc * Q.zVec i.castSucc +
            Ps.zVec i.castSucc * Q.xVec i.castSucc)) = zLast := by
          simp only [Ps, pauliSnoc, Fin.snoc_castSucc]
          rw [show zLast = PauliOp.symplecticInner P.symplecticVec Q₀.symplecticVec from rfl,
            PauliOp.symplecticInner_def]
          simp only [PauliOp.symplecticVec_apply]
          rfl
        rw [hhead, hlast]
        exact (by decide : ∀ t : ZMod 2, t + t = 0) zLast
      obtain ⟨W, hWeq⟩ := isClifford_iff.mp (mem_cliffordGroup_iff.mp C.2) Ps
      have hWx : W.xVec (Fin.last n) = 0 := by
        have hcommWZ : Commute W (pauliZAt (Fin.last n)) := by
          have hCZ : (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix =
              Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
            calc
              (C.1 : QubitMatrix (n + 1))ᴴ * (pauliZAt (Fin.last n)).toMatrix
                  = (C.1 : QubitMatrix (n + 1))ᴴ * ((pauliZAt (Fin.last n)).toMatrix *
                      (C.1 : QubitMatrix (n + 1))) * (C.1 : QubitMatrix (n + 1))ᴴ := by
                      simp only [Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.mul_one]
              _ = (C.1 : QubitMatrix (n + 1))ᴴ * ((C.1 : QubitMatrix (n + 1)) * Q.toMatrix) *
                    (C.1 : QubitMatrix (n + 1))ᴴ := by rw [hCQ]
              _ = Q.toMatrix * (C.1 : QubitMatrix (n + 1))ᴴ := by
                    simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
          apply PauliOp.toMatrix_injective
          rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
          calc
            W.toMatrix * (pauliZAt (Fin.last n)).toMatrix
                = (C.1 : QubitMatrix (n + 1)) * (Ps.toMatrix * Q.toMatrix) *
                    (C.1 : QubitMatrix (n + 1))ᴴ := by
                    rw [← hWeq, Matrix.mul_assoc, hCZ]; simp only [Matrix.mul_assoc]
            _ = (C.1 : QubitMatrix (n + 1)) * (Q.toMatrix * Ps.toMatrix) *
                  (C.1 : QubitMatrix (n + 1))ᴴ := by
                  rw [← PauliOp.toMatrix_mul, hcommQ.eq, PauliOp.toMatrix_mul]
            _ = (pauliZAt (Fin.last n)).toMatrix * W.toMatrix := by
                  rw [← Matrix.mul_assoc, hCQ, Matrix.mul_assoc, ← hWeq]
                  simp only [Matrix.mul_assoc]
        have hsi :=
          (PauliOp.commute_iff_symplecticInner_eq_zero W (pauliZAt (Fin.last n))).mp hcommWZ
        rw [PauliOp.symplecticInner_def, Finset.sum_eq_single (Fin.last n)] at hsi
        · simpa [pauliZAt_eq] using hsi
        · intro q _ hq; simp [pauliZAt_eq, Pi.single_eq_of_ne hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      refine ⟨pauliInit W, ?_⟩
      have hWC : W.toMatrix * (C.1 : QubitMatrix (n + 1)) =
          (C.1 : QubitMatrix (n + 1)) * Ps.toMatrix := by
        rw [← hWeq]; simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
      have h := congrArg (fun X ↦ blockOf X 0 0) hWC
      rw [blockOf_mul, blockOf_mul, blockOf_pauli_xLast_zero hWx 0 0,
        blockOf_pauli_xLast_zero hWx 0 1, blockOf_pauliSnoc, blockOf_pauliSnoc] at h
      have hMP : M * P.toMatrix = (pauliInit W).toMatrix * M := by
        simpa [M, h01, h10] using h.symm
      change U_mat * P.toMatrix * U_matᴴ = _
      have hUP : U_mat * P.toMatrix = (pauliInit W).toMatrix * U_mat := by
        simp only [U_mat, Matrix.smul_mul, Matrix.mul_smul, hMP]
      rw [hUP, Matrix.mul_assoc]
      change (pauliInit W).toMatrix * ((U : QubitMatrix n) * (U : QubitMatrix n)ᴴ) = _
      rw [unitary_mul_conjTranspose, Matrix.mul_one]
    have hM_eq_U : M = ((Real.sqrt 2 : ℂ)⁻¹) • U_mat := by
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      simp only [U_mat, smul_smul, inv_mul_cancel₀ hne, one_smul]
    let d : CliffordDecomp n M :=
      ⟨1, fun _ ↦ (Real.sqrt 2 : ℂ)⁻¹, fun _ ↦ ⟨U, hU_cliff⟩, by
        simp [hM_eq_U, U]⟩
    calc cliffordExtent n M ≤ d.l1Norm := cliffordExtent_le d
      _ = (Real.sqrt 2)⁻¹ := by
            simp [CliffordDecomp.l1Norm_eq, d, Real.sqrt_nonneg]
      _ ≤ 1 := by
            rw [inv_le_one_iff₀]; right
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-- Identity-tensor invariance (`main.tex:493, 516`):
$\Omega(A \otimes I^{\otimes k}) = \Omega(A)$ for every $n, k \in \mathbb{N}$ and $A$. -/
theorem cliffordExtent_kron_one_right {n : ℕ} (A : QubitMatrix n) (k : ℕ) :
    cliffordExtent (n + k) (qubitKron A (1 : QubitMatrix k)) = cliffordExtent n A := by
  have hstep : ∀ {m : ℕ} (B : QubitMatrix m),
      cliffordExtent (m + 1) (qubitKron B (1 : QubitMatrix 1)) = cliffordExtent m B := by
    intro m B
    refine le_antisymm ?_ ?_
    · calc
        cliffordExtent (m + 1) (qubitKron B (1 : QubitMatrix 1))
            ≤ cliffordExtent m B * cliffordExtent 1 (1 : QubitMatrix 1) :=
              cliffordExtent_kron_le B (1 : QubitMatrix 1)
        _ = cliffordExtent m B := by
              have h1 := cliffordExtent_clifford_eq_one (1 : CliffordGroup 1)
              simp only [OneMemClass.coe_one] at h1
              rw [h1, mul_one]
    · conv_rhs => rw [cliffordExtent_eq]
      refine le_csInf (cliffordExtent_nonempty _) ?_
      rintro r ⟨d, rfl⟩
      have hproj : B =
        ∑ j : Fin d.terms, d.coeff j • projZeroBlock ((d.gate j).1 : QubitMatrix (m + 1)) := by
        have h := congrArg projZeroBlock d.eq_sum
        rw [projZeroBlock_qubitKron_one, projZeroBlock_sum] at h
        exact h.trans (Finset.sum_congr rfl fun j _ ↦ projZeroBlock_smul _ _)
      have hsum_le : ∀ (s : Finset (Fin d.terms)),
          cliffordExtent m (∑ j ∈ s, d.coeff j • projZeroBlock ((d.gate j).1 : QubitMatrix (m +
            1))) ≤
            ∑ j ∈ s, ‖d.coeff j‖ := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp [cliffordExtent_zero]
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          calc
            cliffordExtent m _ ≤
              cliffordExtent m (d.coeff a • projZeroBlock ((d.gate a).1 : QubitMatrix (m + 1))) +
                cliffordExtent m (∑ j ∈ t,
                  d.coeff j • projZeroBlock ((d.gate j).1 : QubitMatrix (m + 1))) :=
              cliffordExtent_add_le _ _
            _ ≤ ‖d.coeff a‖ * 1 + ∑ j ∈ t, ‖d.coeff j‖ := by
                  rw [cliffordExtent_smul]
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left (clifford_proj_extent_le_one (d.gate a))
                      (norm_nonneg _))
                    ih
            _ = ‖d.coeff a‖ + ∑ j ∈ t, ‖d.coeff j‖ := by rw [mul_one]
      calc
        cliffordExtent m B
            = cliffordExtent m (∑ j : Fin d.terms,
                d.coeff j • projZeroBlock ((d.gate j).1 : QubitMatrix (m + 1))) :=
              congrArg (cliffordExtent m) hproj
        _ ≤ ∑ j : Fin d.terms, ‖d.coeff j‖ := hsum_le Finset.univ
        _ = d.l1Norm := (CliffordDecomp.l1Norm_eq d).symm
  induction k with
  | zero =>
    have heq : qubitKron A (1 : QubitMatrix 0) = A := by
      ext u v
      rw [qubitKron_apply]
      have h1 : (splitBits n 0 u).1 = u := funext fun i ↦ by rw [splitBits_fst]; rfl
      have h2 : (splitBits n 0 v).1 = v := funext fun i ↦ by rw [splitBits_fst]; rfl
      have h3 : (splitBits n 0 u).2 = (splitBits n 0 v).2 := funext fun j ↦ Fin.elim0 j
      rw [h1, h2, h3, Matrix.one_apply_eq, mul_one]
    exact congrArg (cliffordExtent n) heq
  | succ k ih =>
    have hassoc : qubitKron A (1 : QubitMatrix (k + 1)) =
        qubitKron (qubitKron A (1 : QubitMatrix k)) (1 : QubitMatrix 1) := by
      ext u v
      simp only [qubitKron_apply, splitBits_fst, splitBits_snd, Matrix.one_apply]
      have hu1 : (fun i : Fin n ↦ u (Fin.castAdd (k + 1) i)) =
          (fun i : Fin n ↦ u (Fin.castAdd 1 (Fin.castAdd k i))) := rfl
      have hv1 : (fun i : Fin n ↦ v (Fin.castAdd (k + 1) i)) =
          (fun i : Fin n ↦ v (Fin.castAdd 1 (Fin.castAdd k i))) := rfl
      rw [hu1, hv1]
      have hiff : (fun j : Fin (k + 1) ↦ u (Fin.natAdd n j)) =
            (fun j : Fin (k + 1) ↦ v (Fin.natAdd n j)) ↔
          (fun j : Fin k ↦ u (Fin.castAdd 1 (Fin.natAdd n j))) =
            (fun j : Fin k ↦ v (Fin.castAdd 1 (Fin.natAdd n j))) ∧
          (fun j : Fin 1 ↦ u (Fin.natAdd (n + k) j)) =
            (fun j : Fin 1 ↦ v (Fin.natAdd (n + k) j)) := by
        constructor
        · intro h
          constructor <;> funext j
          · have hj := congrFun h j.castSucc
            simpa [Fin.natAdd, Fin.castAdd, Fin.castSucc] using hj
          · fin_cases j
            have hj := congrFun h (Fin.last k)
            simpa [Fin.natAdd, Fin.last] using hj
        · rintro ⟨h1, h2⟩
          funext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · have hlast := congrFun h2 0
            simpa [Fin.natAdd, Fin.last] using hlast
          · have hi := congrFun h1 i
            simpa [Fin.natAdd, Fin.castAdd, Fin.castSucc] using hi
      by_cases hall : (fun j : Fin (k + 1) ↦ u (Fin.natAdd n j)) =
          (fun j : Fin (k + 1) ↦ v (Fin.natAdd n j))
      · obtain ⟨h1, h2⟩ := hiff.mp hall
        simp [hall, h1, h2]
      · simp only [hall, ↓reduceIte, mul_zero]
        by_cases h1 : (fun j : Fin k ↦ u (Fin.castAdd 1 (Fin.natAdd n j))) =
            (fun j : Fin k ↦ v (Fin.castAdd 1 (Fin.natAdd n j)))
        · have h2 : (fun j : Fin 1 ↦ u (Fin.natAdd (n + k) j)) ≠
              (fun j : Fin 1 ↦ v (Fin.natAdd (n + k) j)) := fun h2 ↦ hall (hiff.mpr ⟨h1, h2⟩)
          simp [h1, h2]
        · simp [h1]
    exact (congrArg (cliffordExtent (n + (k + 1))) hassoc).trans
      ((hstep (qubitKron A (1 : QubitMatrix k))).trans ih)


end Papers.arxiv_1902_02359
