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

public import Papers.arxiv_1902_02359.Gates

/-!
# C-Type Stabilizer Tableau Updates and Pauli Conjugation (`arXiv:1902.02359`)

This module implements the $O(n)$ C-type stabilizer tableau right-multiplication updates and
$O(n^2)$ Pauli conjugation $(U_C U_H)^\dagger P (U_C U_H)$ supporting Proposition 1
(`\label{exponential Pauli updates}`, `main.tex:239-251`) and CH-form amplitude evaluation.

## Main definitions

* `CTypeTableau.rightMulS`, `CTypeTableau.rightMulCZ`, `CTypeTableau.rightMulCNOT` — $O(n)$
  right-multiplication updates of a C-type tableau by $S_q$, $CZ_{q,r}$, $CNOT_{q \to r}$.
* `conjPauliByC`, `conjPauliByH`, `conjPauliByCH` — $O(n^2)$ Pauli conjugation
  $(U_C U_H)^\dagger P (U_C U_H)$ using the stabilizer tableau and $HXH = Z$.

## Main results

* `conjPauliByS_correct`, `conjPauliByCZ_correct`, `conjPauliByCNOT_correct` — exactness of
  elementary Clifford gate conjugation rules.
* `conjPauliByC_correct`, `conjPauliByH_correct`, `conjPauliByCH_correct` — exactness of
  tableau-based Pauli conjugation for CH-forms.
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

private lemma zmod2_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod4_cases' (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases' a with rfl | rfl <;> rcases zmod2_cases' b with rfl | rfl <;>
    simp [hv1, (by decide : (1 : ZMod 2) + 1 = 0)]

private lemma prod_neg_one_pow_zmod2 {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    (∏ i : ι, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i : ι, f i).val := by
  classical
  suffices ∀ (s : Finset ι), (∏ i ∈ s, (-1 : ℂ) ^ (f i).val) =
      (-1 : ℂ) ^ (∑ i ∈ s, f i).val from this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add, ih]

private lemma I_pow_zmod4_add (α β : ZMod 4) :
    (Complex.I : ℂ) ^ (α + β).val = Complex.I ^ α.val * Complex.I ^ β.val := by
  have h4 : ∀ k : ℕ, (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [← pow_add, h4 (α + β).val, h4 (α.val + β.val)]
  congr 1; revert α β; decide

private lemma I_pow_two_mul_zmod2 (a : ZMod 2) :
    (Complex.I : ℂ) ^ (2 * (a.val : ZMod 4)).val = (-1 : ℂ) ^ a.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := by decide
  rcases zmod2_cases' a with rfl | rfl
  · simp
  · simp [hv1, hv2, Complex.I_sq]

private lemma I_pow_three_mul_zmod2 (a : ZMod 2) :
    (Complex.I : ℂ) ^ (3 * (a.val : ZMod 4)).val = if a = 0 then 1 else -Complex.I := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := by decide
  rcases zmod2_cases' a with rfl | rfl
  · simp
  · simp [hv1, hv3, pow_three]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-! ### 1. Basis Actions of Paulis and Elementary Gates -/

/-- Action of a multi-qubit Pauli operator on a computational basis state $\ket{s}$. -/
theorem applyMatrix_pauli_compBasis {n : ℕ} (P : PauliOp (Fin n)) (s : Fin n → ZMod 2) :
    applyMatrix P.toMatrix (compBasis s) =
      (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ q, P.zVec q * s q).val) •
        compBasis (s + P.xVec) := by
  ext u
  rw [applyMatrix_compBasis_ofLp, PauliOp.toMatrix_apply, PiLp.smul_apply, compBasis_ofLp,
    smul_eq_mul, prod_neg_one_pow_zmod2]
  by_cases hu : u = s + P.xVec
  · simp [hu]
  · simp [hu]

/-- Action of $S_q$ on a computational basis state $\ket{s}$. -/
theorem applyUnitary_phaseGate_compBasis {n : ℕ} (q : Fin n) (s : Fin n → ZMod 2) :
    applyUnitary (phaseGate q) (compBasis s) =
      (if s q = 0 then 1 else Complex.I) • compBasis s := by
  ext u
  rw [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp, phaseGate_apply, PiLp.smul_apply,
    compBasis_ofLp, smul_eq_mul]
  by_cases hu : u = s
  · subst hu; simp
  · simp [hu]

/-- Action of $CZ_{q,r}$ on a computational basis state $\ket{s}$. -/
theorem applyUnitary_czGate_compBasis {n : ℕ} {q r : Fin n} (hqr : q ≠ r)
    (s : Fin n → ZMod 2) :
    applyUnitary (czGate hqr) (compBasis s) =
      ((-1 : ℂ) ^ (s q * s r).val) • compBasis s := by
  ext u
  rw [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp, czGate_apply, PiLp.smul_apply,
    compBasis_ofLp, smul_eq_mul]
  by_cases hu : u = s
  · subst hu; simp
  · simp [hu]

/-- Action of $CNOT_{q \to r}$ on a computational basis state $\ket{s}$. -/
theorem applyUnitary_cnotGate_compBasis {n : ℕ} {q r : Fin n} (hqr : q ≠ r)
    (s : Fin n → ZMod 2) :
    applyUnitary (cnotGate hqr) (compBasis s) =
      compBasis (Function.update s r (s r + s q)) := by
  ext u
  rw [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp, cnotGate_apply, compBasis_ofLp]

/-- Action of $H_q$ on a computational basis state $\ket{s}$. -/
theorem applyUnitary_hadamardGate_compBasis {n : ℕ} (q : Fin n) (s : Fin n → ZMod 2) :
    applyUnitary (hadamardGate q) (compBasis s) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (compBasis (Function.update s q 0) +
        ((-1 : ℂ) ^ (s q).val) • compBasis (Function.update s q 1)) := by
  ext u
  rw [applyUnitary_eq_applyMatrix, applyMatrix_compBasis_ofLp, hadamardGate_apply]
  simp only [PiLp.smul_apply, PiLp.add_apply, compBasis_ofLp, smul_eq_mul]
  by_cases hoff : ∀ r, r ≠ q → u r = s r
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hoff).elim)]
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_cases' (u q) with huq | huq
    · have hu0 : u = Function.update s q 0 := funext fun r ↦ by
        by_cases hr : r = q
        · subst hr; simp [huq]
        · simp [Function.update_of_ne hr, hoff r hr]
      have h01 : Function.update s q 0 ≠ Function.update s q 1 := fun h ↦ by
        have := congrFun h q; simp at this
      rw [hu0]; simp [h01]
    · have hu1 : u = Function.update s q 1 := funext fun r ↦ by
        by_cases hr : r = q
        · subst hr; simp [huq]
        · simp [Function.update_of_ne hr, hoff r hr]
      have h10 : Function.update s q 1 ≠ Function.update s q 0 := fun h ↦ by
        have := congrFun h q; simp at this
      rw [hu1]; simp [h10]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hoff h).elim)]
    have hne0 : u ≠ Function.update s q 0 := fun h ↦ hoff fun r hr ↦ by
      have := congrFun h r; simpa [Function.update_of_ne hr] using this
    have hne1 : u ≠ Function.update s q 1 := fun h ↦ hoff fun r hr ↦ by
      have := congrFun h r; simpa [Function.update_of_ne hr] using this
    simp [hne0, hne1]

/-- Elementary unitary conjugation criterion via computational basis action. -/
private lemma conj_pauli_eq_of_compBasis {n : ℕ} (V : QubitUnitary n) (P Q : PauliOp (Fin n))
    (h : ∀ s : Fin n → ZMod 2,
      applyMatrix P.toMatrix (applyUnitary V (compBasis s)) =
        applyUnitary V (applyMatrix Q.toMatrix (compBasis s))) :
    (V : QubitMatrix n)ᴴ * P.toMatrix * (V : QubitMatrix n) = Q.toMatrix := by
  have hPV : P.toMatrix * (V : QubitMatrix n) = (V : QubitMatrix n) * Q.toMatrix := by
    apply matrix_eq_of_applyMatrix_compBasis
    intro s
    simpa only [applyMatrix_mul, ← applyUnitary_eq_applyMatrix] using h s
  calc
    (V : QubitMatrix n)ᴴ * P.toMatrix * (V : QubitMatrix n)
        = (V : QubitMatrix n)ᴴ * (P.toMatrix * (V : QubitMatrix n)) := by rw [Matrix.mul_assoc]
    _ = (V : QubitMatrix n)ᴴ * ((V : QubitMatrix n) * Q.toMatrix) := by rw [hPV]
    _ = ((V : QubitMatrix n)ᴴ * (V : QubitMatrix n)) * Q.toMatrix := by rw [← Matrix.mul_assoc]
    _ = Q.toMatrix := by rw [unitary_conjTranspose_mul, Matrix.one_mul]

/-! ### 2. $O(n)$ Right-Multiplication Updates on C-Type Stabilizer Tableaux -/

/-- Exact conjugation of a Pauli operator by $S_q^\dagger (\cdot) S_q$. -/
def conjPauliByS {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) : PauliOp (Fin n) where
  phase := P.phase + 3 * ((P.xVec q).val : ZMod 4)
  xVec := P.xVec
  zVec := Function.update P.zVec q (P.zVec q + P.xVec q)

@[simp] theorem conjPauliByS_phase {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByS q P).phase = P.phase + 3 * ((P.xVec q).val : ZMod 4) := by
  rfl

@[simp] theorem conjPauliByS_xVec {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByS q P).xVec = P.xVec := by
  rfl

@[simp] theorem conjPauliByS_zVec {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByS q P).zVec = Function.update P.zVec q (P.zVec q + P.xVec q) := by
  rfl

theorem conjPauliByS_correct {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (phaseGate q : QubitMatrix n)ᴴ * P.toMatrix * (phaseGate q : QubitMatrix n) =
      (conjPauliByS q P).toMatrix := by
  apply conj_pauli_eq_of_compBasis
  intro s
  rw [applyUnitary_phaseGate_compBasis, applyMatrix_vec_smul, applyMatrix_pauli_compBasis,
    applyMatrix_pauli_compBasis, applyUnitary_smul, applyUnitary_phaseGate_compBasis,
    smul_smul, smul_smul]
  congr 1
  simp only [conjPauliByS, Pi.add_apply, I_pow_zmod4_add, I_pow_three_mul_zmod2]
  have hsum : (∑ i : Fin n, Function.update P.zVec q (P.zVec q + P.xVec q) i * s i) =
      (∑ i : Fin n, P.zVec i * s i) + P.xVec q * s q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    have hrest : (∑ i ∈ Finset.univ.erase q,
        Function.update P.zVec q (P.zVec q + P.xVec q) i * s i) =
        ∑ i ∈ Finset.univ.erase q, P.zVec i * s i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest, Function.update_self]; ring
  rw [hsum, neg_one_pow_zmod2_add]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases' (P.xVec q) with hx | hx <;> rcases zmod2_cases' (s q) with hs | hs
  · simp [hx, hs]
  · simp [hx, hs]; ring
  · simp [hx, hs, (by decide : (1 : ZMod 2) ≠ 0)]
    ring_nf; simp [Complex.I_sq]
  · simp [hx, hs, (by decide : (1 : ZMod 2) ≠ 0), (by decide : (1 : ZMod 2) + 1 = 0), hval1]
    ring

/-- Right-multiply a C-type stabilizer tableau by $S_q$ in $O(n)$ bit operations. -/
def CTypeTableau.rightMulS {n : ℕ} (T : CTypeTableau n) (q : Fin n) : CTypeTableau n where
  fMat := T.fMat
  gMat := T.gMat
  mMat p := Function.update (T.mMat p) q (T.mMat p q + T.fMat p q)
  gamma p := T.gamma p + 3 * ((T.fMat p q).val : ZMod 4)
  uC := T.uC * phaseGate q
  isCType := isCTypeClifford_mul T.isCType (isCTypeClifford_phaseGate q)
  conjZ p := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      (phaseGate q : QubitMatrix n)ᴴ * (T.uC : QubitMatrix n)ᴴ * (pauliZAt p).toMatrix *
          ((T.uC : QubitMatrix n) * (phaseGate q : QubitMatrix n))
          = (phaseGate q : QubitMatrix n)ᴴ *
              ((T.uC : QubitMatrix n)ᴴ * (pauliZAt p).toMatrix * (T.uC : QubitMatrix n)) *
              (phaseGate q : QubitMatrix n) := by simp only [Matrix.mul_assoc]
      _ = (phaseGate q : QubitMatrix n)ᴴ * (PauliOp.pauliZ (T.gMat p)).toMatrix *
            (phaseGate q : QubitMatrix n) := by rw [T.conjZ p]
      _ = (conjPauliByS q (PauliOp.pauliZ (T.gMat p))).toMatrix := conjPauliByS_correct q _
      _ = (PauliOp.pauliZ (T.gMat p)).toMatrix := by
          congr 1; ext i <;> simp [conjPauliByS]
  conjX p := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      (phaseGate q : QubitMatrix n)ᴴ * (T.uC : QubitMatrix n)ᴴ * (pauliXAt p).toMatrix *
          ((T.uC : QubitMatrix n) * (phaseGate q : QubitMatrix n))
          = (phaseGate q : QubitMatrix n)ᴴ *
              ((T.uC : QubitMatrix n)ᴴ * (pauliXAt p).toMatrix * (T.uC : QubitMatrix n)) *
              (phaseGate q : QubitMatrix n) := by simp only [Matrix.mul_assoc]
      _ = (phaseGate q : QubitMatrix n)ᴴ * (PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p)).toMatrix *
            (phaseGate q : QubitMatrix n) := by rw [T.conjX p]
      _ = (conjPauliByS q (PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p))).toMatrix :=
            conjPauliByS_correct q _
      _ = (PauliOp.mk (T.gamma p + 3 * ((T.fMat p q).val : ZMod 4)) (T.fMat p)
            (Function.update (T.mMat p) q (T.mMat p q + T.fMat p q))).toMatrix := rfl

@[simp] theorem CTypeTableau.uC_rightMulS {n : ℕ} (T : CTypeTableau n) (q : Fin n) :
    (T.rightMulS q).uC = T.uC * phaseGate q := by
  rfl

/-- Exact conjugation of a Pauli operator by $CZ_{q,r}^\dagger (\cdot) CZ_{q,r}$. -/
def conjPauliByCZ {n : ℕ} (q r : Fin n) (P : PauliOp (Fin n)) : PauliOp (Fin n) where
  phase := P.phase + 2 * ((P.xVec q * P.xVec r).val : ZMod 4)
  xVec := P.xVec
  zVec := Function.update (Function.update P.zVec q (P.zVec q + P.xVec r)) r
    (P.zVec r + P.xVec q)

@[simp] theorem conjPauliByCZ_phase {n : ℕ} (q r : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByCZ q r P).phase = P.phase + 2 * ((P.xVec q * P.xVec r).val : ZMod 4) := by
  rfl

@[simp] theorem conjPauliByCZ_xVec {n : ℕ} (q r : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByCZ q r P).xVec = P.xVec := by
  rfl

@[simp] theorem conjPauliByCZ_zVec {n : ℕ} (q r : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByCZ q r P).zVec =
      Function.update (Function.update P.zVec q (P.zVec q + P.xVec r)) r
        (P.zVec r + P.xVec q) := by
  rfl

theorem conjPauliByCZ_correct {n : ℕ} {q r : Fin n} (hqr : q ≠ r) (P : PauliOp (Fin n)) :
    (czGate hqr : QubitMatrix n)ᴴ * P.toMatrix * (czGate hqr : QubitMatrix n) =
      (conjPauliByCZ q r P).toMatrix := by
  apply conj_pauli_eq_of_compBasis
  intro s
  rw [applyUnitary_czGate_compBasis, applyMatrix_vec_smul, applyMatrix_pauli_compBasis,
    applyMatrix_pauli_compBasis, applyUnitary_smul, applyUnitary_czGate_compBasis,
    smul_smul, smul_smul]
  congr 1
  simp only [conjPauliByCZ, Pi.add_apply, I_pow_zmod4_add, I_pow_two_mul_zmod2]
  have hsum : (∑ i : Fin n,
      Function.update (Function.update P.zVec q (P.zVec q + P.xVec r)) r
        (P.zVec r + P.xVec q) i * s i) =
      (∑ i : Fin n, P.zVec i * s i) + P.xVec r * s q + P.xVec q * s r := by
    let f := fun i : Fin n ↦
      Function.update (Function.update P.zVec q (P.zVec q + P.xVec r)) r
        (P.zVec r + P.xVec q) i * s i
    have hr_in : r ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_univ r⟩
    have hsplit1 : ∑ i : Fin n, f i = f q + f r + ∑ i ∈ (Finset.univ.erase q).erase r, f i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
        ← Finset.add_sum_erase _ _ hr_in]; ring
    have hsplit2 : ∑ i : Fin n, P.zVec i * s i =
        P.zVec q * s q + P.zVec r * s r +
          ∑ i ∈ (Finset.univ.erase q).erase r, P.zVec i * s i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
        ← Finset.add_sum_erase _ _ hr_in]; ring
    have hrest : ∑ i ∈ (Finset.univ.erase q).erase r, f i =
        ∑ i ∈ (Finset.univ.erase q).erase r, P.zVec i * s i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      have hiq : i ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [f, Function.update_of_ne hir, Function.update_of_ne hiq]
    have hfq : f q = (P.zVec q + P.xVec r) * s q := by
      simp [f, Function.update_of_ne hqr, Function.update_self]
    have hfr : f r = (P.zVec r + P.xVec q) * s r := by
      simp [f, Function.update_self]
    rw [hsplit1, hsplit2, hrest, hfq, hfr]; ring
  rw [hsum]
  have hmod : (s q + P.xVec q) * (s r + P.xVec r) + P.xVec q * P.xVec r +
      (P.xVec r * s q + P.xVec q * s r) = s q * s r := by
    have h2 : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
    calc
      (s q + P.xVec q) * (s r + P.xVec r) + P.xVec q * P.xVec r +
          (P.xVec r * s q + P.xVec q * s r)
          = s q * s r + (P.xVec q * P.xVec r + P.xVec q * P.xVec r) +
            (P.xVec r * s q + P.xVec r * s q) + (P.xVec q * s r + P.xVec q * s r) := by ring
      _ = s q * s r := by rw [h2, h2, h2]; ring
  calc
    ((-1 : ℂ) ^ (s q * s r).val) * (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i, P.zVec i * s i).val)
        = Complex.I ^ P.phase.val * (-1 : ℂ) ^ (∑ i, P.zVec i * s i).val *
          (-1 : ℂ) ^ ((s q + P.xVec q) * (s r + P.xVec r) + P.xVec q * P.xVec r +
            (P.xVec r * s q + P.xVec q * s r)).val := by rw [hmod]; ring
    _ = (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (P.xVec q * P.xVec r).val *
          (-1 : ℂ) ^ ((∑ i, P.zVec i * s i) + P.xVec r * s q + P.xVec q * s r).val) *
        ((-1 : ℂ) ^ ((s q + P.xVec q) * (s r + P.xVec r)).val) := by
          simp only [neg_one_pow_zmod2_add]; ring

/-- Right-multiply a C-type stabilizer tableau by $CZ_{q,r}$ in $O(n)$ bit operations. -/
def CTypeTableau.rightMulCZ {n : ℕ} (T : CTypeTableau n) {q r : Fin n} (hqr : q ≠ r) :
    CTypeTableau n where
  fMat := T.fMat
  gMat := T.gMat
  mMat p := Function.update (Function.update (T.mMat p) q (T.mMat p q + T.fMat p r)) r
    (T.mMat p r + T.fMat p q)
  gamma p := T.gamma p + 2 * ((T.fMat p q * T.fMat p r).val : ZMod 4)
  uC := T.uC * czGate hqr
  isCType := isCTypeClifford_mul T.isCType (isCTypeClifford_czGate hqr)
  conjZ p := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      (czGate hqr : QubitMatrix n)ᴴ * (T.uC : QubitMatrix n)ᴴ * (pauliZAt p).toMatrix *
          ((T.uC : QubitMatrix n) * (czGate hqr : QubitMatrix n))
          = (czGate hqr : QubitMatrix n)ᴴ *
              ((T.uC : QubitMatrix n)ᴴ * (pauliZAt p).toMatrix * (T.uC : QubitMatrix n)) *
              (czGate hqr : QubitMatrix n) := by simp only [Matrix.mul_assoc]
      _ = (czGate hqr : QubitMatrix n)ᴴ * (PauliOp.pauliZ (T.gMat p)).toMatrix *
            (czGate hqr : QubitMatrix n) := by rw [T.conjZ p]
      _ = (conjPauliByCZ q r (PauliOp.pauliZ (T.gMat p))).toMatrix := conjPauliByCZ_correct hqr _
      _ = (PauliOp.pauliZ (T.gMat p)).toMatrix := by
          congr 1; ext i <;> simp [conjPauliByCZ]
  conjX p := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      (czGate hqr : QubitMatrix n)ᴴ * (T.uC : QubitMatrix n)ᴴ * (pauliXAt p).toMatrix *
          ((T.uC : QubitMatrix n) * (czGate hqr : QubitMatrix n))
          = (czGate hqr : QubitMatrix n)ᴴ *
              ((T.uC : QubitMatrix n)ᴴ * (pauliXAt p).toMatrix * (T.uC : QubitMatrix n)) *
              (czGate hqr : QubitMatrix n) := by simp only [Matrix.mul_assoc]
      _ = (czGate hqr : QubitMatrix n)ᴴ *
            (PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p)).toMatrix *
            (czGate hqr : QubitMatrix n) := by rw [T.conjX p]
      _ = (conjPauliByCZ q r (PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p))).toMatrix :=
            conjPauliByCZ_correct hqr _
      _ = (PauliOp.mk (T.gamma p + 2 * ((T.fMat p q * T.fMat p r).val : ZMod 4)) (T.fMat p)
            (Function.update (Function.update (T.mMat p) q (T.mMat p q + T.fMat p r)) r
              (T.mMat p r + T.fMat p q))).toMatrix := rfl

@[simp] theorem CTypeTableau.uC_rightMulCZ {n : ℕ} (T : CTypeTableau n) {q r : Fin n}
    (hqr : q ≠ r) : (T.rightMulCZ hqr).uC = T.uC * czGate hqr := by
  rfl

/-- Exact conjugation of a Pauli operator by $CNOT_{q \to r}^\dagger (\cdot) CNOT_{q \to r}$. -/
def conjPauliByCNOT {n : ℕ} (q r : Fin n) (P : PauliOp (Fin n)) : PauliOp (Fin n) where
  phase := P.phase
  xVec := Function.update P.xVec r (P.xVec r + P.xVec q)
  zVec := Function.update P.zVec q (P.zVec q + P.zVec r)

@[simp] theorem conjPauliByCNOT_phase {n : ℕ} (q r : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByCNOT q r P).phase = P.phase := by
  rfl

@[simp] theorem conjPauliByCNOT_xVec {n : ℕ} (q r : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByCNOT q r P).xVec = Function.update P.xVec r (P.xVec r + P.xVec q) := by
  rfl

@[simp] theorem conjPauliByCNOT_zVec {n : ℕ} (q r : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliByCNOT q r P).zVec = Function.update P.zVec q (P.zVec q + P.zVec r) := by
  rfl

theorem conjPauliByCNOT_correct {n : ℕ} {q r : Fin n} (hqr : q ≠ r) (P : PauliOp (Fin n)) :
    (cnotGate hqr : QubitMatrix n)ᴴ * P.toMatrix * (cnotGate hqr : QubitMatrix n) =
      (conjPauliByCNOT q r P).toMatrix := by
  apply conj_pauli_eq_of_compBasis
  intro s
  rw [applyUnitary_cnotGate_compBasis, applyMatrix_pauli_compBasis, applyMatrix_pauli_compBasis,
    applyUnitary_smul, applyUnitary_cnotGate_compBasis]
  have hvec : Function.update s r (s r + s q) + P.xVec =
      Function.update (s + (conjPauliByCNOT q r P).xVec) r
        ((s + (conjPauliByCNOT q r P).xVec) r + (s + (conjPauliByCNOT q r P).xVec) q) := by
    ext i
    by_cases hir : i = r
    · subst hir
      simp only [conjPauliByCNOT, Pi.add_apply, Function.update_self, Function.update_of_ne hqr]
      have h2 := zmod2_add_self (P.xVec q)
      calc
        s i + s q + P.xVec i = s i + P.xVec i + s q + (P.xVec q + P.xVec q) := by rw [h2]; ring
        _ = s i + (P.xVec i + P.xVec q) + (s q + P.xVec q) := by ring
    · simp [conjPauliByCNOT, Function.update_of_ne hir]
  have hsum : (∑ i : Fin n, P.zVec i * Function.update s r (s r + s q) i) =
      ∑ i : Fin n, (conjPauliByCNOT q r P).zVec i * s i := by
    have hr_in : r ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_univ r⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ hr_in,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ hr_in]
    have hrest : ∑ i ∈ (Finset.univ.erase q).erase r, P.zVec i * Function.update s r (s r + s q) i =
        ∑ i ∈ (Finset.univ.erase q).erase r, (conjPauliByCNOT q r P).zVec i * s i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      have hiq : i ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [conjPauliByCNOT, Function.update_of_ne hir, Function.update_of_ne hiq]
    rw [hrest]
    simp only [conjPauliByCNOT, Function.update_self, Function.update_of_ne hqr,
      Function.update_of_ne hqr.symm]
    ring
  rw [hvec, hsum]
  rfl

/-- Right-multiply a C-type stabilizer tableau by $CNOT_{q \to r}$ in $O(n)$ bit operations. -/
def CTypeTableau.rightMulCNOT {n : ℕ} (T : CTypeTableau n) {q r : Fin n} (hqr : q ≠ r) :
    CTypeTableau n where
  fMat p := Function.update (T.fMat p) r (T.fMat p r + T.fMat p q)
  gMat p := Function.update (T.gMat p) q (T.gMat p q + T.gMat p r)
  mMat p := Function.update (T.mMat p) q (T.mMat p q + T.mMat p r)
  gamma := T.gamma
  uC := T.uC * cnotGate hqr
  isCType := isCTypeClifford_mul T.isCType (isCTypeClifford_cnotGate hqr)
  conjZ p := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      (cnotGate hqr : QubitMatrix n)ᴴ * (T.uC : QubitMatrix n)ᴴ * (pauliZAt p).toMatrix *
          ((T.uC : QubitMatrix n) * (cnotGate hqr : QubitMatrix n))
          = (cnotGate hqr : QubitMatrix n)ᴴ *
              ((T.uC : QubitMatrix n)ᴴ * (pauliZAt p).toMatrix * (T.uC : QubitMatrix n)) *
              (cnotGate hqr : QubitMatrix n) := by simp only [Matrix.mul_assoc]
      _ = (cnotGate hqr : QubitMatrix n)ᴴ * (PauliOp.pauliZ (T.gMat p)).toMatrix *
            (cnotGate hqr : QubitMatrix n) := by rw [T.conjZ p]
      _ = (conjPauliByCNOT q r (PauliOp.pauliZ (T.gMat p))).toMatrix :=
            conjPauliByCNOT_correct hqr _
      _ = (PauliOp.pauliZ (Function.update (T.gMat p) q (T.gMat p q + T.gMat p r))).toMatrix := by
          congr 1; ext i
          · simp [conjPauliByCNOT]
          · by_cases hi : i = r <;> simp [conjPauliByCNOT, hi]
          · simp [conjPauliByCNOT]
  conjX p := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc
      (cnotGate hqr : QubitMatrix n)ᴴ * (T.uC : QubitMatrix n)ᴴ * (pauliXAt p).toMatrix *
          ((T.uC : QubitMatrix n) * (cnotGate hqr : QubitMatrix n))
          = (cnotGate hqr : QubitMatrix n)ᴴ *
              ((T.uC : QubitMatrix n)ᴴ * (pauliXAt p).toMatrix * (T.uC : QubitMatrix n)) *
              (cnotGate hqr : QubitMatrix n) := by simp only [Matrix.mul_assoc]
      _ = (cnotGate hqr : QubitMatrix n)ᴴ *
            (PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p)).toMatrix *
            (cnotGate hqr : QubitMatrix n) := by rw [T.conjX p]
      _ = (conjPauliByCNOT q r (PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p))).toMatrix :=
            conjPauliByCNOT_correct hqr _
      _ = (PauliOp.mk (T.gamma p) (Function.update (T.fMat p) r (T.fMat p r + T.fMat p q))
            (Function.update (T.mMat p) q (T.mMat p q + T.mMat p r))).toMatrix := rfl

@[simp] theorem CTypeTableau.uC_rightMulCNOT {n : ℕ} (T : CTypeTableau n) {q r : Fin n}
    (hqr : q ≠ r) : (T.rightMulCNOT hqr).uC = T.uC * cnotGate hqr := by
  rfl

/-! ### 3. $O(n^2)$ Conjugation $(U_C U_H)^\dagger P (U_C U_H)$ -/

/-- Exact conjugation of a Pauli operator by a single Hadamard gate $H_q^\dagger P H_q$. -/
def conjPauliBySingleH {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) : PauliOp (Fin n) where
  phase := P.phase + 2 * ((P.xVec q * P.zVec q).val : ZMod 4)
  xVec := Function.update P.xVec q (P.zVec q)
  zVec := Function.update P.zVec q (P.xVec q)

@[simp] theorem conjPauliBySingleH_phase {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliBySingleH q P).phase = P.phase + 2 * ((P.xVec q * P.zVec q).val : ZMod 4) := by
  rfl

@[simp] theorem conjPauliBySingleH_xVec {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliBySingleH q P).xVec = Function.update P.xVec q (P.zVec q) := by
  rfl

@[simp] theorem conjPauliBySingleH_zVec {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (conjPauliBySingleH q P).zVec = Function.update P.zVec q (P.xVec q) := by
  rfl

theorem conjPauliBySingleH_correct {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (hadamardGate q : QubitMatrix n)ᴴ * P.toMatrix * (hadamardGate q : QubitMatrix n) =
      (conjPauliBySingleH q P).toMatrix := by
  apply conj_pauli_eq_of_compBasis
  intro s
  rw [applyUnitary_hadamardGate_compBasis, applyMatrix_vec_smul, applyMatrix_vec_add,
    applyMatrix_vec_smul, applyMatrix_pauli_compBasis, applyMatrix_pauli_compBasis,
    applyMatrix_pauli_compBasis, applyUnitary_smul, applyUnitary_hadamardGate_compBasis]
  ext u
  simp only [PiLp.smul_apply, PiLp.add_apply, compBasis_ofLp, smul_eq_mul, conjPauliBySingleH,
    I_pow_zmod4_add, I_pow_two_mul_zmod2]
  have hsum_upd : ∀ b : ZMod 2,
      (∑ i : Fin n, P.zVec i * Function.update s q b i) =
        (∑ i ∈ Finset.univ.erase q, P.zVec i * s i) + P.zVec q * b := by
    intro b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), Function.update_self]
    have hrest : ∑ i ∈ Finset.univ.erase q, P.zVec i * Function.update s q b i =
        ∑ i ∈ Finset.univ.erase q, P.zVec i * s i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]; ring
  have hsum_rhs : (∑ i : Fin n, Function.update P.zVec q (P.xVec q) i * s i) =
      (∑ i ∈ Finset.univ.erase q, P.zVec i * s i) + P.xVec q * s q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), Function.update_self]
    have hrest : ∑ i ∈ Finset.univ.erase q, Function.update P.zVec q (P.xVec q) i * s i =
        ∑ i ∈ Finset.univ.erase q, P.zVec i * s i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]; ring
  rw [hsum_upd 0, hsum_upd 1, hsum_rhs]
  have hoff_iff : ∀ (b c : ZMod 2),
      u = Function.update (s + Function.update P.xVec q (P.zVec q)) q b ↔
        (∀ i, i ≠ q → u i = s i + P.xVec i) ∧ u q = b := by
    intro b c
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, by simpa using congrFun h q⟩
      have := congrFun h i
      simpa [Function.update_of_ne hi] using this
    · rintro ⟨hall, huq⟩
      ext i; by_cases hi : i = q
      · subst hi; simp [huq]
      · simp [Function.update_of_ne hi, hall i hi]
  have hlhs_iff : ∀ b : ZMod 2,
      u = Function.update s q b + P.xVec ↔
        (∀ i, i ≠ q → u i = s i + P.xVec i) ∧ u q = b + P.xVec q := by
    intro b
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, by simpa using congrFun h q⟩
      have := congrFun h i
      simpa [Function.update_of_ne hi] using this
    · rintro ⟨hall, huq⟩
      ext i; by_cases hi : i = q
      · subst hi; simp [huq]
      · simp [Function.update_of_ne hi, hall i hi]
  by_cases hoff : ∀ i, i ≠ q → u i = s i + P.xVec i
  · have h1 : u = Function.update s q 0 + P.xVec ↔ u q = P.xVec q := by
      rw [hlhs_iff 0]; exact ⟨fun h ↦ by simpa using h.2, fun h ↦ ⟨hoff, by simpa using h⟩⟩
    have h2 : u = Function.update s q 1 + P.xVec ↔ u q = 1 + P.xVec q := by
      rw [hlhs_iff 1]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hoff, h⟩⟩
    have h3 : u = Function.update (s + Function.update P.xVec q (P.zVec q)) q 0 ↔ u q = 0 := by
      rw [hoff_iff 0 0]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hoff, h⟩⟩
    have h4 : u = Function.update (s + Function.update P.xVec q (P.zVec q)) q 1 ↔ u q = 1 := by
      rw [hoff_iff 1 1]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hoff, h⟩⟩
    simp only [h1, h2, h3, h4, Pi.add_apply, Function.update_self, neg_one_pow_zmod2_add]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_cases' (u q) with huq | huq <;>
      rcases zmod2_cases' (s q) with hsq | hsq <;>
      rcases zmod2_cases' (P.xVec q) with hxq | hxq <;>
      rcases zmod2_cases' (P.zVec q) with hzq | hzq <;>
      simp [huq, hsq, hxq, hzq, hv1, (by decide : (1 : ZMod 2) + 1 = 0),
        (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)] <;>
      ring
  · have hn1 : u ≠ Function.update s q 0 + P.xVec := fun h ↦ hoff ((hlhs_iff 0).mp h).1
    have hn2 : u ≠ Function.update s q 1 + P.xVec := fun h ↦ hoff ((hlhs_iff 1).mp h).1
    have hn3 : u ≠ Function.update (s + Function.update P.xVec q (P.zVec q)) q 0 :=
      fun h ↦ hoff ((hoff_iff 0 0).mp h).1
    have hn4 : u ≠ Function.update (s + Function.update P.xVec q (P.zVec q)) q 1 :=
      fun h ↦ hoff ((hoff_iff 1 1).mp h).1
    simp [hn1, hn2, hn3, hn4]

/-- Exact $O(n)$ conjugation of a Pauli operator by $U_H(v)^\dagger (\cdot) U_H(v)$. -/
def conjPauliByH {n : ℕ} (v : Fin n → ZMod 2) (P : PauliOp (Fin n)) : PauliOp (Fin n) where
  phase := P.phase + ∑ q : Fin n, if v q = 0 then 0 else 2 * ((P.xVec q * P.zVec q).val : ZMod 4)
  xVec q := if v q = 0 then P.xVec q else P.zVec q
  zVec q := if v q = 0 then P.zVec q else P.xVec q

private lemma conjPauliBySingleH_fold {n : ℕ} (v : Fin n → ZMod 2) (l : List (Fin n))
    (hl : l.Nodup) (P : PauliOp (Fin n)) :
    let UH := l.foldr (fun q acc ↦ if v q = 0 then acc else hadamardGate q * acc)
      (1 : QubitUnitary n)
    (UH : QubitMatrix n)ᴴ * P.toMatrix * (UH : QubitMatrix n) =
      (l.foldl (fun acc q ↦ if v q = 0 then acc else conjPauliBySingleH q acc) P).toMatrix := by
  induction l generalizing P with
  | nil => simp
  | cons q l ih =>
    rcases List.nodup_cons.mp hl with ⟨_, hl'⟩
    simp only [List.foldr_cons, List.foldl_cons]
    split_ifs with hvq
    · exact ih hl' P
    · simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
      set UH' := l.foldr (fun r acc ↦ if v r = 0 then acc else hadamardGate r * acc)
        (1 : QubitUnitary n)
      calc
        (UH' : QubitMatrix n)ᴴ * (hadamardGate q : QubitMatrix n)ᴴ * P.toMatrix *
            ((hadamardGate q : QubitMatrix n) * (UH' : QubitMatrix n))
            = (UH' : QubitMatrix n)ᴴ *
                ((hadamardGate q : QubitMatrix n)ᴴ * P.toMatrix *
                  (hadamardGate q : QubitMatrix n)) *
                (UH' : QubitMatrix n) := by simp only [Matrix.mul_assoc]
        _ = (UH' : QubitMatrix n)ᴴ * (conjPauliBySingleH q P).toMatrix * (UH' : QubitMatrix n) := by
            rw [conjPauliBySingleH_correct]
        _ = _ := ih hl' (conjPauliBySingleH q P)

theorem conjPauliByH_correct {n : ℕ} (v : Fin n → ZMod 2) (P : PauliOp (Fin n)) :
    (hTypeUnitary v : QubitMatrix n)ᴴ * P.toMatrix * (hTypeUnitary v : QubitMatrix n) =
      (conjPauliByH v P).toMatrix := by
  have hfold := conjPauliBySingleH_fold v (List.finRange n) (List.nodup_finRange n) P
  have hstep : ∀ (l : List (Fin n)), l.Nodup → ∀ Q : PauliOp (Fin n),
      l.foldl (fun acc q ↦ if v q = 0 then acc else conjPauliBySingleH q acc) Q =
      ⟨Q.phase + ∑ q ∈ l.toFinset,
          if v q = 0 then 0 else 2 * ((Q.xVec q * Q.zVec q).val : ZMod 4),
       fun i ↦ if i ∈ l.toFinset ∧ v i ≠ 0 then Q.zVec i else Q.xVec i,
       fun i ↦ if i ∈ l.toFinset ∧ v i ≠ 0 then Q.xVec i else Q.zVec i⟩ := by
    intro l
    induction l with
    | nil => intro _ Q; ext i <;> simp
    | cons q l ih =>
      intro hnod Q
      rcases List.nodup_cons.mp hnod with ⟨hqnot, hl⟩
      have hqfin : q ∉ l.toFinset := by simpa using hqnot
      simp only [List.foldl_cons, List.toFinset_cons, Finset.sum_insert hqfin]
      by_cases hvq : v q = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hvq).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hvq).elim), zero_add, ih hl Q]
        ext i
        · rfl
        · by_cases hi : i = q
          · subst hi; simp [hvq, hqfin]
          · simp [hi]
        · by_cases hi : i = q
          · subst hi; simp [hvq, hqfin]
          · simp [hi]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hvq h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hvq h).elim), ih hl (conjPauliBySingleH q Q)]
        ext i
        · simp only [conjPauliBySingleH]
          have hsum_eq : (∑ r ∈ l.toFinset,
              if v r = 0 then 0
              else 2 * ((Function.update Q.xVec q (Q.zVec q) r *
                Function.update Q.zVec q (Q.xVec q) r).val : ZMod 4)) =
              ∑ r ∈ l.toFinset,
                if v r = 0 then 0 else 2 * ((Q.xVec r * Q.zVec r).val : ZMod 4) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrq : r ≠ q := fun h ↦ hqfin (h ▸ hr)
            simp [Function.update_of_ne hrq]
          rw [hsum_eq]; ring
        · by_cases hi : i = q
          · subst hi; simp [conjPauliBySingleH, hqfin, hvq]
          · simp [conjPauliBySingleH, hi]
        · by_cases hi : i = q
          · subst hi; simp [conjPauliBySingleH, hqfin, hvq]
          · simp [conjPauliBySingleH, hi]
  have hfin := hstep (List.finRange n) (List.nodup_finRange n) P
  have heq : (List.finRange n).foldl
      (fun acc q ↦ if v q = 0 then acc else conjPauliBySingleH q acc) P =
      conjPauliByH v P := by
    rw [hfin]
    ext i
    · simp [conjPauliByH, List.toFinset_finRange]
    · by_cases hvi : v i = 0 <;> simp [conjPauliByH, List.toFinset_finRange, hvi]
    · by_cases hvi : v i = 0 <;> simp [conjPauliByH, List.toFinset_finRange, hvi]
  rw [← heq, hTypeUnitary_eq_foldr]
  exact hfold

/-- Exact $O(n^2)$ conjugation of a Pauli operator by a C-type tableau $U_C^\dagger P U_C$. -/
def conjPauliByC {n : ℕ} (T : CTypeTableau n) (P : PauliOp (Fin n)) : PauliOp (Fin n) :=
  let xProd : PauliOp (Fin n) :=
    (List.finRange n).foldr
      (fun p acc ↦ if P.xVec p = 0 then acc
        else PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p) * acc)
      1
  let zProd : PauliOp (Fin n) :=
    (List.finRange n).foldr
      (fun p acc ↦ if P.zVec p = 0 then acc else PauliOp.pauliZ (T.gMat p) * acc)
      1
  PauliOp.mk P.phase 0 0 * xProd * zProd

private lemma pauliX_fold_eq {n : ℕ} (x : Fin n → ZMod 2) (l : List (Fin n)) (hl : l.Nodup) :
    l.foldr (fun p acc ↦ if x p = 0 then acc else pauliXAt p * acc) (1 : PauliOp (Fin n)) =
      PauliOp.pauliX (fun i ↦ if i ∈ l.toFinset then x i else 0) := by
  induction l with
  | nil => ext i <;> simp
  | cons p l ih =>
    rcases List.nodup_cons.mp hl with ⟨hpnot, hl'⟩
    have hpfin : p ∉ l.toFinset := by simpa using hpnot
    simp only [List.foldr_cons, ih hl', List.toFinset_cons]
    by_cases hxp : x p = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hxp).elim)]
      congr 1; ext i
      by_cases hip : i = p
      · subst hip; simp [hxp, hpfin]
      · simp [hip]
    · have hxp1 : x p = 1 := (zmod2_cases' (x p)).resolve_left hxp
      rw [ite_eq_right_iff.mpr (fun h ↦ (hxp h).elim), pauliXAt_eq, PauliOp.pauliX_mul_pauliX]
      congr 1; ext i
      by_cases hip : i = p
      · subst hip; simp [hxp1, hpnot]
      · simp [hip]

private lemma pauliZ_fold_eq {n : ℕ} (z : Fin n → ZMod 2) (l : List (Fin n)) (hl : l.Nodup) :
    l.foldr (fun p acc ↦ if z p = 0 then acc else pauliZAt p * acc) (1 : PauliOp (Fin n)) =
      PauliOp.pauliZ (fun i ↦ if i ∈ l.toFinset then z i else 0) := by
  induction l with
  | nil => ext i <;> simp
  | cons p l ih =>
    rcases List.nodup_cons.mp hl with ⟨hpnot, hl'⟩
    have hpfin : p ∉ l.toFinset := by simpa using hpnot
    simp only [List.foldr_cons, ih hl', List.toFinset_cons]
    by_cases hzp : z p = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hzp).elim)]
      congr 1; ext i
      by_cases hip : i = p
      · subst hip; simp [hzp, hpfin]
      · simp [hip]
    · have hzp1 : z p = 1 := (zmod2_cases' (z p)).resolve_left hzp
      rw [ite_eq_right_iff.mpr (fun h ↦ (hzp h).elim), pauliZAt_eq, PauliOp.pauliZ_mul_pauliZ]
      congr 1; ext i
      by_cases hip : i = p
      · subst hip; simp [hzp1, hpnot]
      · simp [hip]

theorem conjPauliByC_correct {n : ℕ} (T : CTypeTableau n) (P : PauliOp (Fin n)) :
    (T.uC : QubitMatrix n)ᴴ * P.toMatrix * (T.uC : QubitMatrix n) =
      (conjPauliByC T P).toMatrix := by
  have hxfold : ∀ l : List (Fin n),
      (T.uC : QubitMatrix n)ᴴ *
        (l.foldr (fun p acc ↦ if P.xVec p = 0 then acc else pauliXAt p * acc)
          (1 : PauliOp (Fin n))).toMatrix * (T.uC : QubitMatrix n) =
      (l.foldr (fun p acc ↦ if P.xVec p = 0 then acc
        else PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p) * acc) 1).toMatrix := by
    intro l
    induction l with
    | nil => simp [unitary_conjTranspose_mul]
    | cons p l ih =>
      simp only [List.foldr_cons]
      split_ifs
      · exact ih
      · rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
        calc
          (T.uC : QubitMatrix n)ᴴ * ((pauliXAt p).toMatrix * _) * (T.uC : QubitMatrix n)
              = ((T.uC : QubitMatrix n)ᴴ * (pauliXAt p).toMatrix * (T.uC : QubitMatrix n)) *
                  ((T.uC : QubitMatrix n)ᴴ * _ * (T.uC : QubitMatrix n)) := by
                  simp only [Matrix.mul_assoc]
                  congr 2
                  rw [← Matrix.mul_assoc (T.uC : QubitMatrix n), unitary_mul_conjTranspose,
                    Matrix.one_mul]
          _ = (PauliOp.mk (T.gamma p) (T.fMat p) (T.mMat p)).toMatrix * _ := by
              rw [T.conjX p, ih]
  have hzfold : ∀ l : List (Fin n),
      (T.uC : QubitMatrix n)ᴴ *
        (l.foldr (fun p acc ↦ if P.zVec p = 0 then acc else pauliZAt p * acc)
          (1 : PauliOp (Fin n))).toMatrix * (T.uC : QubitMatrix n) =
      (l.foldr (fun p acc ↦ if P.zVec p = 0 then acc else PauliOp.pauliZ (T.gMat p) * acc)
        1).toMatrix := by
    intro l
    induction l with
    | nil => simp [unitary_conjTranspose_mul]
    | cons p l ih =>
      simp only [List.foldr_cons]
      split_ifs
      · exact ih
      · rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
        calc
          (T.uC : QubitMatrix n)ᴴ * ((pauliZAt p).toMatrix * _) * (T.uC : QubitMatrix n)
              = ((T.uC : QubitMatrix n)ᴴ * (pauliZAt p).toMatrix * (T.uC : QubitMatrix n)) *
                  ((T.uC : QubitMatrix n)ᴴ * _ * (T.uC : QubitMatrix n)) := by
                  simp only [Matrix.mul_assoc]
                  congr 2
                  rw [← Matrix.mul_assoc (T.uC : QubitMatrix n), unitary_mul_conjTranspose,
                    Matrix.one_mul]
          _ = (PauliOp.pauliZ (T.gMat p)).toMatrix * _ := by rw [T.conjZ p, ih]
  have hPfac : P = PauliOp.mk P.phase 0 0 *
      ((List.finRange n).foldr (fun p acc ↦ if P.xVec p = 0 then acc else pauliXAt p * acc) 1) *
      ((List.finRange n).foldr (fun p acc ↦ if P.zVec p = 0 then acc else pauliZAt p * acc) 1) := by
    rw [pauliX_fold_eq P.xVec (List.finRange n) (List.nodup_finRange n),
      pauliZ_fold_eq P.zVec (List.finRange n) (List.nodup_finRange n)]
    have hx : (fun i : Fin n ↦ if i ∈ (List.finRange n).toFinset then P.xVec i else 0) =
        P.xVec := by
      ext i; simp [List.toFinset_finRange]
    have hz : (fun i : Fin n ↦ if i ∈ (List.finRange n).toFinset then P.zVec i else 0) =
        P.zVec := by
      ext i; simp [List.toFinset_finRange]
    rw [hx, hz, mul_assoc, PauliOp.pauliX_mul_pauliZ]
    ext i <;> simp
  have hph_comm : (T.uC : QubitMatrix n)ᴴ * (PauliOp.mk P.phase 0 0).toMatrix *
      (T.uC : QubitMatrix n) = (PauliOp.mk P.phase 0 0).toMatrix := by
    have hdiag : (PauliOp.mk P.phase (0 : Fin n → ZMod 2) 0).toMatrix =
        (Complex.I ^ P.phase.val) • (1 : QubitMatrix n) := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp [PauliOp.toMatrix_apply]
      · simp [PauliOp.toMatrix_apply, huv]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_conjTranspose_mul]
  conv_lhs => rw [hPfac, PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
  rw [conjPauliByC]
  simp only [PauliOp.toMatrix_mul]
  calc
    (T.uC : QubitMatrix n)ᴴ * ((PauliOp.mk P.phase 0 0).toMatrix * _ * _) * (T.uC : QubitMatrix n)
        = ((T.uC : QubitMatrix n)ᴴ * (PauliOp.mk P.phase 0 0).toMatrix * (T.uC : QubitMatrix n)) *
            ((T.uC : QubitMatrix n)ᴴ * _ * (T.uC : QubitMatrix n)) *
            ((T.uC : QubitMatrix n)ᴴ * _ * (T.uC : QubitMatrix n)) := by
            simp only [Matrix.mul_assoc]
            congr 2
            rw [← Matrix.mul_assoc (T.uC : QubitMatrix n), unitary_mul_conjTranspose,
              Matrix.one_mul]
            congr 1
            rw [← Matrix.mul_assoc (T.uC : QubitMatrix n), unitary_mul_conjTranspose,
              Matrix.one_mul]
    _ = _ := by rw [hph_comm, hxfold, hzfold]

/-- Exact $O(n^2)$ conjugation $(U_C U_H)^\dagger P (U_C U_H)$ (`main.tex:244`). -/
def conjPauliByCH {n : ℕ} (ch : CHForm n) (P : PauliOp (Fin n)) : PauliOp (Fin n) :=
  conjPauliByH ch.hMask (conjPauliByC ch.tableau P)

theorem conjPauliByCH_correct {n : ℕ} (ch : CHForm n) (P : PauliOp (Fin n)) :
    ((ch.tableau.uC * hTypeUnitary ch.hMask : QubitUnitary n) : QubitMatrix n)ᴴ * P.toMatrix *
      ((ch.tableau.uC * hTypeUnitary ch.hMask : QubitUnitary n) : QubitMatrix n) =
      (conjPauliByCH ch P).toMatrix := by
  simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
  calc
    (hTypeUnitary ch.hMask : QubitMatrix n)ᴴ * (ch.tableau.uC : QubitMatrix n)ᴴ * P.toMatrix *
        ((ch.tableau.uC : QubitMatrix n) * (hTypeUnitary ch.hMask : QubitMatrix n))
        = (hTypeUnitary ch.hMask : QubitMatrix n)ᴴ *
            ((ch.tableau.uC : QubitMatrix n)ᴴ * P.toMatrix * (ch.tableau.uC : QubitMatrix n)) *
            (hTypeUnitary ch.hMask : QubitMatrix n) := by simp only [Matrix.mul_assoc]
    _ = (hTypeUnitary ch.hMask : QubitMatrix n)ᴴ * (conjPauliByC ch.tableau P).toMatrix *
          (hTypeUnitary ch.hMask : QubitMatrix n) := by rw [conjPauliByC_correct]
    _ = (conjPauliByCH ch P).toMatrix := conjPauliByH_correct ch.hMask _

theorem conjPauliByCH_hermitian {n : ℕ} (ch : CHForm n) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) :
    IsHermitianPauli (conjPauliByCH ch P) := by
  rw [isHermitianPauli_iff_matrix_isHermitian, ← conjPauliByCH_correct]
  have hPh := (isHermitianPauli_iff_matrix_isHermitian P).mp hP
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hPh, Matrix.mul_assoc]


end Papers.arxiv_1902_02359
