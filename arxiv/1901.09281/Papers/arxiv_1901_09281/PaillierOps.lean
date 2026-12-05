module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Nassar, "A Practical Scheme for
   Two-Party Private Linear Least Squares", arXiv:1901.09281, https://arxiv.org/abs/1901.09281.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Paillier Homomorphic Vector/Matrix Operations and Multi-Ciphertext Hybrid Reductions

This module formalizes the additive homomorphic operations and security properties of Paillier's
cryptosystem used in Mohamed Nassar, *"A Practical Scheme for Two-Party Private Linear Least
Squares"* (`arXiv:1901.09281`, Section IV.A, `main.tex:153-169`, and Section V), built directly
on `CslibFrontier.Crypto.Computational.Paillier.{Algebra,Finite,Security}`:

* **Scalar Paillier Homomorphism (`main.tex:161-162`)**: Recalls additive homomorphism
  (`Cslib.Crypto.paillierDecrypt_mul`) and ciphertext re-randomization
  (`Cslib.Crypto.eval_mul_paillierEncrypt`), and proves natural-number, integer, negation (sign
  flip), and finite-product support/decryption identities (`paillierDecrypt_pow`,
  `paillierDecrypt_zpow`, `paillierDecrypt_inv`, `prod_mem_support_paillierEncrypt`).
* **Encrypted Vector and Matrix Operations (`main.tex:165-169`)**: Entrywise encryption and
  decryption of vectors (`paillierEncryptVec`, `paillierDecryptVec`) and matrices
  (`paillierEncryptMat`, `paillierDecryptMat`), encrypted vector/matrix addition and subtraction
  (`encVecAdd`, `encVecNeg`, `encVecSub`, `encMatAdd`), and multiplication of an encrypted matrix
  by a plaintext vector (`encMatMulVec`), together with exact decryption correctness and support
  closure.
* **Vector Ciphertext Re-Randomization**: Multiplying any valid encrypted vector of `v` by a fresh
  encryption of `w` yields the exact distribution of a fresh encryption of `v + w`
  (`eval_encVecAdd_paillierEncryptVec`).
* **IND-CPA / DCR Security & Multi-Ciphertext Hybrid Reduction (`main.tex:152, 157`)**: Recalls
  finite-modulus CPA-to-DCR (`paillier_cpa_le_dcr`) and asymptotic IND-CPA security
  (`paillier_indcpa_of_dcr`), and proves an explicit coordinate-by-coordinate hybrid reduction
  (`paillierEncryptVec_advantage_le_sum_cpa`, `paillierEncryptVec_advantage_le_sum_dcr`) bounding
  the advantage of distinguishing encryptions of two length-`k` vectors by `k` single-ciphertext
  CPA (and `2k` DCR) advantages.

## Main definitions

* `Papers.arxiv_1901_09281.paillierEncryptVec`,
  `Papers.arxiv_1901_09281.paillierDecryptVec`: entrywise Paillier encryption/decryption of
  vectors in `Fin n → ZMod N`.
* `Papers.arxiv_1901_09281.paillierEncryptMat`,
  `Papers.arxiv_1901_09281.paillierDecryptMat`: entrywise Paillier encryption/decryption of
  matrices in `Matrix (Fin m) (Fin n) (ZMod N)`.
* `Papers.arxiv_1901_09281.encVecAdd`, `Papers.arxiv_1901_09281.encVecNeg`,
  `Papers.arxiv_1901_09281.encVecSub`, `Papers.arxiv_1901_09281.encMatAdd`,
  `Papers.arxiv_1901_09281.encMatMulVec`: homomorphic vector and matrix operations.
* `Papers.arxiv_1901_09281.paillierVecStepAdv`: explicit single-coordinate CPA adversary for the
  multi-ciphertext hybrid reduction.

## Main results

* `Papers.arxiv_1901_09281.paillier_homomorphic_add`,
  `Papers.arxiv_1901_09281.paillierDecrypt_pow`,
  `Papers.arxiv_1901_09281.paillierDecrypt_zpow`,
  `Papers.arxiv_1901_09281.paillierDecrypt_inv`: scalar Paillier homomorphic equations (1)–(2).
* `Papers.arxiv_1901_09281.paillierDecryptMat_encMatAdd`,
  `Papers.arxiv_1901_09281.paillierDecryptVec_encVecAdd`,
  `Papers.arxiv_1901_09281.paillierDecryptVec_encVecSub`,
  `Papers.arxiv_1901_09281.paillierDecryptVec_encMatMulVec`: decryption correctness for encrypted
  matrix/vector operations.
* `Papers.arxiv_1901_09281.eval_encVecAdd_paillierEncryptVec`: exact re-randomization when adding
  a fresh encrypted vector to any valid encrypted vector.
* `Papers.arxiv_1901_09281.paillierEncryptVec_advantage_le_sum_cpa`,
  `Papers.arxiv_1901_09281.paillierEncryptVec_advantage_le_sum_dcr`: multi-ciphertext CPA and
  DCR hybrid bounds.
-/

public section

namespace Papers.arxiv_1901_09281

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Probability Matrix
open scoped NNReal

/-! ### Scalar Paillier Homomorphic Properties (`main.tex:153-164`) -/

section ScalarPaillier

variable {N : ℕ} [NeZero N]

/-- Paillier additive homomorphism (`main.tex:161`, Equation (1)): direct recall of
`Cslib.Crypto.paillierDecrypt_mul`. -/
theorem paillier_homomorphic_add (hcop : N.Coprime N.totient) {m₁ m₂ : ZMod N}
    {c₁ c₂ : (ZMod (N ^ 2))ˣ} (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt N m₂)).support) :
    paillierDecrypt N N.totient (c₁ * c₂) = m₁ + m₂ :=
  paillierDecrypt_mul hcop hc₁ hc₂

/-- Paillier ciphertext re-randomization: direct recall of `Cslib.Crypto.eval_mul_paillierEncrypt`.
-/
theorem paillier_rerand_add {m₁ : ZMod N} {c₁ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support) (m₂ : ZMod N) :
    (ProbComp.eval (paillierEncrypt N m₂)).map (c₁ * ·) =
      ProbComp.eval (paillierEncrypt N (m₁ + m₂)) :=
  eval_mul_paillierEncrypt hc₁ m₂

/-- The identity ciphertext `1` lies in the support of `paillierEncrypt N 0`. -/
theorem one_mem_support_paillierEncrypt :
    (1 : (ZMod (N ^ 2))ˣ) ∈ (ProbComp.eval (paillierEncrypt N 0)).support := by
  rw [mem_support_paillierEncrypt]
  refine ⟨1, ?_⟩
  simp only [ofAdd_zero, map_one, one_mul]

/-- The product of two valid Paillier ciphertexts of `m₁` and `m₂` is a valid ciphertext of
`m₁ + m₂`. -/
theorem mul_mem_support_paillierEncrypt {m₁ m₂ : ZMod N} {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt N m₂)).support) :
    c₁ * c₂ ∈ (ProbComp.eval (paillierEncrypt N (m₁ + m₂))).support := by
  rw [mem_support_paillierEncrypt] at hc₁ hc₂ ⊢
  obtain ⟨r₁, rfl⟩ := hc₁
  obtain ⟨r₂, rfl⟩ := hc₂
  refine ⟨r₁ * r₂, ?_⟩
  rw [ofAdd_add, map_mul, map_mul, mul_mul_mul_comm]

/-- The inverse of a valid Paillier ciphertext of `m` is a valid ciphertext of `-m`
(sign flip `MI`, `main.tex:374`). -/
theorem inv_mem_support_paillierEncrypt {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) :
    c⁻¹ ∈ (ProbComp.eval (paillierEncrypt N (-m))).support := by
  rw [mem_support_paillierEncrypt] at hc ⊢
  obtain ⟨r, rfl⟩ := hc
  refine ⟨r⁻¹, ?_⟩
  rw [_root_.mul_inv_rev, mul_comm, ← map_inv (oneAddPowHom N), ← map_inv (powSelfHom N)]
  rfl

/-- Raising a valid Paillier ciphertext of `m` to a natural power `a` yields a valid ciphertext of
`a * m` (`main.tex:162`, Equation (2)). -/
theorem pow_mem_support_paillierEncrypt {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (a : ℕ) :
    c ^ a ∈ (ProbComp.eval (paillierEncrypt N ((a : ZMod N) * m))).support := by
  rw [mem_support_paillierEncrypt] at hc ⊢
  obtain ⟨r, rfl⟩ := hc
  refine ⟨r ^ a, ?_⟩
  rw [mul_pow, ← map_pow (oneAddPowHom N), ← map_pow (powSelfHom N), ← ofAdd_nsmul, nsmul_eq_mul]

/-- Raising a valid Paillier ciphertext of `m` to an integer power `a` yields a valid ciphertext of
`a * m`. -/
theorem zpow_mem_support_paillierEncrypt {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (a : ℤ) :
    c ^ a ∈ (ProbComp.eval (paillierEncrypt N ((a : ZMod N) * m))).support := by
  rw [mem_support_paillierEncrypt] at hc ⊢
  obtain ⟨r, rfl⟩ := hc
  refine ⟨r ^ a, ?_⟩
  rw [mul_zpow, ← map_zpow (oneAddPowHom N), ← map_zpow (powSelfHom N), ← ofAdd_zsmul,
    zsmul_eq_mul]

/-- A finite product of valid Paillier ciphertexts of `m j` is a valid ciphertext of `∑ j, m j`. -/
theorem prod_mem_support_paillierEncrypt {ι : Type*} (s : Finset ι)
    {m : ι → ZMod N} {c : ι → (ZMod (N ^ 2))ˣ}
    (hc : ∀ j ∈ s, c j ∈ (ProbComp.eval (paillierEncrypt N (m j))).support) :
    (∏ j ∈ s, c j) ∈ (ProbComp.eval (paillierEncrypt N (∑ j ∈ s, m j))).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (one_mem_support_paillierEncrypt (N := N))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_support_paillierEncrypt
      (hc a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))

/-- Paillier scalar multiplication homomorphism (`main.tex:162`, Equation (2)): raising an
encryption of `m` to the power `a : ℕ` decrypts to `(a : ZMod N) * m`. -/
theorem paillierDecrypt_pow (hcop : N.Coprime N.totient) {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (a : ℕ) :
    paillierDecrypt N N.totient (c ^ a) = (a : ZMod N) * m :=
  paillierDecrypt_of_mem_support hcop (pow_mem_support_paillierEncrypt hc a)

/-- Integer-exponent Paillier scalar multiplication homomorphism: raising an encryption of `m` to
`a : ℤ` decrypts to `(a : ZMod N) * m`. -/
theorem paillierDecrypt_zpow (hcop : N.Coprime N.totient) {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (a : ℤ) :
    paillierDecrypt N N.totient (c ^ a) = (a : ZMod N) * m :=
  paillierDecrypt_of_mem_support hcop (zpow_mem_support_paillierEncrypt hc a)

/-- Sign-flipping a Paillier ciphertext (`c⁻¹`, modular multiplicative inversion `MI`,
`main.tex:374`) decrypts to `-m`. -/
theorem paillierDecrypt_inv (hcop : N.Coprime N.totient) {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) :
    paillierDecrypt N N.totient c⁻¹ = -m :=
  paillierDecrypt_of_mem_support hcop (inv_mem_support_paillierEncrypt hc)

/-- Finite-modulus CPA-to-DCR security bound (`main.tex:152, 157`): direct recall of
`Cslib.Crypto.paillierCPAAdvantage_le_dcrAdvantage`. -/
theorem paillier_cpa_le_dcr {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) :
    paillierCPAAdvantage N A ≤
      dcrAdvantage N (paillierToDCR N A false) + dcrAdvantage N (paillierToDCR N A true) :=
  paillierCPAAdvantage_le_dcrAdvantage A

/-- Asymptotic IND-CPA security of Paillier under DCR (`main.tex:152, 157`): direct recall of
`Cslib.Crypto.Paillier.DCR.indcpaOn_paillier`. -/
theorem paillier_indcpa_of_dcr {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n ↦ ProbComp.eval (gen n)) :
    Encryption.INDCPAOn Paillier.validMessages Turing.MultiTapeTM.encNat (Paillier.keyGen gen)
      Paillier.encrypt :=
  Paillier.DCR.indcpaOn_paillier hsize hDCR

end ScalarPaillier

/-! ### Encrypted Vector and Matrix Operations (`main.tex:165-169`) -/

section MatrixVectorPaillier

variable (N : ℕ) [NeZero N]

/-- Entrywise Paillier encryption of a vector `v : Fin n → ZMod N`. -/
noncomputable def paillierEncryptVec {n : ℕ} (v : Fin n → ZMod N) :
    ProbComp (Fin n → (ZMod (N ^ 2))ˣ) :=
  OracleComp.pi fun i ↦ paillierEncrypt N (v i)

/-- Entrywise vector Paillier encryption maps uniform unit coins to ciphertexts coordinatewise. -/
theorem eval_paillierEncryptVec_eq_map_uniform {n : ℕ} (v : Fin n → ZMod N) :
    ProbComp.eval (paillierEncryptVec N v) =
      (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map
        (fun r i ↦ oneAddPowHom N (.ofAdd (v i)) * powSelfHom N (r i)) := by
  rw [← ProbComp.eval_pi_uniform, paillierEncryptVec]
  symm
  rw [← ProbComp.eval_pi_map (f := fun i u ↦ oneAddPowHom N (.ofAdd (v i)) * powSelfHom N u)]
  refine ProbComp.eval_pi_congr fun i ↦ ?_
  simp only [paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    ProbComp.eval_map]
  rw [← PMF.bind_pure_comp]
  rfl

/-- Entrywise Paillier decryption of a ciphertext vector. -/
def paillierDecryptVec (t : ℕ) {n : ℕ} (c : Fin n → (ZMod (N ^ 2))ˣ) : Fin n → ZMod N :=
  fun i ↦ paillierDecrypt N t (c i)

/-- Entrywise Paillier encryption of a matrix `M : Matrix (Fin m) (Fin n) (ZMod N)`. -/
noncomputable def paillierEncryptMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod N)) :
    ProbComp (Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ) :=
  OracleComp.pi fun i ↦ OracleComp.pi fun j ↦ paillierEncrypt N (M i j)

/-- Entrywise Paillier decryption of an encrypted matrix. -/
def paillierDecryptMat (t : ℕ) {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ) :
    Matrix (Fin m) (Fin n) (ZMod N) :=
  fun i j ↦ paillierDecrypt N t (C i j)

variable {N}

/-- Homomorphic addition of two encrypted vectors (`main.tex:167`). -/
def encVecAdd {n : ℕ} (c₁ c₂ : Fin n → (ZMod (N ^ 2))ˣ) : Fin n → (ZMod (N ^ 2))ˣ :=
  fun i ↦ c₁ i * c₂ i

/-- Homomorphic negation (sign flip) of an encrypted vector (`main.tex:374, 383`). -/
def encVecNeg {n : ℕ} (c : Fin n → (ZMod (N ^ 2))ˣ) : Fin n → (ZMod (N ^ 2))ˣ :=
  fun i ↦ (c i)⁻¹

/-- Homomorphic subtraction of two encrypted vectors (`main.tex:383`). -/
def encVecSub {n : ℕ} (c₁ c₂ : Fin n → (ZMod (N ^ 2))ˣ) : Fin n → (ZMod (N ^ 2))ˣ :=
  fun i ↦ c₁ i * (c₂ i)⁻¹

/-- Homomorphic addition of two encrypted matrices (`main.tex:167, 266`). -/
def encMatAdd {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ) :
    Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ :=
  fun i j ↦ C₁ i j * C₂ i j

/-- Homomorphic multiplication of an encrypted matrix `C` by a plaintext vector `v`
(`main.tex:168, 269, 311`). -/
def encMatMulVec {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ) (v : Fin n → ZMod N) :
    Fin m → (ZMod (N ^ 2))ˣ :=
  fun i ↦ ∏ j : Fin n, (C i j) ^ (v j).val

/-- Support characterization for entrywise encrypted vectors. -/
theorem mem_support_paillierEncryptVec_iff {n : ℕ} {v : Fin n → ZMod N}
    {c : Fin n → (ZMod (N ^ 2))ˣ} :
    c ∈ (ProbComp.eval (paillierEncryptVec N v)).support ↔
      ∀ i, c i ∈ (ProbComp.eval (paillierEncrypt N (v i))).support := by
  exact ProbComp.mem_support_pi_iff (fun i ↦ paillierEncrypt N (v i)) c

/-- Support characterization for entrywise encrypted matrices. -/
theorem mem_support_paillierEncryptMat_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod N)}
    {C : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ} :
    C ∈ (ProbComp.eval (paillierEncryptMat N M)).support ↔
      ∀ i j, C i j ∈ (ProbComp.eval (paillierEncrypt N (M i j))).support := by
  exact (ProbComp.mem_support_pi_iff (fun i ↦ OracleComp.pi fun j ↦ paillierEncrypt N (M i j))
    (C : Fin m → Fin n → (ZMod (N ^ 2))ˣ)).trans
    (forall_congr' fun i ↦ ProbComp.mem_support_pi_iff (fun j ↦ paillierEncrypt N (M i j)) (C i))

/-- Correctness of entrywise vector decryption. -/
theorem paillierDecryptVec_of_mem_support (hcop : N.Coprime N.totient) {n : ℕ}
    {v : Fin n → ZMod N} {c : Fin n → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncryptVec N v)).support) :
    paillierDecryptVec N N.totient c = v := by
  funext i
  exact paillierDecrypt_of_mem_support hcop (mem_support_paillierEncryptVec_iff.mp hc i)

/-- Correctness of entrywise matrix decryption. -/
theorem paillierDecryptMat_of_mem_support (hcop : N.Coprime N.totient) {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod N)} {C : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ}
    (hC : C ∈ (ProbComp.eval (paillierEncryptMat N M)).support) :
    paillierDecryptMat N N.totient C = M := by
  ext i j
  exact paillierDecrypt_of_mem_support hcop (mem_support_paillierEncryptMat_iff.mp hC i j)

/-- Support closure of homomorphic vector addition. -/
theorem encVecAdd_mem_support {n : ℕ} {v₁ v₂ : Fin n → ZMod N}
    {c₁ c₂ : Fin n → (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncryptVec N v₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncryptVec N v₂)).support) :
    encVecAdd c₁ c₂ ∈ (ProbComp.eval (paillierEncryptVec N (v₁ + v₂))).support := by
  rw [mem_support_paillierEncryptVec_iff] at hc₁ hc₂ ⊢
  intro i
  exact mul_mem_support_paillierEncrypt (hc₁ i) (hc₂ i)

/-- Support closure of homomorphic vector subtraction. -/
theorem encVecSub_mem_support {n : ℕ} {v₁ v₂ : Fin n → ZMod N}
    {c₁ c₂ : Fin n → (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncryptVec N v₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncryptVec N v₂)).support) :
    encVecSub c₁ c₂ ∈ (ProbComp.eval (paillierEncryptVec N (v₁ - v₂))).support := by
  rw [mem_support_paillierEncryptVec_iff] at hc₁ hc₂ ⊢
  intro i
  simp only [encVecSub, Pi.sub_apply, sub_eq_add_neg]
  exact mul_mem_support_paillierEncrypt (hc₁ i) (inv_mem_support_paillierEncrypt (hc₂ i))

/-- Support closure of homomorphic matrix addition. -/
theorem encMatAdd_mem_support {m n : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin n) (ZMod N)}
    {C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ}
    (hC₁ : C₁ ∈ (ProbComp.eval (paillierEncryptMat N M₁)).support)
    (hC₂ : C₂ ∈ (ProbComp.eval (paillierEncryptMat N M₂)).support) :
    encMatAdd C₁ C₂ ∈ (ProbComp.eval (paillierEncryptMat N (M₁ + M₂))).support := by
  rw [mem_support_paillierEncryptMat_iff] at hC₁ hC₂ ⊢
  intro i j
  exact mul_mem_support_paillierEncrypt (hC₁ i j) (hC₂ i j)

/-- Support closure of encrypted-matrix times plaintext-vector multiplication. -/
theorem encMatMulVec_mem_support {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod N)}
    {C : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ}
    (hC : C ∈ (ProbComp.eval (paillierEncryptMat N M)).support) (v : Fin n → ZMod N) :
    encMatMulVec C v ∈ (ProbComp.eval (paillierEncryptVec N (M *ᵥ v))).support := by
  rw [mem_support_paillierEncryptMat_iff] at hC
  rw [mem_support_paillierEncryptVec_iff]
  intro i
  have hsum : (M *ᵥ v) i = ∑ j : Fin n, ((v j).val : ZMod N) * M i j := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ZMod.natCast_zmod_val, mul_comm]
  rw [hsum]
  exact prod_mem_support_paillierEncrypt Finset.univ fun j _ ↦
    pow_mem_support_paillierEncrypt (hC i j) (v j).val

/-- Decryption correctness for encrypted matrix addition (`main.tex:167, 266`). -/
theorem paillierDecryptMat_encMatAdd (hcop : N.Coprime N.totient) {m n : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin n) (ZMod N)}
    {C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ}
    (hC₁ : C₁ ∈ (ProbComp.eval (paillierEncryptMat N M₁)).support)
    (hC₂ : C₂ ∈ (ProbComp.eval (paillierEncryptMat N M₂)).support) :
    paillierDecryptMat N N.totient (encMatAdd C₁ C₂) = M₁ + M₂ :=
  paillierDecryptMat_of_mem_support hcop (encMatAdd_mem_support hC₁ hC₂)

/-- Decryption correctness for encrypted vector addition (`main.tex:167, 267`). -/
theorem paillierDecryptVec_encVecAdd (hcop : N.Coprime N.totient) {n : ℕ}
    {v₁ v₂ : Fin n → ZMod N} {c₁ c₂ : Fin n → (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncryptVec N v₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncryptVec N v₂)).support) :
    paillierDecryptVec N N.totient (encVecAdd c₁ c₂) = v₁ + v₂ :=
  paillierDecryptVec_of_mem_support hcop (encVecAdd_mem_support hc₁ hc₂)

/-- Decryption correctness for encrypted vector subtraction (`main.tex:269, 383`). -/
theorem paillierDecryptVec_encVecSub (hcop : N.Coprime N.totient) {n : ℕ}
    {v₁ v₂ : Fin n → ZMod N} {c₁ c₂ : Fin n → (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncryptVec N v₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncryptVec N v₂)).support) :
    paillierDecryptVec N N.totient (encVecSub c₁ c₂) = v₁ - v₂ :=
  paillierDecryptVec_of_mem_support hcop (encVecSub_mem_support hc₁ hc₂)

/-- Decryption correctness for encrypted-matrix times plaintext-vector multiplication
(`main.tex:168, 269, 311`). -/
theorem paillierDecryptVec_encMatMulVec (hcop : N.Coprime N.totient) {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod N)}
    {C : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ}
    (hC : C ∈ (ProbComp.eval (paillierEncryptMat N M)).support) (v : Fin n → ZMod N) :
    paillierDecryptVec N N.totient (encMatMulVec C v) = M *ᵥ v :=
  paillierDecryptVec_of_mem_support hcop (encMatMulVec_mem_support hC v)

/-- Exact vector ciphertext re-randomization: adding a fresh encryption of `w` to any valid
encrypted vector `c` of `v` produces the exact distribution of a fresh encryption of `v + w`. -/
theorem eval_encVecAdd_paillierEncryptVec {n : ℕ} {v : Fin n → ZMod N}
    {c : Fin n → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncryptVec N v)).support) (w : Fin n → ZMod N) :
    (ProbComp.eval (paillierEncryptVec N w)).map (encVecAdd c) =
      ProbComp.eval (paillierEncryptVec N (v + w)) := by
  change (ProbComp.eval (OracleComp.pi fun i ↦ paillierEncrypt N (w i))).map
      (fun r i ↦ c i * r i) = ProbComp.eval (OracleComp.pi fun i ↦ paillierEncrypt N (v i + w i))
  rw [← ProbComp.eval_pi_map]
  refine ProbComp.eval_pi_congr fun i ↦ ?_
  rw [ProbComp.eval_map]
  exact eval_mul_paillierEncrypt (mem_support_paillierEncryptVec_iff.mp hc i) (w i)

end MatrixVectorPaillier

/-! ### Multi-Ciphertext Paillier CPA / DCR Hybrid Reduction -/

section MultiCiphertextHybrid

variable (N : ℕ) [NeZero N]

/-- Hybrid message vector matching `v₁` on coordinates `< s` and `v₀` on coordinates `≥ s`. -/
def hybridVec {k : ℕ} (v₀ v₁ : Fin k → ZMod N) (s : ℕ) : Fin k → ZMod N :=
  fun i ↦ if i.val < s then v₁ i else v₀ i

/-- Single-coordinate two-stage CPA adversary interpolating between `hybridVec v₀ v₁ j` and
`hybridVec v₀ v₁ (j + 1)` by splicing the Paillier CPA challenge into coordinate `j`. -/
noncomputable def paillierVecStepAdv {k : ℕ} (v₀ v₁ : Fin k → ZMod N)
    (D : (Fin k → (ZMod (N ^ 2))ˣ) → ProbComp Bool) (j : Fin k) :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool Unit where
  choose _ := pure (⟨v₀ j, v₁ j⟩, ())
  guess _ ch := do
    let cs ← paillierEncryptVec N (hybridVec N v₀ v₁ j.val)
    D (Function.update cs j ch)

/-- Replacing coordinate `j` of a product `PMF.pi` by an independent draw from `q` replaces the
`j`-th marginal with `q`. -/
private theorem pi_bind_update {k : ℕ} {α : Type} [Finite α]
    (p : Fin k → PMF α) (j : Fin k) (q : PMF α) :
    (PMF.pi p).bind (fun cs ↦ q.map (fun ch ↦ Function.update cs j ch)) =
      PMF.pi (Function.update p j q) := by
  classical
  have := Fintype.ofFinite α
  ext out
  simp only [PMF.bind_apply, PMF.map_apply, PMF.pi_apply]
  have hinner : ∀ cs : Fin k → α,
      (∑' ch : α, if out = Function.update cs j ch then q ch else 0) =
        if ∀ i ≠ j, cs i = out i then q (out j) else 0 := by
    intro cs
    by_cases hrest : ∀ i ≠ j, cs i = out i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hrest).elim]
      rw [tsum_eq_single (out j)]
      · have hupd : out = Function.update cs j (out j) := by
          funext i
          by_cases hi : i = j
          · subst hi; simp
          · simp [hi, hrest i hi]
        rw [← hupd]
        simp only [↓reduceIte]
      · intro ch hne
        have hne_upd : out ≠ Function.update cs j ch := fun heq ↦ by
          have := congrFun heq j
          simp only [Function.update_self] at this
          exact hne this.symm
        simp only [hne_upd, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hrest h).elim]
      rw [tsum_fintype]
      refine Finset.sum_eq_zero fun ch _ ↦ ?_
      have hne_upd : out ≠ Function.update cs j ch := fun heq ↦ hrest fun i hi ↦ by
        have := congrFun heq i
        simp only [Function.update_of_ne hi] at this
        exact this.symm
      simp only [hne_upd, ↓reduceIte]
  have hfin :
      (∑' cs : Fin k → α,
          (∏ i, p i (cs i)) * (if ∀ i ≠ j, cs i = out i then q (out j) else 0)) =
        ∏ i, Function.update p j q i (out i) := by
    have hsum_sub :
        (∑' cs : Fin k → α,
            (∏ i, p i (cs i)) * (if ∀ i ≠ j, cs i = out i then q (out j) else 0)) =
          ∑' a : α, (∏ i, p i (Function.update out j a i)) * q (out j) := by
      rw [tsum_fintype, tsum_fintype]
      calc
        ∑ cs : Fin k → α,
            (∏ i, p i (cs i)) * (if ∀ i ≠ j, cs i = out i then q (out j) else 0)
          = ∑ cs ∈ Finset.univ.filter (fun cs : Fin k → α ↦ ∀ i ≠ j, cs i = out i),
              (∏ i, p i (cs i)) * q (out j) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun cs _ ↦ ?_
              split_ifs <;> simp
        _ = ∑ a : α, (∏ i, p i (Function.update out j a i)) * q (out j) := by
              refine Finset.sum_bij (fun cs _ ↦ cs j)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun cs₁ hcs₁ cs₂ hcs₂ hEq ↦ by
                  have h1 := (Finset.mem_filter.mp hcs₁).2
                  have h2 := (Finset.mem_filter.mp hcs₂).2
                  funext i
                  by_cases hi : i = j
                  · subst hi; exact hEq
                  · rw [h1 i hi, h2 i hi])
                (fun a _ ↦ ⟨Function.update out j a,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun i hi ↦ Function.update_of_ne hi a out⟩, by simp⟩)
                (fun cs hcs ↦ by
                  have h1 := (Finset.mem_filter.mp hcs).2
                  have hupd : Function.update out j (cs j) = cs := by
                    funext i
                    by_cases hi : i = j
                    · subst hi; simp
                    · simp [hi, h1 i hi]
                  rw [hupd])
    rw [hsum_sub]
    have hprod_split : ∀ a : α,
        (∏ i, p i (Function.update out j a i)) =
          p j a * ∏ i ∈ Finset.univ.erase j, p i (out i) := by
      intro a
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ p i (Function.update out j a i))
        (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp_rw [hprod_split, mul_assoc]
    rw [tsum_fintype, ← Finset.sum_mul]
    have hsum_one : ∑ a : α, p j a = 1 := by
      simpa [tsum_fintype] using (p j).tsum_coe
    rw [hsum_one, one_mul, ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ Function.update p j q i (out i)) (Finset.mem_univ j), Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  refine Eq.trans ?_ hfin
  refine tsum_congr fun cs ↦ congrArg ((∏ i, p i (cs i)) * ·) ?_
  exact (tsum_congr fun _ ↦ by split_ifs <;> rfl).trans (hinner cs)

/-- Evaluating `paillierCPAExperiment` for `paillierVecStepAdv` on bit `false` matches hybrid
`j`. -/
private theorem eval_paillierCPAExperiment_stepAdv_false {k : ℕ} (v₀ v₁ : Fin k → ZMod N)
    (D : (Fin k → (ZMod (N ^ 2))ˣ) → ProbComp Bool) (j : Fin k) :
    ProbComp.eval (paillierCPAExperiment N (paillierVecStepAdv N v₀ v₁ D j) false) =
      ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ j.val) >>= D) := by
  simp only [paillierCPAExperiment, lrExperiment, paillierVecStepAdv, MessagePair.select_false,
    ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, paillierEncryptVec]
  rw [PMF.bind_comm]
  have hpi := pi_bind_update (fun i ↦ ProbComp.eval (paillierEncrypt N (hybridVec N v₀ v₁ j.val i)))
    j (ProbComp.eval (paillierEncrypt N (v₀ j)))
  have hupd :
      Function.update (fun i ↦ ProbComp.eval (paillierEncrypt N (hybridVec N v₀ v₁ j.val i)))
        j (ProbComp.eval (paillierEncrypt N (v₀ j))) =
      fun i ↦ ProbComp.eval (paillierEncrypt N (hybridVec N v₀ v₁ j.val i)) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [hybridVec]
    · simp [hi]
  rw [hupd] at hpi
  have hstep :
      (ProbComp.eval (OracleComp.pi fun i ↦ paillierEncrypt N (hybridVec N v₀ v₁ j.val i))).bind
        (fun cs ↦ (ProbComp.eval (paillierEncrypt N (v₀ j))).bind
          (fun ch ↦ ProbComp.eval (D (Function.update cs j ch)))) =
      ((PMF.pi fun i ↦ ProbComp.eval (paillierEncrypt N (hybridVec N v₀ v₁ j.val i))).bind
        (fun cs ↦ (ProbComp.eval (paillierEncrypt N (v₀ j))).map
          (fun ch ↦ Function.update cs j ch))).bind
        (fun vec ↦ ProbComp.eval (D vec)) := by
    rw [ProbComp.eval_pi, PMF.bind_bind]
    congr 1 with cs
    rw [PMF.bind_map]
    rfl
  rw [hstep, hpi, ← ProbComp.eval_pi]

/-- Evaluating `paillierCPAExperiment` for `paillierVecStepAdv` on bit `true` matches hybrid
`j + 1`. -/
private theorem eval_paillierCPAExperiment_stepAdv_true {k : ℕ} (v₀ v₁ : Fin k → ZMod N)
    (D : (Fin k → (ZMod (N ^ 2))ˣ) → ProbComp Bool) (j : Fin k) :
    ProbComp.eval (paillierCPAExperiment N (paillierVecStepAdv N v₀ v₁ D j) true) =
      ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ (j.val + 1)) >>= D) := by
  simp only [paillierCPAExperiment, lrExperiment, paillierVecStepAdv, MessagePair.select_true,
    ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, paillierEncryptVec]
  rw [PMF.bind_comm]
  have hpi := pi_bind_update (fun i ↦ ProbComp.eval (paillierEncrypt N (hybridVec N v₀ v₁ j.val i)))
    j (ProbComp.eval (paillierEncrypt N (v₁ j)))
  have hupd :
      Function.update (fun i ↦ ProbComp.eval (paillierEncrypt N (hybridVec N v₀ v₁ j.val i)))
        j (ProbComp.eval (paillierEncrypt N (v₁ j))) =
      fun i ↦ ProbComp.eval (paillierEncrypt N (hybridVec N v₀ v₁ (j.val + 1) i)) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [hybridVec]
    · simp only [Function.update_of_ne hi, hybridVec]
      have hne : i.val ≠ j.val := fun h ↦ hi (Fin.ext h)
      have hiff : (i.val < j.val) ↔ (i.val < j.val + 1) := by omega
      simp [hiff]
  rw [hupd] at hpi
  have hstep :
      (ProbComp.eval (OracleComp.pi fun i ↦ paillierEncrypt N (hybridVec N v₀ v₁ j.val i))).bind
        (fun cs ↦ (ProbComp.eval (paillierEncrypt N (v₁ j))).bind
          (fun ch ↦ ProbComp.eval (D (Function.update cs j ch)))) =
      ((PMF.pi fun i ↦ ProbComp.eval (paillierEncrypt N (hybridVec N v₀ v₁ j.val i))).bind
        (fun cs ↦ (ProbComp.eval (paillierEncrypt N (v₁ j))).map
          (fun ch ↦ Function.update cs j ch))).bind
        (fun vec ↦ ProbComp.eval (D vec)) := by
    rw [ProbComp.eval_pi, PMF.bind_bind]
    congr 1 with cs
    rw [PMF.bind_map]
    rfl
  rw [hstep, hpi, ← ProbComp.eval_pi]

/-- Multi-ciphertext Paillier CPA hybrid bound: the distinguishing advantage between fresh
encryptions of `v₀` and `v₁` is at most the sum of the `k` single-ciphertext CPA advantages of
`paillierVecStepAdv`. -/
theorem paillierEncryptVec_advantage_le_sum_cpa {k : ℕ} (v₀ v₁ : Fin k → ZMod N)
    (D : (Fin k → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    Experiment.advantage (paillierEncryptVec N v₀ >>= D) (paillierEncryptVec N v₁ >>= D) ≤
      ∑ j : Fin k, paillierCPAAdvantage N (paillierVecStepAdv N v₀ v₁ D j) := by
  have hprefix : ∀ (s : ℕ) (hs : s ≤ k),
      Experiment.advantage (paillierEncryptVec N v₀ >>= D)
          (paillierEncryptVec N (hybridVec N v₀ v₁ s) >>= D) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < s),
          paillierCPAAdvantage N (paillierVecStepAdv N v₀ v₁ D j) := by
    intro s
    induction s with
    | zero =>
      intro _
      have h0 : hybridVec N v₀ v₁ 0 = v₀ := by
        funext i
        simp [hybridVec]
      rw [h0]
      simp [Experiment.advantage]
    | succ s ih =>
      intro hs
      let j₀ : Fin k := ⟨s, Nat.lt_of_succ_le hs⟩
      have htri := Game.advantage_triangle
        (ProbComp.eval (paillierEncryptVec N v₀ >>= D))
        (ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ s) >>= D))
        (ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ (s + 1)) >>= D))
      have hstep :
          Game.advantage
            (ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ s) >>= D))
            (ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ (s + 1)) >>= D)) =
          paillierCPAAdvantage N (paillierVecStepAdv N v₀ v₁ D j₀) := by
        rw [paillierCPAAdvantage, Experiment.advantage,
          eval_paillierCPAExperiment_stepAdv_false, eval_paillierCPAExperiment_stepAdv_true]
      have hfilt :
          Finset.univ.filter (fun j : Fin k ↦ j.val < s + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin k ↦ j.val < s)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]
        omega
      have hnotmem : j₀ ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < s) := by
        simp [j₀]
      rw [hfilt, Finset.sum_insert hnotmem]
      calc
        Experiment.advantage (paillierEncryptVec N v₀ >>= D)
            (paillierEncryptVec N (hybridVec N v₀ v₁ (s + 1)) >>= D)
          ≤ Game.advantage (ProbComp.eval (paillierEncryptVec N v₀ >>= D))
              (ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ s) >>= D)) +
            Game.advantage (ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ s) >>= D))
              (ProbComp.eval (paillierEncryptVec N (hybridVec N v₀ v₁ (s + 1)) >>= D)) := htri
        _ ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < s),
              paillierCPAAdvantage N (paillierVecStepAdv N v₀ v₁ D j)) +
            paillierCPAAdvantage N (paillierVecStepAdv N v₀ v₁ D j₀) :=
            add_le_add (ih (Nat.le_of_succ_le hs)) hstep.le
        _ = paillierCPAAdvantage N (paillierVecStepAdv N v₀ v₁ D j₀) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < s),
              paillierCPAAdvantage N (paillierVecStepAdv N v₀ v₁ D j) := add_comm _ _
  have hk : hybridVec N v₀ v₁ k = v₁ := by
    funext i
    simp [hybridVec, i.isLt]
  have hfilt_all : Finset.univ.filter (fun j : Fin k ↦ j.val < k) = Finset.univ := by
    ext j
    simp
  simpa [hk, hfilt_all] using hprefix k le_rfl

/-- Multi-ciphertext Paillier DCR hybrid bound: the distinguishing advantage between fresh
encryptions of `v₀` and `v₁` is at most the sum of `2k` explicit DCR advantages at modulus `N`. -/
theorem paillierEncryptVec_advantage_le_sum_dcr {k : ℕ} (v₀ v₁ : Fin k → ZMod N)
    (D : (Fin k → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    Experiment.advantage (paillierEncryptVec N v₀ >>= D) (paillierEncryptVec N v₁ >>= D) ≤
      ∑ j : Fin k,
        (dcrAdvantage N (paillierToDCR N (paillierVecStepAdv N v₀ v₁ D j) false) +
         dcrAdvantage N (paillierToDCR N (paillierVecStepAdv N v₀ v₁ D j) true)) :=
  (paillierEncryptVec_advantage_le_sum_cpa N v₀ v₁ D).trans
    (Finset.sum_le_sum fun _ _ ↦ paillierCPAAdvantage_le_dcrAdvantage _)

end MultiCiphertextHybrid

end Papers.arxiv_1901_09281
