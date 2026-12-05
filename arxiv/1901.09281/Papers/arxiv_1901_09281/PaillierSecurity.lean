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

public import Papers.arxiv_1901_09281.HybridSecurity
import CslibFrontier.Crypto.Game
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plain-Model Real-Paillier Security Reduction, Integer Smudging, and Non-Vacuity Witnesses

This module completes the cryptographic security analysis and non-vacuity verification of Mohamed
Nassar, *"A Practical Scheme for Two-Party Private Linear Least Squares"* (`arXiv:1901.09281`,
Sections IV–V):

* **Plain-Model Real-Paillier One-Step Protocol (`main.tex:263-278`)**: Formalizes the first
  iteration (Setup + Round 0) directly as a zero-oracle `Cslib.Crypto.Protocols.MPC.Protocol 2
  noOracleSpec` exchanging genuine Paillier ciphertexts in `(ZMod (N ^ 2))ˣ` via
  `Cslib.Crypto.paillierEncrypt` and `Cslib.Crypto.paillierDecrypt`:
  * **Completeness (`paillierOneStepProtocol_complete`)**: whenever `N.Coprime N.totient`, both
    Bob and Alice output `gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ 1` with probability `1`.
  * **Perfect Privacy Against Corrupted Bob (`paillierOneStepProtocol_bob_perfect`,
    `paillierOneStepProtocol_bob_advantage_eq_zero`)**: explicit simulator `paillierOneStepBobSim`
    matching Bob's real joint distribution identically (advantage `0`), proved via Paillier
    ciphertext re-randomization (`eval_encVecAdd_paillierEncryptVec`).
  * **Concrete Computational Privacy Against Corrupted Alice
    (`paillierOneStepProtocol_alice_advantage_le_cpa`,
    `paillierOneStepProtocol_alice_advantage_le_dcr`)**: explicit simulator
    `paillierOneStepAliceSim` encrypting zeros under Bob's public key `N`, bounding Alice's
    `semiHonestAdvantage` by `n² + n` single-ciphertext `paillierCPAAdvantage N` terms and hence
    by `2 (n² + n)` `dcrAdvantage N` terms.
* **Additive Integer Smudging Lemma (`additive_smudging_advantage_le`)**: For uniform integer
  masking `r ∈ Fin L` and shift `x : ℕ`, proves total-variation / distinguishing advantage
  `≤ x / L`, explaining statistical hiding across distinct Paillier moduli `N_A ≠ N_B` in Figure 4.
* **Unconditional Non-Degenerate Non-Vacuity Witnesses**: Concrete intended-domain instances
  verifying joint satisfiability of all hypotheses in `LeastSquares`, `PaillierOps`,
  `ProtocolAlgebra`, `HybridSecurity`, and `PaillierSecurity` (including a `4 × 2` full-column-rank
  partitioned design matrix and genuine Paillier moduli `N_B = 35 = 5 · 7` and
  `N_A = 143 = 11 · 13`).

## Main definitions

* `Papers.arxiv_1901_09281.paillierOneStepProtocol`: plain-model real-Paillier 1-step protocol.
* `Papers.arxiv_1901_09281.paillierOneStepBobSim`,
  `Papers.arxiv_1901_09281.paillierOneStepAliceSim`: explicit simulators for Bob and Alice.
* `Papers.arxiv_1901_09281.matVecEquiv`: explicit bijection packing an `n × n` matrix and an
  `n`-vector into `Fin (n * n + n)`.

## Main results

* `Papers.arxiv_1901_09281.paillierOneStepProtocol_complete`: exact completeness under
  `N.Coprime N.totient`.
* `Papers.arxiv_1901_09281.paillierOneStepProtocol_bob_perfect`,
  `Papers.arxiv_1901_09281.paillierOneStepProtocol_bob_advantage_eq_zero`: perfect privacy
  against corrupted Bob.
* `Papers.arxiv_1901_09281.paillierOneStepProtocol_alice_advantage_le_cpa`,
  `Papers.arxiv_1901_09281.paillierOneStepProtocol_alice_advantage_le_dcr`: concrete CPA and
  DCR security bounds against corrupted Alice.
* `Papers.arxiv_1901_09281.additive_smudging_advantage_le`: integer smudging bound `x / L`.
* `Papers.arxiv_1901_09281.nonvacuity_leastSquares_gd_and_protocol`,
  `Papers.arxiv_1901_09281.nonvacuity_paillier_and_hybrid`: unconditional non-degenerate
  witnesses.
-/

public section

namespace Papers.arxiv_1901_09281

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Crypto.Protocols.MPC Cslib.Probability Matrix
open scoped NNReal

/-! ### Explicit-Coin Paillier Encryption Helpers -/

section ExplicitCoinPaillier

variable (N : ℕ) [NeZero N]

/-- Deterministic Paillier encryption with explicit unit randomness `r : (ZMod N)ˣ`. -/
def paillierEncWithCoin (m : ZMod N) (r : (ZMod N)ˣ) : (ZMod (N ^ 2))ˣ :=
  oneAddPowHom N (.ofAdd m) * powSelfHom N r

/-- Entrywise vector Paillier encryption with explicit unit randomness. -/
def paillierEncVecWithCoins {n : ℕ} (v : Fin n → ZMod N) (r : Fin n → (ZMod N)ˣ) :
    Fin n → (ZMod (N ^ 2))ˣ :=
  fun i ↦ paillierEncWithCoin N (v i) (r i)

/-- Entrywise matrix Paillier encryption with explicit unit randomness. -/
def paillierEncMatWithCoins {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod N))
    (R : Matrix (Fin m) (Fin n) (ZMod N)ˣ) : Matrix (Fin m) (Fin n) (ZMod (N ^ 2))ˣ :=
  fun i j ↦ paillierEncWithCoin N (M i j) (R i j)

/-- Explicit-coin vector encryption always lies in the support of `paillierEncryptVec`. -/
theorem paillierEncVecWithCoins_mem_support {n : ℕ} (v : Fin n → ZMod N)
    (r : Fin n → (ZMod N)ˣ) :
    paillierEncVecWithCoins N v r ∈ (ProbComp.eval (paillierEncryptVec N v)).support := by
  rw [mem_support_paillierEncryptVec_iff]
  intro i
  rw [mem_support_paillierEncrypt]
  exact ⟨r i, rfl⟩

/-- Explicit-coin matrix encryption always lies in the support of `paillierEncryptMat`. -/
theorem paillierEncMatWithCoins_mem_support {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod N))
    (R : Matrix (Fin m) (Fin n) (ZMod N)ˣ) :
    paillierEncMatWithCoins N M R ∈ (ProbComp.eval (paillierEncryptMat N M)).support := by
  rw [mem_support_paillierEncryptMat_iff]
  intro i j
  rw [mem_support_paillierEncrypt]
  exact ⟨R i j, rfl⟩

/-- Drawing uniform unit coins and applying `paillierEncVecWithCoins` gives `paillierEncryptVec`. -/
theorem eval_map_paillierEncVecWithCoins {n : ℕ} (v : Fin n → ZMod N) :
    (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map (paillierEncVecWithCoins N v) =
      ProbComp.eval (paillierEncryptVec N v) :=
  (eval_paillierEncryptVec_eq_map_uniform N v).symm

/-- Explicit bijection packing an `n × n` matrix and an `n`-vector into `Fin (n * n + n)`. -/
def matVecEquiv (n : ℕ) {α : Type*} :
    (Matrix (Fin n) (Fin n) α × (Fin n → α)) ≃ (Fin (n * n + n) → α) :=
  let idxEquiv : (Fin n × Fin n) ⊕ Fin n ≃ Fin (n * n + n) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin n))).trans finSumFinEquiv
  { toFun := fun p k ↦
      match idxEquiv.symm k with
      | .inl (i, j) => p.1 i j
      | .inr i => p.2 i
    invFun := fun f ↦
      (fun i j ↦ f (idxEquiv (.inl (i, j))), fun i ↦ f (idxEquiv (.inr i)))
    left_inv := fun ⟨M, v⟩ ↦ by
      ext i j <;> simp [idxEquiv]
    right_inv := fun f ↦ by
      funext k
      cases h : idxEquiv.symm k with
      | inl ij =>
          rcases ij with ⟨i, j⟩
          have hk : idxEquiv (.inl (i, j)) = k := by
            rw [← h, Equiv.apply_symm_apply]
          dsimp only
          rw [h]
          exact congrArg f hk
      | inr i =>
          have hk : idxEquiv (.inr i) = k := by
            rw [← h, Equiv.apply_symm_apply]
          dsimp only
          rw [h]
          exact congrArg f hk }

/-- Encrypting `(M, v)` with uniform unit coins matches pushing `paillierEncryptVec` through
`(matVecEquiv n).symm`. -/
theorem eval_map_paillierEncMatVec {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod N))
    (v : Fin n → ZMod N) :
    ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod N)ˣ)).bind fun R ↦
      (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map fun r ↦
        (paillierEncMatWithCoins N M R, paillierEncVecWithCoins N v r)) =
      (ProbComp.eval (paillierEncryptVec N (matVecEquiv n (M, v)))).map (matVecEquiv n).symm := by
  rw [← eval_map_paillierEncVecWithCoins, PMF.map_comp]
  have hprod :
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod N)ˣ)).bind fun R ↦
        (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map fun r ↦
          (paillierEncMatWithCoins N M R, paillierEncVecWithCoins N v r)) =
      (PMF.uniformOfFintype (Fin (n * n + n) → (ZMod N)ˣ)).map fun u ↦
        (matVecEquiv n).symm (paillierEncVecWithCoins N (matVecEquiv n (M, v)) u) := by
    have hsplit :
        ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod N)ˣ)).bind fun R ↦
          (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map fun r ↦
            (paillierEncMatWithCoins N M R, paillierEncVecWithCoins N v r)) =
        (PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod N)ˣ × (Fin n → (ZMod N)ˣ))).map
          fun p ↦ (paillierEncMatWithCoins N M p.1, paillierEncVecWithCoins N v p.2) := by
      have h := PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.refl (Matrix (Fin n) (Fin n) (ZMod N)ˣ × (Fin n → (ZMod N)ˣ)))
        (fun p ↦ PMF.pure (paillierEncMatWithCoins N M p.1, paillierEncVecWithCoins N v p.2))
      dsimp only [Equiv.refl_apply] at h
      rw [← PMF.bind_pure_comp]
      dsimp only [Function.comp_def]
      rw [← h]
      rfl
    rw [hsplit]
    relabel_uniform (matVecEquiv n (α := (ZMod N)ˣ)) with u
    have hcomm : ∀ p : Matrix (Fin n) (Fin n) (ZMod N)ˣ × (Fin n → (ZMod N)ˣ),
        (paillierEncMatWithCoins N M p.1, paillierEncVecWithCoins N v p.2) =
          (matVecEquiv n).symm
            (paillierEncVecWithCoins N (matVecEquiv n (M, v)) (matVecEquiv n p)) := by
      intro ⟨R, r⟩
      apply Prod.ext
      · ext i j
        simp [matVecEquiv, paillierEncMatWithCoins, paillierEncVecWithCoins]
      · funext i
        simp [matVecEquiv, paillierEncVecWithCoins]
    exact hcomm _
  exact hprod

end ExplicitCoinPaillier

/-! ### Plain-Model Real-Paillier One-Step Protocol (`main.tex:263-278`) -/

section RealPaillierProtocol

variable (N n : ℕ) [NeZero N]

/-- Bob's coins in the plain-model real-Paillier 1-step protocol: Paillier encryption coins for
`A₁` and `b₁` plus additive mask `R_0^B`. -/
@[ext] structure PaillierBobCoins (N n : ℕ) where
  /-- Paillier unit randomness for `E_B(A₁)`. -/
  rMat : Matrix (Fin n) (Fin n) (ZMod N)ˣ
  /-- Paillier unit randomness for `E_B(b₁)`. -/
  rVec : Fin n → (ZMod N)ˣ
  /-- Additive random mask `R_0^B` (`main.tex:275`). -/
  rB0 : Fin n → ZMod N

/-- Alice's coins in the plain-model real-Paillier 1-step protocol: Paillier encryption coins for
`A₂`, `b₂`, and `R_0^A` plus additive mask `R_0^A`. -/
@[ext] structure PaillierAliceCoins (N n : ℕ) where
  /-- Paillier unit randomness for `E_B(A₂)`. -/
  rMat : Matrix (Fin n) (Fin n) (ZMod N)ˣ
  /-- Paillier unit randomness for `E_B(b₂)`. -/
  rVec : Fin n → (ZMod N)ˣ
  /-- Paillier unit randomness for `E_B(R_0^A)`. -/
  rMaskEnc : Fin n → (ZMod N)ˣ
  /-- Additive random mask `R_0^A` (`main.tex:268`). -/
  rA0 : Fin n → ZMod N

/-- Equivalence between `PaillierBobCoins N n` and its tuple of fields. -/
def paillierBobCoinsEquiv (N n : ℕ) :
    PaillierBobCoins N n ≃
      Matrix (Fin n) (Fin n) (ZMod N)ˣ × (Fin n → (ZMod N)ˣ) × (Fin n → ZMod N) where
  toFun c := (c.rMat, c.rVec, c.rB0)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `PaillierAliceCoins N n` and its tuple of fields. -/
def paillierAliceCoinsEquiv (N n : ℕ) :
    PaillierAliceCoins N n ≃
      (Matrix (Fin n) (Fin n) (ZMod N)ˣ × (Fin n → (ZMod N)ˣ)) ×
        ((Fin n → (ZMod N)ˣ) × (Fin n → ZMod N)) where
  toFun c := ((c.rMat, c.rVec), (c.rMaskEnc, c.rA0))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePaillierBobCoins : Fintype (PaillierBobCoins N n) :=
  Fintype.ofEquiv _ (paillierBobCoinsEquiv N n).symm

instance instFintypePaillierAliceCoins : Fintype (PaillierAliceCoins N n) :=
  Fintype.ofEquiv _ (paillierAliceCoinsEquiv N n).symm

instance instNonemptyPaillierBobCoins : Nonempty (PaillierBobCoins N n) :=
  ⟨⟨fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩⟩

instance instNonemptyPaillierAliceCoins : Nonempty (PaillierAliceCoins N n) :=
  ⟨⟨fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩⟩

/-- Coin family for `paillierOneStepProtocol`. -/
@[expose, reducible] def PaillierOneStepCoins (N n : ℕ) : Fin 2 → Type :=
  twoPartyTy (PaillierBobCoins N n) (PaillierAliceCoins N n)

/-- Plain-model schedule (zero ideal oracles) for the real-Paillier 1-step protocol
(`main.tex:264-278, 343`). -/
@[expose, reducible] def paillierOneStepSchedule : Schedule 2 noOracleSpec :=
  [ .message bob alice (Matrix (Fin n) (Fin n) (ZMod (N ^ 2))ˣ × (Fin n → (ZMod (N ^ 2))ˣ)),
    .message alice bob (Fin n → (ZMod (N ^ 2))ˣ),
    .message bob alice (Fin n → ZMod N),
    .message bob alice (Fin n → ZMod N),
    .message alice bob (Fin n → ZMod N) ]

/-- Plain-model real-Paillier 1-step protocol (`main.tex:263-278, 343`): Bob encrypts `(A₁, b₁)`
under `N`, Alice homomorphically computes `E_B((A₁ + A₂) θ₀ - (b₁ + b₂) + R_0^A)`, Bob decrypts
with `φ(N)`, updates `θ₀ - η u₀ + R_0^B`, reveals `R_0^B`, and Alice shares `θ₁`. -/
noncomputable def paillierOneStepProtocol (η : ZMod N) (θ₀ : Fin n → ZMod N) :
    Protocol 2 noOracleSpec (paillierOneStepSchedule N n) (PlsIn N n)
      (PaillierOneStepCoins N n) (PlsOut N n) where
  sampleCoins := twoPartyFun (P := fun i ↦ ProbComp (PaillierOneStepCoins N n i))
    (ProbComp.uniform (PaillierBobCoins N n)) (ProbComp.uniform (PaillierAliceCoins N n))
  steps :=
    .message (sender := bob) (receiver := alice)
      (fun st ↦ (paillierEncMatWithCoins N st.1.1 st.2.rMat,
        paillierEncVecWithCoins N st.1.2 st.2.rVec))
      (.message (sender := alice) (receiver := bob)
        (fun st ↦
          let (C_A1, c_b1) := st.2 rfl
          let C_A2 := paillierEncMatWithCoins N st.1.1.1 st.1.2.rMat
          let c_b2 := paillierEncVecWithCoins N st.1.1.2 st.1.2.rVec
          let c_mask := paillierEncVecWithCoins N st.1.2.rA0 st.1.2.rMaskEnc
          let C_sum := encMatAdd C_A1 C_A2
          let c_bsum := encVecAdd c_b1 c_b2
          encVecAdd (encVecSub (encMatMulVec C_sum θ₀) c_bsum) c_mask)
        (.message (sender := bob) (receiver := alice)
          (fun st ↦
            let u₀ := paillierDecryptVec N N.totient (st.2 rfl)
            (θ₀ - η • u₀) + st.1.1.2.rB0)
          (.message (sender := bob) (receiver := alice)
            (fun st ↦ st.1.1.1.2.rB0)
            (.message (sender := alice) (receiver := bob)
              (fun st ↦
                let m₁ := st.1.2 rfl
                let rB0 := st.2 rfl
                let rA0 := st.1.1.1.1.2.rA0
                (m₁ + η • rA0) - rB0)
              (.done fun i st ↦
                match i with
                | ⟨0, _⟩ => st.2 rfl
                | ⟨1, _⟩ =>
                    let m₁ := st.1.1.2 rfl
                    let rB0 := st.1.2 rfl
                    let rA0 := st.1.1.1.1.1.2.rA0
                    (m₁ + η • rA0) - rB0)))))

/-- Received transcript builder for `paillierOneStepSchedule`. -/
private def mkPaillierRecv
    (ctBob : Matrix (Fin n) (Fin n) (ZMod (N ^ 2))ˣ × (Fin n → (ZMod (N ^ 2))ˣ))
    (ctAlice : Fin n → (ZMod (N ^ 2))ˣ) (m₁ rB0 out : Fin n → ZMod N) (i : Fin 2) :
    (paillierOneStepSchedule N n).Received i :=
  (Round.deliverMessage ctBob i,
    (Round.deliverMessage ctAlice i,
      (Round.deliverMessage m₁ i,
        (Round.deliverMessage rB0 i,
          (Round.deliverMessage out i, ())))))

/-- Alice's homomorphic ciphertext computed in round 2 of `paillierOneStepProtocol`. -/
private def realAliceCt (θ₀ : Fin n → ZMod N) (x : (i : Fin 2) → PlsIn N n i)
    (rB : PaillierBobCoins N n) (rA : PaillierAliceCoins N n) : Fin n → (ZMod (N ^ 2))ˣ :=
  let C_sum := encMatAdd (paillierEncMatWithCoins N (x bob).1 rB.rMat)
    (paillierEncMatWithCoins N (x alice).1 rA.rMat)
  let c_bsum := encVecAdd (paillierEncVecWithCoins N (x bob).2 rB.rVec)
    (paillierEncVecWithCoins N (x alice).2 rA.rVec)
  let c_mask := paillierEncVecWithCoins N rA.rA0 rA.rMaskEnc
  encVecAdd (encVecSub (encMatMulVec C_sum θ₀) c_bsum) c_mask

/-- Decryption of Alice's homomorphic ciphertext equals `(A₁ + A₂) θ₀ - (b₁ + b₂) + R_0^A`. -/
private theorem paillierDecryptVec_realAliceCt (hcop : N.Coprime N.totient) (θ₀ : Fin n → ZMod N)
    (x : (i : Fin 2) → PlsIn N n i) (rB : PaillierBobCoins N n) (rA : PaillierAliceCoins N n) :
    paillierDecryptVec N N.totient (realAliceCt N n θ₀ x rB rA) =
      ((x bob).1 + (x alice).1) *ᵥ θ₀ - ((x bob).2 + (x alice).2) + rA.rA0 := by
  have hC1 := paillierEncMatWithCoins_mem_support N (x bob).1 rB.rMat
  have hC2 := paillierEncMatWithCoins_mem_support N (x alice).1 rA.rMat
  have hb1 := paillierEncVecWithCoins_mem_support N (x bob).2 rB.rVec
  have hb2 := paillierEncVecWithCoins_mem_support N (x alice).2 rA.rVec
  have hm := paillierEncVecWithCoins_mem_support N rA.rA0 rA.rMaskEnc
  exact paillierDecryptVec_encVecAdd hcop
    (encVecSub_mem_support (encMatMulVec_mem_support (encMatAdd_mem_support hC1 hC2) θ₀)
      (encVecAdd_mem_support hb1 hb2))
    hm

/-- Helper expressing coin sampling of `paillierOneStepProtocol`. -/
private theorem eval_sampleCoins_paillierOneStep (η : ZMod N) (θ₀ : Fin n → ZMod N) :
    ProbComp.eval (OracleComp.pi (paillierOneStepProtocol N n η θ₀).sampleCoins) =
      (PMF.uniformOfFintype (PaillierBobCoins N n)).bind fun rB ↦
        (PMF.uniformOfFintype (PaillierAliceCoins N n)).map fun rA ↦
          twoPartyFun (P := PaillierOneStepCoins N n) rB rA := by
  have h := eval_pi_twoPartyCoins (ProbComp.uniform (PaillierBobCoins N n))
    (ProbComp.uniform (PaillierAliceCoins N n))
  simpa only [paillierOneStepProtocol, ProbComp.eval_uniform] using h

/-- Exact deterministic evaluation of `(paillierOneStepProtocol ...).steps`. -/
private theorem evalWith_paillierOneStep_steps (hcop : N.Coprime N.totient) (η : ZMod N)
    (θ₀ : Fin n → ZMod N) (x : (i : Fin 2) → PlsIn N n i)
    (rB : PaillierBobCoins N n) (rA : PaillierAliceCoins N n) :
    let ctBob := (paillierEncMatWithCoins N (x bob).1 rB.rMat,
      paillierEncVecWithCoins N (x bob).2 rB.rVec)
    let ctAlice := realAliceCt N n θ₀ x rB rA
    let out := plsFunctionality N n η θ₀ 0 x bob
    let m₁ := out - η • rA.rA0 + rB.rB0
    let recv := mkPaillierRecv N n ctBob ctAlice m₁ rB.rB0 out
    (paillierOneStepProtocol N n η θ₀).steps.evalWith noOracleWorld
        (fun i ↦ (x i, twoPartyFun (P := PaillierOneStepCoins N n) rB rA i)) =
      PMF.pure recv ∧
    ∀ i : Fin 2,
      (paillierOneStepProtocol N n η θ₀).steps.outputAt i
          (x i, twoPartyFun (P := PaillierOneStepCoins N n) rB rA i) (recv i) =
        out := by
  dsimp only
  have hdec := paillierDecryptVec_realAliceCt N n hcop θ₀ x rB rA
  have hm₁ :
      (θ₀ - η • (((x bob).1 + (x alice).1) *ᵥ θ₀ - ((x bob).2 + (x alice).2) + rA.rA0)) + rB.rB0 =
        plsFunctionality N n η θ₀ 0 x bob - η • rA.rA0 + rB.rB0 := by
    have h0 := roundZeroStep_invariant (x bob).1 (x alice).1 (x bob).2 (x alice).2 η θ₀ rA.rA0
      rB.rB0
    dsimp only at h0
    rw [roundZeroStep_bobMaskedTheta] at h0
    rw [h0.1]
    rfl
  have hout :
      ((plsFunctionality N n η θ₀ 0 x bob - η • rA.rA0 + rB.rB0) + η • rA.rA0) - rB.rB0 =
        plsFunctionality N n η θ₀ 0 x bob := by
    abel
  constructor
  · simp only [paillierOneStepProtocol, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map,
      Round.deliverMessage_apply]
    congr 1
    funext i
    change (Round.deliverMessage (paillierEncMatWithCoins N (x bob).1 rB.rMat,
        paillierEncVecWithCoins N (x bob).2 rB.rVec) i,
      (Round.deliverMessage (realAliceCt N n θ₀ x rB rA) i,
        (Round.deliverMessage ((θ₀ - η • paillierDecryptVec N N.totient
            (realAliceCt N n θ₀ x rB rA)) + rB.rB0) i,
          (Round.deliverMessage rB.rB0 i,
            (Round.deliverMessage (((θ₀ - η • paillierDecryptVec N N.totient
              (realAliceCt N n θ₀ x rB rA)) + rB.rB0 + η • rA.rA0) - rB.rB0) i, ()))))) = _
    rw [hdec, hm₁, hout]
    rfl
  · intro i
    fin_cases i
    · rfl
    · simp only [paillierOneStepProtocol, Steps.outputAt, mkPaillierRecv,
        Round.deliverMessage_apply, hout]

/-- **Completeness of the plain-model real-Paillier 1-step protocol** (`main.tex:178, 263-278`):
whenever `N.Coprime N.totient`, every supported execution outputs
`gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ 1` for both Bob and Alice. -/
theorem paillierOneStepProtocol_complete (hcop : N.Coprime N.totient) (η : ZMod N)
    (θ₀ : Fin n → ZMod N) :
    TwoPartyComplete (paillierOneStepProtocol N n η θ₀) noOracleWorld
      (plsFunctionality N n η θ₀ 0) := by
  intro x res hres
  rw [Protocol.evalWith_eq, eval_sampleCoins_paillierOneStep, PMF.bind_bind] at hres
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
  obtain ⟨rB, _, _, ⟨rA, _, rfl⟩, recv, hrecv, rfl⟩ := hres
  obtain ⟨heval, hout⟩ := evalWith_paillierOneStep_steps N n hcop η θ₀ x rB rA
  rw [heval, PMF.mem_support_pure_iff] at hrecv
  subst hrecv
  funext i
  exact hout i

/-- Simulator for corrupted Bob (`I = {bob}`) in the plain-model real-Paillier 1-step protocol:
draws Bob's coins `rB`, samples a uniform plaintext vector `u₀`, encrypts `u₀` freshly under `N`,
and sets the final message to Bob's output `outB`. -/
noncomputable def paillierOneStepBobSim :
    CoalitionSimulator (paillierOneStepSchedule N n) (PlsIn N n) (PaillierOneStepCoins N n)
      (PlsOut N n) {bob} :=
  fun xI yI ↦ do
    let rB ← ProbComp.uniform (PaillierBobCoins N n)
    let u₀ ← ProbComp.uniform (Fin n → ZMod N)
    let ctAlice ← paillierEncryptVec N u₀
    let v : PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) bob :=
      ⟨xI ⟨bob, Finset.mem_singleton_self bob⟩, rB,
        mkPaillierRecv N n (Matrix.of fun _ _ ↦ 1, fun _ ↦ 1) ctAlice 0 0
          (yI ⟨bob, Finset.mem_singleton_self bob⟩) bob⟩
    return singletonView v

/-- **Perfect semi-honest privacy against corrupted Bob in the plain-model real-Paillier protocol**
(`main.tex:268-271, 336`): via Paillier ciphertext re-randomization
(`eval_encVecAdd_paillierEncryptVec`) and uniform masking `R_0^A`, Bob's real joint distribution
equals the ideal joint distribution of `paillierOneStepBobSim` identically. -/
theorem paillierOneStepProtocol_bob_perfect (hcop : N.Coprime N.totient) (η : ZMod N)
    (θ₀ : Fin n → ZMod N) (x : (i : Fin 2) → PlsIn N n i) :
    ProbComp.eval (idealJoint (Functionality.ofDeterministic (plsFunctionality N n η θ₀ 0))
        {bob} (paillierOneStepBobSim N n) x) =
      (paillierOneStepProtocol N n η θ₀).realJoint noOracleWorld {bob} x := by
  have hba : bob ≠ alice := by decide
  let dummyBobCt : Matrix (Fin n) (Fin n) (ZMod (N ^ 2))ˣ × (Fin n → (ZMod (N ^ 2))ˣ) :=
    (Matrix.of fun _ _ ↦ 1, fun _ ↦ 1)
  have hbobRecv : ∀ ctBob ctAlice m₁ rB0 out,
      mkPaillierRecv N n ctBob ctAlice m₁ rB0 out bob =
        mkPaillierRecv N n dummyBobCt ctAlice 0 0 out bob := by
    intro ctBob ctAlice m₁ rB0 out
    refine Prod.ext (Round.received_message_eq_of_ne hba _ _) (Prod.ext rfl
      (Prod.ext (Round.received_message_eq_of_ne hba _ _)
        (Prod.ext (Round.received_message_eq_of_ne hba _ _) rfl)))
  simp only [idealJoint, Functionality.ofDeterministic, pure_bind, bind_pure_comp,
    ProbComp.eval_map, paillierOneStepBobSim, ProbComp.eval_bind, ProbComp.eval_uniform]
  dsimp only [Finset.restrict]
  rw [Protocol.realJoint, Protocol.evalWith_eq, eval_sampleCoins_paillierOneStep, PMF.bind_bind,
    PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1
  funext rB
  have hreal_rA : ∀ rA : PaillierAliceCoins N n,
      PMF.map
          (fun recv ↦
            let views : (i : Fin 2) →
              PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) i :=
              fun i ↦ ⟨x i, twoPartyFun (P := PaillierOneStepCoins N n) rB rA i,
                recv i⟩
            (Prod.map ({bob} : Finset (Fin 2)).restrict id)
              (views, fun i ↦ (paillierOneStepProtocol N n η θ₀).outputOfView i (views i)))
          ((paillierOneStepProtocol N n η θ₀).steps.evalWith noOracleWorld
            (fun i ↦ (x i, twoPartyFun (P := PaillierOneStepCoins N n) rB rA i))) =
        PMF.pure
          (singletonView
              (⟨x bob, rB,
                mkPaillierRecv N n dummyBobCt (realAliceCt N n θ₀ x rB rA) 0 0
                  (plsFunctionality N n η θ₀ 0 x bob) bob⟩ :
                PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) bob),
            plsFunctionality N n η θ₀ 0 x) := by
    intro rA
    obtain ⟨heval, hout⟩ := evalWith_paillierOneStep_steps N n hcop η θ₀ x rB rA
    rw [heval, PMF.pure_map]
    congr 1
    rw [Prod.map_apply]
    refine congrArg₂ Prod.mk ?_ (funext hout)
    rw [restrict_singleton]
    exact congrArg singletonView (PartyView.ext rfl rfl (hbobRecv _ _ _ _ _))
  have hreal_bind :
      (PMF.uniformOfFintype (PaillierAliceCoins N n)).bind (fun rA ↦
        PMF.map
          (fun recv ↦
            let views : (i : Fin 2) →
              PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) i :=
              fun i ↦ ⟨x i, twoPartyFun (P := PaillierOneStepCoins N n) rB rA i,
                recv i⟩
            (Prod.map ({bob} : Finset (Fin 2)).restrict id)
              (views, fun i ↦ (paillierOneStepProtocol N n η θ₀).outputOfView i (views i)))
          ((paillierOneStepProtocol N n η θ₀).steps.evalWith noOracleWorld
            (fun i ↦ (x i, twoPartyFun (P := PaillierOneStepCoins N n) rB rA i)))) =
      (PMF.uniformOfFintype (PaillierAliceCoins N n)).map fun rA ↦
        (singletonView
            (⟨x bob, rB,
              mkPaillierRecv N n dummyBobCt (realAliceCt N n θ₀ x rB rA) 0 0
                (plsFunctionality N n η θ₀ 0 x bob) bob⟩ :
              PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) bob),
          plsFunctionality N n η θ₀ 0 x) := by
    rw [← PMF.bind_pure_comp]
    congr 1
    funext rA
    exact hreal_rA rA
  rw [hreal_bind]
  -- Factor `PaillierAliceCoins` into `(rMat, rVec)` and `(rMaskEnc, rA0)` and re-randomize.
  let mkOut : (Fin n → (ZMod (N ^ 2))ˣ) →
      ((i : ({bob} : Finset (Fin 2))) →
        PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) i) ×
      ((i : Fin 2) → PlsOut N n i) := fun ct ↦
    (singletonView
        (⟨x bob, rB,
          mkPaillierRecv N n dummyBobCt ct 0 0
            (plsFunctionality N n η θ₀ 0 x bob) bob⟩ :
          PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) bob),
      plsFunctionality N n η θ₀ 0 x)
  have hrhs_split :
      (PMF.uniformOfFintype (PaillierAliceCoins N n)).map (fun rA ↦
        mkOut (realAliceCt N n θ₀ x rB rA)) =
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod N)ˣ × (Fin n → (ZMod N)ˣ))).bind
        fun p₁ ↦
          (PMF.uniformOfFintype (Fin n → ZMod N)).bind fun rA0 ↦
            (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map fun rMaskEnc ↦
              mkOut (realAliceCt N n θ₀ x rB ⟨p₁.1, p₁.2, rMaskEnc, rA0⟩) := by
    rw [← PMF.bind_pure_comp]
    dsimp only [Function.comp_def]
    have h1 := PMF.uniformOfFintype_bind_bind_equiv (paillierAliceCoinsEquiv N n).symm
      (fun rA ↦ PMF.pure (mkOut (realAliceCt N n θ₀ x rB rA)))
    dsimp only [paillierAliceCoinsEquiv, Equiv.coe_fn_symm_mk] at h1
    rw [← h1]
    congr 1
    funext p₁
    have h2 := PMF.uniformOfFintype_bind_bind_equiv (Equiv.prodComm (Fin n → ZMod N)
      (Fin n → (ZMod N)ˣ))
      (fun p₂ ↦ PMF.pure (mkOut (realAliceCt N n θ₀ x rB ⟨p₁.1, p₁.2, p₂.1, p₂.2⟩)))
    dsimp only [Equiv.prodComm_apply, Prod.swap] at h2
    rw [← h2]
    rfl
  have hinner : ∀ p₁ : Matrix (Fin n) (Fin n) (ZMod N)ˣ × (Fin n → (ZMod N)ˣ),
      ((PMF.uniformOfFintype (Fin n → ZMod N)).bind fun rA0 ↦
        (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map fun rMaskEnc ↦
          mkOut (realAliceCt N n θ₀ x rB ⟨p₁.1, p₁.2, rMaskEnc, rA0⟩)) =
      (PMF.uniformOfFintype (Fin n → ZMod N)).bind fun u₀ ↦
        (ProbComp.eval (paillierEncryptVec N u₀)).map mkOut := by
    intro p₁
    let baseVec : Fin n → ZMod N := ((x bob).1 + (x alice).1) *ᵥ θ₀ - ((x bob).2 + (x alice).2)
    let baseCt : Fin n → (ZMod (N ^ 2))ˣ :=
      encVecSub
        (encMatMulVec
          (encMatAdd (paillierEncMatWithCoins N (x bob).1 rB.rMat)
            (paillierEncMatWithCoins N (x alice).1 p₁.1))
          θ₀)
        (encVecAdd (paillierEncVecWithCoins N (x bob).2 rB.rVec)
          (paillierEncVecWithCoins N (x alice).2 p₁.2))
    have hbase : baseCt ∈ (ProbComp.eval (paillierEncryptVec N baseVec)).support :=
      encVecSub_mem_support
        (encMatMulVec_mem_support
          (encMatAdd_mem_support
            (paillierEncMatWithCoins_mem_support N (x bob).1 rB.rMat)
            (paillierEncMatWithCoins_mem_support N (x alice).1 p₁.1))
          θ₀)
        (encVecAdd_mem_support
          (paillierEncVecWithCoins_mem_support N (x bob).2 rB.rVec)
          (paillierEncVecWithCoins_mem_support N (x alice).2 p₁.2))
    have hstep : ∀ rA0 : Fin n → ZMod N,
        (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map
            (fun rMaskEnc ↦ mkOut (realAliceCt N n θ₀ x rB ⟨p₁.1, p₁.2, rMaskEnc, rA0⟩)) =
          (ProbComp.eval (paillierEncryptVec N (baseVec + rA0))).map mkOut := by
      intro rA0
      change (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map
          (mkOut ∘ encVecAdd baseCt ∘ paillierEncVecWithCoins N rA0) = _
      rw [← PMF.map_comp, ← PMF.map_comp, eval_map_paillierEncVecWithCoins,
        eval_encVecAdd_paillierEncryptVec hbase rA0]
    simp_rw [hstep]
    relabel_uniform (Equiv.addLeft baseVec) with u₀
  rw [hrhs_split]
  have hdrop :
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod N)ˣ × (Fin n → (ZMod N)ˣ))).bind
        fun p₁ ↦
          (PMF.uniformOfFintype (Fin n → ZMod N)).bind fun rA0 ↦
            (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map fun rMaskEnc ↦
              mkOut (realAliceCt N n θ₀ x rB ⟨p₁.1, p₁.2, rMaskEnc, rA0⟩)) =
      (PMF.uniformOfFintype (Fin n → ZMod N)).bind fun u₀ ↦
        (ProbComp.eval (paillierEncryptVec N u₀)).map mkOut := by
    simp_rw [hinner]
    exact PMF.bind_const _ _
  rw [hdrop]

/-- Zero distinguishing advantage against corrupted Bob in the plain-model real-Paillier protocol.
-/
theorem paillierOneStepProtocol_bob_advantage_eq_zero (hcop : N.Coprime N.totient) (η : ZMod N)
    (θ₀ : Fin n → ZMod N) (x : (i : Fin 2) → PlsIn N n i)
    (D : ((i : ({bob} : Finset (Fin 2))) →
        PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) i) ×
      ((i : Fin 2) → PlsOut N n i) → ProbComp Bool) :
    semiHonestAdvantage (paillierOneStepProtocol N n η θ₀) noOracleWorld
      (Functionality.ofDeterministic (plsFunctionality N n η θ₀ 0)) {bob}
      (paillierOneStepBobSim N n) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
    (paillierOneStepProtocol_bob_perfect N n hcop η θ₀ x) D

/-- Simulator for corrupted Alice (`I = {alice}`) in the plain-model real-Paillier 1-step
protocol: samples Alice's coins `rA`, encrypts zeros `(0, 0)` under Bob's public key `N`, samples
uniform `rB0`, and sets `m₁ = outA - η • rA.rA0 + rB0`. -/
noncomputable def paillierOneStepAliceSim (η : ZMod N) :
    CoalitionSimulator (paillierOneStepSchedule N n) (PlsIn N n) (PaillierOneStepCoins N n)
      (PlsOut N n) {alice} :=
  fun xI yI ↦ do
    let rA ← ProbComp.uniform (PaillierAliceCoins N n)
    let rB0 ← ProbComp.uniform (Fin n → ZMod N)
    let ctZeroVec ← paillierEncryptVec N (0 : Fin (n * n + n) → ZMod N)
    let ctBob := (matVecEquiv n).symm ctZeroVec
    let outA := yI ⟨alice, Finset.mem_singleton_self alice⟩
    let m₁ := outA - η • rA.rA0 + rB0
    let v : PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) alice :=
      ⟨xI ⟨alice, Finset.mem_singleton_self alice⟩, rA,
        mkPaillierRecv N n ctBob (fun _ ↦ 1) m₁ rB0 0 alice⟩
    return singletonView v

/-- Distinguisher wrapper feeding a candidate ciphertext vector of length `n² + n` into Alice's
view and running `D`. -/
noncomputable def aliceCiphertextTest (η : ZMod N) (θ₀ : Fin n → ZMod N)
    (x : (i : Fin 2) → PlsIn N n i)
    (D : ((i : ({alice} : Finset (Fin 2))) →
        PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) i) ×
      ((i : Fin 2) → PlsOut N n i) → ProbComp Bool)
    (ctVec : Fin (n * n + n) → (ZMod (N ^ 2))ˣ) : ProbComp Bool := do
  let rA ← ProbComp.uniform (PaillierAliceCoins N n)
  let rB0 ← ProbComp.uniform (Fin n → ZMod N)
  let ctBob := (matVecEquiv n).symm ctVec
  let out := plsFunctionality N n η θ₀ 0 x
  let m₁ := out alice - η • rA.rA0 + rB0
  let v : PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) alice :=
    ⟨x alice, rA, mkPaillierRecv N n ctBob (fun _ ↦ 1) m₁ rB0 0 alice⟩
  D (singletonView v, out)

/-- **Concrete CPA security bound against corrupted Alice in the plain-model real-Paillier 1-step
protocol** (`main.tex:152, 157, 264, 338`): for any distinguisher `D`, Alice's semi-honest
distinguishing advantage is bounded by the sum of `n² + n` explicit single-ciphertext Paillier
CPA advantages at modulus `N`. -/
theorem paillierOneStepProtocol_alice_advantage_le_cpa (hcop : N.Coprime N.totient) (η : ZMod N)
    (θ₀ : Fin n → ZMod N) (x : (i : Fin 2) → PlsIn N n i)
    (D : ((i : ({alice} : Finset (Fin 2))) →
        PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) i) ×
      ((i : Fin 2) → PlsOut N n i) → ProbComp Bool) :
    semiHonestAdvantage (paillierOneStepProtocol N n η θ₀) noOracleWorld
      (Functionality.ofDeterministic (plsFunctionality N n η θ₀ 0)) {alice}
      (paillierOneStepAliceSim N n η) x D ≤
      ∑ j : Fin (n * n + n),
        paillierCPAAdvantage N
          (paillierVecStepAdv N 0 (matVecEquiv n (x bob))
            (aliceCiphertextTest N n η θ₀ x D) j) := by
  have hab : alice ≠ bob := by decide
  have haliceRecv : ∀ ctBob ctAlice m₁ rB0 out,
      mkPaillierRecv N n ctBob ctAlice m₁ rB0 out alice =
        mkPaillierRecv N n ctBob (fun _ ↦ 1) m₁ rB0 0 alice := by
    intro ctBob ctAlice m₁ rB0 out
    refine Prod.ext rfl (Prod.ext (Round.received_message_eq_of_ne hab _ _)
      (Prod.ext rfl (Prod.ext rfl (Prod.ext (Round.received_message_eq_of_ne hab _ _) rfl))))
  have hideal :
      ProbComp.eval
          (idealJoint (Functionality.ofDeterministic (plsFunctionality N n η θ₀ 0)) {alice}
            (paillierOneStepAliceSim N n η) x >>= D) =
        ProbComp.eval (paillierEncryptVec N (0 : Fin (n * n + n) → ZMod N) >>=
          aliceCiphertextTest N n η θ₀ x D) := by
    simp only [idealJoint, Functionality.ofDeterministic, paillierOneStepAliceSim,
      aliceCiphertextTest, pure_bind, bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform]
    dsimp only [Finset.restrict]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Fin n → ZMod N))
      (ProbComp.eval (paillierEncryptVec N (0 : Fin (n * n + n) → ZMod N)))]
    rw [PMF.bind_comm (PMF.uniformOfFintype (PaillierAliceCoins N n))]
  have hreal :
      ((paillierOneStepProtocol N n η θ₀).realJoint noOracleWorld {alice} x).bind
          (fun r ↦ ProbComp.eval (D r)) =
        ProbComp.eval (paillierEncryptVec N (matVecEquiv n (x bob)) >>=
          aliceCiphertextTest N n η θ₀ x D) := by
    rw [Protocol.realJoint, Protocol.evalWith_eq, eval_sampleCoins_paillierOneStep, PMF.bind_bind,
      PMF.map_bind, PMF.bind_bind]
    have hstep_rB : ∀ rB : PaillierBobCoins N n,
        (PMF.map (Prod.map ({alice} : Finset (Fin 2)).restrict id)
          (((PMF.uniformOfFintype (PaillierAliceCoins N n)).map
              (fun rA ↦ twoPartyFun (P := PaillierOneStepCoins N n) rB rA)).bind
            fun r ↦
              PMF.map
                (fun recv ↦
                  let views : (i : Fin 2) →
                    PartyView (PlsIn N n) (PaillierOneStepCoins N n)
                      (paillierOneStepSchedule N n) i :=
                    fun i ↦ ⟨x i, r i, recv i⟩
                  (views, fun i ↦ (paillierOneStepProtocol N n η θ₀).outputOfView i (views i)))
                ((paillierOneStepProtocol N n η θ₀).steps.evalWith noOracleWorld
                  (fun i ↦ (x i, r i))))).bind (fun r ↦ ProbComp.eval (D r)) =
        (PMF.uniformOfFintype (PaillierAliceCoins N n)).bind fun rA ↦
          let ctBob := (paillierEncMatWithCoins N (x bob).1 rB.rMat,
            paillierEncVecWithCoins N (x bob).2 rB.rVec)
          let out := plsFunctionality N n η θ₀ 0 x
          let m₁ := out alice - η • rA.rA0 + rB.rB0
          let v : PartyView (PlsIn N n) (PaillierOneStepCoins N n)
              (paillierOneStepSchedule N n) alice :=
            ⟨x alice, rA, mkPaillierRecv N n ctBob (fun _ ↦ 1) m₁ rB.rB0 0 alice⟩
          ProbComp.eval (D (singletonView v, out)) := by
      intro rB
      rw [PMF.map_bind, PMF.bind_bind, PMF.bind_map]
      congr 1
      funext rA
      obtain ⟨heval, hout⟩ := evalWith_paillierOneStep_steps N n hcop η θ₀ x rB rA
      simp only [Function.comp_def, heval, PMF.pure_map, PMF.pure_bind]
      congr 2
      rw [Prod.map_apply]
      refine congrArg₂ Prod.mk ?_ (funext hout)
      rw [restrict_singleton]
      exact congrArg singletonView (PartyView.ext rfl rfl (haliceRecv _ _ _ _ _))
    simp_rw [hstep_rB]
    have hsplit := PMF.uniformOfFintype_bind_bind_equiv (paillierBobCoinsEquiv N n).symm
      (fun rB ↦
        (PMF.uniformOfFintype (PaillierAliceCoins N n)).bind fun rA ↦
          let ctBob := (paillierEncMatWithCoins N (x bob).1 rB.rMat,
            paillierEncVecWithCoins N (x bob).2 rB.rVec)
          let out := plsFunctionality N n η θ₀ 0 x
          let m₁ := out alice - η • rA.rA0 + rB.rB0
          let v : PartyView (PlsIn N n) (PaillierOneStepCoins N n)
              (paillierOneStepSchedule N n) alice :=
            ⟨x alice, rA, mkPaillierRecv N n ctBob (fun _ ↦ 1) m₁ rB.rB0 0 alice⟩
          ProbComp.eval (D (singletonView v, out)))
    dsimp only [paillierBobCoinsEquiv, Equiv.coe_fn_symm_mk] at hsplit
    rw [← hsplit]
    have hsplit2 :
        ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod N)ˣ)).bind fun R ↦
          (PMF.uniformOfFintype ((Fin n → (ZMod N)ˣ) × (Fin n → ZMod N))).bind fun p₂ ↦
            (PMF.uniformOfFintype (PaillierAliceCoins N n)).bind fun rA ↦
              let ctBob := (paillierEncMatWithCoins N (x bob).1 R,
                paillierEncVecWithCoins N (x bob).2 p₂.1)
              let out := plsFunctionality N n η θ₀ 0 x
              let m₁ := out alice - η • rA.rA0 + p₂.2
              let v : PartyView (PlsIn N n) (PaillierOneStepCoins N n)
                  (paillierOneStepSchedule N n) alice :=
                ⟨x alice, rA, mkPaillierRecv N n ctBob (fun _ ↦ 1) m₁ p₂.2 0 alice⟩
              ProbComp.eval (D (singletonView v, out))) =
        ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod N)ˣ)).bind fun R ↦
          (PMF.uniformOfFintype (Fin n → (ZMod N)ˣ)).map fun r ↦
            (paillierEncMatWithCoins N (x bob).1 R, paillierEncVecWithCoins N (x bob).2 r)).bind
          fun ctBob ↦
            (PMF.uniformOfFintype (PaillierAliceCoins N n)).bind fun rA ↦
              (PMF.uniformOfFintype (Fin n → ZMod N)).bind fun rB0 ↦
                let out := plsFunctionality N n η θ₀ 0 x
                let m₁ := out alice - η • rA.rA0 + rB0
                let v : PartyView (PlsIn N n) (PaillierOneStepCoins N n)
                    (paillierOneStepSchedule N n) alice :=
                  ⟨x alice, rA, mkPaillierRecv N n ctBob (fun _ ↦ 1) m₁ rB0 0 alice⟩
                ProbComp.eval (D (singletonView v, out)) := by
      rw [PMF.bind_bind]
      congr 1
      funext R
      rw [PMF.bind_map]
      have hsub := PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.refl ((Fin n → (ZMod N)ˣ) × (Fin n → ZMod N)))
        (fun p₂ ↦
          (PMF.uniformOfFintype (PaillierAliceCoins N n)).bind fun rA ↦
            let ctBob := (paillierEncMatWithCoins N (x bob).1 R,
              paillierEncVecWithCoins N (x bob).2 p₂.1)
            let out := plsFunctionality N n η θ₀ 0 x
            let m₁ := out alice - η • rA.rA0 + p₂.2
            let v : PartyView (PlsIn N n) (PaillierOneStepCoins N n)
                (paillierOneStepSchedule N n) alice :=
              ⟨x alice, rA, mkPaillierRecv N n ctBob (fun _ ↦ 1) m₁ p₂.2 0 alice⟩
            ProbComp.eval (D (singletonView v, out)))
      dsimp only [Equiv.refl_apply] at hsub
      rw [← hsub]
      congr 1
      funext r
      rw [PMF.bind_comm]
      rfl
    rw [hsplit2, eval_map_paillierEncMatVec, PMF.bind_map]
    simp only [aliceCiphertextTest, ProbComp.eval_bind, ProbComp.eval_uniform]
    rfl
  rw [semiHonestAdvantage, hideal, hreal]
  exact paillierEncryptVec_advantage_le_sum_cpa N 0 (matVecEquiv n (x bob))
    (aliceCiphertextTest N n η θ₀ x D)

/-- **Concrete DCR security bound against corrupted Alice in the plain-model real-Paillier 1-step
protocol** (`main.tex:152, 157, 264, 338`): Alice's semi-honest distinguishing advantage is bounded
by `2 (n² + n)` explicit DCR advantages at modulus `N`. -/
theorem paillierOneStepProtocol_alice_advantage_le_dcr (hcop : N.Coprime N.totient) (η : ZMod N)
    (θ₀ : Fin n → ZMod N) (x : (i : Fin 2) → PlsIn N n i)
    (D : ((i : ({alice} : Finset (Fin 2))) →
        PartyView (PlsIn N n) (PaillierOneStepCoins N n) (paillierOneStepSchedule N n) i) ×
      ((i : Fin 2) → PlsOut N n i) → ProbComp Bool) :
    semiHonestAdvantage (paillierOneStepProtocol N n η θ₀) noOracleWorld
      (Functionality.ofDeterministic (plsFunctionality N n η θ₀ 0)) {alice}
      (paillierOneStepAliceSim N n η) x D ≤
      ∑ j : Fin (n * n + n),
        (dcrAdvantage N (paillierToDCR N
            (paillierVecStepAdv N 0 (matVecEquiv n (x bob))
              (aliceCiphertextTest N n η θ₀ x D) j) false) +
         dcrAdvantage N (paillierToDCR N
            (paillierVecStepAdv N 0 (matVecEquiv n (x bob))
              (aliceCiphertextTest N n η θ₀ x D) j) true)) :=
  (paillierOneStepProtocol_alice_advantage_le_cpa N n hcop η θ₀ x D).trans
    (Finset.sum_le_sum fun _ _ ↦ paillierCPAAdvantage_le_dcrAdvantage _)

end RealPaillierProtocol

/-! ### Additive Integer Smudging Lemma (Cross-Modulus Statistical Hiding) -/

section IntegerSmudging

/-- **Additive integer smudging lemma**: for uniform integer mask `r ∈ Fin L` (`0 < L`) and any
nonnegative shift `x : ℕ`, the distinguishing advantage between `r.val` and `x + r.val` against
every test `D : ℕ → ProbComp Bool` is at most `x / L`. This quantifies statistical hiding of
integer-masked messages such as `X₂ᵀ X₂ R_0^B + R_2^A` when two distinct Paillier moduli
`N_A ≠ N_B` are used (`main.tex:316`). -/
theorem additive_smudging_advantage_le {L : ℕ} [NeZero L] (x : ℕ) (D : ℕ → ProbComp Bool) :
    Game.advantage
        (((PMF.uniformOfFintype (Fin L)).map Fin.val).bind fun z ↦ ProbComp.eval (D z))
        (((PMF.uniformOfFintype (Fin L)).map (fun r : Fin L ↦ x + r.val)).bind
          fun z ↦ ProbComp.eval (D z)) ≤
      (x : ℝ≥0) / (L : ℝ≥0) := by
  have hL : 0 < L := NeZero.pos L
  let p : ℕ → ℝ := fun z ↦ ((ProbComp.eval (D z) true).toReal)
  have hp_nonneg : ∀ z, 0 ≤ p z := fun z ↦ ENNReal.toReal_nonneg
  have hp_le_one : ∀ z, p z ≤ 1 := fun z ↦ by
    have hle : ProbComp.eval (D z) true ≤ 1 := PMF.coe_le_one _ _
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)
  have hsucc : ∀ (f : Fin L → ℕ),
      (Game.succProbability
        (((PMF.uniformOfFintype (Fin L)).map f).bind fun z ↦ ProbComp.eval (D z)) : ℝ) =
      (∑ r : Fin L, p (f r)) / (L : ℝ) := by
    intro f
    rw [Game.coe_succProbability, PMF.bind_map]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply,
      Fintype.card_fin, Function.comp_def]
    rw [tsum_fintype, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum (fun r _ ↦ PMF.apply_ne_top _ _),
      div_eq_inv_mul]
  rw [← NNReal.coe_le_coe, Game.coe_advantage, hsucc Fin.val, hsucc (fun r : Fin L ↦ x + r.val),
    NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, ← sub_div, abs_div,
    show |(L : ℝ)| = L from abs_of_pos (Nat.cast_pos.mpr hL)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
  -- Split both sums at the overlap `[x, L)`.
  let A : Finset (Fin L) := Finset.univ.filter (fun r : Fin L ↦ r.val < x)
  let B : Finset (Fin L) := Finset.univ.filter (fun r : Fin L ↦ x ≤ r.val)
  let C : Finset (Fin L) := Finset.univ.filter (fun r : Fin L ↦ x + r.val < L)
  let E : Finset (Fin L) := Finset.univ.filter (fun r : Fin L ↦ L ≤ x + r.val)
  have hsum1 : ∑ r : Fin L, p r.val = (∑ r ∈ A, p r.val) + ∑ r ∈ B, p r.val := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin L ↦ r.val < x)]
    congr 2
    ext r
    simp [B]
  have hsum2 : ∑ r : Fin L, p (x + r.val) = (∑ r ∈ C, p (x + r.val)) + ∑ r ∈ E, p (x + r.val) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin L ↦ x + r.val < L)]
    congr 2
    ext r
    simp [E]
  have hoverlap : ∑ r ∈ C, p (x + r.val) = ∑ r ∈ B, p r.val := by
    refine Finset.sum_bij (fun r hr ↦ ⟨x + r.val, (Finset.mem_filter.mp hr).2⟩)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right x r.val⟩)
      (fun r₁ _ r₂ _ hEq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hEq)))
      (fun r hr ↦ ⟨⟨r.val - x, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only
          have hx := (Finset.mem_filter.mp hr).2
          have hl := r.isLt
          omega⟩,
        Fin.ext (by
          dsimp only
          have hx := (Finset.mem_filter.mp hr).2
          omega)⟩)
      (fun _ _ ↦ rfl)
  rw [hsum1, hsum2, hoverlap]
  have hcancel :
      ((∑ r ∈ A, p r.val) + ∑ r ∈ B, p r.val) - ((∑ r ∈ B, p r.val) + ∑ r ∈ E, p (x + r.val)) =
        (∑ r ∈ A, p r.val) - ∑ r ∈ E, p (x + r.val) := by
    ring
  rw [hcancel]
  have hA_nonneg : 0 ≤ ∑ r ∈ A, p r.val := Finset.sum_nonneg fun r _ ↦ hp_nonneg _
  have hE_nonneg : 0 ≤ ∑ r ∈ E, p (x + r.val) := Finset.sum_nonneg fun r _ ↦ hp_nonneg _
  have hA_card : A.card ≤ x := by
    calc
      A.card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn Fin.val
          (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
      _ = x := Finset.card_range x
  have hE_card : E.card ≤ x := by
    calc
      E.card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun r : Fin L ↦ x + r.val - L)
          (fun r hr ↦ Finset.mem_range.mpr (by
            dsimp only
            have h1 := (Finset.mem_filter.mp hr).2
            have h2 := r.isLt
            omega))
          (fun r₁ hr₁ r₂ hr₂ hEq ↦ Fin.ext (by
            dsimp only at hEq
            have h1 := (Finset.mem_filter.mp hr₁).2
            have h2 := (Finset.mem_filter.mp hr₂).2
            omega))
      _ = x := Finset.card_range x
  have hA_le : ∑ r ∈ A, p r.val ≤ (x : ℝ) := by
    calc
      ∑ r ∈ A, p r.val ≤ ∑ _r ∈ A, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hp_le_one _
      _ = (A.card : ℝ) := by simp
      _ ≤ (x : ℝ) := by exact_mod_cast hA_card
  have hE_le : ∑ r ∈ E, p (x + r.val) ≤ (x : ℝ) := by
    calc
      ∑ r ∈ E, p (x + r.val) ≤ ∑ _r ∈ E, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hp_le_one _
      _ = (E.card : ℝ) := by simp
      _ ≤ (x : ℝ) := by exact_mod_cast hE_card
  rw [abs_le]
  constructor <;> linarith

end IntegerSmudging

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuity

/-- Unconditional non-degenerate intended-domain witness for Sections III and V: a `4 × 2`
horizontally partitioned design matrix `X = fromRows X₁ X₂` (`m₁ = 2`, `m₂ = 2`, `n = 2`) with
`X₁ = I₂`, `X₂ = [[1, 1], [1, -1]]`, `Xᵀ X = 3 I₂` has full column rank, satisfies the gradient
descent convergence condition at `η = 1 / 2`, converges to `Matrix.lsCoeffs X y`, and agrees
exactly with the two-party protocol output for every `k : ℕ`. -/
theorem nonvacuity_leastSquares_gd_and_protocol :
    ∃ (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ) (Y₁ Y₂ : Fin 2 → ℝ) (η : ℝ) (θ₀ : Fin 2 → ℝ),
      LinearIndependent ℝ (fun j : Fin 2 ↦ fun i : Fin 2 ⊕ Fin 2 ↦ Matrix.fromRows X₁ X₂ i j) ∧
      0 < η ∧
      (∀ j : Fin 2, η * (Matrix.isHermitian_colGram (Matrix.fromRows X₁ X₂)).eigenvalues j < 2) ∧
      Filter.Tendsto
        (fun k ↦ gdIter ((Matrix.fromRows X₁ X₂)ᵀ * Matrix.fromRows X₁ X₂)
          ((Matrix.fromRows X₁ X₂)ᵀ *ᵥ Sum.elim Y₁ Y₂) η θ₀ k)
        Filter.atTop (nhds (Matrix.lsCoeffs (Matrix.fromRows X₁ X₂) (Sum.elim Y₁ Y₂))) ∧
      ∀ (rA₀ rB₀ : Fin 2 → ℝ) (masks : ℕ → RoundMasks ℝ (Fin 2)) (k : ℕ),
        protocolOutput (runProtocolState (X₁ᵀ * X₁) (X₂ᵀ * X₂) (X₁ᵀ *ᵥ Y₁) (X₂ᵀ *ᵥ Y₂)
          η θ₀ rA₀ rB₀ masks k) =
        gdIter ((Matrix.fromRows X₁ X₂)ᵀ * Matrix.fromRows X₁ X₂)
          ((Matrix.fromRows X₁ X₂)ᵀ *ᵥ Sum.elim Y₁ Y₂) η θ₀ (k + 1) := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -1
  let X := Matrix.fromRows X₁ X₂
  let Y₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 6
  let Y₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 9 else -3
  have hgram : Matrix.colGram X = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.colGram_def, fromRows_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₁, X₂, Matrix.mul_apply, Function.swap, Fin.sum_univ_two] <;> norm_num
  have hfull : LinearIndependent ℝ (fun j : Fin 2 ↦ fun i : Fin 2 ⊕ Fin 2 ↦ X i j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h0 := congrFun hg (Sum.inl j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, X,
      Matrix.fromRows_apply_inl, X₁, Matrix.of_apply] at h0
    fin_cases j
    · simpa only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two, ↓reduceIte, mul_one, Fin.reduceEq,
        mul_zero, add_zero] using h0
    · simpa only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte, mul_zero,
        mul_one, zero_add] using h0
  have heig : ∀ j : Fin 2, (Matrix.isHermitian_colGram X).eigenvalues j = 3 := by
    intro j
    have hH := Matrix.isHermitian_colGram X
    have hmul := hH.mulVec_eigenvectorBasis j
    have hmul' : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (hH.eigenvectorBasis j).ofLp =
        hH.eigenvalues j • (hH.eigenvectorBasis j).ofLp := by
      rw [← hgram]
      exact hmul
    rw [smul_mulVec, one_mulVec] at hmul'
    have hne : (hH.eigenvectorBasis j).ofLp ≠ 0 := by
      intro h0
      have hnorm := hH.eigenvectorBasis.orthonormal.1 j
      have hz : hH.eigenvectorBasis j = 0 := by ext i; exact congrFun h0 i
      rw [hz, norm_zero] at hnorm
      exact zero_ne_one hnorm
    obtain ⟨i, hi⟩ : ∃ i, (hH.eigenvectorBasis j).ofLp i ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hci := congrFun hmul' i
    simp only [Pi.smul_apply, smul_eq_mul] at hci
    exact mul_right_cancel₀ hi hci.symm
  have hstep : ∀ j : Fin 2, (1 / 2 : ℝ) * (Matrix.isHermitian_colGram X).eigenvalues j < 2 := by
    intro j
    rw [heig j]
    norm_num
  refine ⟨X₁, X₂, Y₁, Y₂, 1 / 2, fun _ ↦ 0, hfull, by norm_num, hstep, ?_, ?_⟩
  · exact gdIter_tendsto_lsCoeffs hfull (Sum.elim Y₁ Y₂) (by norm_num) hstep (fun _ ↦ 0)
  · intro rA₀ rB₀ masks k
    have hreal := protocolOutput_real_partitioned X₁ X₂ Y₁ Y₂ 2 4 (fun _ ↦ 0) rA₀ rB₀ masks k
    have hdiv : (2 : ℝ) / 4 = 1 / 2 := by norm_num
    simpa [hdiv] using hreal

/-- Unconditional non-degenerate intended-domain witness for Sections IV and V: genuine Paillier
moduli `N_B = 5 * 7 = 35` and `N_A = 11 * 13 = 143` satisfy `Coprime N N.totient`, instantiating
both the plain-model real-Paillier 1-step protocol (completeness + Bob's perfect privacy) and the
arbitrary-round `F_AHE`-hybrid protocol on non-degenerate `2 × 2` matrices (`n = 2`, `k = 2`). -/
theorem nonvacuity_paillier_and_hybrid :
    ∃ (N_B N_A : ℕ) (_ : NeZero N_B) (_ : NeZero N_A),
      1 < N_B ∧ 1 < N_A ∧ N_B ≠ N_A ∧
      N_B.Coprime N_B.totient ∧ N_A.Coprime N_A.totient ∧
      TwoPartyComplete (paillierOneStepProtocol N_B 2 (1 : ZMod N_B) (fun _ ↦ 1))
        noOracleWorld (plsFunctionality N_B 2 (1 : ZMod N_B) (fun _ ↦ 1) 0) ∧
      TwoPartyPerfectSemiHonestSecure (plsProtocol N_B 2 (1 : ZMod N_B) (fun _ ↦ 1) 2)
        (aheWorld N_B 2) (plsFunctionality N_B 2 (1 : ZMod N_B) (fun _ ↦ 1) 2)
        (plsSim N_B 2 (1 : ZMod N_B) 2) := by
  have hcopB : (5 * 7).Coprime (5 * 7).totient :=
    Paillier.coprime_totient (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hcopA : (11 * 13).Coprime (11 * 13).totient :=
    Paillier.coprime_totient (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  refine ⟨35, 143, ⟨by decide⟩, ⟨by decide⟩, by decide, by decide, by decide, hcopB, hcopA,
    paillierOneStepProtocol_complete 35 2 hcopB 1 (fun _ ↦ 1),
    plsProtocol_secure 35 2 1 (fun _ ↦ 1) 2⟩

end NonVacuity

end Papers.arxiv_1901_09281
