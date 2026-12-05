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

public import Papers.arxiv_1901_09281.LeastSquares
public import Papers.arxiv_1901_09281.PaillierOps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Protocol Correctness, Two-Modulus Paillier Sub-Protocol, and Cost Analysis

This module formalizes the algebraic correctness of the iterative two-party private gradient
descent protocol and its cost/communication analysis from Mohamed Nassar, *"A Practical Scheme for
Two-Party Private Linear Least Squares"* (`arXiv:1901.09281`, Sections V and VI):

* **Figures 2–4 (`main.tex:200-215, 258-343`)**: Formalizes the round-0 initialization step
  (`roundZeroStep`), the three-message sub-protocol removing `X₂ᵀ X₂ R_0^B` (`subProtocolRemove`),
  and the general loop step (`loopStep`) over an arbitrary commutative ring `R`, proving exact
  algebraic invariants for 1 step (`roundZeroStep_invariant`), 2 steps (`twoStep_invariant`), and
  any number `k + 1` of iterations (`runProtocolState_invariant`, `protocolOutput_eq_gdIter`),
  plus specialization to horizontally partitioned real least squares
  (`protocolOutput_real_partitioned`).
* **Two-Modulus Paillier Sub-Protocol Execution**: Connects the algebraic sub-protocol to real
  Paillier decryption under two distinct moduli `N_B, N_A` when no integer wrap-around occurs
  modulo `N_A` (`paillierSubProtocol_noOverflow`).
* **Section VI.B–C (`main.tex:378-412`)**: Formalizes the cryptographic operation-count model
  (`CryptoOpCosts`), proves Alice's per-round cost identity (`aliceRoundTime_eq`), documents the
  omission of Bob's `encMatMulVec` term `X₂ᵀ X₂ R^B` in the paper's approximate `time^round_Bob`
  formula (`bobRoundTime_paper_lt_exact`), and proves the communication bounds (`5` messages, `2`
  rounds per iteration, and `O(n²)` payload independent of `m`).

## Main definitions

* `Papers.arxiv_1901_09281.RoundMasks`, `Papers.arxiv_1901_09281.ProtocolState`: masks and
  joint algebraic state across iterations of Figure 3 and Figure 4.
* `Papers.arxiv_1901_09281.roundZeroStep`, `Papers.arxiv_1901_09281.subProtocolRemove`,
  `Papers.arxiv_1901_09281.loopStep`, `Papers.arxiv_1901_09281.runProtocolState`,
  `Papers.arxiv_1901_09281.protocolOutput`: exact ring-level protocol semantics.
* `Papers.arxiv_1901_09281.CryptoOpCosts`: per-primitive cryptographic cost table.

## Main results

* `Papers.arxiv_1901_09281.subProtocolRemove_eq`,
  `Papers.arxiv_1901_09281.roundZeroStep_invariant`,
  `Papers.arxiv_1901_09281.twoStep_invariant`,
  `Papers.arxiv_1901_09281.runProtocolState_invariant`,
  `Papers.arxiv_1901_09281.protocolOutput_eq_gdIter`,
  `Papers.arxiv_1901_09281.protocolOutput_real_partitioned`: exact algebraic correctness for
  arbitrary iteration counts.
* `Papers.arxiv_1901_09281.paillierSubProtocol_noOverflow`: exact decryption and cross-modulus
  transfer in the two-key Paillier sub-protocol without modular wrap-around.
* `Papers.arxiv_1901_09281.aliceRoundTime_eq`,
  `Papers.arxiv_1901_09281.bobRoundTime_paper_lt_exact`,
  `Papers.arxiv_1901_09281.iterationPayloadElements_le`: time and communication complexity.
-/

public section

namespace Papers.arxiv_1901_09281

open Cslib Cslib.Crypto Matrix

/-! ### Section V: Algebraic Protocol Execution (`main.tex:258-343`) -/

section ProtocolAlgebra

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n]

/-- One iteration's random masking pads in Figures 3 and 4 (`main.tex:281-320`). -/
@[ext] structure RoundMasks (R : Type*) (n : Type*) where
  /-- Alice's primary mask `R_1^A` added under Bob's encryption (`main.tex:281`). -/
  rA1 : n → R
  /-- Bob's sub-protocol mask `R_1^B` added under Alice's encryption (`main.tex:312`). -/
  rBsub : n → R
  /-- Alice's sub-protocol mask `R_2^A` added in plaintext (`main.tex:315`). -/
  rA2 : n → R
  /-- Bob's end-of-round mask `R_2^B` hiding the next iterate (`main.tex:296`). -/
  rB : n → R

/-- Joint algebraic state of Bob and Alice at checkpoint `(1)` after `k ≥ 1` iterations
(`main.tex:278, 297`). -/
@[ext] structure ProtocolState (R : Type*) (n : Type*) where
  /-- Bob's masked iterate `θ_k - η S_k^A` (`main.tex:274, 295`). -/
  bobMaskedTheta : n → R
  /-- Bob's most recent mask `B_k` (`R_0^B` at `k = 1`, `R_2^B` at `k = 2`). -/
  bobLastMask : n → R
  /-- Alice's masked iterate `θ_k + B_k` at checkpoint `(1)` (`main.tex:278, 297`). -/
  aliceMaskedTheta : n → R
  /-- Alice's accumulated mask sum `S_k^A` (`R_0^A` at `k = 1`, `R_0^A + R_1^A - R_2^A` at
  `k = 2`). -/
  aliceMaskSum : n → R

/-- Setup and first gradient descent iteration (Figure 3, `main.tex:263-278`): produces the state
at checkpoint `(1)` after computing `θ₁`. -/
def roundZeroStep (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) : ProtocolState R n :=
  let u₀ := (A₁ + A₂) *ᵥ θ₀ - (b₁ + b₂) + rA₀
  let bobTheta₁ := θ₀ - η • u₀
  let msg₁ := bobTheta₁ + rB₀
  let aliceTheta₁ := msg₁ + η • rA₀
  { bobMaskedTheta := bobTheta₁
    bobLastMask := rB₀
    aliceMaskedTheta := aliceTheta₁
    aliceMaskSum := rA₀ }

/-- Three-message sub-protocol (Figure 4, `main.tex:305-325`) computing `A₂ *ᵥ rBold + rA₂` for Bob
without exposing `A₂` to Bob or `rBold` to Alice. -/
def subProtocolRemove (A₂ : Matrix n n R) (rBold rBsub rA₂ : n → R) : n → R :=
  let aliceDec := A₂ *ᵥ rBold + rBsub
  let aliceMsg := aliceDec + rA₂
  aliceMsg - rBsub

/-- Algebraic correctness of Figure 4 (`main.tex:318`): Bob recovers `A₂ rBold + rA₂`. -/
theorem subProtocolRemove_eq (A₂ : Matrix n n R) (rBold rBsub rA₂ : n → R) :
    subProtocolRemove A₂ rBold rBsub rA₂ = A₂ *ᵥ rBold + rA₂ := by
  simp only [subProtocolRemove]
  abel

/-- One iterative loop step starting and ending at checkpoint `(1)` (Figure 3 + Figure 4,
`main.tex:279-298`). -/
def loopStep (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (st : ProtocolState R n) (masks : RoundMasks R n) : ProtocolState R n :=
  let w := (A₁ + A₂) *ᵥ st.aliceMaskedTheta - (b₁ + b₂) + masks.rA1
  let v := w - A₁ *ᵥ st.bobLastMask
  let subOut := subProtocolRemove A₂ st.bobLastMask masks.rBsub masks.rA2
  let d := v - subOut
  let bobThetaNext := st.bobMaskedTheta - η • d
  let msg := bobThetaNext + masks.rB
  let aliceMaskNext := st.aliceMaskSum + masks.rA1 - masks.rA2
  let aliceThetaNext := msg + η • aliceMaskNext
  { bobMaskedTheta := bobThetaNext
    bobLastMask := masks.rB
    aliceMaskedTheta := aliceThetaNext
    aliceMaskSum := aliceMaskNext }

/-- Iterative protocol state after `k + 1` gradient descent steps (`k = 0` runs `roundZeroStep`,
computing `θ₁`; `k + 1` applies one further `loopStep`). -/
def runProtocolState (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) (masks : ℕ → RoundMasks R n) : ℕ → ProtocolState R n
  | 0 => roundZeroStep A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀
  | k + 1 => loopStep A₁ A₂ b₁ b₂ η (runProtocolState A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ masks k) (masks k)

@[simp]
theorem runProtocolState_zero (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) (masks : ℕ → RoundMasks R n) :
    runProtocolState A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ masks 0 =
      roundZeroStep A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ := by rfl

@[simp]
theorem runProtocolState_succ (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) (masks : ℕ → RoundMasks R n) (k : ℕ) :
    runProtocolState A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ masks (k + 1) =
      loopStep A₁ A₂ b₁ b₂ η (runProtocolState A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ masks k) (masks k) := by
  rfl

/-- Field projections of `roundZeroStep`. -/
theorem roundZeroStep_bobMaskedTheta (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) :
    (roundZeroStep A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀).bobMaskedTheta =
      θ₀ - η • ((A₁ + A₂) *ᵥ θ₀ - (b₁ + b₂) + rA₀) := by rfl

/-- Bob's mask after Round 0 is `rB₀`. -/
@[simp]
theorem roundZeroStep_bobLastMask (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) :
    (roundZeroStep A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀).bobLastMask = rB₀ := by rfl

/-- Alice's masked iterate after Round 0. -/
theorem roundZeroStep_aliceMaskedTheta (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) :
    (roundZeroStep A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀).aliceMaskedTheta =
      ((θ₀ - η • ((A₁ + A₂) *ᵥ θ₀ - (b₁ + b₂) + rA₀)) + rB₀) + η • rA₀ := by rfl

/-- Alice's accumulated mask sum after Round 0 is `rA₀`. -/
@[simp]
theorem roundZeroStep_aliceMaskSum (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) :
    (roundZeroStep A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀).aliceMaskSum = rA₀ := by rfl

/-- Bob's masked iterate after one `loopStep`. -/
theorem loopStep_bobMaskedTheta (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (st : ProtocolState R n) (masks : RoundMasks R n) :
    (loopStep A₁ A₂ b₁ b₂ η st masks).bobMaskedTheta =
      st.bobMaskedTheta -
        η • ((((A₁ + A₂) *ᵥ st.aliceMaskedTheta - (b₁ + b₂) + masks.rA1) -
            A₁ *ᵥ st.bobLastMask) -
          (((A₂ *ᵥ st.bobLastMask + masks.rBsub) + masks.rA2) - masks.rBsub)) := by rfl

/-- Bob's last mask after one `loopStep` is `masks.rB`. -/
@[simp]
theorem loopStep_bobLastMask (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (st : ProtocolState R n) (masks : RoundMasks R n) :
    (loopStep A₁ A₂ b₁ b₂ η st masks).bobLastMask = masks.rB := by rfl

/-- Alice's accumulated mask sum after one `loopStep` is `st.aliceMaskSum + rA1 - rA2`. -/
@[simp]
theorem loopStep_aliceMaskSum (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (st : ProtocolState R n) (masks : RoundMasks R n) :
    (loopStep A₁ A₂ b₁ b₂ η st masks).aliceMaskSum =
      st.aliceMaskSum + masks.rA1 - masks.rA2 := by rfl

/-- Alice's masked iterate after one `loopStep`. -/
theorem loopStep_aliceMaskedTheta (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (st : ProtocolState R n) (masks : RoundMasks R n) :
    (loopStep A₁ A₂ b₁ b₂ η st masks).aliceMaskedTheta =
      ((loopStep A₁ A₂ b₁ b₂ η st masks).bobMaskedTheta + masks.rB) +
        η • (st.aliceMaskSum + masks.rA1 - masks.rA2) := by rfl

/-- Final unmasking step (`main.tex:343`): Bob publishes his final mask `bobLastMask`, allowing
Alice to recover `θ_N = aliceMaskedTheta - bobLastMask`. -/
@[expose] def protocolOutput (st : ProtocolState R n) : n → R :=
  st.aliceMaskedTheta - st.bobLastMask

/-- Round-0 algebraic invariant (`main.tex:273-278`): after the first iteration, Bob holds
`θ₁ - η rA₀` and Alice holds `θ₁ + rB₀`. -/
theorem roundZeroStep_invariant (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) :
    let st := roundZeroStep A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀
    st.bobMaskedTheta = gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ 1 - η • rA₀ ∧
      st.aliceMaskedTheta = gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ 1 + rB₀ := by
  dsimp only [roundZeroStep]
  rw [gdIter_succ, gdIter_zero, gdStep_eq]
  constructor
  · rw [smul_add]
    abel
  · rw [smul_add]
    abel

/-- Loop invariant preservation (`main.tex:279-298`): if `st` satisfies the masked-state invariant
for `θ_k`, then `loopStep st masks` satisfies the invariant for `gdStep (A₁ + A₂) (b₁ + b₂) η θ_k`
with updated mask sum `st.aliceMaskSum + masks.rA1 - masks.rA2`. -/
theorem loopStep_invariant (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (st : ProtocolState R n) (masks : RoundMasks R n) (θ : n → R)
    (hBob : st.bobMaskedTheta = θ - η • st.aliceMaskSum)
    (hAlice : st.aliceMaskedTheta = θ + st.bobLastMask) :
    let st' := loopStep A₁ A₂ b₁ b₂ η st masks
    st'.bobMaskedTheta = gdStep (A₁ + A₂) (b₁ + b₂) η θ - η • st'.aliceMaskSum ∧
      st'.aliceMaskedTheta = gdStep (A₁ + A₂) (b₁ + b₂) η θ + st'.bobLastMask := by
  dsimp only [loopStep]
  rw [subProtocolRemove_eq, hBob, hAlice, gdStep_eq]
  have hd :
      ((A₁ + A₂) *ᵥ (θ + st.bobLastMask) - (b₁ + b₂) + masks.rA1 - A₁ *ᵥ st.bobLastMask) -
          (A₂ *ᵥ st.bobLastMask + masks.rA2) =
        ((A₁ + A₂) *ᵥ θ - (b₁ + b₂)) + (masks.rA1 - masks.rA2) := by
    rw [mulVec_add, add_mulVec, add_mulVec]
    abel
  rw [hd]
  simp only [smul_add, smul_sub]
  constructor <;> abel

/-- Explicit two-step invariant (`main.tex:292-298`): after two iterations, Alice's accumulated mask
sum is `rA₀ + m₀.rA1 - m₀.rA2`, Bob holds `θ₂ - η (rA₀ + m₀.rA1 - m₀.rA2)`, and Alice holds
`θ₂ + m₀.rB`. -/
theorem twoStep_invariant (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) (masks : ℕ → RoundMasks R n) :
    let st₂ := runProtocolState A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ masks 1
    st₂.aliceMaskSum = rA₀ + (masks 0).rA1 - (masks 0).rA2 ∧
      st₂.bobMaskedTheta =
        gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ 2 - η • (rA₀ + (masks 0).rA1 - (masks 0).rA2) ∧
      st₂.aliceMaskedTheta = gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ 2 + (masks 0).rB := by
  have h1 := roundZeroStep_invariant A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀
  have h2 := loopStep_invariant A₁ A₂ b₁ b₂ η (roundZeroStep A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀) (masks 0)
    (gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ 1) h1.1 h1.2
  dsimp only [runProtocolState]
  rw [gdIter_succ (k := 1)]
  exact ⟨rfl, h2.1, h2.2⟩

/-- Inductive invariant for arbitrary iteration count `N = k + 1` (`main.tex:343`). -/
theorem runProtocolState_invariant (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) (masks : ℕ → RoundMasks R n) (k : ℕ) :
    let st := runProtocolState A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ masks k
    st.bobMaskedTheta = gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ (k + 1) - η • st.aliceMaskSum ∧
      st.aliceMaskedTheta = gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ (k + 1) + st.bobLastMask := by
  induction k with
  | zero =>
    exact roundZeroStep_invariant A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀
  | succ k ih =>
    dsimp only [runProtocolState]
    rw [gdIter_succ (k := k + 1)]
    exact loopStep_invariant A₁ A₂ b₁ b₂ η _ (masks k) _ ih.1 ih.2

/-- Exact algebraic correctness of Nassar's protocol (`main.tex:258-343`): for any commutative ring
`R`, any `k : ℕ` (`N = k + 1` iterations), and any choice of masking pads, the final unmasked
output equals the exact `(k + 1)`-th gradient descent iterate `gdIter (A₁ + A₂) (b₁ + b₂) η θ₀`. -/
theorem protocolOutput_eq_gdIter (A₁ A₂ : Matrix n n R) (b₁ b₂ : n → R) (η : R)
    (θ₀ rA₀ rB₀ : n → R) (masks : ℕ → RoundMasks R n) (k : ℕ) :
    protocolOutput (runProtocolState A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ masks k) =
      gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ (k + 1) := by
  have hinv := runProtocolState_invariant A₁ A₂ b₁ b₂ η θ₀ rA₀ rB₀ masks k
  rw [protocolOutput, hinv.2, add_sub_cancel_right]

/-- Specialization to horizontally partitioned real least squares (`main.tex:230-245, 343`):
running the protocol on Bob's `(X₁, Y₁)` and Alice's `(X₂, Y₂)` with `η = α / m` produces the
exact `(k + 1)`-th gradient descent iterate of the joint dataset `(fromRows X₁ X₂, Sum.elim Y₁ Y₂)`.
-/
theorem protocolOutput_real_partitioned {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (X₁ : Matrix m₁ n ℝ) (X₂ : Matrix m₂ n ℝ) (Y₁ : m₁ → ℝ) (Y₂ : m₂ → ℝ)
    (α mVal : ℝ) (θ₀ rA₀ rB₀ : n → ℝ) (masks : ℕ → RoundMasks ℝ n) (k : ℕ) :
    protocolOutput
        (runProtocolState (X₁ᵀ * X₁) (X₂ᵀ * X₂) (X₁ᵀ *ᵥ Y₁) (X₂ᵀ *ᵥ Y₂)
          (α / mVal) θ₀ rA₀ rB₀ masks k) =
      gdIter ((Matrix.fromRows X₁ X₂)ᵀ * Matrix.fromRows X₁ X₂)
        ((Matrix.fromRows X₁ X₂)ᵀ *ᵥ Sum.elim Y₁ Y₂) (α / mVal) θ₀ (k + 1) := by
  rw [fromRows_transpose_mul_self, fromRows_transpose_mulVec_sumElim]
  exact protocolOutput_eq_gdIter (X₁ᵀ * X₁) (X₂ᵀ * X₂) (X₁ᵀ *ᵥ Y₁) (X₂ᵀ *ᵥ Y₂)
    (α / mVal) θ₀ rA₀ rB₀ masks k

end ProtocolAlgebra

/-! ### Two-Modulus Paillier Sub-Protocol Integer Correctness (`main.tex:305-325`) -/

section TwoModulusPaillier

/-- Exactness of the Figure 4 sub-protocol with real Paillier encryption under Alice's modulus
`N_A` (`N_A.Coprime N_A.totient`) when no modular wrap-around occurs modulo `N_A`: Bob multiplies
`C_A₂ ∈ supp(paillierEncryptMat N_A A₂)` by plaintext `rBold`, adds a valid encryption `c_rBsub` of
`rBsub`, Alice decrypts modulo `N_A` and adds `rA₂`, Bob subtracts `rBsub` modulo `N_A`, and
casting the reduced value into Bob's ring `ZMod N_B` yields exact `(A₂ *ᵥ rBold + rA₂ : ZMod N_B)`
whenever every coordinate of `A₂ *ᵥ rBold + rA₂` is strictly less than `N_A`. -/
theorem paillierSubProtocol_noOverflow {N_A N_B n : ℕ} [NeZero N_A]
    (hcopA : N_A.Coprime N_A.totient)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) (rBold rBsub rA₂ : Fin n → ℕ)
    (hbound : ∀ i : Fin n, (A₂ *ᵥ rBold + rA₂) i < N_A)
    {C_A₂ : Matrix (Fin n) (Fin n) (ZMod (N_A ^ 2))ˣ}
    (hC : C_A₂ ∈ (ProbComp.eval (paillierEncryptMat N_A (A₂.map Nat.cast))).support)
    {c_rBsub : Fin n → (ZMod (N_A ^ 2))ˣ}
    (hc : c_rBsub ∈
      (ProbComp.eval (paillierEncryptVec N_A (fun i ↦ (rBsub i : ZMod N_A)))).support) :
    let encProd := encVecAdd (encMatMulVec C_A₂ (fun i ↦ (rBold i : ZMod N_A))) c_rBsub
    let aliceDec := paillierDecryptVec N_A N_A.totient encProd
    let aliceMsg : Fin n → ZMod N_A := fun i ↦ aliceDec i + (rA₂ i : ZMod N_A)
    let bobRemoved : Fin n → ZMod N_A := fun i ↦ aliceMsg i - (rBsub i : ZMod N_A)
    (fun i ↦ ((bobRemoved i).val : ZMod N_B)) =
      fun i ↦ (((A₂ *ᵥ rBold + rA₂) i : ℕ) : ZMod N_B) := by
  dsimp only
  have hdec :
      paillierDecryptVec N_A N_A.totient
        (encVecAdd (encMatMulVec C_A₂ (fun i ↦ (rBold i : ZMod N_A))) c_rBsub) =
      (A₂.map (Nat.cast : ℕ → ZMod N_A)) *ᵥ (fun i ↦ (rBold i : ZMod N_A)) +
        (fun i ↦ (rBsub i : ZMod N_A)) :=
    paillierDecryptVec_encVecAdd hcopA (encMatMulVec_mem_support hC _) hc
  funext i
  rw [hdec]
  have hmul : ((A₂.map (Nat.cast : ℕ → ZMod N_A)) *ᵥ (fun j ↦ (rBold j : ZMod N_A))) i =
      (((A₂ *ᵥ rBold) i : ℕ) : ZMod N_A) := by
    simp [mulVec, dotProduct]
  have hsimp :
      ((((A₂.map (Nat.cast : ℕ → ZMod N_A)) *ᵥ (fun j ↦ (rBold j : ZMod N_A)) +
          fun j ↦ (rBsub j : ZMod N_A)) i + (rA₂ i : ZMod N_A)) -
        (rBsub i : ZMod N_A)) =
      (((A₂ *ᵥ rBold + rA₂) i : ℕ) : ZMod N_A) := by
    simp only [Pi.add_apply, hmul, Nat.cast_add]
    ring
  rw [hsimp, ZMod.val_natCast_of_lt (hbound i)]

end TwoModulusPaillier

/-! ### Section VI.B–C: Time and Communication Complexity (`main.tex:378-412`) -/

section CostAnalysis

/-- Unit costs of the five basic Paillier cryptographic primitives (`main.tex:369-376`): encryption
(`E`), decryption (`D`), modular exponentiation (`ME`), modular multiplicative inversion / sign
flip (`MI`), and modular multiplication / ciphertext addition (`MM`). Note `AC = E + MM`. -/
@[ext] structure CryptoOpCosts where
  /-- Cost of one Paillier encryption (`E`). -/
  E : ℕ
  /-- Cost of one Paillier decryption (`D`). -/
  D : ℕ
  /-- Cost of one modular exponentiation (`ME`). -/
  ME : ℕ
  /-- Cost of one modular inversion / ciphertext sign flip (`MI`). -/
  MI : ℕ
  /-- Cost of one modular multiplication / homomorphic addition (`MM`). -/
  MM : ℕ

/-- Alice's per-round cryptographic cost formula printed on `main.tex:388`:
`n² (ME + MM) + n (2 MM + MI + E + D)`. -/
def aliceRoundTimePaper (c : CryptoOpCosts) (n : ℕ) : ℕ :=
  n ^ 2 * (c.ME + c.MM) + n * (2 * c.MM + c.MI + c.E + c.D)

/-- Sum of Alice's four per-round cryptographic tasks (`main.tex:382-385`):
(1) `n² (ME + MM)`, (2) `n (MM + MI)`, (3) `n (E + MM)`, and (4) `n D`. -/
def aliceRoundTimeSteps (c : CryptoOpCosts) (n : ℕ) : ℕ :=
  n ^ 2 * (c.ME + c.MM) + n * (c.MM + c.MI) + n * (c.E + c.MM) + n * c.D

/-- Exact equality between the sum of steps 1–4 (`main.tex:382-385`) and the simplified per-round
formula (`main.tex:388`). -/
theorem aliceRoundTime_eq (c : CryptoOpCosts) (n : ℕ) :
    aliceRoundTimeSteps c n = aliceRoundTimePaper c n := by
  simp only [aliceRoundTimeSteps, aliceRoundTimePaper]
  ring

/-- Bob's per-round cryptographic cost formula printed on `main.tex:394`:
`n (D + E + MM)`. -/
def bobRoundTimePaper (c : CryptoOpCosts) (n : ℕ) : ℕ :=
  n * (c.D + c.E + c.MM)

/-- Bob's full per-round cryptographic cost including the encrypted matrix-vector multiplication
`E_A(X₂ᵀ X₂ R_0^B)` in Figure 4 (`main.tex:311`): `n² ME + n (n - 1) MM` for `encMatMulVec` plus
`n (D + E + MM)`. -/
def bobRoundTimeExact (c : CryptoOpCosts) (n : ℕ) : ℕ :=
  n ^ 2 * c.ME + n * (n - 1) * c.MM + n * (c.D + c.E + c.MM)

/-- Formalization note on `main.tex:394`: when `n ≥ 1` and modular exponentiation has positive cost
(`0 < c.ME`), the printed formula `bobRoundTimePaper` strictly undercounts Bob's per-round cost in
Figure 4 (`main.tex:311`) by omitting the `encMatMulVec` operations `n² ME + n (n - 1) MM`. -/
theorem bobRoundTime_paper_lt_exact (c : CryptoOpCosts) {n : ℕ} (hn : 1 ≤ n) (hME : 0 < c.ME) :
    bobRoundTimePaper c n < bobRoundTimeExact c n := by
  simp only [bobRoundTimePaper, bobRoundTimeExact]
  have hsq : 0 < n ^ 2 * c.ME := Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (by omega)) 2) hME
  omega

/-- Bob's one-time setup cryptographic cost (`main.tex:399`): `n² E + n (E + D)`. -/
def bobSetupTimePaper (c : CryptoOpCosts) (n : ℕ) : ℕ :=
  n ^ 2 * c.E + n * (c.E + c.D)

/-- Alice's one-time setup cryptographic cost printed on `main.tex:399`:
`n² (ME + 2 MM) + n (MI + 3 MM)`. -/
def aliceSetupTimePaper (c : CryptoOpCosts) (n : ℕ) : ℕ :=
  n ^ 2 * (c.ME + 2 * c.MM) + n * (c.MI + 3 * c.MM)

/-- Total protocol time over `N` iterations (`main.tex:402`): `setupTime + N * roundTime`. -/
def totalProtocolTime (setupTime roundTime N : ℕ) : ℕ :=
  setupTime + N * roundTime

/-- Number of network messages exchanged per iteration of Figure 3 + Figure 4 (`main.tex:343`). -/
def messagesPerIteration : ℕ := 5

/-- Number of communication rounds per iteration when Alice bundles her two consecutive messages
(`main.tex:32, 412`). -/
def roundsPerIteration : ℕ := 2

/-- Scalar/ciphertext elements transmitted per iteration of Figure 3 + Figure 4: one `n × n`
encrypted matrix `E_A(X₂ᵀ X₂)` and four `n`-vectors (independent of sample count `m`). -/
def iterationPayloadElements (n : ℕ) : ℕ :=
  n ^ 2 + 4 * n

/-- Quadratic communication bound `O(n²)` independent of the number of samples `m` (`main.tex:412`):
for every `n ≥ 1`, `iterationPayloadElements n ≤ 5 * n²`. -/
theorem iterationPayloadElements_le {n : ℕ} (hn : 1 ≤ n) :
    iterationPayloadElements n ≤ 5 * n ^ 2 := by
  simp only [iterationPayloadElements]
  have hle : n ≤ n ^ 2 := by nlinarith
  nlinarith

end CostAnalysis

end Papers.arxiv_1901_09281
