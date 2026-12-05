/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Kanth Nagesh, K N Hemanth Rao,
   Anjan K Koundinya, "Secure Handshake Mechanism for Autonomous Flying Agents Using Robust
   Cryptosystem", arXiv:1906.08139, https://arxiv.org/abs/1906.08139, DOI:
   https://doi.org/10.1109/CSITSS.2017.8447729. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import CslibFrontier.Crypto.Computational.RSATrapdoor
import CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Logic.Equiv.Basic

/-!
# Secure Handshake / Digital Signature Protocol (Section 4.2)

Formalization of the Encrypt-then-Sign digital signature handshake protocol of Section 4.2 of
Nagesh, Rao, and Koundinya, *Secure Handshake Mechanism for Autonomous Flying Agents Using Robust
Cryptosystem* (`arXiv:1906.08139`, Section 4.2):

1. Sender (Alice / Command Centre) encrypts the plaintext `M` with Bob's public encryption key
   `E_B` and signs the ciphertext using her private decryption key `D_A`, transmitting
   `M₁ = D_A(E_B(M))` (Section 4.2, Step 1).
2. Receiver (Bob / Shooter Target) verifies `M₁` with Alice's public encryption key `E_A` to
   recover `E_A(M₁) = E_B(M)`, then decrypts with his private decryption key `D_B` to obtain
   `D_B(E_B(M)) = M` (Section 4.2, Step 2).

We formalize both the abstract bijective asymmetric-key protocol (on Mathlib `Equiv` and
`MulEquiv`, plus general left-inverse maps) and its concrete textbook RSA instantiation on
`Cslib.Crypto.RSADesc`, including the sharp modulus-size compatibility boundary `N_B ≤ N_A`
(proving exact failure whenever `N_A < N_B`), polynomial-time computability of the RSA handshake
operations, and the link to `Cslib.Crypto.rsaKeyExchange`.

## Main definitions

* `Papers.arxiv_1906_08139.handshakeSend`, `Papers.arxiv_1906_08139.handshakeVerify`,
  `Papers.arxiv_1906_08139.handshakeReceive`: abstract Encrypt-then-Sign handshake steps.
* `Papers.arxiv_1906_08139.handshakeEquiv`, `Papers.arxiv_1906_08139.handshakeMulEquiv`:
  end-to-end handshake transport equivalence (and multiplicative isomorphism when keys are
  homomorphic).
* `Papers.arxiv_1906_08139.rsaFinEquiv`: bijection `Fin desc.modulus ≃ Fin desc.modulus`
  induced by an `RSADesc`.
* `Papers.arxiv_1906_08139.rsaHandshakeSend`, `Papers.arxiv_1906_08139.rsaHandshakeVerify`,
  `Papers.arxiv_1906_08139.rsaHandshakeReceive`: concrete RSA handshake operations on `ℕ`.

## Main results

* `Papers.arxiv_1906_08139.handshake_verify_eq`,
  `Papers.arxiv_1906_08139.handshake_decrypt_eq`: verification `E_A(D_A(E_B(M))) = E_B(M)` and
  decryption `D_B(E_A(D_A(E_B(M)))) = M` (Section 4.2).
* `Papers.arxiv_1906_08139.rsaHandshake_verify_eq`,
  `Papers.arxiv_1906_08139.rsaHandshake_decrypt_eq`: RSA handshake correctness under
  `descB.modulus ≤ descA.modulus`.
* `Papers.arxiv_1906_08139.rsaHandshake_fails_of_modulus_lt`: whenever
  `descA.modulus < descB.modulus`, there exists `m < descB.modulus` for which verification and
  decryption both fail.
* `Papers.arxiv_1906_08139.computableInPolyTime_rsaHandshakeSend`,
  `Papers.arxiv_1906_08139.computableInPolyTime_rsaHandshakeVerify`,
  `Papers.arxiv_1906_08139.computableInPolyTime_rsaHandshakeReceive`: polynomial-time
  computability of all three RSA handshake steps.
* `Papers.arxiv_1906_08139.rsaKeyExchange_handshake_correct`,
  `Papers.arxiv_1906_08139.rsaKeyExchange_handshake_confidentiality_iff_rsaOneWay`: recall of
  `CslibFrontier`'s RSA key-exchange correctness and equivalence with `RSAOneWay`.
-/

namespace Papers.arxiv_1906_08139

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Abstract Encrypt-then-Sign Digital Signature Protocol (Section 4.2) -/

/-- Step 1 of the digital signature protocol (Section 4.2): Alice encrypts `m` with Bob's
public encryption map `bobKey` (`E_B`) and signs by applying her private decryption map
`aliceKey.symm` (`D_A`), producing `M₁ = D_A(E_B(M))`. -/
def handshakeSend {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) (m : M) : S :=
  aliceKey.symm (bobKey m)

/-- Step 2a of the digital signature protocol (Section 4.2): Bob verifies an incoming
packet `packet` using Alice's public encryption map `aliceKey` (`E_A`), computing `E_A(M₁)`. -/
def handshakeVerify {C S : Type*} (aliceKey : S ≃ C) (packet : S) : C :=
  aliceKey packet

/-- Step 2b of the digital signature protocol (Section 4.2): after verifying with Alice's
public encryption map `aliceKey`, Bob decrypts using his private decryption map `bobKey.symm`
(`D_B`), computing `D_B(E_A(M₁))`. -/
def handshakeReceive {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) (packet : S) : M :=
  bobKey.symm (aliceKey packet)

/-- End-to-end handshake transport equivalence `M ≃ S`, pairing `handshakeSend` with
`handshakeReceive`. -/
def handshakeEquiv {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) : M ≃ S :=
  bobKey.trans aliceKey.symm

/-- Applying `handshakeEquiv` computes `handshakeSend`. -/
theorem handshakeEquiv_apply {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) (m : M) :
    handshakeEquiv aliceKey bobKey m = handshakeSend aliceKey bobKey m := by
  rfl

/-- Applying `(handshakeEquiv aliceKey bobKey).symm` computes `handshakeReceive`. -/
theorem handshakeEquiv_symm_apply {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C)
    (packet : S) :
    (handshakeEquiv aliceKey bobKey).symm packet = handshakeReceive aliceKey bobKey packet := by
  rfl

/-- Applying Alice's signing map `aliceKey.symm` to Bob's ciphertext `bobKey m` yields
`handshakeSend aliceKey bobKey m`. -/
theorem symm_apply_bobKey_eq_handshakeSend {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C)
    (m : M) :
    aliceKey.symm (bobKey m) = handshakeSend aliceKey bobKey m := by
  rfl

/-- Evaluating `handshakeVerify aliceKey packet` applies Alice's public encryption map
`aliceKey`. -/
theorem handshakeVerify_eq_apply {C S : Type*} (aliceKey : S ≃ C) (packet : S) :
    handshakeVerify aliceKey packet = aliceKey packet := by
  rfl

/-- Verification identity (Section 4.2): `E_A(D_A(E_B(M))) = E_B(M)`. -/
theorem handshake_verify_eq {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) (m : M) :
    handshakeVerify aliceKey (handshakeSend aliceKey bobKey m) = bobKey m :=
  aliceKey.apply_symm_apply (bobKey m)

/-- Decryption correctness (Section 4.2): `D_B(E_A(D_A(E_B(M)))) = M`. -/
theorem handshake_decrypt_eq {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) (m : M) :
    handshakeReceive aliceKey bobKey (handshakeSend aliceKey bobKey m) = m := by
  change bobKey.symm (aliceKey (aliceKey.symm (bobKey m))) = m
  rw [aliceKey.apply_symm_apply, bobKey.symm_apply_apply]

/-- Uniqueness of the verified handshake packet: `E_A(s) = E_B(m)` if and only if
`s = D_A(E_B(m))`. -/
theorem handshakeVerify_eq_iff {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) (s : S)
    (m : M) :
    handshakeVerify aliceKey s = bobKey m ↔ s = handshakeSend aliceKey bobKey m :=
  aliceKey.eq_symm_apply.symm

/-- Uniqueness of the received plaintext: `D_B(E_A(s)) = m` if and only if `s = D_A(E_B(m))`. -/
theorem handshakeReceive_eq_iff {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) (s : S)
    (m : M) :
    handshakeReceive aliceKey bobKey s = m ↔ s = handshakeSend aliceKey bobKey m := by
  change bobKey.symm (aliceKey s) = m ↔ s = aliceKey.symm (bobKey m)
  rw [bobKey.symm_apply_eq, aliceKey.eq_symm_apply]

/-- Sending distinct messages produces distinct handshake packets. -/
theorem handshakeSend_injective {M C S : Type*} (aliceKey : S ≃ C) (bobKey : M ≃ C) :
    Function.Injective (handshakeSend aliceKey bobKey) :=
  (handshakeEquiv aliceKey bobKey).injective

/-- Raw left-inverse form of Section 4.2: correctness requires only
`Function.LeftInverse E_A D_A` and `Function.LeftInverse D_B E_B`, without needing full
bijectivity. -/
theorem handshake_raw_correct {M C S : Type*} (eA : S → C) (dA : C → S) (eB : M → C) (dB : C → M)
    (hA : Function.LeftInverse eA dA) (hB : Function.LeftInverse dB eB) (m : M) :
    eA (dA (eB m)) = eB m ∧ dB (eA (dA (eB m))) = m :=
  ⟨hA (eB m), by rw [hA (eB m), hB m]⟩

/-- When Alice's and Bob's key pairs are multiplicative isomorphisms (Section 3.2), the end-to-end
handshake transport map `M ↦ D_A(E_B(M))` is itself a multiplicative isomorphism `M ≃* S`. -/
def handshakeMulEquiv {M C S : Type*} [Mul M] [Mul C] [Mul S] (aliceKey : S ≃* C)
    (bobKey : M ≃* C) : M ≃* S :=
  bobKey.trans aliceKey.symm

/-- Multiplicative homomorphism of the abstract handshake when both key pairs are multiplicative
isomorphisms: `D_A(E_B(m₁ * m₂)) = D_A(E_B(m₁)) * D_A(E_B(m₂))`. -/
theorem handshakeSend_homomorphic {M C S : Type*} [Mul M] [Mul C] [Mul S] (aliceKey : S ≃* C)
    (bobKey : M ≃* C) (m₁ m₂ : M) :
    handshakeSend aliceKey.toEquiv bobKey.toEquiv (m₁ * m₂) =
      handshakeSend aliceKey.toEquiv bobKey.toEquiv m₁ *
        handshakeSend aliceKey.toEquiv bobKey.toEquiv m₂ :=
  (handshakeMulEquiv aliceKey bobKey).map_mul m₁ m₂

/-! ### Concrete RSA Instantiation on `Cslib.Crypto.RSADesc` -/

/-- Canonical residue bijection `Fin desc.modulus ≃ Fin desc.modulus` induced by an RSA key
`desc : RSADesc`, pairing `desc.publicKey.eval` with `rsaInvert`. -/
def rsaFinEquiv (desc : RSADesc) : Fin desc.modulus ≃ Fin desc.modulus where
  toFun := desc.publicKey.eval
  invFun y := ⟨rsaInvert desc.modulus desc.d y, Nat.mod_lt _ desc.modulus_pos⟩
  left_inv x := Fin.ext (rsaInvert_rsaEval desc x.isLt)
  right_inv y := Fin.ext (rsaEval_rsaInvert desc y.isLt)

/-- Evaluating `rsaFinEquiv desc` agrees with `desc.publicKey.eval`. -/
@[simp] theorem rsaFinEquiv_apply (desc : RSADesc) (x : Fin desc.modulus) :
    rsaFinEquiv desc x = desc.publicKey.eval x := by
  rfl

/-- Evaluating `(rsaFinEquiv desc).symm` has natural value `rsaInvert desc.modulus desc.d y`. -/
@[simp] theorem val_rsaFinEquiv_symm (desc : RSADesc) (y : Fin desc.modulus) :
    ((rsaFinEquiv desc).symm y : ℕ) = rsaInvert desc.modulus desc.d y := by
  rfl

/-- Concrete RSA Step 1 (Section 4.2): Alice encrypts `m` with Bob's public key `pkB` and
signs with her private exponent `descA.d` modulo `descA.modulus`:
`M₁ = (m ^ e_B % N_B) ^ d_A % N_A`. -/
def rsaHandshakeSend (descA : RSADesc) (pkB : RSAPublicKey) (m : ℕ) : ℕ :=
  rsaInvert descA.modulus descA.d (rsaEval pkB.N pkB.e m)

/-- Concrete RSA Step 2a (Section 4.2): Bob verifies `packet` with Alice's public key `pkA`:
`E_A(M₁) = M₁ ^ e_A % N_A`. -/
def rsaHandshakeVerify (pkA : RSAPublicKey) (packet : ℕ) : ℕ :=
  rsaEval pkA.N pkA.e packet

/-- Concrete RSA Step 2b (Section 4.2): Bob verifies with `pkA` and decrypts with his private
exponent `descB.d` modulo `descB.modulus`: `D_B(E_A(M₁))`. -/
def rsaHandshakeReceive (pkA : RSAPublicKey) (descB : RSADesc) (packet : ℕ) : ℕ :=
  rsaInvert descB.modulus descB.d (rsaEval pkA.N pkA.e packet)

/-- RSA handshake verification reduces modulo `descA.modulus` to `E_B(m) % N_A`. -/
theorem rsaHandshakeVerify_send_eq_mod (descA : RSADesc) (pkB : RSAPublicKey) (m : ℕ) :
    rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA pkB m) =
      rsaEval pkB.N pkB.e m % descA.modulus :=
  rsaEval_rsaInvert_mod descA (rsaEval pkB.N pkB.e m)

/-- RSA handshake packets are strictly bounded by Alice's modulus `descA.modulus`. -/
theorem rsaHandshakeSend_lt (descA : RSADesc) (pkB : RSAPublicKey) (m : ℕ) :
    rsaHandshakeSend descA pkB m < descA.modulus :=
  Nat.mod_lt _ descA.modulus_pos

/-- RSA handshake received values are strictly bounded by Bob's modulus `descB.modulus`. -/
theorem rsaHandshakeReceive_lt (pkA : RSAPublicKey) (descB : RSADesc) (packet : ℕ) :
    rsaHandshakeReceive pkA descB packet < descB.modulus :=
  Nat.mod_lt _ descB.modulus_pos

/-- Step 2b (`rsaHandshakeReceive`) decrypts the output of Step 2a (`rsaHandshakeVerify`). -/
theorem rsaHandshakeReceive_eq_invert_verify (pkA : RSAPublicKey) (descB : RSADesc) (packet : ℕ) :
    rsaHandshakeReceive pkA descB packet =
      rsaInvert descB.modulus descB.d (rsaHandshakeVerify pkA packet) := by
  rfl

/-- Applying Alice's trapdoor decryption `descA.d` to `rsaHandshakeVerify descA.publicKey s`
recovers `s` whenever `s < descA.modulus`. -/
theorem rsaInvert_rsaHandshakeVerify (descA : RSADesc) {s : ℕ} (hs : s < descA.modulus) :
    rsaInvert descA.modulus descA.d (rsaHandshakeVerify descA.publicKey s) = s :=
  rsaInvert_rsaEval descA hs

/-- Evaluating `rsaHandshakeVerify` on `packet` equals `rsaEval pkA.N pkA.e packet`. -/
theorem rsaHandshakeVerify_eq_eval (pkA : RSAPublicKey) (packet : ℕ) :
    rsaHandshakeVerify pkA packet = rsaEval pkA.N pkA.e packet := by
  rfl

/-- Applying Alice's signing step `rsaInvert descA.modulus descA.d` to Bob's ciphertext equals
`rsaHandshakeSend`. -/
theorem rsaInvert_rsaEval_eq_handshakeSend (descA : RSADesc) (pkB : RSAPublicKey) (m : ℕ) :
    rsaInvert descA.modulus descA.d (rsaEval pkB.N pkB.e m) =
      rsaHandshakeSend descA pkB m := by
  rfl

private theorem rsaDesc_d_pos_local (desc : RSADesc) : 0 < desc.d := by
  by_contra hd0
  have hdz : desc.d = 0 := by omega
  have hhed := desc.hed
  rw [hdz, mul_zero] at hhed
  have hmod1 : (0 : ℕ) % desc.totient = 1 % desc.totient := hhed
  rw [Nat.zero_mod, Nat.mod_eq_of_lt desc.totient_gt_one] at hmod1
  omega

/-- Zero is a fixed point of `rsaHandshakeVerify` for any valid RSA key. -/
theorem rsaHandshakeVerify_zero (descA : RSADesc) :
    rsaHandshakeVerify descA.publicKey 0 = 0 := by
  simp [rsaHandshakeVerify, rsaEval, zero_pow descA.e_pos.ne']

/-- One is a fixed point of `rsaHandshakeVerify` for any valid RSA key. -/
theorem rsaHandshakeVerify_one (descA : RSADesc) :
    rsaHandshakeVerify descA.publicKey 1 = 1 := by
  simp [rsaHandshakeVerify, rsaEval, Nat.mod_eq_of_lt descA.modulus_gt_one]

/-- Zero is a fixed point of `rsaHandshakeSend` for any pair of valid RSA keys. -/
theorem rsaHandshakeSend_zero (descA descB : RSADesc) :
    rsaHandshakeSend descA descB.publicKey 0 = 0 := by
  simp [rsaHandshakeSend, rsaEval, rsaInvert, zero_pow descB.e_pos.ne',
    zero_pow (rsaDesc_d_pos_local descA).ne']

/-- One is a fixed point of `rsaHandshakeSend` for any pair of valid RSA keys. -/
theorem rsaHandshakeSend_one (descA descB : RSADesc) :
    rsaHandshakeSend descA descB.publicKey 1 = 1 := by
  simp [rsaHandshakeSend, rsaEval, rsaInvert, Nat.mod_eq_of_lt descA.modulus_gt_one,
    Nat.mod_eq_of_lt descB.modulus_gt_one]

/-- Zero is a fixed point of `rsaHandshakeReceive` for any pair of valid RSA keys. -/
theorem rsaHandshakeReceive_zero (descA descB : RSADesc) :
    rsaHandshakeReceive descA.publicKey descB 0 = 0 := by
  simp [rsaHandshakeReceive, rsaEval, rsaInvert, zero_pow descA.e_pos.ne',
    zero_pow (rsaDesc_d_pos_local descB).ne']

/-- One is a fixed point of `rsaHandshakeReceive` for any pair of valid RSA keys. -/
theorem rsaHandshakeReceive_one (descA descB : RSADesc) :
    rsaHandshakeReceive descA.publicKey descB 1 = 1 := by
  simp [rsaHandshakeReceive, rsaEval, rsaInvert, Nat.mod_eq_of_lt descA.modulus_gt_one,
    Nat.mod_eq_of_lt descB.modulus_gt_one]

/-- Multiplicative composition of RSA handshake packets: multiplying two packets modulo
`descA.modulus` equals signing the product of Bob's two ciphertexts. -/
theorem rsaHandshakeSend_mul_mod_eq (descA : RSADesc) (pkB : RSAPublicKey) (m₁ m₂ : ℕ) :
    rsaHandshakeSend descA pkB m₁ * rsaHandshakeSend descA pkB m₂ % descA.modulus =
      rsaInvert descA.modulus descA.d (rsaEval pkB.N pkB.e m₁ * rsaEval pkB.N pkB.e m₂) := by
  unfold rsaHandshakeSend rsaInvert
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← mul_pow]

/-- Concrete RSA verification identity (Section 4.2) whenever the intermediate ciphertext fits
below Alice's modulus (`rsaEval descB.modulus descB.e m < descA.modulus`). -/
theorem rsaHandshake_verify_eq_of_lt (descA descB : RSADesc) {m : ℕ}
    (hfit : rsaEval descB.modulus descB.e m < descA.modulus) :
    rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m) =
      rsaEval descB.modulus descB.e m := by
  rw [rsaHandshakeVerify_send_eq_mod, Nat.mod_eq_of_lt hfit]

/-- Concrete RSA verification identity (Section 4.2) for all messages whenever
`descB.modulus ≤ descA.modulus`. -/
theorem rsaHandshake_verify_eq (descA descB : RSADesc) (hmod : descB.modulus ≤ descA.modulus)
    (m : ℕ) :
    rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m) =
      rsaEval descB.modulus descB.e m :=
  rsaHandshake_verify_eq_of_lt descA descB
    (lt_of_lt_of_le (Nat.mod_lt _ descB.modulus_pos) hmod)

/-- Concrete RSA end-to-end decryption correctness (Section 4.2): for every message
`m < descB.modulus`, when `descB.modulus ≤ descA.modulus`, Bob recovers `m`. -/
theorem rsaHandshake_decrypt_eq (descA descB : RSADesc) (hmod : descB.modulus ≤ descA.modulus)
    {m : ℕ} (hm : m < descB.modulus) :
    rsaHandshakeReceive descA.publicKey descB (rsaHandshakeSend descA descB.publicKey m) = m := by
  change rsaInvert descB.modulus descB.d
    (rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m)) = m
  rw [rsaHandshake_verify_eq descA descB hmod m]
  exact rsaInvert_rsaEval descB hm

/-- When Alice and Bob share the same modulus (`descA.modulus = descB.modulus`), the concrete RSA
handshake operations (`rsaHandshakeSend`, `rsaHandshakeVerify`, `rsaHandshakeReceive`) agree
on canonical `ℕ` values with the abstract `Equiv` protocol (`handshakeSend`, `handshakeVerify`,
`handshakeReceive`) instantiated via `rsaFinEquiv`. -/
theorem rsaHandshake_eq_abstract_of_modulus_eq (descA descB : RSADesc)
    (hmod : descA.modulus = descB.modulus) :
    let bobKey : Fin descB.modulus ≃ Fin descA.modulus :=
      (rsaFinEquiv descB).trans
        ⟨Fin.cast hmod.symm, Fin.cast hmod, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
    (∀ m : Fin descB.modulus,
      (handshakeSend (rsaFinEquiv descA) bobKey m).val =
        rsaHandshakeSend descA descB.publicKey m.val) ∧
    (∀ s : Fin descA.modulus,
      (handshakeVerify (rsaFinEquiv descA) s).val =
        rsaHandshakeVerify descA.publicKey s.val) ∧
    (∀ s : Fin descA.modulus,
      (handshakeReceive (rsaFinEquiv descA) bobKey s).val =
        rsaHandshakeReceive descA.publicKey descB s.val) := by
  intro bobKey
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Sharpness of the RSA modulus compatibility condition (`N_B ≤ N_A`): whenever
`descA.modulus < descB.modulus`, there exists a valid message `m < descB.modulus` for which the
unblocked RSA Encrypt-then-Sign protocol fails both verification (`E_A(M₁) ≠ E_B(M)`) and
decryption (`D_B(E_A(M₁)) ≠ M`). -/
theorem rsaHandshake_fails_of_modulus_lt (descA descB : RSADesc)
    (hlt : descA.modulus < descB.modulus) :
    ∃ m : ℕ, m < descB.modulus ∧
      rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m) ≠
        rsaEval descB.modulus descB.e m ∧
      rsaHandshakeReceive descA.publicKey descB (rsaHandshakeSend descA descB.publicKey m) ≠ m := by
  let m : ℕ := rsaInvert descB.modulus descB.d descA.modulus
  have hm_lt : m < descB.modulus := Nat.mod_lt _ descB.modulus_pos
  have hc : rsaEval descB.modulus descB.e m = descA.modulus := rsaEval_rsaInvert descB hlt
  have hverify :
      rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m) = 0 := by
    rw [rsaHandshakeVerify_send_eq_mod, hc, Nat.mod_self]
  have hne_verify :
      rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m) ≠
        rsaEval descB.modulus descB.e m := by
    rw [hverify, hc]
    exact descA.modulus_pos.ne
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have h0 : rsaEval descB.modulus descB.e 0 = 0 := by
      simp [rsaEval, zero_pow descB.e_pos.ne']
    rw [hm0, h0] at hc
    exact descA.modulus_pos.ne hc
  have hd_pos : 0 < descB.d := by
    by_contra hd0
    have hdz : descB.d = 0 := by omega
    have hhed := descB.hed
    rw [hdz, mul_zero] at hhed
    have hmod1 : (0 : ℕ) % descB.totient = 1 % descB.totient := hhed
    rw [Nat.zero_mod, Nat.mod_eq_of_lt descB.totient_gt_one] at hmod1
    omega
  have hrecv :
      rsaHandshakeReceive descA.publicKey descB (rsaHandshakeSend descA descB.publicKey m) = 0 := by
    change rsaInvert descB.modulus descB.d
      (rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m)) = 0
    rw [hverify]
    simp [rsaInvert, zero_pow hd_pos.ne']
  refine ⟨m, hm_lt, hne_verify, ?_⟩
  rw [hrecv]
  exact hm_ne_zero.symm

/-! ### Polynomial-Time Computability and `CslibFrontier` RSA Key Exchange -/

/-- Step 1 (`rsaHandshakeSend`) is computable in polynomial time whenever the key parameters and
message are computable in polynomial time and the moduli are positive. -/
theorem computableInPolyTime_rsaHandshakeSend {α : Type} {enc : α ↪ List Bool}
    {nA dA nB eB m : α → ℕ}
    (hnA : ComputableInPolyTime nA enc encNat) (hdA : ComputableInPolyTime dA enc encNat)
    (hnB : ComputableInPolyTime nB enc encNat) (heB : ComputableInPolyTime eB enc encNat)
    (hm : ComputableInPolyTime m enc encNat)
    (hposA : ∀ a, 0 < nA a) (hposB : ∀ a, 0 < nB a) :
    ComputableInPolyTime (fun a => rsaInvert (nA a) (dA a) (rsaEval (nB a) (eB a) (m a)))
      enc encNat :=
  computableInPolyTime_rsaInvert hnA hdA
    (computableInPolyTime_rsaEval hnB heB hm hposB) hposA

/-- Step 2a (`rsaHandshakeVerify`) is computable in polynomial time whenever Alice's public key
and the received packet are computable in polynomial time and `0 < nA a`. -/
theorem computableInPolyTime_rsaHandshakeVerify {α : Type} {enc : α ↪ List Bool}
    {nA eA packet : α → ℕ}
    (hnA : ComputableInPolyTime nA enc encNat) (heA : ComputableInPolyTime eA enc encNat)
    (hp : ComputableInPolyTime packet enc encNat) (hposA : ∀ a, 0 < nA a) :
    ComputableInPolyTime (fun a => rsaEval (nA a) (eA a) (packet a)) enc encNat :=
  computableInPolyTime_rsaEval hnA heA hp hposA

/-- Step 2b (`rsaHandshakeReceive`) is computable in polynomial time whenever the key parameters
and packet are computable in polynomial time and the moduli are positive. -/
theorem computableInPolyTime_rsaHandshakeReceive {α : Type} {enc : α ↪ List Bool}
    {nA eA nB dB packet : α → ℕ}
    (hnA : ComputableInPolyTime nA enc encNat) (heA : ComputableInPolyTime eA enc encNat)
    (hnB : ComputableInPolyTime nB enc encNat) (hdB : ComputableInPolyTime dB enc encNat)
    (hp : ComputableInPolyTime packet enc encNat)
    (hposA : ∀ a, 0 < nA a) (hposB : ∀ a, 0 < nB a) :
    ComputableInPolyTime (fun a => rsaInvert (nB a) (dB a) (rsaEval (nA a) (eA a) (packet a)))
      enc encNat :=
  computableInPolyTime_rsaInvert hnB hdB
    (computableInPolyTime_rsaEval hnA heA hp hposA) hposB

/-- Recall of `Cslib.Crypto.rsaKeyExchange_correct`: honest executions of the RSA trapdoor key
exchange agree on the shared residue key. -/
theorem rsaKeyExchange_handshake_correct (gen : RSAGen) :
    (rsaKeyExchange gen).Correct :=
  rsaKeyExchange_correct gen

/-- Recall of `Cslib.Crypto.rsaKeyExchange_anonKESecure_iff_rsaOneWay`: the RSA key-transport
layer is key-guessing secure against passive eavesdroppers if and only if `RSAOneWay gen` holds. -/
theorem rsaKeyExchange_handshake_confidentiality_iff_rsaOneWay (gen : RSAGen) :
    (rsaKeyExchange gen).AnonKESecure
      (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
      (fun t => t.publicKey.encResidue) ↔ RSAOneWay gen :=
  rsaKeyExchange_anonKESecure_iff_rsaOneWay gen

end Papers.arxiv_1906_08139
