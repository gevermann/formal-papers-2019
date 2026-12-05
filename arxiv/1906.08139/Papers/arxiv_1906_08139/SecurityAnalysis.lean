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

import CslibFrontier.Crypto.Computational.RSASignatureAttacks
import Papers.arxiv_1906_08139.Handshake
import CslibFrontier.Crypto.Computational.RSAAttacks

/-!
# Formal Security Analysis of the Section 4.2 Handshake Protocol

Rigorous analysis of the security claim in Section 4.2 of Nagesh, Rao, and Koundinya
(`arXiv:1906.08139`, Section 4.2):
> *"Now, it's impossible for Eve to act as Alice unless he somehow gets Alice's decryption key.
> Hence by using this Alice and Bob can authenticate each other."*

We establish both the exact positive security boundary and compiling counterexamples showing
where the unqualified authenticity claim fails for the unhashed Encrypt-then-Sign construction
`M₁ = D_A(E_B(M))`:

* **Positive security boundary**: for a fixed ciphertext `E_B(M)` (with `N_B ≤ N_A`), the valid
  packet `M₁ = D_A(E_B(M))` is unique (`rsaHandshake_target_inversion_unique`), and inverting
  Alice's RSA public map on a uniform random target without a signing oracle is equivalent to
  `Cslib.Crypto.RSAOneWay` (`rsaHandshake_oneWay_iff_rsaOneWay`).
* **Formal counterexamples (all under standard Lean axioms, without knowing `D_A`)**:
  1. **Fixed-point forgery** (`rsaHandshake_zero_forgery`, `rsaHandshake_one_forgery`): packets
     `0` and `1` forge valid Alice handshakes for `M = 0` and `M = 1` for every RSA key pair.
  2. **Zero-query existential forgery** (`rsaHandshake_existential_forgery_of_lt`,
     `rsaSignature_existential_forgery_zero_queries`): any packet `s < N_A` with
     `E_A(s) < N_B` is accepted as an authentic packet from Alice for `m = D_B(E_A(s))`, and
     `Cslib.Crypto.unhashedRSAExistentialForger` wins EUF-CMA with probability `1` and `0` queries.
  3. **One-query universal blinding forgery** (`rsaHandshake_universal_blinding_forgery`,
     `rsaSignature_universal_forgery_one_query`): using `rsaBlind`/`rsaUnblind` from
     `CslibFrontier`, Eve forges the exact handshake packet for any chosen target `m < N_B`.
  4. **Two-query multiplicative homomorphic forgery** (`rsaHandshake_multiplicative_forgery`,
     `rsaSignature_multiplicative_forgery_two_queries`): directly exploiting Section 3.2's
     multiplicative homomorphism to forge `M₁ * M₂ % N` for `m₁ * m₂ % N`.
  5. **Surreptitious forwarding / identity stripping** (`handshake_surreptitious_forwarding`,
     `rsaHandshake_surreptitious_forwarding`): inherent to Encrypt-then-Sign `D_A(E_B(M))` for
     *every* bijective cryptosystem (Davis 2001): Eve strips `E_A` publicly and re-signs with her
     own private key `D_E`, causing Bob to accept Alice's confidential plaintext `M` as coming
     from Eve without Eve ever knowing `D_A`, `D_B`, or `M`.
  6. **Unauthenticated public-key delivery MITM** (`handshake_mitm_unauthenticated_key_delivery`):
     substituting `E_E` when Alice requests `E_B` (Section 4.2) lets Eve recover `M` and
     re-encrypt to Bob.
* **Non-degenerate intended-domain witnesses**: concrete RSA keys (`N = 143, 77, 221`) witnessing
  joint satisfiability of honest execution, modulus-mismatch failure, surreptitious forwarding,
  and multiplicative forgery.
-/

namespace Papers.arxiv_1906_08139

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### Positive Security Boundary: Uniqueness & One-Way Target Inversion -/

/-- Exact target-packet uniqueness for the concrete RSA handshake: whenever
`descB.modulus ≤ descA.modulus` and `s < descA.modulus`, packet `s` verifies to `E_B(m)` if and
only if `s = D_A(E_B(m))`. -/
theorem rsaHandshake_target_inversion_unique (descA descB : RSADesc)
    (hmod : descB.modulus ≤ descA.modulus) {s : ℕ} (hs : s < descA.modulus) (m : ℕ) :
    rsaHandshakeVerify descA.publicKey s = rsaEval descB.modulus descB.e m ↔
      s = rsaHandshakeSend descA descB.publicKey m := by
  constructor
  · intro hv
    have h1 := congrArg (rsaInvert descA.modulus descA.d) hv
    rw [rsaInvert_rsaHandshakeVerify descA hs,
      rsaInvert_rsaEval_eq_handshakeSend descA descB.publicKey m] at h1
    exact h1
  · rintro rfl
    exact rsaHandshake_verify_eq descA descB hmod m

/-- Recall of `Cslib.Crypto.oneWay_rsaTrapdoor_iff`: inverting `rsaTrapdoor` on a uniform random
target without signing queries is hard if and only if `RSAOneWay` holds. -/
theorem rsaHandshake_oneWay_iff_rsaOneWay (gen : RSAGen) :
    TrapdoorFunction.OneWay (fun n => rsaTrapdoor (gen n)) encRSAPublicKey
      RSAPublicKey.encResidue RSAPublicKey.encResidue ↔ RSAOneWay gen :=
  oneWay_rsaTrapdoor_iff gen

/-! ### Counterexamples to Unqualified Authenticity (Section 4.2) -/

/-- Zero-query fixed-point forgery on `m = 0`: for every pair of RSA keys `descA, descB`, packet
`0` is an exact valid handshake packet for message `0`, constructible without `descA.d`. -/
theorem rsaHandshake_zero_forgery (descA descB : RSADesc) :
    rsaHandshakeVerify descA.publicKey 0 = rsaEval descB.modulus descB.e 0 ∧
      rsaHandshakeReceive descA.publicKey descB 0 = 0 ∧
      0 = rsaHandshakeSend descA descB.publicKey 0 := by
  have heB : rsaEval descB.modulus descB.e 0 = 0 := by
    simp [rsaEval, zero_pow descB.e_pos.ne']
  exact ⟨by rw [rsaHandshakeVerify_zero, heB], rsaHandshakeReceive_zero descA descB,
    (rsaHandshakeSend_zero descA descB).symm⟩

/-- Zero-query fixed-point forgery on `m = 1`: for every pair of RSA keys `descA, descB`, packet
`1` is an exact valid handshake packet for message `1`, constructible without `descA.d`. -/
theorem rsaHandshake_one_forgery (descA descB : RSADesc) :
    rsaHandshakeVerify descA.publicKey 1 = rsaEval descB.modulus descB.e 1 ∧
      rsaHandshakeReceive descA.publicKey descB 1 = 1 ∧
      1 = rsaHandshakeSend descA descB.publicKey 1 := by
  have heB : rsaEval descB.modulus descB.e 1 = 1 := by
    simp [rsaEval, Nat.mod_eq_of_lt descB.modulus_gt_one]
  exact ⟨by rw [rsaHandshakeVerify_one, heB], rsaHandshakeReceive_one descA descB,
    (rsaHandshakeSend_one descA descB).symm⟩

/-- Zero-query existential forgery on the concrete RSA handshake: any packet `s < descA.modulus`
whose public verification value satisfies `rsaEval descA.modulus descA.e s < descB.modulus` is an
exact honest handshake packet `rsaHandshakeSend descA descB.publicKey m` for the message
`m = rsaHandshakeReceive descA.publicKey descB s < descB.modulus`, without knowing `descA.d`. -/
theorem rsaHandshake_existential_forgery_of_lt (descA descB : RSADesc) {s : ℕ}
    (hs : s < descA.modulus) (hfit : rsaEval descA.modulus descA.e s < descB.modulus) :
    rsaHandshakeReceive descA.publicKey descB s < descB.modulus ∧
      rsaHandshakeVerify descA.publicKey s =
        rsaEval descB.modulus descB.e (rsaHandshakeReceive descA.publicKey descB s) ∧
      s = rsaHandshakeSend descA descB.publicKey
        (rsaHandshakeReceive descA.publicKey descB s) := by
  have hm_lt : rsaHandshakeReceive descA.publicKey descB s < descB.modulus :=
    rsaHandshakeReceive_lt descA.publicKey descB s
  have hv :
      rsaEval descB.modulus descB.e (rsaHandshakeReceive descA.publicKey descB s) =
        rsaHandshakeVerify descA.publicKey s := by
    rw [rsaHandshakeReceive_eq_invert_verify, rsaHandshakeVerify_eq_eval]
    exact rsaEval_rsaInvert descB hfit
  refine ⟨hm_lt, hv.symm, ?_⟩
  rw [← rsaInvert_rsaEval_eq_handshakeSend, hv, rsaInvert_rsaHandshakeVerify descA hs]

/-- Recall of `Cslib.Crypto.eval_eufCmaExperiment_unhashedRSAExistentialForger`: unhashed RSA
signatures (`unhashedRSASignature descA`) suffer 0-query EUF-CMA existential forgery with
probability `1`. -/
theorem rsaSignature_existential_forgery_zero_queries (descA : RSADesc)
    (pick : ProbComp (Fin descA.modulus)) :
    (unhashedRSAExistentialForger descA.publicKey pick).IsQueryBounded 0 ∧
      ProbComp.eval ((unhashedRSASignature descA).eufCmaExperiment
        fun _ => unhashedRSAExistentialForger descA.publicKey pick) = PMF.pure true :=
  ⟨isQueryBounded_unhashedRSAExistentialForger descA.publicKey pick,
    eval_eufCmaExperiment_unhashedRSAExistentialForger descA pick⟩

/-- One-query universal blinding forgery on the concrete RSA handshake: for any chosen target
message `m < descB.modulus` (with `descB.modulus ≤ descA.modulus`) and any unit blinding factor
`r` coprime to `descA.modulus`, given a single Alice signature on the blinded value
`rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r`, unblinding recovers the
exact valid handshake packet `rsaHandshakeSend descA descB.publicKey m` without `descA.d`. -/
theorem rsaHandshake_universal_blinding_forgery (descA descB : RSADesc)
    (hmod : descB.modulus ≤ descA.modulus) {m r : ℕ} (hm : m < descB.modulus)
    (hr : Nat.Coprime r descA.modulus) :
    rsaUnblind descA.modulus r
        (rsaInvert descA.modulus descA.d
          (rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r)) =
      rsaHandshakeSend descA descB.publicKey m ∧
      rsaHandshakeVerify descA.publicKey
          (rsaUnblind descA.modulus r
            (rsaInvert descA.modulus descA.d
              (rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r))) =
        rsaEval descB.modulus descB.e m ∧
      rsaHandshakeReceive descA.publicKey descB
          (rsaUnblind descA.modulus r
            (rsaInvert descA.modulus descA.d
              (rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r))) = m := by
  have hc_lt : rsaEval descB.modulus descB.e m < descA.modulus :=
    lt_of_lt_of_le (Nat.mod_lt _ descB.modulus_pos) hmod
  have hblind_lt :
      rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r < descA.modulus :=
    Nat.mod_lt _ descA.modulus_pos
  have hσ_eval :
      rsaEval descA.modulus descA.e
        (rsaInvert descA.modulus descA.d
          (rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r)) =
        rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r :=
    rsaEval_rsaInvert descA hblind_lt
  have hverify :
      rsaHandshakeVerify descA.publicKey
        (rsaUnblind descA.modulus r
          (rsaInvert descA.modulus descA.d
            (rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r))) =
        rsaEval descB.modulus descB.e m := by
    rw [rsaHandshakeVerify_eq_eval, rsaEval_rsaUnblind descA.modulus_pos hr hσ_eval,
      Nat.mod_eq_of_lt hc_lt]
  have hforged_lt :
      rsaUnblind descA.modulus r
        (rsaInvert descA.modulus descA.d
          (rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r)) <
        descA.modulus :=
    Nat.mod_lt _ descA.modulus_pos
  have hforged_eq :
      rsaUnblind descA.modulus r
        (rsaInvert descA.modulus descA.d
          (rsaBlind descA.modulus descA.e (rsaEval descB.modulus descB.e m) r)) =
        rsaHandshakeSend descA descB.publicKey m :=
    (rsaHandshake_target_inversion_unique descA descB hmod hforged_lt m).mp hverify
  refine ⟨hforged_eq, hverify, ?_⟩
  rw [hforged_eq]
  exact rsaHandshake_decrypt_eq descA descB hmod hm

/-- Recall of `Cslib.Crypto.eval_eufCmaExperiment_unhashedRSAUniversalForger_sub_one`: unhashed
RSA signatures suffer 1-query EUF-CMA universal forgery for every target residue with probability
`1`. -/
theorem rsaSignature_universal_forgery_one_query (descA : RSADesc) (c : Fin descA.modulus) :
    (unhashedRSAUniversalForger descA.publicKey c (pure (descA.modulus - 1))).IsQueryBounded 1 ∧
      ProbComp.eval ((unhashedRSASignature descA).eufCmaExperiment
        fun _ => unhashedRSAUniversalForger descA.publicKey c (pure (descA.modulus - 1))) =
        PMF.pure true :=
  ⟨isQueryBounded_unhashedRSAUniversalForger descA.publicKey c (pure (descA.modulus - 1)),
    eval_eufCmaExperiment_unhashedRSAUniversalForger_sub_one descA c⟩

/-- Two-query multiplicative homomorphic forgery on the concrete RSA handshake (combining
Section 3.2 and Section 4.2): when `descA.modulus = descB.modulus`, multiplying two honest
packets `s₁, s₂` modulo `N` yields the exact valid handshake packet for `m₁ * m₂ % N`, without
knowing `descA.d`. -/
theorem rsaHandshake_multiplicative_forgery (descA descB : RSADesc)
    (hmod : descA.modulus = descB.modulus) (m₁ m₂ : ℕ) :
    rsaHandshakeSend descA descB.publicKey m₁ *
          rsaHandshakeSend descA descB.publicKey m₂ % descA.modulus =
        rsaHandshakeSend descA descB.publicKey (m₁ * m₂ % descB.modulus) ∧
      rsaHandshakeVerify descA.publicKey
          (rsaHandshakeSend descA descB.publicKey m₁ *
            rsaHandshakeSend descA descB.publicKey m₂ % descA.modulus) =
        rsaEval descB.modulus descB.e (m₁ * m₂ % descB.modulus) ∧
      rsaHandshakeReceive descA.publicKey descB
          (rsaHandshakeSend descA descB.publicKey m₁ *
            rsaHandshakeSend descA descB.publicKey m₂ % descA.modulus) =
        m₁ * m₂ % descB.modulus := by
  have hmul := rsaHandshakeSend_mul_mod_eq descA descB.publicKey m₁ m₂
  have hprod :
      rsaEval descB.modulus descB.e (m₁ * m₂ % descB.modulus) =
        rsaEval descB.modulus descB.e m₁ * rsaEval descB.modulus descB.e m₂ % descB.modulus := by
    rw [← rsaEval_mul descB.modulus descB.e m₁ m₂]
    exact (Nat.pow_mod (m₁ * m₂) descB.e descB.modulus).symm
  have hforged_eq :
      rsaHandshakeSend descA descB.publicKey m₁ *
          rsaHandshakeSend descA descB.publicKey m₂ % descA.modulus =
        rsaHandshakeSend descA descB.publicKey (m₁ * m₂ % descB.modulus) := by
    rw [hmul, ← rsaInvert_rsaEval_eq_handshakeSend, hprod]
    dsimp only [RSADesc.publicKey]
    rw [← hmod]
    exact Nat.pow_mod _ descA.d descA.modulus
  refine ⟨hforged_eq, ?_, ?_⟩
  · rw [hforged_eq]
    exact rsaHandshake_verify_eq descA descB hmod.ge (m₁ * m₂ % descB.modulus)
  · rw [hforged_eq]
    exact rsaHandshake_decrypt_eq descA descB hmod.ge (Nat.mod_lt _ descB.modulus_pos)

/-- Recall of `Cslib.Crypto.eval_eufCmaExperiment_rsaMultiplicativeForger`: multiplicative
forgery wins EUF-CMA with 2 signing queries and probability `1`. -/
theorem rsaSignature_multiplicative_forgery_two_queries {M : Type} [DecidableEq M]
    (descA : RSADesc) (H : M → ℕ) {m₁ m₂ m₃ : M}
    (hH : H m₃ ≡ H m₁ * H m₂ [MOD descA.modulus]) (h₁ : m₃ ≠ m₁) (h₂ : m₃ ≠ m₂) :
    (rsaMultiplicativeForger descA.publicKey m₁ m₂ m₃).IsQueryBounded 2 ∧
      ProbComp.eval ((rsaSignature descA H).eufCmaExperiment
        fun pk => rsaMultiplicativeForger pk m₁ m₂ m₃) = PMF.pure true :=
  ⟨isQueryBounded_rsaMultiplicativeForger descA.publicKey m₁ m₂ m₃,
    eval_eufCmaExperiment_rsaMultiplicativeForger descA H hH h₁ h₂⟩

/-- Eve's surreptitious-forwarding transformation in the abstract Encrypt-then-Sign protocol:
strip Alice's signature using Alice's public key `aliceKey` and re-sign with Eve's private key
`eveKey.symm`. -/
def handshakeSurreptitiousForge {C S_A S_E : Type*} (aliceKey : S_A ≃ C) (eveKey : S_E ≃ C)
    (packet : S_A) : S_E :=
  eveKey.symm (handshakeVerify aliceKey packet)

/-- Abstract surreptitious-forwarding / identity-stripping attack (Davis 2001): in any bijective
Encrypt-then-Sign protocol `M₁ = D_A(E_B(M))`, an adversary Eve who intercepts Alice's packet
strips Alice's signature using Alice's *public* key `aliceKey` and re-signs with Eve's own private
key `eveKey.symm`. Bob then verifies the forged packet under Eve's public key and recovers Alice's
confidential plaintext `m`, without Eve ever knowing `aliceKey.symm`, `bobKey.symm`, or `m`. -/
theorem handshake_surreptitious_forwarding {M C S_A S_E : Type*} (aliceKey : S_A ≃ C)
    (bobKey : M ≃ C) (eveKey : S_E ≃ C) (m : M) :
    handshakeSurreptitiousForge aliceKey eveKey (handshakeSend aliceKey bobKey m) =
        handshakeSend eveKey bobKey m ∧
      handshakeVerify eveKey
          (handshakeSurreptitiousForge aliceKey eveKey (handshakeSend aliceKey bobKey m)) =
        bobKey m ∧
      handshakeReceive eveKey bobKey
          (handshakeSurreptitiousForge aliceKey eveKey (handshakeSend aliceKey bobKey m)) = m := by
  have hstrip : handshakeVerify aliceKey (handshakeSend aliceKey bobKey m) = bobKey m :=
    handshake_verify_eq aliceKey bobKey m
  have hforged :
      handshakeSurreptitiousForge aliceKey eveKey (handshakeSend aliceKey bobKey m) =
        handshakeSend eveKey bobKey m := by
    change eveKey.symm (handshakeVerify aliceKey (handshakeSend aliceKey bobKey m)) = _
    rw [hstrip, symm_apply_bobKey_eq_handshakeSend]
  refine ⟨hforged, ?_, ?_⟩
  · rw [hforged]
    exact handshake_verify_eq eveKey bobKey m
  · rw [hforged]
    exact handshake_decrypt_eq eveKey bobKey m

/-- Eve's concrete RSA surreptitious-forwarding transformation: strip Alice's RSA signature using
only `pkA` and re-sign using Eve's private RSA key `descE`. -/
def rsaHandshakeSurreptitiousForge (pkA : RSAPublicKey) (descE : RSADesc) (packet : ℕ) : ℕ :=
  rsaInvert descE.modulus descE.d (rsaHandshakeVerify pkA packet)

/-- Concrete RSA surreptitious-forwarding attack: for any RSA keys `descA, descB, descE` with
`descB.modulus ≤ descA.modulus` and `descB.modulus ≤ descE.modulus`, Eve strips Alice's signature
using only `descA.publicKey` and re-signs with `descE.d`, causing Bob to accept Alice's plaintext
`m` as originating from Eve. -/
theorem rsaHandshake_surreptitious_forwarding (descA descB descE : RSADesc)
    (hmodA : descB.modulus ≤ descA.modulus) (hmodE : descB.modulus ≤ descE.modulus)
    {m : ℕ} (hm : m < descB.modulus) :
    rsaHandshakeSurreptitiousForge descA.publicKey descE
          (rsaHandshakeSend descA descB.publicKey m) =
        rsaHandshakeSend descE descB.publicKey m ∧
      rsaHandshakeVerify descE.publicKey
          (rsaHandshakeSurreptitiousForge descA.publicKey descE
            (rsaHandshakeSend descA descB.publicKey m)) =
        rsaEval descB.modulus descB.e m ∧
      rsaHandshakeReceive descE.publicKey descB
          (rsaHandshakeSurreptitiousForge descA.publicKey descE
            (rsaHandshakeSend descA descB.publicKey m)) = m := by
  have hstrip :
      rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m) =
        rsaEval descB.modulus descB.e m :=
    rsaHandshake_verify_eq descA descB hmodA m
  have hforged :
      rsaHandshakeSurreptitiousForge descA.publicKey descE
          (rsaHandshakeSend descA descB.publicKey m) =
        rsaHandshakeSend descE descB.publicKey m := by
    change rsaInvert descE.modulus descE.d
      (rsaHandshakeVerify descA.publicKey (rsaHandshakeSend descA descB.publicKey m)) = _
    rw [hstrip]
    exact rsaInvert_rsaEval_eq_handshakeSend descE descB.publicKey m
  refine ⟨hforged, ?_, ?_⟩
  · rw [hforged]
    exact rsaHandshake_verify_eq descE descB hmodE m
  · rw [hforged]
    exact rsaHandshake_decrypt_eq descE descB hmodE hm

/-- Active man-in-the-middle attack under unauthenticated public-key delivery (Section 4.2):
if Eve substitutes `eveKey` for `bobKey` when Alice requests Bob's encryption key, Alice sends
`D_A(E_E(m))`; Eve recovers `m` using only `aliceKey` (public) and `eveKey.symm` (Eve's own key),
and can forward `D_E(E_B(m))` to Bob. -/
theorem handshake_mitm_unauthenticated_key_delivery {M C S_A S_E : Type*} (aliceKey : S_A ≃ C)
    (bobKey : M ≃ C) (eveKey : M ≃ C) (eveSignKey : S_E ≃ C) (m : M) :
    handshakeReceive aliceKey eveKey (handshakeSend aliceKey eveKey m) = m ∧
      handshakeReceive eveSignKey bobKey
        (handshakeSend eveSignKey bobKey
          (handshakeReceive aliceKey eveKey (handshakeSend aliceKey eveKey m))) = m := by
  have hstolen : handshakeReceive aliceKey eveKey (handshakeSend aliceKey eveKey m) = m :=
    handshake_decrypt_eq aliceKey eveKey m
  refine ⟨hstolen, ?_⟩
  rw [hstolen]
  exact handshake_decrypt_eq eveSignKey bobKey m

/-! ### Non-Degenerate Concrete RSA Witnesses -/

/-- Sample non-degenerate RSA key for Alice (`p = 11`, `q = 13`, `N = 143`, `φ = 120`, `e = 7`,
`d = 103`, `7 * 103 = 721 ≡ 1 [MOD 120]`). -/
def aliceSampleKey : RSADesc where
  p := 11
  q := 13
  e := 7
  d := 103
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Second distinct non-degenerate RSA key on the same modulus `N = 143` (`e = 13`, `d = 37`,
`13 * 37 = 481 ≡ 1 [MOD 120]`) for witnessing shared-modulus multiplicative forgery. -/
def aliceSharedModulusKey : RSADesc where
  p := 11
  q := 13
  e := 13
  d := 37
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Sample non-degenerate RSA key for Bob (`p = 7`, `q = 11`, `N = 77`, `φ = 60`, `e = 7`,
`d = 43`, `7 * 43 = 301 ≡ 1 [MOD 60]`). -/
def bobSampleKey : RSADesc where
  p := 7
  q := 11
  e := 7
  d := 43
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Sample non-degenerate RSA key for Eve (`p = 13`, `q = 17`, `N = 221`, `φ = 192`, `e = 5`,
`d = 77`, `5 * 77 = 385 ≡ 1 [MOD 192]`). -/
def eveSampleKey : RSADesc where
  p := 13
  q := 17
  e := 5
  d := 77
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Joint non-vacuity witness on non-degenerate RSA keys (`N_B = 77 ≤ N_A = 143 ≤ N_E = 221`,
message `m = 42`): simultaneously inhabits honest RSA handshake correctness and concrete
surreptitious forwarding. -/
theorem nonvacuity_rsa_handshake_witness :
    bobSampleKey.modulus ≤ aliceSampleKey.modulus ∧
      bobSampleKey.modulus ≤ eveSampleKey.modulus ∧
      42 < bobSampleKey.modulus ∧
      rsaHandshakeReceive aliceSampleKey.publicKey bobSampleKey
        (rsaHandshakeSend aliceSampleKey bobSampleKey.publicKey 42) = 42 ∧
      rsaHandshakeReceive eveSampleKey.publicKey bobSampleKey
        (rsaHandshakeSurreptitiousForge aliceSampleKey.publicKey eveSampleKey
          (rsaHandshakeSend aliceSampleKey bobSampleKey.publicKey 42)) = 42 := by
  have hBA : bobSampleKey.modulus ≤ aliceSampleKey.modulus := by decide
  have hBE : bobSampleKey.modulus ≤ eveSampleKey.modulus := by decide
  have hm : 42 < bobSampleKey.modulus := by decide
  refine ⟨hBA, hBE, hm, rsaHandshake_decrypt_eq aliceSampleKey bobSampleKey hBA hm, ?_⟩
  exact (rsaHandshake_surreptitious_forwarding aliceSampleKey bobSampleKey eveSampleKey hBA hBE
    hm).2.2

/-- Non-vacuity witness for the modulus-mismatch sharpness theorem
(`rsaHandshake_fails_of_modulus_lt`), instantiated with `N_A = 77 < 143 = N_B`. -/
theorem nonvacuity_modulus_mismatch_witness :
    ∃ m : ℕ, m < aliceSampleKey.modulus ∧
      rsaHandshakeVerify bobSampleKey.publicKey
          (rsaHandshakeSend bobSampleKey aliceSampleKey.publicKey m) ≠
        rsaEval aliceSampleKey.modulus aliceSampleKey.e m ∧
      rsaHandshakeReceive bobSampleKey.publicKey aliceSampleKey
          (rsaHandshakeSend bobSampleKey aliceSampleKey.publicKey m) ≠ m :=
  rsaHandshake_fails_of_modulus_lt bobSampleKey aliceSampleKey (by decide)

/-- Non-vacuity witness for the two-query multiplicative homomorphic forgery
(`rsaHandshake_multiplicative_forgery`) on two distinct keys sharing modulus `N = 143` with
messages `m₁ = 3`, `m₂ = 5`, and forged product `m₃ = 15`. -/
theorem nonvacuity_multiplicative_forgery_witness :
    rsaHandshakeSend aliceSharedModulusKey aliceSampleKey.publicKey 3 *
          rsaHandshakeSend aliceSharedModulusKey aliceSampleKey.publicKey 5 %
          aliceSharedModulusKey.modulus =
        rsaHandshakeSend aliceSharedModulusKey aliceSampleKey.publicKey 15 ∧
      rsaHandshakeReceive aliceSharedModulusKey.publicKey aliceSampleKey
          (rsaHandshakeSend aliceSharedModulusKey aliceSampleKey.publicKey 3 *
            rsaHandshakeSend aliceSharedModulusKey aliceSampleKey.publicKey 5 %
            aliceSharedModulusKey.modulus) = 15 := by
  have h := rsaHandshake_multiplicative_forgery aliceSharedModulusKey aliceSampleKey rfl 3 5
  have h15 : 3 * 5 % aliceSampleKey.modulus = 15 := by decide
  simpa only [h15] using And.intro h.1 h.2.2

end Papers.arxiv_1906_08139
