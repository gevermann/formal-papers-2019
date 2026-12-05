module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Morais, Tommy Koens, Cees van Wijk,
   Aleksei Koren, "A Survey on Zero Knowledge Range Proofs and Applications", arXiv:1907.06381,
   https://arxiv.org/abs/1907.06381. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_06381.Fundamentals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signature-Based Zero-Knowledge Set Membership and Range Proofs (Section 4.2)

This module formalizes Section 4.2 (`\label{ccs08}`, `main.tex:491-608`) of Morais, Koens,
van Wijk, and Koren (`arXiv:1907.06381`), covering Boneh–Boyen signatures, Camenisch–Chaabouni–
shelat (CCS08) Zero-Knowledge Set Membership (`ZKSM`, Algorithms 11–13), base-`u` Signature-Based
Range Proofs (`ZKRP`, Algorithms 14–16), and the two-instance reduction for arbitrary intervals
`[a, b)` (`main.tex:607`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* **Boneh–Boyen Signatures (`main.tex:496-498`)**: `bbSign`, `bbVerify`.
* **Algorithms 11–13 (`ssmalg`, `psmalg`, `vsmalg`, `main.tex:500-543`)**: `setupZKSM`, `ZKSMRel`,
  `zksmSigma`, `zksmExtract`, `zksmSimulate`, `ZKSMProof`, `proveZKSM`, `verifyZKSM`.
* **Algorithms 14–16 (`srpsmalg`, `prpsmalg`, `vrpsmalg`, `main.tex:546-605`)**: `baseUDigit`,
  `baseUVal`, `setupZKRP`, `ZKRPRel`, `zkrpSigma`, `zkrpExtract`, `zkrpSimulate`, `ZKRPProof`,
  `proveZKRP`, `verifyZKRP`.

## Main results

* `bbVerify_bbSign`, `bbVerify_eq_true_iff_qsdh`: completeness and exact `q`-SDH equivalence of
  Boneh–Boyen signature verification.
* `zksmSigma_complete`, `zksmSigma_specialSoundness`, `zksmSigma_specialHVZK`,
  `zksm_extract_signature_or_key`, `zksm_fiatShamir_complete`, `verifyZKSM_proveZKSM`: full
  completeness, special soundness (with Boneh–Boyen signature unblinding), perfect special HVZK,
  and Fiat–Shamir ROM completeness for `ZKSM`.
* `baseUVal_baseUDigit`, `baseUVal_lt_pow`: exactness of base-`u` decomposition on `[0, u^ℓ)`.
* `zkrpSigma_complete`, `zkrpSigma_specialSoundness`, `zkrpSigma_specialHVZK`,
  `zkrp_fiatShamir_complete`, `verifyZKRP_proveZKRP`: full completeness, special soundness,
  perfect special HVZK, and Fiat–Shamir ROM completeness for `ZKRP`.
* `mem_Ico_iff_shifted_mem_Ico`, `not_shifted_at_left_of_width_gt`,
  `not_exists_shifted_of_width_ge_two_mul`, `shifted_pedersen_openings`,
  `section5_ccs08_interval_valid`: exact equivalence for arbitrary-interval reduction `[a, b)`
  (`main.tex:607`) and Section 5 parameter validity check (`main.tex:946`).
* `baseU_inclusive_bound_exceeds`, `verifyZKRP_literal_prod_fails`: witnesses for compiled-source
  typos at `main.tex:548` and `main.tex:603`.
-/

public section

namespace Papers.arxiv_1907_06381

open scoped Papers.arxiv_1907_06381
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability

/-! ### Boneh–Boyen Signatures (`main.tex:496-498`) -/

section BonehBoyen

variable {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p)

/-- Section 4.2 (`main.tex:496`): Boneh–Boyen signature `σ = g^{1/(x + m)}` (written additively
as `(x + m)⁻¹ • g`), valid whenever `x + m ≠ 0` in `ZMod p`. -/
def bbSign (x m : ZMod p) : bp.G :=
  (x + m)⁻¹ • bp.g

/-- Section 4.2 (`main.tex:496`): Boneh–Boyen verification `e(σ, y · g^m) = e(g, g)`. -/
def bbVerify (y : bp.G) (m : ZMod p) (σ : bp.G) : Bool :=
  decide (bp.e σ (y + m • bp.g) = bp.e bp.g bp.g)

/-- **Completeness of Boneh–Boyen signatures** (`main.tex:496`): for `y = x • g` and `x + m ≠ 0`,
`bbVerify bp y m (bbSign bp x m) = true`. -/
theorem bbVerify_bbSign {x m : ZMod p} (hxm : x + m ≠ 0) :
    bbVerify bp (x • bp.g) m (bbSign bp x m) = true := by
  simp only [bbVerify, bbSign, ← add_smul, SymmetricPairing.e_smul_smul, inv_mul_cancel₀ hxm,
    one_smul, decide_true]

/-- **Exact `q`-SDH characterization of Boneh–Boyen verification** (`main.tex:496-498`):
a pair `(m, σ)` passes `bbVerify bp (x • g)` if and only if it is a `q`-SDH solution for `x`. -/
theorem bbVerify_eq_true_iff_qsdh (x m : ZMod p) (σ : bp.G) :
    bbVerify bp (x • bp.g) m σ = true ↔ IsQSDHSolution bp.toBilinearPairing x m σ := by
  simp only [bbVerify, decide_eq_true_eq]
  exact (isQSDHSolution_iff_pairing bp.toBilinearPairing x m σ).symm

/-- Uniqueness of Boneh–Boyen signatures when `x + m ≠ 0`: `σ` verifies iff `σ = bbSign bp x m`.
-/
theorem bbVerify_eq_true_iff_eq_bbSign {x m : ZMod p} (hxm : x + m ≠ 0) (σ : bp.G) :
    bbVerify bp (x • bp.g) m σ = true ↔ σ = bbSign bp x m := by
  rw [bbVerify_eq_true_iff_qsdh, isQSDHSolution_iff bp.toBilinearPairing x m σ]
  simp only [SymmetricPairing.toBilinearPairing_g₁, bbSign]
  exact and_iff_right hxm

/-- No Boneh–Boyen signature verifies for the forbidden message `m = -x`. -/
theorem bbVerify_false_of_add_eq_zero {x m : ZMod p} (hxm : x + m = 0) (σ : bp.G) :
    bbVerify bp (x • bp.g) m σ = false := by
  simp only [bbVerify, ← add_smul, hxm, zero_smul, map_zero, decide_eq_false_iff_not]
  exact bp.nondegenerate.symm

end BonehBoyen

/-! ### Algorithms 11–13: Zero-Knowledge Set Membership `ZKSM` (`main.tex:500-543`) -/

section ZKSM

variable {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p)

/-- Algorithm 11 (`\label{ssmalg}`, `main.tex:500-513`): `Setup_ZKSM` outputs public key
`y = x • g` and Boneh–Boyen signature table `A_i = (x + i)⁻¹ • g` for `i ∈ S`. -/
def setupZKSM (x : ZMod p) : bp.G × (ZMod p → bp.G) :=
  (x • bp.g, fun i => bbSign bp x i)

/-- Relation proved by the `ZKSM` Sigma protocol (`main.tex:515-543`): witness `(δ, τ, γ)`
satisfies `C = δ • g + γ • h` and `e(V, y + δ • g) = τ • e(g, g)` (which unblinds to a valid
Boneh–Boyen signature `τ⁻¹ • V` on `δ` whenever `τ ≠ 0`). -/
def ZKSMRel (h y : bp.G) (w : ZMod p × ZMod p × ZMod p) (stmt : bp.G × bp.G) : Prop :=
  stmt.1 = w.1 • bp.g + w.2.2 • h ∧
    bp.e stmt.2 (y + w.1 • bp.g) = w.2.1 • bp.e bp.g bp.g

/-- Honest blinded-signature witness construction from `Setup_ZKSM`: given `δ` with `x + δ ≠ 0`,
blinding `A_δ = bbSign bp x δ` by `τ` yields `(C, V)` satisfying `ZKSMRel`. -/
theorem zksmRel_of_bbSign (h : bp.G) {x δ : ZMod p} (hxδ : x + δ ≠ 0) (τ γ : ZMod p) :
    ZKSMRel bp h (x • bp.g) (δ, τ, γ) (δ • bp.g + γ • h, τ • bbSign bp x δ) := by
  refine ⟨rfl, ?_⟩
  rw [bbSign, smul_smul, ← add_smul, SymmetricPairing.e_smul_smul, mul_assoc,
    inv_mul_cancel₀ hxδ, mul_one]

/-- **Unblinding lemma (`main.tex:494, 515-543`)**: any witness `(δ, τ, γ)` satisfying `ZKSMRel`
for `y = x • g` yields either (if `τ ≠ 0`) a valid Boneh–Boyen signature `τ⁻¹ • V` on `δ`
(a `q`-SDH solution), or (if `τ = 0` and `V ≠ 0`) secret-key recovery `x = -δ`. -/
theorem zksm_extract_signature_or_key (h : bp.G) {x δ τ γ : ZMod p} {C V : bp.G}
    (hrel : ZKSMRel bp h (x • bp.g) (δ, τ, γ) (C, V)) :
    (τ ≠ 0 → bbVerify bp (x • bp.g) δ (τ⁻¹ • V) = true) ∧
      (τ = 0 → V ≠ 0 → x = -δ) := by
  refine ⟨fun hτ => ?_, fun hτ hV => ?_⟩
  · simp only [bbVerify, map_smul, LinearMap.smul_apply, hrel.2, smul_smul,
      inv_mul_cancel₀ hτ, one_smul, decide_true]
  · have hzero : bp.e V ((x + δ) • bp.g) = 0 := by
      simpa only [add_smul, hτ, zero_smul] using hrel.2
    obtain ⟨v, rfl⟩ := bp.smul_g_surjective V
    have hv : v ≠ 0 := fun h0 => hV (by simp [h0])
    rw [SymmetricPairing.e_smul_smul] at hzero
    have hmul : v * (x + δ) = 0 := by
      apply bp.smul_target_injective
      simpa only [zero_smul] using hzero
    have hsum : x + δ = 0 := (mul_eq_zero.mp hmul).resolve_left hv
    exact eq_neg_of_add_eq_zero_left hsum

/-- Interactive Sigma protocol underlying Algorithms 12–13 (`psmalg`, `vsmalg`,
`main.tex:515-543`). -/
noncomputable def zksmSigma (h y : bp.G) :
    SigmaProtocol (ZMod p × ZMod p × ZMod p) (bp.G × bp.G) (bp.Gₜ × bp.G) (ZMod p)
      (ZMod p × ZMod p × ZMod p) where
  State := ZMod p × ZMod p × ZMod p
  commit _ stmt :=
    (PMF.uniformOfFintype (ZMod p × ZMod p × ZMod p)).map fun stm =>
      let (s, t, m) := stm
      (((-s) • bp.e stmt.2 bp.g + t • bp.e bp.g bp.g, s • bp.g + m • h), (s, t, m))
  respond w _ st c := (st.1 - w.1 * c, st.2.1 - w.2.1 * c, st.2.2 - w.2.2 * c)
  verify stmt comm c resp :=
    decide (comm.2 = c • stmt.1 + resp.2.2 • h + resp.1 • bp.g ∧
      comm.1 = c • bp.e stmt.2 y + (-resp.1) • bp.e stmt.2 bp.g + resp.2.1 • bp.e bp.g bp.g)

/-- Special-soundness witness extractor for `zksmSigma`. -/
def zksmExtract (_ : bp.G × bp.G) (_ : bp.Gₜ × bp.G) (c : ZMod p)
    (z : ZMod p × ZMod p × ZMod p) (c' : ZMod p) (z' : ZMod p × ZMod p × ZMod p) :
    ZMod p × ZMod p × ZMod p :=
  let inv := (c - c')⁻¹
  (inv * (z'.1 - z.1), inv * (z'.2.1 - z.2.1), inv * (z'.2.2 - z.2.2))

/-- Special-HVZK perfect simulator for `zksmSigma`. -/
noncomputable def zksmSimulate (h y : bp.G) (stmt : bp.G × bp.G) (c : ZMod p) :
    PMF ((bp.Gₜ × bp.G) × (ZMod p × ZMod p × ZMod p)) :=
  (PMF.uniformOfFintype (ZMod p × ZMod p × ZMod p)).map fun z =>
    ((c • bp.e stmt.2 y + (-z.1) • bp.e stmt.2 bp.g + z.2.1 • bp.e bp.g bp.g,
      c • stmt.1 + z.2.2 • h + z.1 • bp.g), z)

/-- Verification characterization for `zksmSigma`. -/
theorem zksmSigma_accepts_iff (h y : bp.G) {stmt : bp.G × bp.G} {comm : bp.Gₜ × bp.G}
    {c : ZMod p} {resp : ZMod p × ZMod p × ZMod p} :
    (zksmSigma bp h y).Accepts stmt comm c resp ↔
      comm.2 = c • stmt.1 + resp.2.2 • h + resp.1 • bp.g ∧
      comm.1 = c • bp.e stmt.2 y + (-resp.1) • bp.e stmt.2 bp.g + resp.2.1 • bp.e bp.g bp.g := by
  simp only [SigmaProtocol.Accepts, zksmSigma, decide_eq_true_eq]

/-- **Completeness of `zksmSigma`** (Algorithms 12–13, `main.tex:515-543`). -/
theorem zksmSigma_complete (h y : bp.G) :
    (zksmSigma bp h y).Complete (ZKSMRel bp h y) := by
  intro ⟨δ, τ, γ⟩ ⟨C, V⟩ ⟨hC, hV⟩ c tz htz
  dsimp only at hC hV
  simp only [SigmaProtocol.transcript, zksmSigma, PMF.map_comp, PMF.mem_support_map_iff,
    Function.comp_def] at htz
  obtain ⟨⟨s, t, m⟩, -, rfl⟩ := htz
  rw [zksmSigma_accepts_iff]
  dsimp only
  constructor
  · rw [hC, smul_add, smul_smul, smul_smul, sub_smul, sub_smul]
    have h1 : c * δ = δ * c := mul_comm c δ
    have h2 : c * γ = γ * c := mul_comm c γ
    rw [h1, h2]
    abel
  · have hVe : bp.e V y + δ • bp.e V bp.g = τ • bp.e bp.g bp.g := by
      simpa only [map_add, map_smul] using hV
    have hVy : bp.e V y = τ • bp.e bp.g bp.g - δ • bp.e V bp.g := eq_sub_of_add_eq hVe
    rw [hVy, smul_sub, smul_smul, smul_smul, neg_sub, sub_smul, sub_smul]
    have h1 : c * τ = τ * c := mul_comm c τ
    have h2 : c * δ = δ * c := mul_comm c δ
    rw [h1, h2]
    simp only [neg_smul]
    abel

/-- **Special soundness of `zksmSigma`** (`main.tex:515-543`): two accepting transcripts with
common `(a, D)` and distinct challenges `c ≠ c'` extract a witness `(δ, τ, γ)` satisfying
`ZKSMRel bp h y`. -/
theorem zksmSigma_specialSoundness (h y : bp.G) :
    (zksmSigma bp h y).SpecialSoundness (ZKSMRel bp h y) (zksmExtract bp) := by
  intro ⟨C, V⟩ ⟨a, D⟩ c ⟨zδ, zτ, zγ⟩ c' ⟨zδ', zτ', zγ'⟩ hcc' hacc hacc'
  rw [zksmSigma_accepts_iff] at hacc hacc'
  have hne : c - c' ≠ 0 := sub_ne_zero.mpr hcc'
  dsimp only at hacc hacc'
  constructor
  · have hD : (c - c') • C = (zδ' - zδ) • bp.g + (zγ' - zγ) • h := by
      have hsub := congrArg (· - (c' • C + zγ' • h + zδ' • bp.g)) (hacc.1.symm.trans hacc'.1)
      simp only [sub_self] at hsub
      rw [sub_smul, sub_smul, sub_smul]
      have hzero : (c • C - c' • C) - ((zδ' • bp.g - zδ • bp.g) + (zγ' • h - zγ • h)) = 0 := by
        calc
          (c • C - c' • C) - ((zδ' • bp.g - zδ • bp.g) + (zγ' • h - zγ • h))
              = (c • C + zγ • h + zδ • bp.g) - (c' • C + zγ' • h + zδ' • bp.g) := by abel
          _ = 0 := hsub
      exact sub_eq_zero.mp hzero
    have hC := congrArg ((c - c')⁻¹ • ·) hD
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_add] at hC
    simpa only [zksmExtract] using hC
  · have ha : (c - c') • bp.e V y + (zδ' - zδ) • bp.e V bp.g = (zτ' - zτ) • bp.e bp.g bp.g := by
      have hsub := congrArg (· - (c' • bp.e V y + (-zδ') • bp.e V bp.g + zτ' • bp.e bp.g bp.g))
        (hacc.2.symm.trans hacc'.2)
      simp only [sub_self] at hsub
      rw [sub_smul, sub_smul, sub_smul]
      have hzero : ((c • bp.e V y - c' • bp.e V y) + (zδ' • bp.e V bp.g - zδ • bp.e V bp.g)) -
          (zτ' • bp.e bp.g bp.g - zτ • bp.e bp.g bp.g) = 0 := by
        calc
          ((c • bp.e V y - c' • bp.e V y) + (zδ' • bp.e V bp.g - zδ • bp.e V bp.g)) -
              (zτ' • bp.e bp.g bp.g - zτ • bp.e bp.g bp.g)
              = (c • bp.e V y + (-zδ) • bp.e V bp.g + zτ • bp.e bp.g bp.g) -
                (c' • bp.e V y + (-zδ') • bp.e V bp.g + zτ' • bp.e bp.g bp.g) := by
                simp only [neg_smul]; abel
          _ = 0 := hsub
      exact sub_eq_zero.mp hzero
    have hV := congrArg ((c - c')⁻¹ • ·) ha
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul] at hV
    simpa only [zksmExtract, map_add, map_smul] using hV

/-- **Perfect special HVZK of `zksmSigma`** (`main.tex:291, 515-543`): `zksmSimulate` outputs
accepting transcripts with the exact distribution of honest transcripts at every fixed challenge.
-/
theorem zksmSigma_specialHVZK (h y : bp.G) :
    (zksmSigma bp h y).SpecialHVZK (ZKSMRel bp h y) (zksmSimulate bp h y) where
  accepts stmt c tz htz := by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    rw [zksmSigma_accepts_iff]
    exact ⟨rfl, rfl⟩
  transcript_eq w stmt hrel c := by
    rcases w with ⟨δ, τ, γ⟩
    rcases stmt with ⟨C, V⟩
    rcases hrel with ⟨hC, hV⟩
    dsimp only at hC hV
    simp only [SigmaProtocol.transcript, zksmSigma, zksmSimulate, PMF.map_comp]
    let e : (ZMod p × ZMod p × ZMod p) ≃ (ZMod p × ZMod p × ZMod p) :=
      { toFun := fun stm => (stm.1 - δ * c, stm.2.1 - τ * c, stm.2.2 - γ * c)
        invFun := fun z => (z.1 + δ * c, z.2.1 + τ * c, z.2.2 + γ * c)
        left_inv := fun ⟨s, t, m⟩ => by simp [sub_add_cancel]
        right_inv := fun ⟨z₁, z₂, z₃⟩ => by simp [add_sub_cancel_right] }
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    congr 1
    funext ⟨s, t, m⟩
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
    have hVe : bp.e V y + δ • bp.e V bp.g = τ • bp.e bp.g bp.g := by
      simpa only [map_add, map_smul] using hV
    have hVy : bp.e V y = τ • bp.e bp.g bp.g - δ • bp.e V bp.g := eq_sub_of_add_eq hVe
    constructor
    · rw [hVy, smul_sub, smul_smul, smul_smul, neg_sub, sub_smul, sub_smul,
        mul_comm c τ, mul_comm c δ]
      simp only [neg_smul]
      abel
    · rw [hC, smul_add, smul_smul, smul_smul, sub_smul, sub_smul, mul_comm c δ, mul_comm c γ]
      abel

/-- **Fiat–Shamir ROM completeness of `ZKSM`** (`main.tex:282, 526, 541`): compiling `zksmSigma`
with `fiatShamirNIZKProve` / `fiatShamirNIZKVerify` accepts with probability `1`. -/
theorem zksm_fiatShamir_complete (h y : bp.G) {w : ZMod p × ZMod p × ZMod p}
    {stmt : bp.G × bp.G} (hrel : ZKSMRel bp h y w stmt)
    (cache : List (((bp.G × bp.G) × (bp.Gₜ × bp.G)) × ZMod p)) :
    (do
      let coins ← (zksmSigma bp h y).commit w stmt
      let (π, cache') ← (OracleComp.interpret (ROMSignature.oracle (ZMod p))
        (SigmaProtocol.fiatShamirNIZKProve (zksmSigma bp h y) w stmt coins)).run cache
      let (ok, _) ← (OracleComp.interpret (ROMSignature.oracle (ZMod p))
        (SigmaProtocol.fiatShamirNIZKVerify (zksmSigma bp h y) stmt π)).run cache'
      return ok) = PMF.pure true :=
  SigmaProtocol.fiatShamirNIZK_complete (zksmSigma_complete bp h y) hrel cache

/-- Proof tuple `(V, a, D, z_δ, z_τ, z_γ)` output by Algorithm 12 (`\label{psmalg}`,
`main.tex:530`). -/
@[ext]
structure ZKSMProof (bp : SymmetricPairing p) where
  /-- Blinded signature `V = A_δ^τ`. -/
  V : bp.G
  /-- Pairing commitment `a = e(V, g)^{-s} e(g, g)^t`. -/
  a : bp.Gₜ
  /-- Pedersen commitment mask `D = g^s h^m`. -/
  D : bp.G
  /-- Masked secret `z_δ = s - δ c`. -/
  zδ : ZMod p
  /-- Masked blinding exponent `z_τ = t - τ c`. -/
  zτ : ZMod p
  /-- Masked commitment randomness `z_γ = m - γ c`. -/
  zγ : ZMod p

/-- Algorithm 12 (`\label{psmalg}`, `main.tex:515-532`): Non-interactive `Prove_ZKSM` with
explicit hash function `H : G × Gₜ × G → ZMod p`. -/
def proveZKSM (h : bp.G) (H : bp.G × bp.Gₜ × bp.G → ZMod p) (A : ZMod p → bp.G)
    (δ γ τ s t m : ZMod p) : ZKSMProof bp :=
  let V := τ • A δ
  let a := (-s) • bp.e V bp.g + t • bp.e bp.g bp.g
  let D := s • bp.g + m • h
  let c := H (V, a, D)
  ⟨V, a, D, s - δ * c, t - τ * c, m - γ * c⟩

/-- Algorithm 13 (`\label{vsmalg}`, `main.tex:535-543`): Non-interactive `Verify_ZKSM`. -/
def verifyZKSM (h y : bp.G) (H : bp.G × bp.Gₜ × bp.G → ZMod p) (C : bp.G)
    (π : ZKSMProof bp) : Bool :=
  let c := H (π.V, π.a, π.D)
  decide (π.D = c • C + π.zγ • h + π.zδ • bp.g ∧
    π.a = c • bp.e π.V y + (-π.zδ) • bp.e π.V bp.g + π.zτ • bp.e bp.g bp.g)

/-- **Completeness of non-interactive `Prove_ZKSM` / `Verify_ZKSM`** (Algorithms 11–13,
`main.tex:500-543`). -/
theorem verifyZKSM_proveZKSM (h : bp.G) (H : bp.G × bp.Gₜ × bp.G → ZMod p)
    {x δ : ZMod p} (hxδ : x + δ ≠ 0) (γ τ s t m : ZMod p) :
    let (y, A) := setupZKSM bp x
    verifyZKSM bp h y H (δ • bp.g + γ • h) (proveZKSM bp h H A δ γ τ s t m) = true := by
  dsimp only [setupZKSM, verifyZKSM, proveZKSM]
  have hrel := zksmRel_of_bbSign bp h hxδ τ γ
  have hcomp := zksmSigma_complete bp h (x • bp.g)
  have hmem : (((-s) • bp.e (τ • bbSign bp x δ) bp.g + t • bp.e bp.g bp.g, s • bp.g + m • h),
      (s, t, m)) ∈ ((zksmSigma bp h (x • bp.g)).commit (δ, τ, γ)
        (δ • bp.g + γ • h, τ • bbSign bp x δ)).support := by
    change _ ∈ (PMF.map _ (PMF.uniformOfFintype _)).support
    rw [PMF.mem_support_map_iff]
    refine ⟨(s, t, m), ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact hcomp.accepts_of_mem_support_commit hrel hmem _

end ZKSM

/-! ### Base-`u` Decomposition and Algorithms 14–16: Signature-Based `ZKRP` (`main.tex:546-608`) -/

/-- `j`-th base-`u` digit `δ_j = ⌊δ / u^j⌋ mod u` of `δ : ℕ` (`main.tex:548, 574`). -/
def baseUDigit (u δ j : ℕ) : ℕ :=
  (δ / u ^ j) % u

/-- Value `∑_{j < ℓ} δ_j · u^j` represented by `ℓ` base-`u` digits (`main.tex:548, 574`). -/
def baseUVal (u ℓ : ℕ) (digits : Fin ℓ → ℕ) : ℕ :=
  ∑ j : Fin ℓ, digits j * u ^ j.val

/-- Every base-`u` digit is strictly less than `u` when `0 < u`. -/
theorem baseUDigit_lt {u : ℕ} (hu : 0 < u) (δ j : ℕ) :
    baseUDigit u δ j < u :=
  Nat.mod_lt _ hu

/-- **Exactness of base-`u` decomposition** (`main.tex:548-550`): every `δ ∈ [0, u^ℓ)` satisfies
`∑_{j < ℓ} δ_j u^j = δ` with `δ_j ∈ [0, u)`. -/
theorem baseUVal_baseUDigit {u : ℕ} (hu : 0 < u) :
    ∀ (ℓ δ : ℕ), δ < u ^ ℓ → baseUVal u ℓ (fun j => baseUDigit u δ j.val) = δ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro δ hδ
    simp only [pow_zero] at hδ
    simp only [baseUVal, Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ k ih =>
    intro δ hδ
    unfold baseUVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', baseUDigit, Nat.div_one]
    have hdiv : δ / u < u ^ k := by
      rw [Nat.div_lt_iff_lt_mul hu]
      simpa only [pow_succ, mul_comm] using hδ
    have htail : ∑ j : Fin k, (δ / (u * u ^ j.val)) % u * (u * u ^ j.val) =
        u * baseUVal u k (fun j => baseUDigit u (δ / u) j.val) := by
      unfold baseUVal baseUDigit
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [Nat.div_div_eq_div_mul]
      ring
    rw [htail, ih (δ / u) hdiv]
    exact Nat.mod_add_div δ u

/-- **Range soundness of base-`u` representation** (`main.tex:550`): if each digit `δ_j < u` for
`j ∈ {0, ..., ℓ - 1}`, then `∑_{j < ℓ} δ_j u^j < u^ℓ`. -/
theorem baseUVal_lt_pow {u ℓ : ℕ} {digits : Fin ℓ → ℕ} (hdig : ∀ j : Fin ℓ, digits j < u) :
    baseUVal u ℓ digits < u ^ ℓ := by
  induction ℓ with
  | zero =>
    simp [baseUVal]
  | succ k ih =>
    unfold baseUVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have h0 : digits 0 < u := hdig 0
    have hrest : ∑ j : Fin k, digits j.succ * (u * u ^ j.val) =
        u * baseUVal u k (fun j => digits j.succ) := by
      unfold baseUVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrest]
    have hk : baseUVal u k (fun j => digits j.succ) < u ^ k := ih (fun j => hdig j.succ)
    have hk1 : baseUVal u k (fun j => digits j.succ) + 1 ≤ u ^ k := hk
    calc
      digits 0 + u * baseUVal u k (fun j => digits j.succ)
          < u + u * baseUVal u k (fun j => digits j.succ) := Nat.add_lt_add_right h0 _
      _ = u * (baseUVal u k (fun j => digits j.succ) + 1) := by ring
      _ ≤ u * u ^ k := Nat.mul_le_mul_left u hk1

/-- **Formalization-note counterexample (`main.tex:548`)**: the inclusive upper bound
`0 ≤ j ≤ ℓ` written in `main.tex:548` allows values `≥ u^ℓ` (whereas Algorithms 15–16 correctly
index `j ∈ Z_ℓ = {0, ..., ℓ - 1}`). -/
theorem baseU_inclusive_bound_exceeds :
    ∃ (u ℓ : ℕ) (digits : Fin (ℓ + 1) → ℕ),
      (∀ j, digits j < u) ∧ u ^ ℓ ≤ ∑ j : Fin (ℓ + 1), digits j * u ^ j.val := by
  refine ⟨2, 1, ![0, 1], ?_, ?_⟩
  · intro j; fin_cases j <;> decide
  · decide

section ZKRP

variable {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p)

/-- Algorithm 14 (`\label{srpsmalg}`, `main.tex:553-566`): `Setup_ZKRP` outputs `y = x • g` and
Boneh–Boyen signatures `A_i = (x + i)⁻¹ • g` on digits `i ∈ Z_u`. -/
def setupZKRP (x : ZMod p) (u : ℕ) : bp.G × (Fin u → bp.G) :=
  (x • bp.g, fun i => bbSign bp x (i.val : ZMod p))

/-- Relation proved by the base-`u` `ZKRP` Sigma protocol (Algorithms 14–16, `main.tex:553-605`):
witness `(γ, δs, τs)` satisfies `C = (∑_{j < ℓ} u^j δ_j) • g + γ • h` and
`e(V_j, y + δ_j • g) = τ_j • e(g, g)` for every `j : Fin ℓ`. -/
def ZKRPRel (h y : bp.G) (u ℓ : ℕ)
    (w : ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p))
    (stmt : bp.G × (Fin ℓ → bp.G)) : Prop :=
  stmt.1 = (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * w.2.1 j) • bp.g + w.1 • h ∧
    ∀ j : Fin ℓ, bp.e (stmt.2 j) (y + w.2.1 j • bp.g) = w.2.2 j • bp.e bp.g bp.g

/-- Honest witness construction for `ZKRPRel` from a base-`u` decomposition of `δ < u^ℓ`. -/
theorem zkrpRel_of_lt_pow (h : bp.G) {x : ZMod p} {u ℓ δ : ℕ} (hu : 0 < u) (hδ : δ < u ^ ℓ)
    (hx : ∀ i : Fin u, x + (i.val : ZMod p) ≠ 0) (γ : ZMod p) (τs : Fin ℓ → ZMod p) :
    let δs : Fin ℓ → ZMod p := fun j => (baseUDigit u δ j.val : ZMod p)
    let Vs : Fin ℓ → bp.G := fun j => τs j • bbSign bp x (δs j)
    ZKRPRel bp h (x • bp.g) u ℓ (γ, δs, τs) ((δ : ZMod p) • bp.g + γ • h, Vs) := by
  dsimp only
  constructor
  · have hsum : (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (baseUDigit u δ j.val : ZMod p)) =
        (δ : ZMod p) := by
      have hnat := baseUVal_baseUDigit hu ℓ δ hδ
      have hcast : ((baseUVal u ℓ (fun j => baseUDigit u δ j.val) : ℕ) : ZMod p) = (δ : ZMod p) :=
        congrArg (Nat.cast : ℕ → ZMod p) hnat
      rw [← hcast]
      simp only [baseUVal, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum]
  · intro j
    dsimp only
    have hlt : baseUDigit u δ j.val < u := baseUDigit_lt hu δ j.val
    have hxj : x + (baseUDigit u δ j.val : ZMod p) ≠ 0 := hx ⟨baseUDigit u δ j.val, hlt⟩
    rw [bbSign, smul_smul, ← add_smul, SymmetricPairing.e_smul_smul, mul_assoc,
      inv_mul_cancel₀ hxj, mul_one]

/-- Interactive Sigma protocol underlying Algorithms 15–16 (`prpsmalg`, `vrpsmalg`,
`main.tex:568-605`), with the group exponentiation `(∑ j, u^j z_{δ_j}) • g` repairing `main.tex:603`
and `m` representing the aggregated blinding scalar `∑ j, m_j` (`main.tex:581, 588`). -/
noncomputable def zkrpSigma (h y : bp.G) (u ℓ : ℕ) :
    SigmaProtocol (ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p))
      (bp.G × (Fin ℓ → bp.G))
      ((Fin ℓ → bp.Gₜ) × bp.G)
      (ZMod p)
      (ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p)) where
  State := (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p) × ZMod p
  commit _ stmt :=
    (PMF.uniformOfFintype ((Fin ℓ → ZMod p) × (Fin ℓ → ZMod p) × ZMod p)).map fun stm =>
      let (s, t, m) := stm
      ((fun j => (-s j) • bp.e (stmt.2 j) bp.g + t j • bp.e bp.g bp.g,
        (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * s j) • bp.g + m • h), (s, t, m))
  respond w _ st c :=
    (st.2.2 - w.1 * c, fun j => st.1 j - w.2.1 j * c, fun j => st.2.1 j - w.2.2 j * c)
  verify stmt comm c resp :=
    decide (comm.2 = c • stmt.1 + resp.1 • h +
        (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * resp.2.1 j) • bp.g ∧
      ∀ j : Fin ℓ, comm.1 j = c • bp.e (stmt.2 j) y + (-resp.2.1 j) • bp.e (stmt.2 j) bp.g +
        resp.2.2 j • bp.e bp.g bp.g)

/-- Special-soundness witness extractor for `zkrpSigma`. -/
def zkrpExtract (ℓ : ℕ) (_ : bp.G × (Fin ℓ → bp.G)) (_ : (Fin ℓ → bp.Gₜ) × bp.G) (c : ZMod p)
    (z : ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p)) (c' : ZMod p)
    (z' : ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p)) :
    ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p) :=
  let inv := (c - c')⁻¹
  (inv * (z'.1 - z.1), fun j => inv * (z'.2.1 j - z.2.1 j), fun j => inv * (z'.2.2 j - z.2.2 j))

/-- Special-HVZK perfect simulator for `zkrpSigma`. -/
noncomputable def zkrpSimulate (h y : bp.G) (u ℓ : ℕ) (stmt : bp.G × (Fin ℓ → bp.G))
    (c : ZMod p) :
    PMF (((Fin ℓ → bp.Gₜ) × bp.G) × (ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p))) :=
  (PMF.uniformOfFintype (ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p))).map fun z =>
    ((fun j => c • bp.e (stmt.2 j) y + (-z.2.1 j) • bp.e (stmt.2 j) bp.g +
        z.2.2 j • bp.e bp.g bp.g,
      c • stmt.1 + z.1 • h + (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * z.2.1 j) • bp.g), z)

/-- Verification characterization for `zkrpSigma`. -/
theorem zkrpSigma_accepts_iff (h y : bp.G) (u ℓ : ℕ) {stmt : bp.G × (Fin ℓ → bp.G)}
    {comm : (Fin ℓ → bp.Gₜ) × bp.G} {c : ZMod p}
    {resp : ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p)} :
    (zkrpSigma bp h y u ℓ).Accepts stmt comm c resp ↔
      comm.2 = c • stmt.1 + resp.1 • h +
        (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * resp.2.1 j) • bp.g ∧
      ∀ j : Fin ℓ, comm.1 j = c • bp.e (stmt.2 j) y + (-resp.2.1 j) • bp.e (stmt.2 j) bp.g +
        resp.2.2 j • bp.e bp.g bp.g := by
  simp only [SigmaProtocol.Accepts, zkrpSigma, decide_eq_true_eq]

/-- **Completeness of `zkrpSigma`** (Algorithms 15–16, `main.tex:568-605`). -/
theorem zkrpSigma_complete (h y : bp.G) (u ℓ : ℕ) :
    (zkrpSigma bp h y u ℓ).Complete (ZKRPRel bp h y u ℓ) := by
  intro ⟨γ, δs, τs⟩ ⟨C, Vs⟩ ⟨hC, hV⟩ c tz htz
  dsimp only at hC hV
  simp only [SigmaProtocol.transcript, zkrpSigma, PMF.map_comp, PMF.mem_support_map_iff,
    Function.comp_def] at htz
  obtain ⟨⟨s, t, m⟩, -, rfl⟩ := htz
  rw [zkrpSigma_accepts_iff]
  dsimp only
  constructor
  · have hsum : c * (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * δs j) +
        (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (s j - δs j * c)) =
        ∑ j : Fin ℓ, (u : ZMod p) ^ j.val * s j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hC, smul_add, smul_smul, smul_smul, sub_smul]
    calc
      (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * s j) • bp.g + m • h
          = (c * (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * δs j) +
              (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (s j - δs j * c))) • bp.g + m • h := by
            rw [hsum]
      _ = (c * ∑ j : Fin ℓ, (u : ZMod p) ^ j.val * δs j) • bp.g + (c * γ) • h +
            (m • h - (γ * c) • h) +
            (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (s j - δs j * c)) • bp.g := by
            rw [add_smul, mul_comm c γ]; abel
  · intro j
    have hVe : bp.e (Vs j) y + δs j • bp.e (Vs j) bp.g = τs j • bp.e bp.g bp.g := by
      simpa only [map_add, map_smul] using hV j
    have hVy : bp.e (Vs j) y = τs j • bp.e bp.g bp.g - δs j • bp.e (Vs j) bp.g :=
      eq_sub_of_add_eq hVe
    rw [hVy, smul_sub, smul_smul, smul_smul, neg_sub, sub_smul, sub_smul,
      mul_comm c (τs j), mul_comm c (δs j)]
    simp only [neg_smul]
    abel

/-- **Special soundness of `zkrpSigma`** (`main.tex:568-605`): two accepting transcripts with
common commitment and distinct challenges `c ≠ c'` extract `(γ, δs, τs)` satisfying `ZKRPRel`. -/
theorem zkrpSigma_specialSoundness (h y : bp.G) (u ℓ : ℕ) :
    (zkrpSigma bp h y u ℓ).SpecialSoundness (ZKRPRel bp h y u ℓ) (zkrpExtract bp ℓ) := by
  intro ⟨C, Vs⟩ ⟨as, D⟩ c ⟨zγ, zδ, zτ⟩ c' ⟨zγ', zδ', zτ'⟩ hcc' hacc hacc'
  rw [zkrpSigma_accepts_iff] at hacc hacc'
  have hne : c - c' ≠ 0 := sub_ne_zero.mpr hcc'
  dsimp only at hacc hacc'
  constructor
  · have hD : (c - c') • C =
        (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (zδ' j - zδ j)) • bp.g + (zγ' - zγ) • h := by
      have hsub := congrArg (· - (c' • C + zγ' • h +
          (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ' j) • bp.g)) (hacc.1.symm.trans hacc'.1)
      simp only [sub_self] at hsub
      have hsum : ∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (zδ' j - zδ j) =
          (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ' j) -
            (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => mul_sub _ _ _
      rw [hsum, sub_smul, sub_smul, sub_smul]
      have hzero : (c • C - c' • C) -
          (((∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ' j) • bp.g -
              (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ j) • bp.g) +
            (zγ' • h - zγ • h)) = 0 := by
        calc
          (c • C - c' • C) -
              (((∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ' j) • bp.g -
                  (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ j) • bp.g) +
                (zγ' • h - zγ • h))
              = (c • C + zγ • h + (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ j) • bp.g) -
                (c' • C + zγ' • h + (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * zδ' j) • bp.g) := by abel
          _ = 0 := hsub
      exact sub_eq_zero.mp hzero
    have hC := congrArg ((c - c')⁻¹ • ·) hD
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_add] at hC
    rw [hC]
    simp only [zkrpExtract]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro j
    have ha : (c - c') • bp.e (Vs j) y + (zδ' j - zδ j) • bp.e (Vs j) bp.g =
        (zτ' j - zτ j) • bp.e bp.g bp.g := by
      have hsub := congrArg (· - (c' • bp.e (Vs j) y + (-zδ' j) • bp.e (Vs j) bp.g +
          zτ' j • bp.e bp.g bp.g)) ((hacc.2 j).symm.trans (hacc'.2 j))
      simp only [sub_self] at hsub
      rw [sub_smul, sub_smul, sub_smul]
      have hzero : ((c • bp.e (Vs j) y - c' • bp.e (Vs j) y) +
            (zδ' j • bp.e (Vs j) bp.g - zδ j • bp.e (Vs j) bp.g)) -
          (zτ' j • bp.e bp.g bp.g - zτ j • bp.e bp.g bp.g) = 0 := by
        calc
          ((c • bp.e (Vs j) y - c' • bp.e (Vs j) y) +
                (zδ' j • bp.e (Vs j) bp.g - zδ j • bp.e (Vs j) bp.g)) -
              (zτ' j • bp.e bp.g bp.g - zτ j • bp.e bp.g bp.g)
              = (c • bp.e (Vs j) y + (-zδ j) • bp.e (Vs j) bp.g + zτ j • bp.e bp.g bp.g) -
                (c' • bp.e (Vs j) y + (-zδ' j) • bp.e (Vs j) bp.g +
                  zτ' j • bp.e bp.g bp.g) := by
                simp only [neg_smul]; abel
          _ = 0 := hsub
      exact sub_eq_zero.mp hzero
    have hV := congrArg ((c - c')⁻¹ • ·) ha
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul] at hV
    simpa only [zkrpExtract, map_add, map_smul] using hV

/-- **Perfect special HVZK of `zkrpSigma`** (`main.tex:568-605`). -/
theorem zkrpSigma_specialHVZK (h y : bp.G) (u ℓ : ℕ) :
    (zkrpSigma bp h y u ℓ).SpecialHVZK (ZKRPRel bp h y u ℓ) (zkrpSimulate bp h y u ℓ) where
  accepts stmt c tz htz := by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    rw [zkrpSigma_accepts_iff]
    exact ⟨rfl, fun _ => rfl⟩
  transcript_eq w stmt hrel c := by
    rcases w with ⟨γ, δs, τs⟩
    rcases stmt with ⟨C, Vs⟩
    rcases hrel with ⟨hC, hV⟩
    dsimp only at hC hV
    simp only [SigmaProtocol.transcript, zkrpSigma, zkrpSimulate, PMF.map_comp]
    let e : ((Fin ℓ → ZMod p) × (Fin ℓ → ZMod p) × ZMod p) ≃
        (ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p)) :=
      { toFun := fun stm =>
          (stm.2.2 - γ * c, fun j => stm.1 j - δs j * c, fun j => stm.2.1 j - τs j * c)
        invFun := fun z =>
          (fun j => z.2.1 j + δs j * c, fun j => z.2.2 j + τs j * c, z.1 + γ * c)
        left_inv := fun ⟨s, t, m⟩ => by
          refine Prod.ext (funext fun j => sub_add_cancel _ _)
            (Prod.ext (funext fun j => sub_add_cancel _ _) (sub_add_cancel _ _))
        right_inv := fun ⟨z₁, z₂, z₃⟩ => by
          refine Prod.ext (add_sub_cancel_right _ _)
            (Prod.ext (funext fun j => add_sub_cancel_right _ _)
              (funext fun j => add_sub_cancel_right _ _)) }
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    congr 1
    funext ⟨s, t, m⟩
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
    constructor
    · funext j
      have hVe : bp.e (Vs j) y + δs j • bp.e (Vs j) bp.g = τs j • bp.e bp.g bp.g := by
        simpa only [map_add, map_smul] using hV j
      have hVy : bp.e (Vs j) y = τs j • bp.e bp.g bp.g - δs j • bp.e (Vs j) bp.g :=
        eq_sub_of_add_eq hVe
      rw [hVy, smul_sub, smul_smul, smul_smul, neg_sub, sub_smul, sub_smul,
        mul_comm c (τs j), mul_comm c (δs j)]
      simp only [neg_smul]
      abel
    · have hsum : c * (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * δs j) +
          (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (s j - δs j * c)) =
          ∑ j : Fin ℓ, (u : ZMod p) ^ j.val * s j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hC, smul_add, smul_smul, smul_smul, sub_smul]
      calc
        (c * ∑ j : Fin ℓ, (u : ZMod p) ^ j.val * δs j) • bp.g + (c * γ) • h +
            (m • h - (γ * c) • h) +
            (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (s j - δs j * c)) • bp.g
            = (c * ∑ j : Fin ℓ, (u : ZMod p) ^ j.val * δs j +
                ∑ j : Fin ℓ, (u : ZMod p) ^ j.val * (s j - δs j * c)) • bp.g + m • h := by
              rw [add_smul, mul_comm c γ]; abel
        _ = (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * s j) • bp.g + m • h := by rw [hsum]

/-- **Fiat–Shamir ROM completeness of `ZKRP`** (`main.tex:282, 583, 603`). -/
theorem zkrp_fiatShamir_complete (h y : bp.G) (u ℓ : ℕ)
    {w : ZMod p × (Fin ℓ → ZMod p) × (Fin ℓ → ZMod p)} {stmt : bp.G × (Fin ℓ → bp.G)}
    (hrel : ZKRPRel bp h y u ℓ w stmt)
    (cache : List (((bp.G × (Fin ℓ → bp.G)) × ((Fin ℓ → bp.Gₜ) × bp.G)) × ZMod p)) :
    (do
      let coins ← (zkrpSigma bp h y u ℓ).commit w stmt
      let (π, cache') ← (OracleComp.interpret (ROMSignature.oracle (ZMod p))
        (SigmaProtocol.fiatShamirNIZKProve (zkrpSigma bp h y u ℓ) w stmt coins)).run cache
      let (ok, _) ← (OracleComp.interpret (ROMSignature.oracle (ZMod p))
        (SigmaProtocol.fiatShamirNIZKVerify (zkrpSigma bp h y u ℓ) stmt π)).run cache'
      return ok) = PMF.pure true :=
  SigmaProtocol.fiatShamirNIZK_complete (zkrpSigma_complete bp h y u ℓ) hrel cache

/-- Proof tuple `([V_j], [a_j], D, z_γ, [z_{δ_j}], [z_{τ_j}])` for Algorithms 15–16
(`main.tex:589, 597-604`, explicitly retaining `[V_j], [a_j], D` consumed by `Verify_ZKRP`). -/
@[ext]
structure ZKRPProof (bp : SymmetricPairing p) (ℓ : ℕ) where
  /-- Blinded digit signatures `V_j = A_{δ_j}^{τ_j}`. -/
  Vs : Fin ℓ → bp.G
  /-- Pairing commitments `a_j = e(V_j, g)^{-s_j} e(g, g)^{t_j}`. -/
  as : Fin ℓ → bp.Gₜ
  /-- Aggregated Pedersen commitment mask `D = g^{∑ u^j s_j} h^{∑ m_j}`. -/
  D : bp.G
  /-- Masked commitment randomness `z_γ = (∑ m_j) - γ c`. -/
  zγ : ZMod p
  /-- Masked digits `z_{δ_j} = s_j - δ_j c`. -/
  zδ : Fin ℓ → ZMod p
  /-- Masked blinding exponents `z_{τ_j} = t_j - τ_j c`. -/
  zτ : Fin ℓ → ZMod p

/-- Algorithm 15 (`\label{prpsmalg}`, `main.tex:568-591`): Non-interactive `Prove_ZKRP` for
`δ ∈ [0, u^ℓ)` with `m = ∑ j, m_j` matching lines 581 and 588. -/
def proveZKRP (h : bp.G) (u ℓ : ℕ) (H : (Fin ℓ → bp.G) × (Fin ℓ → bp.Gₜ) × bp.G → ZMod p)
    (hu : 0 < u) (A : Fin u → bp.G) (δ : ℕ) (γ : ZMod p)
    (τs s t ms : Fin ℓ → ZMod p) : ZKRPProof bp ℓ :=
  let Vs : Fin ℓ → bp.G := fun j => τs j • A ⟨baseUDigit u δ j.val, baseUDigit_lt hu δ j.val⟩
  let as : Fin ℓ → bp.Gₜ := fun j => (-s j) • bp.e (Vs j) bp.g + t j • bp.e bp.g bp.g
  let m : ZMod p := ∑ j : Fin ℓ, ms j
  let D : bp.G := (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * s j) • bp.g + m • h
  let c : ZMod p := H (Vs, as, D)
  ⟨Vs, as, D, m - γ * c,
    fun j => s j - (baseUDigit u δ j.val : ZMod p) * c,
    fun j => t j - τs j * c⟩

/-- Algorithm 16 (`\label{vrpsmalg}`, `main.tex:593-605`): Non-interactive `Verify_ZKRP`. -/
def verifyZKRP (h y : bp.G) (u ℓ : ℕ)
    (H : (Fin ℓ → bp.G) × (Fin ℓ → bp.Gₜ) × bp.G → ZMod p) (C : bp.G)
    (π : ZKRPProof bp ℓ) : Bool :=
  let c := H (π.Vs, π.as, π.D)
  decide (π.D = c • C + π.zγ • h + (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * π.zδ j) • bp.g ∧
    ∀ j : Fin ℓ, π.as j = c • bp.e (π.Vs j) y + (-π.zδ j) • bp.e (π.Vs j) bp.g +
      π.zτ j • bp.e bp.g bp.g)

/-- **Completeness of non-interactive `Prove_ZKRP` / `Verify_ZKRP`** (Algorithms 14–16,
`main.tex:553-605`). -/
theorem verifyZKRP_proveZKRP (h : bp.G) {x : ZMod p} {u ℓ δ : ℕ}
    (H : (Fin ℓ → bp.G) × (Fin ℓ → bp.Gₜ) × bp.G → ZMod p)
    (hu : 0 < u) (hδ : δ < u ^ ℓ)
    (hx : ∀ i : Fin u, x + (i.val : ZMod p) ≠ 0) (γ : ZMod p) (τs s t ms : Fin ℓ → ZMod p) :
    let (y, A) := setupZKRP bp x u
    verifyZKRP bp h y u ℓ H ((δ : ZMod p) • bp.g + γ • h)
      (proveZKRP bp h u ℓ H hu A δ γ τs s t ms) = true := by
  dsimp only [setupZKRP, verifyZKRP, proveZKRP]
  have hrel := zkrpRel_of_lt_pow bp h hu hδ hx γ τs
  have hcomp := zkrpSigma_complete bp h (x • bp.g) u ℓ
  have hmem :
      ((fun j => (-s j) • bp.e (τs j • bbSign bp x (baseUDigit u δ j.val : ZMod p)) bp.g +
          t j • bp.e bp.g bp.g,
        (∑ j : Fin ℓ, (u : ZMod p) ^ j.val * s j) • bp.g + (∑ j : Fin ℓ, ms j) • h),
        (s, t, ∑ j : Fin ℓ, ms j)) ∈
      ((zkrpSigma bp h (x • bp.g) u ℓ).commit
        (γ, fun j => (baseUDigit u δ j.val : ZMod p), τs)
        ((δ : ZMod p) • bp.g + γ • h,
          fun j => τs j • bbSign bp x (baseUDigit u δ j.val : ZMod p))).support := by
    change _ ∈ (PMF.map _ (PMF.uniformOfFintype _)).support
    rw [PMF.mem_support_map_iff]
    refine ⟨(s, t, ∑ j : Fin ℓ, ms j), ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact hcomp.accepts_of_mem_support_commit hrel hmem _

/-- **Formalization-note counterexample (`main.tex:603`)**: reading the literal expression
`∏_j (u^j z_{δ_j})` on `main.tex:603` as a scalar product exponent `(∏_j u^j z_{δ_j}) • g`
instead of `(∑_j u^j z_{δ_j}) • g` causes verification to fail on an honest proof. -/
theorem verifyZKRP_literal_prod_fails :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let bp := SymmetricPairing.zmodMul 11
    let g := bp.g
    let h := (2 : ZMod 11) • bp.g
    let x : ZMod 11 := 5
    let H : (Fin 2 → bp.G) × (Fin 2 → bp.Gₜ) × bp.G → ZMod 11 := fun _ => 1
    let π := proveZKRP bp h 2 2 H (by decide) (setupZKRP bp x 2).2 3 1
      (fun _ => 2) (fun _ => 3) (fun _ => 4) (fun _ => 1)
    let C := (3 : ZMod 11) • g + (1 : ZMod 11) • h
    let c := H (π.Vs, π.as, π.D)
    π.D ≠ c • C + π.zγ • h + (∏ j : Fin 2, (2 : ZMod 11) ^ j.val * π.zδ j) • g := by
  have h1 : (∑ j : Fin 2, (2 : ZMod 11) ^ j.val * (3 : ZMod 11)) • (1 : ZMod 11) +
      (∑ _ : Fin 2, (1 : ZMod 11)) • ((2 : ZMod 11) • (1 : ZMod 11)) = 2 := by
    decide
  have h2 : (1 : ZMod 11) • ((3 : ZMod 11) • (1 : ZMod 11) +
        (1 : ZMod 11) • ((2 : ZMod 11) • (1 : ZMod 11))) +
      ((∑ _ : Fin 2, (1 : ZMod 11)) - 1 * 1) • ((2 : ZMod 11) • (1 : ZMod 11)) +
      (∏ j : Fin 2, (2 : ZMod 11) ^ j.val *
        (3 - ((3 / 2 ^ j.val % 2 : ℕ) : ZMod 11) * 1)) • (1 : ZMod 11) = 4 := by
    decide
  have hne24 : (2 : ZMod 11) ≠ 4 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  dsimp only [proveZKRP, setupZKRP, bbSign, baseUDigit]
  rw [SymmetricPairing.zmodMul_g]
  intro hEq
  exact hne24 (h1.symm.trans (hEq.trans h2))

end ZKRP

/-! ### Arbitrary Range `[a, b)` Reduction (`main.tex:607`) and Section 5 Check (`main.tex:946`) -/

/-- **Two-instance range reduction for arbitrary intervals `[a, b)`** (`main.tex:607`):
when `b - a ≤ M` (with `M = u^ℓ`), an integer `δ` lies in `[a, b)` if and only if both
`δ - a ∈ [0, M)` and `δ - b + M ∈ [0, M)`. -/
theorem mem_Ico_iff_shifted_mem_Ico {a b M δ : ℤ} (hwidth : b - a ≤ M) :
    (a ≤ δ ∧ δ < b) ↔
      (0 ≤ δ - a ∧ δ - a < M) ∧ (0 ≤ δ - b + M ∧ δ - b + M < M) := by
  constructor
  · intro ⟨hlo, hhi⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩
    exact ⟨by linarith, by linarith⟩

/-- Necessity of the implicit width condition `b - a ≤ M` (`main.tex:607`): if `M < b - a`, then
the left endpoint `δ = a ∈ [a, b)` fails the shifted lower bound `0 ≤ δ - b + M`. -/
theorem not_shifted_at_left_of_width_gt {a b M : ℤ} (hgt : M < b - a) :
    ¬ (0 ≤ a - b + M) := by
  linarith

/-- If `2 * M ≤ b - a`, then no integer `δ` satisfies both shifted interval conditions
simultaneously. -/
theorem not_exists_shifted_of_width_ge_two_mul {a b M : ℤ} (hgt : 2 * M ≤ b - a) :
    ¬ ∃ δ : ℤ, (0 ≤ δ - a ∧ δ - a < M) ∧ (0 ≤ δ - b + M ∧ δ - b + M < M) := by
  rintro ⟨δ, ⟨_, h2⟩, ⟨h3, _⟩⟩
  linarith

/-- Shifted Pedersen commitments for the two-instance `[a, b)` range proof (`main.tex:607`):
if `C = δ • g + γ • h`, then `C - a • g` commits to `δ - a` and `C + (M - b) • g` commits to
`δ - b + M` with the same randomness `γ`. -/
theorem shifted_pedersen_openings {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod p) G] (g h : G) (δ γ a b M : ZMod p) :
    let C := δ • g + γ • h
    C - a • g = (δ - a) • g + γ • h ∧
      C + (M - b) • g = (δ - b + M) • g + γ • h := by
  dsimp only
  constructor
  · rw [sub_smul]; abel
  · rw [add_smul, sub_smul, sub_smul]; abel

/-- Verification of Section 5's concrete CCS08 parameter instantiation (`main.tex:946`):
for the interval `[347184000, 599644800)` with `u = 57` and `ℓ = 5`, the width condition
`b - a ≤ u^ℓ` holds (`252460800 ≤ 601692057`). -/
theorem section5_ccs08_interval_valid :
    (599644800 : ℤ) - 347184000 ≤ (57 : ℤ) ^ 5 := by
  decide

/-! ### Unconditional Non-Degenerate Intended-Domain Witness -/

/-- Unconditional intended-domain witness for CCS08 `ZKRP` on `SymmetricPairing.zmodMul 11` with
base `u = 2`, `ℓ = 3` (range `[0, 8)`), secret `δ = 5 ∈ [0, 8)`, proving setup, witness relation,
and non-interactive `verifyZKRP_proveZKRP` all hold simultaneously. -/
theorem zkrp_nonvacuity_zmod11 :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let bp := SymmetricPairing.zmodMul 11
    let h := (2 : ZMod 11) • bp.g
    let x : ZMod 11 := 5
    let H : (Fin 3 → bp.G) × (Fin 3 → bp.Gₜ) × bp.G → ZMod 11 := fun _ => 3
    let (y, A) := setupZKRP bp x 2
    verifyZKRP bp h y 2 3 H ((5 : ZMod 11) • bp.g + (7 : ZMod 11) • h)
      (proveZKRP bp h 2 3 H (by decide) A 5 7
        (fun _ => 2) (fun _ => 3) (fun _ => 4) (fun _ => 1)) = true := by
  have hx : ∀ i : Fin 2, (5 : ZMod 11) + (i.val : ZMod 11) ≠ 0 := by
    intro i; fin_cases i <;> decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact verifyZKRP_proveZKRP (SymmetricPairing.zmodMul 11)
    ((2 : ZMod 11) • (SymmetricPairing.zmodMul 11).g)
    (x := (5 : ZMod 11)) (u := 2) (ℓ := 3) (δ := 5) (fun _ => 3) (by decide) (by decide)
    hx 7 (fun _ => 2) (fun _ => 3) (fun _ => 4) (fun _ => 1)

end Papers.arxiv_1907_06381
