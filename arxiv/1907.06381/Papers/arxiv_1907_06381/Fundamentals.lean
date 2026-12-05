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

public import Cslib.Crypto.Negligible
public import Cslib.Crypto.Protocols.Commitment.Defs
public import Cslib.Crypto.Protocols.Commitment.Scheme
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Converse
public import CslibFrontier.Crypto.Computational.StrongRSA
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Fundamentals of Zero-Knowledge Range Proofs (Section 3)

This module formalizes Section 3 (`\label{fundsec}`, `main.tex:197-297`) of Morais, Koens, van Wijk,
and Koren, *"A Survey on Zero Knowledge Range Proofs and Applications"* (`arXiv:1907.06381`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* **Section 3.1 (Hardness Assumptions)**:
  * `StrongRSAAssumption`, `strongRSAGame`, `rsaUnitGUOSetup`: Definition 1 (`main.tex:215-217`),
    reusing `Cslib.Crypto.StrongRSA`.
  * `DiscreteLogAssumption`, `discreteLogGame`: Definition 2 (`main.tex:219-221`), reusing
    `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`.
  * `qSDHTuple`, `IsQSDHSolution`, `qSDHGame`, `QSDHAssumption`: Definition 3 (`\label{qstrongdh}`,
    `main.tex:223-226`).
* **Section 3.2 (Commitments)**:
  * `CommitmentScheme`, `CommitmentPerfectlyHiding`, `CommitmentStatisticallyHiding`,
    `CommitmentPerfectlyBinding`: Definition 4 (`main.tex:235-250`), reusing `Cslib.Crypto`.
  * `pedersenCommit`: Pedersen commitment (`main.tex:252-260`), reusing
    `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`.
  * `IsSafePrime`, `foCommit`: Fujisaki–Okamoto commitment in `(ZMod n)ˣ` (`main.tex:262`).
* **Section 3.3 (Zero-Knowledge Proofs and NIZK)**:
  * `NIZKScheme`, `NIZKScheme.Complete`, `NIZKScheme.SoundWithBound`,
    `NIZKScheme.PerfectZeroKnowledge`, `NIZKScheme.StatisticalZeroKnowledge`: Definition 5
    (`main.tex:270-292`), alongside direct recalls of `Cslib.Crypto.Protocols.SigmaProtocol` and
    `fiatShamirNIZKProve` / `fiatShamirNIZKVerify` (`main.tex:282`).
* **Section 3.4 (Bilinear Pairings)**:
  * `BilinearPairing`, `SymmetricPairing`, `SymmetricPairing.zmodMul`: prime-order non-degenerate
    bilinear groups (`main.tex:294-296`).

## Main results

* `strongRSA_implies_rsaUnitOneWay`, `strongRSA_implies_rsaOneWay`: proves the implication on
  `main.tex:213` that any PPT adversary breaking RSA breaks the Strong RSA assumption.
* `pedersenCommit_homomorphic`, `pedersen_perfectlyHiding`, `pedersen_binding_le_dl`,
  `pedersen_equivocate_of_known_dl`: homomorphism (`main.tex:258`), hiding, binding, and the
  known-discrete-logarithm binding break (`main.tex:260`).
* `foCommit_add`, `foCommit_sub`, `foCommit_zpow`: homomorphic laws for Fujisaki–Okamoto
  commitments (`main.tex:262`).
* `isQSDHSolution_iff_pairing`: bilinear pairing characterization of $q$-SDH solutions.
-/

public section

namespace Papers.arxiv_1907_06381

open Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 3.1: Cryptographic Assumptions (Definitions 1–3) -/

/-- Definition 1 (`main.tex:215-217`): Public parameters `(N, g)` of an RSA group of unknown order,
recalled from `Cslib.Crypto.GUOParams`. -/
abbrev StrongRSAParams := Cslib.Crypto.GUOParams

/-- Definition 1 (`main.tex:215-217`): Strong RSA adversary, recalled from
`Cslib.Crypto.StrongRSAAdversary`. -/
abbrev StrongRSAAdversary := Cslib.Crypto.StrongRSAAdversary

/-- Definition 1 (`main.tex:215-217`): Strong RSA attack game, recalled from
`Cslib.Crypto.strongRSAGame`. -/
noncomputable abbrev strongRSAGame := Cslib.Crypto.strongRSAGame

/-- Definition 1 (`main.tex:215-217`): Strong RSA assumption, recalled from
`Cslib.Crypto.StrongRSA`. -/
abbrev StrongRSAAssumption := Cslib.Crypto.StrongRSA

/-- Known-order refutation of Strong RSA, recalled from `Cslib.Crypto.not_strongRSA_of_knownOrder`.
-/
theorem strongRSA_not_of_known_order {setup : ℕ → PMF GUOParams}
    {u v : ℕ → GUOParams → ℕ}
    (hu : ComputableInPolyTime (fun p : ℕ × GUOParams => u p.1 p.2)
      (encPair encUnary encGUOParams) encNat)
    (hv : ComputableInPolyTime (fun p : ℕ × GUOParams => v p.1 p.2)
      (encPair encUnary encGUOParams) encNat)
    (h : ∀ n, ∀ p ∈ (setup n).support, p.base ^ u n p ≡ 1 [MOD p.modulus] ∧
      Nat.Coprime (v n p) (u n p) ∧ v n p ≠ 1) :
    ¬ StrongRSAAssumption setup :=
  Cslib.Crypto.not_strongRSA_of_knownOrder hu hv h

/-- Group-of-unknown-order setup drawing `desc ← gen n` and a uniform unit `y ∈ (ZMod N)ˣ`
for `N = desc.modulus`, matching Definition 1 (`main.tex:215-217`). -/
noncomputable def rsaUnitGUOSetup (gen : RSAGen) (n : ℕ) : PMF GUOParams := do
  let desc ← gen n
  let y ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  return ⟨desc.modulus, (y : ZMod desc.modulus).val⟩

/-- Reduction from a fixed-exponent RSA inverter to a Strong RSA adversary (`main.tex:213`):
given `(n, (N, y))`, run the RSA inverter on `(n, (N, e), y)` when `y < N` and return `(x', e)`. -/
def rsaToStrongRSA (e : ℕ) (inverter : RSAInverter) : StrongRSAAdversary := fun n p =>
  if hy : p.base < p.modulus then
    (fun x' : Fin p.modulus => ((x' : ℕ), e)) <$> inverter n ⟨p.modulus, e⟩ ⟨p.base, hy⟩
  else
    pure (0, e)

/-- The reduction `rsaToStrongRSA e inverter` is PPT whenever `inverter` is PPT. -/
theorem isPPT_rsaToStrongRSA (e : ℕ) {inverter : RSAInverter} (hInv : inverter.IsPPT) :
    (rsaToStrongRSA e inverter).IsPPT := by
  unfold StrongRSAAdversary.IsPPT
  unfold RSAInverter.IsPPT at hInv
  obtain ⟨E, hEppt, hE⟩ := hInv.exists_extension ComputableInPolyTime.bitsToNat ofBits_encNat
  have hcond : ComputableInPolyTime
      (fun p : ℕ × GUOParams => decide (p.2.base < p.2.modulus))
      (encPair encUnary encGUOParams) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)
  have hprep : ComputableInPolyTime
      (fun p : ℕ × GUOParams =>
        encPair encUnary (encPair encRSAPublicKey encNat) (p.1, ⟨p.2.modulus, e⟩, p.2.base))
      (encPair encUnary encGUOParams) encBits :=
    (ComputableInPolyTime.prod (by fun_prop)
      (ComputableInPolyTime.prod
        (encRSAPublicKey_mk_polyTime (by fun_prop) (ComputableInPolyTime.const e))
        (by fun_prop))).encoding_comp
  have hthen : IsPPTOn (encPair encUnary encGUOParams) (encPair encNat encNat)
      (fun p => (fun z => (z, e)) <$>
        E (encPair encUnary (encPair encRSAPublicKey encNat) (p.1, ⟨p.2.modulus, e⟩, p.2.base))) :=
    (hEppt.preprocess hprep).map_with (f := fun _ z => (z, e))
      (ComputableInPolyTime.prod (by fun_prop) (ComputableInPolyTime.const e))
  have helse : IsPPTOn (encPair encUnary encGUOParams) (encPair encNat encNat)
      (fun _ : ℕ × GUOParams => pure (0, e)) :=
    (ComputableInPolyTime.const (0, e)).isPPTOn
  refine (IsPPTOn.ite hcond hthen helse).congr fun p => ?_
  unfold rsaToStrongRSA
  by_cases hy : p.2.base < p.2.modulus
  · simp only [hy, ↓reduceDIte, ↓reduceIte, ProbComp.eval_map]
    have henc : encPair encUnary (encPair encRSAPublicKey encNat)
        (p.1, ⟨p.2.modulus, e⟩, p.2.base) =
        encRSAInput ⟨p.1, ⟨p.2.modulus, e⟩, ⟨p.2.base, hy⟩⟩ := rfl
    rw [henc, hE ⟨p.1, ⟨p.2.modulus, e⟩, ⟨p.2.base, hy⟩⟩, ProbComp.eval_map, PMF.map_comp]
    rfl
  · simp [hy]

private theorem zmod_unit_pow_val {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (k : ℕ) :
    ((u ^ k : (ZMod N)ˣ) : ZMod N).val = (u : ZMod N).val ^ k % N := by
  rw [Units.val_pow_eq_pow_val]
  conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod N)]
  rw [← Nat.cast_pow, ZMod.val_natCast]

private theorem rsaEval_unit_bijective (desc : RSADesc) :
    Function.Bijective (fun u : (ZMod desc.modulus)ˣ => u ^ desc.e) := by
  have hpow (u : (ZMod desc.modulus)ˣ) : (u ^ desc.e) ^ desc.d = u := by
    have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
    have hval : ((((u ^ desc.e) ^ desc.d : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val) =
        (u : ZMod desc.modulus).val := by
      rw [zmod_unit_pow_val, zmod_unit_pow_val]
      exact rsaInvert_rsaEval desc (ZMod.val_lt _)
    exact Units.ext (ZMod.val_injective _ hval)
  have hpow' (u : (ZMod desc.modulus)ˣ) : (u ^ desc.d) ^ desc.e = u := by
    rw [← pow_mul, mul_comm desc.d desc.e, pow_mul]
    exact hpow u
  exact ⟨Function.LeftInverse.injective (g := fun u => u ^ desc.d) hpow,
    Function.RightInverse.surjective (g := fun u => u ^ desc.d) hpow'⟩

/-- Quantitative reduction bound (`main.tex:213`): for any RSA key generator with fixed public
exponent `e ≠ 1`, the success probability of any `RSAInverter` in `rsaUnitInversionGame` is at
most the success probability of `rsaToStrongRSA e inverter` in `strongRSAGame`. -/
theorem succProbability_rsaUnitInversionGame_le_strongRSA (gen : RSAGen) (e : ℕ) (he : e ≠ 1)
    (he_gen : ∀ n, ∀ desc ∈ (gen n).support, desc.e = e) (inverter : RSAInverter) (n : ℕ) :
    Game.succProbability (rsaUnitInversionGame gen inverter n) ≤
      Game.succProbability (Cslib.Crypto.strongRSAGame (rsaUnitGUOSetup gen)
        (rsaToStrongRSA e inverter) n) := by
  rw [rsaUnitInversionGame_eq]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  have hgame : Cslib.Crypto.strongRSAGame (rsaUnitGUOSetup gen) (rsaToStrongRSA e inverter) n =
      (gen n).bind fun desc =>
        (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun y =>
          (ProbComp.eval (rsaToStrongRSA e inverter n
              ⟨desc.modulus, (y : ZMod desc.modulus).val⟩)).bind fun s =>
            PMF.pure (isStrongRSASolution ⟨desc.modulus, (y : ZMod desc.modulus).val⟩ s) := by
    simp only [Cslib.Crypto.strongRSAGame, rsaUnitGUOSetup, Game.withSetup, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind]
  rw [hgame]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_mono_on_support _ true fun desc hdesc => ?_
  have hde : desc.e = e := he_gen n desc hdesc
  let f : (ZMod desc.modulus)ˣ ≃ (ZMod desc.modulus)ˣ :=
    Equiv.ofBijective (fun u => u ^ desc.e) (rsaEval_unit_bijective desc)
  have hunif : PMF.uniformOfFintype (ZMod desc.modulus)ˣ =
      (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map f :=
    (PMF.uniformOfFintype_map_equiv f).symm
  conv_rhs => rw [hunif, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun u _ => ?_
  have hfval : ((f u : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val =
      (desc.publicKey.eval (desc.unitResidue u) : ℕ) := by
    have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
    simp only [f, Equiv.ofBijective_apply, RSAPublicKey.val_eval, RSADesc.unitResidue, rsaEval,
      RSADesc.publicKey]
    exact zmod_unit_pow_val u desc.e
  have hlt : ((f u : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val < desc.modulus :=
    ZMod.val_lt _
  simp only [rsaToStrongRSA, hlt, ↓reduceDIte, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  have hpk : (⟨desc.modulus, e⟩ : RSAPublicKey) = desc.publicKey := by
    simp [RSADesc.publicKey, hde]
  have hch : (⟨((f u : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val, hlt⟩ : Fin desc.modulus) =
      desc.publicKey.eval (desc.unitResidue u) := Fin.ext hfval
  rw [show inverter n ⟨desc.modulus, e⟩ ⟨((f u : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val,
      hlt⟩ = inverter n desc.publicKey (desc.publicKey.eval (desc.unitResidue u)) by
    cases hpk; exact congrArg _ hch]
  refine PMF.bind_apply_mono_on_support _ true fun x' _ => ?_
  by_cases hx' : x' = desc.unitResidue u
  · subst hx'
    have hsol : isStrongRSASolution ⟨desc.modulus, ((f u : (ZMod desc.modulus)ˣ) :
        ZMod desc.modulus).val⟩ ((desc.unitResidue u : ℕ), e) = true := by
      rw [isStrongRSASolution_eq_true_iff desc.modulus_pos]
      refine ⟨?_, he⟩
      rw [hfval, RSAPublicKey.val_eval, rsaEval]
      dsimp only [RSADesc.publicKey]
      rw [hde]
      exact (Nat.mod_modEq _ _).symm
    simp [hsol]
  · simp [hx']

/-- **Strong RSA implies Unit-RSA** (`main.tex:213`): for any RSA key generator with fixed public
exponent `e ≠ 1`, the Strong RSA assumption implies `RSAUnitOneWay gen`. -/
theorem strongRSA_implies_rsaUnitOneWay {gen : RSAGen} {e : ℕ} (he : e ≠ 1)
    (he_gen : ∀ n, ∀ desc ∈ (gen n).support, desc.e = e)
    (hSRSA : StrongRSAAssumption (rsaUnitGUOSetup gen)) :
    RSAUnitOneWay gen := fun A hA =>
  negligible_of_le (hSRSA _ (isPPT_rsaToStrongRSA e hA))
    (succProbability_rsaUnitInversionGame_le_strongRSA gen e he he_gen A)

/-- **Strong RSA implies standard RSA** (`main.tex:213`): for any RSA key generator with fixed
public exponent `e ≠ 1` and primes of bit-length at least `n`, Strong RSA implies `RSAOneWay gen`.
-/
theorem strongRSA_implies_rsaOneWay {gen : RSAGen} {e : ℕ} (he : e ≠ 1)
    (he_gen : ∀ n, ∀ desc ∈ (gen n).support, desc.e = e)
    (hsize : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hSRSA : StrongRSAAssumption (rsaUnitGUOSetup gen)) :
    RSAOneWay gen :=
  (strongRSA_implies_rsaUnitOneWay he he_gen hSRSA).rsaOneWay hsize

/-- Definition 2 (`main.tex:219-221`): Discrete Logarithm attack game, recalled from
`Cslib.Crypto.PrimeOrderGroupFamily.discreteLogGame`. -/
noncomputable abbrev discreteLogGame := @Cslib.Crypto.PrimeOrderGroupFamily.discreteLogGame

/-- Definition 2 (`main.tex:219-221`): Discrete Logarithm assumption in a prime-order group family,
recalled from `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`. -/
abbrev DiscreteLogAssumption := @Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog

/-! ### Section 3.4: Bilinear Pairings and Section 3.1 Definition 3 ($q$-SDH) -/

/-- Section 3.4 (`main.tex:294-296`): A prime-order asymmetric bilinear pairing
`bp = (G₁, G₂, Gₜ, e, g₁, g₂)` where `G₁, G₂, Gₜ` are cyclic groups of prime order `p` (written
additively as `ZMod p`-modules) and `e : G₁ × G₂ → Gₜ` is a non-degenerate `ZMod p`-bilinear map.
-/
@[ext]
structure BilinearPairing (p : ℕ) [Fact p.Prime] where
  /-- First source group `G₁` of prime order `p`, written additively. -/
  G₁ : Type
  /-- Second source group `G₂` of prime order `p`, written additively. -/
  G₂ : Type
  /-- Target group `Gₜ` of prime order `p`, written additively. -/
  Gₜ : Type
  /-- Additive commutative group structure on `G₁`. -/
  [addCommGroup₁ : AddCommGroup G₁]
  /-- `ZMod p`-module structure on `G₁`. -/
  [module₁ : Module (ZMod p) G₁]
  /-- Finiteness instance on `G₁`. -/
  [fintype₁ : Fintype G₁]
  /-- Decidable equality on `G₁`. -/
  [decEq₁ : DecidableEq G₁]
  /-- Additive commutative group structure on `G₂`. -/
  [addCommGroup₂ : AddCommGroup G₂]
  /-- `ZMod p`-module structure on `G₂`. -/
  [module₂ : Module (ZMod p) G₂]
  /-- Finiteness instance on `G₂`. -/
  [fintype₂ : Fintype G₂]
  /-- Decidable equality on `G₂`. -/
  [decEq₂ : DecidableEq G₂]
  /-- Additive commutative group structure on `Gₜ`. -/
  [addCommGroupT : AddCommGroup Gₜ]
  /-- `ZMod p`-module structure on `Gₜ`. -/
  [moduleT : Module (ZMod p) Gₜ]
  /-- Finiteness instance on `Gₜ`. -/
  [fintypeT : Fintype Gₜ]
  /-- Decidable equality on `Gₜ`. -/
  [decEqT : DecidableEq Gₜ]
  /-- Cardinality of `G₁` is `p`. -/
  card_G₁ : Fintype.card G₁ = p
  /-- Cardinality of `G₂` is `p`. -/
  card_G₂ : Fintype.card G₂ = p
  /-- Cardinality of `Gₜ` is `p`. -/
  card_Gₜ : Fintype.card Gₜ = p
  /-- Generator `g₁ ∈ G₁`. -/
  g₁ : G₁
  /-- Generator `g₂ ∈ G₂`. -/
  g₂ : G₂
  /-- Bilinear pairing map `e : G₁ →ₗ[ZMod p] G₂ →ₗ[ZMod p] Gₜ`. -/
  e : G₁ →ₗ[ZMod p] G₂ →ₗ[ZMod p] Gₜ
  /-- Non-degeneracy: `e(g₁, g₂) ≠ 0` (the target group generator is non-trivial). -/
  nondegenerate : e g₁ g₂ ≠ 0

/-- Scoped `AddCommGroup` instance on `bp.G₁`. -/
scoped instance instBilinearAddCommGroup₁ {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    AddCommGroup bp.G₁ := bp.addCommGroup₁
/-- Scoped `Module` instance on `bp.G₁`. -/
scoped instance instBilinearModule₁ {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    Module (ZMod p) bp.G₁ := bp.module₁
/-- Scoped `Fintype` instance on `bp.G₁`. -/
scoped instance instBilinearFintype₁ {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    Fintype bp.G₁ := bp.fintype₁
/-- Scoped `DecidableEq` instance on `bp.G₁`. -/
scoped instance instBilinearDecEq₁ {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    DecidableEq bp.G₁ := bp.decEq₁
/-- Scoped `AddCommGroup` instance on `bp.G₂`. -/
scoped instance instBilinearAddCommGroup₂ {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    AddCommGroup bp.G₂ := bp.addCommGroup₂
/-- Scoped `Module` instance on `bp.G₂`. -/
scoped instance instBilinearModule₂ {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    Module (ZMod p) bp.G₂ := bp.module₂
/-- Scoped `Fintype` instance on `bp.G₂`. -/
scoped instance instBilinearFintype₂ {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    Fintype bp.G₂ := bp.fintype₂
/-- Scoped `DecidableEq` instance on `bp.G₂`. -/
scoped instance instBilinearDecEq₂ {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    DecidableEq bp.G₂ := bp.decEq₂
/-- Scoped `AddCommGroup` instance on `bp.Gₜ`. -/
scoped instance instBilinearAddCommGroupT {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    AddCommGroup bp.Gₜ := bp.addCommGroupT
/-- Scoped `Module` instance on `bp.Gₜ`. -/
scoped instance instBilinearModuleT {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    Module (ZMod p) bp.Gₜ := bp.moduleT
/-- Scoped `Fintype` instance on `bp.Gₜ`. -/
scoped instance instBilinearFintypeT {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    Fintype bp.Gₜ := bp.fintypeT
/-- Scoped `DecidableEq` instance on `bp.Gₜ`. -/
scoped instance instBilinearDecEqT {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) :
    DecidableEq bp.Gₜ := bp.decEqT

namespace BilinearPairing

variable {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p)

/-- Non-degeneracy implies `g₁ ≠ 0`. -/
theorem g₁_ne_zero : bp.g₁ ≠ 0 := fun h => bp.nondegenerate (by simp [h])

/-- Non-degeneracy implies `g₂ ≠ 0`. -/
theorem g₂_ne_zero : bp.g₂ ≠ 0 := fun h => bp.nondegenerate (by simp [h])

/-- The generator map `α ↦ α • g₁` on `G₁` is injective. -/
theorem smul_g₁_injective : Function.Injective (fun α : ZMod p ↦ α • bp.g₁) :=
  smul_left_injective (ZMod p) bp.g₁_ne_zero

/-- The generator map `α ↦ α • g₁` on `G₁` is surjective. -/
theorem smul_g₁_surjective : Function.Surjective (fun α : ZMod p ↦ α • bp.g₁) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (by rw [ZMod.card, bp.card_G₁]))).mp
    (fun _ _ hab => bp.smul_g₁_injective hab)

/-- The generator map `α ↦ α • g₂` on `G₂` is injective. -/
theorem smul_g₂_injective : Function.Injective (fun α : ZMod p ↦ α • bp.g₂) :=
  smul_left_injective (ZMod p) bp.g₂_ne_zero

/-- The generator map `α ↦ α • g₂` on `G₂` is surjective. -/
theorem smul_g₂_surjective : Function.Surjective (fun α : ZMod p ↦ α • bp.g₂) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (by rw [ZMod.card, bp.card_G₂]))).mp
    (fun _ _ h => bp.smul_g₂_injective h)

/-- The target generator map `α ↦ α • e(g₁, g₂)` is injective. -/
theorem smul_target_injective : Function.Injective (fun α : ZMod p ↦ α • bp.e bp.g₁ bp.g₂) :=
  smul_left_injective (ZMod p) bp.nondegenerate

/-- Bilinearity in both exponents: `e(a • g₁, b • g₂) = (a * b) • e(g₁, g₂)`. -/
theorem e_smul_smul (a b : ZMod p) :
    bp.e (a • bp.g₁) (b • bp.g₂) = (a * b) • bp.e bp.g₁ bp.g₂ := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- Left cancellation in a non-degenerate prime-order bilinear pairing: if `b ≠ 0`, then
`e(u, b • g₂) = e(v, b • g₂)` iff `u = v`. -/
theorem e_right_cancel {u v : bp.G₁} {b : ZMod p} (hb : b ≠ 0) :
    bp.e u (b • bp.g₂) = bp.e v (b • bp.g₂) ↔ u = v := by
  constructor
  · intro h
    obtain ⟨α, rfl⟩ := bp.smul_g₁_surjective u
    obtain ⟨β, rfl⟩ := bp.smul_g₁_surjective v
    simp only [e_smul_smul] at h
    have hmul : α * b = β * b := bp.smul_target_injective h
    exact congrArg (· • bp.g₁) (mul_right_cancel₀ hb hmul)
  · rintro rfl; rfl

end BilinearPairing

/-- Section 3.4 & Section 4.2 (`main.tex:294-296, 496`): A symmetric prime-order bilinear pairing
`e : G × G → Gₜ` with generator `g ∈ G` and `e(g, g) ≠ 0`. -/
@[ext]
structure SymmetricPairing (p : ℕ) [Fact p.Prime] where
  /-- Source group `G` of prime order `p`, written additively. -/
  G : Type
  /-- Target group `Gₜ` of prime order `p`, written additively. -/
  Gₜ : Type
  /-- Additive commutative group structure on `G`. -/
  [addCommGroupG : AddCommGroup G]
  /-- `ZMod p`-module structure on `G`. -/
  [moduleG : Module (ZMod p) G]
  /-- Finiteness instance on `G`. -/
  [fintypeG : Fintype G]
  /-- Decidable equality on `G`. -/
  [decEqG : DecidableEq G]
  /-- Additive commutative group structure on `Gₜ`. -/
  [addCommGroupT : AddCommGroup Gₜ]
  /-- `ZMod p`-module structure on `Gₜ`. -/
  [moduleT : Module (ZMod p) Gₜ]
  /-- Finiteness instance on `Gₜ`. -/
  [fintypeT : Fintype Gₜ]
  /-- Decidable equality on `Gₜ`. -/
  [decEqT : DecidableEq Gₜ]
  /-- Cardinality of `G` is `p`. -/
  card_G : Fintype.card G = p
  /-- Cardinality of `Gₜ` is `p`. -/
  card_Gₜ : Fintype.card Gₜ = p
  /-- Public generator `g ∈ G`. -/
  g : G
  /-- Bilinear map `e : G →ₗ[ZMod p] G →ₗ[ZMod p] Gₜ`. -/
  e : G →ₗ[ZMod p] G →ₗ[ZMod p] Gₜ
  /-- Non-degeneracy: `e(g, g) ≠ 0`. -/
  nondegenerate : e g g ≠ 0

/-- Scoped `AddCommGroup` instance on `bp.G`. -/
scoped instance instSymmetricAddCommGroupG {p : ℕ} [Fact p.Prime]
    (bp : SymmetricPairing p) : AddCommGroup bp.G := bp.addCommGroupG
/-- Scoped `Module` instance on `bp.G`. -/
scoped instance instSymmetricModuleG {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p) :
    Module (ZMod p) bp.G := bp.moduleG
/-- Scoped `Fintype` instance on `bp.G`. -/
scoped instance instSymmetricFintypeG {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p) :
    Fintype bp.G := bp.fintypeG
/-- Scoped `DecidableEq` instance on `bp.G`. -/
scoped instance instSymmetricDecEqG {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p) :
    DecidableEq bp.G := bp.decEqG
/-- Scoped `AddCommGroup` instance on `bp.Gₜ`. -/
scoped instance instSymmetricAddCommGroupT {p : ℕ} [Fact p.Prime]
    (bp : SymmetricPairing p) : AddCommGroup bp.Gₜ := bp.addCommGroupT
/-- Scoped `Module` instance on `bp.Gₜ`. -/
scoped instance instSymmetricModuleT {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p) :
    Module (ZMod p) bp.Gₜ := bp.moduleT
/-- Scoped `Fintype` instance on `bp.Gₜ`. -/
scoped instance instSymmetricFintypeT {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p) :
    Fintype bp.Gₜ := bp.fintypeT
/-- Scoped `DecidableEq` instance on `bp.Gₜ`. -/
scoped instance instSymmetricDecEqT {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p) :
    DecidableEq bp.Gₜ := bp.decEqT

namespace SymmetricPairing

section Ops

variable {p : ℕ} [Fact p.Prime] (bp : SymmetricPairing p)

/-- View a symmetric bilinear pairing as an asymmetric `BilinearPairing p`. -/
@[expose] def toBilinearPairing : BilinearPairing p where
  G₁ := bp.G
  G₂ := bp.G
  Gₜ := bp.Gₜ
  card_G₁ := bp.card_G
  card_G₂ := bp.card_G
  card_Gₜ := bp.card_Gₜ
  g₁ := bp.g
  g₂ := bp.g
  e := bp.e
  nondegenerate := bp.nondegenerate

/-- First generator projection of `toBilinearPairing`. -/
theorem toBilinearPairing_g₁ : bp.toBilinearPairing.g₁ = bp.g := by
  rfl

/-- Non-degeneracy implies `g ≠ 0`. -/
theorem g_ne_zero : bp.g ≠ 0 := bp.toBilinearPairing.g₁_ne_zero

/-- The generator map `α ↦ α • g` is injective. -/
theorem smul_g_injective : Function.Injective (fun α : ZMod p ↦ α • bp.g) :=
  bp.toBilinearPairing.smul_g₁_injective

/-- The generator map `α ↦ α • g` is surjective. -/
theorem smul_g_surjective : Function.Surjective (fun α : ZMod p ↦ α • bp.g) :=
  bp.toBilinearPairing.smul_g₁_surjective

/-- The target generator map `α ↦ α • e(g, g)` is injective. -/
theorem smul_target_injective : Function.Injective (fun α : ZMod p ↦ α • bp.e bp.g bp.g) :=
  bp.toBilinearPairing.smul_target_injective

/-- Bilinearity on scalar multiples of `g`: `e(a • g, b • g) = (a * b) • e(g, g)`. -/
theorem e_smul_smul (a b : ZMod p) :
    bp.e (a • bp.g) (b • bp.g) = (a * b) • bp.e bp.g bp.g :=
  bp.toBilinearPairing.e_smul_smul a b

/-- Cancellation in a symmetric pairing: for `b ≠ 0`, `e(u, b • g) = e(v, b • g) ↔ u = v`. -/
theorem e_right_cancel {u v : bp.G} {b : ZMod p} (hb : b ≠ 0) :
    bp.e u (b • bp.g) = bp.e v (b • bp.g) ↔ u = v :=
  bp.toBilinearPairing.e_right_cancel hb

end Ops

/-- Concrete non-degenerate prime-order symmetric pairing on `ZMod p` via field multiplication
(serving as an unconditional intended-domain inhabitant for any prime `p`). -/
@[expose] def zmodMul (p : ℕ) [Fact p.Prime] : SymmetricPairing p where
  G := ZMod p
  Gₜ := ZMod p
  card_G := ZMod.card p
  card_Gₜ := ZMod.card p
  g := 1
  e := LinearMap.mul (ZMod p) (ZMod p)
  nondegenerate := by
    simp only [LinearMap.mul_apply', mul_one]
    exact one_ne_zero

/-- Generator of the multiplicative pairing `zmodMul p` is `1`. -/
theorem zmodMul_g (p : ℕ) [Fact p.Prime] : ((zmodMul p).g : ZMod p) = (1 : ZMod p) := by
  rfl

end SymmetricPairing

/-- Definition 3 (`\label{qstrongdh}`, `main.tex:223-226`): The `q`-SDH instance tuple
`(g₁, g₁^x, ..., g₁^{x^q})` in a bilinear group `bp`. -/
def qSDHTuple {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) (x : ZMod p) (q : ℕ) :
    Fin (q + 1) → bp.G₁ :=
  fun i => (x ^ i.val) • bp.g₁

/-- Definition 3 (`\label{qstrongdh}`, `main.tex:223-226`): Winning predicate for the `q`-Strong
Diffie–Hellman problem: `(c, s)` satisfies `x + c ≠ 0` and `s = (x + c)⁻¹ • g₁`. -/
def IsQSDHSolution {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p) (x c : ZMod p) (s : bp.G₁) :
    Prop :=
  x + c ≠ 0 ∧ s = (x + c)⁻¹ • bp.g₁

/-- Characterization of `IsQSDHSolution`. -/
theorem isQSDHSolution_iff {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p)
    (x c : ZMod p) (s : bp.G₁) :
    IsQSDHSolution bp x c s ↔ x + c ≠ 0 ∧ s = (x + c)⁻¹ • bp.g₁ :=
  Iff.rfl

/-- Pairing verification characterization of `IsQSDHSolution`: `(c, s)` is a valid `q`-SDH solution
for secret `x` if and only if `e(s, (x + c) • g₂) = e(g₁, g₂)`. -/
theorem isQSDHSolution_iff_pairing {p : ℕ} [Fact p.Prime] (bp : BilinearPairing p)
    (x c : ZMod p) (s : bp.G₁) :
    IsQSDHSolution bp x c s ↔ bp.e s (x • bp.g₂ + c • bp.g₂) = bp.e bp.g₁ bp.g₂ := by
  rw [← add_smul]
  constructor
  · rintro ⟨hxc, rfl⟩
    rw [bp.e_smul_smul, inv_mul_cancel₀ hxc, one_smul]
  · intro he
    have hxc : x + c ≠ 0 := by
      intro h0
      rw [h0, zero_smul, map_zero] at he
      exact bp.nondegenerate he.symm
    refine ⟨hxc, ?_⟩
    rw [← bp.e_right_cancel hxc, he, bp.e_smul_smul, inv_mul_cancel₀ hxc, one_smul]

/-- Definition 3 (`\label{qstrongdh}`, `main.tex:223-226`): The `q`-SDH attack game for a family
of bilinear pairings `bp : ℕ → BilinearPairing (p n)` and adversary `A`. -/
noncomputable def qSDHGame {p : ℕ → ℕ} [∀ n, Fact (p n).Prime]
    (bp : ∀ n, BilinearPairing (p n)) (q : ℕ → ℕ)
    (A : ∀ n, (Fin (q n + 1) → (bp n).G₁) → PMF (ZMod (p n) × (bp n).G₁)) (n : ℕ) : Game := do
  let x ← PMF.uniformOfFintype (ZMod (p n))
  let out ← A n (qSDHTuple (bp n) x (q n))
  return decide ((bp n).e out.2 (x • (bp n).g₂ + out.1 • (bp n).g₂) =
    (bp n).e (bp n).g₁ (bp n).g₂)

/-- Definition 3 (`\label{qstrongdh}`, `main.tex:223-226`): The `q`-Strong Diffie–Hellman
assumption relative to an adversary class `IsAdmissible` (typically PPT adversaries): no admissible
adversary solves `qSDHGame` with non-negligible probability. -/
def QSDHAssumption {p : ℕ → ℕ} [∀ n, Fact (p n).Prime]
    (bp : ∀ n, BilinearPairing (p n)) (q : ℕ → ℕ)
    (IsAdmissible : (∀ n, (Fin (q n + 1) → (bp n).G₁) → PMF (ZMod (p n) × (bp n).G₁)) → Prop) :
    Prop :=
  ∀ A, IsAdmissible A → Negligible fun n => Game.succProbability (qSDHGame bp q A n)

/-! ### Section 3.2: Commitment Schemes, Pedersen, and Fujisaki–Okamoto (Definition 4) -/

/-- Definition 4 (`main.tex:235-243`): Cryptographic commitment scheme (`Commit` and `Open`),
recalled from `Cslib.Crypto.Protocols.Commitment.Scheme`. -/
abbrev CommitmentScheme := Cslib.Crypto.Protocols.Commitment.Scheme

/-- Definition 4 (`main.tex:249`): Perfect hiding of a commitment scheme. -/
abbrev CommitmentPerfectlyHiding :=
  @Cslib.Crypto.Protocols.Commitment.Scheme.PerfectlyHiding

/-- Definition 4 (`main.tex:249`): Statistical hiding of a commitment scheme. -/
abbrev CommitmentStatisticallyHiding :=
  @Cslib.Crypto.Protocols.Commitment.Scheme.StatisticallyHiding

/-- Definition 4 (`main.tex:248`): Perfect binding of a commitment scheme. -/
abbrev CommitmentPerfectlyBinding :=
  @Cslib.Crypto.Protocols.Commitment.Scheme.PerfectlyBinding

/-- Section 3.2 (`main.tex:254`): Pedersen commitment `c = g^m h^r` (written additively
`m • g + r • h`), recalled from `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`. -/
abbrev pedersenCommit := @Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit

/-- Section 3.2 (`main.tex:258`): Homomorphic property of Pedersen commitments:
`Commit(m₁, r₁) · Commit(m₂, r₂) = Commit(m₁ + m₂, r₁ + r₂)`. -/
theorem pedersenCommit_homomorphic (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) (m₁ r₁ m₂ r₂ : ZMod (F.order d)) :
    F.pedersenCommit d h m₁ r₁ + F.pedersenCommit d h m₂ r₂ =
      F.pedersenCommit d h (m₁ + m₂) (r₁ + r₂) :=
  (F.pedersenCommit_add d h m₁ r₁ m₂ r₂).symm

/-- Section 3.2 (`main.tex:252-260`): Perfect hiding of Pedersen commitments for any non-identity
second generator `h ≠ 0`. -/
theorem pedersen_perfectlyHiding (F : PrimeOrderGroupFamily) (d : F.Desc)
    {h : F.Carrier d} (hh : h ≠ 0) :
    (F.pedersen d).PerfectlyHidingAt h :=
  F.pedersen_perfectlyHidingAt d hh

/-- Section 3.2 (`main.tex:260`): Computational binding reduction of Pedersen commitments to the
Discrete Logarithm problem. -/
theorem pedersen_binding_le_dl (F : PrimeOrderGroupFamily) (d : F.Desc)
    (A : F.Carrier d →
      ProbComp (Commitment.BindingCollision (ZMod (F.order d)) (F.Carrier d) (ZMod (F.order d)))) :
    Experiment.succProbability ((F.pedersen d).bindingExperiment A) ≤
      dlAdvantage (F.order d) (F.generator d) (F.pedersenToDL A) :=
  F.succProbability_pedersen_bindingExperiment_le A

/-- Section 3.2 (`main.tex:260`): Knowing the discrete logarithm `α` of `h = α • g` breaks the
binding property of Pedersen commitments: any message `m'` admits an opening `r'` yielding the same
commitment as `(m, r)`. -/
theorem pedersen_equivocate_of_known_dl (F : PrimeOrderGroupFamily) (d : F.Desc)
    {α : ZMod (F.order d)} (hα : α ≠ 0) (m r m' : ZMod (F.order d)) :
    F.pedersenCommit d (α • F.generator d) m' (r + α⁻¹ * (m - m')) =
      F.pedersenCommit d (α • F.generator d) m r := by
  rw [F.pedersenCommit_smul_generator_eq_iff]
  calc
    m' + (r + α⁻¹ * (m - m')) * α = m' + r * α + (m - m') * (α⁻¹ * α) := by ring
    _ = m + r * α := by rw [inv_mul_cancel₀ hα]; ring

/-- Section 3.2 (`main.tex:262`): A prime `p` is a *safe prime* when `(p - 1) / 2` is also prime.
-/
def IsSafePrime (p : ℕ) : Prop :=
  p.Prime ∧ ((p - 1) / 2).Prime

/-- Concrete safe-prime witness: `5` is a safe prime (`(5 - 1) / 2 = 2`). -/
theorem isSafePrime_five : IsSafePrime 5 := by
  refine ⟨by decide, by decide⟩

/-- Concrete safe-prime witness: `7` is a safe prime (`(7 - 1) / 2 = 3`). -/
theorem isSafePrime_seven : IsSafePrime 7 := by
  refine ⟨by decide, by decide⟩

/-- Concrete safe-prime witness: `11` is a safe prime (`(11 - 1) / 2 = 5`). -/
theorem isSafePrime_eleven : IsSafePrime 11 := by
  refine ⟨by decide, by decide⟩

/-- Section 3.2 (`main.tex:262`): Fujisaki–Okamoto commitment `g^m h^r` in an RSA unit group
`(ZMod n)ˣ` (or any commutative group `G`), using integer exponents `m, r : ℤ`. -/
def foCommit {G : Type*} [CommGroup G] (g h : G) (m r : ℤ) : G :=
  g ^ m * h ^ r

/-- Algebraic formula for Fujisaki–Okamoto commitment `foCommit g h m r = g ^ m * h ^ r`. -/
theorem foCommit_eq {G : Type*} [CommGroup G] (g h : G) (m r : ℤ) :
    foCommit g h m r = g ^ m * h ^ r := by
  rfl

/-- Committing to `(0, 0)` yields the group identity `1`. -/
@[simp]
theorem foCommit_zero {G : Type*} [CommGroup G] (g h : G) :
    foCommit g h 0 0 = 1 := by
  simp [foCommit]

/-- Multiplicative homomorphism of Fujisaki–Okamoto commitments:
`foCommit g h m₁ r₁ * foCommit g h m₂ r₂ = foCommit g h (m₁ + m₂) (r₁ + r₂)`. -/
theorem foCommit_add {G : Type*} [CommGroup G] (g h : G) (m₁ r₁ m₂ r₂ : ℤ) :
    foCommit g h m₁ r₁ * foCommit g h m₂ r₂ = foCommit g h (m₁ + m₂) (r₁ + r₂) := by
  simp only [foCommit, zpow_add]
  ac_rfl

/-- Quotient homomorphism of Fujisaki–Okamoto commitments. -/
theorem foCommit_sub {G : Type*} [CommGroup G] (g h : G) (m₁ r₁ m₂ r₂ : ℤ) :
    foCommit g h m₁ r₁ / foCommit g h m₂ r₂ = foCommit g h (m₁ - m₂) (r₁ - r₂) := by
  simp only [foCommit, div_eq_mul_inv, mul_inv, ← zpow_neg, sub_eq_add_neg, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- Inverse of a Fujisaki–Okamoto commitment negates both message and randomness. -/
theorem foCommit_neg {G : Type*} [CommGroup G] (g h : G) (m r : ℤ) :
    (foCommit g h m r)⁻¹ = foCommit g h (-m) (-r) := by
  simp only [foCommit, mul_inv, ← zpow_neg]

/-- Raising a Fujisaki–Okamoto commitment to an integer power scales message and randomness. -/
theorem foCommit_zpow {G : Type*} [CommGroup G] (g h : G) (m r k : ℤ) :
    (foCommit g h m r) ^ k = foCommit g h (m * k) (r * k) := by
  simp only [foCommit, mul_zpow, ← zpow_mul]

/-! ### Section 3.3: Zero-Knowledge Proofs, NIZK, and Fiat–Shamir (Definition 5) -/

/-- Definition 5 (`main.tex:270-280`): A Non-Interactive Zero-Knowledge (NIZK) proof system
specified by `(Setup, Prove, Verify)` parameterized by security parameter `λ : ℕ`. -/
@[ext]
structure NIZKScheme (Param Inst Wit Proof : Type) where
  /-- Parameter generation `params ← Setup(λ)`. -/
  setup : ℕ → PMF Param
  /-- Proving algorithm `proof ← Prove(params, x, w)`. -/
  prove : Param → Inst → Wit → PMF Proof
  /-- Deterministic verification algorithm `Verify(params, x, proof) ∈ {false, true}`. -/
  verify : Param → Inst → Proof → Bool

namespace NIZKScheme

variable {Param Inst Wit Proof : Type} (S : NIZKScheme Param Inst Wit Proof)

/-- Definition 5 (`main.tex:287`): Perfect completeness for an NP-relation `R : Inst → Wit → Prop`:
every honest proof on `(params, x, w)` with `R x w` is accepted by `verify`. -/
def Complete (R : Inst → Wit → Prop) : Prop :=
  ∀ n, ∀ pp ∈ (S.setup n).support, ∀ x w, R x w →
    ∀ π ∈ (S.prove pp x w).support, S.verify pp x π = true

/-- Definition 5 (`main.tex:289`): Soundness with error bound `ε : ℕ → ℝ≥0`: on any statement `x`
with no witness (`¬ ∃ w, R x w`), a prover `Pstar` produces an accepting proof with probability at
most `ε n`. -/
def SoundWithBound (R : Inst → Wit → Prop) (Pstar : ℕ → Param → Inst → PMF Proof)
    (ε : ℕ → ℝ≥0) : Prop :=
  ∀ n x, (¬ ∃ w, R x w) →
    Game.succProbability (do
      let pp ← S.setup n
      let π ← Pstar n pp x
      return S.verify pp x π) ≤ ε n

/-- Definition 5 (`main.tex:291`): Perfect zero knowledge with a simulator `sim` that receives
only the security parameter and statement `x` and reproduces the joint `(params, proof)`
distribution. -/
def PerfectZeroKnowledge (R : Inst → Wit → Prop)
    (sim : ℕ → Inst → PMF (Param × Proof)) : Prop :=
  ∀ n x w, R x w →
    (do let pp ← S.setup n; let π ← S.prove pp x w; return (pp, π)) = sim n x

/-- Definition 5 (`main.tex:291`): Statistical zero knowledge with error `ε : ℕ → ℝ≥0`. -/
def StatisticalZeroKnowledge [Fintype Param] [Fintype Proof] (R : Inst → Wit → Prop)
    (sim : ℕ → Inst → PMF (Param × Proof)) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ n x w, R x w →
    Cslib.Probability.PMF.StatisticallyClose
      (do let pp ← S.setup n; let π ← S.prove pp x w; return (pp, π))
      (sim n x) (ε n)

end NIZKScheme

/-- Section 3.3 (`main.tex:282`): Interactive three-move Sigma protocol carrier, recalled from
`Cslib.Crypto.Protocols.SigmaProtocol`. -/
abbrev SigmaProtocol := Cslib.Crypto.Protocols.SigmaProtocol

/-- Section 3.3 (`main.tex:282`): Fiat–Shamir non-interactive prover in the random-oracle model,
recalled from `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKProve`. -/
abbrev fiatShamirNIZKProve := @Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKProve

/-- Section 3.3 (`main.tex:282`): Fiat–Shamir non-interactive verifier in the random-oracle model,
recalled from `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKVerify`. -/
abbrev fiatShamirNIZKVerify := @Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKVerify

/-- Section 3.3 (`main.tex:282`): Completeness of the Fiat–Shamir transform in the random-oracle
model, recalled from `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_complete`. -/
theorem fiatShamirNIZK_complete_recall
    {X Y T C Z : Type} [DecidableEq Y] [DecidableEq T] [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop}
    (hcomp : P.Complete R) {x : X} {y : Y} (hxy : R x y)
    (cache : List ((Y × T) × C)) :
    (do
      let coins ← P.commit x y
      let (π, cache') ← (OracleComp.interpret (Cslib.Crypto.Protocols.ROMSignature.oracle C)
        (Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKProve P x y coins)).run cache
      let (ok, _) ← (OracleComp.interpret (Cslib.Crypto.Protocols.ROMSignature.oracle C)
        (Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKVerify P y π)).run cache'
      return ok) = PMF.pure true :=
  Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_complete hcomp hxy cache

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate witness that `SymmetricPairing.zmodMul 11` and `IsQSDHSolution` are jointly
inhabited on a prime-order bilinear group (`p = 11`, `x = 3`, `c = 4`, `(3 + 4)⁻¹ = 8 mod 11`). -/
theorem fundamentals_nonvacuity_qsdh :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let bp := SymmetricPairing.zmodMul 11
    IsQSDHSolution bp.toBilinearPairing (3 : ZMod 11) (4 : ZMod 11) ((8 : ZMod 11) • bp.g) ∧
      bp.e ((8 : ZMod 11) • bp.g) ((3 : ZMod 11) • bp.g + (4 : ZMod 11) • bp.g) =
        bp.e bp.g bp.g := by
  have hne : (3 : ZMod 11) + (4 : ZMod 11) ≠ 0 := by decide
  have hmul : ((3 : ZMod 11) + (4 : ZMod 11)) * (8 : ZMod 11) = 1 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  dsimp only
  have hsol : IsQSDHSolution (SymmetricPairing.zmodMul 11).toBilinearPairing (3 : ZMod 11)
      (4 : ZMod 11) ((8 : ZMod 11) • (SymmetricPairing.zmodMul 11).g) := by
    have hinv : ((3 : ZMod 11) + (4 : ZMod 11))⁻¹ = (8 : ZMod 11) :=
      inv_eq_of_mul_eq_one_right hmul
    refine ⟨hne, ?_⟩
    rw [hinv]
    rfl
  exact ⟨hsol, (isQSDHSolution_iff_pairing _ 3 4 _).mp hsol⟩

end Papers.arxiv_1907_06381
