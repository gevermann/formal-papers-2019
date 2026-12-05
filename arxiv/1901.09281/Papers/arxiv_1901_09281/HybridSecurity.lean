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

public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Papers.arxiv_1901_09281.ProtocolAlgebra
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel

/-!
# Threat Model, Safe Exposure, and Arbitrary-Round Hybrid MPC Security

This module formalizes the semi-honest two-party threat model, the safe exposure property, and the
full arbitrary-iteration (`N = k + 1`) security proof of Mohamed Nassar's protocol in the ideal
additive homomorphic encryption hybrid model from *"A Practical Scheme for Two-Party Private Linear
Least Squares"* (`arXiv:1901.09281`, Sections IV.B and V, `main.tex:171-199, 258-348`), built on
`CslibFrontier.Crypto.Protocols.MPC.{Basic,Advantage,Asymptotic}`:

* **Section IV.B (`main.tex:174-199`)**:
  * **Definition 1**: `TwoPartyComplete` (probability-1 correctness) and
    `TwoPartyPerfectSemiHonestSecure` (combining completeness with
    `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateProper`), plus the bridge
    `twoParty_asymptotic_of_perfect` to `ProtocolFamily.SemiHonestSecure`.
  * **Property 1 & Definition 2 (`main.tex:185-199`)**: `SafeExposureMeans` (owner-key PHE,
    additive random masking, or secure MPC) and `SingleMsgMasked` (single-message uniform additive
    masking), together with two concrete `Cslib.Crypto.Protocols.MPC.Protocol` counterexamples
    documenting why per-message safe exposure is not literally equivalent to Definition 1
    (`main.tex:195`): reusing a pad across two messages (`padReuseProtocol`) satisfies per-message
    masking yet breaks simulation security (`padReuseProtocol_not_perfectSemiHonestPrivate`), while
    sending the output in the clear for the identity functionality (`clearRevealProtocol`)
    satisfies Definition 1 without encryption or masking (`clearRevealProtocol_secure`,
    `clearRevealProtocol_not_masked`).
* **Section V (`main.tex:258-348`, Arbitrary `N = k + 1` Iterations in the `F_AHE`-Hybrid Model)**:
  * Formalizes the ideal additive homomorphic encryption oracle (`aheSpec`, `aheWorld`) supporting
    Bob's key (`evalBobKey`) and Alice's key (`evalAliceKey`) over `ZMod M`, and the full
    `(k + 1)`-iteration protocol `plsProtocol M n η θ₀ k` implementing Figures 2–4.
  * Proves **completeness** (`plsProtocol_complete`: every supported execution outputs
    `gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ (k + 1)` for both parties).
  * Constructs explicit simulators `plsSim` for both corrupted Bob (`{0}`) and corrupted Alice
    (`{1}`) and proves **perfect semi-honest privacy** (`plsProtocol_perfectSemiHonestPrivateProper`
    and `plsProtocol_semiHonestAdvantage_eq_zero`, advantage `0` against every distinguisher for
    arbitrary `k : ℕ`).
  * Proves that every plaintext vector message masked by a fresh uniform pad over
    `Fin n → ZMod M` satisfies `SingleMsgMasked` (`plsProtocol_vecMask_safeExposure`).

## Main definitions

* `Papers.arxiv_1901_09281.bob`, `Papers.arxiv_1901_09281.alice`: canonical party indices in
  `Fin 2`.
* `Papers.arxiv_1901_09281.TwoPartyComplete`,
  `Papers.arxiv_1901_09281.TwoPartyPerfectSemiHonestSecure`: Definition 1 (`main.tex:174-182`).
* `Papers.arxiv_1901_09281.SafeExposureMeans`, `Papers.arxiv_1901_09281.SingleMsgMasked`:
  Property 1 and Definition 2 (`main.tex:185-199`).
* `Papers.arxiv_1901_09281.aheSpec`, `Papers.arxiv_1901_09281.aheWorld`: two-key ideal
  additive homomorphic encryption oracle over `ZMod M`.
* `Papers.arxiv_1901_09281.plsProtocol`, `Papers.arxiv_1901_09281.plsSim`: full
  `(k + 1)`-iteration two-party private linear least-squares protocol and simulators.

## Main results

* `Papers.arxiv_1901_09281.padReuseProtocol_not_perfectSemiHonestPrivate`,
  `Papers.arxiv_1901_09281.clearRevealProtocol_secure`,
  `Papers.arxiv_1901_09281.clearRevealProtocol_not_masked`: separation between per-message safe
  exposure (Definition 2) and simulation-based semi-honest security (Definition 1).
* `Papers.arxiv_1901_09281.plsProtocol_complete`,
  `Papers.arxiv_1901_09281.plsProtocol_perfectSemiHonestPrivateProper`,
  `Papers.arxiv_1901_09281.plsProtocol_secure`,
  `Papers.arxiv_1901_09281.plsProtocol_semiHonestAdvantage_eq_zero`: full completeness and
  perfect semi-honest privacy of `plsProtocol` for arbitrary iteration count `k + 1`.
-/

public section

namespace Papers.arxiv_1901_09281

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Matrix
open scoped NNReal

/-! ### Party Indices and Section IV.B Security Definitions (`main.tex:171-199`) -/

section ThreatModel

/-- Party index `0` represents Bob (`P₁`, owner of `(X₁, Y₁)`). -/
@[expose, reducible] def bob : Fin 2 := ⟨0, by decide⟩

/-- Party index `1` represents Alice (`P₂`, owner of `(X₂, Y₂)`). -/
@[expose, reducible] def alice : Fin 2 := ⟨1, by decide⟩

/-- Canonical 2-party embedding `Fin 2 ↪ Fin 2` mapping slot `0 ↦ bob` and slot `1 ↦ alice`. -/
@[expose, reducible] def twoPartyEmb : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)

/-- Two-party type family mapping `bob ↦ A` and `alice ↦ B`. -/
@[expose, reducible] def twoPartyTy (A B : Type) : Fin 2 → Type
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

/-- Dependent two-party tuple constructor mapping `bob ↦ a` and `alice ↦ b`. -/
@[expose, reducible] def twoPartyFun {P : Fin 2 → Type} (a : P bob) (b : P alice) :
    (i : Fin 2) → P i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Evaluating `twoPartyFun a b` at `bob` yields `a`. -/
@[simp] theorem twoPartyFun_bob {P : Fin 2 → Type} (a : P bob) (b : P alice) :
    twoPartyFun (P := P) a b bob = a := rfl

/-- Evaluating `twoPartyFun a b` at `alice` yields `b`. -/
@[simp] theorem twoPartyFun_alice {P : Fin 2 → Type} (a : P bob) (b : P alice) :
    twoPartyFun (P := P) a b alice = b := rfl

/-- Independent sampling of two-party coins packaged via `twoPartyFun`. -/
theorem eval_pi_twoPartyCoins {A B : Type} (pA : ProbComp A) (pB : ProbComp B) :
    ProbComp.eval
        (OracleComp.pi (twoPartyFun (P := fun i ↦ ProbComp (twoPartyTy A B i)) pA pB)) =
      (ProbComp.eval pA).bind fun a ↦
        (ProbComp.eval pB).map fun b ↦ twoPartyFun (P := twoPartyTy A B) a b := by
  simp only [OracleComp.pi_succ, OracleComp.pi_zero, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_map, PMF.map_bind]
  congr 1
  funext a
  congr 1
  funext b
  change PMF.pure (Fin.cons a (Fin.cons b fun i ↦ i.elim0)) =
    PMF.pure (twoPartyFun (P := twoPartyTy A B) a b)
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Completeness (Definition 1, first bullet, `main.tex:178`): on every input pair `(x₁, x₂)` and
every execution outcome in the support of `proto.evalWith W x`, both parties output `f x`. -/
@[expose] def TwoPartyComplete {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {In Coins Out : Fin 2 → Type} (proto : Protocol 2 spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : ((i : Fin 2) → In i) → (i : Fin 2) → Out i) : Prop :=
  ∀ (x : (i : Fin 2) → In i) (r : ((i : Fin 2) → PartyView In Coins sc i) × ((i : Fin 2) → Out i)),
    r ∈ (proto.evalWith W x).support → r.2 = f x

/-- Perfect semi-honest 2-party protocol security (Definition 1, `main.tex:174-182`, with exact
simulation): completeness together with `PerfectSemiHonestPrivateProper` against static
single-party corruptions. -/
def TwoPartyPerfectSemiHonestSecure {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {In Coins Out : Fin 2 → Type} (proto : Protocol 2 spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : ((i : Fin 2) → In i) → (i : Fin 2) → Out i)
    (S : (I : Finset (Fin 2)) → CoalitionSimulator sc In Coins Out I) : Prop :=
  TwoPartyComplete proto W f ∧
    PerfectSemiHonestPrivateProper proto W (Functionality.ofDeterministic f) S

/-- Bridge to asymptotic computational semi-honest security (`main.tex:174-182`): direct recall of
`Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure.of_perfect`. -/
theorem twoParty_asymptotic_of_perfect {P : ProtocolFamily 2} {setup : ℕ → PMF P.Desc}
    {I : Finset (Fin 2)} {E : P.Encoding} {S : SimulatorFamily P I}
    (hS : S.IsPPT E)
    (h : ∀ n d x, ProbComp.eval (idealJoint (P.functionality n d) I (S n d) x) =
      (P.protocol n d).realJoint (P.world n d) I x) :
    P.SemiHonestSecure setup I E :=
  ProtocolFamily.SemiHonestSecure.of_perfect hS h

/-- The three safe-exposure mechanisms listed in Property 1 (`main.tex:185-193`). -/
inductive SafeExposureMeans : Type where
  /-- Encrypted under the owner party's partially homomorphic public key (`main.tex:189`). -/
  | ownerPHE
  /-- Masked additively as `X + R` with a random pad `R` known only to the owner
  (`main.tex:190`). -/
  | additiveMask
  /-- Processed inside a proved secure multi-party computation / garbled-circuits protocol
  (`main.tex:191`). -/
  | secureMPC
  deriving DecidableEq, Repr

/-- Semantic characterization of single-message additive random masking (`main.tex:190`): there
exists a finite nonempty additive abelian group `G`, an encoding `encode : X → G`, and an
equivalence `decode : G ≃ M` such that the exposed message has distribution `decode (encode x + R)`
for uniform `R : G`. -/
def SingleMsgMasked {X M : Type} (msg : X → ProbComp M) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : Nonempty G)
    (encode : X → G) (decode : G ≃ M),
    ∀ x : X, ProbComp.eval (msg x) = (PMF.uniformOfFintype G).map (fun r ↦ decode (encode x + r))

/-- Any single message satisfying `SingleMsgMasked` has an input-independent distribution. -/
theorem singleMsgMasked_eq_of_inputs {X M : Type} {msg : X → ProbComp M}
    (h : SingleMsgMasked msg) (x₁ x₂ : X) :
    ProbComp.eval (msg x₁) = ProbComp.eval (msg x₂) := by
  obtain ⟨G, _, _, _, encode, decode, hmsg⟩ := h
  rw [hmsg x₁, hmsg x₂]
  have h1 : (PMF.uniformOfFintype G).map (fun r ↦ decode (encode x₁ + r)) =
      (PMF.uniformOfFintype G).map decode := by
    relabel_uniform (Equiv.addLeft (encode x₁)) with r
  have h2 : (PMF.uniformOfFintype G).map (fun r ↦ decode (encode x₂ + r)) =
      (PMF.uniformOfFintype G).map decode := by
    relabel_uniform (Equiv.addLeft (encode x₂)) with r
  rw [h1, h2]

/-- Every subset `I : Finset (Fin 2)` of cardinality at most `1` is `∅`, `{bob}`, or `{alice}`. -/
private theorem finset_fin2_card_le_one (I : Finset (Fin 2)) (hI : I.card ≤ 1) :
    I = ∅ ∨ I = {bob} ∨ I = {alice} := by
  by_cases h0 : bob ∈ I <;> by_cases h1 : alice ∈ I
  · exfalso
    have hsub : ({bob, alice} : Finset (Fin 2)) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({bob, alice} : Finset (Fin 2)).card ≤ I.card := Finset.card_le_card hsub
    have htwo : ({bob, alice} : Finset (Fin 2)).card = 2 := by decide
    omega
  · right; left
    have h0' : (0 : Fin 2) ∈ I := h0
    have h1' : (1 : Fin 2) ∉ I := h1
    ext x
    fin_cases x
    · simpa [Finset.mem_singleton] using h0'
    · simpa [Finset.mem_singleton] using h1'
  · right; right
    have h0' : (0 : Fin 2) ∉ I := h0
    have h1' : (1 : Fin 2) ∈ I := h1
    ext x
    fin_cases x
    · simpa [Finset.mem_singleton] using h0'
    · simpa [Finset.mem_singleton] using h1'
  · left
    have h0' : (0 : Fin 2) ∉ I := h0
    have h1' : (1 : Fin 2) ∉ I := h1
    ext x
    fin_cases x
    · simpa using h0'
    · simpa using h1'

/-! #### Counterexamples to Literal Equivalence of Definition 1 and Definition 2 (`main.tex:195`) -/

/-- Schedule for the pad-reuse protocol: Bob sends two masked messages to Alice. -/
@[expose, reducible] def padReuseSchedule (M : ℕ) : Schedule 2 noOracleSpec :=
  [.message bob alice (ZMod M), .message bob alice (ZMod M)]

/-- Input types for `padReuseProtocol`: Bob holds `x : ZMod M`, Alice holds `Unit`. -/
@[expose, reducible] def PadReuseIn (M : ℕ) : Fin 2 → Type :=
  twoPartyTy (ZMod M) Unit

/-- Coin types for `padReuseProtocol`: Bob draws a single uniform pad `R : ZMod M`. -/
@[expose, reducible] def PadReuseCoins (M : ℕ) : Fin 2 → Type :=
  twoPartyTy (ZMod M) Unit

/-- Two-message pad-reuse protocol computing the constant `Unit` functionality: Bob draws a single
uniform pad `R : ZMod M` and sends `x + R` followed by `R` to Alice. Each individual message is
uniformly masked (`SingleMsgMasked`), yet Alice recovers `x = msg₁ - msg₂` deterministically. -/
noncomputable def padReuseProtocol (M : ℕ) [NeZero M] :
    Protocol 2 noOracleSpec (padReuseSchedule M) (PadReuseIn M) (PadReuseCoins M)
      (fun _ ↦ Unit) where
  sampleCoins := twoPartyFun (P := fun i ↦ ProbComp (PadReuseCoins M i))
    (ProbComp.uniform (ZMod M)) (pure ())
  steps :=
    .message (sender := bob) (receiver := alice) (fun st ↦ st.1 + st.2)
      (.message (sender := bob) (receiver := alice) (fun st ↦ st.1.2)
        (.done fun _ _ ↦ ()))

/-- The first message `x + R` of `padReuseProtocol` individually satisfies `SingleMsgMasked`. -/
theorem padReuseProtocol_msg1_masked (M : ℕ) [NeZero M] :
    SingleMsgMasked (fun x : ZMod M ↦ (fun r ↦ x + r) <$> ProbComp.uniform (ZMod M)) :=
  ⟨ZMod M, inferInstance, inferInstance, inferInstance, id, Equiv.refl (ZMod M), fun x ↦ by
    simp [ProbComp.eval_map, ProbComp.eval_uniform]⟩

/-- The second message `0 + R` of `padReuseProtocol` individually satisfies `SingleMsgMasked`. -/
theorem padReuseProtocol_msg2_masked (M : ℕ) [NeZero M] :
    SingleMsgMasked (fun _ : ZMod M ↦ (fun r : ZMod M ↦ (0 : ZMod M) + r) <$>
      ProbComp.uniform (ZMod M)) :=
  ⟨ZMod M, inferInstance, inferInstance, inferInstance, fun _ ↦ 0, Equiv.refl (ZMod M), fun _ ↦ by
    simp only [zero_add, Equiv.refl_apply, ProbComp.eval_map, ProbComp.eval_uniform]⟩

/-- Forward counterexample (`main.tex:195`): for `2 ≤ M`, `padReuseProtocol M` satisfies
per-message additive masking on both messages yet admits NO simulator achieving
`PerfectSemiHonestPrivateProper` for the constant functionality. -/
theorem padReuseProtocol_not_perfectSemiHonestPrivate (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    ¬ ∃ S : (I : Finset (Fin 2)) →
        CoalitionSimulator (padReuseSchedule M) (PadReuseIn M) (PadReuseCoins M) (fun _ ↦ Unit) I,
      PerfectSemiHonestPrivateProper (padReuseProtocol M) noOracleWorld
        (Functionality.ofDeterministic fun _ _ ↦ ()) S := by
  rintro ⟨S, hS⟩
  have : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr (by omega)
  let x₀ : (i : Fin 2) → PadReuseIn M i := twoPartyFun (P := PadReuseIn M) (0 : ZMod M) ()
  let x₁ : (i : Fin 2) → PadReuseIn M i := twoPartyFun (P := PadReuseIn M) (1 : ZMod M) ()
  have hne_univ : ({alice} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hEq0 := hS {alice} hne_univ x₀
  have hEq1 := hS {alice} hne_univ x₁
  have hrest : ({alice} : Finset (Fin 2)).restrict x₀ = ({alice} : Finset (Fin 2)).restrict x₁ := by
    funext ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  have hideal :
      ProbComp.eval (idealJoint (Functionality.ofDeterministic fun _ _ ↦ ())
        {alice} (S {alice}) x₀) =
      ProbComp.eval (idealJoint (Functionality.ofDeterministic fun _ _ ↦ ())
        {alice} (S {alice}) x₁) := by
    simp only [idealJoint, Functionality.ofDeterministic, hrest]
  have hreal :
      (padReuseProtocol M).realJoint noOracleWorld {alice} x₀ =
      (padReuseProtocol M).realJoint noOracleWorld {alice} x₁ :=
    hEq0.symm.trans (hideal.trans hEq1)
  let extract :
      ((j : ({alice} : Finset (Fin 2))) →
        PartyView (PadReuseIn M) (PadReuseCoins M) (padReuseSchedule M) j) ×
      ((i : Fin 2) → Unit) → ZMod M :=
    fun p ↦
      let v := p.1 ⟨alice, Finset.mem_singleton_self alice⟩
      v.received.1 rfl - v.received.2.1 rfl
  have hmap := congrArg (PMF.map extract) hreal
  have hmap_eval : ∀ x : (i : Fin 2) → PadReuseIn M i,
      ((padReuseProtocol M).realJoint noOracleWorld {alice} x).map extract =
        PMF.pure (x bob) := by
    intro x
    rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_comp, PMF.map_bind]
    have hcoins : ProbComp.eval (OracleComp.pi (padReuseProtocol M).sampleCoins) =
        (PMF.uniformOfFintype (ZMod M)).map
          (fun r ↦ twoPartyFun (P := PadReuseCoins M) r ()) := by
      have h := eval_pi_twoPartyCoins (ProbComp.uniform (ZMod M)) (pure ())
      simp only [ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_map] at h
      exact h.trans (PMF.bind_pure_comp _ _)
    rw [hcoins, PMF.bind_map]
    have hstep : ∀ r : ZMod M,
        PMF.map (extract ∘ Prod.map ({alice} : Finset (Fin 2)).restrict id)
          (PMF.map
            (fun recv ↦
              let views : (i : Fin 2) →
                PartyView (PadReuseIn M) (PadReuseCoins M) (padReuseSchedule M) i :=
                fun i ↦ ⟨x i, twoPartyFun (P := PadReuseCoins M) r () i, recv i⟩
              (views, fun i ↦ (padReuseProtocol M).outputOfView i (views i)))
            ((padReuseProtocol M).steps.evalWith noOracleWorld
              (fun i ↦ (x i, twoPartyFun (P := PadReuseCoins M) r () i)))) =
          PMF.pure (x bob) := by
      intro r
      simp only [padReuseProtocol, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map,
        Function.comp_def, Prod.map, extract]
      congr 1
      change (x bob + r) - r = x bob
      abel
    have hbind :
        (PMF.uniformOfFintype (ZMod M)).bind (fun r ↦
          PMF.map (extract ∘ Prod.map ({alice} : Finset (Fin 2)).restrict id)
            (PMF.map
              (fun recv ↦
                let views : (i : Fin 2) →
                  PartyView (PadReuseIn M) (PadReuseCoins M) (padReuseSchedule M) i :=
                  fun i ↦ ⟨x i, twoPartyFun (P := PadReuseCoins M) r () i, recv i⟩
                (views, fun i ↦ (padReuseProtocol M).outputOfView i (views i)))
              ((padReuseProtocol M).steps.evalWith noOracleWorld
                (fun i ↦ (x i, twoPartyFun (P := PadReuseCoins M) r () i))))) =
          PMF.pure (x bob) := by
      simp_rw [hstep]
      exact PMF.bind_const _ _
    exact hbind
  rw [hmap_eval x₀, hmap_eval x₁] at hmap
  have hx₀ : x₀ bob = (0 : ZMod M) := rfl
  have hx₁ : x₁ bob = (1 : ZMod M) := rfl
  rw [hx₀, hx₁] at hmap
  have hval := congrFun (congrArg DFunLike.coe hmap) (0 : ZMod M)
  simp only [PMF.pure_apply, ↓reduceIte] at hval
  by_cases h01 : (0 : ZMod M) = 1
  · exact zero_ne_one h01
  · simp [h01] at hval

/-- Schedule for the clear-reveal protocol: Bob sends his input `x` directly to Alice. -/
@[expose, reducible] def clearRevealSchedule (M : ℕ) : Schedule 2 noOracleSpec :=
  [.message bob alice (ZMod M)]

/-- Clear-reveal protocol for the identity functionality `f(x, ()) = (x, x)`: Bob sends `x` in the
clear to Alice with zero randomness. -/
def clearRevealProtocol (M : ℕ) :
    Protocol 2 noOracleSpec (clearRevealSchedule M) (PadReuseIn M) (fun _ ↦ Unit)
      (fun _ ↦ ZMod M) where
  sampleCoins := fun _ ↦ pure ()
  steps :=
    .message (sender := bob) (receiver := alice) (fun st ↦ st.1)
      (.done fun i st ↦
        match i with
        | ⟨0, _⟩ => st.1.1
        | ⟨1, _⟩ => st.2 rfl)

/-- Simulator for `clearRevealProtocol`: simulates Alice's received message directly from her
output `y alice = x bob`. -/
def clearRevealSim (M : ℕ) :
    (I : Finset (Fin 2)) →
      CoalitionSimulator (clearRevealSchedule M) (PadReuseIn M) (fun _ ↦ Unit)
        (fun _ ↦ ZMod M) I :=
  fun _ xI yI ↦ pure fun j ↦
    ⟨xI j, (), (fun _ ↦ yI j, ())⟩

/-- Backward counterexample (`main.tex:195`): `clearRevealProtocol M` satisfies Definition 1
(`TwoPartyPerfectSemiHonestSecure`) for `f(x, ()) = (x, x)` with zero encryption or masking. -/
theorem clearRevealProtocol_secure (M : ℕ) :
    TwoPartyPerfectSemiHonestSecure (clearRevealProtocol M) noOracleWorld
      (fun x _ ↦ x bob) (clearRevealSim M) := by
  have hEval : ∀ x : (i : Fin 2) → PadReuseIn M i,
      (clearRevealProtocol M).evalWith noOracleWorld x =
        PMF.pure
          ((fun i : Fin 2 ↦
              ⟨x i, (), (Round.deliverMessage (Msg := ZMod M) (x bob) i, ())⟩),
            fun _ ↦ x bob) := by
    intro x
    rw [Protocol.evalWith_eq]
    have hpi : ProbComp.eval (OracleComp.pi (clearRevealProtocol M).sampleCoins) =
        PMF.pure (fun _ ↦ ()) :=
      ProbComp.eval_pi_pure (fun _ ↦ ())
    rw [hpi, PMF.pure_bind]
    simp only [clearRevealProtocol, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]
    congr 1
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have hComp : TwoPartyComplete (clearRevealProtocol M) noOracleWorld (fun x _ ↦ x bob) := by
    intro x r hr
    rw [hEval x, PMF.mem_support_pure_iff] at hr
    rw [hr]
  refine ⟨hComp, ?_⟩
  refine (perfectSemiHonestPrivateLe_of_deterministic 1 (clearRevealProtocol M) noOracleWorld
    (fun x _ ↦ x bob) (clearRevealSim M) ?_ hComp).proper_of_succ_eq rfl
  intro I _ x
  rw [hEval x, PMF.pure_map]
  simp only [clearRevealSim, ProbComp.eval_pure]
  congr 1

/-- Sending `x` deterministically in the clear fails `SingleMsgMasked` for every `2 ≤ M`. -/
theorem clearRevealProtocol_not_masked (M : ℕ) (hM : 2 ≤ M) :
    ¬ SingleMsgMasked (fun x : ZMod M ↦ (pure x : ProbComp (ZMod M))) := by
  intro hmask
  have : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr (by omega)
  have heq := singleMsgMasked_eq_of_inputs hmask (0 : ZMod M) 1
  simp only [ProbComp.eval_pure] at heq
  have hval := congrFun (congrArg DFunLike.coe heq) (0 : ZMod M)
  simp only [PMF.pure_apply, ↓reduceIte] at hval
  by_cases h01 : (0 : ZMod M) = 1
  · exact zero_ne_one h01
  · simp [h01] at hval

end ThreatModel

/-! ### Section V: Full `(k + 1)`-Iteration Protocol in the `F_AHE`-Hybrid Model -/

section HybridProtocol

variable (M n : ℕ)

/-- Operations of the two-key ideal additive homomorphic encryption oracle `F_AHE` over `ZMod M`:
`evalBobKey` evaluates `(A₁ + A₂) θ̃ - (b₁ + b₂) + rA` under Bob's key (delivered to Bob), and
`evalAliceKey` evaluates `A₂ rBold + rBsub` under Alice's key (delivered to Alice). -/
inductive AheOp : Type where
  /-- Homomorphic gradient evaluation under Bob's key (`main.tex:266-271, 280-284`). -/
  | evalBobKey
  /-- Homomorphic sub-protocol product under Alice's key (`main.tex:310-314`). -/
  | evalAliceKey
  deriving DecidableEq

/-- Two-key ideal additive homomorphic encryption specification over `ZMod M`. -/
@[expose, reducible] def aheSpec : MultiOracleSpec where
  Op := AheOp
  arity _ := 2
  Query op s :=
    match op with
    | .evalBobKey =>
        twoPartyTy (Matrix (Fin n) (Fin n) (ZMod M) × (Fin n → ZMod M))
          (Matrix (Fin n) (Fin n) (ZMod M) × (Fin n → ZMod M) ×
            (Fin n → ZMod M) × (Fin n → ZMod M)) s
    | .evalAliceKey =>
        twoPartyTy ((Fin n → ZMod M) × (Fin n → ZMod M))
          (Matrix (Fin n) (Fin n) (ZMod M)) s
  Answer op s :=
    match op with
    | .evalBobKey => twoPartyTy (Fin n → ZMod M) Unit s
    | .evalAliceKey => twoPartyTy Unit (Fin n → ZMod M) s

/-- Ideal deterministic memoryless world for `aheSpec M n`. -/
def aheWorld : MultiOracleWorld (aheSpec M n) := fun op q ↦
  match op with
  | .evalBobKey =>
      let (A₁, b₁) := q bob
      let (A₂, b₂, θTilde, rA) := q alice
      pure (twoPartyFun (P := (aheSpec M n).Answer .evalBobKey)
        ((A₁ + A₂) *ᵥ θTilde - (b₁ + b₂) + rA) ())
  | .evalAliceKey =>
      let (rBold, rBsub) := q bob
      let A₂ := q alice
      pure (twoPartyFun (P := (aheSpec M n).Answer .evalAliceKey) () (A₂ *ᵥ rBold + rBsub))

/-- Party inputs for the private linear least-squares protocol: each party holds its local Gram
matrix and cross-product vector `(X_iᵀ X_i, X_iᵀ Y_i)` over `ZMod M`. -/
@[expose, reducible] def PlsIn : Fin 2 → Type :=
  fun _ ↦ Matrix (Fin n) (Fin n) (ZMod M) × (Fin n → ZMod M)

/-- Party outputs: both Bob and Alice output the final iterate `θ_{k+1} : Fin n → ZMod M`. -/
@[expose, reducible] def PlsOut : Fin 2 → Type :=
  fun _ ↦ Fin n → ZMod M

/-- Bob's private random masking coins across `k + 1` iterations (`R_0^B, ..., R_k^B` and
sub-protocol masks `R_0^{B,sub}, ..., R_{k-1}^{B,sub}`). -/
@[ext] structure BobCoins (M n k : ℕ) where
  /-- End-of-round masks `bMasks 0 = R_0^B` through `bMasks (Fin.last k) = R_N^B`. -/
  bMasks : Fin (k + 1) → (Fin n → ZMod M)
  /-- Sub-protocol masks `R_j^{B,sub}` for `j : Fin k`. -/
  subMasks : Fin k → (Fin n → ZMod M)

/-- Alice's private random masking coins across `k + 1` iterations (`R_0^A` and loop masks
`(R_j^{A,1}, R_j^{A,2})`). -/
@[ext] structure AliceCoins (M n k : ℕ) where
  /-- Round-0 mask `R_0^A`. -/
  rA0 : Fin n → ZMod M
  /-- Main-loop masks `R_j^{A,1}` for `j : Fin k`. -/
  rA1 : Fin k → (Fin n → ZMod M)
  /-- Sub-protocol masks `R_j^{A,2}` for `j : Fin k`. -/
  rA2 : Fin k → (Fin n → ZMod M)

/-- Equivalence between `BobCoins M n k` and its product of fields. -/
def bobCoinsEquivProd (M n k : ℕ) :
    BobCoins M n k ≃ (Fin (k + 1) → (Fin n → ZMod M)) × (Fin k → (Fin n → ZMod M)) where
  toFun c := (c.bMasks, c.subMasks)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `AliceCoins M n k` and its nested product of fields. -/
def aliceCoinsEquivProd (M n k : ℕ) :
    AliceCoins M n k ≃
      (Fin n → ZMod M) × (Fin k → (Fin n → ZMod M)) × (Fin k → (Fin n → ZMod M)) where
  toFun c := (c.rA0, c.rA1, c.rA2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBobCoins (M n k : ℕ) [NeZero M] : Fintype (BobCoins M n k) :=
  Fintype.ofEquiv _ (bobCoinsEquivProd M n k).symm

instance instFintypeAliceCoins (M n k : ℕ) [NeZero M] : Fintype (AliceCoins M n k) :=
  Fintype.ofEquiv _ (aliceCoinsEquivProd M n k).symm

instance instNonemptyBobCoins (M n k : ℕ) : Nonempty (BobCoins M n k) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩⟩

instance instNonemptyAliceCoins (M n k : ℕ) : Nonempty (AliceCoins M n k) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩⟩

/-- Combined coin family for `plsProtocol`. -/
@[expose, reducible] def PlsCoins (M n k : ℕ) : Fin 2 → Type :=
  twoPartyTy (BobCoins M n k) (AliceCoins M n k)

/-- Convert `(BobCoins, AliceCoins)` into the `ℕ → RoundMasks` sequence consumed by
`runProtocolState`. -/
def toRoundMasks {M n k : ℕ} (rB : BobCoins M n k) (rA : AliceCoins M n k) (j : ℕ) :
    RoundMasks (ZMod M) (Fin n) :=
  if h : j < k then
    { rA1 := rA.rA1 ⟨j, h⟩
      rBsub := rB.subMasks ⟨j, h⟩
      rA2 := rA.rA2 ⟨j, h⟩
      rB := rB.bMasks ⟨j + 1, Nat.succ_lt_succ h⟩ }
  else
    { rA1 := 0, rBsub := 0, rA2 := 0, rB := 0 }

/-- Schedule for Round 0 (Setup + Step 0 → 1, `main.tex:264-278`). -/
@[expose, reducible] def plsInitSchedule : Schedule 2 (aheSpec M n) :=
  [.oracle .evalBobKey twoPartyEmb, .message bob alice (Fin n → ZMod M)]

/-- Schedule for one loop iteration starting and ending at `(1)` (Figure 3 + Figure 4,
`main.tex:279-325`). -/
@[expose, reducible] def plsOneLoopSchedule : Schedule 2 (aheSpec M n) :=
  [ .oracle .evalBobKey twoPartyEmb,
    .oracle .evalAliceKey twoPartyEmb,
    .message alice bob (Fin n → ZMod M),
    .message bob alice (Fin n → ZMod M) ]

/-- Schedule for `m` loop iterations. -/
@[expose, reducible] def plsLoopSchedule : ℕ → Schedule 2 (aheSpec M n)
  | 0 => []
  | m + 1 => plsLoopSchedule m ++ plsOneLoopSchedule M n

/-- Final reveal schedule (`main.tex:343`): Bob publishes `R_N^B`, Alice shares `θ_N`. -/
@[expose, reducible] def plsRevealSchedule : Schedule 2 (aheSpec M n) :=
  [.message bob alice (Fin n → ZMod M), .message alice bob (Fin n → ZMod M)]

/-- Full protocol schedule for `k + 1` gradient descent iterations. -/
@[expose, reducible] def plsSchedule (k : ℕ) : Schedule 2 (aheSpec M n) :=
  plsInitSchedule M n ++ plsLoopSchedule M n k ++ plsRevealSchedule M n

/-- Local intermediate state type of party `i` between iterations of `plsProtocol`. -/
@[expose, reducible] def PlsLoopState (M n k : ℕ) : Fin 2 → Type :=
  twoPartyTy
    ((Matrix (Fin n) (Fin n) (ZMod M) × (Fin n → ZMod M)) × BobCoins M n k × (Fin n → ZMod M))
    ((Matrix (Fin n) (Fin n) (ZMod M) × (Fin n → ZMod M)) × AliceCoins M n k ×
      (Fin n → ZMod M) × (Fin n → ZMod M))

/-- Round-0 protocol steps (`main.tex:264-278`). -/
def plsInitSteps (η : ZMod M) (θ₀ : Fin n → ZMod M) (k : ℕ) :
    Steps (fun i ↦ PlsIn M n i × PlsCoins M n k i) (PlsLoopState M n k) (plsInitSchedule M n) :=
  .oracle (spec := aheSpec M n) (op := AheOp.evalBobKey) (parties := twoPartyEmb)
    (fun s ↦
      match s with
      | ⟨0, _⟩ => fun st ↦ st.1
      | ⟨1, _⟩ => fun st ↦ (st.1.1, st.1.2, θ₀, st.2.rA0))
    (.message (sender := bob) (receiver := alice)
      (fun st ↦ (θ₀ - η • st.2 bob rfl) + st.1.2.bMasks 0)
      (.done fun i st ↦
        match i with
        | ⟨0, _⟩ => (st.1.1.1, st.1.1.2, θ₀ - η • st.1.2 bob rfl)
        | ⟨1, _⟩ =>
            (st.1.1.1, st.1.1.2, st.2 rfl + η • st.1.1.2.rA0, st.1.1.2.rA0)))

/-- One loop-iteration step for index `j : Fin k` (Figure 3 + Figure 4, `main.tex:279-325`). -/
def plsOneLoopSteps (η : ZMod M) {k : ℕ} (j : Fin k) :
    Steps (PlsLoopState M n k) (PlsLoopState M n k) (plsOneLoopSchedule M n) :=
  .oracle (spec := aheSpec M n) (op := AheOp.evalBobKey) (parties := twoPartyEmb)
    (fun s ↦
      match s with
      | ⟨0, _⟩ => fun st ↦ st.1
      | ⟨1, _⟩ => fun st ↦ (st.1.1, st.1.2, st.2.2.1, st.2.1.rA1 j))
    (.oracle (spec := aheSpec M n) (op := AheOp.evalAliceKey) (parties := twoPartyEmb)
      (fun s ↦
        match s with
        | ⟨0, _⟩ => fun st ↦ (st.1.2.1.bMasks j.castSucc, st.1.2.1.subMasks j)
        | ⟨1, _⟩ => fun st ↦ st.1.1.1)
      (.message (sender := alice) (receiver := bob)
        (fun st ↦ st.2 alice rfl + st.1.1.2.1.rA2 j)
        (.message (sender := bob) (receiver := alice)
          (fun st ↦
            let w := st.1.1.2 bob rfl
            let A₁ := st.1.1.1.1.1
            let rB := st.1.1.1.2.1
            let bobTheta := st.1.1.1.2.2
            let t := st.2 rfl
            let v := w - A₁ *ᵥ rB.bMasks j.castSucc
            let d := v - (t - rB.subMasks j)
            (bobTheta - η • d) + rB.bMasks j.succ)
          (.done fun i st ↦
            match i with
            | ⟨0, _⟩ =>
                let w := st.1.1.1.2 bob rfl
                let A₁ := st.1.1.1.1.1.1
                let rB := st.1.1.1.1.2.1
                let bobTheta := st.1.1.1.1.2.2
                let t := st.1.2 rfl
                let v := w - A₁ *ᵥ rB.bMasks j.castSucc
                let d := v - (t - rB.subMasks j)
                (st.1.1.1.1.1, rB, bobTheta - η • d)
            | ⟨1, _⟩ =>
                let rA := st.1.1.1.1.2.1
                let sOld := st.1.1.1.1.2.2.2
                let sNew := sOld + rA.rA1 j - rA.rA2 j
                (st.1.1.1.1.1, rA, st.2 rfl + η • sNew, sNew)))))

/-- `m` sequential loop iterations (`m ≤ k`). -/
def plsLoopSteps (η : ZMod M) {k : ℕ} :
    (m : ℕ) → m ≤ k → Steps (PlsLoopState M n k) (PlsLoopState M n k) (plsLoopSchedule M n m)
  | 0, _ => .done fun _ st ↦ st
  | m + 1, hm =>
      (plsLoopSteps η m (Nat.le_of_succ_le hm)).append
        (plsOneLoopSteps M n η ⟨m, hm⟩)

/-- Final reveal steps (`main.tex:343`): Bob reveals `R_N^B = bMasks (Fin.last k)`, Alice recovers
`θ_N = aliceMaskedTheta - R_N^B` and sends `θ_N` to Bob. -/
def plsRevealSteps (k : ℕ) :
    Steps (PlsLoopState M n k) (PlsOut M n) (plsRevealSchedule M n) :=
  .message (sender := bob) (receiver := alice)
    (fun st ↦ st.2.1.bMasks (Fin.last k))
    (.message (sender := alice) (receiver := bob)
      (fun st ↦ st.1.2.2.1 - st.2 rfl)
      (.done fun i st ↦
        match i with
        | ⟨0, _⟩ => st.2 rfl
        | ⟨1, _⟩ => st.1.1.2.2.1 - st.1.2 rfl))

/-- Full `(k + 1)`-iteration private linear least-squares protocol in the `F_AHE`-hybrid model
(Figures 2–4, `main.tex:258-343`). -/
noncomputable def plsProtocol [NeZero M] (η : ZMod M) (θ₀ : Fin n → ZMod M) (k : ℕ) :
    Protocol 2 (aheSpec M n) (plsSchedule M n k) (PlsIn M n) (PlsCoins M n k) (PlsOut M n) where
  sampleCoins := twoPartyFun (P := fun i ↦ ProbComp (PlsCoins M n k i))
    (ProbComp.uniform (BobCoins M n k)) (ProbComp.uniform (AliceCoins M n k))
  steps :=
    ((plsInitSteps M n η θ₀ k).append (plsLoopSteps M n η k le_rfl)).append
      (plsRevealSteps M n k)

/-- Target deterministic `(k + 1)`-step gradient descent functionality (`main.tex:147, 227`). -/
@[expose] def plsFunctionality (η : ZMod M) (θ₀ : Fin n → ZMod M) (k : ℕ)
    (x : (i : Fin 2) → PlsIn M n i) : (i : Fin 2) → PlsOut M n i :=
  fun _ ↦ gdIter ((x bob).1 + (x alice).1) ((x bob).2 + (x alice).2) η θ₀ (k + 1)

/-! #### Deterministic Transcript Evaluation and Algebraic Invariant Link -/

/-- Exact received transcript of Round 0 given `(u₀, m₀)`. -/
private def mkInitRecv (u₀ m₀ : Fin n → ZMod M) (i : Fin 2) :
    (plsInitSchedule M n).Received i :=
  (Round.deliverOracle (spec := aheSpec M n) (op := AheOp.evalBobKey) twoPartyEmb
      (twoPartyFun (P := (aheSpec M n).Answer AheOp.evalBobKey) u₀ ()) i,
    (Round.deliverMessage (spec := aheSpec M n) m₀ i, ()))

/-- Exact received transcript of one loop step given `(w, z, t, mNext)`. -/
private def mkOneLoopRecv (w z t mNext : Fin n → ZMod M) (i : Fin 2) :
    (plsOneLoopSchedule M n).Received i :=
  (Round.deliverOracle (spec := aheSpec M n) (op := AheOp.evalBobKey) twoPartyEmb
      (twoPartyFun (P := (aheSpec M n).Answer AheOp.evalBobKey) w ()) i,
    (Round.deliverOracle (spec := aheSpec M n) (op := AheOp.evalAliceKey) twoPartyEmb
        (twoPartyFun (P := (aheSpec M n).Answer AheOp.evalAliceKey) () z) i,
      (Round.deliverMessage (spec := aheSpec M n) t i,
        (Round.deliverMessage (spec := aheSpec M n) mNext i, ()))))

/-- Exact received transcript of `m` loop steps built from per-round tuples. -/
private def mkLoopRecv {k : ℕ} (w z t mNext : Fin k → (Fin n → ZMod M)) :
    (m : ℕ) → m ≤ k → (i : Fin 2) → (plsLoopSchedule M n m).Received i
  | 0, _, _ => ()
  | m + 1, hm, i =>
      Schedule.Received.append
        (mkLoopRecv w z t mNext m (Nat.le_of_succ_le hm) i)
        (mkOneLoopRecv M n (w ⟨m, hm⟩) (z ⟨m, hm⟩) (t ⟨m, hm⟩) (mNext ⟨m, hm⟩) i)

/-- Exact received transcript of the final reveal stage given `(bFinal, out)`. -/
private def mkRevealRecv (bFinal out : Fin n → ZMod M) (i : Fin 2) :
    (plsRevealSchedule M n).Received i :=
  (Round.deliverMessage bFinal i, (Round.deliverMessage out i, ()))

/-- Full received transcript assembled from all round values. -/
private def mkFullRecv {k : ℕ} (u₀ m₀ : Fin n → ZMod M)
    (w z t mNext : Fin k → (Fin n → ZMod M)) (bFinal out : Fin n → ZMod M) (i : Fin 2) :
    (plsSchedule M n k).Received i :=
  Schedule.Received.append
    (Schedule.Received.append (mkInitRecv M n u₀ m₀ i) (mkLoopRecv M n w z t mNext k le_rfl i))
    (mkRevealRecv M n bFinal out i)

/-- Algebraic protocol state reached after `m` loop iterations (`m + 1` total steps). -/
private def algState {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) (m : ℕ) :
    ProtocolState (ZMod M) (Fin n) :=
  runProtocolState (x bob).1 (x alice).1 (x bob).2 (x alice).2 η θ₀ rA.rA0 (rB.bMasks 0)
    (toRoundMasks rB rA) m

/-- Local loop state vector matching `algState ... m`. -/
private def loopStateAt {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) (m : ℕ) :
    (i : Fin 2) → PlsLoopState M n k i :=
  let st := algState M n η θ₀ x rB rA m
  twoPartyFun (P := PlsLoopState M n k) (x bob, rB, st.bobMaskedTheta)
    (x alice, rA, st.aliceMaskedTheta, st.aliceMaskSum)

/-- Helper: `algState` records `bobLastMask = rB.bMasks ⟨m, hm⟩` for all `m ≤ k`. -/
private theorem algState_bobLastMask {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k)
    (m : ℕ) (hm : m ≤ k) :
    (algState M n η θ₀ x rB rA m).bobLastMask = rB.bMasks ⟨m, Nat.lt_succ_of_le hm⟩ := by
  cases m with
  | zero =>
      simp [algState]
  | succ m =>
      have hlt : m < k := hm
      simp [algState, toRoundMasks, hlt]

/-- Deterministic evaluation of `plsInitSteps`. -/
private theorem evalWith_plsInitSteps {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) :
    let u₀ := ((x bob).1 + (x alice).1) *ᵥ θ₀ - ((x bob).2 + (x alice).2) + rA.rA0
    let m₀ := (θ₀ - η • u₀) + rB.bMasks 0
    (plsInitSteps M n η θ₀ k).evalWith (aheWorld M n)
        (fun i ↦ (x i, twoPartyFun (P := PlsCoins M n k) rB rA i)) =
      PMF.pure (mkInitRecv M n u₀ m₀) := by
  simp only [plsInitSteps, Steps.evalWith_oracle, Steps.evalWith_message, Steps.evalWith_done,
    aheWorld, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
  rfl

/-- Output state of `plsInitSteps` matches `loopStateAt ... 0`. -/
private theorem outputAt_plsInitSteps {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) (i : Fin 2) :
    let u₀ := ((x bob).1 + (x alice).1) *ᵥ θ₀ - ((x bob).2 + (x alice).2) + rA.rA0
    let m₀ := (θ₀ - η • u₀) + rB.bMasks 0
    (plsInitSteps M n η θ₀ k).outputAt i
        (x i, twoPartyFun (P := PlsCoins M n k) rB rA i) (mkInitRecv M n u₀ m₀ i) =
      loopStateAt M n η θ₀ x rB rA 0 i := by
  fin_cases i
  · simp only [plsInitSteps, Steps.outputAt, mkInitRecv, loopStateAt, algState,
      runProtocolState_zero, roundZeroStep_bobMaskedTheta]
    rfl
  · simp only [plsInitSteps, Steps.outputAt, mkInitRecv, loopStateAt, algState,
      runProtocolState_zero, roundZeroStep_aliceMaskedTheta, roundZeroStep_aliceMaskSum,
      Round.deliverMessage_apply]

/-- Exact per-round `(w, z, t, mNext)` values in iteration `j : Fin k`. -/
private def realW {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) (j : Fin k) :
    Fin n → ZMod M :=
  ((x bob).1 + (x alice).1) *ᵥ (algState M n η θ₀ x rB rA j.val).aliceMaskedTheta -
    ((x bob).2 + (x alice).2) + rA.rA1 j

private def realZ {k : ℕ} (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (j : Fin k) :
    Fin n → ZMod M :=
  (x alice).1 *ᵥ rB.bMasks j.castSucc + rB.subMasks j

private def realT {k : ℕ} (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k)
    (rA : AliceCoins M n k) (j : Fin k) : Fin n → ZMod M :=
  realZ M n x rB j + rA.rA2 j

private def realMNext {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) (j : Fin k) :
    Fin n → ZMod M :=
  (algState M n η θ₀ x rB rA (j.val + 1)).bobMaskedTheta + rB.bMasks j.succ

/-- Deterministic evaluation of `plsOneLoopSteps`. -/
private theorem evalWith_plsOneLoopSteps {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) (j : Fin k) :
    (plsOneLoopSteps M n η j).evalWith (aheWorld M n) (loopStateAt M n η θ₀ x rB rA j.val) =
      PMF.pure (mkOneLoopRecv M n (realW M n η θ₀ x rB rA j) (realZ M n x rB j)
        (realT M n x rB rA j) (realMNext M n η θ₀ x rB rA j)) := by
  have hbm := algState_bobLastMask M n η θ₀ x rB rA j.val (Nat.le_of_lt j.isLt)
  dsimp only [algState] at hbm
  simp only [plsOneLoopSteps, Steps.evalWith_oracle, Steps.evalWith_message, Steps.evalWith_done,
    aheWorld, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, loopStateAt]
  congr 1
  funext i
  simp only [mkOneLoopRecv, realW, realZ, realT, realMNext, algState, runProtocolState_succ,
    loopStep_bobMaskedTheta, toRoundMasks, j.isLt, ↓reduceDIte, hbm, Fin.castSucc, Fin.succ,
    twoPartyEmb, Round.deliverOracle, Round.deliverMessage]
  rfl

/-- Output state of `plsOneLoopSteps` advances `loopStateAt ... j` to `loopStateAt ... (j + 1)`. -/
private theorem outputAt_plsOneLoopSteps {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) (j : Fin k)
    (i : Fin 2) :
    (plsOneLoopSteps M n η j).outputAt i (loopStateAt M n η θ₀ x rB rA j.val i)
        (mkOneLoopRecv M n (realW M n η θ₀ x rB rA j) (realZ M n x rB j)
          (realT M n x rB rA j) (realMNext M n η θ₀ x rB rA j) i) =
      loopStateAt M n η θ₀ x rB rA (j.val + 1) i := by
  have hbm := algState_bobLastMask M n η θ₀ x rB rA j.val (Nat.le_of_lt j.isLt)
  dsimp only [algState] at hbm
  fin_cases i
  · simp only [plsOneLoopSteps, Steps.outputAt, mkOneLoopRecv, loopStateAt, realW, realZ, realT,
      algState, runProtocolState_succ, loopStep_bobMaskedTheta, toRoundMasks, j.isLt, ↓reduceDIte,
      hbm, Fin.castSucc, twoPartyEmb, Round.deliverOracle, Round.deliverMessage]
    rfl
  · simp only [plsOneLoopSteps, Steps.outputAt, mkOneLoopRecv, loopStateAt, realMNext,
      algState, runProtocolState_succ, loopStep_aliceMaskedTheta, loopStep_aliceMaskSum,
      toRoundMasks, j.isLt, ↓reduceDIte, Fin.succ, Round.deliverMessage_apply]

/-- Combined deterministic evaluation and state-update theorem for `m` loop iterations. -/
private theorem evalWith_and_outputAt_plsLoopSteps {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (plsLoopSteps M n η m hm).evalWith (aheWorld M n) (loopStateAt M n η θ₀ x rB rA 0) =
        PMF.pure (mkLoopRecv M n (realW M n η θ₀ x rB rA) (realZ M n x rB)
          (realT M n x rB rA) (realMNext M n η θ₀ x rB rA) m hm) ∧
      ∀ i : Fin 2,
        (plsLoopSteps M n η m hm).outputAt i (loopStateAt M n η θ₀ x rB rA 0 i)
            (mkLoopRecv M n (realW M n η θ₀ x rB rA) (realZ M n x rB)
              (realT M n x rB rA) (realMNext M n η θ₀ x rB rA) m hm i) =
          loopStateAt M n η θ₀ x rB rA m i := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨rfl, fun _ ↦ rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨heval, hout⟩ := ih (Nat.le_of_succ_le hm)
    constructor
    · rw [plsLoopSteps, Steps.evalWith_append, heval, PMF.pure_bind]
      have hfn : (fun i ↦ (plsLoopSteps M n η m (Nat.le_of_succ_le hm)).outputAt i
          (loopStateAt M n η θ₀ x rB rA 0 i) _) = loopStateAt M n η θ₀ x rB rA m :=
        funext hout
      rw [hfn, evalWith_plsOneLoopSteps M n η θ₀ x rB rA ⟨m, hm⟩, PMF.pure_map]
      rfl
    · intro i
      rw [plsLoopSteps, mkLoopRecv, Steps.outputAt_append, hout i]
      exact outputAt_plsOneLoopSteps M n η θ₀ x rB rA ⟨m, hm⟩ i

/-- Full deterministic evaluation of `(plsProtocol ...).steps` on coins `(rB, rA)`. -/
private theorem evalWith_plsSteps [NeZero M] {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k) :
    let u₀ := ((x bob).1 + (x alice).1) *ᵥ θ₀ - ((x bob).2 + (x alice).2) + rA.rA0
    let m₀ := (θ₀ - η • u₀) + rB.bMasks 0
    let out := gdIter ((x bob).1 + (x alice).1) ((x bob).2 + (x alice).2) η θ₀ (k + 1)
    let recv := mkFullRecv M n u₀ m₀ (realW M n η θ₀ x rB rA) (realZ M n x rB)
      (realT M n x rB rA) (realMNext M n η θ₀ x rB rA) (rB.bMasks (Fin.last k)) out
    (plsProtocol M n η θ₀ k).steps.evalWith (aheWorld M n)
        (fun i ↦ (x i, twoPartyFun (P := PlsCoins M n k) rB rA i)) =
      PMF.pure recv ∧
    ∀ i : Fin 2,
      (plsProtocol M n η θ₀ k).steps.outputAt i
          (x i, twoPartyFun (P := PlsCoins M n k) rB rA i) (recv i) = out := by
  dsimp only
  have hbm : (algState M n η θ₀ x rB rA k).bobLastMask = rB.bMasks (Fin.last k) :=
    algState_bobLastMask M n η θ₀ x rB rA k le_rfl
  have hout_eq :
      (algState M n η θ₀ x rB rA k).aliceMaskedTheta - rB.bMasks (Fin.last k) =
        gdIter ((x bob).1 + (x alice).1) ((x bob).2 + (x alice).2) η θ₀ (k + 1) := by
    rw [← hbm]
    exact protocolOutput_eq_gdIter (x bob).1 (x alice).1 (x bob).2 (x alice).2 η θ₀ rA.rA0
      (rB.bMasks 0) (toRoundMasks rB rA) k
  obtain ⟨hLoopEval, hLoopOut⟩ := evalWith_and_outputAt_plsLoopSteps M n η θ₀ x rB rA k le_rfl
  let u₀ := ((x bob).1 + (x alice).1) *ᵥ θ₀ - ((x bob).2 + (x alice).2) + rA.rA0
  let m₀ := (θ₀ - η • u₀) + rB.bMasks 0
  have hInitOut : (fun i ↦ (plsInitSteps M n η θ₀ k).outputAt i
      (x i, twoPartyFun (P := PlsCoins M n k) rB rA i) (mkInitRecv M n u₀ m₀ i)) =
      loopStateAt M n η θ₀ x rB rA 0 :=
    funext (outputAt_plsInitSteps M n η θ₀ x rB rA)
  have hMidOut : (fun i ↦ ((plsInitSteps M n η θ₀ k).append (plsLoopSteps M n η k le_rfl)).outputAt
      i (x i, twoPartyFun (P := PlsCoins M n k) rB rA i)
      (Schedule.Received.append (mkInitRecv M n u₀ m₀ i)
        (mkLoopRecv M n (realW M n η θ₀ x rB rA) (realZ M n x rB)
          (realT M n x rB rA) (realMNext M n η θ₀ x rB rA) k le_rfl i))) =
      loopStateAt M n η θ₀ x rB rA k := by
    funext i
    rw [Steps.outputAt_append, outputAt_plsInitSteps, hLoopOut i]
  dsimp only [u₀, m₀] at hInitOut hMidOut
  constructor
  · simp only [plsProtocol, Steps.evalWith_append, evalWith_plsInitSteps, PMF.pure_bind, hInitOut,
      hLoopEval, PMF.pure_map, hMidOut]
    simp only [plsRevealSteps, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map,
      loopStateAt, Round.deliverMessage_apply, hout_eq]
    rfl
  · intro i
    simp only [plsProtocol, mkFullRecv, Steps.outputAt_append, outputAt_plsInitSteps, hLoopOut i]
    fin_cases i
    · simp [plsRevealSteps, Steps.outputAt, mkRevealRecv, loopStateAt]
    · simp [plsRevealSteps, Steps.outputAt, mkRevealRecv, loopStateAt, hout_eq]

/-- Helper expressing coin sampling of `plsProtocol` as a product uniform draw over
`BobCoins × AliceCoins`. -/
private theorem eval_sampleCoins_plsProtocol [NeZero M] (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (k : ℕ) :
    ProbComp.eval (OracleComp.pi (plsProtocol M n η θ₀ k).sampleCoins) =
      (PMF.uniformOfFintype (BobCoins M n k)).bind fun rB ↦
        (PMF.uniformOfFintype (AliceCoins M n k)).map fun rA ↦
          twoPartyFun (P := PlsCoins M n k) rB rA := by
  have h := eval_pi_twoPartyCoins (ProbComp.uniform (BobCoins M n k))
    (ProbComp.uniform (AliceCoins M n k))
  simpa only [plsProtocol, ProbComp.eval_uniform] using h

/-- **Completeness of `plsProtocol`** (`main.tex:178, 258-343`): on every input pair and every
supported execution, both Bob and Alice output `gdIter (A₁ + A₂) (b₁ + b₂) η θ₀ (k + 1)`. -/
theorem plsProtocol_complete [NeZero M] (η : ZMod M) (θ₀ : Fin n → ZMod M) (k : ℕ) :
    TwoPartyComplete (plsProtocol M n η θ₀ k) (aheWorld M n) (plsFunctionality M n η θ₀ k) := by
  intro x res hres
  rw [Protocol.evalWith_eq, eval_sampleCoins_plsProtocol, PMF.bind_bind] at hres
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
  obtain ⟨rB, _, _, ⟨rA, _, rfl⟩, recv, hrecv, rfl⟩ := hres
  obtain ⟨heval, hout⟩ := evalWith_plsSteps M n η θ₀ x rB rA
  rw [heval, PMF.mem_support_pure_iff] at hrecv
  subst hrecv
  funext i
  exact hout i

/-! #### Explicit Simulators and Perfect Semi-Honest Privacy (`main.tex:179-181, 336-348`) -/

/-- Alice's accumulated mask sum `S_m^A` after `m` loop iterations (`S_0^A = rA0`,
`S_{m+1}^A = S_m^A + rA1 m - rA2 m`), computed purely from Alice's coins `rA`. -/
def aliceMaskSumAt {M n k : ℕ} (rA : AliceCoins M n k) : (m : ℕ) → m ≤ k → (Fin n → ZMod M)
  | 0, _ => rA.rA0
  | m + 1, hm => aliceMaskSumAt rA m (Nat.le_of_succ_le hm) + rA.rA1 ⟨m, hm⟩ - rA.rA2 ⟨m, hm⟩

private theorem aliceMaskSumAt_congr {M n k m₁ m₂ : ℕ} (rA : AliceCoins M n k)
    (hm₁ : m₁ ≤ k) (hm₂ : m₂ ≤ k) (h : m₁ = m₂) :
    aliceMaskSumAt rA m₁ hm₁ = aliceMaskSumAt rA m₂ hm₂ := by
  subst h
  rfl

private theorem algState_aliceMaskSum {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) (rA : AliceCoins M n k)
    (m : ℕ) (hm : m ≤ k) :
    (algState M n η θ₀ x rB rA m).aliceMaskSum = aliceMaskSumAt rA m hm := by
  induction m with
  | zero => simp [algState, aliceMaskSumAt]
  | succ m ih =>
      have hlt : m < k := hm
      rw [aliceMaskSumAt, ← ih (Nat.le_of_succ_le hm)]
      simp [algState, toRoundMasks, hlt]

/-- Simulator for corrupted Bob (`I = {bob}`): draws Bob's coins `rB` and independent uniform
values `(u₀, w, t)` in place of Alice's masked messages, using Bob's output `out` for the final
reveal message. -/
noncomputable def plsBobSim [NeZero M] (k : ℕ)
    (xB : PlsIn M n bob) (outB : PlsOut M n bob) :
    ProbComp (PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) bob) := do
  let rB ← ProbComp.uniform (BobCoins M n k)
  let rA ← ProbComp.uniform (AliceCoins M n k)
  return ⟨xB, rB, mkFullRecv M n rA.rA0 0 rA.rA1 0 rA.rA2 0 0 outB bob⟩

/-- Simulator for corrupted Alice (`I = {alice}`): draws Alice's coins `rA` and independent uniform
masks `rB'`, placing `rB'.bMasks` on intermediate Bob messages, `rB'.subMasks` on sub-protocol
decryptions, `outA - η • S_{k+1}^A(rA) + rB'.bMasks (Fin.last k)` on the final round message, and
`rB'.bMasks (Fin.last k)` on the final reveal. -/
noncomputable def plsAliceSim [NeZero M] (η : ZMod M) (k : ℕ)
    (xA : PlsIn M n alice) (outA : PlsOut M n alice) :
    ProbComp (PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) alice) := do
  let rA ← ProbComp.uniform (AliceCoins M n k)
  let rB ← ProbComp.uniform (BobCoins M n k)
  let finalMsg := outA - η • aliceMaskSumAt rA k le_rfl + rB.bMasks (Fin.last k)
  let m₀ := if 0 < k then rB.bMasks 0 else finalMsg
  let mNext : Fin k → (Fin n → ZMod M) := fun j ↦
    if j.val + 1 < k then rB.bMasks j.succ else finalMsg
  return ⟨xA, rA, mkFullRecv M n 0 m₀ 0 rB.subMasks 0 mNext (rB.bMasks (Fin.last k)) 0 alice⟩

/-- Combined proper-coalition simulator family for `plsProtocol`. -/
noncomputable def plsSim [NeZero M] (η : ZMod M) (k : ℕ) :
    (I : Finset (Fin 2)) →
      CoalitionSimulator (plsSchedule M n k) (PlsIn M n) (PlsCoins M n k) (PlsOut M n) I :=
  fun I xI yI ↦
    if h0 : I = {bob} then
      (fun v ↦ h0.symm ▸ singletonView v) <$>
        plsBobSim M n k (xI ⟨bob, h0 ▸ Finset.mem_singleton_self bob⟩)
          (yI ⟨bob, h0 ▸ Finset.mem_singleton_self bob⟩)
    else if h1 : I = {alice} then
      (fun v ↦ h1.symm ▸ singletonView v) <$>
        plsAliceSim M n η k (xI ⟨alice, h1 ▸ Finset.mem_singleton_self alice⟩)
          (yI ⟨alice, h1 ▸ Finset.mem_singleton_self alice⟩)
    else
      pure fun j ↦
        ⟨xI j, twoPartyFun (P := PlsCoins M n k) ⟨0, 0⟩ ⟨0, 0, 0⟩ j.1,
          mkFullRecv M n 0 0 0 0 0 0 0 0 j.1⟩

/-- Bob's received transcript in `mkFullRecv` ignores Alice-only messages and oracle outputs. -/
private theorem mkFullRecv_bob_eq {k : ℕ} (u₀ m₀ : Fin n → ZMod M)
    (w z t mNext : Fin k → (Fin n → ZMod M)) (bFinal out : Fin n → ZMod M) :
    mkFullRecv M n u₀ m₀ w z t mNext bFinal out bob =
      mkFullRecv M n u₀ 0 w 0 t 0 0 out bob := by
  have hba : bob ≠ alice := by decide
  have hinit : mkInitRecv M n u₀ m₀ bob = mkInitRecv M n u₀ 0 bob := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact Round.received_message_eq_of_ne hba _ _
  have hloop : ∀ (m : ℕ) (hm : m ≤ k),
      mkLoopRecv M n w z t mNext m hm bob = mkLoopRecv M n w 0 t 0 m hm bob := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        simp only [mkLoopRecv, ih (Nat.le_of_succ_le hm)]
        congr 1
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
        · refine Round.received_oracle_ext fun s hs ↦ ?_
          fin_cases s
          · rfl
          · exact (hba hs.symm).elim
        · exact Round.received_message_eq_of_ne hba _ _
  have hrev : mkRevealRecv M n bFinal out bob = mkRevealRecv M n 0 out bob := by
    refine Prod.ext ?_ rfl
    exact Round.received_message_eq_of_ne hba _ _
  simp only [mkFullRecv, hinit, hloop k le_rfl, hrev]

/-- Alice's received transcript in `mkFullRecv` ignores Bob-only messages and oracle outputs. -/
private theorem mkFullRecv_alice_eq {k : ℕ} (u₀ m₀ : Fin n → ZMod M)
    (w z t mNext : Fin k → (Fin n → ZMod M)) (bFinal out : Fin n → ZMod M) :
    mkFullRecv M n u₀ m₀ w z t mNext bFinal out alice =
      mkFullRecv M n 0 m₀ 0 z 0 mNext bFinal 0 alice := by
  have hab : alice ≠ bob := by decide
  have hinit : mkInitRecv M n u₀ m₀ alice = mkInitRecv M n 0 m₀ alice := by
    refine Prod.ext ?_ rfl
    refine Round.received_oracle_ext fun s hs ↦ ?_
    fin_cases s
    · exact (hab hs.symm).elim
    · rfl
  have hloop : ∀ (m : ℕ) (hm : m ≤ k),
      mkLoopRecv M n w z t mNext m hm alice = mkLoopRecv M n 0 z 0 mNext m hm alice := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        simp only [mkLoopRecv, ih (Nat.le_of_succ_le hm)]
        congr 1
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
        · refine Round.received_oracle_ext fun s hs ↦ ?_
          fin_cases s
          · exact (hab hs.symm).elim
          · rfl
        · exact Round.received_message_eq_of_ne hab _ _
  have hrev : mkRevealRecv M n bFinal out alice = mkRevealRecv M n bFinal 0 alice := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact Round.received_message_eq_of_ne hab _ _
  simp only [mkFullRecv, hinit, hloop k le_rfl, hrev]

/-- Explicit additive-shift bijection on `AliceCoins` witnessing perfect privacy against Bob. -/
private def bobViewShiftEquiv {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rB : BobCoins M n k) :
    AliceCoins M n k ≃ AliceCoins M n k :=
  let A := (x bob).1 + (x alice).1
  let b := (x bob).2 + (x alice).2
  let s0 := A *ᵥ θ₀ - b
  let s1 : Fin k → (Fin n → ZMod M) := fun j ↦
    A *ᵥ (gdIter A b η θ₀ (j.val + 1) + rB.bMasks j.castSucc) - b
  let s2 : Fin k → (Fin n → ZMod M) := fun j ↦ realZ M n x rB j
  { toFun := fun rA ↦ ⟨s0 + rA.rA0, fun j ↦ s1 j + rA.rA1 j, fun j ↦ s2 j + rA.rA2 j⟩
    invFun := fun c ↦ ⟨c.rA0 - s0, fun j ↦ c.rA1 j - s1 j, fun j ↦ c.rA2 j - s2 j⟩
    left_inv := fun rA ↦ by ext <;> simp [add_sub_cancel_left]
    right_inv := fun c ↦ by ext <;> simp [add_sub_cancel] }

/-- Explicit triangular shift bijection on `BobCoins` witnessing perfect privacy against Alice. -/
private def aliceViewShiftEquiv {k : ℕ} (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (x : (i : Fin 2) → PlsIn M n i) (rA : AliceCoins M n k) :
    BobCoins M n k ≃ BobCoins M n k :=
  let A := (x bob).1 + (x alice).1
  let b := (x bob).2 + (x alice).2
  let shiftMask : Fin (k + 1) → (Fin n → ZMod M) := fun i ↦
    if h : i.val < k then
      gdIter A b η θ₀ (i.val + 1) - η • aliceMaskSumAt rA i.val (Nat.le_of_lt h)
    else 0
  { toFun := fun rB ↦
      ⟨fun i ↦ shiftMask i + rB.bMasks i,
        fun j ↦ (x alice).1 *ᵥ rB.bMasks j.castSucc + rB.subMasks j⟩
    invFun := fun c ↦
      ⟨fun i ↦ c.bMasks i - shiftMask i,
        fun j ↦ c.subMasks j - (x alice).1 *ᵥ (c.bMasks j.castSucc - shiftMask j.castSucc)⟩
    left_inv := fun rB ↦ by
      ext i coord <;> simp
    right_inv := fun c ↦ by
      ext i coord <;> simp }

/-- Corrupted-Bob marginal view equality for arbitrary iteration count `k + 1`. -/
private theorem eval_plsBobSim [NeZero M] (η : ZMod M) (θ₀ : Fin n → ZMod M) (k : ℕ)
    (x : (i : Fin 2) → PlsIn M n i) :
    ProbComp.eval (plsBobSim M n k (x bob) (plsFunctionality M n η θ₀ k x bob)) =
      ((plsProtocol M n η θ₀ k).evalWith (aheWorld M n) x).map (fun res ↦ res.1 bob) := by
  rw [Protocol.evalWith_eq, eval_sampleCoins_plsProtocol, PMF.bind_bind, PMF.map_bind]
  simp only [plsBobSim, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  congr 1
  funext rB
  rw [PMF.map_bind, PMF.bind_map]
  have hreal_rA : ∀ rA : AliceCoins M n k,
      (((plsProtocol M n η θ₀ k).steps.evalWith (aheWorld M n)
          (fun i ↦ (x i, twoPartyFun (P := PlsCoins M n k) rB rA i))).map
            (fun recv ↦ (⟨x bob, rB, recv bob⟩ :
              PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) bob))) =
        PMF.pure
          ⟨x bob, rB,
            mkFullRecv M n
              (bobViewShiftEquiv M n η θ₀ x rB rA).rA0 0
              (bobViewShiftEquiv M n η θ₀ x rB rA).rA1 0
              (bobViewShiftEquiv M n η θ₀ x rB rA).rA2 0 0
              (plsFunctionality M n η θ₀ k x bob) bob⟩ := by
    intro rA
    obtain ⟨heval, _⟩ := evalWith_plsSteps M n η θ₀ x rB rA
    rw [heval, PMF.pure_map]
    congr 1
    refine PartyView.ext rfl rfl ?_
    rw [mkFullRecv_bob_eq]
    have hw : realW M n η θ₀ x rB rA = (bobViewShiftEquiv M n η θ₀ x rB rA).rA1 := by
      funext j
      have hinv := runProtocolState_invariant (x bob).1 (x alice).1 (x bob).2 (x alice).2 η θ₀
        rA.rA0 (rB.bMasks 0) (toRoundMasks rB rA) j.val
      have hbm : (algState M n η θ₀ x rB rA j.val).bobLastMask = rB.bMasks j.castSucc :=
        algState_bobLastMask M n η θ₀ x rB rA j.val (Nat.le_of_lt j.isLt)
      dsimp only [algState] at hbm
      simp only [realW, bobViewShiftEquiv, Equiv.coe_fn_mk, algState]
      rw [hinv.2, hbm]
    rw [hw]
    rfl
  simp_rw [PMF.map_comp, Function.comp_def]
  have hrew : (PMF.uniformOfFintype (AliceCoins M n k)).bind
      (fun rA ↦ ((plsProtocol M n η θ₀ k).steps.evalWith (aheWorld M n)
        (fun i ↦ (x i, twoPartyFun (P := PlsCoins M n k) rB rA i))).map
          (fun recv ↦ (⟨x bob, rB, recv bob⟩ :
            PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) bob))) =
      (PMF.uniformOfFintype (AliceCoins M n k)).bind fun rA ↦
        PMF.pure ⟨x bob, rB,
          mkFullRecv M n
            (bobViewShiftEquiv M n η θ₀ x rB rA).rA0 0
            (bobViewShiftEquiv M n η θ₀ x rB rA).rA1 0
            (bobViewShiftEquiv M n η θ₀ x rB rA).rA2 0 0
            (plsFunctionality M n η θ₀ k x bob) bob⟩ := by
    congr 1
    funext rA
    exact hreal_rA rA
  rw [hrew]
  symm
  relabel_uniform (bobViewShiftEquiv M n η θ₀ x rB) with c

/-- Corrupted-Alice marginal view equality for arbitrary iteration count `k + 1`. -/
private theorem eval_plsAliceSim [NeZero M] (η : ZMod M) (θ₀ : Fin n → ZMod M) (k : ℕ)
    (x : (i : Fin 2) → PlsIn M n i) :
    ProbComp.eval (plsAliceSim M n η k (x alice) (plsFunctionality M n η θ₀ k x alice)) =
      ((plsProtocol M n η θ₀ k).evalWith (aheWorld M n) x).map (fun res ↦ res.1 alice) := by
  rw [Protocol.evalWith_eq, eval_sampleCoins_plsProtocol, PMF.bind_bind, PMF.map_bind]
  simp only [plsAliceSim, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have hcomm :
      ((PMF.uniformOfFintype (BobCoins M n k)).bind fun rB ↦
        PMF.map (fun res ↦ res.1 alice)
          (((PMF.uniformOfFintype (AliceCoins M n k)).map
              (fun rA ↦ twoPartyFun (P := PlsCoins M n k) rB rA)).bind fun r ↦
            PMF.map (fun recv ↦
              let views : (i : Fin 2) →
                PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) i :=
                fun i ↦ ⟨x i, r i, recv i⟩
              (views, fun i ↦ (plsProtocol M n η θ₀ k).outputOfView i (views i)))
              ((plsProtocol M n η θ₀ k).steps.evalWith (aheWorld M n) (fun i ↦ (x i, r i))))) =
      (PMF.uniformOfFintype (AliceCoins M n k)).bind fun rA ↦
        (PMF.uniformOfFintype (BobCoins M n k)).bind fun rB ↦
          (((plsProtocol M n η θ₀ k).steps.evalWith (aheWorld M n)
            (fun i ↦ (x i, twoPartyFun (P := PlsCoins M n k) rB rA i))).map
              fun recv ↦ (⟨x alice, rA, recv alice⟩ :
                PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) alice)) := by
    simp_rw [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_comm]
  rw [hcomm]
  congr 1
  funext rA
  have hreal_rB : ∀ rB : BobCoins M n k,
      (((plsProtocol M n η θ₀ k).steps.evalWith (aheWorld M n)
          (fun i ↦ (x i, twoPartyFun (P := PlsCoins M n k) rB rA i))).map
            fun recv ↦ (⟨x alice, rA, recv alice⟩ :
              PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) alice)) =
        PMF.pure
          (let c := aliceViewShiftEquiv M n η θ₀ x rA rB
           let finalMsg := plsFunctionality M n η θ₀ k x alice -
             η • aliceMaskSumAt rA k le_rfl + c.bMasks (Fin.last k)
           let m₀ := if 0 < k then c.bMasks 0 else finalMsg
           let mNext : Fin k → (Fin n → ZMod M) := fun j ↦
             if j.val + 1 < k then c.bMasks j.succ else finalMsg
           ⟨x alice, rA, mkFullRecv M n 0 m₀ 0 c.subMasks 0 mNext (c.bMasks (Fin.last k)) 0 alice⟩)
        := by
    intro rB
    obtain ⟨heval, _⟩ := evalWith_plsSteps M n η θ₀ x rB rA
    rw [heval, PMF.pure_map]
    congr 1
    refine PartyView.ext rfl rfl ?_
    rw [mkFullRecv_alice_eq]
    dsimp only
    have hlast : (aliceViewShiftEquiv M n η θ₀ x rA rB).bMasks (Fin.last k) =
        rB.bMasks (Fin.last k) := by
      simp [aliceViewShiftEquiv]
    have hm₀ :
        (θ₀ - η • (((x bob).1 + (x alice).1) *ᵥ θ₀ - ((x bob).2 + (x alice).2) + rA.rA0)) +
            rB.bMasks 0 =
          if 0 < k then (aliceViewShiftEquiv M n η θ₀ x rA rB).bMasks 0
          else plsFunctionality M n η θ₀ k x alice -
            η • aliceMaskSumAt rA k le_rfl +
            (aliceViewShiftEquiv M n η θ₀ x rA rB).bMasks (Fin.last k) := by
      have h0inv := roundZeroStep_invariant (x bob).1 (x alice).1 (x bob).2 (x alice).2 η θ₀
        rA.rA0 (rB.bMasks 0)
      dsimp only at h0inv
      rw [roundZeroStep_bobMaskedTheta] at h0inv
      by_cases hk : 0 < k
      · simp only [hk, ↓reduceIte, ↓reduceDIte, aliceViewShiftEquiv, Equiv.coe_fn_mk,
          Fin.val_zero, aliceMaskSumAt]
        rw [h0inv.1]
      · have hk0 : k = 0 := by omega
        subst hk0
        simp only [lt_irrefl, ↓reduceIte, hlast, plsFunctionality, aliceMaskSumAt]
        rw [h0inv.1]
        rfl
    have hmNext : realMNext M n η θ₀ x rB rA = fun j : Fin k ↦
        if j.val + 1 < k then (aliceViewShiftEquiv M n η θ₀ x rA rB).bMasks j.succ
        else plsFunctionality M n η θ₀ k x alice -
          η • aliceMaskSumAt rA k le_rfl +
          (aliceViewShiftEquiv M n η θ₀ x rA rB).bMasks (Fin.last k) := by
      funext j
      have hinv := runProtocolState_invariant (x bob).1 (x alice).1 (x bob).2 (x alice).2 η θ₀
        rA.rA0 (rB.bMasks 0) (toRoundMasks rB rA) (j.val + 1)
      have hms := algState_aliceMaskSum M n η θ₀ x rB rA (j.val + 1) j.isLt
      by_cases hlt : j.val + 1 < k
      · simp only [realMNext, hlt, ↓reduceIte, ↓reduceDIte, aliceViewShiftEquiv, Equiv.coe_fn_mk,
          Fin.val_succ, algState] at hms ⊢
        rw [hinv.1, hms]
      · have heqk : j.val + 1 = k := by omega
        have hsucc : j.succ = Fin.last k := Fin.ext heqk
        simp only [realMNext, hlt, ↓reduceIte, hlast, hsucc, plsFunctionality, algState] at hms ⊢
        rw [hinv.1, hms]
        have hiter :
            gdIter ((x bob).1 + (x alice).1) ((x bob).2 + (x alice).2) η θ₀ (j.val + 1 + 1) =
              gdIter ((x bob).1 + (x alice).1) ((x bob).2 + (x alice).2) η θ₀ (k + 1) := by
          rw [heqk]
        have hsum :
            aliceMaskSumAt rA (j.val + 1) j.isLt = aliceMaskSumAt rA k le_rfl :=
          aliceMaskSumAt_congr rA j.isLt le_rfl heqk
        rw [hiter, hsum]
    rw [hm₀, hmNext, hlast]
    rfl
  have hrew :
      (PMF.uniformOfFintype (BobCoins M n k)).bind (fun rB ↦
        (((plsProtocol M n η θ₀ k).steps.evalWith (aheWorld M n)
          (fun i ↦ (x i, twoPartyFun (P := PlsCoins M n k) rB rA i))).map
            fun recv ↦ (⟨x alice, rA, recv alice⟩ :
              PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) alice))) =
      (PMF.uniformOfFintype (BobCoins M n k)).bind fun rB ↦
        PMF.pure
          (let c := aliceViewShiftEquiv M n η θ₀ x rA rB
           let finalMsg := plsFunctionality M n η θ₀ k x alice -
             η • aliceMaskSumAt rA k le_rfl + c.bMasks (Fin.last k)
           let m₀ := if 0 < k then c.bMasks 0 else finalMsg
           let mNext : Fin k → (Fin n → ZMod M) := fun j ↦
             if j.val + 1 < k then c.bMasks j.succ else finalMsg
           ⟨x alice, rA, mkFullRecv M n 0 m₀ 0 c.subMasks 0 mNext (c.bMasks (Fin.last k)) 0 alice⟩)
        := by
    congr 1
    funext rB
    exact hreal_rB rB
  rw [hrew]
  symm
  relabel_uniform (aliceViewShiftEquiv M n η θ₀ x rA) with c

/-- **Perfect semi-honest privacy of `plsProtocol` in the `F_AHE`-hybrid model**
(`main.tex:174-182, 258-348`): for arbitrary iteration count `k + 1`, `plsProtocol M n η θ₀ k`
achieves `PerfectSemiHonestPrivateProper` with explicit simulators `plsSim`. -/
theorem plsProtocol_perfectSemiHonestPrivateProper [NeZero M] (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (k : ℕ) :
    PerfectSemiHonestPrivateProper (plsProtocol M n η θ₀ k) (aheWorld M n)
      (Functionality.ofDeterministic (plsFunctionality M n η θ₀ k)) (plsSim M n η k) := by
  refine (perfectSemiHonestPrivateLe_of_deterministic 1 (plsProtocol M n η θ₀ k) (aheWorld M n)
    (plsFunctionality M n η θ₀ k) (plsSim M n η k) ?_
    (plsProtocol_complete M n η θ₀ k)).proper_of_succ_eq rfl
  intro I hI x
  rcases finset_fin2_card_le_one I hI with rfl | rfl | rfl
  · have h0 : (∅ : Finset (Fin 2)) ≠ {bob} := by decide
    have h1 : (∅ : Finset (Fin 2)) ≠ {alice} := by decide
    simp only [plsSim, h0, h1, ↓reduceDIte, ProbComp.eval_pure]
    have hconst : (fun res : ((i : Fin 2) →
        PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) i) ×
        ((i : Fin 2) → PlsOut M n i) ↦ (∅ : Finset (Fin 2)).restrict res.1) =
        Function.const _ (fun j : (∅ : Finset (Fin 2)) ↦ (Finset.notMem_empty j.1 j.2).elim) := by
      funext _ ⟨j, hj⟩
      exact (Finset.notMem_empty j hj).elim
    rw [hconst, PMF.map_const]
    congr 1
    funext ⟨j, hj⟩
    exact (Finset.notMem_empty j hj).elim
  · simp only [plsSim, ↓reduceDIte, ProbComp.eval_map]
    dsimp only [Finset.restrict]
    rw [eval_plsBobSim, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun res _ ↦ ?_
    exact (restrict_singleton bob res.1).symm
  · have hne : ({alice} : Finset (Fin 2)) ≠ {bob} := by decide
    simp only [plsSim, hne, ↓reduceDIte, ProbComp.eval_map]
    dsimp only [Finset.restrict]
    rw [eval_plsAliceSim, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun res _ ↦ ?_
    exact (restrict_singleton alice res.1).symm

/-- **Full Definition 1 security of `plsProtocol` in the `F_AHE`-hybrid model**
(`main.tex:174-182, 258-348`). -/
theorem plsProtocol_secure [NeZero M] (η : ZMod M) (θ₀ : Fin n → ZMod M) (k : ℕ) :
    TwoPartyPerfectSemiHonestSecure (plsProtocol M n η θ₀ k) (aheWorld M n)
      (plsFunctionality M n η θ₀ k) (plsSim M n η k) :=
  ⟨plsProtocol_complete M n η θ₀ k, plsProtocol_perfectSemiHonestPrivateProper M n η θ₀ k⟩

/-- Zero semi-honest distinguishing advantage against every distinguisher for both corrupted Bob
and corrupted Alice, for arbitrary iteration count `k + 1`. -/
theorem plsProtocol_semiHonestAdvantage_eq_zero [NeZero M] (η : ZMod M) (θ₀ : Fin n → ZMod M)
    (k : ℕ) {I : Finset (Fin 2)} (hI : I ≠ Finset.univ) (x : (i : Fin 2) → PlsIn M n i)
    (D : ((i : I) → PartyView (PlsIn M n) (PlsCoins M n k) (plsSchedule M n k) i) ×
      ((i : Fin 2) → PlsOut M n i) → ProbComp Bool) :
    semiHonestAdvantage (plsProtocol M n η θ₀ k) (aheWorld M n)
      (Functionality.ofDeterministic (plsFunctionality M n η θ₀ k)) I (plsSim M n η k I) x D =
      0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
    (plsProtocol_perfectSemiHonestPrivateProper M n η θ₀ k I hI x) D

/-- Safe exposure check (`main.tex:185-193, 276, 296`): every plaintext vector message masked by a
fresh uniform vector pad over `Fin n → ZMod M` satisfies `SingleMsgMasked`. -/
theorem plsProtocol_vecMask_safeExposure [NeZero M] {X : Type}
    (payload : X → (Fin n → ZMod M)) :
    SingleMsgMasked (fun x : X ↦ (fun r ↦ payload x + r) <$> ProbComp.uniform (Fin n → ZMod M)) :=
  ⟨Fin n → ZMod M, inferInstance, inferInstance, inferInstance, payload,
    Equiv.refl (Fin n → ZMod M), fun x ↦ by
      simp [ProbComp.eval_map, ProbComp.eval_uniform]⟩

end HybridProtocol

end Papers.arxiv_1901_09281
