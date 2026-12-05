module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, Yi-Hsiu Chen, Thibaut Horel,
   Salil Vadhan, "Unifying computational entropies via Kullback-Leibler divergence",
   arXiv:1902.11202, https://arxiv.org/abs/1902.11202, DOI:
   https://doi.org/10.1007/978-3-030-26951-7_28. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.PMF
import Cslib.Computability.Circuit.Boolean.Synthesis
import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Word
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform

/-!
# Computational Model: Randomized Circuits, Block Generators, and Rejection-Sampling Circuits

This module defines the concrete finite-time computational model (non-uniform randomized Boolean
circuits over the De Morgan basis `Cslib.Circuits.Boolean`) together with block generators,
online $m$-block generators, and the explicit De Morgan circuit realizing Algorithm 1
(`algo:bounded`, rejection-sampling simulator $\mathsf{Sim}^{\widetilde{\mathsf{G}}, T}$) from
*Unifying computational entropies via Kullback--Leibler divergence* (`arXiv:1902.11202`,
Sections 2 and 4.1).

## Main definitions

* `Papers.arxiv_1902_11202.RandCircuit`: a randomized Boolean circuit with explicit gate count
  and random-bit width (`RandCircuit.cost`, `RandCircuit.evalPMF`).
* `Papers.arxiv_1902_11202.RandOptCircuit`: a randomized circuit with an explicit validity bit
  decoding into `Option (BitString outLen)` (modeling simulator failure $\bot$).
* `Papers.arxiv_1902_11202.TwoBlockGen`: a two-block generator
  $\widetilde{\mathsf{G}} = (\widetilde{\mathsf{G}}_1, \widetilde{\mathsf{G}}_{\mathsf{w}})$
  where $\widetilde{\mathsf{G}}_1$ takes uniform randomness $\widetilde{R}$ and
  $\widetilde{\mathsf{G}}_{\mathsf{w}}$ may use additional private randomness.
* `Papers.arxiv_1902_11202.BlockTuple`, `Papers.arxiv_1902_11202.PrefixTuple`,
  `Papers.arxiv_1902_11202.flattenPrefixEquiv`: finite multi-block bit-string tuples and their
  bit-level prefix flattening equivalences.
* `Papers.arxiv_1902_11202.OnlineBlockGen`: an online $m$-block generator whose $i$-th block
  circuit reads only the prefix randomness $r_{\le i}$.
* `Papers.arxiv_1902_11202.decodeBlockRej`: deterministic $T$-trial rejection-sampling decoder
  for one block of Algorithm 1 (`algo:bounded`).

## Main results

* `Papers.arxiv_1902_11202.RandCircuit.cost_compOpt_le`: linear-overhead sequential composition
  $\mathsf{A}^{\widetilde{\mathsf{G}}_{\mathsf{w}}, \mathsf{S}}$ with exact constant $1$.
* `Papers.arxiv_1902_11202.OnlineBlockGen.toTwoBlockGen`,
  `Papers.arxiv_1902_11202.OnlineBlockGen.cost_toTwoBlockGen_le`: flattening an online
  $(m + 1)$-block generator to a two-block generator without increasing cost.
* `Papers.arxiv_1902_11202.exists_blockRejCircuit`: explicit De Morgan Boolean circuit for
  one block of Algorithm 1 (`algo:bounded`) with gate count linear in $T$.
* `Papers.arxiv_1902_11202.OnlineBlockGen.exists_rejSimCircuit`: explicit randomized Boolean
  circuit realizing the full $m$-block rejection-sampling simulator $\mathsf{S}^{\widetilde{G}, T}$
  with total cost at most $10 \cdot T \cdot \mathrm{cost}(\widetilde{\mathsf{G}})$ for $T \ge 1$.
-/

public section

namespace Papers.arxiv_1902_11202

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Randomized Boolean circuits -/

/-- A randomized Boolean circuit taking `inLen` input bits and `randLen` uniform random bits and
outputting `outLen` bits over the De Morgan basis `Cslib.Circuits.Boolean`. -/
structure RandCircuit (inLen outLen : ℕ) where
  /-- Number of uniform random bits consumed. -/
  randLen : ℕ
  /-- Underlying De Morgan Boolean circuit on `inLen + randLen` input wires. -/
  circuit : Circuit Boolean.signature (inLen + randLen) outLen

namespace RandCircuit

/-- Concrete circuit cost counting gates, random bits, and output wires (always $\ge 1$). -/
@[expose] def cost {inLen outLen : ℕ} (A : RandCircuit inLen outLen) : ℕ :=
  A.circuit.size + A.randLen + outLen + 1

theorem cost_pos {inLen outLen : ℕ} (A : RandCircuit inLen outLen) : 1 ≤ A.cost := by
  simp [cost]

theorem cost_eq {inLen outLen : ℕ} (A : RandCircuit inLen outLen) :
    A.cost = A.circuit.size + A.randLen + outLen + 1 := rfl

/-- Output distribution of a randomized circuit on input `x` under uniform random coins. -/
@[expose] noncomputable def evalPMF {inLen outLen : ℕ} (A : RandCircuit inLen outLen)
    (x : BitString inLen) : PMF (BitString outLen) :=
  (PMF.uniformOfFintype (BitString A.randLen)).map fun u =>
    A.circuit.eval Boolean.interpretation (Fin.append x u)

theorem evalPMF_eq {inLen outLen : ℕ} (A : RandCircuit inLen outLen) (x : BitString inLen) :
    A.evalPMF x = (PMF.uniformOfFintype (BitString A.randLen)).map fun u =>
      A.circuit.eval Boolean.interpretation (Fin.append x u) := rfl

/-- Wrap a deterministic circuit as a randomized circuit with zero random bits. -/
@[expose] def ofCircuit {inLen outLen : ℕ} (c : Circuit Boolean.signature inLen outLen) :
    RandCircuit inLen outLen where
  randLen := 0
  circuit := c.mapInputs (Fin.castAdd 0)

theorem cost_ofCircuit {inLen outLen : ℕ} (c : Circuit Boolean.signature inLen outLen) :
    (ofCircuit c).cost = c.size + outLen + 1 := by
  simp [ofCircuit, cost]

private theorem uniformOfFintype_bitString_zero :
    PMF.uniformOfFintype (BitString 0) = PMF.pure Fin.elim0 := by
  ext u
  have hu : u = Fin.elim0 := funext fun i => i.elim0
  subst hu; simp [PMF.uniformOfFintype_apply, PMF.pure_apply]

theorem evalPMF_ofCircuit {inLen outLen : ℕ} (c : Circuit Boolean.signature inLen outLen)
    (x : BitString inLen) :
    (ofCircuit c).evalPMF x = PMF.pure (c.eval Boolean.interpretation x) := by
  unfold evalPMF ofCircuit
  rw [uniformOfFintype_bitString_zero, PMF.pure_map]
  congr 1; rw [Circuit.eval_mapInputs]
  exact congrArg (c.eval Boolean.interpretation) (funext (Fin.append_left x Fin.elim0))

/-- Zero-gate identity randomized circuit. -/
@[expose] def id (n : ℕ) : RandCircuit n n :=
  ofCircuit (Circuit.id Boolean.signature n)

theorem cost_id (n : ℕ) : (RandCircuit.id n).cost = n + 1 := by
  change (Circuit.wiring Boolean.signature _root_.id).size + 0 + n + 1 = n + 1
  simp

theorem evalPMF_id (n : ℕ) (x : BitString n) : (RandCircuit.id n).evalPMF x = PMF.pure x := by
  rw [RandCircuit.id, evalPMF_ofCircuit]
  congr 1

/-- Sequential composition of randomized circuits `(B.comp A)(x) = B(A(x))` using independent
random tapes. -/
@[expose] def comp {a b c : ℕ} (B : RandCircuit b c) (A : RandCircuit a b) : RandCircuit a c where
  randLen := A.randLen + B.randLen
  circuit :=
    let feedA : Fin (a + A.randLen) → Fin (a + (A.randLen + B.randLen)) :=
      Fin.addCases (fun i => Fin.castAdd (A.randLen + B.randLen) i)
        (fun j => Fin.natAdd a (Fin.castAdd B.randLen j))
    let feedB : Fin B.randLen → Fin (a + (A.randLen + B.randLen)) :=
      fun k => Fin.natAdd a (Fin.natAdd A.randLen k)
    let cA : Circuit Boolean.signature (a + (A.randLen + B.randLen)) b :=
      A.circuit.mapInputs feedA
    let cCoinsB : Circuit Boolean.signature (a + (A.randLen + B.randLen)) B.randLen :=
      Circuit.wiring Boolean.signature feedB
    B.circuit.comp (cA.append cCoinsB)

theorem cost_comp_le {a b c : ℕ} (B : RandCircuit b c) (A : RandCircuit a b) :
    (B.comp A).cost ≤ A.cost + B.cost := by
  simp only [comp, cost, Circuit.size_comp, Circuit.size_append, Circuit.mapInputs_size,
    Circuit.size_wiring, add_zero]
  omega

theorem evalPMF_comp {a b c : ℕ} (B : RandCircuit b c) (A : RandCircuit a b) (x : BitString a) :
    (B.comp A).evalPMF x = (A.evalPMF x).bind B.evalPMF := by
  unfold evalPMF comp
  let e : BitString A.randLen × BitString B.randLen ≃ BitString (A.randLen + B.randLen) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun u => (u ∘ Fin.castAdd B.randLen, u ∘ Fin.natAdd A.randLen)
      left_inv := fun ⟨u₁, u₂⟩ => by ext i <;> simp
      right_inv := fun u => by
        funext i
        induction i using Fin.addCases with
        | left j => simp
        | right k => simp }
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u₁ _ => ?_
  rw [PMF.map_comp]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString B.randLen))) ?_
  funext u₂
  simp only [Function.comp_apply, e, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_mapInputs]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    congr 1
    funext k
    induction k using Fin.addCases with
    | left k₁ => simp
    | right k₂ => simp
  | right k =>
    simp [Circuit.eval_wiring]

end RandCircuit

/-! ### Failure-capable circuits (`Option` output) -/

/-- A randomized circuit whose output carries a leading validity bit (`true` = `some`,
`false` = `none` / $\bot$). -/
abbrev RandOptCircuit (inLen outLen : ℕ) := RandCircuit inLen (1 + outLen)

/-- Decode a `(1 + outLen)`-bit string into `Option (BitString outLen)` using wire `0` as the
validity bit. -/
@[expose] def decodeOpt {outLen : ℕ} (v : BitString (1 + outLen)) : Option (BitString outLen) :=
  if v 0 then some (fun i => v (Fin.natAdd 1 i)) else none

/-- Encode an `Option (BitString outLen)` into a `(1 + outLen)`-bit string (mapping `none` to
all-`false`). -/
@[expose] def encodeOpt {outLen : ℕ} : Option (BitString outLen) → BitString (1 + outLen)
  | some r => Fin.append (fun _ => true) r
  | none => fun _ => false

theorem decodeOpt_encodeOpt {outLen : ℕ} (o : Option (BitString outLen)) :
    decodeOpt (encodeOpt o) = o := by
  cases o with
  | none => simp [decodeOpt, encodeOpt]
  | some r =>
    simp only [decodeOpt, encodeOpt]
    have h0 : Fin.append (fun _ : Fin 1 => true) r 0 = true := by
      change Fin.append (fun _ : Fin 1 => true) r (Fin.castAdd outLen 0) = true
      rw [Fin.append_left]
    simp only [h0, ↓reduceIte]
    congr 1
    funext i
    exact Fin.append_right _ _ i

theorem decodeOpt_append_true {outLen : ℕ} (v : BitString 1) (hv : v 0 = true)
    (b : BitString outLen) : decodeOpt (Fin.append v b) = some b := by
  have h0 : Fin.append v b 0 = true := by
    change Fin.append v b (Fin.castAdd outLen 0) = true; rw [Fin.append_left, hv]
  simp only [decodeOpt, h0, ↓reduceIte]
  exact congrArg some (funext (Fin.append_right v b))

/-- Optional output distribution of a failure-capable randomized circuit. -/
@[expose] noncomputable def RandOptCircuit.evalOptPMF {inLen outLen : ℕ}
    (S : RandOptCircuit inLen outLen) (x : BitString inLen) : PMF (Option (BitString outLen)) :=
  (S.evalPMF x).map decodeOpt

theorem RandOptCircuit.evalOptPMF_eq {inLen outLen : ℕ}
    (S : RandOptCircuit inLen outLen) (x : BitString inLen) :
    S.evalOptPMF x = (S.evalPMF x).map decodeOpt := by
  rfl

/-- Drop the validity bit of `S` and feed its payload into `G` (implementing the oracle
reduction $\mathsf{A}^{\widetilde{\mathsf{G}}_{\mathsf{w}}, \mathsf{S}}(y) =
\widetilde{\mathsf{G}}_{\mathsf{w}}(\mathsf{S}(y))$). -/
@[expose] def RandCircuit.compOpt {a b c : ℕ} (G : RandCircuit b c) (S : RandOptCircuit a b) :
    RandCircuit a c :=
  G.comp ((RandCircuit.ofCircuit (Circuit.wiring Boolean.signature (Fin.natAdd 1))).comp S)

theorem RandCircuit.cost_compOpt_le {a b c : ℕ} (G : RandCircuit b c) (S : RandOptCircuit a b) :
    (G.compOpt S).cost ≤ S.cost + G.cost := by
  simp only [compOpt, comp, ofCircuit, cost, Circuit.size_comp, Circuit.size_append,
    Circuit.mapInputs_size, Circuit.size_wiring, add_zero]
  omega

theorem RandCircuit.evalPMF_compOpt {a b c : ℕ} (G : RandCircuit b c) (S : RandOptCircuit a b)
    (y : BitString a) :
    (G.compOpt S).evalPMF y =
      (S.evalPMF y).bind fun v => G.evalPMF (fun i => v (Fin.natAdd 1 i)) := by
  unfold compOpt
  rw [evalPMF_comp, evalPMF_comp, PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
  rw [evalPMF_ofCircuit, PMF.pure_bind]
  rfl

/-- Mass lower bound for `G.compOpt S`: for any `y` and `w`, the probability that
`(G.compOpt S)(y)` outputs `w` is at least `∑ r, Pr[S(y) = some r] * Pr[G(r) = w]`. -/
theorem RandCircuit.evalPMF_compOpt_ge_some {a b c : ℕ} (G : RandCircuit b c)
    (S : RandOptCircuit a b) (y : BitString a) (w : BitString c) :
    (∑ r : BitString b, S.evalOptPMF y (some r) * G.evalPMF r w) ≤
      (G.compOpt S).evalPMF y w := by
  classical
  rw [evalPMF_compOpt, PMF.bind_apply, tsum_fintype]
  have hterm (r : BitString b) :
      S.evalOptPMF y (some r) * G.evalPMF r w =
        S.evalPMF y (Fin.append (fun _ : Fin 1 => true) r) * G.evalPMF r w := by
    congr 1
    rw [RandOptCircuit.evalOptPMF, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single (Fin.append (fun _ : Fin 1 => true) r)]
    · have hdec : decodeOpt (Fin.append (fun _ : Fin 1 => true) r) = some r :=
        decodeOpt_encodeOpt (some r)
      simp [hdec]
    · intro v _ hv
      refine ite_eq_right fun heq => hv ?_
      have h0 : v 0 = true := by
        by_cases h : v 0 = true
        · exact h
        · simp [decodeOpt, h] at heq
      have htail : (fun i => v (Fin.natAdd 1 i)) = r := by
        unfold decodeOpt at heq
        simp only [h0, ↓reduceIte] at heq
        exact (Option.some.inj heq).symm
      funext i
      induction i using Fin.addCases with
      | left j =>
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        change v 0 = Fin.append (fun _ : Fin 1 => true) r (Fin.castAdd b 0)
        rw [Fin.append_left, h0]
      | right k =>
        simpa [Fin.append_right] using congrFun htail k
    · simp
  simp_rw [hterm]
  let f : BitString b ↪ BitString (1 + b) :=
    ⟨fun r => Fin.append (fun _ : Fin 1 => true) r, fun r₁ r₂ h => by
      funext i
      have := congrFun h (Fin.natAdd 1 i)
      simpa using this⟩
  calc ∑ r : BitString b, S.evalPMF y (f r) * G.evalPMF r w
      = ∑ v ∈ Finset.univ.map f, S.evalPMF y v * G.evalPMF (fun i => v (Fin.natAdd 1 i)) w := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 2
          exact congrArg G.evalPMF
            (funext fun i => (Fin.append_right (fun _ : Fin 1 => true) r i).symm)
    _ ≤ ∑ v : BitString (1 + b), S.evalPMF y v * G.evalPMF (fun i => v (Fin.natAdd 1 i)) w :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity

/-! ### Two-block generators -/

/-- A two-block generator $\widetilde{\mathsf{G}} = (\widetilde{\mathsf{G}}_1,
\widetilde{\mathsf{G}}_{\mathsf{w}})$ where $\widetilde{\mathsf{G}}_1$ takes uniform randomness
$\widetilde{R} \in \{0, 1\}^{s_1}$ and $\widetilde{\mathsf{G}}_{\mathsf{w}}$ may draw additional
fresh private randomness to output a witness. -/
structure TwoBlockGen (yLen wLen : ℕ) where
  /-- Length of the uniform randomness $\widetilde{R}$ for $\widetilde{\mathsf{G}}_1$. -/
  randLen : ℕ
  /-- Deterministic circuit $\widetilde{\mathsf{G}}_1 : \{0, 1\}^{\mathrm{randLen}} \to
  \{0, 1\}^{\mathrm{yLen}}$. -/
  instCircuit : Circuit Boolean.signature randLen yLen
  /-- Possibly randomized witness circuit $\widetilde{\mathsf{G}}_{\mathsf{w}}$ taking
  $\widetilde{R}$. -/
  witCircuit : RandCircuit randLen wLen

namespace TwoBlockGen

variable {yLen wLen : ℕ}

/-- Concrete circuit cost of a two-block generator. -/
@[expose] def cost (G : TwoBlockGen yLen wLen) : ℕ :=
  G.instCircuit.size + G.randLen + yLen + G.witCircuit.cost

theorem witCircuit_cost_le (G : TwoBlockGen yLen wLen) : G.witCircuit.cost ≤ G.cost := by
  simp [cost]

theorem cost_eq (G : TwoBlockGen yLen wLen) :
    G.cost = G.instCircuit.size + G.randLen + yLen + G.witCircuit.cost := rfl

/-- Deterministic instance map $\widetilde{\mathsf{G}}_1(r)$. -/
@[expose] def evalInst (G : TwoBlockGen yLen wLen) (r : BitString G.randLen) : BitString yLen :=
  G.instCircuit.eval Boolean.interpretation r

theorem evalInst_eq (G : TwoBlockGen yLen wLen) (r : BitString G.randLen) :
    G.evalInst r = G.instCircuit.eval Boolean.interpretation r := rfl

/-- Randomized witness distribution $\widetilde{\mathsf{G}}_{\mathsf{w}}(r)$. -/
@[expose] noncomputable def evalWitPMF (G : TwoBlockGen yLen wLen) (r : BitString G.randLen) :
    PMF (BitString wLen) :=
  G.witCircuit.evalPMF r

theorem evalWitPMF_eq (G : TwoBlockGen yLen wLen) (r : BitString G.randLen) :
    G.evalWitPMF r = G.witCircuit.evalPMF r := by
  rfl

/-- Joint distribution $(\widetilde{R}, \widetilde{\mathsf{G}}_1(\widetilde{R}),
\widetilde{\mathsf{G}}_{\mathsf{w}}(\widetilde{R}))$ for uniform $\widetilde{R}$. -/
@[expose] noncomputable def jointPMF (G : TwoBlockGen yLen wLen) :
    PMF (BitString G.randLen × BitString yLen × BitString wLen) :=
  (PMF.uniformOfFintype (BitString G.randLen)).bind fun r =>
    (G.evalWitPMF r).map fun w => (r, G.evalInst r, w)

/-- Joint distribution $(\widetilde{R}, \widetilde{\mathsf{G}}_1(\widetilde{R}))$ of randomness
and instance. -/
@[expose] noncomputable def randInstPMF (G : TwoBlockGen yLen wLen) :
    PMF (BitString G.randLen × BitString yLen) :=
  (PMF.uniformOfFintype (BitString G.randLen)).map fun r => (r, G.evalInst r)

/-- Joint distribution $(\widetilde{\mathsf{G}}_1(\widetilde{R}),
\widetilde{\mathsf{G}}_{\mathsf{w}}(\widetilde{R}))$ of instance and witness. -/
@[expose] noncomputable def instWitPMF (G : TwoBlockGen yLen wLen) :
    PMF (BitString yLen × BitString wLen) :=
  G.jointPMF.map fun t => (t.2.1, t.2.2)

/-- A two-block generator is *supported on a relation `rel`* if every generated pair
$(\widetilde{\mathsf{G}}_1(r), w)$ satisfies `rel`. -/
@[expose] def SupportedOn (G : TwoBlockGen yLen wLen)
    (rel : BitString yLen → BitString wLen → Prop) : Prop :=
  ∀ r : BitString G.randLen, ∀ w ∈ (G.evalWitPMF r).support, rel (G.evalInst r) w

theorem randInstPMF_eq (G : TwoBlockGen yLen wLen) :
    G.randInstPMF =
      (PMF.uniformOfFintype (BitString G.randLen)).map fun r => (r, G.evalInst r) := by
  rfl

theorem jointPMF_eq (G : TwoBlockGen yLen wLen) :
    G.jointPMF = (PMF.uniformOfFintype (BitString G.randLen)).bind fun r =>
      (G.evalWitPMF r).map fun w => (r, G.evalInst r, w) := by
  rfl

theorem mem_support_instWitPMF_imp {G : TwoBlockGen yLen wLen}
    {rel : BitString yLen → BitString wLen → Prop} (hG : G.SupportedOn rel)
    {p : BitString yLen × BitString wLen} (hp : p ∈ G.instWitPMF.support) :
    rel p.1 p.2 := by
  obtain ⟨⟨r, y, w⟩, hryw, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  unfold jointPMF at hryw
  obtain ⟨r', _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hryw
  obtain ⟨w', hw', hEq2⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  cases hEq2
  cases hEq
  exact hG _ _ hw'

/-- Construct a deterministic two-block generator from an instance circuit and witness circuit
sharing the same uniform randomness `r`. -/
@[expose] def ofPair {s yLen wLen : ℕ} (c₁ : Circuit Boolean.signature s yLen)
    (c₂ : Circuit Boolean.signature s wLen) : TwoBlockGen yLen wLen where
  randLen := s
  instCircuit := c₁
  witCircuit := RandCircuit.ofCircuit c₂

theorem cost_ofPair {s yLen wLen : ℕ} (c₁ : Circuit Boolean.signature s yLen)
    (c₂ : Circuit Boolean.signature s wLen) :
    (ofPair c₁ c₂).cost = c₁.size + s + yLen + (c₂.size + wLen + 1) := by
  simp [ofPair, cost, RandCircuit.cost_ofCircuit]

theorem evalInst_ofPair {s yLen wLen : ℕ} (c₁ : Circuit Boolean.signature s yLen)
    (c₂ : Circuit Boolean.signature s wLen) (r : BitString s) :
    (ofPair c₁ c₂).evalInst r = c₁.eval Boolean.interpretation r := by
  rfl

theorem evalWitPMF_ofPair {s yLen wLen : ℕ} (c₁ : Circuit Boolean.signature s yLen)
    (c₂ : Circuit Boolean.signature s wLen) (r : BitString s) :
    (ofPair c₁ c₂).evalWitPMF r = PMF.pure (c₂.eval Boolean.interpretation r) :=
  RandCircuit.evalPMF_ofCircuit c₂ r

end TwoBlockGen

/-! ### Multi-block tuples, prefixes, and flattening equivalences -/

/-- A tuple of $m$ bit-strings of lengths `len 0, ..., len (m - 1)`. -/
abbrev BlockTuple {m : ℕ} (len : Fin m → ℕ) := (i : Fin m) → BitString (len i)

/-- A prefix of the first $k$ blocks ($k \le m$) of a `BlockTuple len`. -/
abbrev PrefixTuple {m : ℕ} (len : Fin m → ℕ) (k : ℕ) (hk : k ≤ m) :=
  (j : Fin k) → BitString (len ⟨j.1, lt_of_lt_of_le j.2 hk⟩)

/-- Extract the first $k$ blocks of a `BlockTuple`. -/
@[expose] def takePrefix {m : ℕ} {len : Fin m → ℕ} (k : ℕ) (hk : k ≤ m) (x : BlockTuple len) :
    PrefixTuple len k hk :=
  fun j => x ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Restrict a $(k+1)$-block prefix to its first $k$ blocks. -/
@[expose] def prefixInit {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (x : PrefixTuple len (k + 1) hk) : PrefixTuple len k (Nat.le_of_succ_le hk) :=
  fun j => x j.castSucc

/-- Extract the last block of a $(k+1)$-block prefix. -/
@[expose] def prefixLast {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (x : PrefixTuple len (k + 1) hk) : BitString (len ⟨k, hk⟩) :=
  x (Fin.last k)

/-- Append a new block to a $k$-block prefix to form a $(k+1)$-block prefix. -/
@[expose] def prefixSnoc {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (pref : PrefixTuple len k (Nat.le_of_succ_le hk))
    (last : BitString (len ⟨k, hk⟩)) : PrefixTuple len (k + 1) hk :=
  Fin.lastCases last (fun j => pref j)

theorem takePrefix_apply {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k ≤ m)
    (x : BlockTuple len) (j : Fin k) :
    takePrefix k hk x j = x ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := rfl

theorem prefixInit_apply {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (x : PrefixTuple len (k + 1) hk) (j : Fin k) : prefixInit hk x j = x j.castSucc := rfl

theorem prefixLast_apply {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (x : PrefixTuple len (k + 1) hk) : prefixLast hk x = x (Fin.last k) := rfl

@[simp] theorem prefixSnoc_castSucc {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (pref : PrefixTuple len k (Nat.le_of_succ_le hk)) (last : BitString (len ⟨k, hk⟩))
    (j : Fin k) : prefixSnoc hk pref last j.castSucc = pref j := Fin.lastCases_castSucc j

@[simp] theorem prefixSnoc_last {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (pref : PrefixTuple len k (Nat.le_of_succ_le hk)) (last : BitString (len ⟨k, hk⟩)) :
    prefixSnoc hk pref last (Fin.last k) = last := Fin.lastCases_last

@[simp] theorem prefixInit_prefixSnoc {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (pref : PrefixTuple len k (Nat.le_of_succ_le hk)) (last : BitString (len ⟨k, hk⟩)) :
    prefixInit hk (prefixSnoc hk pref last) = pref := by
  funext j
  simp [prefixInit, prefixSnoc]

@[simp] theorem prefixLast_prefixSnoc {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (pref : PrefixTuple len k (Nat.le_of_succ_le hk)) (last : BitString (len ⟨k, hk⟩)) :
    prefixLast hk (prefixSnoc hk pref last) = last := by
  simp [prefixLast, prefixSnoc]

@[simp] theorem prefixSnoc_init_last {m : ℕ} {len : Fin m → ℕ} {k : ℕ} (hk : k + 1 ≤ m)
    (x : PrefixTuple len (k + 1) hk) :
    prefixSnoc hk (prefixInit hk x) (prefixLast hk x) = x := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [prefixSnoc, prefixInit, prefixLast]

/-- Equivalence splitting a $(k+1)$-block prefix into its $k$-block prefix and last block. -/
@[expose] def prefixSuccEquiv {m : ℕ} (len : Fin m → ℕ) (k : ℕ) (hk : k + 1 ≤ m) :
    PrefixTuple len (k + 1) hk ≃
      PrefixTuple len k (Nat.le_of_succ_le hk) × BitString (len ⟨k, hk⟩) where
  toFun x := (prefixInit hk x, prefixLast hk x)
  invFun p := prefixSnoc hk p.1 p.2
  left_inv := prefixSnoc_init_last hk
  right_inv p := Prod.ext (prefixInit_prefixSnoc hk p.1 p.2) (prefixLast_prefixSnoc hk p.1 p.2)

/-- Equivalence identifying `PrefixTuple len m le_rfl` with `BlockTuple len`. -/
@[expose] def prefixFullEquiv {m : ℕ} (len : Fin m → ℕ) :
    PrefixTuple len m le_rfl ≃ BlockTuple len where
  toFun x i := x i
  invFun x i := x i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total bit length of the first $k$ blocks ($k \le m$), defined recursively for exact
definitional compatibility with `Fin.append`. -/
@[expose] def prefixSum {m : ℕ} (len : Fin m → ℕ) : (k : ℕ) → k ≤ m → ℕ
  | 0, _ => 0
  | k + 1, hk => prefixSum len k (Nat.le_of_succ_le hk) + len ⟨k, hk⟩

theorem prefixSum_zero {m : ℕ} (len : Fin m → ℕ) : prefixSum len 0 (Nat.zero_le m) = 0 := rfl

theorem prefixSum_succ {m : ℕ} (len : Fin m → ℕ) {k : ℕ} (hk : k + 1 ≤ m) :
    prefixSum len (k + 1) hk = prefixSum len k (Nat.le_of_succ_le hk) + len ⟨k, hk⟩ := rfl

theorem prefixSum_eq_sum {m : ℕ} (len : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      prefixSum len k hk = ∑ j : Fin k, len ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  | 0, _ => by simp [prefixSum]
  | k + 1, hk => by
    rw [prefixSum, Fin.sum_univ_castSucc, prefixSum_eq_sum len k (Nat.le_of_succ_le hk)]
    rfl

theorem prefixSum_mono {m : ℕ} (len : Fin m → ℕ) :
    ∀ {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ m),
      prefixSum len k₁ (le_trans h12 hk₂) ≤ prefixSum len k₂ hk₂
  | k₁, 0, h12, _ => by
    obtain rfl : k₁ = 0 := Nat.le_zero.mp h12
    exact le_rfl
  | k₁, k₂ + 1, h12, hk₂ => by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (prefixSum_mono len (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk₂)).trans
        (Nat.le_add_right _ _)

theorem prefixSum_castSucc {m : ℕ} (len : Fin (m + 1) → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      prefixSum len k (Nat.le_succ_of_le hk) = prefixSum (fun j : Fin m => len j.castSucc) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [prefixSum]
    rw [prefixSum_castSucc len k (Nat.le_of_succ_le hk)]
    rfl

/-- Canonical bit-level flattening equivalence
`PrefixTuple len k hk ≃ BitString (prefixSum len k hk)`. -/
@[expose] def flattenPrefixEquiv {m : ℕ} (len : Fin m → ℕ) :
    (k : ℕ) → (hk : k ≤ m) → PrefixTuple len k hk ≃ BitString (prefixSum len k hk)
  | 0, _ =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ j => j.elim0
      left_inv := fun x => funext fun i => i.elim0
      right_inv := fun y => funext fun i => i.elim0 }
  | k + 1, hk =>
    (prefixSuccEquiv len k hk).trans
      ((Equiv.prodCongr (flattenPrefixEquiv len k (Nat.le_of_succ_le hk)) (Equiv.refl _)).trans
        { toFun := fun p => Fin.append p.1 p.2
          invFun := fun u =>
            (u ∘ Fin.castAdd (len ⟨k, hk⟩),
              u ∘ Fin.natAdd (prefixSum len k (Nat.le_of_succ_le hk)))
          left_inv := fun ⟨u₁, u₂⟩ => by
            apply Prod.ext
            · funext i; exact Fin.append_left u₁ u₂ i
            · funext i; exact Fin.append_right u₁ u₂ i
          right_inv := fun u => by
            funext i
            induction i using Fin.addCases with
            | left j => exact Fin.append_left _ _ j
            | right j => exact Fin.append_right _ _ j })

theorem flattenPrefixEquiv_succ_apply {m : ℕ} (len : Fin m → ℕ) {k : ℕ} (hk : k + 1 ≤ m)
    (x : PrefixTuple len (k + 1) hk) :
    flattenPrefixEquiv len (k + 1) hk x =
      Fin.append (flattenPrefixEquiv len k (Nat.le_of_succ_le hk) (prefixInit hk x))
        (prefixLast hk x) := by
  simp [flattenPrefixEquiv, prefixSuccEquiv]
  rfl

/-- Flattening equivalence for a full $m$-block tuple. -/
@[expose] def flattenBlockEquiv {m : ℕ} (len : Fin m → ℕ) :
    BlockTuple len ≃ BitString (prefixSum len m le_rfl) :=
  (prefixFullEquiv len).symm.trans (flattenPrefixEquiv len m le_rfl)

/-- Taking the first `prefixSum len k hk` bits of the flattened tuple recovers the flattened
$k$-block prefix. -/
theorem flattenPrefixEquiv_takePrefix {m : ℕ} (len : Fin m → ℕ) :
    ∀ {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) (x : BlockTuple len)
      (p : Fin (prefixSum len k₁ (le_trans h12 hk₂))),
      flattenPrefixEquiv len k₁ (le_trans h12 hk₂) (takePrefix k₁ (le_trans h12 hk₂) x) p =
        flattenPrefixEquiv len k₂ hk₂ (takePrefix k₂ hk₂ x)
          (Fin.castLE (prefixSum_mono len h12 hk₂) p)
  | k₁, 0, h12, _, _, p => by
    obtain rfl : k₁ = 0 := Nat.le_zero.mp h12
    exact p.elim0
  | k₁, k₂ + 1, h12, hk₂, x, p => by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have hle : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt
      rw [flattenPrefixEquiv_succ_apply]
      have hcast : Fin.castLE (prefixSum_mono len h12 hk₂) p =
          Fin.castAdd (len ⟨k₂, hk₂⟩)
            (Fin.castLE (prefixSum_mono len hle (Nat.le_of_succ_le hk₂)) p) := by
        ext; rfl
      rw [hcast, Fin.append_left]
      exact flattenPrefixEquiv_takePrefix len hle (Nat.le_of_succ_le hk₂) x p

/-- The `k`-th block occupies bits `[prefixSum len k, prefixSum len (k + 1))` of the flattened
$m$-block tuple. -/
theorem flattenBlockEquiv_block_bit {m : ℕ} (len : Fin m → ℕ) (k : Fin m)
    (x : BlockTuple len) (b : Fin (len k)) :
    flattenBlockEquiv len x
        (Fin.castLE (prefixSum_mono len k.2 le_rfl)
          (Fin.natAdd (prefixSum len k.1 (Nat.le_of_succ_le k.2)) b)) =
      x k b := by
  rcases k with ⟨k, hk⟩
  have h := flattenPrefixEquiv_takePrefix len (k₁ := k + 1) (k₂ := m) hk le_rfl x
    (Fin.natAdd (prefixSum len k (Nat.le_of_succ_le hk)) b)
  change flattenPrefixEquiv len m le_rfl (takePrefix m le_rfl x) _ = x ⟨k, hk⟩ b
  rw [← h, flattenPrefixEquiv_succ_apply, Fin.append_right]
  rfl

/-! ### Online $m$-block generators -/

/-- An online $m$-block generator whose $i$-th block circuit reads only the prefix randomness
$r_{\le i} \in \prod_{j \le i} \{0, 1\}^{s_j}$. -/
structure OnlineBlockGen (m : ℕ) (ℓ : Fin m → ℕ) where
  /-- Randomness length $s_i$ for each block $i \in \{0, \dots, m - 1\}$. -/
  randLen : Fin m → ℕ
  /-- Deterministic circuit computing block $i$ from the flattened prefix randomness $r_{\le i}$. -/
  blockCircuit :
    (i : Fin m) → Circuit Boolean.signature (prefixSum randLen (i.1 + 1) i.2) (ℓ i)

namespace OnlineBlockGen

variable {m : ℕ} {ℓ : Fin m → ℕ}

/-- Concrete total circuit cost of an online $m$-block generator. -/
@[expose] def cost (G : OnlineBlockGen m ℓ) : ℕ :=
  (∑ i : Fin m, ((G.blockCircuit i).size + G.randLen i + ℓ i + 1)) + 1

theorem cost_eq (G : OnlineBlockGen m ℓ) :
    G.cost = (∑ i : Fin m, ((G.blockCircuit i).size + G.randLen i + ℓ i + 1)) + 1 := rfl

/-- Evaluate block $i$ on a prefix randomness tuple $r_{\le i}$. -/
@[expose] def evalBlock (G : OnlineBlockGen m ℓ) (i : Fin m)
    (r : PrefixTuple G.randLen (i.1 + 1) i.2) : BitString (ℓ i) :=
  (G.blockCircuit i).eval Boolean.interpretation (flattenPrefixEquiv G.randLen (i.1 + 1) i.2 r)

theorem evalBlock_eq (G : OnlineBlockGen m ℓ) (i : Fin m)
    (r : PrefixTuple G.randLen (i.1 + 1) i.2) :
    G.evalBlock i r =
      (G.blockCircuit i).eval Boolean.interpretation
        (flattenPrefixEquiv G.randLen (i.1 + 1) i.2 r) := rfl

/-- Evaluate block $i$ given prefix randomness $r_{<i}$ and current-block randomness $r_i$. -/
@[expose] def evalBlockStep (G : OnlineBlockGen m ℓ) (i : Fin m)
    (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2))
    (ri : BitString (G.randLen i)) : BitString (ℓ i) :=
  G.evalBlock i (prefixSnoc i.2 rPrev ri)

theorem evalBlockStep_eq (G : OnlineBlockGen m ℓ) (i : Fin m)
    (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2))
    (ri : BitString (G.randLen i)) :
    G.evalBlockStep i rPrev ri = G.evalBlock i (prefixSnoc i.2 rPrev ri) := rfl

/-- Evaluate all $m$ blocks of an online generator on full randomness $r$. -/
@[expose] def eval (G : OnlineBlockGen m ℓ) (r : BlockTuple G.randLen) : BlockTuple ℓ :=
  fun i => G.evalBlock i (takePrefix (i.1 + 1) i.2 r)

theorem eval_apply (G : OnlineBlockGen m ℓ) (r : BlockTuple G.randLen) (i : Fin m) :
    G.eval r i = G.evalBlock i (takePrefix (i.1 + 1) i.2 r) := rfl

theorem eval_eq_evalBlockStep (G : OnlineBlockGen m ℓ) (r : BlockTuple G.randLen) (i : Fin m) :
    G.eval r i = G.evalBlockStep i (takePrefix i.1 (Nat.le_of_succ_le i.2) r) (r i) := by
  refine congrArg (G.evalBlock i) (funext fun j => ?_)
  induction j using Fin.lastCases with
  | last => simp [takePrefix]
  | cast j' => simp [takePrefix]

/-- Online property: block $i$'s output depends only on coordinates $j \le i$. -/
theorem eval_eq_of_prefix_eq (G : OnlineBlockGen m ℓ) (i : Fin m)
    {r r' : BlockTuple G.randLen} (h : ∀ j : Fin m, j ≤ i → r j = r' j) :
    G.eval r i = G.eval r' i := by
  unfold eval evalBlock
  congr 2
  funext j
  exact h ⟨j.1, lt_of_lt_of_le j.2 i.2⟩ (Nat.le_of_lt_succ j.2)

/-- Output distribution $\widetilde{Y} = \widetilde{\mathsf{G}}(\widetilde{R})$ under uniform
independent block randomness $\widetilde{R}$. -/
@[expose] noncomputable def outputPMF (G : OnlineBlockGen m ℓ) : PMF (BlockTuple ℓ) :=
  (PMF.uniformOfFintype (BlockTuple G.randLen)).map G.eval

/-- Joint distribution $(\widetilde{R}, \widetilde{Y})$ of randomness and generated blocks. -/
@[expose] noncomputable def jointPMF (G : OnlineBlockGen m ℓ) :
    PMF (BlockTuple G.randLen × BlockTuple ℓ) :=
  (PMF.uniformOfFintype (BlockTuple G.randLen)).map fun r => (r, G.eval r)

theorem jointPMF_eq (G : OnlineBlockGen m ℓ) :
    G.jointPMF = (PMF.uniformOfFintype (BlockTuple G.randLen)).map fun r => (r, G.eval r) := rfl

/-- Restrict an online $(m + 1)$-block generator to its first $m$ blocks. -/
@[expose] def init {m : ℕ} {ℓ : Fin (m + 1) → ℕ} (G : OnlineBlockGen (m + 1) ℓ) :
    OnlineBlockGen m (fun j => ℓ j.castSucc) where
  randLen j := G.randLen j.castSucc
  blockCircuit i :=
    (G.blockCircuit i.castSucc).mapInputs
      (Fin.cast (prefixSum_castSucc G.randLen (i.1 + 1) i.2))

theorem cost_init_le {m : ℕ} {ℓ : Fin (m + 1) → ℕ} (G : OnlineBlockGen (m + 1) ℓ) :
    G.init.cost ≤ G.cost := by
  simp only [cost, init, Fin.sum_univ_castSucc, Circuit.mapInputs_size]; omega

theorem init_eval {m : ℕ} {ℓ : Fin (m + 1) → ℕ} (G : OnlineBlockGen (m + 1) ℓ)
    (r : BlockTuple G.randLen) (i : Fin m) :
    G.init.eval (fun j : Fin m => r j.castSucc) i = G.eval r i.castSucc := by
  unfold init eval evalBlock
  rw [Circuit.eval_mapInputs]
  congr 1
  funext p
  have hflat : ∀ (k : ℕ) (hk : k ≤ m)
      (q : Fin (prefixSum G.randLen k (Nat.le_succ_of_le hk))),
      flattenPrefixEquiv (fun j : Fin m => G.randLen j.castSucc) k hk
        (takePrefix k hk fun j : Fin m => r j.castSucc)
        (Fin.cast (prefixSum_castSucc G.randLen k hk) q) =
      flattenPrefixEquiv G.randLen k (Nat.le_succ_of_le hk)
        (takePrefix k (Nat.le_succ_of_le hk) r) q := by
    intro k
    induction k with
    | zero => intro _ q; exact q.elim0
    | succ k ih =>
      intro hk q
      rw [flattenPrefixEquiv_succ_apply, flattenPrefixEquiv_succ_apply]
      induction q using Fin.addCases with
      | left q₁ =>
        have hc : Fin.cast (prefixSum_castSucc G.randLen (k + 1) hk) (Fin.castAdd _ q₁) =
            Fin.castAdd _
              (Fin.cast (prefixSum_castSucc G.randLen k (Nat.le_of_succ_le hk)) q₁) := by
          ext; rfl
        rw [hc, Fin.append_left, Fin.append_left]
        exact ih (Nat.le_of_succ_le hk) q₁
      | right q₂ =>
        have hc : Fin.cast (prefixSum_castSucc G.randLen (k + 1) hk) (Fin.natAdd _ q₂) =
            Fin.natAdd _ q₂ :=
          Fin.ext (congrArg (· + q₂.1) (prefixSum_castSucc G.randLen k (Nat.le_of_succ_le hk)))
        rw [hc, Fin.append_right, Fin.append_right]
        rfl
  exact hflat (i.1 + 1) i.2 p

/-- Build the flattened circuit computing the first `k ≤ m` blocks of `G : OnlineBlockGen m ℓ`
from the full flattened randomness `prefixSum G.randLen m le_rfl`. -/
@[expose] def flatPrefixCircuit (G : OnlineBlockGen m ℓ) :
    (k : ℕ) → (hk : k ≤ m) →
      Circuit Boolean.signature (prefixSum G.randLen m le_rfl) (prefixSum ℓ k hk)
  | 0, _ => Circuit.wiring Boolean.signature Fin.elim0
  | k + 1, hk =>
    let prev := G.flatPrefixCircuit k (Nat.le_of_succ_le hk)
    let cur := (G.blockCircuit ⟨k, hk⟩).mapInputs
      (Fin.castLE (prefixSum_mono G.randLen hk le_rfl))
    prev.append cur

theorem size_flatPrefixCircuit (G : OnlineBlockGen m ℓ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (G.flatPrefixCircuit k hk).size =
        ∑ j : Fin k, (G.blockCircuit ⟨j.1, lt_of_lt_of_le j.2 hk⟩).size
  | 0, _ => by simp [flatPrefixCircuit, Circuit.wiring]
  | k + 1, hk => by
    change ((G.flatPrefixCircuit k (Nat.le_of_succ_le hk)).append
      ((G.blockCircuit ⟨k, hk⟩).mapInputs
        (Fin.castLE (prefixSum_mono G.randLen hk le_rfl)))).size = _
    rw [Circuit.size_append, Circuit.mapInputs_size,
      size_flatPrefixCircuit G k (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]
    rfl

theorem eval_flatPrefixCircuit (G : OnlineBlockGen m ℓ) :
    ∀ (k : ℕ) (hk : k ≤ m) (r : BlockTuple G.randLen),
      (G.flatPrefixCircuit k hk).eval Boolean.interpretation (flattenBlockEquiv G.randLen r) =
        flattenPrefixEquiv ℓ k hk (takePrefix k hk (G.eval r))
  | 0, _, _ => funext fun i => i.elim0
  | k + 1, hk, r => by
    change ((G.flatPrefixCircuit k (Nat.le_of_succ_le hk)).append
      ((G.blockCircuit ⟨k, hk⟩).mapInputs
        (Fin.castLE (prefixSum_mono G.randLen hk le_rfl)))).eval Boolean.interpretation
          (flattenBlockEquiv G.randLen r) = _
    rw [Circuit.eval_append, eval_flatPrefixCircuit G k (Nat.le_of_succ_le hk) r,
      flattenPrefixEquiv_succ_apply, Circuit.eval_mapInputs]
    congr 1
    unfold eval evalBlock
    congr 1
    funext p
    exact (flattenPrefixEquiv_takePrefix G.randLen hk le_rfl r p).symm

/-- Convert an online $(m + 1)$-block generator into a two-block generator whose instance block
flattens the first $m$ blocks (using randomness $\widetilde{R}_{\le m}$) and whose randomized
witness block uses $\widetilde{R}_{\le m}$ plus fresh randomness $\widetilde{R}_{m + 1}$. -/
@[expose] def toTwoBlockGen {m : ℕ} {ℓ : Fin (m + 1) → ℕ} (G : OnlineBlockGen (m + 1) ℓ) :
    TwoBlockGen (prefixSum (fun j : Fin m => ℓ j.castSucc) m le_rfl) (ℓ (Fin.last m)) where
  randLen := prefixSum G.init.randLen m le_rfl
  instCircuit := G.init.flatPrefixCircuit m le_rfl
  witCircuit :=
    { randLen := G.randLen (Fin.last m)
      circuit := (G.blockCircuit (Fin.last m)).mapInputs
        (Fin.cast (by
          change prefixSum G.randLen (m + 1) le_rfl =
            prefixSum G.init.randLen m le_rfl + G.randLen (Fin.last m)
          rw [prefixSum, prefixSum_castSucc G.randLen m le_rfl]
          rfl)) }

theorem cost_toTwoBlockGen_le {m : ℕ} {ℓ : Fin (m + 1) → ℕ} (G : OnlineBlockGen (m + 1) ℓ) :
    G.toTwoBlockGen.cost ≤ G.cost := by
  simp only [toTwoBlockGen, TwoBlockGen.cost, RandCircuit.cost, cost,
    size_flatPrefixCircuit, Circuit.mapInputs_size, Fin.sum_univ_castSucc,
    prefixSum_eq_sum]
  have h1 : (∑ j : Fin m, (G.init.blockCircuit j).size) =
      ∑ j : Fin m, (G.blockCircuit j.castSucc).size := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [init]
  have h2 : ∑ j : Fin m, ((G.blockCircuit j.castSucc).size + G.randLen j.castSucc +
      ℓ j.castSucc + 1) =
      (∑ j : Fin m, (G.blockCircuit j.castSucc).size) +
        (∑ j : Fin m, G.randLen j.castSucc) +
        (∑ j : Fin m, ℓ j.castSucc) + m := by
    simp [Finset.sum_add_distrib]
  rw [h1, h2]
  simp only [init, Fin.eta]
  omega

theorem evalInst_toTwoBlockGen {m : ℕ} {ℓ : Fin (m + 1) → ℕ} (G : OnlineBlockGen (m + 1) ℓ)
    (r : BlockTuple G.init.randLen) :
    G.toTwoBlockGen.evalInst (flattenBlockEquiv G.init.randLen r) =
      flattenBlockEquiv (fun j : Fin m => ℓ j.castSucc) (G.init.eval r) := by
  change (G.init.flatPrefixCircuit m le_rfl).eval Boolean.interpretation
      (flattenBlockEquiv G.init.randLen r) = _
  rw [eval_flatPrefixCircuit]
  rfl

theorem evalWit_toTwoBlockGen_eq {m : ℕ} {ℓ : Fin (m + 1) → ℕ} (G : OnlineBlockGen (m + 1) ℓ)
    (x : BitString (prefixSum G.init.randLen m le_rfl + G.randLen (Fin.last m))) :
    G.toTwoBlockGen.witCircuit.circuit.eval Boolean.interpretation x =
      (G.blockCircuit (Fin.last m)).eval Boolean.interpretation
        (x ∘ Fin.cast (by
          change prefixSum G.randLen (m + 1) le_rfl =
            prefixSum G.init.randLen m le_rfl + G.randLen (Fin.last m)
          rw [prefixSum, prefixSum_castSucc G.randLen m le_rfl]; rfl)) :=
  Circuit.eval_mapInputs _ _ _ _

end OnlineBlockGen

/-! ### Explicit De Morgan circuits for Algorithm 1 (Rejection Sampling Simulator) -/

/-- Deterministic $T$-trial rejection-sampling decoder for a single block: given `okPrev`,
prefix `pref`, target block `y`, and `T` candidate randomness strings `trials`, returns
`(true, trials j)` for the first `j` with `f pref (trials j) = y` when `okPrev = true`, or
`(false, 0)` on failure. -/
@[expose] def decodeBlockRej {α : Type*} {s ℓ : ℕ} (f : α → BitString s → BitString ℓ) :
    (T : ℕ) → Bool → α → BitString ℓ → (Fin T → BitString s) → Bool × BitString s
  | 0, _, _, _, _ => (false, fun _ => false)
  | T + 1, okPrev, pref, y, trials =>
    if okPrev && decide (f pref (trials 0) = y) then
      (true, trials 0)
    else
      decodeBlockRej f T okPrev pref y (trials ∘ Fin.succ)

theorem decodeBlockRej_zero {α : Type*} {s ℓ : ℕ} (f : α → BitString s → BitString ℓ)
    (okPrev : Bool) (pref : α) (y : BitString ℓ) (trials : Fin 0 → BitString s) :
    decodeBlockRej f 0 okPrev pref y trials = (false, fun _ => false) := rfl

theorem decodeBlockRej_succ {α : Type*} {s ℓ : ℕ} (f : α → BitString s → BitString ℓ)
    (T : ℕ) (okPrev : Bool) (pref : α) (y : BitString ℓ) (trials : Fin (T + 1) → BitString s) :
    decodeBlockRej f (T + 1) okPrev pref y trials =
      if okPrev && decide (f pref (trials 0) = y) then (true, trials 0)
      else decodeBlockRej f T okPrev pref y (trials ∘ Fin.succ) := rfl

theorem decodeBlockRej_false {α : Type*} {s ℓ : ℕ} (f : α → BitString s → BitString ℓ) :
    ∀ (T : ℕ) (pref : α) (y : BitString ℓ) (trials : Fin T → BitString s),
      decodeBlockRej f T false pref y trials = (false, fun _ => false)
  | 0, _, _, _ => rfl
  | T + 1, pref, y, trials => by
    simp [decodeBlockRej, decodeBlockRej_false f T pref y]

/-- Bit-level circuit synthesis for checking equality of two `ℓ`-bit strings in `6 * ℓ + 1`
De Morgan gates. -/
private theorem synthesis_bitString_eq {n ℓ : ℕ} {s : Set (BooleanFunction n)}
    (a b : BitString n → BitString ℓ)
    (ha : ∀ i : Fin ℓ, (fun x => a x i) ∈ s)
    (hb : ∀ i : Fin ℓ, (fun x => b x i) ∈ s) :
    Synthesis interpretation s {fun x => decide (a x = b x)} (6 * ℓ + 1) := by
  have hbit (i : Fin ℓ) :
      Synthesis interpretation s {fun x => decide (a x i = b x i)} 5 := by
    have h1 := ((Synthesis.of_mem (ha i)).and (Synthesis.of_mem (hb i))).or
      (((Synthesis.of_mem (ha i)).not).and ((Synthesis.of_mem (hb i)).not))
    convert h1 using 2
    funext x
    cases a x i <;> cases b x i <;> rfl
  have hAll := Synthesis.forall_mem (s := s) Finset.univ
    (fun i : Fin ℓ => fun x => decide (a x i = b x i)) (fun _ => 5) (fun i _ => hbit i)
  convert hAll using 2
  · funext x
    simp [funext_iff]
  · simp [Nat.mul_comm]

/-- Synthesize all wires of a circuit `c` fed by available functions `feed`, charging `c.size`
additional gates. -/
private theorem synthesis_of_circuit {n a b : ℕ} {s : Set (BooleanFunction n)}
    (c : Circuit Boolean.signature a b) (feed : Fin a → BooleanFunction n)
    (hfeed : ∀ i, feed i ∈ s) :
    Synthesis interpretation s
      (Set.range fun j : Fin b => fun x => c.eval Boolean.interpretation (fun i => feed i x) j)
      c.size := by
  intro g₁ p₁ hp₁
  choose wires hw using fun i => mem_available.mp (hp₁ (hfeed i))
  refine ⟨g₁ + c.size, p₁.append wires c.program, le_rfl, ?_, ?_⟩
  · intro f hf
    obtain ⟨w, hw'⟩ := mem_available.mp hf
    exact mem_available.mpr ⟨w.castAdd c.size, fun x =>
      (Program.trace_append_castAdd p₁ wires interpretation x c.program w).trans (hw' x)⟩
  · rintro _ ⟨j, rfl⟩
    refine mem_available.mpr ⟨Program.appendedWire wires (c.outputs j), fun x => ?_⟩
    rw [Program.trace_append_appendedWire]
    exact congrArg (fun v => c.program.trace interpretation v (c.outputs j))
      (funext fun i => hw i x)

/-- Pack `T` candidate `s`-bit trials into a single `BitString (T * s)` and unpack them. -/
@[expose] def unpackTrials (T s : ℕ) (u : BitString (T * s)) : Fin T → BitString s :=
  fun k i => u (finProdFinEquiv (k, i))

/-- Pack `T` candidate `s`-bit trials into a flat `BitString (T * s)`. -/
@[expose] def packTrials (T s : ℕ) (trials : Fin T → BitString s) : BitString (T * s) :=
  fun p => trials (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Equivalence between `Fin T → BitString s` and `BitString (T * s)`. -/
@[expose] def trialsEquiv (T s : ℕ) : (Fin T → BitString s) ≃ BitString (T * s) where
  toFun := packTrials T s
  invFun := unpackTrials T s
  left_inv trials := by funext k i; simp [unpackTrials, packTrials]
  right_inv u := by
    funext p
    dsimp only [unpackTrials, packTrials]
    rw [finProdFinEquiv.apply_symm_apply]

/-- **Single-block rejection-sampling circuit synthesis** (Algorithm 1, `algo:bounded`):
for any block circuit `c : Circuit Boolean.signature (p + s) ℓ` and trial count `T`, there is a
De Morgan circuit computing `decodeBlockRej` in at most `T * (c.size + 6 * ℓ + 4 * s + 3) + 1`
gates. -/
theorem exists_blockRejCircuit {p s ℓ : ℕ} (c : Circuit Boolean.signature (p + s) ℓ) (T : ℕ) :
    ∃ rc : Circuit Boolean.signature (1 + p + ℓ + T * s) (1 + s),
      rc.size ≤ T * (c.size + 6 * ℓ + 4 * s + 3) + 1 ∧
      ∀ (okPrev : Bool) (pref : BitString p) (y : BitString ℓ) (u : BitString (T * s)),
        let res := decodeBlockRej (fun pr ri => c.eval interpretation (Fin.append pr ri)) T
          okPrev pref y (unpackTrials T s u)
        rc.eval interpretation
          (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => okPrev) pref) y) u) =
            Fin.append (fun _ : Fin 1 => res.1) res.2 := by
  let inLen := 1 + p + ℓ + T * s
  let getOk : BooleanFunction inLen :=
    fun x => x (Fin.castAdd (T * s) (Fin.castAdd ℓ (Fin.castAdd p (0 : Fin 1))))
  let getPref : BitString inLen → BitString p :=
    fun x i => x (Fin.castAdd (T * s) (Fin.castAdd ℓ (Fin.natAdd 1 i)))
  let getY : BitString inLen → BitString ℓ :=
    fun x i => x (Fin.castAdd (T * s) (Fin.natAdd (1 + p) i))
  let getTrial : Fin T → BitString inLen → BitString s :=
    fun k x i => x (Fin.natAdd (1 + p + ℓ) (finProdFinEquiv (k, i)))
  let f : BitString p → BitString s → BitString ℓ :=
    fun pr ri => c.eval interpretation (Fin.append pr ri)
  have hsyn : ∀ (r : ℕ) (hr : r ≤ T),
      let res : BitString inLen → Bool × BitString s :=
        fun x => decodeBlockRej f r (getOk x) (getPref x) (getY x)
          (fun j => getTrial ⟨T - r + j.1, by omega⟩ x)
      Synthesis interpretation (inputs inLen)
        ({fun x => (res x).1} ∪ Set.range fun j : Fin s => fun x => (res x).2 j)
        (r * (c.size + 6 * ℓ + 4 * s + 3) + 1) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hfalse : Synthesis interpretation (inputs inLen) {fun _ => false} 1 :=
        Synthesis.const false
      refine hfalse.mono Set.Subset.rfl ?_ (by omega)
      rintro g (hg | ⟨j, rfl⟩)
      · exact hg
      · exact Set.mem_singleton _
    | succ r ih =>
      intro hr
      set idx : Fin T := ⟨T - (r + 1), by omega⟩
      have hsub : ∀ j : Fin r,
          (⟨T - r + j.1, by omega⟩ : Fin T) = ⟨T - (r + 1) + (j.succ).1, by omega⟩ := by
        intro j; ext; simp; omega
      let resRest : BitString inLen → Bool × BitString s :=
        fun x => decodeBlockRej f r (getOk x) (getPref x) (getY x)
          (fun j => getTrial ⟨T - r + j.1, by omega⟩ x)
      let resCur : BitString inLen → Bool × BitString s :=
        fun x => decodeBlockRej f (r + 1) (getOk x) (getPref x) (getY x)
          (fun j => getTrial ⟨T - (r + 1) + j.1, by omega⟩ x)
      have hrec := ih (Nat.le_of_succ_le hr)
      let feed : Fin (p + s) → BooleanFunction inLen :=
        Fin.addCases (fun i x => getPref x i) (fun j x => getTrial idx x j)
      have hfeed_mem : ∀ i, feed i ∈ inputs inLen := fun i => by
        induction i using Fin.addCases with
        | left a =>
          exact ⟨Fin.castAdd (T * s) (Fin.castAdd ℓ (Fin.natAdd 1 a)),
            by funext x; simp [feed, getPref]⟩
        | right b =>
          exact ⟨Fin.natAdd (1 + p + ℓ) (finProdFinEquiv (idx, b)),
            by funext x; simp [feed, getTrial]⟩
      have hC := synthesis_of_circuit c feed hfeed_mem
      have hC_eq : ∀ (x : BitString inLen) (j : Fin ℓ),
          c.eval interpretation (fun i => feed i x) j =
            f (getPref x) (getTrial idx x) j := by
        intro x j
        dsimp only [f]
        congr 2
        funext i
        induction i using Fin.addCases with
        | left a => simp [feed]
        | right b => simp [feed]
      let s₁ := inputs inLen ∪
        Set.range fun j : Fin ℓ => fun x => c.eval interpretation (fun i => feed i x) j
      have hEq : Synthesis interpretation s₁
          {fun x => decide (f (getPref x) (getTrial idx x) = getY x)}
          (6 * ℓ + 1) := by
        have h := synthesis_bitString_eq (s := s₁)
          (fun x j => c.eval interpretation (fun i => feed i x) j) getY
          (fun j => Or.inr ⟨j, rfl⟩) (fun j => Or.inl ⟨_, rfl⟩)
        convert h using 2
        funext x
        congr 2
        funext j
        exact (hC_eq x j).symm
      have hTake : Synthesis interpretation s₁
          {fun x => getOk x && decide (f (getPref x) (getTrial idx x) = getY x)}
          (6 * ℓ + 2) := by
        simpa [Nat.add_assoc] using (Synthesis.of_mem (Or.inl ⟨_, rfl⟩)).and hEq
      let takeFn : BooleanFunction inLen :=
        fun x => getOk x && decide (f (getPref x) (getTrial idx x) = getY x)
      have hPrev : Synthesis interpretation (inputs inLen)
          ({takeFn} ∪ ({fun x => (resRest x).1} ∪
            Set.range fun j : Fin s => fun x => (resRest x).2 j))
          ((c.size + (6 * ℓ + 2)) + (r * (c.size + 6 * ℓ + 4 * s + 3) + 1)) :=
        (hC.trans hTake).union hrec
      let s₂ := inputs inLen ∪ ({takeFn} ∪ ({fun x => (resRest x).1} ∪
        Set.range fun j : Fin s => fun x => (resRest x).2 j))
      have hrest_step (x : BitString inLen) :
          decodeBlockRej f r (getOk x) (getPref x) (getY x)
            ((fun j : Fin (r + 1) => getTrial ⟨T - (r + 1) + j.1, by omega⟩ x) ∘ Fin.succ) =
          resRest x := by
        dsimp only [resRest]
        congr 1
        funext j
        simp only [Function.comp_apply, Fin.val_succ]
        congr 1
        exact (hsub j).symm
      have h0eq (x : BitString inLen) :
          getTrial ⟨T - (r + 1) + (0 : Fin (r + 1)).1, by omega⟩ x = getTrial idx x := by
        congr 1
      have hOk : Synthesis interpretation s₂ {fun x => (resCur x).1} 1 := by
        have h := (Synthesis.of_mem (s := s₂) (Or.inr (Or.inl rfl))).or
          (Synthesis.of_mem (s := s₂) (Or.inr (Or.inr (Or.inl rfl))))
        convert h using 2
        funext x
        dsimp only [resCur]
        rw [decodeBlockRej, hrest_step x, h0eq x]
        change (if takeFn x then (true, getTrial idx x) else resRest x).1 =
          (takeFn x || (resRest x).1)
        cases takeFn x <;> simp
      have hBits : Synthesis interpretation s₂
          (Set.range fun j : Fin s => fun x => (resCur x).2 j) (4 * s) := by
        have h := Synthesis.family (I := interpretation) (s := s₂)
          (fun j : Fin s => fun x => if takeFn x then getTrial idx x j else (resRest x).2 j)
          (fun _ => 4) fun j =>
            Synthesis.mux (Or.inr (Or.inl rfl)) (Or.inl ⟨_, rfl⟩)
              (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))
        have hEqBits : (fun j : Fin s => fun x => (resCur x).2 j) =
            (fun j : Fin s => fun x => if takeFn x then getTrial idx x j else (resRest x).2 j) := by
          funext j x
          dsimp only [resCur]
          rw [decodeBlockRej, hrest_step x, h0eq x]
          change (if takeFn x then (true, getTrial idx x) else resRest x).2 j = _
          cases takeFn x <;> simp
        rw [hEqBits]
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] using h
      exact (hPrev.trans (hOk.union hBits)).mono Set.Subset.rfl Set.Subset.rfl (by ring_nf; omega)
  have hT := hsyn T le_rfl
  let resT : BitString inLen → Bool × BitString s :=
    fun x => decodeBlockRej f T (getOk x) (getPref x) (getY x)
      (fun j => getTrial ⟨T - T + j.1, by omega⟩ x)
  let outFn : Fin (1 + s) → BooleanFunction inLen :=
    Fin.addCases (fun _ x => (resT x).1) (fun b x => (resT x).2 b)
  have hrange : Set.range outFn ⊆
      ({fun x => (resT x).1} ∪ Set.range fun b : Fin s => fun x => (resT x).2 b) := by
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left a => exact Or.inl (by simp [outFn])
    | right b => exact Or.inr ⟨b, by simp [outFn]⟩
  obtain ⟨rc, hcomp, hsize⟩ := (hT.mono Set.Subset.rfl hrange le_rfl).exists_circuit_outputs
  refine ⟨rc, hsize, fun okPrev pref y u => ?_⟩
  let x : BitString inLen :=
    Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => okPrev) pref) y) u
  have hok : getOk x = okPrev := by simp [x, getOk, Fin.append_left]
  have hpr : getPref x = pref := by funext i; simp [x, getPref, Fin.append_left, Fin.append_right]
  have hy : getY x = y := by funext i; simp [x, getY, Fin.append_left, Fin.append_right]
  have htr : (fun j : Fin T => getTrial j x) = unpackTrials T s u := by
    funext j b; simp only [x, getTrial, unpackTrials, Fin.append_right]
  funext i; rw [hcomp x]
  induction i using Fin.addCases <;> simp [outFn, resT, hok, hpr, hy, htr, f]

/-- Recursive multi-block rejection-sampling simulator distribution on the first `k ≤ m` blocks
of `G : OnlineBlockGen m ℓ`, returning `some r_{<k}` on success or `none` ($\bot$) on failure. -/
@[expose] noncomputable def OnlineBlockGen.rejSimPrefixPMF {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (T : ℕ) :
    (k : ℕ) → (hk : k ≤ m) → PrefixTuple ℓ k hk → PMF (Option (PrefixTuple G.randLen k hk))
  | 0, _, _ => PMF.pure (some fun j => j.elim0)
  | k + 1, hk, y =>
    (G.rejSimPrefixPMF T k (Nat.le_of_succ_le hk) (prefixInit hk y)).bind fun oPref =>
      match oPref with
      | none => PMF.pure none
      | some rPrev =>
        (PMF.uniformOfFintype (Fin T → BitString (G.randLen ⟨k, hk⟩))).map fun trials =>
          let res := decodeBlockRej (G.evalBlockStep ⟨k, hk⟩) T true rPrev (prefixLast hk y) trials
          if res.1 then some (prefixSnoc hk rPrev res.2) else none

theorem OnlineBlockGen.rejSimPrefixPMF_succ {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (T : ℕ) {k : ℕ} (hk : k + 1 ≤ m) (y : PrefixTuple ℓ (k + 1) hk) :
    G.rejSimPrefixPMF T (k + 1) hk y =
      (G.rejSimPrefixPMF T k (Nat.le_of_succ_le hk) (prefixInit hk y)).bind fun oPref =>
        match oPref with
        | none => PMF.pure none
        | some rPrev =>
          (PMF.uniformOfFintype (Fin T → BitString (G.randLen ⟨k, hk⟩))).map fun trials =>
            let res := decodeBlockRej (G.evalBlockStep ⟨k, hk⟩) T true rPrev (prefixLast hk y)
              trials
            if res.1 then some (prefixSnoc hk rPrev res.2) else none := rfl

/-- Full $m$-block rejection-sampling simulator distribution $\mathsf{S}^{\widetilde{G}, T}(y)$. -/
@[expose] noncomputable def OnlineBlockGen.rejSimPMF {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (T : ℕ) (y : BlockTuple ℓ) :
    PMF (Option (BlockTuple G.randLen)) :=
  (G.rejSimPrefixPMF T m le_rfl ((prefixFullEquiv ℓ).symm y)).map
    (Option.map (prefixFullEquiv G.randLen))

theorem OnlineBlockGen.rejSimPMF_eq {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (T : ℕ) (y : BlockTuple ℓ) :
    G.rejSimPMF T y =
      (G.rejSimPrefixPMF T m le_rfl ((prefixFullEquiv ℓ).symm y)).map
        (Option.map (prefixFullEquiv G.randLen)) := rfl

/-- **Explicit De Morgan circuit realization of Algorithm 1** (`algo:bounded`, `lem:bkl-reduction`):
for any online $m$-block generator `G` and trial count `T ≥ 1`, there is a failure-capable
randomized Boolean circuit realizing `G.rejSimPMF T` (on flattened bit-strings) with total cost
at most `10 * T * G.cost`. -/
theorem OnlineBlockGen.exists_rejSimCircuit {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) {T : ℕ} (hT : 1 ≤ T) :
    ∃ S : RandOptCircuit (prefixSum ℓ m le_rfl) (prefixSum G.randLen m le_rfl),
      S.cost ≤ 10 * T * G.cost ∧
      ∀ y : BlockTuple ℓ,
        S.evalOptPMF (flattenBlockEquiv ℓ y) =
          (G.rejSimPMF T y).map (Option.map (flattenBlockEquiv G.randLen)) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ Sk : RandOptCircuit (prefixSum ℓ k hk) (prefixSum G.randLen k hk),
        Sk.circuit.size ≤
          (∑ j : Fin k,
            (T * ((G.blockCircuit ⟨j.1, lt_of_lt_of_le j.2 hk⟩).size +
              6 * ℓ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ +
              4 * G.randLen ⟨j.1, lt_of_lt_of_le j.2 hk⟩ + 3) + 1)) + 1 ∧
        Sk.randLen = T * prefixSum G.randLen k hk ∧
        ∀ y : PrefixTuple ℓ k hk,
          Sk.evalOptPMF (flattenPrefixEquiv ℓ k hk y) =
            (G.rejSimPrefixPMF T k hk y).map
              (Option.map (flattenPrefixEquiv G.randLen k hk)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨c0, hc0, hsz0⟩ := (Synthesis.const (n := 0) true).exists_circuit
      refine ⟨⟨0, c0⟩, by simpa using hsz0, by simp [prefixSum], fun y => ?_⟩
      unfold RandOptCircuit.evalOptPMF RandCircuit.evalPMF OnlineBlockGen.rejSimPrefixPMF
      rw [RandCircuit.uniformOfFintype_bitString_zero, PMF.map_comp, PMF.pure_map, PMF.pure_map]
      congr 1
      simp only [Function.comp_apply, decodeOpt]
      have hval : c0.eval interpretation (Fin.append (flattenPrefixEquiv ℓ 0 _ y) Fin.elim0) 0 =
          true := by simpa using congrFun (hc0 _) 0
      change (if c0.eval interpretation (Fin.append (flattenPrefixEquiv ℓ 0 _ y) Fin.elim0) 0 = true
        then some _ else none) = some _
      rw [hval]; simp only [↓reduceIte]; exact congrArg some (funext fun i => i.elim0)
    | succ k ih =>
      intro hk
      have hk0 : k ≤ m := Nat.le_of_succ_le hk
      obtain ⟨Sk, hSk_size, hSk_rand, hSk_eval⟩ := ih hk0
      let idx : Fin m := ⟨k, hk⟩
      let pLen := prefixSum G.randLen k hk0
      let sLen := G.randLen idx
      let ℓLen := ℓ idx
      let ck : Circuit Boolean.signature (pLen + sLen) ℓLen := G.blockCircuit idx
      obtain ⟨rc, hrc_size, hrc_eval⟩ := exists_blockRejCircuit ck T
      let yPrevLen := prefixSum ℓ k hk0
      let totalIn := (yPrevLen + ℓLen) + (Sk.randLen + T * sLen)
      let feedSk : Fin (yPrevLen + Sk.randLen) → Fin totalIn :=
        Fin.addCases
          (fun i => Fin.castAdd (Sk.randLen + T * sLen) (Fin.castAdd ℓLen i))
          (fun j => Fin.natAdd (yPrevLen + ℓLen) (Fin.castAdd (T * sLen) j))
      let cSk : Circuit Boolean.signature totalIn (1 + pLen) := Sk.circuit.mapInputs feedSk
      let cYk : Circuit Boolean.signature totalIn ℓLen :=
        Circuit.wiring Boolean.signature
          (fun i => Fin.castAdd (Sk.randLen + T * sLen) (Fin.natAdd yPrevLen i))
      let cUk : Circuit Boolean.signature totalIn (T * sLen) :=
        Circuit.wiring Boolean.signature
          (fun i => Fin.natAdd (yPrevLen + ℓLen) (Fin.natAdd Sk.randLen i))
      let cStage : Circuit Boolean.signature totalIn ((1 + pLen) + ℓLen + T * sLen) :=
        (cSk.append cYk).append cUk
      let midLen := (1 + pLen) + ℓLen + T * sLen
      let cTail : Circuit Boolean.signature midLen (1 + (pLen + sLen)) :=
        let cKeepPref : Circuit Boolean.signature midLen pLen :=
          Circuit.wiring Boolean.signature
            (fun i => Fin.castAdd (T * sLen) (Fin.castAdd ℓLen (Fin.natAdd 1 i)))
        let cCombined : Circuit Boolean.signature midLen ((1 + sLen) + pLen) :=
          rc.append cKeepPref
        let reorder : Fin (1 + (pLen + sLen)) → Fin ((1 + sLen) + pLen) :=
          Fin.addCases
            (fun z => Fin.castAdd pLen (Fin.castAdd sLen z))
            (Fin.addCases
              (fun i => Fin.natAdd (1 + sLen) i)
              (fun j => Fin.castAdd pLen (Fin.natAdd 1 j)))
        cCombined.comapOutputs reorder
      let cFull : Circuit Boolean.signature totalIn (1 + (pLen + sLen)) :=
        cTail.comp cStage
      have hrand_eq : Sk.randLen + T * sLen = T * (pLen + sLen) := by
        rw [hSk_rand, Nat.mul_add]
      let Sk1 : RandOptCircuit (prefixSum ℓ (k + 1) hk) (prefixSum G.randLen (k + 1) hk) :=
        ⟨Sk.randLen + T * sLen, cFull⟩
      refine ⟨Sk1, ?_, hrand_eq, ?_⟩
      · have hsz : Sk1.circuit.size = Sk.circuit.size + rc.size := by
          simp [Sk1, cFull, cTail, cStage, cSk, cYk, cUk]
        rw [hsz, Fin.sum_univ_castSucc]
        exact (Nat.add_le_add hSk_size hrc_size).trans_eq (add_right_comm _ _ _)
      · intro y
        let eCoins : BitString Sk.randLen × BitString (T * sLen) ≃
            BitString (Sk.randLen + T * sLen) :=
          { toFun := fun p => Fin.append p.1 p.2
            invFun := fun u => (u ∘ Fin.castAdd _, u ∘ Fin.natAdd _)
            left_inv := fun ⟨u₁, u₂⟩ => by ext i <;> simp
            right_inv := fun u => by
              funext i
              induction i using Fin.addCases with
              | left a => simp
              | right b => simp }
        have hSk1_bind : Sk1.evalOptPMF (flattenPrefixEquiv ℓ (k + 1) hk y) =
            (Sk.evalPMF (flattenPrefixEquiv ℓ k hk0 (prefixInit hk y))).bind fun vPrev =>
              (PMF.uniformOfFintype (Fin T → BitString sLen)).map fun trials =>
                let okPrev := vPrev 0
                let prefBits : BitString pLen := fun i => vPrev (Fin.natAdd 1 i)
                let res := decodeBlockRej (fun pr ri => ck.eval interpretation (Fin.append pr ri)) T
                  okPrev prefBits (prefixLast hk y) trials
                if res.1 then some (Fin.append prefBits res.2) else none := by
          unfold RandOptCircuit.evalOptPMF RandCircuit.evalPMF
          rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv eCoins, PMF.map_comp,
            PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
            PMF.bind_map]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun uPrev _ => ?_
          rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (trialsEquiv T sLen),
            PMF.map_comp, PMF.map_comp]
          refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin T → BitString sLen))) ?_
          funext trials
          set xAll : BitString totalIn :=
            Fin.append (flattenPrefixEquiv ℓ (k + 1) hk y)
              (eCoins (uPrev, trialsEquiv T sLen trials))
          have hcSk_val : cSk.eval interpretation xAll =
              Sk.circuit.eval interpretation
                (Fin.append (flattenPrefixEquiv ℓ k hk0 (prefixInit hk y)) uPrev) := by
            dsimp only [cSk]
            rw [Circuit.eval_mapInputs]
            congr 1
            funext j
            induction j using Fin.addCases with
            | left a =>
              simp [xAll, feedSk, flattenPrefixEquiv_succ_apply, Fin.append_left,
                yPrevLen, ℓLen, idx]
            | right b =>
              simp only [xAll, feedSk, eCoins, yPrevLen, ℓLen, idx, Function.comp_apply,
                Fin.addCases_right, Equiv.coe_fn_mk, Fin.append_right]
              change Fin.append (flattenPrefixEquiv ℓ (k + 1) hk y)
                (Fin.append uPrev (trialsEquiv T sLen trials))
                (Fin.natAdd (prefixSum ℓ (k + 1) hk) (Fin.castAdd (T * sLen) b)) = uPrev b
              rw [Fin.append_right, Fin.append_left]
          have hcYk_val : cYk.eval interpretation xAll = prefixLast hk y := by
            funext i
            dsimp only [cYk]
            rw [Circuit.eval_wiring]
            simp [xAll, flattenPrefixEquiv_succ_apply, yPrevLen, ℓLen, idx]
          have hcUk_val : cUk.eval interpretation xAll = trialsEquiv T sLen trials := by
            funext i
            dsimp only [cUk]
            rw [Circuit.eval_wiring]
            simp only [xAll, eCoins, yPrevLen, ℓLen, idx, Function.comp_apply, Equiv.coe_fn_mk]
            change Fin.append (flattenPrefixEquiv ℓ (k + 1) hk y)
              (Fin.append uPrev (trialsEquiv T sLen trials))
              (Fin.natAdd (prefixSum ℓ (k + 1) hk) (Fin.natAdd Sk.randLen i)) = _
            rw [Fin.append_right, Fin.append_right]
          set vPrev := Sk.circuit.eval interpretation
            (Fin.append (flattenPrefixEquiv ℓ k hk0 (prefixInit hk y)) uPrev)
          set stageOut := Fin.append (Fin.append (cSk.eval interpretation xAll)
            (cYk.eval interpretation xAll)) (cUk.eval interpretation xAll)
          have hrc_in : stageOut =
              Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => vPrev 0)
                (fun i => vPrev (Fin.natAdd 1 i))) (prefixLast hk y))
                (trialsEquiv T sLen trials) := by
            dsimp only [stageOut]; rw [hcSk_val, hcYk_val, hcUk_val]
            funext i
            induction i using Fin.addCases with
            | left i1 =>
              induction i1 using Fin.addCases with
              | left i2 =>
                induction i2 using Fin.addCases with
                | left z =>
                  obtain rfl : z = 0 := Subsingleton.elim z 0
                  simp only [ℓLen, idx, Fin.append_left]; rfl
                | right i3 => simp only [ℓLen, idx, Fin.append_left, Fin.append_right]
              | right i2 =>
                simp only [ℓLen, idx, Fin.append_left, Fin.append_right]
                exact (Fin.append_right _ (prefixLast hk y) i2).symm
            | right i1 =>
              simp only [ℓLen, idx, Fin.append_right]
              exact (Fin.append_right _ ((trialsEquiv T sLen) trials) i1).symm
          set res := decodeBlockRej (fun pr ri => ck.eval interpretation (Fin.append pr ri)) T
            (vPrev 0) (fun i => vPrev (Fin.natAdd 1 i)) (prefixLast hk y) trials
          have hrc_out :
              rc.eval interpretation stageOut = Fin.append (fun _ : Fin 1 => res.1) res.2 := by
            rw [hrc_in]
            have hunp : unpackTrials T sLen (trialsEquiv T sLen trials) = trials :=
              (trialsEquiv T sLen).left_inv trials
            simpa [res, hunp] using
              hrc_eval (vPrev 0) (fun i => vPrev (Fin.natAdd 1 i)) (prefixLast hk y)
                (trialsEquiv T sLen trials)
          change decodeOpt (cFull.eval interpretation xAll) = _
          simp only [cFull, cTail, cStage, decodeOpt, Circuit.eval_comp,
            Circuit.eval_comapOutputs, Circuit.eval_append, Function.comp_apply]
          have hbit0 : (Fin.append (rc.eval interpretation stageOut)
              ((Circuit.wiring Boolean.signature (fun i : Fin pLen =>
                Fin.castAdd (T * sLen) (Fin.castAdd ℓLen (Fin.natAdd 1 i)))).eval
                interpretation stageOut))
              (Fin.addCases (fun z => Fin.castAdd pLen (Fin.castAdd sLen z))
                (Fin.addCases (fun i => Fin.natAdd (1 + sLen) i)
                  (fun j => Fin.castAdd pLen (Fin.natAdd 1 j))) (0 : Fin (1 + (pLen + sLen)))) =
              res.1 := by
            rw [hrc_out]
            change Fin.append (Fin.append (fun _ : Fin 1 => res.1) res.2) _
              (Fin.castAdd pLen (Fin.castAdd sLen (0 : Fin 1))) = res.1
            simp [Fin.append_left]
          rw [hbit0]
          split_ifs with hres
          · congr 1; funext i; rw [hrc_out]
            induction i using Fin.addCases with
            | left a =>
              rw [Fin.addCases_right, Fin.addCases_left, Fin.append_right, Circuit.eval_wiring]
              dsimp only [stageOut, Function.comp_apply]
              rw [Fin.append_left, Fin.append_left, Fin.append_left, hcSk_val]
            | right b => simp only [Fin.addCases_right, Fin.append_left, Fin.append_right]; rfl
          · rfl
        rw [hSk1_bind]
        rw [OnlineBlockGen.rejSimPrefixPMF, PMF.map_bind]
        have hstep_eq :
            (Sk.evalPMF (flattenPrefixEquiv ℓ k hk0 (prefixInit hk y))).bind (fun vPrev =>
              (PMF.uniformOfFintype (Fin T → BitString sLen)).map fun trials =>
                let res := decodeBlockRej (fun pr ri => ck.eval interpretation (Fin.append pr ri)) T
                  (vPrev 0) (fun i => vPrev (Fin.natAdd 1 i)) (prefixLast hk y) trials
                if res.1 then some (Fin.append (fun i => vPrev (Fin.natAdd 1 i)) res.2) else none) =
            (Sk.evalOptPMF (flattenPrefixEquiv ℓ k hk0 (prefixInit hk y))).bind fun oBits =>
              match oBits with
              | none => PMF.pure none
              | some prefBits =>
                (PMF.uniformOfFintype (Fin T → BitString sLen)).map fun trials =>
                  let res := decodeBlockRej
                    (fun pr ri => ck.eval interpretation (Fin.append pr ri)) T
                    true prefBits (prefixLast hk y) trials
                  if res.1 then some (Fin.append prefBits res.2) else none := by
          rw [RandOptCircuit.evalOptPMF, PMF.bind_map]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun vPrev _ => ?_
          dsimp only [Function.comp_apply, decodeOpt]
          cases hv0 : vPrev 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hconst : (fun trials : Fin T → BitString sLen =>
                let res := decodeBlockRej (fun pr ri => ck.eval interpretation (Fin.append pr ri)) T
                  false (fun i => vPrev (Fin.natAdd 1 i)) (prefixLast hk y) trials
                if res.1 then some (Fin.append (fun i => vPrev (Fin.natAdd 1 i)) res.2) else none) =
                fun _ => none := by
              funext trials
              simp [decodeBlockRej_false]
            rw [hconst]
            exact PMF.map_const _ none
          · simp only [↓reduceIte]
            rfl
        rw [hstep_eq, hSk_eval, PMF.bind_map]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun oPref _ => ?_
        cases oPref with
        | none =>
          simp only [Function.comp_apply, Option.map_none, PMF.pure_map]
          rfl
        | some rPrev =>
          simp only [Function.comp_apply, Option.map_some, PMF.map_comp]
          refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin T → BitString sLen))) ?_
          funext trials
          have hdec_eq :
              decodeBlockRej (fun pr ri => ck.eval interpretation (Fin.append pr ri)) T true
                (flattenPrefixEquiv G.randLen k hk0 rPrev) (prefixLast hk y) trials =
              decodeBlockRej (G.evalBlockStep idx) T true rPrev (prefixLast hk y) trials := by
            have hfeq : ∀ ri : BitString sLen,
                ck.eval interpretation (Fin.append (flattenPrefixEquiv G.randLen k hk0 rPrev) ri) =
                G.evalBlockStep idx rPrev ri := by
              intro ri
              simp only [OnlineBlockGen.evalBlockStep, OnlineBlockGen.evalBlock, ck, idx,
                flattenPrefixEquiv_succ_apply, prefixInit_prefixSnoc, prefixLast_prefixSnoc]
              rfl
            have hgen : ∀ (n : ℕ) (tr : Fin n → BitString sLen),
                decodeBlockRej (fun pr ri => ck.eval interpretation (Fin.append pr ri)) n true
                  (flattenPrefixEquiv G.randLen k hk0 rPrev) (prefixLast hk y) tr =
                decodeBlockRej (G.evalBlockStep idx) n true rPrev (prefixLast hk y) tr := by
              intro n
              induction n with
              | zero => intro _; rfl
              | succ n ihn =>
                intro tr
                simp only [decodeBlockRej, hfeq]
                split_ifs
                · rfl
                · exact ihn (tr ∘ Fin.succ)
            exact hgen T trials
          simp only [Function.comp_apply, hdec_eq]
          split_ifs with hres
          · simp only [Option.map_some, flattenPrefixEquiv_succ_apply, idx,
              prefixInit_prefixSnoc, prefixLast_prefixSnoc]
            rfl
          · rfl
  obtain ⟨Sm, hSm_size, hSm_rand, hSm_eval⟩ := hpref m le_rfl
  refine ⟨Sm, ?_, fun y => ?_⟩
  · have hcost_G : G.cost = (∑ j : Fin m, (G.blockCircuit j).size) +
        (∑ j : Fin m, G.randLen j) + (∑ j : Fin m, ℓ j) + m + 1 := by
      simp [OnlineBlockGen.cost, Finset.sum_add_distrib]
    have hsum_size :
        (∑ j : Fin m, (T * ((G.blockCircuit j).size + 6 * ℓ j + 4 * G.randLen j + 3) + 1)) =
        T * ((∑ j : Fin m, (G.blockCircuit j).size) + 6 * (∑ j : Fin m, ℓ j) +
            4 * (∑ j : Fin m, G.randLen j) + 3 * m) + m := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]; ring
    have hps := prefixSum_eq_sum G.randLen m le_rfl
    rw [hsum_size] at hSm_size
    set A := ∑ j : Fin m, (G.blockCircuit j).size
    set B := ∑ j : Fin m, G.randLen j
    set C := ∑ j : Fin m, ℓ j
    have hle1 : T * (A + 6 * C + 4 * B + 3 * m) ≤ 6 * T * (A + B + C + m) :=
      (Nat.mul_le_mul_left T (by omega : A + 6 * C + 4 * B + 3 * m ≤
        6 * (A + B + C + m))).trans_eq (by ring)
    have hle2 : m ≤ T * m := Nat.le_mul_of_pos_left m hT
    have hle3 : B ≤ T * B := Nat.le_mul_of_pos_left B hT
    have hrand_B : Sm.randLen = T * B := by rw [hSm_rand, hps]
    have h4B : T * m + T * B + T * B ≤ 4 * T * (A + B + C + m) := by
      have hm : T * m ≤ T * (A + B + C + m) := Nat.mul_le_mul_left T (by omega)
      have hB : T * B ≤ T * (A + B + C + m) := Nat.mul_le_mul_left T (by omega)
      have h4 : 4 * T * (A + B + C + m) = 4 * (T * (A + B + C + m)) := by ring
      omega
    have h10 : 10 * T * (A + B + C + m) =
        6 * T * (A + B + C + m) + 4 * T * (A + B + C + m) := by ring
    calc Sm.cost
        = Sm.circuit.size + Sm.randLen + (1 + prefixSum G.randLen m le_rfl) + 1 := rfl
      _ ≤ 10 * T * (A + B + C + m) + 10 * T := by omega
      _ = 10 * T * G.cost := by rw [hcost_G]; ring
  · rw [flattenBlockEquiv, Equiv.trans_apply, hSm_eval, OnlineBlockGen.rejSimPMF, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)

end Papers.arxiv_1902_11202
