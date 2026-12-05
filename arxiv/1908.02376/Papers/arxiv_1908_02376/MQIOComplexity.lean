module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee, "Quantile
   Inverse Optimization: Improving Stability in Inverse Linear Programming", arXiv:1908.02376
   (v2), https://arxiv.org/abs/1908.02376, DOI: https://doi.org/10.1287/opre.2021.2143. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02376.Complexity

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of `MQIO` Decision (Proposition 6, Part 2)

Formalizes the decision version of `MQIO(K, τ, θ)` (Proposition 6, `prop:np-hard`,
`main.tex:808–839`) from Zahed Shahmoradi and Taewoo Lee, *Quantile Inverse Optimization:
Improving Stability in Inverse Linear Programming* (`arXiv:1908.02376v2`,
`DOI:10.1287/opre.2021.2143`):

- Rational decision carrier `MQIODecisionInstance`, decision language `mqioDecisionLanguage`,
  and injective finite-alphabet encoding `encodeMQIODecision`.
- Faithful polynomial-time reduction `msiToMQIODecision` onto `[0, 2]^N` with `ℓ = ∞`, `τ = 1/2`,
  `θ = κ/Q`, `M₁ = 3`, `M₂ = 2`, verification of `IsRegularForwardLP`, `IsValidBigM1`,
  `IsValidBigM2` (`msiToMQIODecision_regular_and_validBigM`), reduction equivalence
  (`msiToMQIODecision_mem_iff`), and unconditional `mqioDecisionLanguage_isNPHard` under standard
  Lean axioms.

## Main declarations

- `Papers.arxiv_1908_02376.MQIODecisionInstance`,
  `Papers.arxiv_1908_02376.encodeMQIODecision`,
  `Papers.arxiv_1908_02376.encodeMQIODecision_injective`,
  `Papers.arxiv_1908_02376.mqioDecisionLanguage`.
- `Papers.arxiv_1908_02376.msiToMQIODecision`,
  `Papers.arxiv_1908_02376.msiToMQIODecision_regular_and_validBigM`,
  `Papers.arxiv_1908_02376.msiToMQIODecision_mem_iff`,
  `Papers.arxiv_1908_02376.computableInPolyTime_msiToMQIODecision`,
  `Papers.arxiv_1908_02376.polyTimeManyOneReducible_msi_mqioDecision`,
  `Papers.arxiv_1908_02376.polyTimeManyOneReducible_threeSAT_mqioDecision`,
  `Papers.arxiv_1908_02376.mqioDecisionLanguage_isNPHard`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`):
  - Proposition 6 (`prop:np-hard`, L808–810, proof L814–839).

## Formalization notes

Proves Proposition 6 unconditionally via a direct polynomial-time Karp reduction
`MSI ≤_m^p MQIO_decision` (replacing the reversed reduction sketch in `main.tex:814–839`);
see `README.md`.
-/

public section

namespace Papers.arxiv_1908_02376

open Computability

/-! ### Local polynomial-time and encoding helpers -/

section LocalPolyHelpers

private lemma unaryUnit_inj : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa using congrArg List.length h

private lemma encodeProdList_inj' {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : ea a₁ = ea a₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have hb : eb b₁ = eb b₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (hea ha) (heb hb)

private lemma getElem?_flatMap_const' {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const' hf as k j hj

private lemma of_ea_eq' {α α' β αΓ βΓ : Type} {ea : α → List αΓ} {ea' : α' → List αΓ}
    {eb : β → List βΓ} {f : α → α'} {g : α' → β}
    (hg : ComputableInPolyTime ea' eb g) (heq : ∀ x, ea x = ea' (f x)) :
    ComputableInPolyTime ea eb (fun x ↦ g (f x)) := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (f a) }⟩

section Combinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma of_comp_encode' {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hg : ComputableInPolyTime ea ec g) (heq : ∀ x, eb (f x) = ec (g x)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

end Combinators

end LocalPolyHelpers
section MQIODecisionSection

open scoped Matrix
open LinearProgramming

/-- Canonical rational decision instance for `MQIO(K, τ, θ)` (`prop:np-hard`, `main.tex:808–839`,
with `ℓ = ∞` and integer Big-`M` constants `M₁, M₂`). -/
@[ext]
structure MQIODecisionInstance where
  /-- Ambient decision-variable dimension `n`. -/
  numVars : ℕ
  /-- Number of linear inequality constraints `m`. -/
  numCons : ℕ
  /-- Number of observed forward solutions `K`. -/
  numPts : ℕ
  /-- Rational constraint matrix `A`. -/
  A : Matrix (Fin numCons) (Fin numVars) ℚ
  /-- Rational right-hand side vector `b`. -/
  b : Fin numCons → ℚ
  /-- Observed rational data points `xhat^k`. -/
  xhat : Fin numPts → Fin numVars → ℚ
  /-- Numerator of the radius tolerance `τ = tauNum / tauDen`. -/
  tauNum : ℕ
  /-- Denominator of the radius tolerance `τ = tauNum / tauDen`. -/
  tauDen : ℕ
  /-- Numerator of the quantile threshold `θ = thetaNum / thetaDen`. -/
  thetaNum : ℕ
  /-- Denominator of the quantile threshold `θ = thetaNum / thetaDen`. -/
  thetaDen : ℕ
  /-- Big-`M₁` constant for complementary-slackness constraints. -/
  M1 : ℕ
  /-- Big-`M₂` constant for outlier-indicator radius constraints. -/
  M2 : ℕ
  /-- Lower-bound threshold on `∑ i, v i`. -/
  target : ℕ

/-- Tuple type for the scalar header parameters of an `MQIODecisionInstance`. -/
abbrev MQIOHdrType : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)

/-- Finite tape alphabet for the `MQIODecisionInstance` header encoder. -/
abbrev MQIOHdrAlph : Type :=
  (((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))) ⊕ (Unit ⊕ Unit)

/-- Finite alphabet for `encodeMQIODecision`. -/
abbrev MQIODecisionAlphabet : Type := MQIOHdrAlph ⊕ (Bool ⊕ (Bool ⊕ Bool))

/-- Extract the nested scalar header tuple from an `MQIODecisionInstance`. -/
def mqioHdr (P : MQIODecisionInstance) : MQIOHdrType :=
  ((((P.numVars, P.numCons), (P.numPts, P.target)),
    ((P.tauNum, P.tauDen), (P.thetaNum, P.thetaDen))), (P.M1, P.M2))

/-- Polynomial-time computable injective encoder for `MQIOHdrType`. -/
noncomputable def encMQIOHdr : MQIOHdrType → List MQIOHdrAlph :=
  encodeProdList
    (encodeProdList
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (encodeProdList unaryUnit unaryUnit))
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (encodeProdList unaryUnit unaryUnit)))
    (encodeProdList unaryUnit unaryUnit)

private lemma encMQIOHdr_inj : Function.Injective encMQIOHdr :=
  encodeProdList_inj'
    (encodeProdList_inj'
      (encodeProdList_inj' (encodeProdList_inj' unaryUnit_inj unaryUnit_inj)
        (encodeProdList_inj' unaryUnit_inj unaryUnit_inj))
      (encodeProdList_inj' (encodeProdList_inj' unaryUnit_inj unaryUnit_inj)
        (encodeProdList_inj' unaryUnit_inj unaryUnit_inj)))
    (encodeProdList_inj' unaryUnit_inj unaryUnit_inj)

private def encUnaryBool (k : ℕ) : List Bool := List.replicate k true ++ [false]

private lemma encUnaryBool_append_inj : ∀ {a b : ℕ} {l₁ l₂ : List Bool},
    encUnaryBool a ++ l₁ = encUnaryBool b ++ l₂ → a = b ∧ l₁ = l₂
  | 0, 0, _, _, h => by simpa [encUnaryBool] using h
  | 0, _ + 1, _, _, h => by simp [encUnaryBool, List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [encUnaryBool, List.replicate_succ] at h
  | a + 1, b + 1, l₁, l₂, h => by
    simp only [encUnaryBool, List.replicate_succ, List.cons_append, List.cons.injEq,
      true_and] at h
    obtain ⟨hab, hl⟩ := encUnaryBool_append_inj h
    exact ⟨congrArg Nat.succ hab, hl⟩

private lemma flatMap_encUnaryBool_inj : ∀ {L₁ L₂ : List ℕ},
    L₁.flatMap encUnaryBool = L₂.flatMap encUnaryBool → L₁ = L₂
  | [], [], _ => rfl
  | [], _ :: _, h => by
    have hl := congrArg List.length h
    simp [encUnaryBool] at hl
  | _ :: _, [], h => by
    have hl := congrArg List.length h
    simp [encUnaryBool] at hl
  | a :: L₁, b :: L₂, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨hab, hl⟩ := encUnaryBool_append_inj h
    subst hab
    exact congrArg (a :: ·) (flatMap_encUnaryBool_inj hl)

private lemma rat_eq_of_sign_num_den {q₁ q₂ : ℚ}
    (hs : decide (q₁ < 0) = decide (q₂ < 0))
    (hn : q₁.num.natAbs = q₂.num.natAbs) (hd : q₁.den = q₂.den) : q₁ = q₂ := by
  have hlt : q₁ < 0 ↔ q₂ < 0 := by simpa using congrArg (· = true) hs
  have h1s : q₁.num < 0 ↔ q₁ < 0 := by
    rw [← Rat.num_div_den q₁]
    have hden : (0 : ℚ) < q₁.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q₁.den_nz)
    simp [div_lt_iff₀ hden]
  have h2s : q₂.num < 0 ↔ q₂ < 0 := by
    rw [← Rat.num_div_den q₂]
    have hden : (0 : ℚ) < q₂.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q₂.den_nz)
    simp [div_lt_iff₀ hden]
  have hnum : q₁.num = q₂.num := by
    by_cases h1 : q₁ < 0
    · have h2 : q₂ < 0 := hlt.mp h1
      have hn1 : q₁.num < 0 := h1s.mpr h1
      have hn2 : q₂.num < 0 := h2s.mpr h2
      omega
    · have h2 : ¬q₂ < 0 := fun h ↦ h1 (hlt.mpr h)
      have hn1 : 0 ≤ q₁.num := not_lt.mp (fun h ↦ h1 (h1s.mp h))
      have hn2 : 0 ≤ q₂.num := not_lt.mp (fun h ↦ h2 (h2s.mp h))
      omega
  exact Rat.ext hnum hd

private def mqioAEntries (P : MQIODecisionInstance) : List ℚ :=
  (List.finRange P.numCons).flatMap fun i ↦ (List.finRange P.numVars).map fun j ↦ P.A i j

private def mqiobEntries (P : MQIODecisionInstance) : List ℚ :=
  (List.finRange P.numCons).map P.b

private def mqioXEntries (P : MQIODecisionInstance) : List ℚ :=
  (List.finRange P.numPts).flatMap fun k ↦ (List.finRange P.numVars).map fun j ↦ P.xhat k j

private def mqioEntries (P : MQIODecisionInstance) : List ℚ :=
  mqioAEntries P ++ mqiobEntries P ++ mqioXEntries P

/-- Sign bits `decide (q < 0)` of the concatenated matrix, RHS, and data entries. -/
def mqioEntrySigns (P : MQIODecisionInstance) : List Bool :=
  (mqioEntries P).map fun q ↦ decide (q < 0)

/-- Unary-encoded numerator magnitudes of the concatenated rational entries. -/
def mqioEntryNums (P : MQIODecisionInstance) : List Bool :=
  (mqioEntries P).flatMap fun q ↦ encUnaryBool q.num.natAbs

/-- Unary-encoded positive denominators of the concatenated rational entries. -/
def mqioEntryDens (P : MQIODecisionInstance) : List Bool :=
  (mqioEntries P).flatMap fun q ↦ encUnaryBool q.den

/-- Product-list encoder for `(signs, (nums, dens))` payloads of `MQIODecisionInstance`. -/
noncomputable def encMQIOPayload :
    List Bool × (List Bool × List Bool) → List (Bool ⊕ (Bool ⊕ Bool)) :=
  encodeProdList (id : List Bool → List Bool)
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))

private lemma encMQIOPayload_inj : Function.Injective encMQIOPayload :=
  encodeProdList_inj' Function.injective_id
    (encodeProdList_inj' Function.injective_id Function.injective_id)

/-- Canonical finite-alphabet encoding of `MQIODecisionInstance`. -/
@[expose] noncomputable def encodeMQIODecision (P : MQIODecisionInstance) :
    List MQIODecisionAlphabet :=
  encodeProdList encMQIOHdr encMQIOPayload
    (mqioHdr P, (mqioEntrySigns P, (mqioEntryNums P, mqioEntryDens P)))

lemma encodeMQIODecision_def (P : MQIODecisionInstance) :
    encodeMQIODecision P = encodeProdList encMQIOHdr encMQIOPayload
      (mqioHdr P, (mqioEntrySigns P, (mqioEntryNums P, mqioEntryDens P))) := rfl

private lemma list_eq_of_append_length_eq {α : Type*} {a₁ a₂ b₁ b₂ : List α}
    (hlen : a₁.length = a₂.length) (happ : a₁ ++ b₁ = a₂ ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    have ht := congrArg (List.take a₁.length) happ
    simpa [List.take_left, hlen] using ht
  subst ha
  exact ⟨rfl, List.append_cancel_left happ⟩

/-- `encodeMQIODecision` is injective on `MQIODecisionInstance`. -/
theorem encodeMQIODecision_injective : Function.Injective encodeMQIODecision := by
  intro P₁ P₂ h
  have hp := encodeProdList_inj' encMQIOHdr_inj encMQIOPayload_inj h
  rcases P₁ with ⟨n₁, m₁, K₁, A₁, b₁, x₁, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩
  rcases P₂ with ⟨n₂, m₂, K₂, A₂, b₂, x₂, tn₂, td₂, thn₂, thd₂, M1₂, M2₂, tg₂⟩
  have hhdr : ((((n₁, m₁), (K₁, tg₁)), ((tn₁, td₁), (thn₁, thd₁))), (M1₁, M2₁)) =
      ((((n₂, m₂), (K₂, tg₂)), ((tn₂, td₂), (thn₂, thd₂))), (M1₂, M2₂)) :=
    congrArg Prod.fst hp
  rcases hhdr with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩
  have hpay := congrArg Prod.snd hp
  have hsgn : mqioEntrySigns ⟨n₁, m₁, K₁, A₁, b₁, x₁, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩ =
      mqioEntrySigns ⟨n₁, m₁, K₁, A₂, b₂, x₂, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩ :=
    congrArg Prod.fst hpay
  have hnum : mqioEntryNums ⟨n₁, m₁, K₁, A₁, b₁, x₁, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩ =
      mqioEntryNums ⟨n₁, m₁, K₁, A₂, b₂, x₂, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩ :=
    congrArg (fun p ↦ p.2.1) hpay
  have hden : mqioEntryDens ⟨n₁, m₁, K₁, A₁, b₁, x₁, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩ =
      mqioEntryDens ⟨n₁, m₁, K₁, A₂, b₂, x₂, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩ :=
    congrArg (fun p ↦ p.2.2) hpay
  let P₁' : MQIODecisionInstance :=
    ⟨n₁, m₁, K₁, A₁, b₁, x₁, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩
  let P₂' : MQIODecisionInstance :=
    ⟨n₁, m₁, K₁, A₂, b₂, x₂, tn₁, td₁, thn₁, thd₁, M1₁, M2₁, tg₁⟩
  have hnumList : (mqioEntries P₁').map (fun q ↦ q.num.natAbs) =
      (mqioEntries P₂').map (fun q ↦ q.num.natAbs) := by
    apply flatMap_encUnaryBool_inj
    simpa [mqioEntryNums, List.flatMap_map] using hnum
  have hdenList : (mqioEntries P₁').map (fun q ↦ q.den) =
      (mqioEntries P₂').map (fun q ↦ q.den) := by
    apply flatMap_encUnaryBool_inj
    simpa [mqioEntryDens, List.flatMap_map] using hden
  have hlenE : (mqioEntries P₁').length = (mqioEntries P₂').length := by
    simpa [mqioEntrySigns] using congrArg List.length hsgn
  have hentries : mqioEntries P₁' = mqioEntries P₂' := by
    refine List.ext_getElem hlenE fun idx h1 h2 ↦ ?_
    have hs : decide ((mqioEntries P₁')[idx] < 0) = decide ((mqioEntries P₂')[idx] < 0) := by
      have hs0 := congrArg (fun L : List Bool ↦ L[idx]?) hsgn
      change (mqioEntrySigns P₁')[idx]? = (mqioEntrySigns P₂')[idx]? at hs0
      simp only [mqioEntrySigns, List.getElem?_map] at hs0
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hs0
      exact Option.some.inj hs0
    have hn : (mqioEntries P₁')[idx].num.natAbs = (mqioEntries P₂')[idx].num.natAbs := by
      have hn0 := congrArg (fun L : List ℕ ↦ L[idx]?) hnumList
      change ((mqioEntries P₁').map fun q ↦ q.num.natAbs)[idx]? =
        ((mqioEntries P₂').map fun q ↦ q.num.natAbs)[idx]? at hn0
      simp only [List.getElem?_map] at hn0
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hn0
      exact Option.some.inj hn0
    have hd : (mqioEntries P₁')[idx].den = (mqioEntries P₂')[idx].den := by
      have hd0 := congrArg (fun L : List ℕ ↦ L[idx]?) hdenList
      change ((mqioEntries P₁').map fun q ↦ q.den)[idx]? =
        ((mqioEntries P₂').map fun q ↦ q.den)[idx]? at hd0
      simp only [List.getElem?_map] at hd0
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hd0
      exact Option.some.inj hd0
    exact rat_eq_of_sign_num_den hs hn hd
  have hlenA : (mqioAEntries P₁').length = (mqioAEntries P₂').length := by
    simp [mqioAEntries, P₁', P₂']
  have hlenb : (mqiobEntries P₁').length = (mqiobEntries P₂').length := by
    simp [mqiobEntries, P₁', P₂']
  have hAx := list_eq_of_append_length_eq hlenA (by
    simpa [mqioEntries, List.append_assoc] using hentries)
  have hbX := list_eq_of_append_length_eq hlenb hAx.2
  have hA : A₁ = A₂ := by
    ext i j
    have hg := congrArg (fun L : List ℚ ↦ L[i.1 * n₁ + j.1]?) hAx.1
    dsimp only [mqioAEntries, P₁', P₂'] at hg
    rw [getElem?_flatMap_const' (m := n₁) (fun _ ↦ by simp) _ i.1 j.1 j.2,
        getElem?_flatMap_const' (m := n₁) (fun _ ↦ by simp) _ i.1 j.1 j.2] at hg
    simpa [i.2, j.2, Fin.cast_mk, Fin.eta] using hg
  have hb : b₁ = b₂ := by
    ext i
    have hg := congrArg (fun L : List ℚ ↦ L[i.1]?) hbX.1
    dsimp only [mqiobEntries, P₁', P₂'] at hg
    simpa [i.2, Fin.cast_mk, Fin.eta] using hg
  have hx : x₁ = x₂ := by
    ext k j
    have hg := congrArg (fun L : List ℚ ↦ L[k.1 * n₁ + j.1]?) hbX.2
    dsimp only [mqioXEntries, P₁', P₂'] at hg
    rw [getElem?_flatMap_const' (m := n₁) (fun _ ↦ by simp) _ k.1 j.1 j.2,
        getElem?_flatMap_const' (m := n₁) (fun _ ↦ by simp) _ k.1 j.1 j.2] at hg
    simpa [k.2, j.2, Fin.cast_mk, Fin.eta] using hg
  subst hA; subst hb; subst hx; rfl

/-- Decision version of `MQIO(K, τ, θ)` (`ℓ = ∞`) on rational regular instances: whether
there exists a feasible MIP solution `(v, u, eps)` with `target ≤ ∑ i, v i`. -/
@[expose] def mqioDecisionLanguage : Set MQIODecisionInstance :=
  {P | 0 < P.numCons ∧ 0 < P.numVars ∧ 0 < P.numPts ∧
    0 < P.tauDen ∧ 0 < P.thetaNum ∧ P.thetaNum ≤ P.thetaDen ∧
    let A : Matrix (Fin P.numCons) (Fin P.numVars) ℝ := Matrix.of fun i j ↦ (P.A i j : ℝ)
    let b : Fin P.numCons → ℝ := fun i ↦ (P.b i : ℝ)
    let xhat : Fin P.numPts → Fin P.numVars → ℝ := fun k j ↦ (P.xhat k j : ℝ)
    let τ : ℝ := (P.tauNum : ℝ) / (P.tauDen : ℝ)
    let θ : ℝ := (P.thetaNum : ℝ) / (P.thetaDen : ℝ)
    IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b (P.M1 : ℝ) ∧
    IsValidBigM2 ⊤ A b xhat τ (P.M2 : ℝ) ∧
    ∃ (v : Fin P.numCons → ℝ) (u : Fin P.numPts → ℝ) (eps : Fin P.numPts → Fin P.numVars → ℝ),
      IsIOMipFeasible ⊤ A b xhat τ θ (P.M1 : ℝ) (P.M2 : ℝ) v u eps ∧
      (P.target : ℝ) ≤ ∑ i : Fin P.numCons, v i}

lemma mqioDecisionLanguage_def :
    mqioDecisionLanguage =
      {P : MQIODecisionInstance | 0 < P.numCons ∧ 0 < P.numVars ∧ 0 < P.numPts ∧
        0 < P.tauDen ∧ 0 < P.thetaNum ∧ P.thetaNum ≤ P.thetaDen ∧
        let A : Matrix (Fin P.numCons) (Fin P.numVars) ℝ := Matrix.of fun i j ↦ (P.A i j : ℝ)
        let b : Fin P.numCons → ℝ := fun i ↦ (P.b i : ℝ)
        let xhat : Fin P.numPts → Fin P.numVars → ℝ := fun k j ↦ (P.xhat k j : ℝ)
        let τ : ℝ := (P.tauNum : ℝ) / (P.tauDen : ℝ)
        let θ : ℝ := (P.thetaNum : ℝ) / (P.thetaDen : ℝ)
        IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b (P.M1 : ℝ) ∧
        IsValidBigM2 ⊤ A b xhat τ (P.M2 : ℝ) ∧
        ∃ (v : Fin P.numCons → ℝ) (u : Fin P.numPts → ℝ) (eps : Fin P.numPts → Fin P.numVars → ℝ),
          IsIOMipFeasible ⊤ A b xhat τ θ (P.M1 : ℝ) (P.M2 : ℝ) v u eps ∧
          (P.target : ℝ) ≤ ∑ i : Fin P.numCons, v i} := rfl

private def trivBoxMQIO (targ : ℕ) : MQIODecisionInstance :=
  { numVars := 1
    numCons := 2
    numPts := 1
    A := Matrix.of fun i _ ↦ if i.1 < 1 then 1 else -1
    b := fun i ↦ if i.1 < 1 then 0 else -2
    xhat := 0
    tauNum := 1
    tauDen := 2
    thetaNum := 1
    thetaDen := 1
    M1 := 3
    M2 := 2
    target := targ }

private noncomputable def nonTrivBoxMQIO (I : MSIInstance) : MQIODecisionInstance :=
  { numVars := I.numElems
    numCons := 2 * I.numElems
    numPts := I.numSets
    A := Matrix.of fun i j ↦
      if i.1 < I.numElems then (if i.1 = j.1 then 1 else 0)
      else (if i.1 - I.numElems = j.1 then -1 else 0)
    b := fun i ↦ if i.1 < I.numElems then 0 else -2
    xhat := fun q j ↦
      let _ := Classical.decPred (· ∈ I.sets q)
      if j ∈ I.sets q then 0 else 1
    tauNum := 1
    tauDen := 2
    thetaNum := I.kappa
    thetaDen := I.numSets
    M1 := 3
    M2 := 2
    target := I.target }

/-- Polynomial-time reduction from `MSI` to `MQIO` decision (`prop:np-hard`, `main.tex:814–839`):
encodes `[0, 2]^N` with `2N` facet constraints, `τ = 1/2`, `θ = κ/Q`, `M₁ = 3`, `M₂ = 2`,
and observations `xhat^q_j = if j ∈ R_q then 0 else 1`. -/
noncomputable def msiToMQIODecision (I : MSIInstance) : MQIODecisionInstance :=
  if I.numSets < I.kappa ∨ I.numElems < I.target then trivBoxMQIO 3
  else if I.kappa = 0 ∨ I.target = 0 then trivBoxMQIO 0
  else nonTrivBoxMQIO I

private def boxTwoA (N : ℕ) : Matrix (Fin (2 * N)) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < N then (if i.1 = j.1 then 1 else 0)
    else (if i.1 - N = j.1 then -1 else 0)

private def boxTwob (N : ℕ) : Fin (2 * N) → ℝ :=
  fun i ↦ if i.1 < N then 0 else -2

private lemma boxTwoA_mulVec {N : ℕ} (x : Fin N → ℝ) (i : Fin (2 * N)) :
    (boxTwoA N *ᵥ x) i =
      if h : i.1 < N then x ⟨i.1, h⟩ else -x ⟨i.1 - N, by omega⟩ := by
  change ∑ j : Fin N, boxTwoA N i j * x j = _
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1, h⟩]
    · simp [boxTwoA, h]
    · intro j _ hj
      have hne : i.1 ≠ j.1 := fun he ↦ hj (Fin.ext he.symm)
      simp [boxTwoA, h, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [Finset.sum_eq_single ⟨i.1 - N, by omega⟩]
    · simp [boxTwoA, h]
    · intro j _ hj
      have hne : i.1 - N ≠ j.1 := fun he ↦ hj (Fin.ext he.symm)
      simp [boxTwoA, h, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma boxTwo_feasible_iff {N : ℕ} {x : Fin N → ℝ} :
    IsFreeIneqPrimalFeasible (boxTwoA N) (boxTwob N) x ↔ ∀ j : Fin N, 0 ≤ x j ∧ x j ≤ 2 := by
  rw [isFreeIneqPrimalFeasible_iff]
  constructor
  · intro h j
    have h1 := h ⟨j.1, by omega⟩
    have h2 := h ⟨N + j.1, by omega⟩
    rw [boxTwoA_mulVec] at h1 h2
    simp only [j.2, ↓reduceDIte, Fin.eta] at h1
    have hnot : ¬(N + j.1 < N) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at h2
    simp only [boxTwob, j.2, hnot, ↓reduceIte] at h1 h2
    exact ⟨h1, by linarith⟩
  · intro h i
    rw [boxTwoA_mulVec]
    dsimp only [boxTwob]
    split_ifs with hi
    · exact (h ⟨i.1, hi⟩).1
    · linarith [(h ⟨i.1 - N, by omega⟩).2]

private lemma boxTwo_isRegular {N : ℕ} (hN : 0 < N) :
    IsRegularForwardLP ⊤ (boxTwoA N) (boxTwob N) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [isRegularForwardLP_iff]
  refine ⟨?_, ?_, isNonredundantConstraints_iff.mpr fun i ↦ ?_,
    isNormalizedRows_iff.mpr fun i ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin N → ℝ))]
    refine ⟨2, fun x hx ↦ ?_⟩
    have hbx := boxTwo_feasible_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hbx j).1], (hbx j).2⟩
  · refine ⟨fun _ ↦ 1, mem_interior.mpr ⟨Metric.ball (fun _ ↦ 1) 0.5, fun x hx ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    refine boxTwo_feasible_iff.mpr fun j ↦ ?_
    have hd := abs_lt.mp (by simpa [Real.dist_eq] using hx j)
    exact ⟨by linarith, by linarith⟩
  · by_cases hi : i.1 < N
    · refine ⟨fun j ↦ if j.1 = i.1 then -1 else 1, fun j hne ↦ ?_, ?_⟩
      · rw [boxTwoA_mulVec]; dsimp only [boxTwob]
        by_cases hj : j.1 < N
        · have hjne : j.1 ≠ i.1 := fun he ↦ hne (Fin.ext he)
          simp [hj, hjne]
        · simp only [hj, ↓reduceIte, ↓reduceDIte]
          split_ifs <;> norm_num
      · rw [boxTwoA_mulVec]; simp [boxTwob, hi]
    · refine ⟨fun j ↦ if j.1 = i.1 - N then 3 else 1, fun j hne ↦ ?_, ?_⟩
      · rw [boxTwoA_mulVec]; dsimp only [boxTwob]
        by_cases hj : j.1 < N
        · simp only [hj, ↓reduceIte, ↓reduceDIte]
          split_ifs <;> norm_num
        · have hi2 := i.2; have hj2 := j.2
          have hjne : j.1 - N ≠ i.1 - N := fun he ↦ hne (Fin.ext (by omega))
          simp [hj, hjne]
      · rw [boxTwoA_mulVec]; simp [boxTwob, hi]; norm_num
  · let j0 : Fin N := if h : i.1 < N then ⟨i.1, h⟩ else ⟨i.1 - N, by omega⟩
    have h1 : ∀ j : Fin N, |boxTwoA N i j| ≤ 1 := fun j ↦ by
      dsimp only [boxTwoA, Matrix.of_apply]; split_ifs <;> norm_num
    have h2 : |boxTwoA N i j0| = 1 := by
      dsimp only [boxTwoA, Matrix.of_apply, j0]
      split_ifs with h1' <;> simp_all
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun j ↦ by simpa [Real.norm_eq_abs] using h1 j) ?_
    have hle := le_ciSup (f := fun j ↦ ‖(WithLp.toLp ⊤ (boxTwoA N i)).ofLp j‖)
      (Set.Finite.bddAbove (Set.finite_range _)) j0
    simpa [Real.norm_eq_abs, h2] using hle

private lemma boxTwo_validBigM1 (N : ℕ) :
    IsValidBigM1 (boxTwoA N) (boxTwob N) 3 := by
  refine isValidBigM1_iff.mpr ⟨by norm_num, fun x hx i ↦ ?_⟩
  have hbx := boxTwo_feasible_iff.mp hx
  rw [boxTwoA_mulVec]; dsimp only [boxTwob]
  split_ifs with hi
  · linarith [(hbx ⟨i.1, hi⟩).2]
  · linarith [(hbx ⟨i.1 - N, by omega⟩).1]

private lemma boxTwo_validBigM2 {N Q : ℕ} (hN : 0 < N) (xhat : Fin Q → Fin N → ℝ)
    (hxhat : ∀ q j, 0 ≤ xhat q j ∧ xhat q j ≤ 1) :
    IsValidBigM2 ⊤ (boxTwoA N) (boxTwob N) xhat (1 / 2) 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine isValidBigM2_iff.mpr ⟨by norm_num, fun x hx k ↦ ?_⟩
  have hbx := boxTwo_feasible_iff.mp hx
  rw [PiLp.norm_eq_ciSup]
  refine ciSup_le fun j ↦ ?_
  rw [PiLp.toLp_apply, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hxhat k j).1, (hbx j).2], by linarith [(hxhat k j).2, (hbx j).1]⟩

/-- Every `msiToMQIODecision I` produces positive dimensions, `0 < θ ≤ 1`, a regular forward
LP on `[0, 2]^N`, and valid Big-`M` parameters `M₁ = 3`, `M₂ = 2`. -/
theorem msiToMQIODecision_regular_and_validBigM (I : MSIInstance) :
    let P := msiToMQIODecision I
    let A : Matrix (Fin P.numCons) (Fin P.numVars) ℝ := Matrix.of fun i j ↦ (P.A i j : ℝ)
    let b : Fin P.numCons → ℝ := fun i ↦ (P.b i : ℝ)
    let xhat : Fin P.numPts → Fin P.numVars → ℝ := fun k j ↦ (P.xhat k j : ℝ)
    let τ : ℝ := (P.tauNum : ℝ) / (P.tauDen : ℝ)
    let θ : ℝ := (P.thetaNum : ℝ) / (P.thetaDen : ℝ)
    0 < P.numCons ∧ 0 < P.numVars ∧ 0 < P.numPts ∧ 0 < P.tauDen ∧
    0 < P.thetaNum ∧ P.thetaNum ≤ P.thetaDen ∧ 0 < θ ∧ θ ≤ 1 ∧
    IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b (P.M1 : ℝ) ∧
    IsValidBigM2 ⊤ A b xhat τ (P.M2 : ℝ) := by
  classical
  have htriv : ∀ targ : ℕ,
      let P := trivBoxMQIO targ
      let A : Matrix (Fin P.numCons) (Fin P.numVars) ℝ := Matrix.of fun i j ↦ (P.A i j : ℝ)
      let b : Fin P.numCons → ℝ := fun i ↦ (P.b i : ℝ)
      let xhat : Fin P.numPts → Fin P.numVars → ℝ := fun k j ↦ (P.xhat k j : ℝ)
      let τ : ℝ := (P.tauNum : ℝ) / (P.tauDen : ℝ)
      let θ : ℝ := (P.thetaNum : ℝ) / (P.thetaDen : ℝ)
      0 < P.numCons ∧ 0 < P.numVars ∧ 0 < P.numPts ∧ 0 < P.tauDen ∧
      0 < P.thetaNum ∧ P.thetaNum ≤ P.thetaDen ∧ 0 < θ ∧ θ ≤ 1 ∧
      IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b (P.M1 : ℝ) ∧
      IsValidBigM2 ⊤ A b xhat τ (P.M2 : ℝ) := fun targ ↦ by
    have hAeq : (Matrix.of fun i j ↦ ((trivBoxMQIO targ).A i j : ℝ)) = boxTwoA 1 := by
      ext i j
      change ((if i.1 < 1 then (1 : ℚ) else -1 : ℚ) : ℝ) =
        if i.1 < 1 then (if i.1 = j.1 then 1 else 0) else (if i.1 - 1 = j.1 then -1 else 0)
      have hi2 : i.1 < 2 := by simpa [trivBoxMQIO] using i.2
      have hj0 : j.1 = 0 := by have hj1 := j.2; dsimp only [trivBoxMQIO] at hj1; omega
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi <;> simp [hi, hj0]
    have hbeq : (fun i ↦ ((trivBoxMQIO targ).b i : ℝ)) = boxTwob 1 := by
      ext i; fin_cases i <;> simp [trivBoxMQIO, boxTwob]
    refine ⟨by simp [trivBoxMQIO], by simp [trivBoxMQIO], by simp [trivBoxMQIO],
      by simp [trivBoxMQIO], by simp [trivBoxMQIO], by simp [trivBoxMQIO],
      by norm_num [trivBoxMQIO], by norm_num [trivBoxMQIO], ?_, ?_, ?_⟩
    · rw [hAeq, hbeq]; exact boxTwo_isRegular (by norm_num)
    · rw [hAeq, hbeq]; exact boxTwo_validBigM1 1
    · rw [hAeq, hbeq]
      dsimp only [trivBoxMQIO]
      simp only [Pi.zero_apply, Rat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      exact boxTwo_validBigM2 (N := 1) (Q := 1) one_pos (fun _ _ ↦ 0) (fun _ _ ↦ by norm_num)
  suffices hmain : ∀ P : MQIODecisionInstance, P = msiToMQIODecision I →
      let A : Matrix (Fin P.numCons) (Fin P.numVars) ℝ := Matrix.of fun i j ↦ (P.A i j : ℝ)
      let b : Fin P.numCons → ℝ := fun i ↦ (P.b i : ℝ)
      let xhat : Fin P.numPts → Fin P.numVars → ℝ := fun k j ↦ (P.xhat k j : ℝ)
      let τ : ℝ := (P.tauNum : ℝ) / (P.tauDen : ℝ)
      let θ : ℝ := (P.thetaNum : ℝ) / (P.thetaDen : ℝ)
      0 < P.numCons ∧ 0 < P.numVars ∧ 0 < P.numPts ∧ 0 < P.tauDen ∧
      0 < P.thetaNum ∧ P.thetaNum ≤ P.thetaDen ∧ 0 < θ ∧ θ ≤ 1 ∧
      IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b (P.M1 : ℝ) ∧
      IsValidBigM2 ⊤ A b xhat τ (P.M2 : ℝ) from
    hmain (msiToMQIODecision I) rfl
  intro P hPeq
  by_cases h1 : I.numSets < I.kappa ∨ I.numElems < I.target
  · have hP : P = trivBoxMQIO 3 := hPeq.trans (by simp [msiToMQIODecision, h1])
    subst hP; exact htriv 3
  · by_cases h2 : I.kappa = 0 ∨ I.target = 0
    · have hP : P = trivBoxMQIO 0 := hPeq.trans (by simp [msiToMQIODecision, h1, h2])
      subst hP; exact htriv 0
    · have hP : P = nonTrivBoxMQIO I := hPeq.trans (by simp [msiToMQIODecision, h1, h2])
      subst hP
      simp +instances only [nonTrivBoxMQIO]
      push Not at h1 h2
      have hKpos : 0 < I.kappa := Nat.pos_of_ne_zero h2.1
      have hTpos : 0 < I.target := Nat.pos_of_ne_zero h2.2
      have hNpos : 0 < I.numElems := lt_of_lt_of_le hTpos h1.2
      have hQpos : 0 < I.numSets := lt_of_lt_of_le hKpos h1.1
      have hAeq : (Matrix.of fun i (j : Fin I.numElems) ↦
          ((if i.1 < I.numElems then (if i.1 = j.1 then (1 : ℚ) else 0)
           else (if i.1 - I.numElems = j.1 then -1 else 0) : ℚ) : ℝ)) = boxTwoA I.numElems := by
        ext i j; simp only [Matrix.of_apply, boxTwoA]; split_ifs <;> norm_num
      have hbeq : (fun (i : Fin (2 * I.numElems)) ↦
          ((if i.1 < I.numElems then (0 : ℚ) else -2 : ℚ) : ℝ)) = boxTwob I.numElems := by
        ext i; simp only [boxTwob]; split_ifs <;> norm_num
      have hθpos : (0 : ℝ) < (I.kappa : ℝ) / (I.numSets : ℝ) :=
        div_pos (Nat.cast_pos.mpr hKpos) (Nat.cast_pos.mpr hQpos)
      have hθle : (I.kappa : ℝ) / (I.numSets : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hQpos)).mpr (Nat.cast_le.mpr h1.1)
      refine ⟨by omega, hNpos, hQpos, by norm_num, hKpos, h1.1, hθpos, hθle, ?_, ?_, ?_⟩
      · simp only [Matrix.of_apply]; rw [hAeq, hbeq]; exact boxTwo_isRegular hNpos
      · simp only [Matrix.of_apply]; rw [hAeq, hbeq]; norm_num
        exact boxTwo_validBigM1 I.numElems
      · simp only [Matrix.of_apply]; rw [hAeq, hbeq]; norm_num
        refine boxTwo_validBigM2 hNpos _ fun q j ↦ ?_
        split_ifs <;> norm_num

/-- Correctness of `msiToMQIODecision`:
`msiToMQIODecision I ∈ mqioDecisionLanguage ↔ I ∈ msiLanguage`. -/
theorem msiToMQIODecision_mem_iff (I : MSIInstance) :
    msiToMQIODecision I ∈ mqioDecisionLanguage ↔ I ∈ msiLanguage := by
  classical
  have hreg := msiToMQIODecision_regular_and_validBigM I
  dsimp only at hreg
  obtain ⟨hc, hv, hp, htd, htn, htle, -, -, hLP, hM1, hM2⟩ := hreg
  rw [mqioDecisionLanguage_def, mem_msiLanguage_iff]
  dsimp only
  refine Iff.trans ⟨fun h ↦ h.2.2.2.2.2.2.2.2.2,
    fun h ↦ ⟨hc, hv, hp, htd, htn, htle, hLP, hM1, hM2, h⟩⟩ ?_
  suffices hmain : ∀ P : MQIODecisionInstance, P = msiToMQIODecision I →
      ((∃ (v : Fin P.numCons → ℝ) (u : Fin P.numPts → ℝ) (eps : Fin P.numPts → Fin P.numVars → ℝ),
        IsIOMipFeasible ⊤ (Matrix.of fun i j ↦ (P.A i j : ℝ)) (fun i ↦ (P.b i : ℝ))
          (fun k j ↦ (P.xhat k j : ℝ)) ((P.tauNum : ℝ) / (P.tauDen : ℝ))
          ((P.thetaNum : ℝ) / (P.thetaDen : ℝ)) (P.M1 : ℝ) (P.M2 : ℝ) v u eps ∧
        (P.target : ℝ) ≤ ∑ i : Fin P.numCons, v i) ↔
      ∃ S : Finset (Fin I.numSets), S.card = I.kappa ∧
        I.target ≤ (@Finset.filter (Fin I.numElems) (fun j ↦ ∀ q ∈ S, j ∈ I.sets q)
          (Classical.decPred _) Finset.univ).card) from
    hmain (msiToMQIODecision I) rfl
  intro P hPeq
  by_cases h1 : I.numSets < I.kappa ∨ I.numElems < I.target
  · have hP : P = trivBoxMQIO 3 := hPeq.trans (by simp [msiToMQIODecision, h1])
    subst hP
    constructor
    · rintro ⟨v, u, eps, hfeas, hsum⟩
      exfalso
      have hvBin := (isIOMipFeasible_iff.mp hfeas).1
      have hle2 : ∑ i : Fin (trivBoxMQIO 3).numCons, v i ≤ 2 := by
        calc ∑ i : Fin (trivBoxMQIO 3).numCons, v i
            ≤ ∑ _ : Fin (trivBoxMQIO 3).numCons, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ (hvBin i).le_one
          _ = ((trivBoxMQIO 3).numCons : ℝ) := by simp
          _ = 2 := by norm_num [trivBoxMQIO]
      have hsum3 : (3 : ℝ) ≤ ∑ i : Fin (trivBoxMQIO 3).numCons, v i := by
        simpa [show ((trivBoxMQIO 3).target : ℝ) = 3 by norm_num [trivBoxMQIO]] using hsum
      linarith
    · rintro ⟨S, hSc, hTc⟩
      exfalso
      rcases h1 with hK | hT
      · have hle := Finset.card_le_univ S; rw [hSc, Fintype.card_fin] at hle; omega
      · have hle := Finset.card_le_univ (@Finset.filter (Fin I.numElems)
          (fun j ↦ ∀ q ∈ S, j ∈ I.sets q) (Classical.decPred _) Finset.univ)
        rw [Fintype.card_fin] at hle; omega
  by_cases h2 : I.kappa = 0 ∨ I.target = 0
  · have hP : P = trivBoxMQIO 0 :=
      hPeq.trans (by simp [msiToMQIODecision, h1, h2])
    subst hP
    constructor
    · intro _
      rcases h2 with hK | hT
      · refine ⟨∅, by simp [hK], ?_⟩
        have hall : @Finset.filter (Fin I.numElems)
            (fun j ↦ ∀ q ∈ (∅ : Finset (Fin I.numSets)), j ∈ I.sets q)
            (Classical.decPred _) Finset.univ = Finset.univ := by ext j; simp
        rw [hall, Finset.card_univ, Fintype.card_fin]; omega
      · have hleK : I.kappa ≤ I.numSets := by omega
        obtain ⟨S, hSc⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset (Fin I.numSets))) (by simpa using hleK)
        exact ⟨S, hSc.2, by omega⟩
    · intro _
      refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ 0, isIOMipFeasible_iff.mpr ⟨
        fun _ ↦ (Optimization.isBinary_iff _).mpr (Or.inl rfl),
        fun _ ↦ (Optimization.isBinary_iff _).mpr (Or.inr rfl),
        fun i k ↦ by
          have hx0 : (fun j : Fin (trivBoxMQIO 0).numVars ↦
              ((trivBoxMQIO 0).xhat k j : ℝ)) - (fun _ ↦ 0) = 0 := by
            ext j
            have hxj : (trivBoxMQIO 0).xhat k j = 0 := rfl
            simp [hxj]
          rw [hx0, Matrix.mulVec_zero, Pi.zero_apply]
          fin_cases i
          · simp [trivBoxMQIO]
          · simp [trivBoxMQIO]; norm_num,
        fun k ↦ by
          have hz : (fun _ : Fin (trivBoxMQIO 0).numVars ↦ (0 : ℝ)) = 0 := rfl
          rw [hz, WithLp.toLp_zero, norm_zero]; norm_num [trivBoxMQIO],
        by norm_num [trivBoxMQIO]⟩, by simp [trivBoxMQIO]⟩
  · have hP : P = nonTrivBoxMQIO I := hPeq.trans (by simp [msiToMQIODecision, h1, h2])
    subst hP
    simp +instances only [nonTrivBoxMQIO]
    push Not at h1 h2
    have hKpos : 0 < I.kappa := Nat.pos_of_ne_zero h2.1
    have hTpos : 0 < I.target := Nat.pos_of_ne_zero h2.2
    have hNpos : 0 < I.numElems := lt_of_lt_of_le hTpos h1.2
    have hQpos : 0 < I.numSets := lt_of_lt_of_le hKpos h1.1
    let A := boxTwoA I.numElems
    let b := boxTwob I.numElems
    let xhat : Fin I.numSets → Fin I.numElems → ℝ := fun q j ↦
      if j ∈ I.sets q then 0 else 1
    have hAeq : (Matrix.of fun (i : Fin (2 * I.numElems)) (j : Fin I.numElems) ↦
        ((if i.1 < I.numElems then (if i.1 = j.1 then (1 : ℚ) else 0)
         else (if i.1 - I.numElems = j.1 then -1 else 0) : ℚ) : ℝ)) = A := by
      ext i j; simp only [Matrix.of_apply, A, boxTwoA]; split_ifs <;> norm_num
    have hbeq : (fun (i : Fin (2 * I.numElems)) ↦
        ((if i.1 < I.numElems then (0 : ℚ) else -2 : ℚ) : ℝ)) = b := by
      ext i; simp only [b, boxTwob]; split_ifs <;> norm_num
    have hxhat_eq : (fun q (j : Fin I.numElems) ↦
        ((let _ := Classical.decPred (· ∈ I.sets q);
          if j ∈ I.sets q then (0 : ℚ) else 1 : ℚ) : ℝ)) = xhat := by
      ext q j; simp only [xhat]; split_ifs <;> norm_num
    simp only [Matrix.of_apply, hAeq, hbeq, hxhat_eq, Nat.cast_ofNat]
    constructor
    · rintro ⟨v, u, eps, hfeas, hsum⟩
      obtain ⟨hv, hu, hAb, heps, hucard⟩ := isIOMipFeasible_iff.mp hfeas
      let Sbig := @Finset.filter (Fin I.numSets) (fun q ↦ u q = 1)
        (Classical.decPred _) Finset.univ
      have hSbig_card : I.kappa ≤ Sbig.card := by
        have huSum : ∑ q : Fin I.numSets, u q = (Sbig.card : ℝ) := by
          have hEq : ∀ q : Fin I.numSets, u q = if q ∈ Sbig then 1 else 0 := fun q ↦ by
            have hm : q ∈ Sbig ↔ u q = 1 :=
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans
                (and_iff_right (Finset.mem_univ q))
            rcases (Optimization.isBinary_iff _).mp (hu q) with h0 | h1'
            · simp [h0, hm]
            · simp [h1', hm]
          rw [Finset.sum_congr rfl fun q _ ↦ hEq q]; simp
        have hQnz : (I.numSets : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQpos.ne'
        have hle : (I.kappa : ℝ) ≤ (Sbig.card : ℝ) := by
          rw [← huSum]
          simpa [Fintype.card_fin, div_mul_cancel₀ _ hQnz] using hucard
        exact Nat.cast_le.mp hle
      obtain ⟨S, hSS, hScard⟩ := Finset.exists_subset_card_eq hSbig_card
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q0, hq0⟩ := hSne
      have hqEps : ∀ q ∈ S, ∀ j : Fin I.numElems, |eps q j| ≤ 1 / 2 := fun q hq j ↦ by
        have hq1 : u q = 1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
          (hSS hq)).2
        have hn := heps q
        rw [hq1, sub_self, mul_zero, add_zero] at hn
        have ha := (PiLp.norm_apply_le (WithLp.toLp ⊤ (eps q)) j).trans hn
        simpa [Real.norm_eq_abs] using ha
      have hvUpper : ∀ j : Fin I.numElems, v ⟨I.numElems + j.1, by omega⟩ = 0 := fun j ↦ by
        have he := (abs_le.mp (hqEps q0 hq0 j)).1
        have hx1 : xhat q0 j ≤ 1 := by dsimp only [xhat]; split_ifs <;> norm_num
        have hAbq := (hAb ⟨I.numElems + j.1, by omega⟩ q0).2
        rw [boxTwoA_mulVec] at hAbq
        have hnot : ¬(I.numElems + j.1 < I.numElems) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, b, boxTwob,
          ↓reduceIte, Pi.sub_apply] at hAbq
        exact (hv ⟨I.numElems + j.1, by omega⟩).eq_zero_of_ne_one fun h1' ↦ by
          rw [h1', sub_self, mul_zero, add_zero] at hAbq; linarith
      let J := @Finset.filter (Fin I.numElems) (fun j ↦ v ⟨j.1, by omega⟩ = 1)
        (Classical.decPred _) Finset.univ
      have hJsum : ∑ i : Fin (2 * I.numElems), v i = (J.card : ℝ) := by
        have hsplit : ∑ i : Fin (2 * I.numElems), v i =
            (∑ j : Fin I.numElems, v ⟨j.1, by omega⟩) +
              (∑ j : Fin I.numElems, v ⟨I.numElems + j.1, by omega⟩) := by
          let e : Fin I.numElems ⊕ Fin I.numElems ≃ Fin (2 * I.numElems) :=
            { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨I.numElems + j.1, by omega⟩)
              invFun := fun i ↦ if h : i.1 < I.numElems then Sum.inl ⟨i.1, h⟩
                else Sum.inr ⟨i.1 - I.numElems, by omega⟩
              left_inv := fun s ↦ by
                cases s with
                | inl j => simp [j.2]
                | inr j => simp [show ¬(I.numElems + j.1 < I.numElems) by omega]
              right_inv := fun i ↦ by
                by_cases h : i.1 < I.numElems
                · simp only [h, ↓reduceDIte]; rfl
                · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
          rw [← Fintype.sum_equiv e (fun s ↦ v (e s)) v (fun _ ↦ rfl), Fintype.sum_sum_type]
          rfl
        rw [hsplit, Finset.sum_eq_zero (fun j _ ↦ hvUpper j), add_zero]
        have hEq : ∀ j : Fin I.numElems, v ⟨j.1, by omega⟩ = if j ∈ J then 1 else 0 := fun j ↦ by
          have hm : j ∈ J ↔ v ⟨j.1, by omega⟩ = 1 :=
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans
              (and_iff_right (Finset.mem_univ j))
          rcases (Optimization.isBinary_iff _).mp (hv ⟨j.1, by omega⟩) with h0 | h1'
          · simp [h0, hm]
          · simp [h1', hm]
        rw [Finset.sum_congr rfl fun j _ ↦ hEq j]; simp
      have hJcard : I.target ≤ J.card := Nat.cast_le.mp (hJsum ▸ hsum)
      refine ⟨S, hScard, hJcard.trans (Finset.card_le_card fun j hj ↦ ?_)⟩
      have hvj : v ⟨j.1, by omega⟩ = 1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
        hj).2
      rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _]
      refine ⟨Finset.mem_univ j, fun q hqS ↦ ?_⟩
      have he := (abs_le.mp (hqEps q hqS j)).2
      have hAbq := (hAb ⟨j.1, by omega⟩ q).2
      rw [boxTwoA_mulVec] at hAbq
      simp only [j.2, ↓reduceDIte, Fin.eta, b, boxTwob, ↓reduceIte, Pi.sub_apply, hvj,
        sub_self, mul_zero, add_zero] at hAbq
      by_contra hnot
      have hx1 : xhat q j = 1 := by simp [xhat, hnot]
      linarith
    · rintro ⟨S, hScard, hAcard⟩
      let Aset := @Finset.filter (Fin I.numElems) (fun j ↦ ∀ q ∈ S, j ∈ I.sets q)
        (Classical.decPred _) Finset.univ
      let v : Fin (2 * I.numElems) → ℝ := fun i ↦
        if h : i.1 < I.numElems then (if ⟨i.1, h⟩ ∈ Aset then 1 else 0) else 0
      let u : Fin I.numSets → ℝ := fun q ↦ if q ∈ S then 1 else 0
      let eps : Fin I.numSets → Fin I.numElems → ℝ := fun q j ↦
        if q ∈ S then 0 else xhat q j
      refine ⟨v, u, eps, isIOMipFeasible_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i; dsimp only [v]; split_ifs <;> simp [Optimization.isBinary_iff]
      · intro q; dsimp only [u]; split_ifs <;> simp [Optimization.isBinary_iff]
      · intro i q
        rw [boxTwoA_mulVec]; dsimp only [b, boxTwob]
        by_cases hq : q ∈ S
        · have heps0 : eps q = 0 := funext fun j ↦ by simp [eps, hq]
          simp only [heps0, Pi.sub_apply, Pi.zero_apply, sub_zero]
          split_ifs with hi
          · have hx01 : 0 ≤ xhat q ⟨i.1, hi⟩ ∧ xhat q ⟨i.1, hi⟩ ≤ 1 := by
              dsimp only [xhat]; split_ifs <;> norm_num
            refine ⟨hx01.1, ?_⟩
            dsimp only [v]
            simp only [hi, ↓reduceDIte]
            split_ifs with hjA
            · have hin : ⟨i.1, hi⟩ ∈ I.sets q :=
                ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hjA).2 q hq
              simp [xhat, hin]
            · linarith
          · have hx01 : 0 ≤ xhat q ⟨i.1 - I.numElems, by omega⟩ ∧
                xhat q ⟨i.1 - I.numElems, by omega⟩ ≤ 1 := by
              dsimp only [xhat]; split_ifs <;> norm_num
            have hv0 : v i = 0 := by simp [v, hi]
            rw [hv0]; exact ⟨by linarith, by linarith⟩
        · have hsub0 : ∀ j, xhat q j - eps q j = 0 := fun j ↦ by simp [eps, hq]
          simp only [Pi.sub_apply]
          split_ifs with hi
          · rw [hsub0 ⟨i.1, hi⟩]
            dsimp only [v]; simp only [hi, ↓reduceDIte]
            split_ifs <;> norm_num
          · rw [hsub0 ⟨i.1 - I.numElems, by omega⟩]
            have hv0 : v i = 0 := by simp [v, hi]
            rw [hv0]; norm_num
      · intro q
        have : Nonempty (Fin I.numElems) := ⟨⟨0, hNpos⟩⟩
        by_cases hq : q ∈ S
        · have heps0 : eps q = 0 := funext fun j ↦ by simp [eps, hq]
          simp [u, hq, heps0]
        · have hu0 : u q = 0 := by simp [u, hq]
          rw [hu0, sub_zero, mul_one, PiLp.norm_eq_ciSup]
          refine (ciSup_le fun j ↦ ?_).trans (by norm_num : (1 : ℝ) ≤ (1 : ℕ) / 2 + 2)
          simp only [eps, hq, ↓reduceIte, Real.norm_eq_abs, xhat]
          split_ifs <;> norm_num
      · have huSum : ∑ q : Fin I.numSets, u q = (S.card : ℝ) := by
          dsimp only [u]; simp
        have hQnz : (I.numSets : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQpos.ne'
        rw [huSum, hScard, Fintype.card_fin, div_mul_cancel₀ _ hQnz]
      · have hvSum : ∑ i : Fin (2 * I.numElems), v i = (Aset.card : ℝ) := by
          let e : Fin I.numElems ⊕ Fin I.numElems ≃ Fin (2 * I.numElems) :=
            { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨I.numElems + j.1, by omega⟩)
              invFun := fun i ↦ if h : i.1 < I.numElems then Sum.inl ⟨i.1, h⟩
                else Sum.inr ⟨i.1 - I.numElems, by omega⟩
              left_inv := fun s ↦ by
                cases s with
                | inl j => simp [j.2]
                | inr j => simp [show ¬(I.numElems + j.1 < I.numElems) by omega]
              right_inv := fun i ↦ by
                by_cases h : i.1 < I.numElems
                · simp only [h, ↓reduceDIte]; rfl
                · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
          rw [← Fintype.sum_equiv e (fun s ↦ v (e s)) v (fun _ ↦ rfl), Fintype.sum_sum_type]
          simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
          have h1s : (∑ j : Fin I.numElems, v ⟨j.1, by omega⟩) = (Aset.card : ℝ) := by
            have hEq : ∀ j : Fin I.numElems, v ⟨j.1, by omega⟩ = if j ∈ Aset then 1 else 0 :=
              fun j ↦ by simp [v, j.2]
            rw [Finset.sum_congr rfl fun j _ ↦ hEq j]; simp
          have h2s : (∑ j : Fin I.numElems, v ⟨I.numElems + j.1, by omega⟩) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              simp [v, show ¬(I.numElems + j.1 < I.numElems) by omega]
          rw [h1s, h2s, add_zero]
        rw [hvSum]; exact Nat.cast_le.mpr hAcard

private noncomputable def msiMQIOEntryCode (I : MSIInstance) (idx : ℕ) : ℕ :=
  let triv := I.numSets < I.kappa ∨ I.numElems < I.target ∨ I.kappa = 0 ∨ I.target = 0
  let N := if triv then 1 else I.numElems
  let lenA := 2 * N * N
  let lenb := 2 * N
  if idx < lenA then
    let i := idx / N
    let j := idx % N
    if i < N then (if i = j then 1 else 0)
    else (if i - N = j then 2 else 0)
  else if idx < lenA + lenb then
    let i := idx - lenA
    if i < N then 0 else 3
  else
    if triv then 0
    else
      let idx' := idx - (lenA + lenb)
      let q := idx' / N
      let j := idx' % N
      if (msiBits I).getD (q * N + j) false then 0 else 1

private def msiMQIOCodeToRat : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | _ => -2

private lemma mqioAEntries_length (P : MQIODecisionInstance) :
    (mqioAEntries P).length = P.numCons * P.numVars := by
  simp [mqioAEntries, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

private lemma mqiobEntries_length (P : MQIODecisionInstance) :
    (mqiobEntries P).length = P.numCons := by
  simp [mqiobEntries]

private lemma mqioXEntries_length (P : MQIODecisionInstance) :
    (mqioXEntries P).length = P.numPts * P.numVars := by
  simp [mqioXEntries, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

private lemma mqioAEntries_getElem (P : MQIODecisionInstance) (hV : 0 < P.numVars) {idx : ℕ}
    (h : idx < P.numCons * P.numVars) {hlen : idx < (mqioAEntries P).length} :
    (mqioAEntries P)[idx] = P.A ⟨idx / P.numVars, Nat.div_lt_of_lt_mul (by nlinarith)⟩
      ⟨idx % P.numVars, Nat.mod_lt _ hV⟩ := by
  have hi : idx / P.numVars < P.numCons := Nat.div_lt_of_lt_mul (by nlinarith)
  have hj : idx % P.numVars < P.numVars := Nat.mod_lt _ hV
  have hg := getElem?_flatMap_const'
    (f := fun i ↦ (List.finRange P.numVars).map fun j ↦ P.A i j) (m := P.numVars)
    (fun _ ↦ by simp) (List.finRange P.numCons) (idx / P.numVars) (idx % P.numVars) hj
  rw [Nat.div_add_mod'] at hg
  change (mqioAEntries P)[idx]? = _ at hg
  rw [List.getElem?_eq_getElem hlen] at hg
  simpa [hi, hj, Fin.cast_mk, Fin.eta] using hg

private lemma mqiobEntries_getElem (P : MQIODecisionInstance) {idx : ℕ} (h : idx < P.numCons)
    {hlen : idx < (mqiobEntries P).length} :
    (mqiobEntries P)[idx] = P.b ⟨idx, h⟩ := by
  simp [mqiobEntries]

private lemma mqioXEntries_getElem (P : MQIODecisionInstance) (hV : 0 < P.numVars) {idx : ℕ}
    (h : idx < P.numPts * P.numVars) {hlen : idx < (mqioXEntries P).length} :
    (mqioXEntries P)[idx] = P.xhat ⟨idx / P.numVars, Nat.div_lt_of_lt_mul (by nlinarith)⟩
      ⟨idx % P.numVars, Nat.mod_lt _ hV⟩ := by
  have hi : idx / P.numVars < P.numPts := Nat.div_lt_of_lt_mul (by nlinarith)
  have hj : idx % P.numVars < P.numVars := Nat.mod_lt _ hV
  have hg := getElem?_flatMap_const'
    (f := fun k ↦ (List.finRange P.numVars).map fun j ↦ P.xhat k j) (m := P.numVars)
    (fun _ ↦ by simp) (List.finRange P.numPts) (idx / P.numVars) (idx % P.numVars) hj
  rw [Nat.div_add_mod'] at hg
  change (mqioXEntries P)[idx]? = _ at hg
  rw [List.getElem?_eq_getElem hlen] at hg
  simpa [hi, hj, Fin.cast_mk, Fin.eta] using hg

private lemma mqioEntries_msiToMQIODecision (I : MSIInstance) :
    let P := msiToMQIODecision I
    mqioEntries P =
      (List.range (P.numCons * P.numVars + P.numCons + P.numPts * P.numVars)).map
        (fun idx ↦ msiMQIOCodeToRat (msiMQIOEntryCode I idx)) := by
  classical
  suffices hmain : ∀ P : MQIODecisionInstance, P = msiToMQIODecision I →
      mqioEntries P =
        (List.range (P.numCons * P.numVars + P.numCons + P.numPts * P.numVars)).map
          (fun idx ↦ msiMQIOCodeToRat (msiMQIOEntryCode I idx)) from
    hmain (msiToMQIODecision I) rfl
  intro P hPeq
  have hlenE : (mqioEntries P).length =
      P.numCons * P.numVars + P.numCons + P.numPts * P.numVars := by
    simp [mqioEntries, mqioAEntries, mqiobEntries, mqioXEntries, Nat.add_assoc]
  refine List.ext_getElem (by simpa using hlenE) fun idx h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h2
  rw [List.getElem_map, List.getElem_range]
  by_cases hc1 : I.numSets < I.kappa ∨ I.numElems < I.target
  · have htr : I.numSets < I.kappa ∨ I.numElems < I.target ∨ I.kappa = 0 ∨ I.target = 0 :=
      hc1.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    have hP : P = trivBoxMQIO 3 := hPeq.trans (by simp [msiToMQIODecision, hc1])
    subst hP
    have hidx5 : idx < 5 := by simpa [trivBoxMQIO] using h2
    simp only [trivBoxMQIO, mqioEntries, mqioAEntries, mqiobEntries, mqioXEntries,
      msiMQIOEntryCode, htr, ↓reduceIte]
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      simp [List.finRange_succ, List.finRange_zero, msiMQIOCodeToRat]
  by_cases hc2 : I.kappa = 0 ∨ I.target = 0
  · have htr : I.numSets < I.kappa ∨ I.numElems < I.target ∨ I.kappa = 0 ∨ I.target = 0 :=
      Or.inr (Or.inr hc2)
    have hP : P = trivBoxMQIO 0 :=
      hPeq.trans (by simp [msiToMQIODecision, hc1, hc2])
    subst hP
    have hidx5 : idx < 5 := by simpa [trivBoxMQIO] using h2
    simp only [trivBoxMQIO, mqioEntries, mqioAEntries, mqiobEntries, mqioXEntries,
      msiMQIOEntryCode, htr, ↓reduceIte]
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      simp [List.finRange_succ, List.finRange_zero, msiMQIOCodeToRat]
  · have hnot : ¬(I.numSets < I.kappa ∨ I.numElems < I.target ∨ I.kappa = 0 ∨ I.target = 0) :=
      fun h ↦ by rcases h with h | h | h | h <;> tauto
    have hP : P = nonTrivBoxMQIO I := hPeq.trans (by simp [msiToMQIODecision, hc1, hc2])
    subst hP
    push Not at hc1 hc2
    have hNpos : 0 < I.numElems := by omega
    dsimp only [nonTrivBoxMQIO] at h2
    dsimp only [mqioEntries] at h1 ⊢
    dsimp only [msiMQIOEntryCode]
    simp only [hnot, ↓reduceIte]
    by_cases hA : idx < 2 * I.numElems * I.numElems
    · simp only [hA, ↓reduceIte]
      have ha1 : idx < (mqioAEntries (nonTrivBoxMQIO I)).length := by
        rw [mqioAEntries_length]; dsimp only [nonTrivBoxMQIO]; exact hA
      have ha12 : idx <
          (mqioAEntries (nonTrivBoxMQIO I) ++ mqiobEntries (nonTrivBoxMQIO I)).length := by
        rw [List.length_append]; omega
      rw [List.getElem_append_left ha12, List.getElem_append_left ha1,
        mqioAEntries_getElem (nonTrivBoxMQIO I) hNpos (by dsimp only [nonTrivBoxMQIO]; exact hA)]
      dsimp only [nonTrivBoxMQIO]; simp only [Matrix.of_apply]
      split_ifs <;> rfl
    · have hgeA : (mqioAEntries (nonTrivBoxMQIO I)).length ≤ idx := by
        rw [mqioAEntries_length]; dsimp only [nonTrivBoxMQIO]; exact Nat.le_of_not_lt hA
      by_cases hb : idx < 2 * I.numElems * I.numElems + 2 * I.numElems
      · simp only [hA, hb, ↓reduceIte]
        have hab : idx <
            (mqioAEntries (nonTrivBoxMQIO I) ++ mqiobEntries (nonTrivBoxMQIO I)).length := by
          rw [List.length_append, mqioAEntries_length, mqiobEntries_length]
          dsimp only [nonTrivBoxMQIO]; exact hb
        rw [List.getElem_append_left hab, List.getElem_append_right hgeA,
          mqiobEntries_getElem (nonTrivBoxMQIO I)
            (by rw [mqioAEntries_length]; dsimp only [nonTrivBoxMQIO]; omega)]
        simp only [mqioAEntries_length]; dsimp only [nonTrivBoxMQIO]
        split_ifs <;> rfl
      · simp only [hA, hb, ↓reduceIte]
        have hgeAb :
            (mqioAEntries (nonTrivBoxMQIO I) ++ mqiobEntries (nonTrivBoxMQIO I)).length ≤ idx := by
          rw [List.length_append, mqioAEntries_length, mqiobEntries_length]
          dsimp only [nonTrivBoxMQIO]; omega
        rw [List.getElem_append_right hgeAb, mqioXEntries_getElem (nonTrivBoxMQIO I) hNpos (by
          rw [List.length_append, mqioAEntries_length, mqiobEntries_length]
          dsimp only [nonTrivBoxMQIO]; omega)]
        simp only [List.length_append, mqioAEntries_length, mqiobEntries_length]
        dsimp only [nonTrivBoxMQIO]
        let idx' := idx - (2 * I.numElems * I.numElems + 2 * I.numElems)
        have hq : idx' / I.numElems < I.numSets := Nat.div_lt_of_lt_mul (by
          dsimp only [idx']; rw [Nat.mul_comm I.numElems I.numSets]; omega)
        have hj : idx' % I.numElems < I.numElems := Nat.mod_lt _ hNpos
        have hm := msiBits_getD_entry I ⟨idx' / I.numElems, hq⟩ ⟨idx' % I.numElems, hj⟩
        dsimp only [idx'] at hm
        by_cases hmem :
            (⟨(idx - (2 * I.numElems * I.numElems + 2 * I.numElems)) % I.numElems, hj⟩ :
              Fin I.numElems) ∈
              I.sets ⟨(idx - (2 * I.numElems * I.numElems + 2 * I.numElems)) / I.numElems, hq⟩
        · simp only [hmem, decide_true] at hm
          simp only [hm, hmem, ↓reduceIte, msiMQIOCodeToRat]
        · simp only [hmem, decide_false] at hm
          simp only [hm, hmem, ↓reduceIte, Bool.false_eq_true, msiMQIOCodeToRat]

/-- `msiToMQIODecision` is computable in polynomial time from `encodeMSI` to
`encodeMQIODecision`. -/
theorem computableInPolyTime_msiToMQIODecision :
    ComputableInPolyTime encodeMSI encodeMQIODecision msiToMQIODecision := by
  have hHdrMSI : ComputableInPolyTime encodeMSI encMSIHdr msiHdr :=
    of_ea_eq' (f := fun I ↦ (msiHdr I, msiBits I)) pfst (fun I ↦ encodeMSI_def I)
  have hN : ComputableInPolyTime encodeMSI unaryUnit (fun I ↦ I.numElems) :=
    ((hHdrMSI.comp pfst).comp pfst).of_eq fun I ↦ by simp [msiHdr_def]
  have hQ : ComputableInPolyTime encodeMSI unaryUnit (fun I ↦ I.numSets) :=
    ((hHdrMSI.comp pfst).comp psnd).of_eq fun I ↦ by simp [msiHdr_def]
  have hK : ComputableInPolyTime encodeMSI unaryUnit (fun I ↦ I.kappa) :=
    ((hHdrMSI.comp psnd).comp pfst).of_eq fun I ↦ by simp [msiHdr_def]
  have hT : ComputableInPolyTime encodeMSI unaryUnit (fun I ↦ I.target) :=
    ((hHdrMSI.comp psnd).comp psnd).of_eq fun I ↦ by simp [msiHdr_def]
  have hBits : ComputableInPolyTime encodeMSI (id : List Bool → List Bool) msiBits :=
    of_ea_eq' (f := fun I ↦ (msiHdr I, msiBits I)) psnd (fun I ↦ encodeMSI_def I)
  have hInval : ComputableInPolyTime encodeMSI encodeBool
      (fun I ↦ decide (I.numSets < I.kappa) || decide (I.numElems < I.target)) :=
    (plt hQ hK).or (plt hN hT)
  have hZero : ComputableInPolyTime encodeMSI encodeBool
      (fun I ↦ decide (I.kappa = 0) || decide (I.target = 0)) :=
    (peq hK (pconst 0)).or (peq hT (pconst 0))
  have hTriv := hInval.or hZero
  have h1 := (pconst 1 : ComputableInPolyTime encodeMSI unaryUnit (fun _ ↦ 1))
  have h2 := (pconst 2 : ComputableInPolyTime encodeMSI unaryUnit (fun _ ↦ 2))
  have h3 := (pconst 3 : ComputableInPolyTime encodeMSI unaryUnit (fun _ ↦ 3))
  have h0 := (pconst 0 : ComputableInPolyTime encodeMSI unaryUnit (fun _ ↦ 0))
  have hOutN := hTriv.ite h1 hN
  have hOutM := hTriv.ite h2 (pmul h2 hN)
  have hOutQ := hTriv.ite h1 hQ
  have hOutT := hInval.ite h3 (hZero.ite h0 hT)
  have hOutThN := hTriv.ite h1 hK
  have hOutThD := hTriv.ite h1 hQ
  have hHdr : ComputableInPolyTime encodeMSI encMQIOHdr
      (fun I ↦ mqioHdr (msiToMQIODecision I)) := by
    refine (((((hOutN.prodMk hOutM).prodMk (hOutQ.prodMk hOutT)).prodMk
      ((h1.prodMk h2).prodMk (hOutThN.prodMk hOutThD))).prodMk
      (h3.prodMk h2))).of_eq fun I ↦ ?_
    dsimp only [mqioHdr, msiToMQIODecision, trivBoxMQIO, nonTrivBoxMQIO]
    split_ifs <;> simp_all
  have hLen : ComputableInPolyTime encodeMSI unaryUnit (fun I ↦
      let P := msiToMQIODecision I
      P.numCons * P.numVars + P.numCons + P.numPts * P.numVars) := by
    refine (padd (padd (pmul hOutM hOutN) hOutM) (pmul hOutQ hOutN)).of_eq fun I ↦ ?_
    dsimp only [msiToMQIODecision, trivBoxMQIO, nonTrivBoxMQIO]
    split_ifs <;> simp_all
  let encP := encodeProdList encodeMSI unaryUnit
  have hI : ComputableInPolyTime encP encodeMSI Prod.fst := pfst
  have hIdx : ComputableInPolyTime encP unaryUnit Prod.snd := psnd
  have hPN := hI.comp hN
  have hPBits := hI.comp hBits
  have hPTriv := hI.comp hTriv
  have hPNs := hPTriv.ite (pconst 1) hPN
  have hLenA := pmul (pmul (pconst 2) hPNs) hPNs
  have hLenb := pmul (pconst 2) hPNs
  have hLenAb := padd hLenA hLenb
  have hP0 := (pconst 0 : ComputableInPolyTime encP unaryUnit (fun _ ↦ 0))
  have hP1 := (pconst 1 : ComputableInPolyTime encP unaryUnit (fun _ ↦ 1))
  have hP2 := (pconst 2 : ComputableInPolyTime encP unaryUnit (fun _ ↦ 2))
  have hP3 := (pconst 3 : ComputableInPolyTime encP unaryUnit (fun _ ↦ 3))
  have hiA := pdiv hIdx hPNs
  have hjA := pmod hIdx hPNs
  have hBranchA := (plt hiA hPNs).ite ((peq hiA hjA).ite hP1 hP0)
    ((peq (psub hiA hPNs) hjA).ite hP2 hP0)
  have hib := psub hIdx hLenA
  have hBranchb := (plt hib hPNs).ite hP0 hP3
  have hidx' := psub hIdx hLenAb
  have hqX := pdiv hidx' hPNs
  have hjX := pmod hidx' hPNs
  have hBranchX := hPTriv.ite hP0 ((pgetD hPBits (padd (pmul hqX hPNs) hjX)).ite hP0 hP1)
  have hCode : ComputableInPolyTime encP unaryUnit
      (fun p : MSIInstance × ℕ ↦ msiMQIOEntryCode p.1 p.2) := by
    refine ((plt hIdx hLenA).ite hBranchA ((plt hIdx hLenAb).ite hBranchb hBranchX)).of_eq
      fun p ↦ ?_
    dsimp only [Function.comp_def]
    by_cases htr : p.1.numSets < p.1.kappa ∨ p.1.numElems < p.1.target ∨
        p.1.kappa = 0 ∨ p.1.target = 0
    · have htrB : (decide (p.1.numSets < p.1.kappa) || decide (p.1.numElems < p.1.target) ||
          (decide (p.1.kappa = 0) || decide (p.1.target = 0))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; tauto
      simp only [msiMQIOEntryCode, htr, htrB, ↓reduceIte, decide_eq_true_eq]
    · have htrB : (decide (p.1.numSets < p.1.kappa) || decide (p.1.numElems < p.1.target) ||
          (decide (p.1.kappa = 0) || decide (p.1.target = 0))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp only [msiMQIOEntryCode, htr, htrB, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
  have hlt4 : ∀ (I : MSIInstance) (idx : ℕ), msiMQIOEntryCode I idx < 4 := fun I idx ↦ by
    dsimp only [msiMQIOEntryCode]; split_ifs <;> omega
  have hSignAt : ComputableInPolyTime encP encodeBool
      (fun p : MSIInstance × ℕ ↦
        decide (msiMQIOCodeToRat (msiMQIOEntryCode p.1 p.2) < 0)) := by
    refine ((peq hCode hP2).or (peq hCode hP3)).of_eq fun p ↦ ?_
    rcases h : msiMQIOEntryCode p.1 p.2 with _ | _ | _ | _ | n
    · simp [msiMQIOCodeToRat]
    · simp [msiMQIOCodeToRat]
    · simp [msiMQIOCodeToRat]
    · simp [msiMQIOCodeToRat]
    · exact False.elim (by have := hlt4 p.1 p.2; omega)
  have hNumAt : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : MSIInstance × ℕ ↦
        encUnaryBool (msiMQIOCodeToRat (msiMQIOEntryCode p.1 p.2)).num.natAbs) := by
    refine ((peq hCode hP0).ite (pconst [false])
      ((peq hCode hP3).ite (pconst [true, true, false]) (pconst [true, false]))).of_eq
      fun p ↦ ?_
    rcases h : msiMQIOEntryCode p.1 p.2 with _ | _ | _ | _ | n
    · simp [msiMQIOCodeToRat, encUnaryBool]
    · simp [msiMQIOCodeToRat, encUnaryBool]
    · simp [msiMQIOCodeToRat, encUnaryBool]
    · simp [msiMQIOCodeToRat, encUnaryBool]
    · exact False.elim (by have := hlt4 p.1 p.2; omega)
  have hDenAt : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : MSIInstance × ℕ ↦
        encUnaryBool (msiMQIOCodeToRat (msiMQIOEntryCode p.1 p.2)).den) := by
    refine (pconst [true, false]).of_eq fun p ↦ ?_
    rcases h : msiMQIOEntryCode p.1 p.2 with _ | _ | _ | _ | n
    · simp [msiMQIOCodeToRat, encUnaryBool]
    · simp [msiMQIOCodeToRat, encUnaryBool]
    · simp [msiMQIOCodeToRat, encUnaryBool]
    · simp [msiMQIOCodeToRat, encUnaryBool]
    · exact False.elim (by have := hlt4 p.1 p.2; omega)
  have hSigns : ComputableInPolyTime encodeMSI (id : List Bool → List Bool)
      (fun I ↦ mqioEntrySigns (msiToMQIODecision I)) :=
    (hLen.build_bool_list hSignAt).of_eq fun I ↦ by
      simp [mqioEntrySigns, mqioEntries_msiToMQIODecision I]
  have hNums : ComputableInPolyTime encodeMSI (id : List Bool → List Bool)
      (fun I ↦ mqioEntryNums (msiToMQIODecision I)) :=
    (hLen.build_flatMap_bool hNumAt).of_eq fun I ↦ by
      simp [mqioEntryNums, mqioEntries_msiToMQIODecision I, List.flatMap_map]
  have hDens : ComputableInPolyTime encodeMSI (id : List Bool → List Bool)
      (fun I ↦ mqioEntryDens (msiToMQIODecision I)) :=
    (hLen.build_flatMap_bool hDenAt).of_eq fun I ↦ by
      simp [mqioEntryDens, mqioEntries_msiToMQIODecision I, List.flatMap_map]
  exact of_comp_encode' (hHdr.prodMk (hSigns.prodMk (hNums.prodMk hDens))) fun _ ↦ rfl

/-- Polynomial-time many-one reduction from `msiLanguage` to `mqioDecisionLanguage`. -/
theorem polyTimeManyOneReducible_msi_mqioDecision :
    PolyTimeManyOneReducible encodeMSI encodeMQIODecision msiLanguage mqioDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨msiToMQIODecision, computableInPolyTime_msiToMQIODecision,
      fun I ↦ (msiToMQIODecision_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `mqioDecisionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_mqioDecision :
    PolyTimeManyOneReducible encodeThreeSAT encodeMQIODecision
      threeSATLanguage mqioDecisionLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    (polyTimeManyOneReducible_independentSet_msi.trans
      polyTimeManyOneReducible_msi_mqioDecision)

/-- **Proposition 6 (`prop:np-hard`, `main.tex:808–810`)**: `mqioDecisionLanguage` is
unconditionally $\mathrm{NP}$-hard under `encodeMQIODecision` (under standard Lean axioms). -/
theorem mqioDecisionLanguage_isNPHard : IsNPHard encodeMQIODecision mqioDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_mqioDecision

end MQIODecisionSection

end Papers.arxiv_1908_02376
