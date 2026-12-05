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

public import Papers.arxiv_1908_02376.Defs
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum `κ`-Subset Intersection (`MSI`) NP-Hardness (Proposition 6, Part 1)

Formalizes the intermediate Maximum `κ`-Subset Intersection (`MSI`) problem used in the proof of
Proposition 6 (`prop:np-hard`, `main.tex:808–839`) from Zahed Shahmoradi and Taewoo Lee,
*Quantile Inverse Optimization: Improving Stability in Inverse Linear Programming*
(`arXiv:1908.02376v2`, `DOI:10.1287/opre.2021.2143`):

- Canonical carrier `MSIInstance`, decision language `msiLanguage`, and injective encoding
  `encodeMSI`.
- Polynomial-time Karp reduction `indepSetToMSI` from `Computability.independentSetLanguage`
  (`indepSetToMSI_mem_iff`, `computableInPolyTime_indepSetToMSI`, `msiLanguage_isNPHard`).

The subsequent reduction from `MSI` to `MQIO` decision (`mqioDecisionLanguage_isNPHard`) lives in
`Papers.arxiv_1908_02376.MQIOComplexity`.

## Main declarations

- `Papers.arxiv_1908_02376.MSIInstance`, `Papers.arxiv_1908_02376.encodeMSI`,
  `Papers.arxiv_1908_02376.msiLanguage`.
- `Papers.arxiv_1908_02376.indepSetToMSI`, `Papers.arxiv_1908_02376.indepSetToMSI_mem_iff`,
  `Papers.arxiv_1908_02376.computableInPolyTime_indepSetToMSI`,
  `Papers.arxiv_1908_02376.msiLanguage_isNPHard`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`):
  - Proposition 6 (`prop:np-hard`, L808–810, proof L814–839).

## Formalization notes

Proves NP-hardness of `MSI` via a direct polynomial-time Karp reduction from `IndependentSet`
(`3-SAT ≤_m^p IndependentSet ≤_m^p MSI`); see `README.md` for details on the reduction chain for
Proposition 6.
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

private lemma encodeFinGraph_getD_entry' (G : SimpleGraph.FinGraph) (u v : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const' (m := G.1) (fun _ ↦ by simp) _ u.1 v.1 v.2]
  simp [u.2, v.2]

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

/-! ### Section 1: Maximum `κ`-Subset Intersection (`MSI`) and NP-Hardness -/

section MSISection

/-- Canonical instance of the Maximum `κ`-Subset Intersection (`MSI`) decision problem:
a ground set `Fin numElems`, `numSets` subsets `sets q`, subset count `kappa`, and
intersection-size threshold `target`. -/
@[ext]
structure MSIInstance where
  /-- Cardinality of the ground set `Fin numElems`. -/
  numElems : ℕ
  /-- Number of subsets `sets q`. -/
  numSets : ℕ
  /-- Collection of subsets of `Fin numElems`. -/
  sets : Fin numSets → Finset (Fin numElems)
  /-- Required number of selected subsets `κ`. -/
  kappa : ℕ
  /-- Required minimum intersection cardinality. -/
  target : ℕ

/-- Finite alphabet for `encodeMSI`. -/
abbrev MSIAlphabet : Type := ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕ Bool

/-- Header quadruple `((numElems, numSets), (kappa, target))` of an `MSIInstance`. -/
@[expose] def msiHdr (I : MSIInstance) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((I.numElems, I.numSets), (I.kappa, I.target))

/-- Encoding for the header quadruple of an `MSIInstance`. -/
@[expose] noncomputable def encMSIHdr :
    (ℕ × ℕ) × (ℕ × ℕ) → List ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit) (encodeProdList unaryUnit unaryUnit)

lemma encMSIHdr_inj : Function.Injective encMSIHdr :=
  encodeProdList_inj' (encodeProdList_inj' unaryUnit_inj unaryUnit_inj)
    (encodeProdList_inj' unaryUnit_inj unaryUnit_inj)

/-- Row-major incidence bit-string of `I.sets` (`numSets` rows of length `numElems`). -/
@[expose] noncomputable def msiBits (I : MSIInstance) : List Bool :=
  (List.finRange I.numSets).flatMap fun q ↦
    (List.finRange I.numElems).map fun j ↦
      let _ := Classical.decPred (· ∈ I.sets q)
      decide (j ∈ I.sets q)

/-- Canonical finite-alphabet encoding of `MSIInstance`. -/
@[expose] noncomputable def encodeMSI (I : MSIInstance) : List MSIAlphabet :=
  encodeProdList encMSIHdr (id : List Bool → List Bool) (msiHdr I, msiBits I)

lemma msiHdr_def (I : MSIInstance) :
    msiHdr I = ((I.numElems, I.numSets), (I.kappa, I.target)) := rfl

lemma msiBits_getD_entry (I : MSIInstance) (q : Fin I.numSets) (j : Fin I.numElems) :
    (msiBits I).getD (q.1 * I.numElems + j.1) false =
      let _ := Classical.decPred (· ∈ I.sets q)
      decide (j ∈ I.sets q) := by
  rw [List.getD_eq_getElem?_getD, msiBits]
  rw [getElem?_flatMap_const' (m := I.numElems) (fun _ ↦ by simp) _ q.1 j.1 j.2]
  simp only [List.getElem?_eq_getElem (by simp : q.1 < (List.finRange I.numSets).length),
    List.getElem_finRange, Option.bind_some,
    List.getElem?_eq_getElem (by simp : j.1 < ((List.finRange I.numElems).map _).length),
    List.getElem_map, Fin.cast_mk, Fin.eta]
  simp

lemma encodeMSI_def (I : MSIInstance) :
    encodeMSI I = encodeProdList encMSIHdr (id : List Bool → List Bool) (msiHdr I, msiBits I) :=
  rfl

/-- `encodeMSI` is injective on `MSIInstance`. -/
theorem encodeMSI_injective : Function.Injective encodeMSI := by
  intro I₁ I₂ h
  have hp := encodeProdList_inj' encMSIHdr_inj Function.injective_id h
  rcases I₁ with ⟨N₁, Q₁, s₁, k₁, t₁⟩
  rcases I₂ with ⟨N₂, Q₂, s₂, k₂, t₂⟩
  have hhdr : ((N₁, Q₁), (k₁, t₁)) = ((N₂, Q₂), (k₂, t₂)) := congrArg Prod.fst hp
  have hbits : msiBits ⟨N₁, Q₁, s₁, k₁, t₁⟩ = msiBits ⟨N₂, Q₂, s₂, k₂, t₂⟩ := congrArg Prod.snd hp
  rcases hhdr with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  congr 1; funext q; ext j
  have hget := congrArg (fun L : List Bool ↦ L[q.1 * N₁ + j.1]?) hbits
  dsimp only [msiBits] at hget
  rw [getElem?_flatMap_const' (m := N₁) (fun _ ↦ by simp) _ q.1 j.1 j.2,
      getElem?_flatMap_const' (m := N₁) (fun _ ↦ by simp) _ q.1 j.1 j.2] at hget
  simp only [List.getElem?_eq_getElem (by simp : q.1 < (List.finRange Q₁).length),
    List.getElem_finRange, Option.bind_some,
    List.getElem?_eq_getElem (by simp : j.1 < ((List.finRange N₁).map _).length),
    List.getElem_map, Option.some.injEq] at hget
  exact decide_eq_decide.mp (by simpa only [Fin.cast_mk, Fin.eta] using hget)

/-- Maximum `κ`-subset intersection decision language: `I` admits `S` of size `I.kappa` whose
common intersection has cardinality at least `I.target`. -/
@[expose] def msiLanguage : Set MSIInstance :=
  {I | ∃ S : Finset (Fin I.numSets), S.card = I.kappa ∧
    I.target ≤ (@Finset.filter (Fin I.numElems) (fun j ↦ ∀ q ∈ S, j ∈ I.sets q)
      (Classical.decPred _) Finset.univ).card}

lemma msiLanguage_def :
    msiLanguage = {I : MSIInstance | ∃ S : Finset (Fin I.numSets), S.card = I.kappa ∧
      I.target ≤ (@Finset.filter (Fin I.numElems) (fun j ↦ ∀ q ∈ S, j ∈ I.sets q)
        (Classical.decPred _) Finset.univ).card} := rfl

@[simp]
lemma mem_msiLanguage_iff {I : MSIInstance} :
    I ∈ msiLanguage ↔ ∃ S : Finset (Fin I.numSets), S.card = I.kappa ∧
      I.target ≤ (@Finset.filter (Fin I.numElems) (fun j ↦ ∀ q ∈ S, j ∈ I.sets q)
        (Classical.decPred _) Finset.univ).card := Iff.rfl

/-- Polynomial-time reduction from `IndependentSet` to `MSI`: for `2 ≤ k ≤ N`, ground set
`Fin (N + 1)` and subsets `V \ {u, v}` over non-edges `{u, v}` (`u < v`) with `κ = k(k-1)/2`
and `target = N + 1 - k`. -/
noncomputable def indepSetToMSI (I : IndependentSetInstance) : MSIInstance :=
  let N := I.1.1
  let G := I.1.2
  let k := I.2
  if k = 0 then ⟨1, 1, fun _ ↦ {0}, 1, 1⟩
  else if k = 1 then
    if 1 ≤ N then ⟨1, 1, fun _ ↦ {0}, 1, 1⟩ else ⟨1, 1, fun _ ↦ ∅, 1, 1⟩
  else if N < k then ⟨1, 1, fun _ ↦ ∅, 1, 1⟩
  else
    { numElems := N + 1
      numSets := N * N
      sets := fun q ↦
        let u := q.1 / N
        let v := q.1 % N
        let _ := Classical.decRel G.Adj
        if h : u < N ∧ v < N then
          if _ : u < v ∧ ¬G.Adj ⟨u, h.1⟩ ⟨v, h.2⟩ then
            Finset.univ \ {⟨u, by omega⟩, ⟨v, by omega⟩}
          else ∅
        else ∅
      kappa := k * (k - 1) / 2
      target := N + 1 - k }

private lemma card_lt_pairs {N : ℕ} (s : Finset (Fin N)) :
    2 * ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1.1 < p.2.1).card + s.card =
      s.card * s.card := by
  let P := s ×ˢ s
  let ltS := P.filter fun p : Fin N × Fin N ↦ p.1.1 < p.2.1
  let gtS := P.filter fun p : Fin N × Fin N ↦ p.2.1 < p.1.1
  let eqS := P.filter fun p : Fin N × Fin N ↦ p.1 = p.2
  have hgt : gtS.card = ltS.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
      (fun a _ b _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩)
    · simp only [gtS, ltS, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · simp only [gtS, ltS, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have heq : eqS.card = s.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
      (fun a ha b hb h ↦ by
        simp only [eqS, Finset.mem_filter] at ha hb
        exact Prod.ext h (ha.2.symm.trans (h ▸ hb.2)))
      (fun x hx ↦ ⟨(x, x), ?_, rfl⟩)
    · simp only [eqS, P, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
    · simp only [eqS, P, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hx, hx⟩, trivial⟩
  have hunion : ltS ∪ gtS ∪ eqS = P := by
    ext ⟨a, b⟩
    simp only [ltS, gtS, eqS, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hab
      rcases lt_trichotomy a.1 b.1 with hlt | he | hgt'
      · exact Or.inl (Or.inl ⟨hab, hlt⟩)
      · exact Or.inr ⟨hab, Fin.ext he⟩
      · exact Or.inl (Or.inr ⟨hab, hgt'⟩)
  have hdisj1 : Disjoint ltS gtS := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [ltS, gtS, Finset.mem_filter] at hp1 hp2; omega
  have hdisj2 : Disjoint (ltS ∪ gtS) eqS := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [ltS, gtS, eqS, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp1 with h | h <;> rw [hp2.2] at h <;> omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hgt, heq, Finset.card_product] at hcard
  dsimp only [ltS, P] at hcard
  omega

/-- Correctness of `indepSetToMSI`: `indepSetToMSI I ∈ msiLanguage ↔ I ∈ independentSetLanguage`. -/
theorem indepSetToMSI_mem_iff (I : IndependentSetInstance) :
    indepSetToMSI I ∈ msiLanguage ↔ I ∈ independentSetLanguage := by
  classical
  rcases I with ⟨⟨N, G⟩, k⟩
  rw [mem_independentSetLanguage_iff]
  by_cases hk0 : k = 0
  · subst hk0
    have hM : indepSetToMSI ⟨⟨N, G⟩, 0⟩ = ⟨1, 1, fun _ ↦ {0}, 1, 1⟩ := by
      simp [indepSetToMSI]
    rw [hM, mem_msiLanguage_iff]
    refine ⟨fun _ ↦ ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩,
      fun _ ↦ ⟨{0}, by simp, Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨0, by simp⟩)⟩⟩
  · by_cases hk1 : k = 1
    · subst hk1
      by_cases hN : 1 ≤ N
      · have hM : indepSetToMSI ⟨⟨N, G⟩, 1⟩ = ⟨1, 1, fun _ ↦ {0}, 1, 1⟩ := by
          simp [indepSetToMSI, hN]
        rw [hM, mem_msiLanguage_iff]
        refine ⟨fun _ ↦ ⟨{⟨0, hN⟩}, by simp [SimpleGraph.isNIndepSet_iff]⟩,
          fun _ ↦ ⟨{0}, by simp, Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨0, by simp⟩)⟩⟩
      · have hM : indepSetToMSI ⟨⟨N, G⟩, 1⟩ = ⟨1, 1, fun _ ↦ ∅, 1, 1⟩ := by
          simp [indepSetToMSI, hN]
        rw [hM, mem_msiLanguage_iff]
        have hN0 : N = 0 := by omega
        subst hN0
        constructor
        · rintro ⟨S, hS, hcard⟩
          dsimp at hS hcard
          have hS0 : (0 : Fin 1) ∈ S := by
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            simpa [Fin.eq_zero q] using hq
          have hfilt0 : (@Finset.filter (Fin 1) (fun j ↦ ∀ q ∈ S, j ∈ (∅ : Finset (Fin 1)))
              (Classical.decPred _) Finset.univ) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_forall]; exact ⟨0, hS0, id⟩
          rw [hfilt0] at hcard; norm_num at hcard
        · rintro ⟨s, hs⟩; exfalso
          have := Finset.card_le_univ s
          dsimp only at this
          rw [hs.card_eq, Fintype.card_fin] at this; omega
    · by_cases hNk : N < k
      · have hM : indepSetToMSI ⟨⟨N, G⟩, k⟩ = ⟨1, 1, fun _ ↦ ∅, 1, 1⟩ := by
          simp [indepSetToMSI, hk0, hk1, hNk]
        rw [hM, mem_msiLanguage_iff]
        constructor
        · rintro ⟨S, hS, hcard⟩
          dsimp at hS hcard
          have hS0 : (0 : Fin 1) ∈ S := by
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            simpa [Fin.eq_zero q] using hq
          have hfilt0 : (@Finset.filter (Fin 1) (fun j ↦ ∀ q ∈ S, j ∈ (∅ : Finset (Fin 1)))
              (Classical.decPred _) Finset.univ) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_forall]; exact ⟨0, hS0, id⟩
          rw [hfilt0] at hcard; norm_num at hcard
        · rintro ⟨s, hs⟩; exfalso
          have := Finset.card_le_univ s
          dsimp only at this
          rw [hs.card_eq, Fintype.card_fin] at this; omega
      · have hk2 : 2 ≤ k := by omega
        have hkN : k ≤ N := by omega
        have hNpos : 0 < N := by omega
        have hM : indepSetToMSI ⟨⟨N, G⟩, k⟩ =
            ⟨N + 1, N * N, fun q ↦
              if h : q.1 / N < N ∧ q.1 % N < N then
                if _ : q.1 / N < q.1 % N ∧ ¬G.Adj ⟨q.1 / N, h.1⟩ ⟨q.1 % N, h.2⟩ then
                  Finset.univ \ {⟨q.1 / N, by omega⟩, ⟨q.1 % N, by omega⟩}
                else ∅
              else ∅,
             k * (k - 1) / 2, N + 1 - k⟩ := by
          simp only [indepSetToMSI, hk0, hk1, hNk, ↓reduceIte]
        rw [hM, mem_msiLanguage_iff]
        dsimp only
        constructor
        · rintro ⟨S, hScard, hAcard⟩
          let A := @Finset.filter (Fin (N + 1))
            (fun j ↦ ∀ q ∈ S, j ∈
              if h : q.1 / N < N ∧ q.1 % N < N then
                if _ : q.1 / N < q.1 % N ∧ ¬G.Adj ⟨q.1 / N, h.1⟩ ⟨q.1 % N, h.2⟩ then
                  (Finset.univ : Finset (Fin (N + 1))) \
                    {⟨q.1 / N, by omega⟩, ⟨q.1 % N, by omega⟩}
                else ∅
              else ∅)
            (Classical.decPred _) Finset.univ
          change N + 1 - k ≤ A.card at hAcard
          have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨j0, hj0⟩ := hAne
          have hqValid : ∀ q ∈ S, q.1 / N < N ∧ q.1 % N < N ∧ q.1 / N < q.1 % N ∧
              ¬G.Adj ⟨q.1 / N, Nat.div_lt_of_lt_mul q.2⟩ ⟨q.1 % N, Nat.mod_lt _ hNpos⟩ := by
            intro q hq
            have hjmem := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj0).2 q hq
            have hu_lt : q.1 / N < N := Nat.div_lt_of_lt_mul q.2
            have hv_lt : q.1 % N < N := Nat.mod_lt _ hNpos
            simp only [hu_lt, hv_lt, and_self, ↓reduceDIte] at hjmem
            split_ifs at hjmem with hcond
            · exact ⟨hu_lt, hv_lt, hcond.1, hcond.2⟩
            · exact absurd hjmem (Finset.notMem_empty _)
          let endpts : Fin (N * N) → Finset (Fin N) := fun q ↦
            if h : q.1 / N < N ∧ q.1 % N < N then {⟨q.1 / N, h.1⟩, ⟨q.1 % N, h.2⟩} else ∅
          let U : Finset (Fin N) := S.biUnion endpts
          let castEmb : Fin N ↪ Fin (N + 1) := ⟨Fin.castSucc, Fin.castSucc_injective N⟩
          have hdisj : Disjoint (U.map castEmb) A := by
            rw [Finset.disjoint_left]
            intro j hjU hjA
            obtain ⟨u, huU, rfl⟩ := Finset.mem_map.mp hjU
            obtain ⟨q, hqS, huq⟩ := Finset.mem_biUnion.mp huU
            have hqv := hqValid q hqS
            have hjmem := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hjA).2 q hqS
            simp only [hqv.1, hqv.2.1, hqv.2.2.1, hqv.2.2.2, not_false_eq_true, and_self,
              ↓reduceDIte, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton] at hjmem
            simp only [endpts, hqv.1, hqv.2.1, and_self, ↓reduceDIte,
              Finset.mem_insert, Finset.mem_singleton] at huq
            apply hjmem
            rcases huq with rfl | rfl
            · left; rfl
            · right; rfl
          have hsum_le : (U.map castEmb).card + A.card ≤ N + 1 := by
            have := Finset.card_le_univ (U.map castEmb ∪ A)
            rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
            exact this
          rw [Finset.card_map] at hsum_le
          have hUle : U.card ≤ k := by omega
          let pair : Fin (N * N) → Fin N × Fin N := fun q ↦
            (⟨q.1 / N, Nat.div_lt_of_lt_mul q.2⟩, ⟨q.1 % N, Nat.mod_lt _ hNpos⟩)
          have hpair_inj : Function.Injective pair := fun q₁ q₂ h ↦ by
            have h1 := congrArg (fun p : Fin N × Fin N ↦ p.1.1) h
            have h2 := congrArg (fun p : Fin N × Fin N ↦ p.2.1) h
            dsimp only [pair] at h1 h2
            exact Fin.ext (by
              rw [← Nat.div_add_mod q₁.1 N, ← Nat.div_add_mod q₂.1 N, h1, h2])
          let ltU := (U ×ˢ U).filter fun p : Fin N × Fin N ↦ p.1.1 < p.2.1
          have himg_sub : S.image pair ⊆ ltU := by
            intro p hp
            obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hp
            have hqv := hqValid q hqS
            have hu1 : (pair q).1 ∈ U := Finset.mem_biUnion.mpr ⟨q, hqS, by
              simp [endpts, hqv.1, hqv.2.1, pair]⟩
            have hu2 : (pair q).2 ∈ U := Finset.mem_biUnion.mpr ⟨q, hqS, by
              simp [endpts, hqv.1, hqv.2.1, pair]⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, hu2⟩, hqv.2.2.1⟩
          have hpair_eq := card_lt_pairs U
          have hS_le_ltU : S.card ≤ ltU.card := by
            rw [← Finset.card_image_of_injective S hpair_inj]
            exact Finset.card_le_card himg_sub
          have hUcard : U.card = k := by
            by_contra hne
            have hlt : U.card ≤ k - 1 := by omega
            have h2 : U.card * (U.card - 1) ≤ (k - 1) * (k - 2) :=
              Nat.mul_le_mul hlt (by omega)
            have hlt_mul : 2 * ltU.card = U.card * (U.card - 1) := by
              dsimp only [ltU] at hpair_eq ⊢
              rcases Nat.eq_zero_or_pos U.card with h0 | hpos
              · simp only [h0, zero_mul, add_zero] at hpair_eq ⊢; omega
              · zify [hpos] at hpair_eq ⊢; linarith
            have hmul : 2 * ltU.card ≤ (k - 1) * (k - 2) := hlt_mul.trans_le h2
            have hmul2 : k * (k - 1) - 1 ≤ 2 * S.card := by rw [hScard]; omega
            have : (k - 1) * (k - 2) + 2 ≤ k * (k - 1) := by
              cases k with
              | zero => omega
              | succ k' =>
                cases k' with
                | zero => omega
                | succ k'' => simp; nlinarith
            omega
          have hltU_card : ltU.card = S.card := by
            have h1 : 2 * ltU.card = k * (k - 1) := by
              rw [hUcard] at hpair_eq
              have hkpos : 1 ≤ k := by omega
              dsimp only [ltU] at hpair_eq ⊢
              zify [hkpos] at hpair_eq ⊢; linarith
            rw [hScard]; omega
          have himg_eq : S.image pair = ltU := Finset.eq_of_subset_of_card_le himg_sub
            (by rw [Finset.card_image_of_injective S hpair_inj, hltU_card])
          refine ⟨U, ?_, hUcard⟩
          intro u hu v hv huv
          have hnot : ∀ a ∈ U, ∀ b ∈ U, a.1 < b.1 → ¬G.Adj a b := fun a ha b hb hab ↦ by
            have hmem : (a, b) ∈ S.image pair := himg_eq ▸ Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
            obtain ⟨q, hqS, hqEq⟩ := Finset.mem_image.mp hmem
            have hqv := hqValid q hqS
            have haq : ⟨q.1 / N, Nat.div_lt_of_lt_mul q.2⟩ = a := congrArg Prod.fst hqEq
            have hbq : ⟨q.1 % N, Nat.mod_lt _ hNpos⟩ = b := congrArg Prod.snd hqEq
            simpa [haq, hbq] using hqv.2.2.2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
          · exact hnot u hu v hv hlt
          · exact fun hadj ↦ hnot v hv u hu hgt hadj.symm
        · rintro ⟨s, hs⟩
          let pairs := (s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1.1 < p.2.1
          let encodeP : Fin N × Fin N → Fin (N * N) := fun p ↦
            ⟨p.1.1 * N + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
          have henc_inj : Function.Injective encodeP := fun p₁ p₂ h ↦ by
            have hval := congrArg Fin.val h
            dsimp only [encodeP] at hval
            have h1 : p₁.1.1 = p₂.1.1 := by
              have := congrArg (· / N) hval
              rw [Nat.mul_comm p₁.1.1 N, Nat.mul_comm p₂.1.1 N] at this
              rwa [Nat.mul_add_div hNpos, Nat.mul_add_div hNpos,
                Nat.div_eq_of_lt p₁.2.2, Nat.div_eq_of_lt p₂.2.2, add_zero, add_zero] at this
            have h2 : p₁.2.1 = p₂.2.1 := by
              have := congrArg (· % N) hval
              rw [Nat.mul_comm p₁.1.1 N, Nat.mul_comm p₂.1.1 N] at this
              rwa [Nat.mul_add_mod, Nat.mul_add_mod,
                Nat.mod_eq_of_lt p₁.2.2, Nat.mod_eq_of_lt p₂.2.2] at this
            exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          let S := pairs.image encodeP
          have hpc : pairs.card = k * (k - 1) / 2 := by
            have hcp := card_lt_pairs s
            rw [hs.card_eq] at hcp
            have : 2 * pairs.card = k * (k - 1) := by
              have hkpos : 1 ≤ k := by omega
              dsimp only [pairs]
              zify [hkpos] at hcp ⊢; linarith
            omega
          have hScard : S.card = k * (k - 1) / 2 := by
            rw [Finset.card_image_of_injective pairs henc_inj, hpc]
          let castEmb : Fin N ↪ Fin (N + 1) := ⟨Fin.castSucc, Fin.castSucc_injective N⟩
          let keep : Finset (Fin (N + 1)) := (s.map castEmb)ᶜ
          have hkeep_card : N + 1 - k ≤ keep.card := by
            dsimp only [keep]
            rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, hs.card_eq]
          refine ⟨S, hScard, hkeep_card.trans (Finset.card_le_card fun j hj ↦ ?_)⟩
          rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _]
          refine ⟨Finset.mem_univ j, fun q hqS ↦ ?_⟩
          obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hqS
          simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
          have huN : (u.1 * N + v.1) / N = u.1 := by
            rw [Nat.mul_comm u.1 N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt v.2, add_zero]
          have hvN : (u.1 * N + v.1) % N = v.1 := by
            rw [Nat.mul_comm u.1 N, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
          have hnotAdj : ¬G.Adj u v := hs.isIndepSet hp.1.1 hp.1.2 (Fin.ne_of_lt hp.2)
          have hcond1 : (u.1 * N + v.1) / N < N ∧ (u.1 * N + v.1) % N < N :=
            ⟨by rw [huN]; exact u.2, by rw [hvN]; exact v.2⟩
          have hcond2 : (u.1 * N + v.1) / N < (u.1 * N + v.1) % N ∧
              ¬G.Adj ⟨(u.1 * N + v.1) / N, hcond1.1⟩ ⟨(u.1 * N + v.1) % N, hcond1.2⟩ := by
            refine ⟨by rw [huN, hvN]; exact hp.2, ?_⟩
            have hu_eq : (⟨(u.1 * N + v.1) / N, hcond1.1⟩ : Fin N) = u := Fin.ext huN
            have hv_eq : (⟨(u.1 * N + v.1) % N, hcond1.2⟩ : Fin N) = v := Fin.ext hvN
            rw [hu_eq, hv_eq]; exact hnotAdj
          simp only [encodeP, hcond1, hcond2, not_false_eq_true, ↓reduceDIte, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          simp only [keep, castEmb, Finset.mem_compl, Finset.mem_map,
            Function.Embedding.coeFn_mk] at hj
          rintro (hju | hjv)
          · apply hj; refine ⟨u, hp.1.1, ?_⟩
            ext; exact ((congrArg Fin.val hju).trans huN).symm
          · apply hj; refine ⟨v, hp.1.2, ?_⟩
            ext; exact ((congrArg Fin.val hjv).trans hvN).symm

private lemma msiBits_indepSetToMSI (I : IndependentSetInstance) :
    msiBits (indepSetToMSI I) =
      (List.range ((indepSetToMSI I).numSets * (indepSetToMSI I).numElems)).map fun idx ↦
        let N := I.1.1
        let k := I.2
        if k = 0 then true
        else if k = 1 then decide (1 ≤ N)
        else if N < k then false
        else
          let q := idx / (N + 1)
          let j := idx % (N + 1)
          let u := q / N
          let v := q % N
          decide (u < v) && !((SimpleGraph.encodeFinGraph I.1).getD q false) &&
            !(decide (j = u)) && !(decide (j = v)) := by
  rcases I with ⟨⟨N, G⟩, k⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hM : indepSetToMSI ⟨⟨N, G⟩, 0⟩ = ⟨1, 1, fun _ ↦ {0}, 1, 1⟩ := by simp [indepSetToMSI]
    rw [hM]; simp [msiBits, List.finRange_succ, List.finRange_zero]
  · by_cases hk1 : k = 1
    · subst hk1
      by_cases h1N : 1 ≤ N
      · have hM : indepSetToMSI ⟨⟨N, G⟩, 1⟩ = ⟨1, 1, fun _ ↦ {0}, 1, 1⟩ := by
          simp [indepSetToMSI, h1N]
        rw [hM]; simp [msiBits, h1N, List.finRange_succ, List.finRange_zero]
      · have hM : indepSetToMSI ⟨⟨N, G⟩, 1⟩ = ⟨1, 1, fun _ ↦ ∅, 1, 1⟩ := by
          simp [indepSetToMSI, h1N]
        rw [hM]; simp [msiBits, h1N, List.finRange_succ, List.finRange_zero]
    · by_cases hNk : N < k
      · have hM : indepSetToMSI ⟨⟨N, G⟩, k⟩ = ⟨1, 1, fun _ ↦ ∅, 1, 1⟩ := by
          simp [indepSetToMSI, hk0, hk1, hNk]
        rw [hM]; simp [msiBits, hk0, hk1, hNk, List.finRange_succ, List.finRange_zero]
      · have hM : indepSetToMSI ⟨⟨N, G⟩, k⟩ =
            { numElems := N + 1
              numSets := N * N
              sets := fun q ↦
                let u := q.1 / N
                let v := q.1 % N
                let _ := Classical.decRel G.Adj
                if h : u < N ∧ v < N then
                  if _ : u < v ∧ ¬G.Adj ⟨u, h.1⟩ ⟨v, h.2⟩ then
                    Finset.univ \ {⟨u, by omega⟩, ⟨v, by omega⟩}
                  else ∅
                else ∅
              kappa := k * (k - 1) / 2
              target := N + 1 - k } := by
          simp only [indepSetToMSI, hk0, hk1, hNk, ↓reduceIte]
        rw [hM]; dsimp only [msiBits]
        simp only [hk0, hk1, hNk, ↓reduceIte]
        have hNpos : 0 < N := by omega
        have hN1pos : 0 < N + 1 := by omega
        refine List.ext_getElem (by simp) fun idx hidx1 hidx2 ↦ ?_
        simp only [List.length_map, List.length_range] at hidx2
        have hq_lt : idx / (N + 1) < N * N := Nat.div_lt_of_lt_mul (by nlinarith)
        have hj_lt : idx % (N + 1) < N + 1 := Nat.mod_lt _ hN1pos
        have hidx_eq : (idx / (N + 1)) * (N + 1) + idx % (N + 1) = idx :=
          Nat.div_add_mod' idx (N + 1)
        have hu_lt : idx / (N + 1) / N < N := Nat.div_lt_of_lt_mul hq_lt
        have hv_lt : idx / (N + 1) % N < N := Nat.mod_lt _ hNpos
        let u : Fin N := ⟨idx / (N + 1) / N, hu_lt⟩
        let v : Fin N := ⟨idx / (N + 1) % N, hv_lt⟩
        have hq_eq : u.1 * N + v.1 = idx / (N + 1) := Nat.div_add_mod' (idx / (N + 1)) N
        have hgraph : (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (idx / (N + 1)) false =
            let _ := Classical.decRel G.Adj; decide (G.Adj u v) := by
          rw [← hq_eq]
          exact encodeFinGraph_getD_entry' ⟨N, G⟩ u v
        rw [List.getElem_map, List.getElem_range]
        apply Option.some_inj.mp
        rw [← List.getElem?_eq_getElem hidx1, ← hidx_eq,
          getElem?_flatMap_const' (m := N + 1) (fun _ ↦ by simp) _ _ _ hj_lt, hidx_eq]
        simp only [List.getElem?_eq_getElem (by simpa using hq_lt :
            idx / (N + 1) < (List.finRange (N * N)).length),
          List.getElem_finRange, Option.bind_some,
          List.getElem?_eq_getElem (by simpa using hj_lt :
            idx % (N + 1) < ((List.finRange (N + 1)).map _).length),
          List.getElem_map, Fin.cast_mk]
        apply congrArg some
        rw [hgraph]
        dsimp [u, v]
        classical
        apply Bool.eq_iff_iff.mpr
        simp only [hu_lt, hv_lt, and_self, ↓reduceDIte, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        by_cases huv : idx / (N + 1) / N < idx / (N + 1) % N ∧
            ¬G.Adj ⟨idx / (N + 1) / N, hu_lt⟩ ⟨idx / (N + 1) % N, hv_lt⟩
        · simp only [huv.1, huv.2, not_false_eq_true, and_self, ↓reduceIte, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]
        · simp only [huv, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
          intro h; exact False.elim h.1

/-- `indepSetToMSI` is computable in polynomial time from `encodeIndependentSet` to
`encodeMSI`. -/
theorem computableInPolyTime_indepSetToMSI :
    ComputableInPolyTime encodeIndependentSet encodeMSI indepSetToMSI := by
  let hG := computableInPolyTime_graph_independentSet
  let hN := computableInPolyTime_numVertices_independentSet
  let hk := computableInPolyTime_target_independentSet
  let hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  let hGraphBits := hG.comp hbits0
  let hCase0 : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦ decide (I.2 = 0)) := peq hk (pconst 0)
  let hCase1 : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦ decide (I.2 = 1)) := peq hk (pconst 1)
  let hLarge : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦ decide (I.1.1 < I.2)) := plt hN hk
  let hTriv := (hCase0.or hCase1).or hLarge
  let hOne := (pconst 1 : ComputableInPolyTime encodeIndependentSet unaryUnit (fun _ ↦ 1))
  let hNplus1 := padd hN (pconst 1)
  let hNsq := pmul hN hN
  let hKap := pdiv (pmul hk (psub hk (pconst 1))) (pconst 2)
  let hTarg := psub hNplus1 hk
  let hOutN := hTriv.ite hOne hNplus1
  let hOutQ := hTriv.ite hOne hNsq
  let hOutK := hTriv.ite hOne hKap
  let hOutT := hTriv.ite hOne hTarg
  let hHdr : ComputableInPolyTime encodeIndependentSet encMSIHdr
      (fun I ↦ msiHdr (indepSetToMSI I)) := by
    refine (((hOutN.prodMk hOutQ).prodMk (hOutK.prodMk hOutT))).of_eq fun I ↦ ?_
    dsimp only [msiHdr, indepSetToMSI]
    split_ifs <;> simp_all
  let encP := encodeProdList encodeIndependentSet unaryUnit
  let hI : ComputableInPolyTime encP encodeIndependentSet Prod.fst := pfst
  let hIdx : ComputableInPolyTime encP unaryUnit Prod.snd := psnd
  let hPN := hI.comp hN
  let hPGraph := hI.comp hGraphBits
  let hPN1 := padd hPN (pconst 1)
  let hq := pdiv hIdx hPN1
  let hj := pmod hIdx hPN1
  let hu := pdiv hq hPN
  let hv := pmod hq hPN
  let hMainBit := (((plt hu hv).and (pgetD hPGraph hq).not).and (peq hj hu).not).and
    (peq hj hv).not
  let hBit : ComputableInPolyTime encP encodeBool (fun p : IndependentSetInstance × ℕ ↦
      let N := p.1.1.1; let k := p.1.2
      if k = 0 then true else if k = 1 then decide (1 ≤ N) else if N < k then false else
        let q := p.2 / (N + 1); let j := p.2 % (N + 1); let u := q / N; let v := q % N
        decide (u < v) && !((SimpleGraph.encodeFinGraph p.1.1).getD q false) &&
          !(decide (j = u)) && !(decide (j = v))) := by
    refine ((hI.comp hCase0).ite (pconst true)
      ((hI.comp hCase1).ite (ple (pconst 1) hPN)
        ((hI.comp hLarge).ite (pconst false) hMainBit))).of_eq fun p ↦ ?_
    dsimp only [Function.comp_def]
    by_cases h0 : p.1.2 = 0
    · simp [h0]
    · by_cases h1 : p.1.2 = 1
      · simp [h1]
      · by_cases hL : p.1.1.1 < p.1.2
        · simp [h0, h1, hL]
        · simp [h0, h1, hL]
  let hLen : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I ↦ (indepSetToMSI I).numSets * (indepSetToMSI I).numElems) := by
    refine (pmul hOutQ hOutN).of_eq fun I ↦ ?_
    dsimp only [indepSetToMSI]
    split_ifs <;> simp_all
  let hBits := (hLen.build_bool_list hBit).of_eq fun I ↦ (msiBits_indepSetToMSI I).symm
  exact of_comp_encode' (hHdr.prodMk hBits) fun _ ↦ rfl

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `msiLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_msi :
    PolyTimeManyOneReducible encodeIndependentSet encodeMSI
      independentSetLanguage msiLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨indepSetToMSI, computableInPolyTime_indepSetToMSI,
      fun I ↦ (indepSetToMSI_mem_iff I).symm⟩

/-- `msiLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeMSI`. -/
theorem msiLanguage_isNPHard : IsNPHard encodeMSI msiLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_msi)

end MSISection


end Papers.arxiv_1908_02376
