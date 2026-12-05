module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Garlík, "Resolution Lower Bounds for
   Refutation Statements", lipics-mfcs-2019-37, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2019.37. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_37.RandomRestriction
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random restriction probability bounds: Lemma 15 and existence of a good restriction

Proves Lemma 15 (bounding the probability that a small proof contains a clause surviving `ρ` while
violating any of the seven conditions in `GoodClauseLemma15 w`), and combines Lemmas 11, 13
(repaired), and 15 with `exists_params_inequalities` to obtain a deterministic good restriction
sample `ω` (`exists_good_restriction`).
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL
open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Helpers for single-coordinate avoidance probabilities -/

private theorem prob_prodPMF_avoid_finset {α : Type*} [Fintype α] [Nonempty α]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset α) :
    ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype α)).toOuterMeasure
        {x : Bool × α | ¬ (x.1 = true ∧ x.2 ∈ T)}).toReal =
      1 - p * ((T.card : ℝ) / (Fintype.card α : ℝ)) := by
  let μ := prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype α)
  let A : Set (Bool × α) := ({true} : Set Bool) ×ˢ {a : α | a ∈ T}
  have hcompl : {x : Bool × α | ¬ (x.1 = true ∧ x.2 ∈ T)} = Aᶜ := by
    ext ⟨b, a⟩; simp [A]
  have hsum := toOuterMeasure_toReal_add_compl μ A
  have hA : (μ.toOuterMeasure A).toReal = p * ((T.card : ℝ) / (Fintype.card α : ℝ)) := by
    dsimp only [μ, A]
    rw [prodPMF_toOuterMeasure_prod,
      uniformOfFintype_toOuterMeasure_eq T {a | a ∈ T} (fun _ => Iff.rfl)]
    have hb : ((bernoulliPMF p hp0 hp1).toOuterMeasure ({true} : Set Bool)).toReal = p := by
      rw [toOuterMeasure_apply_toReal, Fintype.sum_bool]
      simp [bernoulliPMF_true_toReal hp0 hp1]
    rw [hb]
  rw [hcompl]
  linarith

private theorem prob_prodPMF_avoid_nonConstSign {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin n) (b : Bool) :
    have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
    ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n))).toOuterMeasure
        {x : Bool × NonConstSign n | ¬ (x.1 = true ∧ x.2.1 k = b)}).toReal =
      1 - p / 2 := by
  dsimp only
  have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
  let μ := prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n))
  let A : Set (Bool × NonConstSign n) := ({true} : Set Bool) ×ˢ {f : NonConstSign n | f.1 k = b}
  have hcompl : {x : Bool × NonConstSign n | ¬ (x.1 = true ∧ x.2.1 k = b)} = Aᶜ := by
    ext ⟨a, f⟩; simp [A]
  have hsum := toOuterMeasure_toReal_add_compl μ A
  have hA : (μ.toOuterMeasure A).toReal = p / 2 := by
    dsimp only [μ, A]
    rw [prodPMF_toOuterMeasure_prod, nonConstSign_prob_eval hn k b]
    have hb : ((bernoulliPMF p hp0 hp1).toOuterMeasure ({true} : Set Bool)).toReal = p := by
      rw [toOuterMeasure_apply_toReal, Fintype.sum_bool]
      simp [bernoulliPMF_true_toReal hp0 hp1]
    rw [hb]; ring
  rw [hcompl]
  linarith

/-! ### Individual clause failure bounds (items (i)–(vii) of Lemma 15) -/

/-- Item (i): a clause with `> w` `D`-mentioned pairs survives `ρ` with prob `≤ exp (-p w / 3)`. -/
private theorem lemma15_case_D {n r s t : ℕ} {p w : ℝ}
    (hs : 0 < s) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (M : ℕ) (hM : 2 * M ≤ t) (E : Clause (RefVar n r s t))
    [DecidablePred fun u : Fin s × Fin t => isDMentioned E u.1 u.2]
    (hgt : w < ((Finset.univ.filter fun u : Fin s × Fin t => isDMentioned E u.1 u.2).card : ℝ)) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E}).toReal ≤
      Real.exp (-(p * w / 3)) := by
  classical
  have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
  let W := Finset.univ.filter fun u : Fin s × Fin t => isDMentioned E u.1 u.2
  have hpick : ∀ u : Fin s × Fin t, u ∈ W →
      ∃ (k : Fin n) (b pol : Bool), (RefVar.D u.1 u.2 k b, pol) ∈ E :=
    fun _ hu => (Finset.mem_filter.1 hu).2
  let kOf (u : Fin s × Fin t) : Fin n :=
    if hu : u ∈ W then (hpick u hu).choose else ⟨0, by omega⟩
  let bOf (u : Fin s × Fin t) : Bool :=
    if hu : u ∈ W then (hpick u hu).choose_spec.choose else false
  let polOf (u : Fin s × Fin t) : Bool :=
    if hu : u ∈ W then (hpick u hu).choose_spec.choose_spec.choose else false
  let targetB (u : Fin s × Fin t) : Bool := if polOf u then bOf u else !(bOf u)
  have hmem : ∀ u ∈ W, (RefVar.D u.1 u.2 (kOf u) (bOf u), polOf u) ∈ E := by
    intro u hu
    simp only [kOf, bOf, polOf, hu, ↓reduceDIte]
    exact (hpick u hu).choose_spec.choose_spec.choose_spec
  let Bad (u : Fin s × Fin t) : Set (Bool × NonConstSign n) :=
    {x | ¬ (x.1 = true ∧ x.2.1 (kOf u) = targetB u)}
  have hsub : {ω : RestrictionSample n r s t | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E} ⊆
      {ω | ω.dSamp ∈ {d | ∀ u ∈ W, d u ∈ Bad u}} := by
    intro ω hnsat
    simp only [Set.mem_ofPred_eq] at hnsat ⊢
    intro u hu ⟨haD, hcD⟩
    apply hnsat
    refine ⟨(RefVar.D u.1 u.2 (kOf u) (bOf u), polOf u), hmem u hu, ?_⟩
    have hset := ω.toPartialAssign_D_set (hs := hs) (M := M) (hM := hM) haD (kOf u) (bOf u)
    rw [hset]
    simp only [mem_signToLitSet, Option.some.injEq]
    have hval : (ω.cD u.1 u.2).1 (kOf u) = targetB u := hcD
    rw [hval]
    have hdec : ∀ a b : Bool, decide ((if a = true then b else !b) = b) = a := by decide
    exact hdec (polOf u) (bOf u)
  refine (toOuterMeasure_mono_toReal _ hsub).trans ?_
  rw [restrictionPMF_toOuterMeasure_d, dSampPMF_forall]
  have hfac : ∀ u ∈ W,
      ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n))).toOuterMeasure
        (Bad u)).toReal = 1 - p / 2 := fun u _ =>
    prob_prodPMF_avoid_nonConstSign hn hp0 hp1 (kOf u) (targetB u)
  rw [Finset.prod_congr rfl hfac, Finset.prod_const]
  exact Real.one_sub_pow_le_exp (by linarith) (by nlinarith)

/-- Item (ii): a clause with `> w` `I`-important indices survives `ρ` with prob
`≤ exp (-p w / 3)` (for `p ≤ 1 / 3`, `r ≥ 2`). -/
private theorem lemma15_case_I {n r s t : ℕ} {p w : ℝ}
    (hs : 0 < s) (hp0 : 0 ≤ p) (hp13 : p ≤ 1 / 3) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (M : ℕ) (hM : 2 * M ≤ t) (E : Clause (RefVar n r s t))
    [DecidablePred fun j : Fin t => isIImportant E j]
    (hgt : w < ((Finset.univ.filter fun j : Fin t => isIImportant E j).card : ℝ)) :
    ((restrictionPMF n r s t p hp0 (by linarith) hn (by omega)).toOuterMeasure
        {ω | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E}).toReal ≤
      Real.exp (-(p * w / 3)) := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let W := Finset.univ.filter fun j : Fin t => isIImportant E j
  let T (j : Fin t) : Finset (Fin r) :=
    if h : ∃ m : Fin r, (RefVar.I j m, false) ∈ E then
      Finset.univ.erase h.choose
    else
      Finset.univ.filter fun m : Fin r => (RefVar.I j m, true) ∈ E
  have hT_card : ∀ j ∈ W, (r : ℝ) / 2 ≤ ((T j).card : ℝ) := by
    intro j hj
    have himp : isIImportant E j := (Finset.mem_filter.1 hj).2
    dsimp only [T]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    · rcases himp with hex | hcard
      · exact absurd hex h
      · exact hcard
  have hT_sat : ∀ (ω : RestrictionSample n r s t) (j : Fin t),
      ω.aD ⟨0, hs⟩ j = false → ω.aI j = true → ω.valI j ∈ T j →
        ClauseSatBy (ω.toPartialAssign hs M hM) E := by
    intro ω j haD haI hmemT
    have hset := ω.toPartialAssign_I_set (hs := hs) (M := M) (hM := hM) haI haD
    dsimp only [T] at hmemT
    split_ifs at hmemT with h
    · have hne : ω.valI j ≠ h.choose := (Finset.mem_erase.1 hmemT).1
      refine ⟨(RefVar.I j h.choose, false), h.choose_spec, ?_⟩
      rw [hset h.choose]
      simp [Ne.symm hne]
    · have hm : (RefVar.I j (ω.valI j), true) ∈ E := (Finset.mem_filter.1 hmemT).2
      refine ⟨(RefVar.I j (ω.valI j), true), hm, ?_⟩
      rw [hset (ω.valI j)]
      simp
  let BadI (j : Fin t) : Set (Bool × Fin r) := {x | ¬ (x.1 = true ∧ x.2 ∈ T j)}
  have hsub : {ω : RestrictionSample n r s t | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E} ⊆
      {ω | ∀ j ∈ W, ω.aD ⟨0, hs⟩ j = true ∨ ω.iSamp j ∈ BadI j} := by
    intro ω hnsat j _
    cases haD : ω.aD ⟨0, hs⟩ j with
    | true => exact Or.inl rfl
    | false =>
      refine Or.inr ?_
      rintro ⟨haI, hmemT⟩
      exact hnsat (hT_sat ω j haD haI hmemT)
  have hq : ∀ j ∈ W,
      ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin r))).toOuterMeasure
        (BadI j)).toReal ≤ 1 - p / 2 := by
    intro j hj
    rw [show BadI j = _ from rfl, prob_prodPMF_avoid_finset hp0 hp1 (T j), Fintype.card_fin]
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
    have hdiv : (1 : ℝ) / 2 ≤ ((T j).card : ℝ) / (r : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hrpos]
      linarith [hT_card j hj]
    nlinarith
  have hbound := (toOuterMeasure_mono_toReal _ hsub).trans
    (dI_coupled_avoid_le hs hp0 hp1 hn (by omega) W BadI (fun _ => 1 - p / 2) hq)
  rw [Finset.prod_const] at hbound
  have hbase : p + (1 - p) * (1 - p / 2) ≤ 1 - p / 3 := by nlinarith
  have hpow : (p + (1 - p) * (1 - p / 2)) ^ W.card ≤ (1 - p / 3) ^ W.card :=
    pow_le_pow_left₀ (by nlinarith) hbase W.card
  exact (hbound.trans hpow).trans
    (Real.one_sub_pow_le_exp (by linarith) (by nlinarith))

/-- Item (iii): a clause with `> w` `V`-important pairs survives `ρ` with prob
`≤ exp (-p w / 3)` (for `n ≥ 2`). -/
private theorem lemma15_case_V {n r s t : ℕ} {p w : ℝ}
    (hs : 0 < s) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (M : ℕ) (hM : 2 * M ≤ t) (E : Clause (RefVar n r s t))
    [DecidablePred fun u : Fin (s - 1) × Fin t => isVImportant E u.1 u.2]
    (hgt : w < ((Finset.univ.filter fun u : Fin (s - 1) × Fin t =>
      isVImportant E u.1 u.2).card : ℝ)) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E}).toReal ≤
      Real.exp (-(p * w / 3)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let W := Finset.univ.filter fun u : Fin (s - 1) × Fin t => isVImportant E u.1 u.2
  let T (u : Fin (s - 1) × Fin t) : Finset (Fin n) :=
    if h : ∃ k : Fin n, (RefVar.V u.1 u.2 k, false) ∈ E then
      Finset.univ.erase h.choose
    else
      Finset.univ.filter fun k : Fin n => (RefVar.V u.1 u.2 k, true) ∈ E
  have hT_card : ∀ u ∈ W, (n : ℝ) / 2 ≤ ((T u).card : ℝ) := by
    intro u hu
    have himp : isVImportant E u.1 u.2 := (Finset.mem_filter.1 hu).2
    dsimp only [T]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    · rcases himp with hex | hcard
      · exact absurd hex h
      · exact hcard
  have hT_sat : ∀ (ω : RestrictionSample n r s t) (u : Fin (s - 1) × Fin t),
      ω.aV u.1 u.2 = true → ω.valV u.1 u.2 ∈ T u →
        ClauseSatBy (ω.toPartialAssign hs M hM) E := by
    intro ω u haV hmemT
    have hset := ω.toPartialAssign_V_set (hs := hs) (M := M) (hM := hM) haV
    dsimp only [T] at hmemT
    split_ifs at hmemT with h
    · have hne : ω.valV u.1 u.2 ≠ h.choose := (Finset.mem_erase.1 hmemT).1
      refine ⟨(RefVar.V u.1 u.2 h.choose, false), h.choose_spec, ?_⟩
      rw [hset h.choose]
      simp [Ne.symm hne]
    · have hk : (RefVar.V u.1 u.2 (ω.valV u.1 u.2), true) ∈ E := (Finset.mem_filter.1 hmemT).2
      refine ⟨(RefVar.V u.1 u.2 (ω.valV u.1 u.2), true), hk, ?_⟩
      rw [hset (ω.valV u.1 u.2)]
      simp
  let BadV (u : Fin (s - 1) × Fin t) : Set (Bool × Fin n) := {x | ¬ (x.1 = true ∧ x.2 ∈ T u)}
  have hsub : {ω : RestrictionSample n r s t | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E} ⊆
      {ω | ω.vSamp ∈ {v | ∀ u ∈ W, v u ∈ BadV u}} := by
    intro ω hnsat
    simp only [Set.mem_ofPred_eq] at hnsat ⊢
    intro u _ ⟨haV, hmemT⟩
    exact hnsat (hT_sat ω u haV hmemT)
  refine (toOuterMeasure_mono_toReal _ hsub).trans ?_
  rw [restrictionPMF_toOuterMeasure_v, vSampPMF_forall]
  have hfac : ∀ u ∈ W,
      ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin n))).toOuterMeasure
        (BadV u)).toReal ≤ 1 - p / 2 := by
    intro u hu
    rw [show BadV u = _ from rfl, prob_prodPMF_avoid_finset hp0 hp1 (T u), Fintype.card_fin]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hdiv : (1 : ℝ) / 2 ≤ ((T u).card : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hnpos]
      linarith [hT_card u hu]
    nlinarith
  have hprod : ∏ u ∈ W,
      ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin n))).toOuterMeasure
        (BadV u)).toReal ≤ (1 - p / 2) ^ W.card := by
    simpa [Finset.prod_const] using
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) hfac
  exact hprod.trans (Real.one_sub_pow_le_exp (by linarith) (by nlinarith))

/-- Helper for items (iv) and (v): single-level `L`/`R` avoidance bound under
`prodPMF (pi bernoulli) (uniformOfFintype Perm)`. -/
private theorem single_level_LR_avoid_le {t : ℕ} {p : ℝ}
    (ht : 4 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ) (hMfloor : Nat.floor (2 * p * (t : ℝ)) ≤ M) (hM4 : 4 * M < t)
    (side : Bool) (Wi : Finset (Fin t)) (Ti : Fin t → Finset (Fin t))
    (hTi : ∀ j ∈ Wi, (t : ℝ) / 2 ≤ ((Ti j).card : ℝ)) :
    ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure
        {x | ∀ j ∈ Wi, (hj : x.1 j = true) →
          (hc : (Finset.univ.filter fun j' => x.1 j' = true).card ≤ M) →
          x.2 (slotOfMem (Finset.univ.filter fun j' => x.1 j' = true) (by omega) j
            (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) side) ∉ Ti j}).toReal ≤
      Real.exp (-(p * (Wi.card : ℝ) / 3)) + Real.exp (-(p * (t : ℝ) / 3)) := by
  classical
  let μ₁ := prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
    (uniformOfFintype (Equiv.Perm (Fin t)))
  let Aof (rli : Fin t → Bool) : Finset (Fin t) := Finset.univ.filter fun j => rli j = true
  let E_all : Set ((Fin t → Bool) × Equiv.Perm (Fin t)) :=
    {x | ∀ j ∈ Wi, (hj : x.1 j = true) → (hc : (Aof x.1).card ≤ M) →
      x.2 (slotOfMem (Aof x.1) (by omega) j
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) side) ∉ Ti j}
  let E_big : Set ((Fin t → Bool) × Equiv.Perm (Fin t)) := {x | M < (Aof x.1).card}
  let E_small : Set ((Fin t → Bool) × Equiv.Perm (Fin t)) :=
    {x | (Aof x.1).card ≤ M ∧ x ∈ E_all}
  have hsub : E_all ⊆ E_big ∪ E_small := by
    intro x hx
    by_cases hc : (Aof x.1).card ≤ M
    · exact Or.inr ⟨hc, hx⟩
    · exact Or.inl (Nat.lt_of_not_ge hc)
  have hbig : (μ₁.toOuterMeasure E_big).toReal ≤ Real.exp (-(p * (t : ℝ) / 3)) := by
    have hprod : E_big = {rli : Fin t → Bool | M < (Aof rli).card} ×ˢ Set.univ := by
      ext ⟨rli, π⟩; simp [E_big]
    dsimp only [μ₁]
    rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one]
    have hmono : {rli : Fin t → Bool | M < (Aof rli).card} ⊆
        {rli : Fin t → Bool | Nat.floor (2 * p * (t : ℝ)) < (Aof rli).card} :=
      fun _ h => lt_of_le_of_lt hMfloor h
    exact (toOuterMeasure_mono_toReal _ hmono).trans (bernoulli_card_gt_floor_le hp0 hp1)
  have hsmall : (μ₁.toOuterMeasure E_small).toReal ≤ Real.exp (-(p * (Wi.card : ℝ) / 3)) := by
    dsimp only [μ₁]
    rw [toOuterMeasure_toReal_eq_sum_ite, sum_prodPMF_mul]
    have hinner : ∀ rli : Fin t → Bool,
        ∑ π : Equiv.Perm (Fin t),
          (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
            (if (rli, π) ∈ E_small then (1 : ℝ) else 0) ≤
        ∏ j : Fin t, (if j ∈ Wi then (if rli j = true then (2 / 3 : ℝ) else 1) else 1) := by
      intro rli
      have hprod_eq : ∏ j : Fin t,
            (if j ∈ Wi then (if rli j = true then (2 / 3 : ℝ) else 1) else 1) =
          (2 / 3 : ℝ) ^ (Aof rli ∩ Wi).card := by
        rw [← Finset.prod_subset (Finset.subset_univ (Aof rli ∩ Wi))]
        · have hcongr : ∏ j ∈ Aof rli ∩ Wi,
              (if j ∈ Wi then (if rli j = true then (2 / 3 : ℝ) else 1) else 1) =
              ∏ _j ∈ Aof rli ∩ Wi, (2 / 3 : ℝ) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have ⟨hA, hW⟩ := Finset.mem_inter.1 hj
            have hr : rli j = true := (Finset.mem_filter.1 hA).2
            simp [hW, hr]
          rw [hcongr, Finset.prod_const]
        · intro j _ hjnot
          by_cases hW : j ∈ Wi
          · have hr : rli j = false := by
              cases h : rli j
              · rfl
              · exfalso
                exact hjnot (Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hW⟩)
            simp [hW, hr]
          · simp [hW]
      rw [hprod_eq]
      by_cases hc : (Aof rli).card ≤ M
      · let K := Aof rli ∩ Wi
        have hA2 : 2 * (Aof rli).card ≤ t := by omega
        have hK_le : K.card ≤ M := (Finset.card_le_card Finset.inter_subset_left).trans hc
        let slotOfK (x : {j // j ∈ K}) : Fin t :=
          slotOfMem (Aof rli) hA2 x.1 (Finset.mem_inter.1 x.2).1 side
        let l : List (Fin t) := K.attach.toList.map slotOfK
        have hl_len : l.length = K.card := by
          simp [l, Finset.length_toList]
        have hl_nodup : l.Nodup := by
          refine (Finset.nodup_toList K.attach).map ?_
          intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
          have h := slotOfMem_injective (Aof rli) hA2 (Finset.mem_inter.1 hj₁).1
            (Finset.mem_inter.1 hj₂).1 heq
          exact Subtype.ext h.1
        let B (u : Fin t) : Finset (Fin t) :=
          if h : ∃ x : {j // j ∈ K}, slotOfK x = u then (Ti h.choose.1)ᶜ else Finset.univ
        have hB_card : ∀ u ∈ l, (B u).card ≤ t / 2 := by
          intro u hu
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 hu
          have hex : ∃ y : {j // j ∈ K}, slotOfK y = slotOfK x := ⟨x, rfl⟩
          simp only [B, hex, ↓reduceDIte]
          have hxW : hex.choose.1 ∈ Wi := (Finset.mem_inter.1 hex.choose.2).2
          have hTi_ge := hTi hex.choose.1 hxW
          have hcompl_card : ((Ti hex.choose.1)ᶜ).card = t - (Ti hex.choose.1).card := by
            rw [Finset.card_compl, Fintype.card_fin]
          rw [hcompl_card]
          have h2Ti : t ≤ 2 * (Ti hex.choose.1).card := by
            have : (t : ℝ) ≤ ((2 * (Ti hex.choose.1).card : ℕ) : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          omega
        have hsubP : {π : Equiv.Perm (Fin t) | (rli, π) ∈ E_small} ⊆
            {π : Equiv.Perm (Fin t) | ∀ u ∈ l, π u ∈ B u} := by
          intro π hπ u hu
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 hu
          have hex : ∃ y : {j // j ∈ K}, slotOfK y = slotOfK x := ⟨x, rfl⟩
          simp only [B, hex, ↓reduceDIte, Finset.mem_compl]
          have heq_y : hex.choose = x := by
            have h := slotOfMem_injective (Aof rli) hA2
              (Finset.mem_inter.1 hex.choose.2).1 (Finset.mem_inter.1 x.2).1 hex.choose_spec
            exact Subtype.ext h.1
          rw [heq_y]
          have hxA : rli x.1 = true := (Finset.mem_filter.1 (Finset.mem_inter.1 x.2).1).2
          have hxW : x.1 ∈ Wi := (Finset.mem_inter.1 x.2).2
          exact hπ.2 x.1 hxW hxA hc
        have hrew : ∑ π : Equiv.Perm (Fin t),
              (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
                (if (rli, π) ∈ E_small then (1 : ℝ) else 0) =
            ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure
              {π | (rli, π) ∈ E_small}).toReal := by
          rw [toOuterMeasure_toReal_eq_sum_ite]
          rfl
        rw [hrew]
        have hperm := (toOuterMeasure_mono_toReal _ hsubP).trans
          (uniformPerm_prob_forall_mem_le l hl_nodup B (t / 2) hB_card (by omega))
        rw [hl_len] at hperm
        have hfrac : ((t / 2 : ℕ) : ℝ) / ((t - K.card : ℕ) : ℝ) ≤ 2 / 3 := by
          have hden : (0 : ℝ) < ((t - K.card : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
          rw [div_le_div_iff₀ hden (by norm_num)]
          have hnat : (t / 2) * 3 ≤ 2 * (t - K.card) := by omega
          exact_mod_cast hnat
        exact hperm.trans (pow_le_pow_left₀ (by positivity) hfrac K.card)
      · have hzero : ∀ π : Equiv.Perm (Fin t), (rli, π) ∉ E_small :=
          fun _ h => hc h.1
        have hsum0 : ∑ π : Equiv.Perm (Fin t),
            (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
              (if (rli, π) ∈ E_small then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun π _ => by simp [hzero π]
        rw [hsum0]
        positivity
    calc ∑ rli : Fin t → Bool,
          ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1) rli).toReal *
            ∑ π : Equiv.Perm (Fin t),
              (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal *
                (if (rli, π) ∈ E_small then (1 : ℝ) else 0)
        ≤ ∑ rli : Fin t → Bool,
          ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1) rli).toReal *
            ∏ j : Fin t, (if j ∈ Wi then (if rli j = true then (2 / 3 : ℝ) else 1) else 1) :=
          Finset.sum_le_sum fun rli _ =>
            mul_le_mul_of_nonneg_left (hinner rli) ENNReal.toReal_nonneg
      _ = ∏ j : Fin t, ∑ b : Bool,
            (bernoulliPMF p hp0 hp1 b).toReal *
              (if j ∈ Wi then (if b = true then (2 / 3 : ℝ) else 1) else 1) :=
          sum_pi_mul_prod (fun _ : Fin t => bernoulliPMF p hp0 hp1)
            (fun j b => if j ∈ Wi then (if b = true then (2 / 3 : ℝ) else 1) else 1)
      _ = (1 - p / 3) ^ Wi.card := by
          rw [← Finset.prod_subset (Finset.subset_univ Wi)]
          · have hcongr : ∏ j ∈ Wi, ∑ b : Bool,
                (bernoulliPMF p hp0 hp1 b).toReal *
                  (if j ∈ Wi then (if b = true then (2 / 3 : ℝ) else 1) else 1) =
                ∏ _j ∈ Wi, (1 - p / 3) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [Fintype.sum_bool]
              simp only [hj, ↓reduceIte, Bool.false_eq_true, bernoulliPMF_true_toReal,
                bernoulliPMF_false_toReal, mul_one]
              ring
            rw [hcongr, Finset.prod_const]
          · intro j _ hj
            rw [Fintype.sum_bool]
            simp only [hj, ↓reduceIte, mul_one, bernoulliPMF_true_toReal,
              bernoulliPMF_false_toReal]
            ring
      _ ≤ Real.exp (-(p * (Wi.card : ℝ) / 3)) :=
          Real.one_sub_pow_le_exp (by linarith) (by ring_nf; exact le_rfl)
  have hu := (toOuterMeasure_mono_toReal μ₁ hsub).trans (toOuterMeasure_union_toReal_le μ₁ _ _)
  linarith

/-- Items (iv) and (v) unified (`side = false` for `L`, `side = true` for `R`): a clause with
`> w` `L`-important (or `R`-important) pairs survives `ρ` with probability at most
`exp (-p w / 3) + 2 s exp (-p t / 3)`. -/
private theorem lemma15_case_LR {n r s t : ℕ} {p w : ℝ}
    (hs : 2 ≤ s) (ht : 4 ≤ t) (hst : s ≤ t)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw0 : 0 ≤ w) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (M : ℕ) (hMfloor : Nat.floor (2 * p * (t : ℝ)) ≤ M) (hM4 : 4 * M < t)
    (h19 : Real.exp (Real.exp (Real.log (t : ℝ) - p * (t : ℝ) / 3)) < 2)
    (side : Bool) (E : Clause (RefVar n r s t))
    [DecidablePred fun u : Fin (s - 1) × Fin t =>
      if side then isRImportant E u.1 u.2 else isLImportant E u.1 u.2]
    (hgt : w < ((Finset.univ.filter fun u : Fin (s - 1) × Fin t =>
      if side then isRImportant E u.1 u.2 else isLImportant E u.1 u.2).card : ℝ)) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ¬ ClauseSatBy (ω.toPartialAssign (by omega) M (by omega)) E}).toReal ≤
      Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by
  classical
  have hM : 2 * M ≤ t := by omega
  let varOf (i : Fin (s - 1)) (j j' : Fin t) : RefVar n r s t :=
    if side then RefVar.R i j j' else RefVar.L i j j'
  let W := Finset.univ.filter fun u : Fin (s - 1) × Fin t =>
    if side then isRImportant E u.1 u.2 else isLImportant E u.1 u.2
  let Wi (i : Fin (s - 1)) : Finset (Fin t) := Finset.univ.filter fun j => (i, j) ∈ W
  let S : Finset (Fin (s - 1)) := Finset.univ.filter fun i => 0 < (Wi i).card
  have hsum_Wi : ∑ i ∈ S, (Wi i).card = W.card := by
    have h1 : ∑ i : Fin (s - 1), (Wi i).card = W.card := by
      have hcard : ∀ i : Fin (s - 1),
          (Wi i).card = (W.filter fun u => u.1 = i).card := fun i => by
        refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
        · intro j hj
          simp only [Wi, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj, trivial⟩
        · intro j₁ _ j₂ _ h; exact (Prod.mk.inj h).2
        · intro ⟨i', j'⟩ h'
          simp only [Finset.mem_filter] at h'
          rcases h' with ⟨hW', rfl⟩
          exact ⟨j', by simp [Wi, hW'], rfl⟩
      simp_rw [hcard]
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨i, j⟩; simp
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hne ((Finset.mem_filter.1 hu1).2.symm.trans (Finset.mem_filter.1 hu2).2)
    rw [← h1]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.pos_iff_ne_zero, not_not] at hi
    exact hi
  have hS_pos : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hSe, Finset.sum_empty] at hsum_Wi
    have hW0 : W.card = 0 := hsum_Wi.symm
    have hgt' : w < (W.card : ℝ) := hgt
    rw [hW0, Nat.cast_zero] at hgt'
    linarith
  let Ti (i : Fin (s - 1)) (j : Fin t) : Finset (Fin t) :=
    if h : ∃ j' : Fin t, (varOf i j j', false) ∈ E then
      Finset.univ.erase h.choose
    else
      Finset.univ.filter fun j' : Fin t => (varOf i j j', true) ∈ E
  have hTi_card : ∀ (i : Fin (s - 1)) (j : Fin t), j ∈ Wi i →
      (t : ℝ) / 2 ≤ ((Ti i j).card : ℝ) := by
    intro i j hj
    have hW : (i, j) ∈ W := (Finset.mem_filter.1 hj).2
    have himp : if side then isRImportant E i j else isLImportant E i j :=
      (Finset.mem_filter.1 hW).2
    dsimp only [Ti]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have : (t : ℝ) - 1 = ((t - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
      linarith
    · cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, varOf] at himp h ⊢
        exact card_pos_L_ge_of_isLImportant himp h
      · simp only [↓reduceIte, varOf] at himp h ⊢
        exact card_pos_R_ge_of_isRImportant himp h
  have hTi_sat : ∀ (ω : RestrictionSample n r s t) (i : Fin (s - 1)) (j y : Fin t),
      ω.levelInj M hM i j side = some y → y ∈ Ti i j →
        ClauseSatBy (ω.toPartialAssign (by omega) M hM) E := by
    intro ω i j y hlinj hmemT
    have hset : ∀ j' : Fin t,
        ω.toPartialAssign (by omega) M hM (varOf i j j') = some (decide (j' = y)) := by
      intro j'
      cases side with
      | false =>
        exact ω.toPartialAssign_L_set (hs := by omega) (M := M) (hM := hM) hlinj j'
      | true =>
        exact ω.toPartialAssign_R_set (hs := by omega) (M := M) (hM := hM) hlinj j'
    dsimp only [Ti] at hmemT
    split_ifs at hmemT with h
    · have hne : y ≠ h.choose := (Finset.mem_erase.1 hmemT).1
      refine ⟨(varOf i j h.choose, false), h.choose_spec, ?_⟩
      rw [hset h.choose]
      simp [Ne.symm hne]
    · have hm : (varOf i j y, true) ∈ E := (Finset.mem_filter.1 hmemT).2
      refine ⟨(varOf i j y, true), hm, ?_⟩
      rw [hset y]
      simp
  let Ei (i : Fin (s - 1)) : Set ((Fin t → Bool) × Equiv.Perm (Fin t)) :=
    {x | ∀ j ∈ Wi i, (hj : x.1 j = true) →
      (hc : (Finset.univ.filter fun j' => x.1 j' = true).card ≤ M) →
      x.2 (slotOfMem (Finset.univ.filter fun j' => x.1 j' = true) (by omega) j
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) side) ∉ Ti i j}
  have hsub : {ω : RestrictionSample n r s t |
      ¬ ClauseSatBy (ω.toPartialAssign (by omega) M hM) E} ⊆
      {ω | (ω.aRL, ω.perm) ∈ {x | ∀ i ∈ S, (x.1 i, x.2 i) ∈ Ei i}} := by
    intro ω hnsat i _ j _ hj hc hmemT
    apply hnsat
    refine hTi_sat ω i j _ ?_ hmemT
    have hjA : j ∈ ω.levelA i := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    have hc' : (ω.levelA i).card ≤ M := hc
    exact ω.levelInj_eq_some_of_mem M hM hc' hjA side
  refine (toOuterMeasure_mono_toReal _ hsub).trans ?_
  rw [restrictionPMF_toOuterMeasure_rlPerm, rlPerm_indep_levels]
  let a (i : Fin (s - 1)) : ℝ := Real.exp (-(p * ((Wi i).card : ℝ) / 3))
  let b : ℝ := Real.exp (-(p * (t : ℝ) / 3))
  have hfac : ∀ i ∈ S,
      ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure (Ei i)).toReal ≤ a i + b :=
    fun i _ => single_level_LR_avoid_le ht hp0 hp1 M hMfloor hM4 side (Wi i) (Ti i) (hTi_card i)
  have hprod1 : ∏ i ∈ S,
      ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure (Ei i)).toReal ≤
      ∏ i ∈ S, (a i + b) :=
    Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) hfac
  have ha0 : ∀ i ∈ S, 0 ≤ a i := fun _ _ => (Real.exp_pos _).le
  have ha1 : ∀ i ∈ S, a i ≤ 1 := fun i _ =>
    Real.exp_le_one_iff.2 (by
      have hWnn : (0 : ℝ) ≤ ((Wi i).card : ℝ) := Nat.cast_nonneg _
      nlinarith)
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hprod2 := hprod1.trans (prod_add_le_prod_add_pow_sub_one S a b ha0 ha1 hb0)
  have hfirst : ∏ i ∈ S, a i ≤ Real.exp (-(p * w / 3)) := by
    have hpe : ∏ i ∈ S, a i = Real.exp (-(p * (W.card : ℝ) / 3)) := by
      dsimp only [a]
      rw [← Real.exp_sum]
      congr 1
      have hcast : (∑ i ∈ S, ((Wi i).card : ℝ)) = (W.card : ℝ) := by
        exact_mod_cast hsum_Wi
      calc ∑ i ∈ S, -(p * ((Wi i).card : ℝ) / 3)
          = -(p / 3) * ∑ i ∈ S, ((Wi i).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = -(p * (W.card : ℝ) / 3) := by rw [hcast]; ring
    rw [hpe]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hsecond : (1 + b) ^ S.card - 1 ≤ 2 * (s : ℝ) * b := by
    have h1 := one_add_pow_sub_one_le hb0 hS_pos
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
    have htb : (t : ℝ) * b = Real.exp (Real.log (t : ℝ) - p * (t : ℝ) / 3) := by
      dsimp only [b]
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log htpos]
    have hSc_le_s : S.card ≤ s := by
      have h1' : S.card ≤ s - 1 :=
        (Finset.card_le_univ S).trans_eq (Fintype.card_fin (s - 1))
      omega
    have hpow_le : (1 + b) ^ (S.card - 1) ≤ 2 := by
      have ha : (1 + b) ^ (S.card - 1) ≤ (Real.exp b) ^ (S.card - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp b]) _
      have hb' : (Real.exp b) ^ (S.card - 1) = Real.exp (((S.card - 1 : ℕ) : ℝ) * b) := by
        rw [← Real.exp_nat_mul]
      have hc : ((S.card - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (show S.card - 1 ≤ t by omega)
      have hd : Real.exp (((S.card - 1 : ℕ) : ℝ) * b) ≤ Real.exp ((t : ℝ) * b) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hb0)
      rw [htb] at hd
      exact (ha.trans_eq hb').trans (hd.trans h19.le)
    have hSc_r : (S.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hSc_le_s
    calc (1 + b) ^ S.card - 1
        ≤ (S.card : ℝ) * b * (1 + b) ^ (S.card - 1) := h1
      _ ≤ (S.card : ℝ) * b * 2 :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg _) hb0)
      _ ≤ (s : ℝ) * b * 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSc_r hb0) (by norm_num)
      _ = 2 * (s : ℝ) * b := by ring
  linarith

/-- Item (vi): a clause containing `> t / 4` positive literals `I(j, m)` for a fixed `m` survives
`ρ` with probability `≤ exp (-p t / (8 max r n))` (for `p ≤ 1 / 2`). -/
private theorem lemma15_case_posI {n r s t : ℕ} {p : ℝ}
    (hs : 0 < s) (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (M : ℕ) (hM : 2 * M ≤ t) (E : Clause (RefVar n r s t)) (m : Fin r)
    (hgt : (t : ℝ) / 4 <
      ((Finset.univ.filter fun j : Fin t => (RefVar.I j m, true) ∈ E).card : ℝ)) :
    ((restrictionPMF n r s t p hp0 (by linarith) hn hr).toOuterMeasure
        {ω | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E}).toReal ≤
      Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))) := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let S := Finset.univ.filter fun j : Fin t => (RefVar.I j m, true) ∈ E
  let BadI : Set (Bool × Fin r) := {x | ¬ (x.1 = true ∧ x.2 ∈ ({m} : Finset (Fin r)))}
  have hsub : {ω : RestrictionSample n r s t | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E} ⊆
      {ω | ∀ j ∈ S, ω.aD ⟨0, hs⟩ j = true ∨ ω.iSamp j ∈ BadI} := by
    intro ω hnsat j hj
    cases haD : ω.aD ⟨0, hs⟩ j with
    | true => exact Or.inl rfl
    | false =>
      refine Or.inr ?_
      rintro ⟨haI, hm⟩
      have hmeq : ω.valI j = m := Finset.mem_singleton.1 hm
      apply hnsat
      refine ⟨(RefVar.I j m, true), (Finset.mem_filter.1 hj).2, ?_⟩
      rw [ω.toPartialAssign_I_set (hs := hs) (M := M) (hM := hM) haI haD m, hmeq]
      simp
  have hq : ∀ j ∈ S,
      ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin r))).toOuterMeasure
        BadI).toReal ≤ 1 - p / (r : ℝ) := by
    intro _ _
    rw [show BadI = _ from rfl, prob_prodPMF_avoid_finset hp0 hp1 {m}, Finset.card_singleton,
      Fintype.card_fin]
    simp [div_eq_mul_inv]
  have hbound := (toOuterMeasure_mono_toReal _ hsub).trans
    (dI_coupled_avoid_le hs hp0 hp1 hn hr S (fun _ => BadI) (fun _ => 1 - p / (r : ℝ)) hq)
  rw [Finset.prod_const] at hbound
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
  have hmax_pos : (0 : ℝ) < ((max r n : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hr_le_max : (r : ℝ) ≤ ((max r n : ℕ) : ℝ) := by exact_mod_cast le_max_left r n
  have hbase : p + (1 - p) * (1 - p / (r : ℝ)) ≤ 1 - p / (2 * (r : ℝ)) := by
    have hdiff : (1 - p / (2 * (r : ℝ))) - (p + (1 - p) * (1 - p / (r : ℝ))) =
        p * (1 - 2 * p) / (2 * (r : ℝ)) := by
      field_simp; ring
    have hnn : 0 ≤ p * (1 - 2 * p) / (2 * (r : ℝ)) := by
      have : 0 ≤ 1 - 2 * p := by linarith
      positivity
    linarith
  have hbase_nn : 0 ≤ p + (1 - p) * (1 - p / (r : ℝ)) := by
    have hpr : p / (r : ℝ) ≤ 1 := by
      rw [div_le_one hrpos]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    nlinarith
  have hpow : (p + (1 - p) * (1 - p / (r : ℝ))) ^ S.card ≤ (1 - p / (2 * (r : ℝ))) ^ S.card :=
    pow_le_pow_left₀ hbase_nn hbase S.card
  have hpr1 : p / (2 * (r : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hexp_ge : p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)) ≤ (S.card : ℝ) * (p / (2 * (r : ℝ))) := by
    calc p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ))
        ≤ p * (t : ℝ) / (8 * (r : ℝ)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = ((t : ℝ) / 4) * (p / (2 * (r : ℝ))) := by ring
      _ ≤ (S.card : ℝ) * (p / (2 * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right hgt.le (by positivity)
  exact (hbound.trans hpow).trans (Real.one_sub_pow_le_exp hpr1 hexp_ge)

/-- Item (vii): a clause containing `> t / 4` positive literals `V(i, j, k)` for fixed `i, k`
survives `ρ` with probability `≤ exp (-p t / (8 max r n))`. -/
private theorem lemma15_case_posV {n r s t : ℕ} {p : ℝ}
    (hs : 0 < s) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (M : ℕ) (hM : 2 * M ≤ t) (E : Clause (RefVar n r s t)) (i : Fin (s - 1)) (k : Fin n)
    (hgt : (t : ℝ) / 4 <
      ((Finset.univ.filter fun j : Fin t => (RefVar.V i j k, true) ∈ E).card : ℝ)) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E}).toReal ≤
      Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S := Finset.univ.filter fun j : Fin t => (RefVar.V i j k, true) ∈ E
  let W : Finset (Fin (s - 1) × Fin t) := S.image fun j => (i, j)
  have hW_card : W.card = S.card :=
    Finset.card_image_of_injective S fun _ _ h => (Prod.mk.inj h).2
  let BadV : Set (Bool × Fin n) := {x | ¬ (x.1 = true ∧ x.2 ∈ ({k} : Finset (Fin n)))}
  have hsub : {ω : RestrictionSample n r s t | ¬ ClauseSatBy (ω.toPartialAssign hs M hM) E} ⊆
      {ω | ω.vSamp ∈ {v | ∀ u ∈ W, v u ∈ BadV}} := by
    intro ω hnsat
    simp only [Set.mem_ofPred_eq] at hnsat ⊢
    intro u hu ⟨haV, hk⟩
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 hu
    have hkeq : ω.valV i j = k := Finset.mem_singleton.1 hk
    apply hnsat
    refine ⟨(RefVar.V i j k, true), (Finset.mem_filter.1 hjS).2, ?_⟩
    rw [ω.toPartialAssign_V_set (hs := hs) (M := M) (hM := hM) haV k, hkeq]
    simp
  refine (toOuterMeasure_mono_toReal _ hsub).trans ?_
  rw [restrictionPMF_toOuterMeasure_v, vSampPMF_forall]
  have hfac : ∀ u ∈ W,
      ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin n))).toOuterMeasure
        BadV).toReal = 1 - p / (n : ℝ) := by
    intro _ _
    rw [show BadV = _ from rfl, prob_prodPMF_avoid_finset hp0 hp1 {k}, Finset.card_singleton,
      Fintype.card_fin]
    simp [div_eq_mul_inv]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, hW_card]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_le_max : (n : ℝ) ≤ ((max r n : ℕ) : ℝ) := by exact_mod_cast le_max_right r n
  have hpn1 : p / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hexp_ge : p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)) ≤ (S.card : ℝ) * (p / (n : ℝ)) := by
    calc p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ))
        ≤ p * (t : ℝ) / (8 * (n : ℝ)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ p * (t : ℝ) / (4 * (n : ℝ)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = ((t : ℝ) / 4) * (p / (n : ℝ)) := by ring
      _ ≤ (S.card : ℝ) * (p / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hgt.le (by positivity)
  exact Real.one_sub_pow_le_exp hpn1 hexp_ge

/-! ### Lemma 15 and existence of a good restriction -/

/-- **Lemma 15 (single clause)**: Any clause violating `GoodClauseLemma15 w` survives the random
restriction `ρ` with probability at most
`max (exp (-p w / 3) + 2 s exp (-p t / 3)) (exp (-p t / (8 max r n)))`. -/
theorem lemma15_clause_bound {n r s t : ℕ} {p w : ℝ}
    (hs : 2 ≤ s) (ht : 4 ≤ t) (hst : s ≤ t)
    (hp0 : 0 ≤ p) (hp13 : p ≤ 1 / 3) (hw0 : 0 ≤ w) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (M : ℕ) (hMfloor : Nat.floor (2 * p * (t : ℝ)) ≤ M) (hM4 : 4 * M < t)
    (h19 : Real.exp (Real.exp (Real.log (t : ℝ) - p * (t : ℝ) / 3)) < 2)
    (E : Clause (RefVar n r s t)) (hbad : ¬ RestrictionSample.GoodClauseLemma15 w E) :
    ((restrictionPMF n r s t p hp0 (by linarith) hn (by omega)).toOuterMeasure
        {ω | ¬ ClauseSatBy (ω.toPartialAssign (by omega) M (by omega)) E}).toReal ≤
      max (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
          (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ))))) := by
  classical
  have hM : 2 * M ≤ t := by omega
  have hp1 : p ≤ 1 := by linarith
  have hnn : 0 ≤ 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) := by positivity
  by_contra hlt_max
  push Not at hlt_max
  apply hbad
  refine RestrictionSample.goodClauseLemma15_of_bounds ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · by_contra hgt; push Not at hgt
    have h1 := lemma15_case_D (by omega) hp0 hp1 hn (by omega) M hM E hgt
    linarith [le_max_left
      (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
      (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))))]
  · by_contra hgt; push Not at hgt
    have h1 := lemma15_case_I (by omega) hp0 hp13 hn hr M hM E hgt
    linarith [le_max_left
      (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
      (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))))]
  · by_contra hgt; push Not at hgt
    have h1 := lemma15_case_V (by omega) hp0 hp1 hn (by omega) M hM E hgt
    linarith [le_max_left
      (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
      (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))))]
  · by_contra hgt; push Not at hgt
    have h1 := lemma15_case_LR hs ht hst hp0 hp1 hw0 hn (by omega) M hMfloor hM4 h19 false E
      (by simpa using hgt)
    linarith [le_max_left
      (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
      (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))))]
  · by_contra hgt; push Not at hgt
    have h1 := lemma15_case_LR hs ht hst hp0 hp1 hw0 hn (by omega) M hMfloor hM4 h19 true E
      (by simpa using hgt)
    linarith [le_max_left
      (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
      (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))))]
  · intro m; by_contra hgt; push Not at hgt
    have h1 := lemma15_case_posI (by omega) hp0 (by linarith) hn (by omega) M hM E m hgt
    linarith [le_max_right
      (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
      (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))))]
  · intro i k _ _; by_contra hgt; push Not at hgt
    have h1 := lemma15_case_posV (by omega) hp0 hp1 hn (by omega) M hM E i k hgt
    linarith [le_max_right
      (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
      (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))))]

/-- **Lemma 15**: For any clause list `ls` (e.g., a resolution refutation `Π`), the probability
that `GoodProofLemma15 w (ω.toPartialAssign ...) ls` fails is at most
`ls.length * max (exp (-p w / 3) + 2 s exp (-p t / 3)) (exp (-p t / (8 max r n)))`. -/
theorem lemma15_prob_bound {n r s t : ℕ} {p w : ℝ}
    (hs : 2 ≤ s) (ht : 4 ≤ t) (hst : s ≤ t)
    (hp0 : 0 ≤ p) (hp13 : p ≤ 1 / 3) (hw0 : 0 ≤ w) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (M : ℕ) (hMfloor : Nat.floor (2 * p * (t : ℝ)) ≤ M) (hM4 : 4 * M < t)
    (h19 : Real.exp (Real.exp (Real.log (t : ℝ) - p * (t : ℝ) / 3)) < 2)
    (ls : List (Clause (RefVar n r s t))) :
    ((restrictionPMF n r s t p hp0 (by linarith) hn (by omega)).toOuterMeasure
        {ω | ¬ RestrictionSample.GoodProofLemma15 w
          (ω.toPartialAssign (by omega) M (by omega)) ls}).toReal ≤
      (ls.length : ℝ) *
        max (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
            (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ))))) := by
  classical
  let μ := restrictionPMF n r s t p hp0 (by linarith) hn (by omega)
  let B : Finset (Clause (RefVar n r s t)) :=
    ls.toFinset.filter fun E => ¬ RestrictionSample.GoodClauseLemma15 w E
  let Q : ℝ := max (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
    (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))))
  have hQ0 : 0 ≤ Q := le_trans (Real.exp_pos _).le (le_max_right _ _)
  have hsub : {ω : RestrictionSample n r s t |
        ¬ RestrictionSample.GoodProofLemma15 w (ω.toPartialAssign (by omega) M (by omega)) ls} ⊆
      ⋃ E ∈ B, {ω | ¬ ClauseSatBy (ω.toPartialAssign (by omega) M (by omega)) E} := by
    intro ω hω
    obtain ⟨E, hEls, hnsat, hbad⟩ :=
      RestrictionSample.exists_unsat_not_good_of_not_goodProofLemma15 hω
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hEls, hbad⟩) hnsat
  have hcard : (B.card : ℝ) ≤ (ls.length : ℝ) := by
    have h1 : B.card ≤ ls.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : ls.toFinset.card ≤ ls.length := List.toFinset_card_le ls
    exact_mod_cast (h1.trans h2)
  refine ((toOuterMeasure_mono_toReal μ hsub).trans
    (toOuterMeasure_biUnion_toReal_le μ B _)).trans ?_
  calc ∑ E ∈ B, (μ.toOuterMeasure
        {ω | ¬ ClauseSatBy (ω.toPartialAssign (by omega) M (by omega)) E}).toReal
      ≤ ∑ _E ∈ B, Q := Finset.sum_le_sum fun E hE =>
        lemma15_clause_bound hs ht hst hp0 hp13 hw0 hn hr M hMfloor hM4 h19 E
          (Finset.mem_filter.1 hE).2
    _ = (B.card : ℝ) * Q := by simp
    _ ≤ (ls.length : ℝ) * Q := mul_le_mul_of_nonneg_right hcard hQ0

/-- **Existence of a good restriction** (combining `exists_params_inequalities`, Lemma 11,
repaired Lemma 13, and Lemma 15): for every `ε > 0`, there exist `δ > 0` and `t₀ ≥ 4` such that
whenever `t ≥ s ≥ n + 1`, `r ≥ 2`, `n ≥ 2`, `t ≥ (max r n) ^ (3 + ε)`, `t ≥ t₀`, and `ls` has
length `≤ 2 ^ (t ^ δ)`, there exists a sample `ω` satisfying Lemma 11 (`M = ⌊2 p t⌋`), repaired
Lemma 13, and Lemma 15 (`w = t ^ (4/5)`), with `10 p t + 4 w < t / 4`. -/
theorem exists_good_restriction {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧
      ∀ (n r s t : ℕ) (hst : s ≤ t) (hns : n + 1 ≤ s) (hr2 : 2 ≤ r) (hn2 : 2 ≤ n)
        (_htr : ((max r n : ℕ) : ℝ) ^ (3 + ε) ≤ (t : ℝ)) (_ht0 : t₀ ≤ t)
        (ls : List (Clause (RefVar n r s t))),
        (ls.length : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) ^ δ) →
        let p := paramP ε t
        let w := paramW t
        let M := Nat.floor (2 * p * (t : ℝ))
        ∃ (hM : 2 * M ≤ t),
          10 * p * (t : ℝ) + 4 * w < (t : ℝ) / 4 ∧
          ∃ ω : RestrictionSample n r s t,
            ω.GoodLemma11 M ∧
            ω.GoodLemma13Repaired (by omega) (by omega) M hM ∧
            RestrictionSample.GoodProofLemma15 w (ω.toPartialAssign (by omega) M hM) ls := by
  obtain ⟨δ, hδ, t₀, ht₀, hparams⟩ := exists_params_inequalities hε
  refine ⟨δ, hδ, t₀, ht₀, ?_⟩
  intro n r s t hst hns hr2 hn2 htr ht0 ls hlen
  obtain ⟨h17, h18, h19⟩ := hparams n r s t hst hns hr2 hn2 htr ht0
  dsimp only at h17 h18 h19 ⊢
  let p := paramP ε t
  let w := paramW t
  let M := Nat.floor (2 * p * (t : ℝ))
  have ht4 : 4 ≤ t := le_trans ht₀ ht0
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
  have hp0 : 0 ≤ p := (paramP_pos (by omega)).le
  have hw0 : 0 ≤ w := (paramW_pos (by omega)).le
  have hp13 : p ≤ 1 / 3 := by
    have : 10 * p * (t : ℝ) < (t : ℝ) / 4 := by linarith
    nlinarith
  have hp1 : p ≤ 1 := by linarith
  have hM_le_r : (M : ℝ) ≤ 2 * p * (t : ℝ) := Nat.floor_le (by positivity)
  have hM4 : 4 * M < t := by
    have : ((4 * M : ℕ) : ℝ) < (t : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hM : 2 * M ≤ t := by omega
  refine ⟨hM, h18, ?_⟩
  let μ := restrictionPMF n r s t p hp0 hp1 hn2 (by omega)
  let G : Set (RestrictionSample n r s t) :=
    {ω | ω.GoodLemma11 M ∧ ω.GoodLemma13Repaired (by omega) (by omega) M hM ∧
      RestrictionSample.GoodProofLemma15 w (ω.toPartialAssign (by omega) M hM) ls}
  let B11 : Set (RestrictionSample n r s t) := {ω | ¬ ω.GoodLemma11 M}
  let B13 : Set (RestrictionSample n r s t) :=
    {ω | ¬ ω.GoodLemma13Repaired (by omega) (by omega) M hM}
  let B15 : Set (RestrictionSample n r s t) :=
    {ω | ¬ RestrictionSample.GoodProofLemma15 w (ω.toPartialAssign (by omega) M hM) ls}
  have hcompl_sub : Gᶜ ⊆ B15 ∪ (B11 ∪ B13) := by
    intro ω hω
    by_cases h11 : ω.GoodLemma11 M
    · by_cases h13 : ω.GoodLemma13Repaired (by omega) (by omega) M hM
      · exact Or.inl fun h15 => hω ⟨h11, h13, h15⟩
      · exact Or.inr (Or.inr h13)
    · exact Or.inr (Or.inl h11)
  have h11_le := lemma11_prob_bound (n := n) (r := r) (s := s) (t := t)
    (by omega) hp0 hp1 hn2 (by omega)
  have h13_le := lemma13_repaired_prob_bound (n := n) (r := r) (s := s) (t := t)
    (by omega) (by omega) hp0 hp1 hn2 (by omega) M hM
  have h15_le := lemma15_prob_bound (n := n) (r := r) (s := s) (t := t)
    (by omega) ht4 hst hp0 hp13 hw0 hn2 hr2 M le_rfl hM4 h19 ls
  change (μ.toOuterMeasure B11).toReal ≤ _ at h11_le
  change (μ.toOuterMeasure B13).toReal ≤ _ at h13_le
  change (μ.toOuterMeasure B15).toReal ≤ _ at h15_le
  have hQ0 : 0 ≤ max (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
      (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ))))) :=
    le_trans (Real.exp_pos _).le (le_max_right _ _)
  have h15_le' : (μ.toOuterMeasure B15).toReal ≤
      max (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
          (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ))))) *
        (2 : ℝ) ^ ((t : ℝ) ^ δ) := by
    calc (μ.toOuterMeasure B15).toReal
        ≤ (ls.length : ℝ) * _ := h15_le
      _ ≤ (2 : ℝ) ^ ((t : ℝ) ^ δ) * _ := mul_le_mul_of_nonneg_right hlen hQ0
      _ = _ := mul_comm _ _
  have hu0 := toOuterMeasure_mono_toReal μ hcompl_sub
  have hu1 := toOuterMeasure_union_toReal_le μ B15 (B11 ∪ B13)
  have hu2 := toOuterMeasure_union_toReal_le μ B11 B13
  have hGc_lt : (μ.toOuterMeasure Gᶜ).toReal < 1 := by linarith
  have hG_pos : 0 < (μ.toOuterMeasure G).toReal := by
    have hsum := toOuterMeasure_toReal_add_compl μ G
    linarith
  obtain ⟨ω, hωG, _⟩ := (toOuterMeasure_toReal_pos_iff μ G).1 hG_pos
  exact ⟨ω, hωG⟩

end Papers.lipics_mfcs_2019_37
