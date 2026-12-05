module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Coviello Gonzalez, Marek Chrobak, "A
   Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips",
   arXiv:1908.09618, https://arxiv.org/abs/1908.09618. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_1908_09618.Coupling
public import Papers.arxiv_1908_09618.MixingGraph
public import Papers.arxiv_1908_09618.StepBuilder

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Converters for Intervals `S₂`, `S₄`, and `S₃` (Sections 4.1 and 4.2)

This module constructs and verifies the shared pure-integer step evaluator and extender-coupling
machinery, the `(i : 1/4, j : 1/2)`-converters `C²_{i,j}` and symmetric `(i : 1/2, j : 3/4)`-
converters `C⁴_{i,j}` (Section 4.1), and the `(i : 3/8, j : 5/8)`-converters `C³_{i,j}`
(Section 4.2) of Coviello Gonzalez and Chrobak (`arXiv:1908.09618`).

## Main definitions

- `Papers.arxiv_1908_09618.HasInteriorOutputs`: predicate that all output concentrations lie
  strictly in `(0, 1)`.
- `Papers.arxiv_1908_09618.ofNatSteps`: construct a mixing graph from an integer denominator `D`,
  a scaled integer source list, and a validated list of 1-1 mixing steps.
- `Papers.arxiv_1908_09618.converter2` and `converter4`: `(i : 1/4, j : 1/2)`- and
  `(i : 1/2, j : 3/4)`-converters for all `i, j ≥ 1`.
- `Papers.arxiv_1908_09618.converter3`: `(i : 3/8, j : 5/8)`-converters for all `i, j ≥ 1`.

## Main results

- `Papers.arxiv_1908_09618.couple_extender_spec`: exact input/output/size specification when
  coupling an extender onto a binary-input mixing graph with interior outputs.
- `Papers.arxiv_1908_09618.converter2_spec` and `converter4_spec`: validity, waste `≤ 1`,
  input balance (`#0 ≥ #1` for `C²`, `#1 ≥ #0` for `C⁴`), and linear mixer count `O(i + j)`.
- `Papers.arxiv_1908_09618.converter3_spec`: validity, waste `≤ 1` for `(i, j) ≠ (1, 1)`,
  uniqueness of `C³_{3,1}` among converters with input `{3:0, 2:1}`, and linear mixer count.
-/

public section

namespace Papers.arxiv_1908_09618

/-! ### Shared Multiset, Pure-`ℕ` Step Evaluator, and Extender-Coupling Machinery -/

/-- Every `G : MixingGraph` whose outputs all lie strictly in `(0, 1)` avoids `0` and `1` outputs.
-/
def HasInteriorOutputs (G : MixingGraph) : Prop :=
  ∀ x ∈ G.outputConfig, 0 < x ∧ x < 1

theorem hasInteriorOutputs_iff {G : MixingGraph} :
    HasInteriorOutputs G ↔ ∀ x ∈ G.outputConfig, 0 < x ∧ x < 1 := Iff.rfl

theorem hasInteriorOutputs_complement {G : MixingGraph} (h : HasInteriorOutputs G) :
    HasInteriorOutputs G.complement := by
  intro x hx
  rw [MixingGraph.outputConfig_complement] at hx
  rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases h y hy with ⟨h0, h1⟩
  constructor <;> linarith

/-- Sufficient count condition for `Multiset.replicate i α + Multiset.replicate j β ≤ M`. -/
theorem replicate_add_replicate_le_of_count {M : Configuration} {i j : ℕ} {α β : ℚ}
    (hne : α ≠ β) (hα : i ≤ M.count α) (hβ : j ≤ M.count β) :
    Multiset.replicate i α + Multiset.replicate j β ≤ M := by
  rw [Multiset.le_iff_count]
  intro x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : α = x
  · subst h1
    simp [hne.symm, hα]
  · by_cases h2 : β = x
    · subst h2
      simp [h1, hβ]
    · simp [h1, h2]

/-- Exact multiset specification for coupling an extender `X` onto a binary-input mixing graph `G`
with interior outputs (`0 < x < 1`). If `X.inputConfig = {a:0, b:1} + C_in` with
`C_in ≤ G.outputConfig` and `0, 1 ∉ C_in`, then `couple X G` adds `{a:0, b:1}` to `G.inputConfig`
and transforms `G.outputConfig` to `(G.outputConfig - C_in) + X.outputConfig`. -/
theorem couple_extender_spec {G X : MixingGraph} {a b : ℕ} {C_in : Configuration}
    (hbin : G.HasBinaryInputs) (hintG : HasInteriorOutputs G) (hintX : HasInteriorOutputs X)
    (hXin : X.inputConfig = Multiset.replicate a (0 : ℚ) + Multiset.replicate b (1 : ℚ) + C_in)
    (hCle : C_in ≤ G.outputConfig) :
    (MixingGraph.couple X G).HasBinaryInputs ∧
      HasInteriorOutputs (MixingGraph.couple X G) ∧
      (MixingGraph.couple X G).inputConfig =
        G.inputConfig + Multiset.replicate a (0 : ℚ) + Multiset.replicate b (1 : ℚ) ∧
      (MixingGraph.couple X G).outputConfig = (G.outputConfig - C_in) + X.outputConfig ∧
      (MixingGraph.couple X G).numSources = G.numSources + a + b ∧
      (MixingGraph.couple X G).numMixers = G.numMixers + X.numMixers := by
  have hG0 : G.outputConfig.count 0 = 0 :=
    Multiset.count_eq_zero.mpr (fun h => by linarith [(hintG 0 h).1])
  have hG1 : G.outputConfig.count 1 = 0 :=
    Multiset.count_eq_zero.mpr (fun h => by linarith [(hintG 1 h).2])
  have hC0 : C_in.count 0 = 0 := by
    have := Multiset.le_iff_count.mp hCle 0; omega
  have hC1 : C_in.count 1 = 0 := by
    have := Multiset.le_iff_count.mp hCle 1; omega
  have hsub_in : X.inputConfig - G.outputConfig =
      Multiset.replicate a (0 : ℚ) + Multiset.replicate b (1 : ℚ) := by
    rw [hXin, Multiset.ext]
    intro x
    rw [Multiset.count_sub, Multiset.count_add, Multiset.count_add,
      Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx0 : x = 0
    · subst hx0; simp [hG0, hC0]
    · by_cases hx1 : x = 1
      · subst hx1; simp [hG1, hC1]
      · have hle_x := Multiset.le_iff_count.mp hCle x
        have h0x : (0 : ℚ) ≠ x := Ne.symm hx0
        have h1x : (1 : ℚ) ≠ x := Ne.symm hx1
        simp only [h0x, h1x, ↓reduceIte, zero_add]
        omega
  have hsub_out : G.outputConfig - X.inputConfig = G.outputConfig - C_in := by
    rw [hXin, Multiset.ext]
    intro x
    rw [Multiset.count_sub, Multiset.count_sub, Multiset.count_add, Multiset.count_add,
      Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx0 : x = 0
    · subst hx0; simp [hG0]
    · by_cases hx1 : x = 1
      · subst hx1; simp [hG1]
      · have h0x : (0 : ℚ) ≠ x := Ne.symm hx0
        have h1x : (1 : ℚ) ≠ x := Ne.symm hx1
        simp [h0x, h1x]
  have hin_eq : (MixingGraph.couple X G).inputConfig =
      G.inputConfig + Multiset.replicate a (0 : ℚ) + Multiset.replicate b (1 : ℚ) := by
    rw [MixingGraph.inputConfig_couple, hsub_in, add_assoc]
  have hout_eq : (MixingGraph.couple X G).outputConfig =
      (G.outputConfig - C_in) + X.outputConfig := by
    rw [MixingGraph.outputConfig_couple, hsub_out]
  have hbin' : (MixingGraph.couple X G).HasBinaryInputs := by
    rw [MixingGraph.hasBinaryInputs_iff_forall_mem, hin_eq]
    intro x hx
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with (hG | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact (MixingGraph.hasBinaryInputs_iff_forall_mem G).mp hbin x hG
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hint' : HasInteriorOutputs (MixingGraph.couple X G) := by
    intro x hx
    rw [hout_eq, Multiset.mem_add] at hx
    rcases hx with hG | hX
    · exact hintG x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hG)
    · exact hintX x hX
  have hsrc : (MixingGraph.couple X G).numSources = G.numSources + a + b := by
    have hcard := congrArg Multiset.card hin_eq
    rw [MixingGraph.card_inputConfig, Multiset.card_add, Multiset.card_add,
      MixingGraph.card_inputConfig, Multiset.card_replicate, Multiset.card_replicate] at hcard
    exact hcard
  exact ⟨hbin', hint', hin_eq, hout_eq, hsrc, MixingGraph.numMixers_couple X G⟩

/-- Scaled rational concentration `n / D`. -/
@[expose] def scaleQ (D n : ℕ) : ℚ := (n : ℚ) / (D : ℚ)

theorem scaleQ_injective {D : ℕ} (hD : D ≠ 0) : Function.Injective (scaleQ D) := by
  intro a b h
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hmul : (a : ℚ) = (b : ℚ) := (div_left_inj₀ hDq).mp h
  exact Nat.cast_injective hmul

theorem scaleQ_zero (D : ℕ) : scaleQ D 0 = 0 := by
  simp [scaleQ]

theorem scaleQ_self {D : ℕ} (hD : D ≠ 0) : scaleQ D D = 1 := by
  simp [scaleQ, Nat.cast_ne_zero.mpr hD]

theorem scaleQ_eq_div (D n : ℕ) : scaleQ D n = (n : ℚ) / (D : ℚ) := rfl

/-- Pure-`ℕ` single 1-1 mixing step on a scaled integer concentration list. -/
@[expose] def listStepNat (v : List ℕ) (j₀ j₁ : ℕ) : List ℕ :=
  let avg := (v.getD j₀ 0 + v.getD j₁ 0) / 2
  (v.set j₀ avg).set j₁ avg

/-- Pure-`ℕ` evaluation of a list of 1-1 mixing steps on a scaled integer concentration list. -/
@[expose] def listEvalNat (v : List ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => v
  | (j₀, j₁) :: rest => listEvalNat (listStepNat v j₀ j₁) rest

/-- Boolean check that every mixing step combines two integers with even sum. -/
@[expose] def listStepsEven (v : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (j₀, j₁) :: rest =>
    decide ((v.getD j₀ 0 + v.getD j₁ 0) % 2 = 0) &&
      listStepsEven (listStepNat v j₀ j₁) rest

/-- Boolean bounds and distinctness check for 1-1 mixing steps on `s` slots. -/
@[expose] def listStepsValid (s : ℕ) (steps : List (ℕ × ℕ)) : Bool :=
  steps.all fun p => decide (p.1 < s ∧ p.2 < s ∧ p.1 ≠ p.2)

private theorem length_listStepNat (v : List ℕ) (j₀ j₁ : ℕ) :
    (listStepNat v j₀ j₁).length = v.length := by
  simp [listStepNat]

private theorem length_listEvalNat (v : List ℕ) (steps : List (ℕ × ℕ)) :
    (listEvalNat v steps).length = v.length := by
  induction steps generalizing v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j₀, j₁⟩
    exact (ih (listStepNat v j₀ j₁)).trans (length_listStepNat v j₀ j₁)

private theorem getD_eq_getElem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getD_listStepNat {v : List ℕ} {j₀ j₁ j : ℕ}
    (hj₀ : j₀ < v.length) (hj₁ : j₁ < v.length) (hj : j < v.length) :
    (listStepNat v j₀ j₁).getD j 0 =
      if j = j₀ ∨ j = j₁ then (v.getD j₀ 0 + v.getD j₁ 0) / 2 else v.getD j 0 := by
  unfold listStepNat
  dsimp only
  have hj₀' : j₀ < (v.set j₀ ((v.getD j₀ 0 + v.getD j₁ 0) / 2)).length := by simpa using hj₀
  have hj₁' : j₁ < (v.set j₀ ((v.getD j₀ 0 + v.getD j₁ 0) / 2)).length := by simpa using hj₁
  have hj' : j < ((v.set j₀ ((v.getD j₀ 0 + v.getD j₁ 0) / 2)).set j₁
      ((v.getD j₀ 0 + v.getD j₁ 0) / 2)).length := by simpa using hj
  rw [getD_eq_getElem_of_lt hj']
  by_cases h1 : j = j₁
  · subst h1
    simp [List.getElem_set_self]
  · rw [List.getElem_set_ne (Ne.symm h1)]
    by_cases h0 : j = j₀
    · subst h0
      simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm h0)]
      simp only [h0, h1, or_self, ↓reduceIte]
      exact (getD_eq_getElem_of_lt hj).symm

private def toFinSteps (s : ℕ) :
    (steps : List (ℕ × ℕ)) → listStepsValid s steps = true →
      { l : List (Fin s × Fin s) // l.length = steps.length ∧ ∀ p ∈ l, p.1 ≠ p.2 }
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | (j₀, j₁) :: rest, h =>
    have hpair : j₀ < s ∧ j₁ < s ∧ j₀ ≠ j₁ := by
      simp only [listStepsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have hrest : listStepsValid s rest = true := by
      simp only [listStepsValid, List.all_cons, Bool.and_eq_true] at h
      exact h.2
    let r := toFinSteps s rest hrest
    ⟨(⟨j₀, hpair.1⟩, ⟨j₁, hpair.2.1⟩) :: r.1, by simp [r.2.1], by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro heq; exact hpair.2.2 (congrArg Fin.val heq)
      · exact r.2.2 p hp'⟩

private theorem evalSteps_scaleQ_eq_listEvalNat (D s : ℕ) (v : List ℕ) (hv : v.length = s)
    (steps : List (ℕ × ℕ)) (hvalid : listStepsValid s steps = true)
    (heven : listStepsEven v steps = true) :
    MixingGraph.evalSteps (fun i : Fin s => scaleQ D (v.getD i.val 0))
        (toFinSteps s steps hvalid).1 =
      fun i : Fin s => scaleQ D ((listEvalNat v steps).getD i.val 0) := by
  induction steps generalizing v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j₀, j₁⟩
    simp only [listStepsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    simp only [listStepsEven, Bool.and_eq_true, decide_eq_true_eq] at heven
    have hv' : (listStepNat v j₀ j₁).length = s := (length_listStepNat v j₀ j₁).trans hv
    have hstep_eq :
        MixingGraph.stepVec (fun i : Fin s => scaleQ D (v.getD i.val 0))
          ⟨j₀, hvalid.1.1⟩ ⟨j₁, hvalid.1.2.1⟩ =
        fun i : Fin s => scaleQ D ((listStepNat v j₀ j₁).getD i.val 0) := by
      ext i
      rw [getD_listStepNat (by omega) (by omega) (by omega), MixingGraph.stepVec_apply]
      simp only [Fin.ext_iff]
      split_ifs with h
      · have h2 : 2 * ((v.getD j₀ 0 + v.getD j₁ 0) / 2) = v.getD j₀ 0 + v.getD j₁ 0 := by omega
        have h2q : (2 : ℚ) * (((v.getD j₀ 0 + v.getD j₁ 0) / 2 : ℕ) : ℚ) =
            (v.getD j₀ 0 : ℚ) + (v.getD j₁ 0 : ℚ) := by exact_mod_cast h2
        simp only [scaleQ]
        rw [← add_div, div_div, mul_comm (D : ℚ) 2, ← div_div, ← h2q,
          mul_div_cancel_left₀ _ (by norm_num)]
      · rfl
    change MixingGraph.evalSteps
      (MixingGraph.stepVec (fun i : Fin s => scaleQ D (v.getD i.val 0))
        ⟨j₀, hvalid.1.1⟩ ⟨j₁, hvalid.1.2.1⟩)
      (toFinSteps s rest hvalid.2).1 = _
    rw [hstep_eq]
    exact ih (listStepNat v j₀ j₁) hv' hvalid.2 heven.2

private theorem list_ofFn_scaleQ_getD (D s : ℕ) (w : List ℕ) (hw : w.length = s) :
    List.ofFn (fun i : Fin s => scaleQ D (w.getD i.val 0)) = w.map (scaleQ D) := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi1 hi2
    simp only [List.length_map] at hi2
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [getD_eq_getElem_of_lt hi2]

/-- Construct a mixing graph from an integer denominator `D`, scaled integer source list `v`, and
validated step list `steps`. -/
def ofNatSteps (D : ℕ) (v : List ℕ) (steps : List (ℕ × ℕ))
    (hvalid : listStepsValid v.length steps = true) : MixingGraph :=
  let fs := toFinSteps v.length steps hvalid
  MixingGraph.ofSteps (fun i : Fin v.length => scaleQ D (v.getD i.val 0)) fs.1 fs.2.2

/-- Exact multiset, source-count, and mixer-count specification of `ofNatSteps`. -/
theorem ofNatSteps_spec (D : ℕ) (v : List ℕ) (steps : List (ℕ × ℕ))
    (hvalid : listStepsValid v.length steps = true)
    (heven : listStepsEven v steps = true) :
    (ofNatSteps D v steps hvalid).inputConfig = ((v.map (scaleQ D)) : Multiset ℚ) ∧
      (ofNatSteps D v steps hvalid).outputConfig =
        (((listEvalNat v steps).map (scaleQ D)) : Multiset ℚ) ∧
      (ofNatSteps D v steps hvalid).numSources = v.length ∧
      (ofNatSteps D v steps hvalid).numMixers = steps.length := by
  unfold ofNatSteps
  refine ⟨?_, ?_, MixingGraph.numSources_ofSteps .., ?_⟩
  · rw [MixingGraph.inputConfig_ofSteps, MixingGraph.univ_val_map_eq_ofFn,
      list_ofFn_scaleQ_getD D v.length v rfl]
  · rw [MixingGraph.outputConfig_ofSteps, MixingGraph.univ_val_map_eq_ofFn,
      evalSteps_scaleQ_eq_listEvalNat D v.length v rfl steps hvalid heven,
      list_ofFn_scaleQ_getD D v.length (listEvalNat v steps) (length_listEvalNat v steps)]
  · rw [MixingGraph.numMixers_ofSteps, (toFinSteps v.length steps hvalid).2.1]

/-- Pure-`ℕ` multiset-equality certificate via sorted lists, lifted through `scaleQ D`. -/
theorem list_map_scaleQ_eq_of_sort {D : ℕ} {l₁ l₂ : List ℕ}
    (hsort : l₁.mergeSort (· ≤ ·) = l₂.mergeSort (· ≤ ·)) :
    ((l₁.map (scaleQ D) : List ℚ) : Multiset ℚ) = ((l₂.map (scaleQ D) : List ℚ) : Multiset ℚ) := by
  have hperm : l₁.Perm l₂ :=
    (List.mergeSort_perm l₁ _).symm.trans (hsort ▸ List.mergeSort_perm l₂ _)
  exact Multiset.coe_eq_coe.mpr (hperm.map (scaleQ D))

private theorem multiset_count_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Multiset α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (s.map f).count (f a) = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih]
    by_cases h : x = a
    · subst h; simp
    · have hne : f x ≠ f a := fun hfx => h (hf hfx)
      simp [Ne.symm h, Ne.symm hne]

/-- Pure-`ℕ` verification of binary-input interior-output converters built via `ofNatSteps`. -/
theorem verify_nat_converter {G : MixingGraph} {D : ℕ} (hD : D ≠ 0)
    (v : List ℕ) (steps : List (ℕ × ℕ))
    (hvalid : listStepsValid v.length steps = true)
    (hG : G = ofNatSteps D v steps hvalid)
    (heven : listStepsEven v steps = true)
    {i j a b k0 k1 s m : ℕ} (hab : a ≠ b)
    (hbin : v.all (fun n => decide (n = 0 ∨ n = D)) = true)
    (hint : (listEvalNat v steps).all (fun n => decide (0 < n ∧ n < D)) = true)
    (hi : i ≤ (listEvalNat v steps).count a)
    (hj : j ≤ (listEvalNat v steps).count b)
    (hc0 : v.count 0 = k0) (hc1 : v.count D = k1)
    (hs : v.length = s) (hm : steps.length = m) :
    IsConverter G i (scaleQ D a) j (scaleQ D b) ∧
      HasInteriorOutputs G ∧
      G.inputConfig.count 0 = k0 ∧
      G.inputConfig.count 1 = k1 ∧
      G.numSources = s ∧
      G.numMixers = m := by
  subst hG
  rcases ofNatSteps_spec D v steps hvalid heven with ⟨hin, hout, hsrc, hmix⟩
  have hDq : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  have hcnt : ∀ (l : List ℕ) (n : ℕ),
      ((l.map (scaleQ D) : List ℚ) : Multiset ℚ).count (scaleQ D n) = l.count n := by
    intro l n
    rw [← Multiset.map_coe, multiset_count_map_injective _ _ (scaleQ_injective hD),
      Multiset.coe_count]
  refine ⟨isConverter_mk ?_ (replicate_add_replicate_le_of_count
    (fun h => hab (scaleQ_injective hD h)) ?_ ?_), ?_, ?_, ?_, hsrc.trans hs, hmix.trans hm⟩
  · rw [MixingGraph.hasBinaryInputs_iff_forall_mem, hin]
    intro x hx
    rw [Multiset.mem_coe, List.mem_map] at hx
    rcases hx with ⟨n, hn, rfl⟩
    have hn' := List.all_eq_true.mp hbin n hn
    rw [decide_eq_true_eq] at hn'
    rcases hn' with rfl | rfl
    · exact Or.inl (scaleQ_zero D)
    · exact Or.inr (scaleQ_self hD)
  · rw [hout, hcnt]; exact hi
  · rw [hout, hcnt]; exact hj
  · intro x hx
    rw [hout, Multiset.mem_coe, List.mem_map] at hx
    rcases hx with ⟨n, hn, rfl⟩
    have hn' := List.all_eq_true.mp hint n hn
    rw [decide_eq_true_eq] at hn'
    refine ⟨div_pos (Nat.cast_pos.mpr hn'.1) hDq, ?_⟩
    rw [scaleQ, div_lt_iff₀ hDq, one_mul]
    exact Nat.cast_lt.mpr hn'.2
  · rw [hin, ← scaleQ_zero D, hcnt, hc0]
  · rw [hin, ← scaleQ_self hD, hcnt, hc1]

/-- Pure-`ℕ` verification of interior outputs for an extender built via `ofNatSteps`. -/
theorem verify_nat_interior {D : ℕ} (hD : D ≠ 0) (v : List ℕ) (steps : List (ℕ × ℕ))
    (hvalid : listStepsValid v.length steps = true)
    (heven : listStepsEven v steps = true)
    (hint : (listEvalNat v steps).all (fun n => decide (0 < n ∧ n < D)) = true) :
    HasInteriorOutputs (ofNatSteps D v steps hvalid) := by
  have hout := (ofNatSteps_spec D v steps hvalid heven).2.1
  have hDq : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  intro x hx
  rw [hout, Multiset.mem_coe, List.mem_map] at hx
  rcases hx with ⟨n, hn, rfl⟩
  have hn' := List.all_eq_true.mp hint n hn
  rw [decide_eq_true_eq] at hn'
  refine ⟨div_pos (Nat.cast_pos.mpr hn'.1) hDq, ?_⟩
  rw [scaleQ, div_lt_iff₀ hDq, one_mul]
  exact Nat.cast_lt.mpr hn'.2

/-! ### Section 4.1: `(i : 1/4, j : 1/2)`-Converters `C²_{i,j}` and Symmetric `C⁴_{i,j}` -/

private def c2_2_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 8] [(0, 2), (0, 1)] (by decide)

private def c2_1_2 : MixingGraph :=
  ofNatSteps 8 [0, 0, 8, 8] [(0, 2), (0, 1), (2, 3), (0, 2)] (by decide)

private def ext2_1 : MixingGraph :=
  ofNatSteps 8 [0, 8] [(0, 1)] (by decide)

private def ext2_2 : MixingGraph :=
  ofNatSteps 8 [0, 4] [(0, 1)] (by decide)

private def c2_2_2 : MixingGraph :=
  MixingGraph.couple ext2_1 c2_2_1

private theorem ext2_1_spec :
    ext2_1.inputConfig = Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 1 (1 : ℚ) + 0 ∧
      ext2_1.outputConfig = Multiset.replicate 2 (1 / 2 : ℚ) ∧
      HasInteriorOutputs ext2_1 ∧ ext2_1.numMixers = 1 := by
  have h := ofNatSteps_spec 8 [0, 8] [(0, 1)] (by decide) (by decide)
  have hint : HasInteriorOutputs ext2_1 :=
    verify_nat_interior (by decide) [0, 8] [(0, 1)] (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, hint, h.2.2.2⟩
  · change (ofNatSteps 8 [0, 8] [(0, 1)] _).inputConfig = _
    rw [h.1, add_zero]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ]
    norm_num
    rfl
  · change (ofNatSteps 8 [0, 8] [(0, 1)] _).outputConfig = _
    rw [h.2.1]
    simp only [listEvalNat, listStepNat, List.getD_cons_zero, List.getD_cons_succ,
      List.set_cons_zero, List.set_cons_succ, ← Multiset.coe_replicate, List.replicate_succ,
      List.replicate_zero, List.map_cons, List.map_nil, scaleQ]
    norm_num

private theorem ext2_2_spec :
    ext2_2.inputConfig =
        Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 0 (1 : ℚ) +
          Multiset.replicate 1 (1 / 2 : ℚ) ∧
      ext2_2.outputConfig = Multiset.replicate 2 (1 / 4 : ℚ) ∧
      HasInteriorOutputs ext2_2 ∧ ext2_2.numMixers = 1 := by
  have h := ofNatSteps_spec 8 [0, 4] [(0, 1)] (by decide) (by decide)
  have hint : HasInteriorOutputs ext2_2 :=
    verify_nat_interior (by decide) [0, 4] [(0, 1)] (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, hint, h.2.2.2⟩
  · change (ofNatSteps 8 [0, 4] [(0, 1)] _).inputConfig = _
    rw [h.1]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ]
    norm_num
    rfl
  · change (ofNatSteps 8 [0, 4] [(0, 1)] _).outputConfig = _
    rw [h.2.1]
    simp only [listEvalNat, listStepNat, List.getD_cons_zero, List.getD_cons_succ,
      List.set_cons_zero, List.set_cons_succ, ← Multiset.coe_replicate, List.replicate_succ,
      List.replicate_zero, List.map_cons, List.map_nil, scaleQ]
    norm_num

/-- Repeatedly couple a fixed extender `X` onto a mixing graph `G` `n` times. -/
def iterCouple (X : MixingGraph) : ℕ → MixingGraph → MixingGraph
  | 0, G => G
  | n + 1, G => iterCouple X n (MixingGraph.couple X G)

private def converter2Init (i' j' : ℕ) : MixingGraph :=
  match i', j' with
  | 2, 1 => c2_2_1
  | 1, 1 => c2_2_1
  | 1, 2 => c2_1_2
  | _, _ => c2_2_2

/-- Explicit `(i : 1/4, j : 1/2)`-converter `C²_{i,j}` for all `i, j ≥ 1` (Section 4.1). -/
def converter2 (i j : ℕ) : MixingGraph :=
  let ψ := (i + 1) / 2 - 1
  let φ := (j + ψ + 1) / 2 - 1
  let i' := i - 2 * ψ
  let j' := j + ψ - 2 * φ
  iterCouple ext2_2 ψ (iterCouple ext2_1 φ (converter2Init i' j'))

/-- Symmetric `(i : 1/2, j : 3/4)`-converter `C⁴_{i,j}` obtained by complementing `C²_{j,i}`. -/
def converter4 (i j : ℕ) : MixingGraph :=
  (converter2 j i).complement

private theorem converter2Init_spec {i' j' : ℕ} (hi : i' = 1 ∨ i' = 2) (hj : j' = 1 ∨ j' = 2) :
    IsConverter (converter2Init i' j') i' (1 / 4) j' (1 / 2) ∧
      HasInteriorOutputs (converter2Init i' j') ∧
      converterWaste (converter2Init i' j') i' j' ≤ 1 ∧
      (converter2Init i' j').inputConfig.count 1 ≤ (converter2Init i' j').inputConfig.count 0 ∧
      (converter2Init i' j').numMixers ≤ 4 := by
  have h21 := verify_nat_converter (G := c2_2_1) (D := 8) (by decide) [0, 0, 8]
    [(0, 2), (0, 1)] (by decide) rfl (by decide)
    (i := 2) (j := 1) (a := 2) (b := 4) (k0 := 2) (k1 := 1) (s := 3) (m := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h12 := verify_nat_converter (G := c2_1_2) (D := 8) (by decide) [0, 0, 8, 8]
    [(0, 2), (0, 1), (2, 3), (0, 2)] (by decide) rfl (by decide)
    (i := 1) (j := 2) (a := 2) (b := 4) (k0 := 2) (k1 := 2) (s := 4) (m := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hq2 : scaleQ 8 2 = 1 / 4 := by norm_num [scaleQ]
  have hq4 : scaleQ 8 4 = 1 / 2 := by norm_num [scaleQ]
  rw [hq2, hq4] at h21 h12
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · -- (1, 1): c2_2_1
    have hconv : IsConverter c2_2_1 1 (1 / 4) 1 (1 / 2) :=
      isConverter_mk h21.1.hasBinaryInputs
        (le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr (by decide)) le_rfl)
          h21.1.output_le)
    refine ⟨hconv, h21.2.1, ?_, ?_, ?_⟩
    · rw [converterWaste_eq]; change c2_2_1.numSources - (1 + 1) ≤ 1; omega
    · change c2_2_1.inputConfig.count 1 ≤ c2_2_1.inputConfig.count 0; omega
    · change c2_2_1.numMixers ≤ 4; omega
  · -- (1, 2): c2_1_2
    refine ⟨h12.1, h12.2.1, ?_, ?_, ?_⟩
    · rw [converterWaste_eq]; change c2_1_2.numSources - (1 + 2) ≤ 1; omega
    · change c2_1_2.inputConfig.count 1 ≤ c2_1_2.inputConfig.count 0; omega
    · change c2_1_2.numMixers ≤ 4; omega
  · -- (2, 1): c2_2_1
    refine ⟨h21.1, h21.2.1, ?_, ?_, ?_⟩
    · rw [converterWaste_eq]; change c2_2_1.numSources - (2 + 1) ≤ 1; omega
    · change c2_2_1.inputConfig.count 1 ≤ c2_2_1.inputConfig.count 0; omega
    · change c2_2_1.numMixers ≤ 4; omega
  · -- (2, 2): c2_2_2 = couple ext2_1 c2_2_1
    have hc := couple_extender_spec h21.1.hasBinaryInputs h21.2.1 ext2_1_spec.2.2.1 ext2_1_spec.1
      (Multiset.zero_le _)
    rcases hc with ⟨hbin, hint, hin, hout, hsrc, hmix⟩
    have hconv : IsConverter c2_2_2 2 (1 / 4) 2 (1 / 2) := by
      refine isConverter_mk hbin ?_
      change _ ≤ (MixingGraph.couple ext2_1 c2_2_1).outputConfig
      rw [hout, tsub_zero, ext2_1_spec.2.1]
      have h12_le : Multiset.replicate 2 (1 / 2 : ℚ) ≤
          Multiset.replicate 1 (1 / 2 : ℚ) + Multiset.replicate 2 (1 / 2 : ℚ) := by
        rw [← Multiset.replicate_add]
        exact (Multiset.replicate_le_replicate _).mpr (by decide)
      calc Multiset.replicate 2 (1 / 4 : ℚ) + Multiset.replicate 2 (1 / 2 : ℚ)
          ≤ Multiset.replicate 2 (1 / 4 : ℚ) +
              (Multiset.replicate 1 (1 / 2 : ℚ) + Multiset.replicate 2 (1 / 2 : ℚ)) :=
            add_le_add le_rfl h12_le
        _ = (Multiset.replicate 2 (1 / 4 : ℚ) + Multiset.replicate 1 (1 / 2 : ℚ)) +
              Multiset.replicate 2 (1 / 2 : ℚ) := by rw [add_assoc]
        _ ≤ c2_2_1.outputConfig + Multiset.replicate 2 (1 / 2 : ℚ) :=
            add_le_add h21.1.output_le le_rfl
    refine ⟨hconv, hint, ?_, ?_, ?_⟩
    · rw [converterWaste_eq]
      change (MixingGraph.couple ext2_1 c2_2_1).numSources - 4 ≤ 1
      omega
    · change (MixingGraph.couple ext2_1 c2_2_1).inputConfig.count 1 ≤
        (MixingGraph.couple ext2_1 c2_2_1).inputConfig.count 0
      rw [hin, Multiset.count_add, Multiset.count_add, Multiset.count_add, Multiset.count_add,
        Multiset.count_replicate, Multiset.count_replicate, Multiset.count_replicate,
        Multiset.count_replicate]
      have h01 : (0 : ℚ) ≠ 1 := by norm_num
      simp only [h01, h01.symm, ↓reduceIte]
      omega
    · change (MixingGraph.couple ext2_1 c2_2_1).numMixers ≤ 4
      rw [hmix, ext2_1_spec.2.2.2]
      omega

private theorem iterCouple_ext2_1_spec (φ : ℕ) :
    ∀ (G : MixingGraph) (i j : ℕ),
      IsConverter G i (1 / 4) j (1 / 2) → HasInteriorOutputs G →
      IsConverter (iterCouple ext2_1 φ G) i (1 / 4) (j + 2 * φ) (1 / 2) ∧
        HasInteriorOutputs (iterCouple ext2_1 φ G) ∧
        converterWaste (iterCouple ext2_1 φ G) i (j + 2 * φ) = converterWaste G i j ∧
        (iterCouple ext2_1 φ G).inputConfig.count 0 = G.inputConfig.count 0 + φ ∧
        (iterCouple ext2_1 φ G).inputConfig.count 1 = G.inputConfig.count 1 + φ ∧
        (iterCouple ext2_1 φ G).numMixers = G.numMixers + φ := by
  induction φ with
  | zero =>
    intro G i j hconv hint
    exact ⟨hconv, hint, rfl, rfl, rfl, rfl⟩
  | succ φ ih =>
    intro G i j hconv hint
    have hc := couple_extender_spec hconv.hasBinaryInputs hint ext2_1_spec.2.2.1 ext2_1_spec.1
      (Multiset.zero_le _)
    rcases hc with ⟨hbin', hint', hin', hout', hsrc', hmix'⟩
    have hconv' : IsConverter (MixingGraph.couple ext2_1 G) i (1 / 4) (j + 2) (1 / 2) := by
      refine isConverter_mk hbin' ?_
      rw [hout', tsub_zero, ext2_1_spec.2.1, Multiset.replicate_add]
      calc Multiset.replicate i (1 / 4) +
              (Multiset.replicate j (1 / 2) + Multiset.replicate 2 (1 / 2))
          = (Multiset.replicate i (1 / 4) + Multiset.replicate j (1 / 2)) +
              Multiset.replicate 2 (1 / 2) := by rw [add_assoc]
        _ ≤ G.outputConfig + Multiset.replicate 2 (1 / 2) := add_le_add hconv.output_le le_rfl
    rcases ih (MixingGraph.couple ext2_1 G) i (j + 2) hconv' hint' with
      ⟨h1, h2, h3, h4, h5, h6⟩
    have hj : j + 2 + 2 * φ = j + 2 * (φ + 1) := by omega
    rw [hj] at h1 h3
    dsimp only [iterCouple]
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · rw [h3, converterWaste_eq, converterWaste_eq]; omega
    · rw [h4, hin', Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate]
      norm_num; omega
    · rw [h5, hin', Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate]
      norm_num; omega
    · rw [h6, hmix', ext2_1_spec.2.2.2]; omega

private theorem iterCouple_ext2_2_spec (ψ : ℕ) :
    ∀ (G : MixingGraph) (i j : ℕ),
      ψ + 1 ≤ j → IsConverter G i (1 / 4) j (1 / 2) → HasInteriorOutputs G →
      IsConverter (iterCouple ext2_2 ψ G) (i + 2 * ψ) (1 / 4) (j - ψ) (1 / 2) ∧
        HasInteriorOutputs (iterCouple ext2_2 ψ G) ∧
        converterWaste (iterCouple ext2_2 ψ G) (i + 2 * ψ) (j - ψ) = converterWaste G i j ∧
        (iterCouple ext2_2 ψ G).inputConfig.count 0 = G.inputConfig.count 0 + ψ ∧
        (iterCouple ext2_2 ψ G).inputConfig.count 1 = G.inputConfig.count 1 ∧
        (iterCouple ext2_2 ψ G).numMixers = G.numMixers + ψ := by
  induction ψ with
  | zero =>
    intro G i j _ hconv hint
    exact ⟨by simpa [iterCouple] using hconv, hint, by simp [iterCouple, converterWaste_eq],
      rfl, rfl, rfl⟩
  | succ ψ ih =>
    intro G i j hj hconv hint
    have h12_le : Multiset.replicate 1 (1 / 2 : ℚ) ≤ G.outputConfig := by
      have hsub : Multiset.replicate 1 (1 / 2 : ℚ) ≤ Multiset.replicate j (1 / 2 : ℚ) :=
        (Multiset.replicate_le_replicate (1 / 2 : ℚ)).mpr (by omega)
      exact le_trans (le_trans hsub (Multiset.le_add_left _ _)) hconv.output_le
    have hc := couple_extender_spec hconv.hasBinaryInputs hint ext2_2_spec.2.2.1 ext2_2_spec.1
      h12_le
    rcases hc with ⟨hbin', hint', hin', hout', hsrc', hmix'⟩
    have hconv' : IsConverter (MixingGraph.couple ext2_2 G) (i + 2) (1 / 4) (j - 1) (1 / 2) := by
      refine isConverter_mk hbin' ?_
      rw [hout', ext2_2_spec.2.1]
      apply replicate_add_replicate_le_of_count (by norm_num)
      · rw [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate,
          Multiset.count_replicate]
        have hi_cnt := Multiset.le_iff_count.mp hconv.output_le (1 / 4)
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at hi_cnt
        have hne : (1 / 2 : ℚ) ≠ 1 / 4 := by norm_num
        simp only [hne, ↓reduceIte, add_zero, tsub_zero] at hi_cnt ⊢
        omega
      · rw [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate,
          Multiset.count_replicate]
        have hj_cnt := Multiset.le_iff_count.mp hconv.output_le (1 / 2)
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at hj_cnt
        have hne : (1 / 4 : ℚ) ≠ 1 / 2 := by norm_num
        simp only [hne, ↓reduceIte, zero_add] at hj_cnt ⊢
        omega
    rcases ih (MixingGraph.couple ext2_2 G) (i + 2) (j - 1) (by omega) hconv' hint' with
      ⟨h1, h2, h3, h4, h5, h6⟩
    have hi_eq : i + 2 + 2 * ψ = i + 2 * (ψ + 1) := by omega
    have hj_eq : j - 1 - ψ = j - (ψ + 1) := by omega
    rw [hi_eq, hj_eq] at h1 h3
    dsimp only [iterCouple]
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · rw [h3, converterWaste_eq, converterWaste_eq]; omega
    · rw [h4, hin', Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate]
      norm_num; omega
    · rw [h5, hin', Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate]
      norm_num
    · rw [h6, hmix', ext2_2_spec.2.2.2]; omega

/-- Full specification of `(i : 1/4, j : 1/2)`-converters `C²_{i,j}` (Section 4.1):
for all `i, j ≥ 1`, `converter2 i j` is a valid converter with waste `≤ 1`, `#0 ≥ #1` in inputs,
and at most `2 * (i + j) + 4` micro-mixers. -/
theorem converter2_spec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IsConverter (converter2 i j) i (1 / 4) j (1 / 2) ∧
      HasInteriorOutputs (converter2 i j) ∧
      converterWaste (converter2 i j) i j ≤ 1 ∧
      (converter2 i j).inputConfig.count 1 ≤ (converter2 i j).inputConfig.count 0 ∧
      (converter2 i j).numMixers ≤ 2 * (i + j) + 4 := by
  unfold converter2
  dsimp only
  set ψ := (i + 1) / 2 - 1
  set φ := (j + ψ + 1) / 2 - 1
  set i' := i - 2 * ψ
  set j' := j + ψ - 2 * φ
  have hi'_mem : i' = 1 ∨ i' = 2 := by omega
  have hj'_mem : j' = 1 ∨ j' = 2 := by omega
  have hi_eq : i' + 2 * ψ = i := by omega
  have hj_eq : j' + 2 * φ = j + ψ := by omega
  rcases converter2Init_spec hi'_mem hj'_mem with ⟨hinit, hint0, hw0, hbal0, hmix0⟩
  rcases iterCouple_ext2_1_spec φ (converter2Init i' j') i' j' hinit hint0 with
    ⟨h1, hint1, hw1, hc01, hc11, hmix1⟩
  rcases iterCouple_ext2_2_spec ψ (iterCouple ext2_1 φ (converter2Init i' j')) i' (j' + 2 * φ)
      (by omega) h1 hint1 with
    ⟨h2, hint2, hw2, hc02, hc12, hmix2⟩
  have hj_sub : j' + 2 * φ - ψ = j := by omega
  rw [hi_eq, hj_sub] at h2 hw2
  refine ⟨h2, hint2, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Full specification of symmetric `(i : 1/2, j : 3/4)`-converters `C⁴_{i,j}` (Section 4.1):
for all `i, j ≥ 1`, `converter4 i j` is a valid converter with waste `≤ 1`, `#0 ≤ #1` in inputs
(used in Claim 1 Case 2), and at most `2 * (i + j) + 4` micro-mixers. -/
theorem converter4_spec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IsConverter (converter4 i j) i (1 / 2) j (3 / 4) ∧
      HasInteriorOutputs (converter4 i j) ∧
      converterWaste (converter4 i j) i j ≤ 1 ∧
      (converter4 i j).inputConfig.count 0 ≤ (converter4 i j).inputConfig.count 1 ∧
      (converter4 i j).numMixers ≤ 2 * (i + j) + 4 := by
  rcases converter2_spec hj hi with ⟨hconv, hint, hw, hbal, hmix⟩
  refine ⟨?_, hasInteriorOutputs_complement hint, ?_, ?_, ?_⟩
  · have hcomp := isConverter_complement hconv
    norm_num at hcomp
    exact hcomp
  · rwa [converter4, converterWaste_complement]
  · rw [converter4, MixingGraph.count_zero_complement, MixingGraph.count_one_complement]
    exact hbal
  · rw [converter4, MixingGraph.numMixers_complement]
    omega

/-! ### Section 4.2: `(i : 3/8, j : 5/8)`-Converters `C³_{i,j}` -/

private def c3_2_2 : MixingGraph :=
  ofNatSteps 8 [0, 0, 8, 8] [(0, 2), (0, 3), (0, 2), (1, 3)] (by decide)

private def c3_3_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 8, 8]
    [(0, 3), (0, 1), (0, 3), (1, 2), (0, 1), (0, 4), (0, 2)] (by decide)

private def c3_4_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 8, 8, 8]
    [(0, 3), (0, 4), (0, 3), (4, 5), (0, 4), (0, 1), (2, 4)] (by decide)

private def c3_5_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 8, 8, 8]
    [(0, 4), (0, 5), (0, 1), (2, 5), (3, 4), (3, 6), (0, 3), (0, 4)] (by decide)

private def c3_6_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 0, 8, 8, 8]
    [(0, 5), (0, 6), (0, 1), (2, 6), (3, 5), (3, 7), (4, 5), (3, 4)] (by decide)

private def c3_7_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 0, 8, 8, 8, 8]
    [(0, 5), (0, 6), (0, 1), (2, 6), (5, 7), (3, 5), (7, 8), (0, 7), (0, 8), (0, 4)] (by decide)

private def c3_9_1 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 0, 0, 8, 8, 8, 8]
    [(0, 6), (0, 7), (0, 1), (2, 7), (6, 8), (3, 6), (8, 9), (0, 8), (0, 9), (0, 4), (5, 9)]
    (by decide)

private def ext3_1 : MixingGraph :=
  ofNatSteps 8 [0, 8, 3, 5] [(2, 3), (1, 2), (1, 3), (0, 2)] (by decide)

private def ext3_2 : MixingGraph :=
  ofNatSteps 8 [0, 0, 0, 0, 0, 8, 8, 8]
    [(0, 5), (0, 6), (0, 1), (2, 6), (5, 7), (3, 5), (4, 7)] (by decide)

private theorem ext3_1_spec :
    ext3_1.inputConfig =
        Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 1 (1 : ℚ) +
          (Multiset.replicate 1 (3 / 8 : ℚ) + Multiset.replicate 1 (5 / 8 : ℚ)) ∧
      ext3_1.outputConfig =
        Multiset.replicate 2 (3 / 8 : ℚ) + Multiset.replicate 2 (5 / 8 : ℚ) ∧
      HasInteriorOutputs ext3_1 ∧ ext3_1.numMixers = 4 := by
  have h := ofNatSteps_spec 8 [0, 8, 3, 5] [(2, 3), (1, 2), (1, 3), (0, 2)]
    (by decide) (by decide)
  have hint : HasInteriorOutputs ext3_1 :=
    verify_nat_interior (by decide) [0, 8, 3, 5] [(2, 3), (1, 2), (1, 3), (0, 2)]
      (by decide) (by decide) (by decide)
  have hout_eval : listEvalNat [0, 8, 3, 5] [(2, 3), (1, 2), (1, 3), (0, 2)] = [3, 5, 3, 5] := by
    decide
  refine ⟨?_, ?_, hint, h.2.2.2⟩
  · change (ofNatSteps 8 [0, 8, 3, 5] [(2, 3), (1, 2), (1, 3), (0, 2)] _).inputConfig = _
    rw [h.1]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ]
    norm_num
    change (0 : ℚ) ::ₘ (1 : ℚ) ::ₘ (3 / 8 : ℚ) ::ₘ {(5 / 8 : ℚ)} =
      (3 / 8 : ℚ) ::ₘ (0 : ℚ) ::ₘ (1 : ℚ) ::ₘ {(5 / 8 : ℚ)}
    rw [Multiset.cons_swap (1 : ℚ) (3 / 8), Multiset.cons_swap (0 : ℚ) (3 / 8)]
  · change (ofNatSteps 8 [0, 8, 3, 5] [(2, 3), (1, 2), (1, 3), (0, 2)] _).outputConfig = _
    rw [h.2.1, hout_eval]
    have hp : (([3, 5, 3, 5].map (scaleQ 8) : List ℚ) : Multiset ℚ) =
        (([3, 3, 5, 5].map (scaleQ 8) : List ℚ) : Multiset ℚ) :=
      Multiset.coe_eq_coe.mpr
        ((List.Perm.cons 3 (List.Perm.swap 3 5 [5])).map (scaleQ 8))
    rw [hp]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ]
    norm_num

private theorem ext3_2_spec :
    ext3_2.inputConfig = Multiset.replicate 5 (0 : ℚ) + Multiset.replicate 3 (1 : ℚ) + 0 ∧
      ext3_2.outputConfig = Multiset.replicate 8 (3 / 8 : ℚ) ∧
      HasInteriorOutputs ext3_2 ∧ ext3_2.numMixers = 7 := by
  have h := ofNatSteps_spec 8 [0, 0, 0, 0, 0, 8, 8, 8]
    [(0, 5), (0, 6), (0, 1), (2, 6), (5, 7), (3, 5), (4, 7)] (by decide) (by decide)
  have hint : HasInteriorOutputs ext3_2 :=
    verify_nat_interior (by decide) [0, 0, 0, 0, 0, 8, 8, 8]
      [(0, 5), (0, 6), (0, 1), (2, 6), (5, 7), (3, 5), (4, 7)]
      (by decide) (by decide) (by decide)
  have hout_eval :
      listEvalNat [0, 0, 0, 0, 0, 8, 8, 8]
        [(0, 5), (0, 6), (0, 1), (2, 6), (5, 7), (3, 5), (4, 7)] =
      [3, 3, 3, 3, 3, 3, 3, 3] := by decide
  refine ⟨?_, ?_, hint, h.2.2.2⟩
  · change (ofNatSteps 8 [0, 0, 0, 0, 0, 8, 8, 8] _ _).inputConfig = _
    rw [h.1, add_zero]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ]
    norm_num
  · change (ofNatSteps 8 [0, 0, 0, 0, 0, 8, 8, 8] _ _).outputConfig = _
    rw [h.2.1, hout_eval]
    simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
      List.map_cons, List.map_nil, scaleQ]
    norm_num

private def converter3Init (i' j' : ℕ) : MixingGraph :=
  match i', j' with
  | 1, 1 => c3_2_2
  | 2, 1 => c3_2_2
  | 2, 2 => c3_2_2
  | 3, 1 => c3_3_1
  | 4, 1 => c3_4_1
  | 5, 1 => c3_5_1
  | 6, 1 => c3_6_1
  | 7, 1 => c3_7_1
  | 8, 1 => c3_9_1
  | _, _ => c3_9_1

private theorem c3_init_table_spec {i' j' : ℕ}
    (hmem : (i' = 2 ∧ j' = 2) ∨ (j' = 1 ∧ 1 ≤ i' ∧ i' ≤ 9)) :
    IsConverter (converter3Init i' j') i' (3 / 8) j' (5 / 8) ∧
      HasInteriorOutputs (converter3Init i' j') ∧
      (converterWaste (converter3Init i' j') i' j' ≤ if (i', j') = (1, 1) then 2 else 1) ∧
      (4 ≤ (converter3Init i' j').numSources) ∧
      ((converter3Init i' j').numSources = 5 ↔ (i' = 3 ∧ j' = 1)) ∧
      ((converter3Init i' j').numSources = 5 →
        (converter3Init i' j').inputConfig.count 0 = 3 ∧
          (converter3Init i' j').inputConfig.count 1 = 2) ∧
      (converter3Init i' j').numMixers ≤ 11 := by
  have h22 := verify_nat_converter (G := c3_2_2) (D := 8) (by decide) [0, 0, 8, 8]
    [(0, 2), (0, 3), (0, 2), (1, 3)] (by decide) rfl (by decide)
    (i := 2) (j := 2) (a := 3) (b := 5) (k0 := 2) (k1 := 2) (s := 4) (m := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h31 := verify_nat_converter (G := c3_3_1) (D := 8) (by decide) [0, 0, 0, 8, 8]
    [(0, 3), (0, 1), (0, 3), (1, 2), (0, 1), (0, 4), (0, 2)] (by decide) rfl (by decide)
    (i := 3) (j := 1) (a := 3) (b := 5) (k0 := 3) (k1 := 2) (s := 5) (m := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h41 := verify_nat_converter (G := c3_4_1) (D := 8) (by decide) [0, 0, 0, 8, 8, 8]
    [(0, 3), (0, 4), (0, 3), (4, 5), (0, 4), (0, 1), (2, 4)] (by decide) rfl (by decide)
    (i := 4) (j := 1) (a := 3) (b := 5) (k0 := 3) (k1 := 3) (s := 6) (m := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h51 := verify_nat_converter (G := c3_5_1) (D := 8) (by decide) [0, 0, 0, 0, 8, 8, 8]
    [(0, 4), (0, 5), (0, 1), (2, 5), (3, 4), (3, 6), (0, 3), (0, 4)] (by decide) rfl (by decide)
    (i := 5) (j := 1) (a := 3) (b := 5) (k0 := 4) (k1 := 3) (s := 7) (m := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h61 := verify_nat_converter (G := c3_6_1) (D := 8) (by decide) [0, 0, 0, 0, 0, 8, 8, 8]
    [(0, 5), (0, 6), (0, 1), (2, 6), (3, 5), (3, 7), (4, 5), (3, 4)] (by decide) rfl (by decide)
    (i := 6) (j := 1) (a := 3) (b := 5) (k0 := 5) (k1 := 3) (s := 8) (m := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h71 := verify_nat_converter (G := c3_7_1) (D := 8) (by decide) [0, 0, 0, 0, 0, 8, 8, 8, 8]
    [(0, 5), (0, 6), (0, 1), (2, 6), (5, 7), (3, 5), (7, 8), (0, 7), (0, 8), (0, 4)]
    (by decide) rfl (by decide)
    (i := 7) (j := 1) (a := 3) (b := 5) (k0 := 5) (k1 := 4) (s := 9) (m := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h91 := verify_nat_converter (G := c3_9_1) (D := 8) (by decide)
    [0, 0, 0, 0, 0, 0, 8, 8, 8, 8]
    [(0, 6), (0, 7), (0, 1), (2, 7), (6, 8), (3, 6), (8, 9), (0, 8), (0, 9), (0, 4), (5, 9)]
    (by decide) rfl (by decide)
    (i := 9) (j := 1) (a := 3) (b := 5) (k0 := 6) (k1 := 4) (s := 10) (m := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hq3 : scaleQ 8 3 = 3 / 8 := by norm_num [scaleQ]
  have hq5 : scaleQ 8 5 = 5 / 8 := by norm_num [scaleQ]
  rw [hq3, hq5] at h22 h31 h41 h51 h61 h71 h91
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, hlo, hhi⟩
  · refine ⟨h22.1, h22.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [converter3Init, converterWaste_eq, h22.2.2.2.2.1, h22.2.2.2.2.2]
  · interval_cases i'
    · -- (1, 1) from c3_2_2
      have hconv : IsConverter c3_2_2 1 (3 / 8) 1 (5 / 8) :=
        isConverter_mk h22.1.hasBinaryInputs
          (le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr (by decide))
            ((Multiset.replicate_le_replicate _).mpr (by decide))) h22.1.output_le)
      refine ⟨hconv, h22.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h22.2.2.2.2.1, h22.2.2.2.2.2]
    · -- (2, 1) from c3_2_2
      have hconv : IsConverter c3_2_2 2 (3 / 8) 1 (5 / 8) :=
        isConverter_mk h22.1.hasBinaryInputs
          (le_trans (add_le_add le_rfl
            ((Multiset.replicate_le_replicate _).mpr (by decide))) h22.1.output_le)
      refine ⟨hconv, h22.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h22.2.2.2.2.1, h22.2.2.2.2.2]
    · -- (3, 1)
      refine ⟨h31.1, h31.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h31.2.2.1, h31.2.2.2.1, h31.2.2.2.2.1,
          h31.2.2.2.2.2]
    · -- (4, 1)
      refine ⟨h41.1, h41.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h41.2.2.2.2.1, h41.2.2.2.2.2]
    · -- (5, 1)
      refine ⟨h51.1, h51.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h51.2.2.2.2.1, h51.2.2.2.2.2]
    · -- (6, 1)
      refine ⟨h61.1, h61.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h61.2.2.2.2.1, h61.2.2.2.2.2]
    · -- (7, 1)
      refine ⟨h71.1, h71.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h71.2.2.2.2.1, h71.2.2.2.2.2]
    · -- (8, 1) from c3_9_1
      have hconv : IsConverter c3_9_1 8 (3 / 8) 1 (5 / 8) :=
        isConverter_mk h91.1.hasBinaryInputs
          (le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr (by decide)) le_rfl)
            h91.1.output_le)
      refine ⟨hconv, h91.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h91.2.2.2.2.1, h91.2.2.2.2.2]
    · -- (9, 1)
      refine ⟨h91.1, h91.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [converter3Init, converterWaste_eq, h91.2.2.2.2.1, h91.2.2.2.2.2]

private theorem iterCouple_ext3_1_spec (φ : ℕ) :
    ∀ (G : MixingGraph) (i j : ℕ),
      1 ≤ i → 1 ≤ j → IsConverter G i (3 / 8) j (5 / 8) → HasInteriorOutputs G →
      IsConverter (iterCouple ext3_1 φ G) (i + φ) (3 / 8) (j + φ) (5 / 8) ∧
        HasInteriorOutputs (iterCouple ext3_1 φ G) ∧
        converterWaste (iterCouple ext3_1 φ G) (i + φ) (j + φ) = converterWaste G i j ∧
        (iterCouple ext3_1 φ G).numSources = G.numSources + 2 * φ ∧
        (iterCouple ext3_1 φ G).numMixers = G.numMixers + 4 * φ := by
  induction φ with
  | zero =>
    intro G i j _ _ hconv hint
    exact ⟨hconv, hint, rfl, rfl, rfl⟩
  | succ φ ih =>
    intro G i j hi hj hconv hint
    have hCle : Multiset.replicate 1 (3 / 8 : ℚ) + Multiset.replicate 1 (5 / 8 : ℚ) ≤
        G.outputConfig :=
      le_trans (add_le_add ((Multiset.replicate_le_replicate _).mpr hi)
        ((Multiset.replicate_le_replicate _).mpr hj)) hconv.output_le
    have hc := couple_extender_spec hconv.hasBinaryInputs hint ext3_1_spec.2.2.1 ext3_1_spec.1 hCle
    rcases hc with ⟨hbin', hint', _, hout', hsrc', hmix'⟩
    have hconv' : IsConverter (MixingGraph.couple ext3_1 G) (i + 1) (3 / 8) (j + 1) (5 / 8) := by
      refine isConverter_mk hbin' ?_
      rw [hout', ext3_1_spec.2.1]
      apply replicate_add_replicate_le_of_count (by norm_num)
      · rw [Multiset.count_add, Multiset.count_sub, Multiset.count_add, Multiset.count_add,
          Multiset.count_replicate, Multiset.count_replicate, Multiset.count_replicate,
          Multiset.count_replicate]
        have hi_cnt := Multiset.le_iff_count.mp hconv.output_le (3 / 8)
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at hi_cnt
        have hne : (5 / 8 : ℚ) ≠ 3 / 8 := by norm_num
        simp only [hne, ↓reduceIte, add_zero] at hi_cnt ⊢
        omega
      · rw [Multiset.count_add, Multiset.count_sub, Multiset.count_add, Multiset.count_add,
          Multiset.count_replicate, Multiset.count_replicate, Multiset.count_replicate,
          Multiset.count_replicate]
        have hj_cnt := Multiset.le_iff_count.mp hconv.output_le (5 / 8)
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate] at hj_cnt
        have hne : (3 / 8 : ℚ) ≠ 5 / 8 := by norm_num
        simp only [hne, ↓reduceIte, zero_add] at hj_cnt ⊢
        omega
    rcases ih (MixingGraph.couple ext3_1 G) (i + 1) (j + 1) (by omega) (by omega) hconv' hint' with
      ⟨h1, h2, h3, h4, h5⟩
    have hi_eq : i + 1 + φ = i + (φ + 1) := by omega
    have hj_eq : j + 1 + φ = j + (φ + 1) := by omega
    rw [hi_eq, hj_eq] at h1 h3
    dsimp only [iterCouple]
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · rw [h3, converterWaste_eq, converterWaste_eq]; omega
    · rw [h4, hsrc']; omega
    · rw [h5, hmix', ext3_1_spec.2.2.2]; omega

private theorem iterCouple_ext3_2_spec (ψ : ℕ) :
    ∀ (G : MixingGraph) (i j : ℕ),
      IsConverter G i (3 / 8) j (5 / 8) → HasInteriorOutputs G →
      IsConverter (iterCouple ext3_2 ψ G) (i + 8 * ψ) (3 / 8) j (5 / 8) ∧
        HasInteriorOutputs (iterCouple ext3_2 ψ G) ∧
        converterWaste (iterCouple ext3_2 ψ G) (i + 8 * ψ) j = converterWaste G i j ∧
        (iterCouple ext3_2 ψ G).numSources = G.numSources + 8 * ψ ∧
        (iterCouple ext3_2 ψ G).numMixers = G.numMixers + 7 * ψ := by
  induction ψ with
  | zero =>
    intro G i j hconv hint
    exact ⟨hconv, hint, rfl, rfl, rfl⟩
  | succ ψ ih =>
    intro G i j hconv hint
    have hc := couple_extender_spec hconv.hasBinaryInputs hint ext3_2_spec.2.2.1 ext3_2_spec.1
      (Multiset.zero_le _)
    rcases hc with ⟨hbin', hint', _, hout', hsrc', hmix'⟩
    have hconv' : IsConverter (MixingGraph.couple ext3_2 G) (i + 8) (3 / 8) j (5 / 8) := by
      refine isConverter_mk hbin' ?_
      rw [hout', tsub_zero, ext3_2_spec.2.1]
      calc Multiset.replicate (i + 8) (3 / 8) + Multiset.replicate j (5 / 8)
          = (Multiset.replicate i (3 / 8) + Multiset.replicate j (5 / 8)) +
              Multiset.replicate 8 (3 / 8) := by
            rw [Multiset.replicate_add]; ac_rfl
        _ ≤ G.outputConfig + Multiset.replicate 8 (3 / 8) := add_le_add hconv.output_le le_rfl
    rcases ih (MixingGraph.couple ext3_2 G) (i + 8) j hconv' hint' with ⟨h1, h2, h3, h4, h5⟩
    have hi_eq : i + 8 + 8 * ψ = i + 8 * (ψ + 1) := by omega
    rw [hi_eq] at h1 h3
    dsimp only [iterCouple]
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · rw [h3, converterWaste_eq, converterWaste_eq]; omega
    · rw [h4, hsrc']; omega
    · rw [h5, hmix', ext3_2_spec.2.2.2]; omega

private def converter3Ge (i j : ℕ) : MixingGraph :=
  if i = j then
    if i ≤ 1 then converter3Init 1 1
    else iterCouple ext3_1 (i - 2) (converter3Init 2 2)
  else
    let d := i - j
    let ψ := (d - 1) / 8
    let r := (d - 1) % 8
    let φ := j - 1
    iterCouple ext3_2 ψ (iterCouple ext3_1 φ (converter3Init (r + 2) 1))

/-- Explicit `(i : 3/8, j : 5/8)`-converter `C³_{i,j}` for all `i, j ≥ 1` (Section 4.2). -/
def converter3 (i j : ℕ) : MixingGraph :=
  if j ≤ i then converter3Ge i j else (converter3Ge j i).complement

private theorem converter3Ge_spec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hge : j ≤ i) :
    IsConverter (converter3Ge i j) i (3 / 8) j (5 / 8) ∧
      HasInteriorOutputs (converter3Ge i j) ∧
      (converterWaste (converter3Ge i j) i j ≤ if (i, j) = (1, 1) then 2 else 1) ∧
      ((converter3Ge i j).numSources = 5 →
        i = 3 ∧ j = 1 ∧ (converter3Ge i j).inputConfig.count 0 = 3 ∧
          (converter3Ge i j).inputConfig.count 1 = 2) ∧
      (converter3Ge i j).numMixers ≤ 4 * (i + j) + 11 := by
  unfold converter3Ge
  by_cases heq : i = j
  · subst heq
    simp only [↓reduceIte]
    by_cases h1 : i ≤ 1
    · have hi1 : i = 1 := by omega
      subst hi1
      simp only [le_refl, ↓reduceIte]
      rcases c3_init_table_spec (i' := 1) (j' := 1) (Or.inr ⟨rfl, le_rfl, by decide⟩) with
        ⟨hconv, hint, hw, _, h5, _, hmix⟩
      refine ⟨hconv, hint, hw, ?_, by omega⟩
      intro hsrc5
      have := h5.mp hsrc5
      omega
    · simp only [h1, ↓reduceIte]
      rcases c3_init_table_spec (i' := 2) (j' := 2) (Or.inl ⟨rfl, rfl⟩) with
        ⟨hconv0, hint0, hw0, hsrc4, h5, _, hmix0⟩
      rcases iterCouple_ext3_1_spec (i - 2) (converter3Init 2 2) 2 2 (by decide) (by decide)
          hconv0 hint0 with ⟨hconv, hint, hw, hsrc, hmix⟩
      have hi2 : 2 + (i - 2) = i := by omega
      rw [hi2] at hconv hw
      have hne11 : (i, i) ≠ (1, 1) := by intro h; cases h; omega
      have h22ne : (2, 2) ≠ (1, 1) := by decide
      simp only [h22ne, ↓reduceIte] at hw0
      refine ⟨hconv, hint, ?_, ?_, ?_⟩
      · simp only [hne11, ↓reduceIte]
        omega
      · intro hsrc5
        have hbase4 : (converter3Init 2 2).numSources = 4 :=
          (ofNatSteps_spec 8 [0, 0, 8, 8] [(0, 2), (0, 3), (0, 2), (1, 3)]
            (by decide) (by decide)).2.2.1
        omega
      · omega
  · simp only [heq, ↓reduceIte]
    set d := i - j
    set ψ := (d - 1) / 8
    set r := (d - 1) % 8
    set φ := j - 1
    have hr_hi : r + 2 ≤ 9 := by omega
    rcases c3_init_table_spec (i' := r + 2) (j' := 1) (Or.inr ⟨rfl, by omega, hr_hi⟩) with
      ⟨hconv0, hint0, hw0, hsrc4, h5, h5_cnt, hmix0⟩
    rcases iterCouple_ext3_1_spec φ (converter3Init (r + 2) 1) (r + 2) 1 (by omega) le_rfl
        hconv0 hint0 with ⟨hconv1, hint1, hw1, hsrc1, hmix1⟩
    rcases iterCouple_ext3_2_spec ψ (iterCouple ext3_1 φ (converter3Init (r + 2) 1))
        (r + 2 + φ) (1 + φ) hconv1 hint1 with ⟨hconv2, hint2, hw2, hsrc2, hmix2⟩
    have hi_eq : r + 2 + φ + 8 * ψ = i := by omega
    have hj_eq : 1 + φ = j := by omega
    rw [hi_eq, hj_eq] at hconv2 hw2
    rw [hj_eq] at hw1
    have hne11_init : (r + 2, 1) ≠ (1, 1) := by intro h; cases h
    have hne11 : (i, j) ≠ (1, 1) := by intro h; cases h; omega
    simp only [hne11_init, ↓reduceIte] at hw0
    refine ⟨hconv2, hint2, ?_, ?_, ?_⟩
    · simp only [hne11, ↓reduceIte]; omega
    · intro hsrc5
      have hphi0 : φ = 0 := by omega
      have hpsi0 : ψ = 0 := by omega
      have hinit5 : (converter3Init (r + 2) 1).numSources = 5 := by omega
      have hr1 : r + 2 = 3 := (h5.mp hinit5).1
      have hcnt := h5_cnt hinit5
      have hG_eq : iterCouple ext3_2 ψ (iterCouple ext3_1 φ (converter3Init (r + 2) 1)) =
          converter3Init (r + 2) 1 := by simp [hphi0, hpsi0, iterCouple]
      rw [hG_eq]
      exact ⟨by omega, by omega, hcnt.1, hcnt.2⟩
    · omega

/-- Full specification of `(i : 3/8, j : 5/8)`-converters `C³_{i,j}` (Section 4.2), including the
uniqueness characterization of `C³_{3,1}` (and symmetric `C³_{1,3}`) needed for Claim 1 Case 1. -/
theorem converter3_spec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IsConverter (converter3 i j) i (3 / 8) j (5 / 8) ∧
      HasInteriorOutputs (converter3 i j) ∧
      (converterWaste (converter3 i j) i j ≤ if (i, j) = (1, 1) then 2 else 1) ∧
      ((converter3 i j).inputConfig.count 0 = 3 ∧ (converter3 i j).inputConfig.count 1 = 2 →
        i = 3 ∧ j = 1) ∧
      ((converter3 i j).inputConfig.count 0 = 2 ∧ (converter3 i j).inputConfig.count 1 = 3 →
        i = 1 ∧ j = 3) ∧
      (converter3 i j).numMixers ≤ 4 * (i + j) + 11 := by
  unfold converter3
  by_cases hge : j ≤ i
  · simp only [hge, ↓reduceIte]
    rcases converter3Ge_spec hi hj hge with ⟨hconv, hint, hw, h5, hmix⟩
    refine ⟨hconv, hint, hw, ?_, ?_, hmix⟩
    · rintro ⟨hc0, hc1⟩
      have hsrc5 : (converter3Ge i j).numSources = 5 := by
        have htot := MixingGraph.count_zero_add_count_one_eq_numSources hconv.hasBinaryInputs
        omega
      rcases h5 hsrc5 with ⟨rfl, rfl, _, _⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨hc0, hc1⟩
      have hsrc5 : (converter3Ge i j).numSources = 5 := by
        have htot := MixingGraph.count_zero_add_count_one_eq_numSources hconv.hasBinaryInputs
        omega
      rcases h5 hsrc5 with ⟨_, _, hc0', _⟩
      omega
  · simp only [hge, ↓reduceIte]
    have hlt : i ≤ j := by omega
    rcases converter3Ge_spec hj hi hlt with ⟨hconv, hint, hw, h5, hmix⟩
    have hne11 : (i, j) ≠ (1, 1) := by intro h; cases h; omega
    have hne11' : (j, i) ≠ (1, 1) := by intro h; cases h; omega
    simp only [hne11', ↓reduceIte] at hw
    refine ⟨?_, hasInteriorOutputs_complement hint, ?_, ?_, ?_, ?_⟩
    · have hcomp := isConverter_complement hconv
      norm_num at hcomp
      exact hcomp
    · simp only [hne11, ↓reduceIte]
      rwa [converterWaste_complement]
    · rw [MixingGraph.count_zero_complement, MixingGraph.count_one_complement]
      rintro ⟨hc1, hc0⟩
      have hsrc5 : (converter3Ge j i).numSources = 5 := by
        have htot := MixingGraph.count_zero_add_count_one_eq_numSources hconv.hasBinaryInputs
        omega
      rcases h5 hsrc5 with ⟨_, _, hc0', _⟩
      omega
    · rw [MixingGraph.count_zero_complement, MixingGraph.count_one_complement]
      rintro ⟨hc1, hc0⟩
      have hsrc5 : (converter3Ge j i).numSources = 5 := by
        have htot := MixingGraph.count_zero_add_count_one_eq_numSources hconv.hasBinaryInputs
        omega
      rcases h5 hsrc5 with ⟨rfl, rfl, _, _⟩
      exact ⟨rfl, rfl⟩
    · rw [MixingGraph.numMixers_complement]; omega

end Papers.arxiv_1908_09618
