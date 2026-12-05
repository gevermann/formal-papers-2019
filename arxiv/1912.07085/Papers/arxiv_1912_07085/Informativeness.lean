module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Gonda, Robert W. Spekkens, "Monotones
   in General Resource Theories", arXiv:1912.07085 (v3), https://arxiv.org/abs/1912.07085, DOI:
   https://doi.org/10.32408/compositionality-5-7. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_07085.YieldAndCost
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Assessing Informativeness of Monotones

Formalization of Section 5 (`sections/Ordering_monotones.tex`) of Gonda and Spekkens,
*Monotones in General Resource Theories* (`arXiv:1912.07085v3`), under standard Lean axioms:

1. **Informativeness preorders (`interestingPairs`, `MoreInformativeMonotone`,
   `partialInterestingPairs`, `MoreInformativePartial`)**: the relation of `f`-interesting pairs
   `{(a, b) | f a < f b}` on a preordered set (Eq. (124)),
   the informativeness preorder `f ⊒_A g` on monotones (Definition 62, Eq. (125)), its
   three-way equivalence (`moreInformativeMonotone_tfae`, Eqs. (126a)–(126b)), and the extension to
   partial functions `f_W ⊒ g_{W'}` (Definition 63, Eqs. (127)–(128)).
2. **Informativeness preservation under generalized yield and cost**:
   - Agreement of `yieldOn f W` and `costOn f W` with `f` on `W` when `f` is monotone on `W`
     (Proposition 65, Eq. (136)).
   - Sharp repaired forward implication (`moreInformative_genYield_of_finite`,
     `moreInformative_genCost_of_finite`) and unconditional converse (`moreInformative_yieldOn_iff`,
     `moreInformative_costOn_iff`) for Proposition 64 (Eqs. (129a)–(130b)), plus restriction and
     equivalence on `W ∪ W'` (Corollary 66, Eqs. (137a)–(137b)).
   - Four-element non-monotone example (Eq. (138) and Remark 67) witnessing nonconvertibility
     of two pairs simultaneously while having constant `yield` and `cost`.
   - Existence of a single maximally informative resource monotone `f_W` on any countable chain
     `W ⊆ R` (`exists_mostInformative_monotone_of_countable_chain`, Example 68, lines 259–264),
     together with
     maximal informativeness of `genYield f_W W D` and `genCost f_W W D` for every countable chain
     (`exists_mostInformative_genYield_genCost_of_countable_chain`).

## Main declarations

- `interestingPairs`, `monotone_iff_interestingPairs_not_le`, `MoreInformativeMonotone`,
  `preorderMonotone`, `moreInformativeMonotone_tfae`
- `partialInterestingPairs`, `partialInterestingPairs_eq_of_monotoneOn`, `MoreInformativePartial`
- `UniversallyCombinableResourceTheory.yieldOn_eq_of_monotoneOn`,
  `UniversallyCombinableResourceTheory.costOn_eq_of_monotoneOn`,
  `UniversallyCombinableResourceTheory.moreInformative_genYield_of_finite`,
  `UniversallyCombinableResourceTheory.moreInformative_genCost_of_finite`,
  `UniversallyCombinableResourceTheory.moreInformative_yieldOn_iff`,
  `UniversallyCombinableResourceTheory.moreInformative_costOn_iff`
- `UniversallyCombinableResourceTheory.moreInformativePartial_of_strict_not_convGe`,
  `UniversallyCombinableResourceTheory.exists_mostInformative_monotone_of_countable_chain`,
  `UniversallyCombinableResourceTheory.exists_mostInformative_genYield_genCost_of_countable_chain`
- `fourElemRT`, `fourElemFn`, `fourElemFn_not_resourceMonotone`,
  `fourElemFn_witnesses_both_pairs`, `no_single_monotone_witnesses_both_pairs`,
  `fourElemFn_yield_const`, `fourElemFn_cost_const`

## Source correspondence

- `sections/Ordering_monotones.tex`:
  - Eqs. (123)–(124): `interestingPairs`, `monotone_iff_interestingPairs_not_le`
  - Definition 62 (Eqs. (125)–(126b)):
    `MoreInformativeMonotone`, `preorderMonotone`, `moreInformativeMonotone_tfae`
  - Definition 63 (Eqs. (127)–(128)): `partialInterestingPairs`,
    `partialInterestingPairs_eq_of_monotoneOn`, `MoreInformativePartial`
  - Proposition 65 (Eq. (136)):
    `yieldOn_eq_of_monotoneOn`, `costOn_eq_of_monotoneOn`
  - Proposition 64 (Eqs. (129a)–(130b)):
    `moreInformative_genYield_of_finite`, `moreInformative_genCost_of_finite`,
    `moreInformative_yieldOn_iff`, `moreInformative_costOn_iff`
  - Corollary 66 (Eqs. (137a)–(137b)):
    `moreInformative_yieldOn_restrict_union`, `moreInformative_costOn_restrict_union`,
    `moreInformative_yieldOn_iff_on_union`, `moreInformative_costOn_iff_on_union`
  - Eq. (138) and Remark 67 (lines 226–257): `fourElemRT`, `fourElemFn`,
    `fourElemFn_not_resourceMonotone`, `fourElemFn_witnesses_both_pairs`,
    `no_single_monotone_witnesses_both_pairs`, `fourElemFn_yield_const`, `fourElemFn_cost_const`
  - Example 68 ("chains admit a most informative function", lines 259–264):
    `moreInformativePartial_of_strict_not_convGe`,
    `exists_mostInformative_monotone_of_countable_chain`,
    `exists_mostInformative_genYield_genCost_of_countable_chain`

## Formalization Notes

- Proposition 64 (`sections/Ordering_monotones.tex`, lines 83–112, Eqs. (129a)–(130b)) and
  Corollary 66 (lines 202–220, Eqs. (137a)–(137b)): the forward implications require domain
  compatibility (`W ∩ ↓_D(r) = W' ∩ ↓_D(r)`), finiteness of `W ∩ ↓_D(r)`, and `f w ≠ ⊥` on `W'`
  (and dually for `cost`); compiling counterexamples live in
  `Papers.arxiv_1912_07085.PowerdomainQuotients` and `README.md`.
- Example 68 ("chains admit a most informative function", `sections/Ordering_monotones.tex`,
  lines 259–264):
  chains of cardinality exceeding `#EReal` (such as `Set EReal` under a well-order) cannot embed
  strictly into `EReal`, so existence of a single maximally informative monotone requires an
  order-separability condition satisfied by all countable chains (`W.Countable`); see
  `counterexample_uncountable_chain_no_most_informative_monotone` in `PowerdomainQuotients.lean`.
-/

public section

open Order Set

namespace Papers.arxiv_1912_07085

/-! ### Informativeness Preorder on Monotones and Partial Functions -/

section Informativeness

/-- The set of `f`-interesting pairs `{(a, b) | f a < f b}` witnessing non-order relations
(Eq. (124)). -/
@[expose]
def interestingPairs {A : Type*} (f : A → EReal) : Set (A × A) :=
  {p | f p.1 < f p.2}

lemma interestingPairs_def {A : Type*} (f : A → EReal) :
    interestingPairs f = {p | f p.1 < f p.2} :=
  rfl

@[simp]
lemma mem_interestingPairs_iff {A : Type*} (f : A → EReal) (p : A × A) :
    p ∈ interestingPairs f ↔ f p.1 < f p.2 :=
  Iff.rfl

/-- A function `f : A → EReal` is monotone iff `f a < f b` implies `¬ b ≤ a` for all `a, b`
(Eq. (123)). -/
theorem monotone_iff_interestingPairs_not_le {A : Type*} [Preorder A] (f : A → EReal) :
    Monotone f ↔ ∀ a b : A, (a, b) ∈ interestingPairs f → ¬ b ≤ a where
  mp hf a b hab hba := not_lt_of_ge (hf hba) hab
  mpr h a b hab := by
    by_contra hlt
    push Not at hlt
    exact h b a hlt hab

/-- Informativeness preorder `f ⊒_A g` (Definition 62, Eq. (125)): `f` is at least as
informative as `g` when every `g`-interesting pair is `f`-interesting. -/
@[expose]
def MoreInformativeMonotone {A : Type*} (f g : A → EReal) : Prop :=
  interestingPairs g ⊆ interestingPairs f

lemma moreInformativeMonotone_def {A : Type*} (f g : A → EReal) :
    MoreInformativeMonotone f g ↔ interestingPairs g ⊆ interestingPairs f :=
  Iff.rfl

lemma moreInformativeMonotone_refl {A : Type*} (f : A → EReal) :
    MoreInformativeMonotone f f :=
  Subset.rfl

lemma moreInformativeMonotone_trans {A : Type*} {f g h : A → EReal}
    (hfg : MoreInformativeMonotone f g) (hgh : MoreInformativeMonotone g h) :
    MoreInformativeMonotone f h :=
  hgh.trans hfg

/-- Preorder on monotone functions `{f : A → EReal // Monotone f}` given by `g ≤ f` iff
`MoreInformativeMonotone f g` (Definition 62, Eq. (125)). -/
@[instance_reducible]
noncomputable def preorderMonotone (A : Type*) [Preorder A] :
    Preorder {f : A → EReal // Monotone f} where
  le g f := MoreInformativeMonotone f.1 g.1
  lt g f := MoreInformativeMonotone f.1 g.1 ∧ ¬ MoreInformativeMonotone g.1 f.1
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Three-way characterization of informativeness (Eqs. (126a)–(126b)):
`f ⊒ g` iff `g a < g b → f a < f b` iff `f b ≤ f a → g b ≤ g a`. -/
theorem moreInformativeMonotone_tfae {A : Type*} (f g : A → EReal) :
    [MoreInformativeMonotone f g,
     ∀ a b : A, g a < g b → f a < f b,
     ∀ a b : A, f b ≤ f a → g b ≤ g a].TFAE := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h a b hab ↦ (mem_interestingPairs_iff f (a, b)).mp
       (h ((mem_interestingPairs_iff g (a, b)).mpr hab)),
     fun h p hp ↦
       (mem_interestingPairs_iff f p).mpr (h p.1 p.2 ((mem_interestingPairs_iff g p).mp hp))⟩
  tfae_have 2 → 3 := fun h a b hfa ↦
    not_lt.mp fun hab ↦ not_le_of_gt (h a b hab) hfa
  tfae_have 3 → 2 := fun h a b hab ↦
    not_le.mp fun hfa ↦ not_lt_of_ge (h a b hfa) hab
  tfae_finish

/-- The set of `f_W`-interesting pairs `{(a, b) ∈ W × W | f a < f b ∧ ¬ b ≤ a}` witnessing
non-order relations within a partial domain `W` (Eq. (127)). -/
@[expose]
def partialInterestingPairs {A : Type*} [Preorder A] (f : A → EReal) (W : Set A) :
    Set (A × A) :=
  {p | p.1 ∈ W ∧ p.2 ∈ W ∧ f p.1 < f p.2 ∧ ¬ p.2 ≤ p.1}

lemma partialInterestingPairs_def {A : Type*} [Preorder A] (f : A → EReal) (W : Set A) :
    partialInterestingPairs f W = {p | p.1 ∈ W ∧ p.2 ∈ W ∧ f p.1 < f p.2 ∧ ¬ p.2 ≤ p.1} :=
  rfl

@[simp]
lemma mem_partialInterestingPairs_iff {A : Type*} [Preorder A] (f : A → EReal) (W : Set A)
    (p : A × A) :
    p ∈ partialInterestingPairs f W ↔ p.1 ∈ W ∧ p.2 ∈ W ∧ f p.1 < f p.2 ∧ ¬ p.2 ≤ p.1 :=
  Iff.rfl

/-- When `f` is monotone on `W`, `partialInterestingPairs f W` drops the redundant `¬ b ≤ a`
condition. -/
theorem partialInterestingPairs_eq_of_monotoneOn {A : Type*} [Preorder A] {f : A → EReal}
    {W : Set A} (hf : MonotoneOn f W) :
    partialInterestingPairs f W = {p | p.1 ∈ W ∧ p.2 ∈ W ∧ f p.1 < f p.2} := by
  ext ⟨a, b⟩
  simp only [mem_partialInterestingPairs_iff, mem_ofPred_eq]
  refine ⟨fun ⟨ha, hb, hab, _⟩ ↦ ⟨ha, hb, hab⟩, fun ⟨ha, hb, hab⟩ ↦ ⟨ha, hb, hab, ?_⟩⟩
  intro hba
  exact not_lt_of_ge (hf hb ha hba) hab

/-- Informativeness preorder `f_W ⊒ g_{W'}` on partial functions (Definition 63, Eq. (128)):
`f_W` witnesses every nonconvertibility in `W'` that `g_{W'}` witnesses. -/
@[expose]
def MoreInformativePartial {A : Type*} [Preorder A] (f : A → EReal) (W : Set A) (g : A → EReal)
    (W' : Set A) : Prop :=
  partialInterestingPairs g W' ⊆ partialInterestingPairs f W

lemma moreInformativePartial_def {A : Type*} [Preorder A] (f : A → EReal) (W : Set A)
    (g : A → EReal) (W' : Set A) :
    MoreInformativePartial f W g W' ↔ partialInterestingPairs g W' ⊆ partialInterestingPairs f W :=
  Iff.rfl

lemma moreInformativePartial_refl {A : Type*} [Preorder A] (f : A → EReal) (W : Set A) :
    MoreInformativePartial f W f W :=
  Subset.rfl

lemma moreInformativePartial_trans {A : Type*} [Preorder A] {f g h : A → EReal}
    {W₁ W₂ W₃ : Set A} (h₁₂ : MoreInformativePartial f W₁ g W₂)
    (h₂₃ : MoreInformativePartial g W₂ h W₃) :
    MoreInformativePartial f W₁ h W₃ :=
  h₂₃.trans h₁₂

end Informativeness

/-! ### Yield and Cost of More Informative Functions -/

namespace UniversallyCombinableResourceTheory

section ExtensionAndInformativeness

variable {R : Type*} (RT : UniversallyCombinableResourceTheory R)

/-- **Extensions of monotones agree on the original domain**
(Proposition 65, Eq. (136)): if `f` is monotone on
`W`, then `RT.yieldOn f W r = f r` for every `r ∈ W`. -/
theorem yieldOn_eq_of_monotoneOn {f : R → EReal} {W : Set R}
    (hf : MonotoneOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)) {r : R} (hr : r ∈ W) :
    RT.yieldOn f W r = f r := by
  apply le_antisymm
  · rw [RT.yieldOn_eq_sSup_comb_inter]
    refine sSup_le ?_
    rintro _ ⟨s, ⟨hsr, hsW⟩, rfl⟩
    have hle : RT.toRes s ≤ RT.toRes r :=
      (RT.res_le_iff (RT.toRes s) (RT.toRes r)).mpr ((RT.convGe_def r s).mpr hsr)
    exact hf (mem_image_of_mem _ hsW) (mem_image_of_mem _ hr) hle
  · exact RT.le_yieldOn_self f hr

/-- **Extensions of monotones agree on the original domain**
(Proposition 65, Eq. (136)): if `f` is monotone on
`W`, then `RT.costOn f W r = f r` for every `r ∈ W`. -/
theorem costOn_eq_of_monotoneOn {f : R → EReal} {W : Set R}
    (hf : MonotoneOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)) {r : R} (hr : r ∈ W) :
    RT.costOn f W r = f r := by
  apply le_antisymm
  · exact RT.costOn_le_self f hr
  · rw [RT.costOn_eq_sInf_comb_inter]
    refine le_sInf ?_
    rintro _ ⟨s, ⟨hrs, hsW⟩, rfl⟩
    have hle : RT.toRes r ≤ RT.toRes s :=
      (RT.res_le_iff (RT.toRes r) (RT.toRes s)).mpr ((RT.convGe_def s r).mpr hrs)
    exact hf (mem_image_of_mem _ hr) (mem_image_of_mem _ hsW) hle

private lemma exists_eq_sSup_of_finite {α : Type*} (f : α → EReal) {S : Set α}
    (hFin : S.Finite) (hNe : S.Nonempty) : ∃ x ∈ S, sSup (f '' S) = f x := by
  induction S, hFin using Set.Finite.induction_on with
  | empty => exact absurd hNe not_nonempty_empty
  | @insert a T haT hTFin ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTNe
    · exact ⟨a, mem_insert a ∅, by simp⟩
    · obtain ⟨b, hbT, hbEq⟩ := ih hTNe
      rw [image_insert_eq, sSup_insert, hbEq]
      rcases le_total (f a) (f b) with hab | hba
      · exact ⟨b, mem_insert_of_mem a hbT, sup_of_le_right hab⟩
      · exact ⟨a, mem_insert a T, sup_of_le_left hba⟩

private lemma exists_eq_sInf_of_finite {α : Type*} (f : α → EReal) {S : Set α}
    (hFin : S.Finite) (hNe : S.Nonempty) : ∃ x ∈ S, sInf (f '' S) = f x := by
  induction S, hFin using Set.Finite.induction_on with
  | empty => exact absurd hNe not_nonempty_empty
  | @insert a T haT hTFin ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTNe
    · exact ⟨a, mem_insert a ∅, by simp⟩
    · obtain ⟨b, hbT, hbEq⟩ := ih hTNe
      rw [image_insert_eq, sInf_insert, hbEq]
      rcases le_total (f a) (f b) with hab | hba
      · exact ⟨a, mem_insert a T, inf_of_le_left hab⟩
      · exact ⟨b, mem_insert_of_mem a hbT, inf_of_le_right hba⟩

private lemma exists_eq_genYield_of_finite {f : R → EReal} {W D : Set R} {r : R}
    (hFin : (W ∩ RT.relImage D r).Finite) (hNe : (W ∩ RT.relImage D r).Nonempty) :
    ∃ r₂ ∈ W ∩ RT.relImage D r, RT.genYield f W D r = f r₂ := by
  obtain ⟨r₂, hr₂, hEq⟩ := exists_eq_sSup_of_finite f hFin hNe
  refine ⟨r₂, hr₂, ?_⟩
  rw [RT.genYield_eq_sSup, ← RT.relImage_def, inter_comm (RT.relImage D r) W]
  exact hEq

private lemma exists_eq_genCost_of_finite {f : R → EReal} {W D : Set R} {s : R}
    (hFin : (W ∩ RT.relPreimage D s).Finite) (hNe : (W ∩ RT.relPreimage D s).Nonempty) :
    ∃ s₂ ∈ W ∩ RT.relPreimage D s, RT.genCost f W D s = f s₂ := by
  obtain ⟨s₂, hs₂, hEq⟩ := exists_eq_sInf_of_finite f hFin hNe
  refine ⟨s₂, hs₂, ?_⟩
  rw [RT.genCost_eq_sInf, ← RT.relPreimage_def, inter_comm (RT.relPreimage D s) W]
  exact hEq

/-- **Repaired forward direction of Proposition `\label{thm:yield and cost from more informative
functions}` (generalized yield)**: when `D` is downward closed, `W ∩ ↓_D(r) = W' ∩ ↓_D(r)`,
`W ∩ ↓_D(r)` is finite for every `r`, and `f w ≠ ⊥` on `W'`, `f_W ⊒ g_{W'}` implies
`genYield f W D ⊒ genYield g W' D`. -/
theorem moreInformative_genYield_of_finite {f g : R → EReal} {W W' D : Set R}
    (hD : RT.IsDownwardClosed D)
    (hDom : ∀ r : R, W ∩ RT.relImage D r = W' ∩ RT.relImage D r)
    (hInf : MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
      (fun x : RT.Res ↦ g x.val) (RT.toRes '' W'))
    (hFin : ∀ r : R, (W ∩ RT.relImage D r).Finite)
    (hBot : ∀ w ∈ W', f w ≠ ⊥) :
    MoreInformativeMonotone (RT.genYield f W D) (RT.genYield g W' D) := by
  rintro ⟨r, s⟩ hg
  rw [mem_interestingPairs_iff] at hg ⊢
  have hS's : (W' ∩ RT.relImage D s).Nonempty := by
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty] at hEmpty
    have hEqBot : RT.genYield g W' D s = ⊥ :=
      RT.genYield_empty_inter (by rwa [inter_comm])
    rw [hEqBot] at hg
    exact not_lt_bot hg
  obtain ⟨w₀, hw₀Mem⟩ := hS's
  have hw₀W' : w₀ ∈ W' := hw₀Mem.1
  have hw₀WMem : w₀ ∈ W ∩ RT.relImage D s := (hDom s).symm ▸ hw₀Mem
  have hSfs : f w₀ ≤ RT.genYield f W D s := RT.le_genYield_of_mem hw₀WMem.2 hw₀WMem.1
  by_cases hSr : (W ∩ RT.relImage D r).Nonempty
  · obtain ⟨r₂, hr₂Mem, hEqr⟩ := exists_eq_genYield_of_finite RT (hFin r) hSr
    have hr₂W'Mem : r₂ ∈ W' ∩ RT.relImage D r := hDom r ▸ hr₂Mem
    have hr₂W' : r₂ ∈ W' := hr₂W'Mem.1
    have hr₂Dr : r₂ ∈ RT.relImage D r := hr₂Mem.2
    have hgr₂ : g r₂ ≤ RT.genYield g W' D r := RT.le_genYield_of_mem hr₂Dr hr₂W'
    have hg' : RT.genYield g W' D r < RT.genYield g W' D s := hg
    rw [RT.genYield_eq_sSup g W' D s, lt_sSup_iff] at hg'
    rcases hg' with ⟨_, ⟨s₂, ⟨hs₂Ds, hs₂W'⟩, rfl⟩, hgs₂⟩
    have hs₂Ds' : s₂ ∈ RT.relImage D s := (RT.mem_relImage_iff D s s₂).mpr hs₂Ds
    have hr₂s₂ : g r₂ < g s₂ := lt_of_le_of_lt hgr₂ hgs₂
    have hNotLe : ¬ (RT.toRes s₂ ≤ RT.toRes r₂) := by
      intro hrs₂
      have hs₂Dr : s₂ ∈ RT.relImage D r := RT.mem_relImage_of_convGe hD hr₂Dr hrs₂
      exact not_lt_of_ge (RT.le_genYield_of_mem hs₂Dr hs₂W') hgs₂
    have hMemG : (RT.toRes r₂, RT.toRes s₂) ∈
        partialInterestingPairs (fun x : RT.Res ↦ g x.val) (RT.toRes '' W') :=
      ⟨mem_image_of_mem _ hr₂W', mem_image_of_mem _ hs₂W', hr₂s₂, hNotLe⟩
    obtain ⟨_, ⟨s₂', hs₂'W, hs₂'Eq⟩, hfs₂, _⟩ := hInf hMemG
    cases hs₂'Eq
    rw [hEqr]
    exact lt_of_lt_of_le hfs₂ (RT.le_genYield_of_mem hs₂Ds' hs₂'W)
  · rw [not_nonempty_iff_eq_empty] at hSr
    have hEqBot : RT.genYield f W D r = ⊥ :=
      RT.genYield_empty_inter (by rwa [inter_comm])
    rw [hEqBot]
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (hBot w₀ hw₀W')) hSfs

/-- **Repaired forward direction of Proposition `\label{thm:yield and cost from more informative
functions}` (generalized cost)**: when `D` is downward closed, `W ∩ ↑_D(s) = W' ∩ ↑_D(s)`,
`W ∩ ↑_D(s)` is finite for every `s`, and `f w ≠ ⊤` on `W'`, `f_W ⊒ g_{W'}` implies
`genCost f W D ⊒ genCost g W' D`. -/
theorem moreInformative_genCost_of_finite {f g : R → EReal} {W W' D : Set R}
    (hD : RT.IsDownwardClosed D)
    (hDom : ∀ s : R, W ∩ RT.relPreimage D s = W' ∩ RT.relPreimage D s)
    (hInf : MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
      (fun x : RT.Res ↦ g x.val) (RT.toRes '' W'))
    (hFin : ∀ s : R, (W ∩ RT.relPreimage D s).Finite)
    (hTop : ∀ w ∈ W', f w ≠ ⊤) :
    MoreInformativeMonotone (RT.genCost f W D) (RT.genCost g W' D) := by
  rintro ⟨r, s⟩ hg
  rw [mem_interestingPairs_iff] at hg ⊢
  have hS'r : (W' ∩ RT.relPreimage D r).Nonempty := by
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty] at hEmpty
    have hEqTop : RT.genCost g W' D r = ⊤ :=
      RT.genCost_empty_inter (by rwa [inter_comm])
    rw [hEqTop] at hg
    exact not_top_lt hg
  obtain ⟨w₀, hw₀Mem⟩ := hS'r
  have hw₀W' : w₀ ∈ W' := hw₀Mem.1
  have hw₀WMem : w₀ ∈ W ∩ RT.relPreimage D r := (hDom r).symm ▸ hw₀Mem
  have hSfr : RT.genCost f W D r ≤ f w₀ := RT.genCost_le_of_mem hw₀WMem.2 hw₀WMem.1
  by_cases hSs : (W ∩ RT.relPreimage D s).Nonempty
  · obtain ⟨s₂, hs₂Mem, hEqs⟩ := exists_eq_genCost_of_finite RT (hFin s) hSs
    have hs₂W'Mem : s₂ ∈ W' ∩ RT.relPreimage D s := hDom s ▸ hs₂Mem
    have hs₂W' : s₂ ∈ W' := hs₂W'Mem.1
    have hs₂Ds : s₂ ∈ RT.relPreimage D s := hs₂Mem.2
    have hgs₂ : RT.genCost g W' D s ≤ g s₂ := RT.genCost_le_of_mem hs₂Ds hs₂W'
    have hg' : RT.genCost g W' D r < RT.genCost g W' D s := hg
    rw [RT.genCost_eq_sInf, sInf_lt_iff] at hg'
    rcases hg' with ⟨_, ⟨r₂, ⟨hr₂Dr, hr₂W'⟩, rfl⟩, hgr₂⟩
    have hr₂Dr' : r₂ ∈ RT.relPreimage D r := (RT.mem_relPreimage_iff D r r₂).mpr hr₂Dr
    have hr₂s₂ : g r₂ < g s₂ := lt_of_lt_of_le hgr₂ hgs₂
    have hNotLe : ¬ (RT.toRes s₂ ≤ RT.toRes r₂) := by
      intro hrs₂
      have hr₂Ds : r₂ ∈ RT.relPreimage D s := RT.mem_relPreimage_of_convGe hD hs₂Ds hrs₂
      exact not_lt_of_ge (RT.genCost_le_of_mem hr₂Ds hr₂W') hgr₂
    have hMemG : (RT.toRes r₂, RT.toRes s₂) ∈
        partialInterestingPairs (fun x : RT.Res ↦ g x.val) (RT.toRes '' W') :=
      ⟨mem_image_of_mem _ hr₂W', mem_image_of_mem _ hs₂W', hr₂s₂, hNotLe⟩
    obtain ⟨⟨r₂', hr₂'W, hr₂'Eq⟩, _, hfr₂, _⟩ := hInf hMemG
    cases hr₂'Eq
    rw [hEqs]
    exact lt_of_le_of_lt (RT.genCost_le_of_mem hr₂Dr' hr₂'W) hfr₂
  · rw [not_nonempty_iff_eq_empty] at hSs
    have hEqTop : RT.genCost f W D s = ⊤ :=
      RT.genCost_empty_inter (by rwa [inter_comm])
    rw [hEqTop]
    exact lt_of_le_of_lt hSfr (lt_top_iff_ne_top.mpr (hTop w₀ hw₀W'))

/-- Unconditional converse for `yieldOn` when `f` and `g` are monotone on `W`
(`eq:yield from more informative monotones`). -/
theorem moreInformativePartial_of_moreInformative_yieldOn {f g : R → EReal} {W : Set R}
    (hf : MonotoneOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W))
    (hg : MonotoneOn (fun x : RT.Res ↦ g x.val) (RT.toRes '' W))
    (hYield : MoreInformativeMonotone (RT.yieldOn f W) (RT.yieldOn g W)) :
    MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
      (fun x : RT.Res ↦ g x.val) (RT.toRes '' W) := by
  rintro ⟨_, _⟩ ⟨⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩, hgs, hNotLe⟩
  have hyG : (r, s) ∈ interestingPairs (RT.yieldOn g W) := by
    rw [mem_interestingPairs_iff, RT.yieldOn_eq_of_monotoneOn hg hr,
      RT.yieldOn_eq_of_monotoneOn hg hs]
    exact hgs
  have hyF := hYield hyG
  rw [mem_interestingPairs_iff, RT.yieldOn_eq_of_monotoneOn hf hr,
    RT.yieldOn_eq_of_monotoneOn hf hs] at hyF
  exact ⟨mem_image_of_mem _ hr, mem_image_of_mem _ hs, hyF, hNotLe⟩

/-- Unconditional converse for `costOn` when `f` and `g` are monotone on `W`
(`eq:cost from more informative monotones`). -/
theorem moreInformativePartial_of_moreInformative_costOn {f g : R → EReal} {W : Set R}
    (hf : MonotoneOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W))
    (hg : MonotoneOn (fun x : RT.Res ↦ g x.val) (RT.toRes '' W))
    (hCost : MoreInformativeMonotone (RT.costOn f W) (RT.costOn g W)) :
    MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
      (fun x : RT.Res ↦ g x.val) (RT.toRes '' W) := by
  rintro ⟨_, _⟩ ⟨⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩, hgs, hNotLe⟩
  have hcG : (r, s) ∈ interestingPairs (RT.costOn g W) := by
    rw [mem_interestingPairs_iff, RT.costOn_eq_of_monotoneOn hg hr,
      RT.costOn_eq_of_monotoneOn hg hs]
    exact hgs
  have hcF := hCost hcG
  rw [mem_interestingPairs_iff, RT.costOn_eq_of_monotoneOn hf hr,
    RT.costOn_eq_of_monotoneOn hf hs] at hcF
  exact ⟨mem_image_of_mem _ hr, mem_image_of_mem _ hs, hcF, hNotLe⟩

/-- Full equivalence `f_W ⊒ g_W ↔ yieldOn f W ⊒ yieldOn g W` for monotones `f, g` on `W`
(Proposition 64, Eq. (130a)). -/
theorem moreInformative_yieldOn_iff {f g : R → EReal} {W : Set R}
    (hf : MonotoneOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W))
    (hg : MonotoneOn (fun x : RT.Res ↦ g x.val) (RT.toRes '' W))
    (hFin : ∀ r : R, (W ∩ RT.relImage RT.free r).Finite)
    (hBot : ∀ w ∈ W, f w ≠ ⊥) :
    MoreInformativeMonotone (RT.yieldOn f W) (RT.yieldOn g W) ↔
      MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
        (fun x : RT.Res ↦ g x.val) (RT.toRes '' W) where
  mp := RT.moreInformativePartial_of_moreInformative_yieldOn hf hg
  mpr h := by
    rw [← RT.genYield_free_eq, ← RT.genYield_free_eq]
    have hFreeDC : RT.IsDownwardClosed RT.free :=
      (RT.exists_comb_free_iff_isDownwardClosed RT.free).mpr ⟨RT.neutral, (RT.comb_neutral _).symm⟩
    exact RT.moreInformative_genYield_of_finite hFreeDC (fun _ ↦ rfl) h hFin hBot

/-- Full equivalence `f_W ⊒ g_W ↔ costOn f W ⊒ costOn g W` for monotones `f, g` on `W`
(Proposition 64, Eq. (130b)). -/
theorem moreInformative_costOn_iff {f g : R → EReal} {W : Set R}
    (hf : MonotoneOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W))
    (hg : MonotoneOn (fun x : RT.Res ↦ g x.val) (RT.toRes '' W))
    (hFin : ∀ s : R, (W ∩ RT.relPreimage RT.free s).Finite)
    (hTop : ∀ w ∈ W, f w ≠ ⊤) :
    MoreInformativeMonotone (RT.costOn f W) (RT.costOn g W) ↔
      MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
        (fun x : RT.Res ↦ g x.val) (RT.toRes '' W) where
  mp := RT.moreInformativePartial_of_moreInformative_costOn hf hg
  mpr h := by
    rw [← RT.genCost_free_eq, ← RT.genCost_free_eq]
    have hFreeDC : RT.IsDownwardClosed RT.free :=
      (RT.exists_comb_free_iff_isDownwardClosed RT.free).mpr ⟨RT.neutral, (RT.comb_neutral _).symm⟩
    exact RT.moreInformative_genCost_of_finite hFreeDC (fun _ ↦ rfl) h hFin hTop

/-- Idempotence of `yieldOn` when enlarging the domain from `W` to `W ∪ W'`. -/
theorem yieldOn_yieldOn_union_left (f : R → EReal) (W W' : Set R) :
    RT.yieldOn (RT.yieldOn f W) (W ∪ W') = RT.yieldOn f W := by
  ext r
  have hMono :=
    (RT.resourceMonotone_iff_monotone (RT.yieldOn f W)).mp (RT.yieldOn_resourceMonotone f W)
  apply le_antisymm
  · rw [RT.yieldOn_eq_sSup_comb_inter]
    refine sSup_le ?_
    rintro _ ⟨t, ⟨htr, _⟩, rfl⟩
    exact hMono ((RT.convGe_def r t).mpr htr)
  · rw [RT.yieldOn_eq_sSup_comb_inter, RT.yieldOn_eq_sSup_comb_inter]
    refine sSup_le ?_
    rintro _ ⟨w, ⟨hwr, hwW⟩, rfl⟩
    have hMem : w ∈ RT.comb RT.free {r} ∩ (W ∪ W') := ⟨hwr, Or.inl hwW⟩
    exact (RT.le_yieldOn_self f hwW).trans
      (le_sSup (mem_image_of_mem (RT.yieldOn f W) hMem))

/-- Idempotence of `costOn` when enlarging the domain from `W` to `W ∪ W'`. -/
theorem costOn_costOn_union_left (f : R → EReal) (W W' : Set R) :
    RT.costOn (RT.costOn f W) (W ∪ W') = RT.costOn f W := by
  ext r
  have hMono :=
    (RT.resourceMonotone_iff_monotone (RT.costOn f W)).mp (RT.costOn_resourceMonotone f W)
  apply le_antisymm
  · rw [RT.costOn_eq_sInf_comb_inter, RT.costOn_eq_sInf_comb_inter]
    refine le_sInf ?_
    rintro _ ⟨w, ⟨hrw, hwW⟩, rfl⟩
    have hMem : w ∈ {s : R | r ∈ RT.comb RT.free {s}} ∩ (W ∪ W') := ⟨hrw, Or.inl hwW⟩
    exact (sInf_le (mem_image_of_mem (RT.costOn f W) hMem)).trans
      (RT.costOn_le_self f hwW)
  · rw [RT.costOn_eq_sInf_comb_inter (RT.costOn f W) (W ∪ W') r]
    refine le_sInf ?_
    rintro y ⟨t, ⟨hrt, _⟩, rfl⟩
    exact hMono ((RT.convGe_def t r).mpr hrt)

/-- Unconditional restriction implication of Corollary
Corollary 66 (Eqs. (137a)–(137b)) for `yieldOn`. -/
theorem moreInformative_yieldOn_restrict_union {f g : R → EReal} {W W' : Set R}
    (h : MoreInformativeMonotone (RT.yieldOn f W) (RT.yieldOn g W')) :
    ∀ r ∈ W ∪ W', ∀ s ∈ W ∪ W',
      RT.yieldOn g W' r < RT.yieldOn g W' s → RT.yieldOn f W r < RT.yieldOn f W s :=
  fun r _ s _ hlt ↦ (mem_interestingPairs_iff _ (r, s)).mp
    (h ((mem_interestingPairs_iff _ (r, s)).mpr hlt))

/-- Unconditional restriction implication of Corollary
Corollary 66 (Eqs. (137a)–(137b)) for `costOn`. -/
theorem moreInformative_costOn_restrict_union {f g : R → EReal} {W W' : Set R}
    (h : MoreInformativeMonotone (RT.costOn f W) (RT.costOn g W')) :
    ∀ r ∈ W ∪ W', ∀ s ∈ W ∪ W',
      RT.costOn g W' r < RT.costOn g W' s → RT.costOn f W r < RT.costOn f W s :=
  fun r _ s _ hlt ↦ (mem_interestingPairs_iff _ (r, s)).mp
    (h ((mem_interestingPairs_iff _ (r, s)).mpr hlt))

/-- Repaired equivalence
Corollary 66 (Eqs. (137a)–(137b)) for `yieldOn` when
`(W ∪ W') ∩ ↓(r)` is finite and `yieldOn f W` avoids `⊥` on `W ∪ W'`. -/
theorem moreInformative_yieldOn_iff_on_union {f g : R → EReal} {W W' : Set R}
    (hFin : ∀ r : R, ((W ∪ W') ∩ RT.relImage RT.free r).Finite)
    (hBot : ∀ u ∈ W ∪ W', RT.yieldOn f W u ≠ ⊥) :
    (∀ r ∈ W ∪ W', ∀ s ∈ W ∪ W',
      RT.yieldOn g W' r < RT.yieldOn g W' s → RT.yieldOn f W r < RT.yieldOn f W s) ↔
      MoreInformativeMonotone (RT.yieldOn f W) (RT.yieldOn g W') where
  mp h := by
    have hfMono : MonotoneOn (fun x : RT.Res ↦ RT.yieldOn f W x.val) (RT.toRes '' (W ∪ W')) :=
      fun _ _ _ _ hle ↦
        (RT.resourceMonotone_iff_monotone _).mp (RT.yieldOn_resourceMonotone f W) hle
    have hgMono : MonotoneOn (fun x : RT.Res ↦ RT.yieldOn g W' x.val) (RT.toRes '' (W ∪ W')) :=
      fun _ _ _ _ hle ↦
        (RT.resourceMonotone_iff_monotone _).mp (RT.yieldOn_resourceMonotone g W') hle
    have hPart : MoreInformativePartial
        (fun x : RT.Res ↦ RT.yieldOn f W x.val) (RT.toRes '' (W ∪ W'))
        (fun x : RT.Res ↦ RT.yieldOn g W' x.val) (RT.toRes '' (W ∪ W')) := by
      rw [moreInformativePartial_def, partialInterestingPairs_eq_of_monotoneOn hfMono,
        partialInterestingPairs_eq_of_monotoneOn hgMono]
      rintro ⟨_, _⟩ ⟨⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩, hgs⟩
      exact ⟨mem_image_of_mem _ hr, mem_image_of_mem _ hs, h r hr s hs hgs⟩
    have hFull := (RT.moreInformative_yieldOn_iff hfMono hgMono hFin hBot).mpr hPart
    have hgUnion : RT.yieldOn (RT.yieldOn g W') (W ∪ W') = RT.yieldOn g W' := by
      rw [union_comm W W']
      exact RT.yieldOn_yieldOn_union_left g W' W
    rwa [RT.yieldOn_yieldOn_union_left f W W', hgUnion] at hFull
  mpr := RT.moreInformative_yieldOn_restrict_union

/-- Repaired equivalence
Corollary 66 (Eqs. (137a)–(137b)) for `costOn` when
`(W ∪ W') ∩ ↑(s)` is finite and `costOn f W` avoids `⊤` on `W ∪ W'`. -/
theorem moreInformative_costOn_iff_on_union {f g : R → EReal} {W W' : Set R}
    (hFin : ∀ s : R, ((W ∪ W') ∩ RT.relPreimage RT.free s).Finite)
    (hTop : ∀ u ∈ W ∪ W', RT.costOn f W u ≠ ⊤) :
    (∀ r ∈ W ∪ W', ∀ s ∈ W ∪ W',
      RT.costOn g W' r < RT.costOn g W' s → RT.costOn f W r < RT.costOn f W s) ↔
      MoreInformativeMonotone (RT.costOn f W) (RT.costOn g W') where
  mp h := by
    have hfMono : MonotoneOn (fun x : RT.Res ↦ RT.costOn f W x.val) (RT.toRes '' (W ∪ W')) :=
      fun _ _ _ _ hle ↦
        (RT.resourceMonotone_iff_monotone _).mp (RT.costOn_resourceMonotone f W) hle
    have hgMono : MonotoneOn (fun x : RT.Res ↦ RT.costOn g W' x.val) (RT.toRes '' (W ∪ W')) :=
      fun _ _ _ _ hle ↦
        (RT.resourceMonotone_iff_monotone _).mp (RT.costOn_resourceMonotone g W') hle
    have hPart : MoreInformativePartial
        (fun x : RT.Res ↦ RT.costOn f W x.val) (RT.toRes '' (W ∪ W'))
        (fun x : RT.Res ↦ RT.costOn g W' x.val) (RT.toRes '' (W ∪ W')) := by
      rw [moreInformativePartial_def, partialInterestingPairs_eq_of_monotoneOn hfMono,
        partialInterestingPairs_eq_of_monotoneOn hgMono]
      rintro ⟨_, _⟩ ⟨⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩, hgs⟩
      exact ⟨mem_image_of_mem _ hr, mem_image_of_mem _ hs, h r hr s hs hgs⟩
    have hFull := (RT.moreInformative_costOn_iff hfMono hgMono hFin hTop).mpr hPart
    have hgUnion : RT.costOn (RT.costOn g W') (W ∪ W') = RT.costOn g W' := by
      rw [union_comm W W']
      exact RT.costOn_costOn_union_left g W' W
    rwa [RT.costOn_costOn_union_left f W W', hgUnion] at hFull
  mpr := RT.moreInformative_costOn_restrict_union

/-- Any partial function `f : R → EReal` that strictly witnesses every nonconvertibility
`¬ a ⪰ b → f a < f b` on `W` is at least as informative on `W` as any `g : R → EReal`. -/
theorem moreInformativePartial_of_strict_not_convGe {f : R → EReal} {W : Set R}
    (hfStrict : ∀ a ∈ W, ∀ b ∈ W, ¬ RT.convGe a b → f a < f b) (g : R → EReal) :
    MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
      (fun x : RT.Res ↦ g x.val) (RT.toRes '' W) := by
  rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, _, hNotLe⟩
  have hNotConv : ¬ RT.convGe a b := fun h ↦ hNotLe ((RT.res_le_iff _ _).mpr h)
  exact ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, hfStrict a ha b hb hNotConv, hNotLe⟩

/-- **Existence of a single maximally informative monotone and maximally informative generalized
yield and cost monotones on any countable chain** (`sections/Ordering_monotones.tex`,
lines 259–264): if `W ⊆ R` is countable and totally ordered under `⪰`
(`∀ a ∈ W, ∀ b ∈ W, a ⪰ b ∨ b ⪰ a`), then there exists a resource monotone `f : R → EReal`
taking finite values in `[0, 1]` (hence avoiding `⊥` and `⊤`) such that:
1. `f` strictly witnesses every nonconvertibility in `W` and dominates every `g : R → EReal` on `W`
   (`MoreInformativePartial`), and
2. for every downward closed `D ⊆ R` and every `g : R → EReal`,
   `genYield f W D ⊒ genYield g W D` and `genCost f W D ⊒ genCost g W D`. -/
theorem exists_mostInformative_genYield_genCost_of_countable_chain {W : Set R}
    (hCount : W.Countable) (hChain : ∀ a ∈ W, ∀ b ∈ W, RT.convGe a b ∨ RT.convGe b a) :
    ∃ f : R → EReal,
      RT.ResourceMonotone f ∧
      (∀ r : R, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ w ∈ W, f w ≠ ⊥ ∧ f w ≠ ⊤) ∧
      (∀ a ∈ W, ∀ b ∈ W, ¬ RT.convGe a b → f a < f b) ∧
      (∀ g : R → EReal,
        MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
          (fun x : RT.Res ↦ g x.val) (RT.toRes '' W)) ∧
      (∀ {D : Set R}, RT.IsDownwardClosed D → ∀ g : R → EReal,
        MoreInformativeMonotone (RT.genYield f W D) (RT.genYield g W D) ∧
          MoreInformativeMonotone (RT.genCost f W D) (RT.genCost g W D)) := by
  classical
  obtain ⟨inj, hinj⟩ := Set.countable_iff_exists_injective.mp hCount
  let wt : ℕ → ℝ := fun n ↦ ((1 : ℝ) / 2) ^ (n + 2)
  have hWtPos : ∀ n : ℕ, 0 < wt n := fun _ ↦ by dsimp only [wt]; positivity
  have hWtNonneg : ∀ n : ℕ, 0 ≤ wt n := fun n ↦ (hWtPos n).le
  have hWtSummable : Summable wt := by
    have hEq : wt = fun n : ℕ ↦ ((1 : ℝ) / 4) * ((1 : ℝ) / 2) ^ n := by
      ext n; dsimp only [wt]; ring
    rw [hEq]
    exact summable_geometric_two.mul_left ((1 : ℝ) / 4)
  have hWtTsum : (∑' n : ℕ, wt n) = (1 : ℝ) / 2 := by
    have hEq : wt = fun n : ℕ ↦ ((1 : ℝ) / 4) * ((1 : ℝ) / 2) ^ n := by
      ext n; dsimp only [wt]; ring
    rw [hEq, tsum_mul_left, tsum_geometric_two]
    norm_num
  let termL : R → ℕ → ℝ := fun r n ↦
    if ∃ w : W, inj w = n ∧ RT.convGe r w.1 then wt n else 0
  let termR : R → ℕ → ℝ := fun r n ↦
    if ∃ w : W, inj w = n ∧ RT.convGe r w.1 ∧ ¬ RT.convGe w.1 r then wt n else 0
  let term : R → ℕ → ℝ := fun r n ↦ termL r n + termR r n
  have hTermNonneg : ∀ r : R, ∀ n : ℕ, 0 ≤ term r n := fun r n ↦ by
    dsimp only [term, termL, termR]
    have h1 : 0 ≤ (if ∃ w : W, inj w = n ∧ RT.convGe r w.1 then wt n else 0) := by
      split_ifs
      · exact hWtNonneg n
      · exact le_rfl
    have h2 :
        0 ≤ (if ∃ w : W, inj w = n ∧ RT.convGe r w.1 ∧ ¬ RT.convGe w.1 r then wt n else 0) := by
      split_ifs
      · exact hWtNonneg n
      · exact le_rfl
    exact add_nonneg h1 h2
  have hTermBoundSummable : Summable (fun n : ℕ ↦ 2 * wt n) := hWtSummable.mul_left 2
  have hTermLe : ∀ r : R, ∀ n : ℕ, term r n ≤ 2 * wt n := fun r n ↦ by
    dsimp only [term, termL, termR]
    have h1 : (if ∃ w : W, inj w = n ∧ RT.convGe r w.1 then wt n else 0) ≤ wt n := by
      split_ifs
      · exact le_rfl
      · exact hWtNonneg n
    have h2 :
        (if ∃ w : W, inj w = n ∧ RT.convGe r w.1 ∧ ¬ RT.convGe w.1 r then wt n else 0) ≤ wt n := by
      split_ifs
      · exact le_rfl
      · exact hWtNonneg n
    linarith
  have hTermSummable : ∀ r : R, Summable (term r) := fun r ↦
    Summable.of_nonneg_of_le (hTermNonneg r) (hTermLe r) hTermBoundSummable
  let fReal : R → ℝ := fun r ↦ ∑' n : ℕ, term r n
  let f : R → EReal := fun r ↦ (fReal r : EReal)
  have hTermMono : ∀ ⦃r s : R⦄, RT.convGe r s → ∀ n : ℕ, term s n ≤ term r n := by
    intro r s hrs n
    dsimp only [term]
    have hL : termL s n ≤ termL r n := by
      dsimp only [termL]
      split_ifs with hs hr
      · exact le_rfl
      · obtain ⟨w, hwn, hsw⟩ := hs
        exact absurd ⟨w, hwn, RT.convGe_trans hrs hsw⟩ hr
      · exact hWtNonneg n
      · exact le_rfl
    have hR : termR s n ≤ termR r n := by
      dsimp only [termR]
      split_ifs with hs hr
      · exact le_rfl
      · obtain ⟨w, hwn, hsw, hNotWs⟩ := hs
        exact absurd ⟨w, hwn, RT.convGe_trans hrs hsw,
          fun hwr ↦ hNotWs (RT.convGe_trans hwr hrs)⟩ hr
      · exact hWtNonneg n
      · exact le_rfl
    exact add_le_add hL hR
  have hfMonoReal : ∀ ⦃r s : R⦄, RT.convGe r s → fReal s ≤ fReal r := fun _ _ hrs ↦
    (hTermSummable _).tsum_le_tsum (hTermMono hrs) (hTermSummable _)
  have hfNonneg : ∀ r : R, 0 ≤ fReal r := fun r ↦ tsum_nonneg (hTermNonneg r)
  have hfLeOne : ∀ r : R, fReal r ≤ 1 := by
    intro r
    have hTsumBound : (∑' n : ℕ, 2 * wt n) = 1 := by
      rw [tsum_mul_left, hWtTsum]
      norm_num
    exact ((hTermSummable r).tsum_le_tsum (hTermLe r) hTermBoundSummable).trans hTsumBound.le
  -- Left-jump bound: if `b ∈ W` and every `u ∈ S ⊆ W` satisfies `¬ u ⪰ b`, then
  -- `fReal u + wt (inj ⟨b, hb⟩) ≤ fReal b` for every `u ∈ S`.
  have hLeftJump : ∀ {b : R} (hb : b ∈ W) {u : R}, u ∈ W → ¬ RT.convGe u b →
      fReal u + wt (inj ⟨b, hb⟩) ≤ fReal b := by
    intro b hb u hu hNotUb
    have hbu : RT.convGe b u := (hChain u hu b hb).resolve_left hNotUb
    let nb : ℕ := inj ⟨b, hb⟩
    have hTermNbU : term u nb = 0 := by
      dsimp only [term, termL, termR]
      have h1 : (if ∃ w : W, inj w = nb ∧ RT.convGe u w.1 then wt nb else 0) = 0 := by
        rw [ite_eq_right]
        rintro ⟨w, hwn, huw⟩
        have hwEq : w = ⟨b, hb⟩ := hinj hwn
        subst hwEq
        exact hNotUb huw
      have h2 :
          (if ∃ w : W, inj w = nb ∧ RT.convGe u w.1 ∧ ¬ RT.convGe w.1 u then wt nb else 0) =
            0 := by
        rw [ite_eq_right]
        rintro ⟨w, hwn, huw, _⟩
        have hwEq : w = ⟨b, hb⟩ := hinj hwn
        subst hwEq
        exact hNotUb huw
      rw [h1, h2, add_zero]
    have hTermNbB : wt nb ≤ term b nb := by
      dsimp only [term, termL, termR]
      have h1 : (if ∃ w : W, inj w = nb ∧ RT.convGe b w.1 then wt nb else 0) = wt nb :=
        ite_eq_left ⟨⟨b, hb⟩, rfl, RT.convGe_refl b⟩
      have h2 :
          0 ≤ (if ∃ w : W, inj w = nb ∧ RT.convGe b w.1 ∧ ¬ RT.convGe w.1 b then wt nb else 0) := by
        split_ifs
        · exact hWtNonneg nb
        · exact le_rfl
      linarith
    have hSplitU := (hTermSummable u).tsum_eq_add_tsum_ite nb
    have hSplitB := (hTermSummable b).tsum_eq_add_tsum_ite nb
    have hRestU : Summable (fun n : ℕ ↦ ite (n = nb) 0 (term u n)) :=
      Summable.of_nonneg_of_le
        (fun n ↦ by
          split_ifs
          · exact le_rfl
          · exact hTermNonneg u n)
        (fun n ↦ by
          split_ifs
          · exact hTermNonneg u n
          · exact le_rfl)
        (hTermSummable u)
    have hRestB : Summable (fun n : ℕ ↦ ite (n = nb) 0 (term b n)) :=
      Summable.of_nonneg_of_le
        (fun n ↦ by
          split_ifs
          · exact le_rfl
          · exact hTermNonneg b n)
        (fun n ↦ by
          split_ifs
          · exact hTermNonneg b n
          · exact le_rfl)
        (hTermSummable b)
    have hRestLe :
        (∑' n : ℕ, ite (n = nb) 0 (term u n)) ≤ ∑' n : ℕ, ite (n = nb) 0 (term b n) :=
      hRestU.tsum_le_tsum
        (fun n ↦ by
          split_ifs
          · exact le_rfl
          · exact hTermMono hbu n) hRestB
    change (∑' n : ℕ, term u n) + wt nb ≤ ∑' n : ℕ, term b n
    rw [hSplitU, hSplitB, hTermNbU]
    linarith
  -- Right-jump bound: if `a ∈ W` and `u ∈ W` satisfies `¬ a ⪰ u`, then
  -- `fReal a + wt (inj ⟨a, ha⟩) ≤ fReal u`.
  have hRightJump : ∀ {a : R} (ha : a ∈ W) {u : R}, u ∈ W → ¬ RT.convGe a u →
      fReal a + wt (inj ⟨a, ha⟩) ≤ fReal u := by
    intro a ha u hu hNotAu
    have hua : RT.convGe u a := (hChain a ha u hu).resolve_left hNotAu
    let na : ℕ := inj ⟨a, ha⟩
    have hTermNaA : term a na = wt na := by
      dsimp only [term, termL, termR]
      have h1 : (if ∃ w : W, inj w = na ∧ RT.convGe a w.1 then wt na else 0) = wt na :=
        ite_eq_left ⟨⟨a, ha⟩, rfl, RT.convGe_refl a⟩
      have h2 :
          (if ∃ w : W, inj w = na ∧ RT.convGe a w.1 ∧ ¬ RT.convGe w.1 a then wt na else 0) =
            0 := by
        rw [ite_eq_right]
        rintro ⟨w, hwn, _, hNotWa⟩
        have hwEq : w = ⟨a, ha⟩ := hinj hwn
        subst hwEq
        exact hNotWa (RT.convGe_refl a)
      rw [h1, h2, add_zero]
    have hTermNaU : term u na = wt na + wt na := by
      dsimp only [term, termL, termR]
      have h1 : (if ∃ w : W, inj w = na ∧ RT.convGe u w.1 then wt na else 0) = wt na :=
        ite_eq_left ⟨⟨a, ha⟩, rfl, hua⟩
      have h2 :
          (if ∃ w : W, inj w = na ∧ RT.convGe u w.1 ∧ ¬ RT.convGe w.1 u then wt na else 0) =
            wt na :=
        ite_eq_left ⟨⟨a, ha⟩, rfl, hua, hNotAu⟩
      rw [h1, h2]
    have hSplitA := (hTermSummable a).tsum_eq_add_tsum_ite na
    have hSplitU := (hTermSummable u).tsum_eq_add_tsum_ite na
    have hRestA : Summable (fun n : ℕ ↦ ite (n = na) 0 (term a n)) :=
      Summable.of_nonneg_of_le
        (fun n ↦ by
          split_ifs
          · exact le_rfl
          · exact hTermNonneg a n)
        (fun n ↦ by
          split_ifs
          · exact hTermNonneg a n
          · exact le_rfl)
        (hTermSummable a)
    have hRestU : Summable (fun n : ℕ ↦ ite (n = na) 0 (term u n)) :=
      Summable.of_nonneg_of_le
        (fun n ↦ by
          split_ifs
          · exact le_rfl
          · exact hTermNonneg u n)
        (fun n ↦ by
          split_ifs
          · exact hTermNonneg u n
          · exact le_rfl)
        (hTermSummable u)
    have hRestLe :
        (∑' n : ℕ, ite (n = na) 0 (term a n)) ≤ ∑' n : ℕ, ite (n = na) 0 (term u n) :=
      hRestA.tsum_le_tsum
        (fun n ↦ by
          split_ifs
          · exact le_rfl
          · exact hTermMono hua n) hRestU
    change (∑' n : ℕ, term a n) + wt na ≤ ∑' n : ℕ, term u n
    rw [hSplitA, hSplitU, hTermNaA, hTermNaU]
    linarith
  have hfStrict : ∀ a ∈ W, ∀ b ∈ W, ¬ RT.convGe a b → f a < f b := by
    intro a ha b hb hNotab
    have hJump := hLeftJump hb ha hNotab
    have hPos := hWtPos (inj ⟨b, hb⟩)
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  refine ⟨f, ?_, ?_, ?_, hfStrict, RT.moreInformativePartial_of_strict_not_convGe hfStrict, ?_⟩
  · rw [RT.resourceMonotone_iff_monotone]
    intro r s hrs
    exact EReal.coe_le_coe_iff.mpr (hfMonoReal hrs)
  · intro r
    exact ⟨EReal.coe_nonneg.mpr (hfNonneg r), EReal.coe_le_coe_iff.mpr (hfLeOne r)⟩
  · intro w _
    exact ⟨EReal.coe_ne_bot (fReal w), EReal.coe_ne_top (fReal w)⟩
  · intro D hD g
    refine ⟨?_, ?_⟩
    · -- `MoreInformativeMonotone (RT.genYield f W D) (RT.genYield g W D)`
      rintro ⟨r, s⟩ hg
      rw [mem_interestingPairs_iff] at hg ⊢
      change RT.genYield f W D r < RT.genYield f W D s
      have hg' : RT.genYield g W D r < RT.genYield g W D s := hg
      rw [RT.genYield_eq_sSup g W D s, lt_sSup_iff] at hg'
      rcases hg' with ⟨_, ⟨s₂, ⟨hs₂Ds, hs₂W⟩, rfl⟩, hgs₂⟩
      have hs₂Ds' : s₂ ∈ RT.relImage D s := (RT.mem_relImage_iff D s s₂).mpr hs₂Ds
      have hNotInDr : ∀ u ∈ W, u ∈ RT.relImage D r → ¬ RT.convGe u s₂ := by
        intro u _ huDr hus₂
        have hle : RT.toRes s₂ ≤ RT.toRes u := (RT.res_le_iff _ _).mpr hus₂
        have hs₂Dr : s₂ ∈ RT.relImage D r := RT.mem_relImage_of_convGe hD huDr hle
        exact not_lt_of_ge (RT.le_genYield_of_mem hs₂Dr hs₂W) hgs₂
      by_cases hNe : (RT.comb D {r} ∩ W).Nonempty
      · let c : ℝ := fReal s₂ - wt (inj ⟨s₂, hs₂W⟩)
        have hSupLeC : RT.genYield f W D r ≤ (c : EReal) := by
          rw [RT.genYield_eq_sSup f W D r]
          refine sSup_le ?_
          rintro _ ⟨u, ⟨huDr, huW⟩, rfl⟩
          have huDr' : u ∈ RT.relImage D r := (RT.mem_relImage_iff D r u).mpr huDr
          have hJump := hLeftJump hs₂W huW (hNotInDr u huW huDr')
          exact EReal.coe_le_coe_iff.mpr (by linarith)
        have hCLtFs₂ : (c : EReal) < f s₂ := by
          have hPos := hWtPos (inj ⟨s₂, hs₂W⟩)
          exact EReal.coe_lt_coe_iff.mpr (by dsimp only [c]; linarith)
        exact (hSupLeC.trans_lt hCLtFs₂).trans_le (RT.le_genYield_of_mem (f := f) hs₂Ds' hs₂W)
      · rw [not_nonempty_iff_eq_empty] at hNe
        have hEqBot : RT.genYield f W D r = ⊥ := by
          rw [RT.genYield_eq_sSup f W D r, hNe, image_empty, sSup_empty]
        rw [hEqBot]
        have hFs₂Pos : ⊥ < f s₂ := bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot (fReal s₂))
        exact hFs₂Pos.trans_le (RT.le_genYield_of_mem (f := f) hs₂Ds' hs₂W)
    · -- `MoreInformativeMonotone (RT.genCost f W D) (RT.genCost g W D)`
      rintro ⟨r, s⟩ hg
      rw [mem_interestingPairs_iff] at hg ⊢
      change RT.genCost f W D r < RT.genCost f W D s
      have hg' : RT.genCost g W D r < RT.genCost g W D s := hg
      rw [RT.genCost_eq_sInf g W D r, sInf_lt_iff] at hg'
      rcases hg' with ⟨_, ⟨r₂, ⟨hr₂Dr, hr₂W⟩, rfl⟩, hgr₂⟩
      have hr₂Dr' : r₂ ∈ RT.relPreimage D r := (RT.mem_relPreimage_iff D r r₂).mpr hr₂Dr
      have hNotInDs : ∀ u ∈ W, u ∈ RT.relPreimage D s → ¬ RT.convGe r₂ u := by
        intro u _ huDs hr₂u
        have hle : RT.toRes u ≤ RT.toRes r₂ := (RT.res_le_iff _ _).mpr hr₂u
        have hr₂Ds : r₂ ∈ RT.relPreimage D s := RT.mem_relPreimage_of_convGe hD huDs hle
        exact not_lt_of_ge (RT.genCost_le_of_mem hr₂Ds hr₂W) hgr₂
      by_cases hNe : ({u : R | s ∈ RT.comb D {u}} ∩ W).Nonempty
      · let c : ℝ := fReal r₂ + wt (inj ⟨r₂, hr₂W⟩)
        have hCLeInf : (c : EReal) ≤ RT.genCost f W D s := by
          rw [RT.genCost_eq_sInf f W D s]
          refine le_sInf ?_
          rintro _ ⟨u, ⟨huDs, huW⟩, rfl⟩
          have huDs' : u ∈ RT.relPreimage D s := (RT.mem_relPreimage_iff D s u).mpr huDs
          have hJump := hRightJump hr₂W huW (hNotInDs u huW huDs')
          exact EReal.coe_le_coe_iff.mpr (by dsimp only [c]; linarith)
        have hFr₂LtC : f r₂ < (c : EReal) := by
          have hPos := hWtPos (inj ⟨r₂, hr₂W⟩)
          exact EReal.coe_lt_coe_iff.mpr (by dsimp only [c]; linarith)
        exact (RT.genCost_le_of_mem (f := f) hr₂Dr' hr₂W).trans_lt (hFr₂LtC.trans_le hCLeInf)
      · rw [not_nonempty_iff_eq_empty] at hNe
        have hEqTop : RT.genCost f W D s = ⊤ := by
          rw [RT.genCost_eq_sInf f W D s, hNe, image_empty, sInf_empty]
        rw [hEqTop]
        have hFr₂Top : f r₂ < ⊤ := lt_top_iff_ne_top.mpr (EReal.coe_ne_top (fReal r₂))
        exact (RT.genCost_le_of_mem (f := f) hr₂Dr' hr₂W).trans_lt hFr₂Top

/-- **Existence of a single maximally informative monotone on a countable chain**
(`sections/Ordering_monotones.tex`, lines 259–261): projection of
`exists_mostInformative_genYield_genCost_of_countable_chain` to the partial-function preorder on
`W`. -/
theorem exists_mostInformative_monotone_of_countable_chain {W : Set R}
    (hCount : W.Countable) (hChain : ∀ a ∈ W, ∀ b ∈ W, RT.convGe a b ∨ RT.convGe b a) :
    ∃ f : R → EReal,
      RT.ResourceMonotone f ∧
      (∀ r : R, 0 ≤ f r ∧ f r ≤ 1) ∧
      (∀ w ∈ W, f w ≠ ⊥ ∧ f w ≠ ⊤) ∧
      (∀ a ∈ W, ∀ b ∈ W, ¬ RT.convGe a b → f a < f b) ∧
      ∀ g : R → EReal,
        MoreInformativePartial (fun x : RT.Res ↦ f x.val) (RT.toRes '' W)
          (fun x : RT.Res ↦ g x.val) (RT.toRes '' W) := by
  obtain ⟨f, hfMono, hfRange, hfBounds, hfStrict, hfPart, _⟩ :=
    RT.exists_mostInformative_genYield_genCost_of_countable_chain hCount hChain
  exact ⟨f, hfMono, hfRange, hfBounds, hfStrict, hfPart⟩

end ExtensionAndInformativeness

end UniversallyCombinableResourceTheory

/-! ### Four-Element Non-Monotone Example (Eq. (138)) -/

section FourElementExample

private def mul4 : Fin 4 → Fin 4 → Set (Fin 4)
  | 0, 0 => {0}
  | 0, 1 => {1}
  | 1, 0 => {1}
  | 1, 1 => {1}
  | 2, 2 => {2}
  | 2, 3 => {3}
  | 3, 2 => {3}
  | 3, 3 => {3}
  | _, _ => ∅

private lemma mul4_comm (a b : Fin 4) : mul4 a b = mul4 b a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma mul4_assoc (a b c : Fin 4) :
    (⋃ x ∈ mul4 a b, mul4 x c) = ⋃ y ∈ mul4 b c, mul4 a y := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [mul4]

/-- Concrete 4-element resource theory (Eq. (138)) with `r₁ = 0 > r₂ = 1` and
`s₁ = 2 > s₂ = 3` and no other non-trivial conversions. -/
def fourElemRT : UniversallyCombinableResourceTheory (Fin 4) where
  free := univ
  comb S T := ⋃ s ∈ S, ⋃ t ∈ T, mul4 s t
  neutral := {0, 2}
  neutral_subset_free := subset_univ _
  comb_comm S T := by
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, hs, t, ht, hx⟩ ↦ ⟨t, ht, s, hs, mul4_comm s t ▸ hx⟩,
      fun ⟨t, ht, s, hs, hx⟩ ↦ ⟨s, hs, t, ht, mul4_comm t s ▸ hx⟩⟩
  comb_assoc S T U := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, hst⟩, u, hu, hxu⟩
      have h1 : x ∈ ⋃ y ∈ mul4 t u, mul4 s y := by
        rw [← mul4_assoc s t u]
        exact mem_iUnion₂.mpr ⟨_, hst, hxu⟩
      rcases mem_iUnion₂.mp h1 with ⟨y, hy, hxy⟩
      exact ⟨s, hs, y, ⟨t, ht, u, hu, hy⟩, hxy⟩
    · rintro ⟨s, hs, _, ⟨t, ht, u, hu, htu⟩, hxu⟩
      have h1 : x ∈ ⋃ y ∈ mul4 s t, mul4 y u := by
        rw [mul4_assoc s t u]
        exact mem_iUnion₂.mpr ⟨_, htu, hxu⟩
      rcases mem_iUnion₂.mp h1 with ⟨y, hy, hxy⟩
      exact ⟨y, ⟨s, hs, t, ht, hy⟩, u, hu, hxy⟩
  neutral_comb S := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, rfl | rfl, t, ht, hxt⟩ <;> fin_cases t <;>
        simp only [mul4, mem_empty_iff_false] at hxt <;>
        subst hxt <;> exact ht
    · intro hx
      fin_cases x
      · exact ⟨0, Or.inl rfl, 0, hx, by simp [mul4]⟩
      · exact ⟨0, Or.inl rfl, 1, hx, by simp [mul4]⟩
      · exact ⟨2, Or.inr rfl, 2, hx, by simp [mul4]⟩
      · exact ⟨2, Or.inr rfl, 3, hx, by simp [mul4]⟩
  free_comb_free_subset := subset_univ _
  comb_eq_biUnion S T := by
    ext x
    simp only [mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left]

lemma fourElemRT_convGe_iff (r s : Fin 4) :
    fourElemRT.convGe r s ↔ (r = 0 ∧ (s = 0 ∨ s = 1)) ∨ (r = 1 ∧ s = 1) ∨
      (r = 2 ∧ (s = 2 ∨ s = 3)) ∨ (r = 3 ∧ s = 3) := by
  rw [fourElemRT.convGe_def]
  have hMem : (s ∈ fourElemRT.comb fourElemRT.free {r}) ↔ ∃ a : Fin 4, s ∈ mul4 a r := by
    simp [fourElemRT]
  rw [hMem]
  fin_cases r <;> fin_cases s <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      and_true, and_false, or_true, or_false] <;>
    constructor <;> intro h
  all_goals
    first
    | exact False.elim h
    | trivial
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩
    | (rcases h with ⟨a, ha⟩; fin_cases a <;> simp [mul4] at ha)

/-- Function `f_W` on the 4-element resource theory taking `0` on `{r₁, s₁} = {0, 2}` and `1` on
`{r₂, s₂} = {1, 3}` (Eq. (138)). -/
noncomputable def fourElemFn : Fin 4 → EReal
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1

/-- Property (1) of `fourElemFn`: it is NOT a resource monotone. -/
theorem fourElemFn_not_resourceMonotone : ¬ fourElemRT.ResourceMonotone fourElemFn := by
  intro hM
  have h01 : fourElemRT.convGe 0 1 := (fourElemRT_convGe_iff 0 1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hle : fourElemFn 1 ≤ fourElemFn 0 := (fourElemRT.resourceMonotone_iff_monotone _).mp hM h01
  change (1 : EReal) ≤ 0 at hle
  exact not_le_of_gt zero_lt_one hle

/-- Property (2) of `fourElemFn`: it witnesses nonconvertibility of BOTH `(r₁, s₂) = (0, 3)` and
`(s₁, r₂) = (2, 1)`. -/
theorem fourElemFn_witnesses_both_pairs :
    (fourElemRT.toRes 0, fourElemRT.toRes 3) ∈
      partialInterestingPairs (fun x : fourElemRT.Res ↦ fourElemFn x.val) univ ∧
    (fourElemRT.toRes 2, fourElemRT.toRes 1) ∈
      partialInterestingPairs (fun x : fourElemRT.Res ↦ fourElemFn x.val) univ := by
  refine ⟨⟨mem_univ _, mem_univ _, ?_, ?_⟩, ⟨mem_univ _, mem_univ _, ?_, ?_⟩⟩
  · change (0 : EReal) < 1; exact zero_lt_one
  · rw [UniversallyCombinableResourceTheory.res_le_iff, fourElemRT_convGe_iff]; decide
  · change (0 : EReal) < 1; exact zero_lt_one
  · rw [UniversallyCombinableResourceTheory.res_le_iff, fourElemRT_convGe_iff]; decide

/-- Property (3) of Eq. (138): NO single resource monotone `M` can
simultaneously witness nonconvertibility of both `(0, 3)` and `(2, 1)`. -/
theorem no_single_monotone_witnesses_both_pairs (M : Fin 4 → EReal)
    (hM : fourElemRT.ResourceMonotone M) :
    ¬ ((fourElemRT.toRes 0, fourElemRT.toRes 3) ∈
        partialInterestingPairs (fun x : fourElemRT.Res ↦ M x.val) univ ∧
      (fourElemRT.toRes 2, fourElemRT.toRes 1) ∈
        partialInterestingPairs (fun x : fourElemRT.Res ↦ M x.val) univ) := by
  rintro ⟨⟨_, _, h03, _⟩, ⟨_, _, h21, _⟩⟩
  have hMono := (fourElemRT.resourceMonotone_iff_monotone M).mp hM
  have h10 : M 1 ≤ M 0 := hMono ((fourElemRT_convGe_iff 0 1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have h32 : M 3 ≤ M 2 :=
    hMono ((fourElemRT_convGe_iff 2 3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))
  exact not_lt_of_ge (h10.trans (le_of_lt (h03.trans_le h32))) h21

/-- Property (4a) of `fourElemFn`: `fourElemRT.yield fourElemFn` is identically `1`. -/
theorem fourElemFn_yield_const (r : Fin 4) : fourElemRT.yield fourElemFn r = 1 := by
  rw [fourElemRT.yield_eq_sSup_comb]
  apply le_antisymm
  · refine sSup_le ?_
    rintro y ⟨s, _, rfl⟩
    fin_cases s <;> simp [fourElemFn]
  · fin_cases r
    · exact le_sSup ⟨1, (fourElemRT.convGe_def 0 1).mp
        ((fourElemRT_convGe_iff 0 1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)), rfl⟩
    · exact le_sSup ⟨1, (fourElemRT.convGe_def 1 1).mp
        ((fourElemRT_convGe_iff 1 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
    · exact le_sSup ⟨3, (fourElemRT.convGe_def 2 3).mp
        ((fourElemRT_convGe_iff 2 3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))), rfl⟩
    · exact le_sSup ⟨3, (fourElemRT.convGe_def 3 3).mp
        ((fourElemRT_convGe_iff 3 3).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), rfl⟩

/-- Property (4b) of `fourElemFn`: `fourElemRT.cost fourElemFn` is identically `0`. -/
theorem fourElemFn_cost_const (r : Fin 4) : fourElemRT.cost fourElemFn r = 0 := by
  rw [fourElemRT.cost_eq_sInf_comb]
  apply le_antisymm
  · fin_cases r
    · exact sInf_le ⟨0, (fourElemRT.convGe_def 0 0).mp
        ((fourElemRT_convGe_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)), rfl⟩
    · exact sInf_le ⟨0, (fourElemRT.convGe_def 0 1).mp
        ((fourElemRT_convGe_iff 0 1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)), rfl⟩
    · exact sInf_le ⟨2, (fourElemRT.convGe_def 2 2).mp
        ((fourElemRT_convGe_iff 2 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))), rfl⟩
    · exact sInf_le ⟨2, (fourElemRT.convGe_def 2 3).mp
        ((fourElemRT_convGe_iff 2 3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))), rfl⟩
  · refine le_sInf ?_
    rintro y ⟨s, _, rfl⟩
    fin_cases s <;> simp [fourElemFn]

end FourElementExample

end Papers.arxiv_1912_07085
