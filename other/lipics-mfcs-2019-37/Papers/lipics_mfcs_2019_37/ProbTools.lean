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

public import Papers.lipics_mfcs_2019_37.RestrictionDefs
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite probability and permutation-counting helpers for random restrictions

Constructs the finite product distribution `restrictionPMF` on `RestrictionSample n r s t`
(Definition 10, repaired with uniform non-constant size-`n` clauses on `A_D`), together with
real-valued event helpers (`toOuterMeasure_mono_toReal`, `toOuterMeasure_union_toReal_le`,
`toOuterMeasure_univ_toReal`), product-expectation, union-bound, and uniform-permutation counting
bounds used in Lemmas 11, 13, and 15.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Real-valued PMF event helpers -/

theorem toOuterMeasure_mono_toReal {α : Type*} (μ : PMF α) {A B : Set α} (h : A ⊆ B) :
    (μ.toOuterMeasure A).toReal ≤ (μ.toOuterMeasure B).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top μ B) (MeasureTheory.measure_mono h)

theorem toOuterMeasure_union_toReal_le {α : Type*} (μ : PMF α) (A B : Set α) :
    (μ.toOuterMeasure (A ∪ B)).toReal ≤
      (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal :=
  ENNReal.toReal_le_add (MeasureTheory.measure_union_le A B)
    (toOuterMeasure_ne_top μ A) (toOuterMeasure_ne_top μ B)

theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (μ : PMF α)
    (S : Finset ι) (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ S, E i)).toReal ≤ ∑ i ∈ S, (μ.toOuterMeasure (E i)).toReal := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hset : (⋃ i ∈ insert a s, E i) = E a ∪ (⋃ i ∈ s, E i) := by
      ext x; simp
    rw [hset]
    exact (toOuterMeasure_union_toReal_le μ _ _).trans (add_le_add le_rfl ih)

theorem toOuterMeasure_map_preimage {α β : Type*} (μ : PMF α) (f : α → β) (S : Set β) :
    ((μ.map f).toOuterMeasure S).toReal = (μ.toOuterMeasure (f ⁻¹' S)).toReal := by
  classical
  congr 1
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have h : ∀ b, S.indicator (μ.map f) b = ∑' a, if f a = b then (f ⁻¹' S).indicator μ a else 0 := by
    intro b
    by_cases hb : b ∈ S
    · simp only [Set.indicator_of_mem hb, PMF.map_apply]
      refine tsum_congr fun a => ?_
      by_cases hfa : b = f a
      · subst hfa; simp [hb]
      · simp [hfa, Ne.symm hfa]
    · simp only [Set.indicator_of_notMem hb]
      symm
      refine tsum_eq_zero_iff.2 fun a => ?_
      by_cases hfa : f a = b
      · subst hfa; simp [hb]
      · simp [hfa]
  simp_rw [h]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hb; simp [Ne.symm hb]

theorem toOuterMeasure_univ_toReal {α : Type*} (μ : PMF α) :
    (μ.toOuterMeasure Set.univ).toReal = 1 := by
  rw [PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe, ENNReal.toReal_one]

/-! ### Bernoulli and finite product PMFs -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

@[simp] theorem bernoulliPMF_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal hp0]

@[simp] theorem bernoulliPMF_false_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]

/-- Independent product of two finite PMFs. -/
noncomputable def prodPMF {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map fun b => (a, b)

@[simp] theorem prodPMF_apply {α β : Type*} (p : PMF α) (q : PMF β) (x : α × β) :
    prodPMF p q x = p x.1 * q x.2 := by
  classical
  rcases x with ⟨a, b⟩
  simp only [prodPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    simp [Prod.mk.injEq, ha'.symm]

theorem prodPMF_toReal_apply {α β : Type*} (p : PMF α) (q : PMF β) (x : α × β) :
    (prodPMF p q x).toReal = (p x.1).toReal * (q x.2).toReal := by
  rw [prodPMF_apply, ENNReal.toReal_mul]

theorem prodPMF_toOuterMeasure_prod {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (q : PMF β) (S : Set α) (T : Set β) :
    ((prodPMF p q).toOuterMeasure (S ×ˢ T)).toReal =
      (p.toOuterMeasure S).toReal * (q.toOuterMeasure T).toReal := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [prodPMF_toReal_apply]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ T <;> simp [ha, hb]

theorem sum_prodPMF_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) (f : α × β → ℝ) :
    ∑ x : α × β, (prodPMF p q x).toReal * f x =
      ∑ a : α, (p a).toReal * ∑ b : β, (q b).toReal * f (a, b) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [prodPMF_toReal_apply, mul_assoc]

/-- Product-expectation identity for `Cslib.Probability.PMF.pi`: the expectation of a product of
coordinate functions equals the product of their expectations. -/
theorem sum_pi_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (g : ∀ i, α i → ℝ) :
    ∑ x : ∀ i, α i, (pi p x).toReal * ∏ i, g i (x i) =
      ∏ i, ∑ a : α i, (p i a).toReal * g i a := by
  symm
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]

/-- Probability of an independent conjunction across a `Finset` of coordinates in `pi p`. -/
theorem pi_toOuterMeasure_forall {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (S : Finset ι) (E : ∀ i, Set (α i)) :
    ((pi p).toOuterMeasure {x | ∀ i ∈ S, x i ∈ E i}).toReal =
      ∏ i ∈ S, ((p i).toOuterMeasure (E i)).toReal := by
  classical
  let (i : ι) : Fintype (α i) := Fintype.ofFinite (α i)
  let g : ∀ i, α i → ℝ := fun i a => if i ∈ S then (if a ∈ E i then 1 else 0) else 1
  have h1 : ((pi p).toOuterMeasure {x | ∀ i ∈ S, x i ∈ E i}).toReal =
      ∑ x : ∀ i, α i, (pi p x).toReal * ∏ i, g i (x i) := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Set.mem_ofPred_eq]
    by_cases hx : ∀ i ∈ S, x i ∈ E i
    · have hprod : ∏ i, g i (x i) = 1 := Finset.prod_eq_one fun i _ => by
        dsimp only [g]
        by_cases hi : i ∈ S
        · simp [hi, hx i hi]
        · simp [hi]
      rw [ite_eq_left hx, hprod, mul_one]
    · have hnot' : ∃ i₀ ∈ S, x i₀ ∉ E i₀ := by
        push Not at hx; exact hx
      obtain ⟨i₀, hi₀, hnot⟩ := hnot'
      have hprod : ∏ i, g i (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        simp [g, hi₀, hnot])
      rw [ite_eq_right hx, hprod, mul_zero]
  rw [h1, sum_pi_mul_prod]
  have h2 : ∏ i : ι, ∑ a : α i, (p i a).toReal * g i a =
      ∏ i ∈ S, ∑ a : α i, (p i a).toReal * g i a := by
    symm
    refine Finset.prod_subset (Finset.subset_univ S) fun i _ hi => ?_
    have hg : ∀ a : α i, g i a = 1 := fun a => by simp [g, hi]
    simp_rw [hg, mul_one]
    have hsum := congrArg ENNReal.toReal (p i).tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      ENNReal.toReal_one] at hsum
    exact hsum
  rw [h2]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ E i <;> simp [g, hi, ha]

theorem pi_toOuterMeasure_eval {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (i : ι) (E : Set (α i)) :
    ((pi p).toOuterMeasure {x | x i ∈ E}).toReal = ((p i).toOuterMeasure E).toReal := by
  classical
  have h := pi_toOuterMeasure_forall p {i} (fun j => if h : j = i then h ▸ E else Set.univ)
  simp only [Finset.mem_singleton, forall_eq, ↓reduceDIte, Finset.prod_singleton] at h
  exact h

/-- `∏ i ∈ S, (a i + b) ≤ ∏ i ∈ S, a i + ((1 + b) ^ S.card - 1)` when `0 ≤ a i ≤ 1` and `0 ≤ b`. -/
theorem prod_add_le_prod_add_pow_sub_one {ι : Type*}
    (S : Finset ι) (a : ι → ℝ) (b : ℝ)
    (ha0 : ∀ i ∈ S, 0 ≤ a i) (ha1 : ∀ i ∈ S, a i ≤ 1) (hb : 0 ≤ b) :
    ∏ i ∈ S, (a i + b) ≤ (∏ i ∈ S, a i) + ((1 + b) ^ S.card - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self _ _)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self _ _)
    have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hprod_le : ∏ i ∈ s, a i ≤ 1 := by
      have h := Finset.prod_le_prod₀ (s := s) (f := a) (g := fun _ => (1 : ℝ))
        (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
      simpa using h
    have hpow_ge : 1 ≤ (1 + b) ^ s.card := one_le_pow₀ (by linarith)
    have hstep : (a x + b) * ∏ i ∈ s, (a i + b) ≤
        (a x + b) * ((∏ i ∈ s, a i) + ((1 + b) ^ s.card - 1)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have h1 : b * (∏ i ∈ s, a i) ≤ b := by nlinarith
    have h2 : (a x + b) * ((1 + b) ^ s.card - 1) ≤ (1 + b) * ((1 + b) ^ s.card - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hring : b + (1 + b) * ((1 + b) ^ s.card - 1) = (1 + b) ^ (s.card + 1) - 1 := by
      rw [pow_succ']; ring
    linarith

/-- `(1 + b) ^ m - 1 ≤ m * b * (1 + b) ^ (m - 1)` for `b ≥ 0` and `m ≥ 1`. -/
theorem one_add_pow_sub_one_le {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    (1 + b) ^ m - 1 ≤ (m : ℝ) * b * (1 + b) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (by omega)
    have hpow_mono : (1 + b) ^ k ≤ (1 + b) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
    have hexp : (1 + b) ^ (k + 1 + 1) - 1 =
        ((1 + b) ^ (k + 1) - 1) + b * (1 + b) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hexp]
    have h1 : ((k + 1 : ℕ) : ℝ) * b * (1 + b) ^ k ≤
        ((k + 1 : ℕ) : ℝ) * b * (1 + b) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hpow_mono (by positivity)
    push_cast at h1 hih ⊢
    linarith

/-! ### Uniform `NonConstSign n` marginal probability -/

theorem uniformOfFintype_toOuterMeasure_eq {α : Type*} [Fintype α] [Nonempty α]
    (S : Finset α) (E : Set α) (hSE : ∀ a, a ∈ E ↔ a ∈ S) :
    ((uniformOfFintype α).toOuterMeasure E).toReal = (S.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rw [toOuterMeasure_apply_toReal]
  have hsum : ∑ a : α, (if a ∈ E then (uniformOfFintype α a).toReal else 0) =
      ∑ a : α, if a ∈ S then ((Fintype.card α : ℝ))⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ S
    · simp [hSE a, ha, uniformOfFintype_apply]
    · simp [hSE a, ha]
  rw [hsum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem nonConstSign_prob_eval {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (b : Bool) :
    have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
    ((uniformOfFintype (NonConstSign n)).toOuterMeasure {f | f.1 k = b}).toReal = 1 / 2 := by
  dsimp only
  have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
  let S₁ := Finset.univ.filter fun f : NonConstSign n => f.1 k = b
  let S₂ := Finset.univ.filter fun f : NonConstSign n => f.1 k = !b
  have hcard_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun f _ => negNonConstSign f) ?_ ?_ ?_
    · intro f hf
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      simp [negNonConstSign_apply, hf]
    · intro f₁ _ f₂ _ h; exact negNonConstSign.injective h
    · intro g hg
      refine ⟨negNonConstSign g, ?_, negNonConstSign_negNonConstSign g⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simp [negNonConstSign_apply, hg]
  have hsum : S₁.card + S₂.card = Fintype.card (NonConstSign n) := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv : S₁ ∪ S₂ = Finset.univ := by
        ext f
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases hfk : f.1 k <;> cases b <;> simp
      rw [huniv, Finset.card_univ]
    · rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      rw [hf1] at hf2
      cases b <;> simp at hf2
  have hpos : (0 : ℝ) < (Fintype.card (NonConstSign n) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hprob : ((uniformOfFintype (NonConstSign n)).toOuterMeasure {f | f.1 k = b}).toReal =
      (S₁.card : ℝ) / (Fintype.card (NonConstSign n) : ℝ) :=
    uniformOfFintype_toOuterMeasure_eq S₁ _ fun f => by simp [S₁]
  rw [hprob, div_eq_iff hpos.ne']
  have h2 : (2 : ℝ) * (S₁.card : ℝ) = (Fintype.card (NonConstSign n) : ℝ) := by
    exact_mod_cast (show 2 * S₁.card = Fintype.card (NonConstSign n) by omega)
  linarith

/-! ### Uniform permutation counting bound -/

/-- For any finite type `α`, nodup list `l : List α`, and target sets `B x` of size `≤ M`, the
number of permutations `π : Equiv.Perm α` mapping every `x ∈ l` into `B x` is at most
`(card α - l.length)! * M ^ l.length`. -/
theorem card_perm_forall_mem_le {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (hl : l.Nodup) (B : α → Finset α) (M : ℕ)
    (hB : ∀ x ∈ l, (B x).card ≤ M) :
    (Finset.univ.filter fun π : Equiv.Perm α => ∀ x ∈ l, π x ∈ B x).card ≤
      (Fintype.card α - l.length).factorial * M ^ l.length := by
  induction hlen : l.length generalizing α l with
  | zero =>
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp [Fintype.card_perm]
  | succ k ih =>
    cases l with
    | nil => simp at hlen
    | cons x l' =>
      have hl'_eq : l'.length = k := by simpa using hlen
      rw [List.nodup_cons] at hl
      obtain ⟨hx_not, hl'⟩ := hl
      let S := Finset.univ.filter fun π : Equiv.Perm α => ∀ y ∈ x :: l', π y ∈ B y
      let fiber (v : α) := Finset.univ.filter fun π : Equiv.Perm α =>
        π x = v ∧ ∀ y ∈ l', π y ∈ B y
      have hsub : S ⊆ (B x).biUnion fiber := by
        intro π hπ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        exact Finset.mem_biUnion.2 ⟨π x, hπ x List.mem_cons_self, by
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun y hy => hπ y (List.mem_cons_of_mem x hy)⟩
      have hcard_fiber : ∀ v ∈ B x,
          (fiber v).card ≤ (Fintype.card α - (k + 1)).factorial * M ^ k := by
        intro v _
        let α' := {a : α // a ≠ x}
        let l'_sub : List α' :=
          l'.pmap (fun y hy => ⟨y, hy⟩) (fun y hy hEq => hx_not (hEq ▸ hy))
        have hl'_len : l'_sub.length = k := by rw [List.length_pmap, hl'_eq]
        have hl'_nodup : l'_sub.Nodup :=
          List.Nodup.pmap (fun _ _ _ _ h => congrArg Subtype.val h) hl'
        let sw := Equiv.swap x v
        let B' (y' : α') : Finset α' :=
          Finset.univ.filter fun z : α' => sw z.1 ∈ B y'.1
        have hB' : ∀ y' ∈ l'_sub, (B' y').card ≤ M := by
          intro y' hy'
          have hy_mem : y'.1 ∈ l' := by
            obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 hy'
            exact hy
          have hle : (B' y').card ≤ (B y'.1).card := by
            refine Finset.card_le_card_of_injOn (fun z : α' => sw z.1) ?_ ?_
            · intro z hz
              exact (Finset.mem_filter.1 hz).2
            · intro z₁ _ z₂ _ heq
              exact Subtype.ext (sw.injective heq)
          exact hle.trans (hB y'.1 (List.mem_cons_of_mem x hy_mem))
        have hcard_α' : Fintype.card α' = Fintype.card α - 1 := by
          simp [α']
        have hih := ih l'_sub hl'_nodup B' hB' hl'_len
        rw [hcard_α', Nat.sub_sub, add_comm 1 k] at hih
        refine le_trans (Finset.card_le_card_of_injOn
          (fun π : Equiv.Perm α =>
            if hπx : π x = v then
              (sw * π).subtypePerm (fun a => by
                simp only [Equiv.Perm.mul_apply, sw]
                constructor
                · intro hne heq
                  subst heq
                  rw [hπx, Equiv.swap_apply_right] at hne
                  exact hne rfl
                · intro hne heq
                  apply hne
                  have : π a = v := by
                    have h1 := congrArg sw heq
                    simpa [sw] using h1
                  exact π.injective (this.trans hπx.symm))
            else 1)
          ?_ ?_) hih
        · intro π hπ
          simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hπ.1,
            ↓reduceDIte]
          intro y' hy'
          obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 hy'
          simp only [B', Finset.mem_filter, Finset.mem_univ, true_and]
          change sw (sw (π y)) ∈ B y
          simpa [sw] using hπ.2 y hy
        · intro π₁ hπ₁ π₂ hπ₂ heq
          simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
            at hπ₁ hπ₂
          simp only [hπ₁.1, hπ₂.1, ↓reduceDIte] at heq
          ext a
          by_cases hax : a = x
          · subst hax; exact hπ₁.1.trans hπ₂.1.symm
          · have hsubeq : sw (π₁ a) = sw (π₂ a) :=
              congrArg (fun σ : Equiv.Perm α' => (σ ⟨a, hax⟩).1) heq
            exact sw.injective hsubeq
      calc S.card ≤ ((B x).biUnion fiber).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ B x, (fiber v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ B x, ((Fintype.card α - (k + 1)).factorial * M ^ k) :=
            Finset.sum_le_sum fun v hv => hcard_fiber v hv
        _ = (B x).card * ((Fintype.card α - (k + 1)).factorial * M ^ k) := by simp
        _ ≤ M * ((Fintype.card α - (k + 1)).factorial * M ^ k) :=
            Nat.mul_le_mul_right _ (hB x List.mem_cons_self)
        _ = (Fintype.card α - (k + 1)).factorial * M ^ (k + 1) := by
            rw [pow_succ']; ring

theorem factorial_ge_mul_pow (t k : ℕ) (hk : k ≤ t) :
    (t - k).factorial * (t - k) ^ k ≤ t.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ t := Nat.le_of_succ_le hk
    have h1 : (t - (k + 1)).factorial * (t - k) = (t - k).factorial := by
      have hstep : t - k = (t - (k + 1)) + 1 := by omega
      rw [hstep, Nat.factorial_succ]
      ring
    calc (t - (k + 1)).factorial * (t - (k + 1)) ^ (k + 1)
        = (t - (k + 1)).factorial * (t - (k + 1)) * (t - (k + 1)) ^ k := by rw [pow_succ']; ring
      _ ≤ (t - (k + 1)).factorial * (t - k) * (t - k) ^ k := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ (by omega)
          · exact Nat.pow_le_pow_left (by omega) k
      _ = (t - k).factorial * (t - k) ^ k := by rw [h1]
      _ ≤ t.factorial := ih hk'

/-- Probability bound for a uniform permutation mapping a nodup list `l` into sets `B x` of size
`≤ M`: bounded by `(M / (t - l.length)) ^ l.length`. -/
theorem uniformPerm_prob_forall_mem_le {t : ℕ} (l : List (Fin t)) (hl : l.Nodup)
    (B : Fin t → Finset (Fin t)) (M : ℕ) (hB : ∀ x ∈ l, (B x).card ≤ M)
    (hlt : l.length < t) :
    ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure
        {π | ∀ x ∈ l, π x ∈ B x}).toReal ≤
      ((M : ℝ) / ((t - l.length : ℕ) : ℝ)) ^ l.length := by
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin t) => ∀ x ∈ l, π x ∈ B x
  have hprob : ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure
      {π | ∀ x ∈ l, π x ∈ B x}).toReal = (S.card : ℝ) / ((t.factorial : ℕ) : ℝ) := by
    rw [uniformOfFintype_toOuterMeasure_eq S _ (fun π => by simp [S]), Fintype.card_perm,
      Fintype.card_fin]
  rw [hprob]
  have hS : (S.card : ℝ) ≤ (((t - l.length).factorial : ℕ) : ℝ) * (M : ℝ) ^ l.length := by
    have h1 := card_perm_forall_mem_le l hl B M hB
    rw [Fintype.card_fin] at h1
    have hnat : S.card ≤ (t - l.length).factorial * M ^ l.length :=
      (Finset.card_le_card fun π hπ => by simpa [S] using hπ).trans h1
    exact_mod_cast hnat
  have hfac : (((t - l.length).factorial : ℕ) : ℝ) * ((t - l.length : ℕ) : ℝ) ^ l.length ≤
      (t.factorial : ℝ) := by
    exact_mod_cast factorial_ge_mul_pow t l.length hlt.le
  have hden_pos : (0 : ℝ) < ((t - l.length : ℕ) : ℝ) ^ l.length := by
    have : (0 : ℝ) < ((t - l.length : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  have htfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  rw [div_pow, div_le_div_iff₀ htfac_pos hden_pos]
  calc (S.card : ℝ) * ((t - l.length : ℕ) : ℝ) ^ l.length
      ≤ (((t - l.length).factorial : ℕ) : ℝ) * (M : ℝ) ^ l.length *
          ((t - l.length : ℕ) : ℝ) ^ l.length :=
        mul_le_mul_of_nonneg_right hS hden_pos.le
    _ = (M : ℝ) ^ l.length *
          ((((t - l.length).factorial : ℕ) : ℝ) * ((t - l.length : ℕ) : ℝ) ^ l.length) := by ring
    _ ≤ (M : ℝ) ^ l.length * (t.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)

theorem uniformPerm_prob_apply_eq_le {t : ℕ} (ht : 1 ≤ t) (x y : Fin t) :
    ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure {π | π x = y}).toReal ≤
      1 / (t : ℝ) := by
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin t) => π x = y
  have hS : S.card ≤ (t - 1).factorial := by
    have h := card_perm_forall_mem_le [x] (List.nodup_singleton x) (fun _ => {y}) 1 (by simp)
    simpa [S, Fintype.card_fin] using h
  have hprob : ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure
      {π | π x = y}).toReal = (S.card : ℝ) / (t.factorial : ℝ) := by
    rw [uniformOfFintype_toOuterMeasure_eq S _ (fun π => by simp [S]), Fintype.card_perm,
      Fintype.card_fin]
  rw [hprob]
  have htfac : t.factorial = t * (t - 1).factorial := by
    cases t with
    | zero => omega
    | succ t' => simp [Nat.factorial_succ]
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
  have hfacpos : (0 : ℝ) < ((t - 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  rw [htfac, Nat.cast_mul, div_le_div_iff₀ (mul_pos htpos hfacpos) htpos]
  have hSr : (S.card : ℝ) ≤ ((t - 1).factorial : ℝ) := by exact_mod_cast hS
  nlinarith

theorem uniformPerm_prob_pair_eq_le {t : ℕ} (ht : 2 ≤ t) {x₁ x₂ : Fin t} (hx : x₁ ≠ x₂)
    (y₁ y₂ : Fin t) :
    ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure
        {π | π x₁ = y₁ ∧ π x₂ = y₂}).toReal ≤
      1 / ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin t) => π x₁ = y₁ ∧ π x₂ = y₂
  have hS : S.card ≤ (t - 2).factorial := by
    have hnodup : ([x₁, x₂] : List (Fin t)).Nodup := by simp [hx]
    have h := card_perm_forall_mem_le [x₁, x₂] hnodup
      (fun x => if x = x₁ then {y₁} else {y₂}) 1 (by
        intro x hx'; rcases List.mem_cons.1 hx' with rfl | hx'
        · simp
        · rw [List.mem_singleton] at hx'; subst hx'; simp [hx.symm])
    have hle : S.card ≤ (Finset.univ.filter fun π : Equiv.Perm (Fin t) =>
        ∀ x ∈ [x₁, x₂], π x ∈ (if x = x₁ then ({y₁} : Finset (Fin t)) else {y₂})).card := by
      refine Finset.card_le_card fun π hπ => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro x hx'
      rcases List.mem_cons.1 hx' with rfl | hx'
      · simp [hπ.1]
      · rw [List.mem_singleton] at hx'; subst hx'; simp [hx.symm, hπ.2]
    have h' : (Finset.univ.filter fun π : Equiv.Perm (Fin t) =>
        ∀ x ∈ [x₁, x₂], π x ∈ (if x = x₁ then ({y₁} : Finset (Fin t)) else {y₂})).card ≤
        (t - 2).factorial := by
      simpa [Fintype.card_fin] using h
    exact hle.trans h'
  have hprob : ((uniformOfFintype (Equiv.Perm (Fin t))).toOuterMeasure
      {π | π x₁ = y₁ ∧ π x₂ = y₂}).toReal = (S.card : ℝ) / (t.factorial : ℝ) := by
    rw [uniformOfFintype_toOuterMeasure_eq S _ (fun π => by simp [S]), Fintype.card_perm,
      Fintype.card_fin]
  rw [hprob]
  have htfac : t.factorial = t * (t - 1) * (t - 2).factorial := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp [Nat.factorial_succ, mul_assoc]
  have htpos : (0 : ℝ) < (t : ℝ) * ((t - 1 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))
  have hfacpos : (0 : ℝ) < ((t - 2).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  rw [htfac, Nat.cast_mul, Nat.cast_mul, div_le_div_iff₀ (mul_pos htpos hfacpos) htpos]
  have hSr : (S.card : ℝ) ≤ ((t - 2).factorial : ℝ) := by exact_mod_cast hS
  nlinarith

/-! ### The random restriction distribution `restrictionPMF` -/

/-- Component 1 PMF (`dSamp`): independent Bernoulli(`p`) + uniform `NonConstSign n`. -/
noncomputable def dSampPMF (n s t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) :
    PMF (Fin s × Fin t → Bool × NonConstSign n) :=
  have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
  pi fun _ => prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n))

/-- Component 2 PMF (`iSamp`): independent Bernoulli(`p`) + uniform `Fin r`. -/
noncomputable def iSampPMF (r t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 1 ≤ r) :
    PMF (Fin t → Bool × Fin r) :=
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  pi fun _ => prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin r))

/-- Component 3 PMF (`vSamp`): independent Bernoulli(`p`) + uniform `Fin n`. -/
noncomputable def vSampPMF (n s t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 1 ≤ n) :
    PMF (Fin (s - 1) × Fin t → Bool × Fin n) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  pi fun _ => prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin n))

/-- Component 4 PMF (`aRL`): independent Bernoulli(`p`) on each level `i` and index `j`. -/
noncomputable def aRLPMF (s t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin (s - 1) → Fin t → Bool) :=
  pi fun _ => pi fun _ => bernoulliPMF p hp0 hp1

/-- Component 5 PMF (`perm`): independent uniform permutations of `Fin t` per level `i`. -/
noncomputable def permPMF (s t : ℕ) : PMF (Fin (s - 1) → Equiv.Perm (Fin t)) :=
  pi fun _ => uniformOfFintype (Equiv.Perm (Fin t))

/-- Full independent product distribution on `RestrictionSample n r s t` (repaired Def. 10). -/
noncomputable def restrictionPMF (n r s t : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 2 ≤ n) (hr : 1 ≤ r) : PMF (RestrictionSample n r s t) :=
  (prodPMF
    (prodPMF
      (prodPMF (dSampPMF n s t p hp0 hp1 hn) (iSampPMF r t p hp0 hp1 hr))
      (vSampPMF n s t p hp0 hp1 (by omega)))
    (prodPMF (aRLPMF s t p hp0 hp1) (permPMF s t))).map
    fun x => ⟨x.1.1.1, x.1.1.2, x.1.2, x.2.1, x.2.2⟩

private lemma restrictionPMF_toOuterMeasure_split {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (EDI : Set ((Fin s × Fin t → Bool × NonConstSign n) × (Fin t → Bool × Fin r)))
    (EV : Set (Fin (s - 1) × Fin t → Bool × Fin n))
    (ERLP : Set ((Fin (s - 1) → Fin t → Bool) × (Fin (s - 1) → Equiv.Perm (Fin t)))) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | (ω.dSamp, ω.iSamp) ∈ EDI ∧ ω.vSamp ∈ EV ∧ (ω.aRL, ω.perm) ∈ ERLP}).toReal =
      ((prodPMF (dSampPMF n s t p hp0 hp1 hn) (iSampPMF r t p hp0 hp1 hr)).toOuterMeasure
        EDI).toReal *
      ((vSampPMF n s t p hp0 hp1 (by omega)).toOuterMeasure EV).toReal *
      ((prodPMF (aRLPMF s t p hp0 hp1) (permPMF s t)).toOuterMeasure ERLP).toReal := by
  unfold restrictionPMF
  rw [toOuterMeasure_map_preimage]
  have hpre : (fun x : (((Fin s × Fin t → Bool × NonConstSign n) ×
      (Fin t → Bool × Fin r)) × (Fin (s - 1) × Fin t → Bool × Fin n)) ×
      ((Fin (s - 1) → Fin t → Bool) × (Fin (s - 1) → Equiv.Perm (Fin t))) =>
      (⟨x.1.1.1, x.1.1.2, x.1.2, x.2.1, x.2.2⟩ : RestrictionSample n r s t)) ⁻¹'
      {ω | (ω.dSamp, ω.iSamp) ∈ EDI ∧ ω.vSamp ∈ EV ∧ (ω.aRL, ω.perm) ∈ ERLP} =
      ((EDI ×ˢ EV) ×ˢ ERLP) := by
    ext ⟨⟨⟨d, i⟩, v⟩, ⟨rl, pm⟩⟩
    simp [and_assoc]
  rw [hpre, prodPMF_toOuterMeasure_prod, prodPMF_toOuterMeasure_prod]

/-- 5-way product factorization for events splitting across the 5 independent components of
`RestrictionSample`. -/
theorem restrictionPMF_toOuterMeasure_prod {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (ED : Set (Fin s × Fin t → Bool × NonConstSign n))
    (EI : Set (Fin t → Bool × Fin r))
    (EV : Set (Fin (s - 1) × Fin t → Bool × Fin n))
    (ERL : Set (Fin (s - 1) → Fin t → Bool))
    (EP : Set (Fin (s - 1) → Equiv.Perm (Fin t))) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ω.dSamp ∈ ED ∧ ω.iSamp ∈ EI ∧ ω.vSamp ∈ EV ∧ ω.aRL ∈ ERL ∧ ω.perm ∈ EP}).toReal =
      ((dSampPMF n s t p hp0 hp1 hn).toOuterMeasure ED).toReal *
      ((iSampPMF r t p hp0 hp1 hr).toOuterMeasure EI).toReal *
      ((vSampPMF n s t p hp0 hp1 (by omega)).toOuterMeasure EV).toReal *
      ((aRLPMF s t p hp0 hp1).toOuterMeasure ERL).toReal *
      ((permPMF s t).toOuterMeasure EP).toReal := by
  have hset : {ω : RestrictionSample n r s t |
      ω.dSamp ∈ ED ∧ ω.iSamp ∈ EI ∧ ω.vSamp ∈ EV ∧ ω.aRL ∈ ERL ∧ ω.perm ∈ EP} =
      {ω | (ω.dSamp, ω.iSamp) ∈ ED ×ˢ EI ∧ ω.vSamp ∈ EV ∧ (ω.aRL, ω.perm) ∈ ERL ×ˢ EP} := by
    ext ω; simp [and_assoc]
  rw [hset, restrictionPMF_toOuterMeasure_split, prodPMF_toOuterMeasure_prod,
    prodPMF_toOuterMeasure_prod]
  ring

/-- Marginals onto `(dSamp, iSamp)` and onto `(aRL, perm)` (for coupled `A_I \ A_D` and
`h_i` events). -/
theorem restrictionPMF_toOuterMeasure_dI {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (E : Set ((Fin s × Fin t → Bool × NonConstSign n) × (Fin t → Bool × Fin r))) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | (ω.dSamp, ω.iSamp) ∈ E}).toReal =
      ((prodPMF (dSampPMF n s t p hp0 hp1 hn) (iSampPMF r t p hp0 hp1 hr)).toOuterMeasure
        E).toReal := by
  have hset : {ω : RestrictionSample n r s t | (ω.dSamp, ω.iSamp) ∈ E} =
      {ω | (ω.dSamp, ω.iSamp) ∈ E ∧ ω.vSamp ∈ Set.univ ∧ (ω.aRL, ω.perm) ∈ Set.univ} := by
    ext ω; simp
  rw [hset, restrictionPMF_toOuterMeasure_split, toOuterMeasure_univ_toReal,
    toOuterMeasure_univ_toReal, mul_one, mul_one]

theorem restrictionPMF_toOuterMeasure_rlPerm {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (E : Set ((Fin (s - 1) → Fin t → Bool) × (Fin (s - 1) → Equiv.Perm (Fin t)))) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | (ω.aRL, ω.perm) ∈ E}).toReal =
      ((prodPMF (aRLPMF s t p hp0 hp1) (permPMF s t)).toOuterMeasure E).toReal := by
  have hset : {ω : RestrictionSample n r s t | (ω.aRL, ω.perm) ∈ E} =
      {ω | (ω.dSamp, ω.iSamp) ∈ Set.univ ∧ ω.vSamp ∈ Set.univ ∧ (ω.aRL, ω.perm) ∈ E} := by
    ext ω; simp
  rw [hset, restrictionPMF_toOuterMeasure_split, toOuterMeasure_univ_toReal,
    toOuterMeasure_univ_toReal, mul_one, one_mul]

/-- Averaging bound for coupled `(dSamp, iSamp)` events on level 0:
if for each `j ∈ S`, the event `BadI j` on `iSamp j` has probability `≤ q j`, then
`Pr[∀ j ∈ S, dSamp (0, j).1 = true ∨ iSamp j ∈ BadI j] ≤ ∏ j ∈ S, (p + (1 - p) * q j)`. -/
theorem dI_coupled_avoid_le {n r s t : ℕ} {p : ℝ}
    (hs : 0 < s) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (S : Finset (Fin t)) (BadI : Fin t → Set (Bool × Fin r))
    (q : Fin t → ℝ)
    (hq : ∀ j ∈ S,
      have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin r))).toOuterMeasure
        (BadI j)).toReal ≤ q j) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ∀ j ∈ S, ω.aD ⟨0, hs⟩ j = true ∨ ω.iSamp j ∈ BadI j}).toReal ≤
      ∏ j ∈ S, (p + (1 - p) * q j) := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
  let E : Set ((Fin s × Fin t → Bool × NonConstSign n) × (Fin t → Bool × Fin r)) :=
    {x | ∀ j ∈ S, (x.1 (⟨0, hs⟩, j)).1 = true ∨ x.2 j ∈ BadI j}
  have heqE : {ω : RestrictionSample n r s t |
      ∀ j ∈ S, ω.aD ⟨0, hs⟩ j = true ∨ ω.iSamp j ∈ BadI j} =
      {ω | (ω.dSamp, ω.iSamp) ∈ E} := rfl
  rw [heqE, restrictionPMF_toOuterMeasure_dI, toOuterMeasure_toReal_eq_sum_ite, sum_prodPMF_mul]
  have hinner : ∀ d : Fin s × Fin t → Bool × NonConstSign n,
      ∑ iS : Fin t → Bool × Fin r,
        (iSampPMF r t p hp0 hp1 hr iS).toReal * (if (d, iS) ∈ E then (1 : ℝ) else 0) ≤
      ∏ u : Fin s × Fin t,
        (if u.1 = ⟨0, hs⟩ ∧ u.2 ∈ S then
          (if (d u).1 = true then (1 : ℝ) else q u.2) else 1) := by
    intro d
    let S' := S.filter fun j => (d (⟨0, hs⟩, j)).1 = false
    have hset : ∀ iS : Fin t → Bool × Fin r,
        ((d, iS) ∈ E) ↔ (∀ j ∈ S', iS j ∈ BadI j) := by
      intro iS
      simp only [E, S', Set.mem_ofPred_eq, Finset.mem_filter]
      constructor
      · intro h j ⟨hjS, hfalse⟩
        rcases h j hjS with ht | hb
        · rw [hfalse] at ht; exact Bool.noConfusion ht
        · exact hb
      · intro h j hjS
        cases hd : (d (⟨0, hs⟩, j)).1 with
        | true => exact Or.inl rfl
        | false => exact Or.inr (h j ⟨hjS, hd⟩)
    have hrew : ∑ iS : Fin t → Bool × Fin r,
        (iSampPMF r t p hp0 hp1 hr iS).toReal * (if (d, iS) ∈ E then (1 : ℝ) else 0) =
        ((iSampPMF r t p hp0 hp1 hr).toOuterMeasure {iS | ∀ j ∈ S', iS j ∈ BadI j}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun iS _ => ?_
      simp [hset iS]
    rw [hrew, iSampPMF, pi_toOuterMeasure_forall]
    have hprod_S' : ∏ j ∈ S',
        ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin r))).toOuterMeasure
          (BadI j)).toReal ≤ ∏ j ∈ S', q j :=
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
        (fun j hj => hq j (Finset.mem_filter.1 hj).1)
    refine hprod_S'.trans_eq ?_
    have hsub : (S.image fun j => (⟨0, hs⟩, j)) ⊆ (Finset.univ : Finset (Fin s × Fin t)) :=
      Finset.subset_univ _
    symm
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      rw [← Finset.prod_subset (Finset.filter_subset (fun j => (d (⟨0, hs⟩, j)).1 = false) S)]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have ⟨hjS, hfalse⟩ := Finset.mem_filter.1 hj
        simp [hjS, hfalse]
      · intro j hjS hjnot
        simp only [Finset.mem_filter, hjS, true_and] at hjnot
        have htrue : (d (⟨0, hs⟩, j)).1 = true := by
          cases h : (d (⟨0, hs⟩, j)).1 <;> simp_all
        simp [hjS, htrue]
    · intro u _ hunot
      have : ¬ (u.1 = ⟨0, hs⟩ ∧ u.2 ∈ S) := by
        rintro ⟨h1, h2⟩
        apply hunot
        exact Finset.mem_image.2 ⟨u.2, h2, Prod.ext h1.symm rfl⟩
      simp [this]
  calc ∑ d, (dSampPMF n s t p hp0 hp1 hn d).toReal *
        ∑ iS, (iSampPMF r t p hp0 hp1 hr iS).toReal * (if (d, iS) ∈ E then (1 : ℝ) else 0)
      ≤ ∑ d, (dSampPMF n s t p hp0 hp1 hn d).toReal *
        ∏ u : Fin s × Fin t,
          (if u.1 = ⟨0, hs⟩ ∧ u.2 ∈ S then
            (if (d u).1 = true then (1 : ℝ) else q u.2) else 1) :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hinner d) ENNReal.toReal_nonneg
    _ = ∏ u : Fin s × Fin t,
        ∑ x : Bool × NonConstSign n,
          ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n))) x).toReal *
            (if u.1 = ⟨0, hs⟩ ∧ u.2 ∈ S then (if x.1 = true then (1 : ℝ) else q u.2) else 1) := by
        simpa [dSampPMF] using sum_pi_mul_prod
          (fun _ : Fin s × Fin t =>
            prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n)))
          (fun u x => if u.1 = ⟨0, hs⟩ ∧ u.2 ∈ S then
            (if x.1 = true then (1 : ℝ) else q u.2) else 1)
    _ = ∏ j ∈ S, (p + (1 - p) * q j) := by
        have hsub : (S.image fun j => (⟨0, hs⟩, j)) ⊆ (Finset.univ : Finset (Fin s × Fin t)) :=
          Finset.subset_univ _
        rw [← Finset.prod_subset hsub]
        · rw [Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [hj, and_self, ↓reduceIte]
          rw [sum_prodPMF_mul, Fintype.sum_bool]
          simp only [bernoulliPMF_true_toReal, bernoulliPMF_false_toReal, ↓reduceIte,
            Bool.false_eq_true, mul_one]
          have hsumU : ∑ c : NonConstSign n,
              (uniformOfFintype (NonConstSign n) c).toReal = 1 := by
            have h := congrArg ENNReal.toReal (uniformOfFintype (NonConstSign n)).tsum_coe
            rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
              ENNReal.toReal_one] at h
          rw [hsumU, mul_one, ← Finset.sum_mul, hsumU, one_mul]
        · intro u _ hunot
          have hnot : ¬ (u.1 = ⟨0, hs⟩ ∧ u.2 ∈ S) := by
            rintro ⟨h1, h2⟩
            exact hunot (Finset.mem_image.2 ⟨u.2, h2, Prod.ext h1.symm rfl⟩)
          simp only [hnot, ↓reduceIte, mul_one]
          have h := congrArg ENNReal.toReal
            (prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n))).tsum_coe
          rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
            ENNReal.toReal_one] at h

/-! ### Marginals, level-wise independence, and single/pair coin probabilities -/

theorem restrictionPMF_toOuterMeasure_d {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (ED : Set (Fin s × Fin t → Bool × NonConstSign n)) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure {ω | ω.dSamp ∈ ED}).toReal =
      ((dSampPMF n s t p hp0 hp1 hn).toOuterMeasure ED).toReal := by
  have h := restrictionPMF_toOuterMeasure_prod (n := n) (r := r) (s := s) (t := t)
    hp0 hp1 hn hr ED Set.univ Set.univ Set.univ Set.univ
  simp only [Set.mem_univ, and_true, toOuterMeasure_univ_toReal, mul_one] at h
  exact h

theorem restrictionPMF_toOuterMeasure_i {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (EI : Set (Fin t → Bool × Fin r)) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure {ω | ω.iSamp ∈ EI}).toReal =
      ((iSampPMF r t p hp0 hp1 hr).toOuterMeasure EI).toReal := by
  have h := restrictionPMF_toOuterMeasure_prod (n := n) (r := r) (s := s) (t := t)
    hp0 hp1 hn hr Set.univ EI Set.univ Set.univ Set.univ
  simp only [Set.mem_univ, true_and, and_true, toOuterMeasure_univ_toReal, one_mul, mul_one] at h
  exact h

theorem restrictionPMF_toOuterMeasure_v {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (EV : Set (Fin (s - 1) × Fin t → Bool × Fin n)) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure {ω | ω.vSamp ∈ EV}).toReal =
      ((vSampPMF n s t p hp0 hp1 (by omega)).toOuterMeasure EV).toReal := by
  have h := restrictionPMF_toOuterMeasure_prod (n := n) (r := r) (s := s) (t := t)
    hp0 hp1 hn hr Set.univ Set.univ EV Set.univ Set.univ
  simp only [Set.mem_univ, true_and, and_true, toOuterMeasure_univ_toReal, one_mul, mul_one] at h
  exact h

theorem restrictionPMF_toOuterMeasure_aRL {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (ERL : Set (Fin (s - 1) → Fin t → Bool)) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure {ω | ω.aRL ∈ ERL}).toReal =
      ((aRLPMF s t p hp0 hp1).toOuterMeasure ERL).toReal := by
  have h := restrictionPMF_toOuterMeasure_prod (n := n) (r := r) (s := s) (t := t)
    hp0 hp1 hn hr Set.univ Set.univ Set.univ ERL Set.univ
  simp only [Set.mem_univ, true_and, and_true, toOuterMeasure_univ_toReal, one_mul, mul_one] at h
  exact h

theorem aRLPMF_eval {s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin (s - 1)) (E : Set (Fin t → Bool)) :
    ((aRLPMF s t p hp0 hp1).toOuterMeasure {rl | rl i ∈ E}).toReal =
      ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1).toOuterMeasure E).toReal := by
  rw [aRLPMF, pi_toOuterMeasure_eval]

/-- Level-wise independence of `(aRL i, perm i)` under `prodPMF (aRLPMF s t p) (permPMF s t)`. -/
theorem rlPerm_indep_levels {s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin (s - 1))) (E : Fin (s - 1) → Set ((Fin t → Bool) × Equiv.Perm (Fin t))) :
    ((prodPMF (aRLPMF s t p hp0 hp1) (permPMF s t)).toOuterMeasure
        {x | ∀ i ∈ S, (x.1 i, x.2 i) ∈ E i}).toReal =
      ∏ i ∈ S,
        ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
            (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure (E i)).toReal := by
  classical
  let g (i : Fin (s - 1)) (rli : Fin t → Bool) (π : Equiv.Perm (Fin t)) : ℝ :=
    if i ∈ S then (if (rli, π) ∈ E i then 1 else 0) else 1
  rw [toOuterMeasure_toReal_eq_sum_ite, sum_prodPMF_mul]
  have hinner : ∀ rl : Fin (s - 1) → Fin t → Bool,
      ∑ pm : Fin (s - 1) → Equiv.Perm (Fin t),
        (permPMF s t pm).toReal * (if (rl, pm) ∈ {x : (Fin (s - 1) → Fin t → Bool) ×
          (Fin (s - 1) → Equiv.Perm (Fin t)) | ∀ i ∈ S, (x.1 i, x.2 i) ∈ E i}
          then (1 : ℝ) else 0) =
      ∏ i : Fin (s - 1),
        ∑ π : Equiv.Perm (Fin t),
          (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal * g i (rl i) π := by
    intro rl
    rw [permPMF, ← sum_pi_mul_prod]
    refine Finset.sum_congr rfl fun pm _ => ?_
    congr 1
    simp only [Set.mem_ofPred_eq]
    by_cases h : ∀ i ∈ S, (rl i, pm i) ∈ E i
    · rw [ite_eq_left h]
      symm
      exact Finset.prod_eq_one fun i _ => by
        dsimp only [g]
        by_cases hi : i ∈ S
        · simp [hi, h i hi]
        · simp [hi]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i₀, hi₀, hnot⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀, hnot])
  simp_rw [hinner]
  rw [aRLPMF, sum_pi_mul_prod
    (p := fun _ : Fin (s - 1) => pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
    (g := fun i rli => ∑ π : Equiv.Perm (Fin t),
      (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal * g i rli π)]
  have hsub : S ⊆ (Finset.univ : Finset (Fin (s - 1))) := Finset.subset_univ S
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [toOuterMeasure_toReal_eq_sum_ite, sum_prodPMF_mul]
    refine Finset.sum_congr rfl fun rli _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [g, hi]
  · intro i _ hi
    have hsumP : ∑ π : Equiv.Perm (Fin t),
        (uniformOfFintype (Equiv.Perm (Fin t)) π).toReal = 1 := by
      have h := congrArg ENNReal.toReal (uniformOfFintype (Equiv.Perm (Fin t))).tsum_coe
      rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h
    have hsumR : ∑ rli : Fin t → Bool,
        ((pi fun _ : Fin t => bernoulliPMF p hp0 hp1) rli).toReal = 1 := by
      have h := congrArg ENNReal.toReal (pi fun _ : Fin t => bernoulliPMF p hp0 hp1).tsum_coe
      rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h
    simp only [g, hi, ↓reduceIte, mul_one, hsumP]
    exact hsumR

theorem restrictionPMF_toOuterMeasure_dIV_rlPerm {n r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (ED : Set (Fin s × Fin t → Bool × NonConstSign n))
    (EI : Set (Fin t → Bool × Fin r))
    (EV : Set (Fin (s - 1) × Fin t → Bool × Fin n))
    (S : Finset (Fin (s - 1)))
    (ERLP : Fin (s - 1) → Set ((Fin t → Bool) × Equiv.Perm (Fin t))) :
    ((restrictionPMF n r s t p hp0 hp1 hn hr).toOuterMeasure
        {ω | ω.dSamp ∈ ED ∧ ω.iSamp ∈ EI ∧ ω.vSamp ∈ EV ∧
          ∀ i ∈ S, (ω.aRL i, ω.perm i) ∈ ERLP i}).toReal =
      ((dSampPMF n s t p hp0 hp1 hn).toOuterMeasure ED).toReal *
      ((iSampPMF r t p hp0 hp1 hr).toOuterMeasure EI).toReal *
      ((vSampPMF n s t p hp0 hp1 (by omega)).toOuterMeasure EV).toReal *
      ∏ i ∈ S,
        ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
            (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure (ERLP i)).toReal := by
  unfold restrictionPMF
  rw [toOuterMeasure_map_preimage]
  let E_rlp : Set ((Fin (s - 1) → Fin t → Bool) × (Fin (s - 1) → Equiv.Perm (Fin t))) :=
    {x | ∀ i ∈ S, (x.1 i, x.2 i) ∈ ERLP i}
  have hpre : (fun x : (((Fin s × Fin t → Bool × NonConstSign n) ×
      (Fin t → Bool × Fin r)) × (Fin (s - 1) × Fin t → Bool × Fin n)) ×
      ((Fin (s - 1) → Fin t → Bool) × (Fin (s - 1) → Equiv.Perm (Fin t))) =>
      (⟨x.1.1.1, x.1.1.2, x.1.2, x.2.1, x.2.2⟩ : RestrictionSample n r s t)) ⁻¹'
      {ω | ω.dSamp ∈ ED ∧ ω.iSamp ∈ EI ∧ ω.vSamp ∈ EV ∧
        ∀ i ∈ S, (ω.aRL i, ω.perm i) ∈ ERLP i} =
      (((ED ×ˢ EI) ×ˢ EV) ×ˢ E_rlp) := by
    ext ⟨⟨⟨d, i⟩, v⟩, ⟨rl, pm⟩⟩
    simp [E_rlp, and_assoc]
  rw [hpre, prodPMF_toOuterMeasure_prod, prodPMF_toOuterMeasure_prod,
    prodPMF_toOuterMeasure_prod, rlPerm_indep_levels hp0 hp1 S ERLP]

theorem prob_single_aRL_true {t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin t) :
    ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure
      {x | x.1 j = true}).toReal = p := by
  have hprod : {x : (Fin t → Bool) × Equiv.Perm (Fin t) | x.1 j = true} =
      {f : Fin t → Bool | f j ∈ ({true} : Set Bool)} ×ˢ Set.univ := by ext ⟨f, π⟩; simp
  rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one,
    pi_toOuterMeasure_eval, toOuterMeasure_apply_toReal, Fintype.sum_bool]
  simp [bernoulliPMF_true_toReal hp0 hp1]

theorem prob_single_aRL_pair_true {t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {j₁ j₂ : Fin t} (hne : j₁ ≠ j₂) :
    ((prodPMF (pi fun _ : Fin t => bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Equiv.Perm (Fin t)))).toOuterMeasure
      {x | x.1 j₁ = true ∧ x.1 j₂ = true}).toReal = p ^ 2 := by
  have hprod : {x : (Fin t → Bool) × Equiv.Perm (Fin t) | x.1 j₁ = true ∧ x.1 j₂ = true} =
      {f : Fin t → Bool | ∀ j ∈ ({j₁, j₂} : Finset (Fin t)), f j ∈ ({true} : Set Bool)} ×ˢ
        Set.univ := by
    ext ⟨f, π⟩; simp
  rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one,
    pi_toOuterMeasure_forall, Finset.prod_pair hne]
  have h1 : ((bernoulliPMF p hp0 hp1).toOuterMeasure ({true} : Set Bool)).toReal = p := by
    rw [toOuterMeasure_apply_toReal, Fintype.sum_bool]
    simp [bernoulliPMF_true_toReal hp0 hp1]
  rw [h1, sq]

theorem prob_dSamp_true {n s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n)
    (u : Fin s × Fin t) :
    ((dSampPMF n s t p hp0 hp1 hn).toOuterMeasure {d | (d u).1 = true}).toReal = p := by
  have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
  have hset : {d : Fin s × Fin t → Bool × NonConstSign n | (d u).1 = true} =
      {d | d u ∈ {x : Bool × NonConstSign n | x.1 = true}} := rfl
  rw [hset, dSampPMF, pi_toOuterMeasure_eval]
  have hprod : {x : Bool × NonConstSign n | x.1 = true} = ({true} : Set Bool) ×ˢ Set.univ := by
    ext ⟨b, c⟩; simp
  rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one,
    toOuterMeasure_apply_toReal, Fintype.sum_bool]
  simp [bernoulliPMF_true_toReal hp0 hp1]

theorem prob_dSamp_pair_true {n s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n)
    {u₁ u₂ : Fin s × Fin t} (hne : u₁ ≠ u₂) :
    ((dSampPMF n s t p hp0 hp1 hn).toOuterMeasure
        {d | (d u₁).1 = true ∧ (d u₂).1 = true}).toReal = p ^ 2 := by
  have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
  have hset : {d : Fin s × Fin t → Bool × NonConstSign n | (d u₁).1 = true ∧ (d u₂).1 = true} =
      {d | ∀ u ∈ ({u₁, u₂} : Finset (Fin s × Fin t)), d u ∈ {x | x.1 = true}} := by
    ext d; simp
  rw [hset, dSampPMF, pi_toOuterMeasure_forall, Finset.prod_pair hne]
  have h1 : ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n))).toOuterMeasure
      {x | x.1 = true}).toReal = p := by
    have hprod : {x : Bool × NonConstSign n | x.1 = true} = ({true} : Set Bool) ×ˢ Set.univ := by
      ext ⟨b, c⟩; simp
    rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one,
      toOuterMeasure_apply_toReal, Fintype.sum_bool]
    simp [bernoulliPMF_true_toReal hp0 hp1]
  rw [h1, sq]

theorem prob_iSamp_true {r t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 1 ≤ r)
    (j : Fin t) :
    ((iSampPMF r t p hp0 hp1 hr).toOuterMeasure {iS | (iS j).1 = true}).toReal = p := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hset : {iS : Fin t → Bool × Fin r | (iS j).1 = true} =
      {iS | iS j ∈ {x : Bool × Fin r | x.1 = true}} := rfl
  rw [hset, iSampPMF, pi_toOuterMeasure_eval]
  have hprod : {x : Bool × Fin r | x.1 = true} = ({true} : Set Bool) ×ˢ Set.univ := by
    ext ⟨b, m⟩; simp
  rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one,
    toOuterMeasure_apply_toReal, Fintype.sum_bool]
  simp [bernoulliPMF_true_toReal hp0 hp1]

theorem prob_iSamp_pair_true {r t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 1 ≤ r)
    {j₁ j₂ : Fin t} (hne : j₁ ≠ j₂) :
    ((iSampPMF r t p hp0 hp1 hr).toOuterMeasure
        {iS | (iS j₁).1 = true ∧ (iS j₂).1 = true}).toReal = p ^ 2 := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hset : {iS : Fin t → Bool × Fin r | (iS j₁).1 = true ∧ (iS j₂).1 = true} =
      {iS | ∀ j ∈ ({j₁, j₂} : Finset (Fin t)), iS j ∈ {x | x.1 = true}} := by
    ext iS; simp
  rw [hset, iSampPMF, pi_toOuterMeasure_forall, Finset.prod_pair hne]
  have h1 : ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin r))).toOuterMeasure
      {x | x.1 = true}).toReal = p := by
    have hprod : {x : Bool × Fin r | x.1 = true} = ({true} : Set Bool) ×ˢ Set.univ := by
      ext ⟨b, m⟩; simp
    rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one,
      toOuterMeasure_apply_toReal, Fintype.sum_bool]
    simp [bernoulliPMF_true_toReal hp0 hp1]
  rw [h1, sq]

theorem prob_vSamp_true {n s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 1 ≤ n)
    (u : Fin (s - 1) × Fin t) :
    ((vSampPMF n s t p hp0 hp1 hn).toOuterMeasure {v | (v u).1 = true}).toReal = p := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hset : {v : Fin (s - 1) × Fin t → Bool × Fin n | (v u).1 = true} =
      {v | v u ∈ {x : Bool × Fin n | x.1 = true}} := rfl
  rw [hset, vSampPMF, pi_toOuterMeasure_eval]
  have hprod : {x : Bool × Fin n | x.1 = true} = ({true} : Set Bool) ×ˢ Set.univ := by
    ext ⟨b, k⟩; simp
  rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one,
    toOuterMeasure_apply_toReal, Fintype.sum_bool]
  simp [bernoulliPMF_true_toReal hp0 hp1]

theorem prob_vSamp_pair_true {n s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 1 ≤ n)
    {u₁ u₂ : Fin (s - 1) × Fin t} (hne : u₁ ≠ u₂) :
    ((vSampPMF n s t p hp0 hp1 hn).toOuterMeasure
        {v | (v u₁).1 = true ∧ (v u₂).1 = true}).toReal = p ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hset : {v : Fin (s - 1) × Fin t → Bool × Fin n | (v u₁).1 = true ∧ (v u₂).1 = true} =
      {v | ∀ u ∈ ({u₁, u₂} : Finset (Fin (s - 1) × Fin t)), v u ∈ {x | x.1 = true}} := by
    ext v; simp
  rw [hset, vSampPMF, pi_toOuterMeasure_forall, Finset.prod_pair hne]
  have h1 : ((prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin n))).toOuterMeasure
      {x | x.1 = true}).toReal = p := by
    have hprod : {x : Bool × Fin n | x.1 = true} = ({true} : Set Bool) ×ˢ Set.univ := by
      ext ⟨b, k⟩; simp
    rw [hprod, prodPMF_toOuterMeasure_prod, toOuterMeasure_univ_toReal, mul_one,
      toOuterMeasure_apply_toReal, Fintype.sum_bool]
    simp [bernoulliPMF_true_toReal hp0 hp1]
  rw [h1, sq]

theorem dSampPMF_forall {n s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n)
    (S : Finset (Fin s × Fin t)) (E : Fin s × Fin t → Set (Bool × NonConstSign n)) :
    ((dSampPMF n s t p hp0 hp1 hn).toOuterMeasure {d | ∀ u ∈ S, d u ∈ E u}).toReal =
      have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
      ∏ u ∈ S, ((prodPMF (bernoulliPMF p hp0 hp1)
        (uniformOfFintype (NonConstSign n))).toOuterMeasure (E u)).toReal := by
  dsimp only
  rw [dSampPMF, pi_toOuterMeasure_forall]

theorem vSampPMF_forall {n s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 1 ≤ n)
    (S : Finset (Fin (s - 1) × Fin t)) (E : Fin (s - 1) × Fin t → Set (Bool × Fin n)) :
    ((vSampPMF n s t p hp0 hp1 hn).toOuterMeasure {v | ∀ u ∈ S, v u ∈ E u}).toReal =
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      ∏ u ∈ S, ((prodPMF (bernoulliPMF p hp0 hp1)
        (uniformOfFintype (Fin n))).toOuterMeasure (E u)).toReal := by
  dsimp only
  rw [vSampPMF, pi_toOuterMeasure_forall]

theorem iSampPMF_eq_pi {r t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 1 ≤ r) :
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    iSampPMF r t p hp0 hp1 hr =
      pi fun _ : Fin t => prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin r)) := by
  simp [iSampPMF]

theorem dSampPMF_eq_pi {n s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 ≤ n) :
    have : Nonempty (NonConstSign n) := nonempty_nonConstSign hn
    dSampPMF n s t p hp0 hp1 hn =
      pi fun _ : Fin s × Fin t =>
        prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (NonConstSign n)) := by
  simp [dSampPMF]

theorem vSampPMF_eq_pi {n s t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 1 ≤ n) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    vSampPMF n s t p hp0 hp1 hn =
      pi fun _ : Fin (s - 1) × Fin t =>
        prodPMF (bernoulliPMF p hp0 hp1) (uniformOfFintype (Fin n)) := by
  simp [vSampPMF]

end Papers.lipics_mfcs_2019_37
