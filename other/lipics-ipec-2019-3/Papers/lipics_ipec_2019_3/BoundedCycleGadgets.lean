module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.Defs
public import Papers.lipics_ipec_2019_3.KPermanentHelpers
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Section 8.2 (Part 1): Bounded-Cycle `k`-Permanent & Coupler-Block Decomposition

Formalizes Definition 8.2 of Bläser (IPEC 2019):
- `cycleLen σ x`: length of the cycle of `σ` containing `x` (`1` for fixed points).
- `HasBoundedCycles c k σ`: `σ` has one cycle of length `k` and all other cycles of length `≤ c`.
- `boundedCyclePermSet c n k`, `boundedCyclePermPoly K c n k`, `boundedCyclePermFamily K c`:
  the parameterized family `(per_{≤ c, n, k})`.

Also proves the general **coupler-block decomposition theorem** (`sum_boundedCycles_couplerBlocks`):
for any weighted directed graph containing `M` pairwise-disjoint 2-vertex coupler blocks
`{u_i, v_i}` (with weights `A[u,u]=A[u,v]=1, A[v,u]=A[v,v]=-1` and symmetric unit connections to
endpoints `p_i, q_i`), a sign-reversing conjugation involution `Equiv.swap (B i).u (B i).v` cancels
all cross-boundary permutations, reducing the bounded-cycle permanent (`4 ≤ c < K'`) to a sum over
open/closed block states `b : Fin M → Bool` weighted by `∏ i, (if b i then 4 else -2)` times the
bounded-cycle permanent on the remaining external vertices.
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### Definition 8.2: Bounded-cycle `k`-permanent -/

section BoundedCycleDefs

/-- Length of the cycle of `σ` containing `x` (equal to `1` for fixed points). -/
@[expose] noncomputable def cycleLen {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (x : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun y => σ.SameCycle x y).card

theorem cycleLen_eq_card {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α)
    [DecidablePred (σ.SameCycle x)] :
    cycleLen σ x = (Finset.univ.filter fun y => σ.SameCycle x y).card := by
  classical
  unfold cycleLen
  congr 1
  ext y
  simp

/-- Predicate that a permutation `σ` has one cycle of length `k` and all other cycles of length at
most `c` (Definition 8.2). -/
@[expose] def HasBoundedCycles {α : Type*} [Fintype α]
    (c k : ℕ) (σ : Equiv.Perm α) : Prop :=
  ∃ x : α, cycleLen σ x = k ∧ ∀ y : α, ¬σ.SameCycle x y → cycleLen σ y ≤ c

/-- The finset of permutations of `α` having one cycle of length `k` and all other cycles of length
at most `c`. -/
@[expose] noncomputable def boundedCycleFinset (α : Type*) [Fintype α] [DecidableEq α]
    (c k : ℕ) : Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ.filter (HasBoundedCycles c k)

@[simp]
theorem mem_boundedCycleFinset_iff {α : Type*} [Fintype α] [DecidableEq α]
    {c k : ℕ} (σ : Equiv.Perm α) :
    σ ∈ boundedCycleFinset α c k ↔ HasBoundedCycles c k σ := by
  classical
  simp [boundedCycleFinset]

theorem boundedCycleFinset_eq_filter (α : Type*) [Fintype α] [DecidableEq α] (c k : ℕ)
    [DecidablePred (HasBoundedCycles c k : Equiv.Perm α → Prop)] :
    boundedCycleFinset α c k = Finset.univ.filter (HasBoundedCycles c k) := by
  ext σ
  simp [mem_boundedCycleFinset_iff]

/-- Definition 8.2 (`S_n''`): permutations of `Fin n` having one cycle of length `k` and all other
cycles of length at most `c`. -/
@[expose] noncomputable def boundedCyclePermSet (c n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  boundedCycleFinset (Fin n) c k

@[simp]
theorem mem_boundedCyclePermSet_iff {c n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ boundedCyclePermSet c n k ↔ HasBoundedCycles c k σ :=
  mem_boundedCycleFinset_iff σ

theorem boundedCyclePermSet_eq_finset (c n k : ℕ) :
    boundedCyclePermSet c n k = boundedCycleFinset (Fin n) c k := rfl

/-- Definition 8.2: the bounded-cycle `k`-permanent polynomial `per_{≤ c, n, k}`. -/
@[expose] noncomputable def boundedCyclePermPoly (K : Type u) [CommSemiring K] (c n k : ℕ) :
    MvPolynomial (Fin (n * n)) K :=
  ∑ σ ∈ boundedCyclePermSet c n k, ∏ i : Fin n, X (matIdx i (σ i))

theorem boundedCyclePermPoly_eq_sum (K : Type u) [CommSemiring K] (c n k : ℕ) :
    boundedCyclePermPoly K c n k =
      ∑ σ ∈ boundedCyclePermSet c n k, ∏ i : Fin n, X (matIdx i (σ i)) := rfl

/-- Definition 8.2: the parameterized polynomial family `(per_{≤ c, n, k})`. -/
@[expose] noncomputable def boundedCyclePermFamily (K : Type u) [CommSemiring K] (c : ℕ) :
    ParamPolynomialFamily K where
  vars n := n * n
  poly n k := boundedCyclePermPoly K c n k

theorem boundedCyclePermFamily_isParamPFamily (K : Type u) [CommSemiring K] (c : ℕ) :
    (boundedCyclePermFamily K c).IsParamPFamily := by
  refine ⟨PolynomiallyBounded.id.mul PolynomiallyBounded.id, id, PolynomiallyBounded.id, ?_⟩
  intro n k
  change (boundedCyclePermPoly K c n k).totalDegree ≤ n + k
  unfold boundedCyclePermPoly
  have hsum : ∀ (S : Finset (Equiv.Perm (Fin n)))
      (f : Equiv.Perm (Fin n) → MvPolynomial (Fin (n * n)) K),
      (∀ σ ∈ S, (f σ).totalDegree ≤ n) → (∑ σ ∈ S, f σ).totalDegree ≤ n := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun σ hσ => hf σ (Finset.mem_insert_of_mem hσ)))
  refine (hsum _ _ fun σ _ => ?_).trans (Nat.le_add_right n k)
  have hprod : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, X (R := K) (matIdx i (σ i))).totalDegree ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hX : (X (R := K) (matIdx a (σ a))).totalDegree ≤ 1 := by
        rw [X]; exact le_trans (totalDegree_monomial_le (Finsupp.single _ 1) (1 : K)) (by simp)
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hX ih |>.trans (by omega))
  simpa using hprod Finset.univ

theorem cycleLen_pos {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    1 ≤ cycleLen σ x := by
  classical
  exact Finset.card_pos.mpr
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Equiv.Perm.SameCycle.refl σ x⟩⟩

theorem cycleLen_congr_sameCycle {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} {x y : α} (h : σ.SameCycle x y) :
    cycleLen σ x = cycleLen σ y := by
  classical
  unfold cycleLen
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

theorem cycleLen_eq_one_of_fix {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} {x : α} (hx : σ x = x) : cycleLen σ x = 1 := by
  classical
  have hpow : ∀ z : ℤ, (σ ^ z) x = x := fun z => by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hx]
    | pred n ih =>
      rw [show (-(n : ℤ)) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply, ih]
      exact (Equiv.symm_apply_eq σ).mpr hx.symm
  have hfilt : (Finset.univ.filter fun y => σ.SameCycle x y) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨z, hz⟩; rw [hpow z] at hz; exact hz.symm
    · rintro rfl; exact Equiv.Perm.SameCycle.refl σ y
  unfold cycleLen
  rw [hfilt, Finset.card_singleton]

theorem cycleLen_le_card_of_invariant {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} {S : Finset α} (hS : ∀ y ∈ S, σ y ∈ S) {x : α} (hx : x ∈ S) :
    cycleLen σ x ≤ S.card := by
  classical
  have hinv : ∀ y ∈ S, σ⁻¹ y ∈ S := by
    intro y hy
    have hbij : Finset.image σ S = S := Finset.eq_of_subset_of_card_le
      (fun z hz => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; exact hS w hw)
      (by rw [Finset.card_image_of_injective _ σ.injective])
    have hy' : y ∈ Finset.image σ S := hbij.symm ▸ hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy'
    simpa using hw
  have hpow : ∀ z : ℤ, (σ ^ z) x ∈ S := fun z => by
    induction z using Int.induction_on with
    | zero => simpa using hx
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact hS _ ih
    | pred n ih =>
      rw [show (-(n : ℤ)) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]
      exact hinv _ ih
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨z, rfl⟩ := (Finset.mem_filter.mp hy).2
  exact hpow z

theorem sameCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (x y : α) :
    (Equiv.permCongr e σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, e.injective ?_⟩
    have hpow : ∀ q : ℤ, ((Equiv.permCongr e σ) ^ q) (e x) = e ((σ ^ q) x) := fun q => by
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, zpow_add, zpow_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply,
          Equiv.symm_apply_apply]
      | pred n ih =>
        rw [show (-(n : ℤ)) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one,
          zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        have hinv : (Equiv.permCongr e σ)⁻¹ = Equiv.permCongr e σ⁻¹ := by
          ext b; change (Equiv.permCongr e σ).symm b = _
          rw [Equiv.symm_apply_eq]; simp [Equiv.permCongr_apply]
        rw [hinv, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rwa [hpow z] at hz
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
    | pred n ih =>
      rw [show (-(n : ℤ)) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      have hinv : (Equiv.permCongr e σ)⁻¹ = Equiv.permCongr e σ⁻¹ := by
        ext b; change (Equiv.permCongr e σ).symm b = _
        rw [Equiv.symm_apply_eq]; simp [Equiv.permCongr_apply]
      rw [hinv, Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem cycleLen_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    cycleLen (Equiv.permCongr e σ) (e x) = cycleLen σ x := by
  classical
  unfold cycleLen
  refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
  · intro y hy
    have h := (Finset.mem_filter.mp hy).2
    rw [← Equiv.apply_symm_apply e y, sameCycle_permCongr_iff] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  · intro y₁ _ y₂ _ h; exact e.symm.injective h
  · intro y hy
    have h := (Finset.mem_filter.mp hy).2
    exact ⟨e y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sameCycle_permCongr_iff e σ x y).mpr h⟩,
      Equiv.symm_apply_apply e y⟩

theorem hasBoundedCycles_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (c k : ℕ) (σ : Equiv.Perm α) :
    HasBoundedCycles c k (Equiv.permCongr e σ) ↔ HasBoundedCycles c k σ := by
  constructor
  · rintro ⟨b, hlen, hrest⟩
    refine ⟨e.symm b, ?_, ?_⟩
    · rw [← cycleLen_permCongr e σ (e.symm b), Equiv.apply_symm_apply]; exact hlen
    · intro y hy
      rw [← cycleLen_permCongr e σ y]
      refine hrest (e y) fun h => hy ?_
      rw [← Equiv.apply_symm_apply e b, sameCycle_permCongr_iff] at h
      exact h
  · rintro ⟨x, hlen, hrest⟩
    refine ⟨e x, by rw [cycleLen_permCongr]; exact hlen, ?_⟩
    intro b hb
    rw [← Equiv.apply_symm_apply e b, cycleLen_permCongr]
    exact hrest (e.symm b) fun h => hb (by
      rw [← Equiv.apply_symm_apply e b]; exact (sameCycle_permCongr_iff e σ x (e.symm b)).mpr h)

/-- If a permutation `σ` leaves `p : α → Prop` invariant, then `SameCycle` and `cycleLen` on the
subtype `{x // p x}` match those of `σ`. -/
theorem sameCycle_subtypePerm_iff {α : Type*}
    {p : α → Prop} {σ : Equiv.Perm α} (hp : ∀ x, p (σ x) ↔ p x)
    (x y : {a // p a}) :
    (σ.subtypePerm hp).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  have hpow : ∀ (q : ℤ) (a : {a // p a}), ((σ.subtypePerm hp ^ q) a).1 = (σ ^ q) a.1 :=
    fun q a => by
    induction q using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change σ (((σ.subtypePerm hp ^ (n : ℤ)) a).1) = _
      rw [ih]
    | pred n ih =>
      rw [show (-(n : ℤ)) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hinv : ∀ u : {a // p a}, ((σ.subtypePerm hp)⁻¹ u).1 = σ⁻¹ u.1 := fun u => by
        have h1 := congrArg Subtype.val ((σ.subtypePerm hp).apply_symm_apply u)
        change σ ((σ.subtypePerm hp).symm u).1 = u.1 at h1
        exact (Equiv.symm_apply_eq σ).mpr h1.symm
      rw [hinv, ih]
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [← hpow q x, hq]⟩
  · rintro ⟨q, hq⟩; exact ⟨q, Subtype.ext (by rw [hpow q x, hq])⟩

theorem cycleLen_subtypePerm {α : Type*} [Fintype α]
    {p : α → Prop} [DecidablePred p] {σ : Equiv.Perm α} (hp : ∀ x, p (σ x) ↔ p x)
    (x : {a // p a}) :
    cycleLen (σ.subtypePerm hp) x = cycleLen σ x.1 := by
  classical
  have hinv_all : ∀ (q : ℤ) (a : α), p a → p ((σ ^ q) a) := fun q a ha => by
    induction q using Int.induction_on with
    | zero => simpa using ha
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact (hp _).mpr ih
    | pred n ih =>
      rw [show (-(n : ℤ)) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]
      have h1 : σ (σ⁻¹ ((σ ^ (-(n : ℤ))) a)) = (σ ^ (-(n : ℤ))) a := Equiv.apply_symm_apply σ _
      exact (hp _).mp (h1.symm ▸ ih)
  unfold cycleLen
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (sameCycle_subtypePerm_iff hp x y).mp (Finset.mem_filter.mp hy).2⟩
  · intro y₁ _ y₂ _ h; exact Subtype.ext h
  · intro y hy
    obtain ⟨q, rfl⟩ := (Finset.mem_filter.mp hy).2
    have hpy : p ((σ ^ q) x.1) := hinv_all q x.1 x.2
    exact ⟨⟨(σ ^ q) x.1, hpy⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (sameCycle_subtypePerm_iff hp x ⟨_, hpy⟩).mpr ⟨q, rfl⟩⟩, rfl⟩

/-- Removing an invariant subset `S` whose cycles all have length `≤ c < k` preserves
`HasBoundedCycles c k`. -/
theorem hasBoundedCycles_subtypePerm_compl {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {σ : Equiv.Perm α} (hS : ∀ x, σ x ∈ S ↔ x ∈ S)
    {c k : ℕ} (hck : c < k) (hScyc : ∀ x ∈ S, cycleLen σ x ≤ c) :
    HasBoundedCycles c k σ ↔
      HasBoundedCycles c k (σ.subtypePerm (p := fun x => x ∉ S)
        (fun x => not_iff_not.mpr (hS x))) := by
  let hp : ∀ x, (σ x ∉ S) ↔ (x ∉ S) := fun x => not_iff_not.mpr (hS x)
  constructor
  · rintro ⟨x, hlen, hrest⟩
    have hx : x ∉ S := fun h => by have := hScyc x h; omega
    refine ⟨⟨x, hx⟩, by rw [cycleLen_subtypePerm (p := fun x => x ∉ S) hp]; exact hlen, ?_⟩
    intro y hy
    rw [cycleLen_subtypePerm (p := fun x => x ∉ S) hp]
    exact hrest y.1 fun h =>
      hy ((sameCycle_subtypePerm_iff (p := fun x => x ∉ S) hp ⟨x, hx⟩ y).mpr h)
  · rintro ⟨x, hlen, hrest⟩
    refine ⟨x.1, by rwa [← cycleLen_subtypePerm (p := fun x => x ∉ S) hp], ?_⟩
    intro y hy
    by_cases hyS : y ∈ S
    · exact hScyc y hyS
    · rw [← cycleLen_subtypePerm (p := fun x => x ∉ S) hp ⟨y, hyS⟩]
      exact hrest ⟨y, hyS⟩ fun h =>
        hy ((sameCycle_subtypePerm_iff (p := fun x => x ∉ S) hp x ⟨y, hyS⟩).mp h)

end BoundedCycleDefs

/-! ### General Coupler-Block Involution & Decomposition -/

section CouplerBlocks

/-- A 2-vertex coupler block `{u, v}` attached to two distinct endpoints `{p, q}` in a weighted
directed graph `A : α → α → R`. -/
structure CouplerBlock (α : Type*) (R : Type*) [CommRing R] (A : α → α → R) where
  /-- First internal vertex of the 2-vertex coupler block. -/
  u : α
  /-- Second internal vertex of the 2-vertex coupler block. -/
  v : α
  /-- First external port vertex attached to the coupler block. -/
  p : α
  /-- Second external port vertex attached to the coupler block. -/
  q : α
  huv : u ≠ v
  hpq : p ≠ q
  hpu : p ≠ u
  hpv : p ≠ v
  hqu : q ≠ u
  hqv : q ≠ v
  huu : A u u = 1
  huv_w : A u v = 1
  hvu_w : A v u = -1
  hvv : A v v = -1
  hsym : ∀ x, x ≠ u → x ≠ v → A x u = A x v ∧ A u x = A v x
  hzero : ∀ x, x ≠ u → x ≠ v → x ≠ p → x ≠ q → A x u = 0 ∧ A u x = 0
  hpu_w : A p u = 1
  hqu_w : A q u = 1
  hup_w : A u p = 1
  huq_w : A u q = 1

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {R : Type*} [CommRing R]

/-- A permutation `σ` is *good* at coupler block `B` if `σ u` and `σ v` either both stay inside
`{u, v}` or both leave `{u, v}`. -/
@[expose] def GoodAtBlock {A : α → α → R} (B : CouplerBlock α R A) (σ : Equiv.Perm α) : Prop :=
  (σ B.u = B.u ∨ σ B.u = B.v) ↔ (σ B.v = B.u ∨ σ B.v = B.v)

omit [Fintype α] in
/-- Decidability of `GoodAtBlock B σ` from `DecidableEq α`. -/
instance instDecidableGoodAtBlock {A : α → α → R} (B : CouplerBlock α R A)
    (σ : Equiv.Perm α) : Decidable (GoodAtBlock B σ) := by
  unfold GoodAtBlock
  infer_instance

/-- Conjugating by `Equiv.swap B.u B.v` negates the weight of any permutation bad at `B`. -/
theorem prod_permCongr_swap_eq_neg {A : α → α → R} (B : CouplerBlock α R A) {σ : Equiv.Perm α}
    (hbad : (σ B.u = B.u ∨ σ B.u = B.v) ∧ ¬(σ B.v = B.u ∨ σ B.v = B.v)) :
    (∏ x : α, A x (Equiv.permCongr (Equiv.swap B.u B.v) σ x)) = -∏ x : α, A x (σ x) := by
  classical
  let τ : Equiv.Perm α := Equiv.swap B.u B.v
  let σ' : Equiv.Perm α := Equiv.permCongr τ σ
  have hτu : τ B.u = B.v := Equiv.swap_apply_left B.u B.v
  have hτv : τ B.v = B.u := Equiv.swap_apply_right B.u B.v
  have hτ_other : ∀ x, x ≠ B.u → x ≠ B.v → τ x = x := fun x h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have hτ_inv : τ.symm = τ := Equiv.symm_swap B.u B.v
  have hσ'_apply : ∀ x, σ' x = τ (σ (τ x)) := fun x => by
    simp [σ', hτ_inv]
  have hvu_ne : σ B.v ≠ B.u := fun h => hbad.2 (Or.inl h)
  have hvv_ne : σ B.v ≠ B.v := fun h => hbad.2 (Or.inr h)
  have hAu : A B.u (σ B.u) = 1 := by
    rcases hbad.1 with h | h <;> rw [h]
    · exact B.huu
    · exact B.huv_w
  have hσ'v : A B.v (σ' B.v) = -1 := by
    rw [hσ'_apply, hτv]
    rcases hbad.1 with h | h <;> rw [h]
    · rw [hτu]; exact B.hvv
    · rw [hτv]; exact B.hvu_w
  have hσ'u : A B.u (σ' B.u) = A B.v (σ B.v) := by
    rw [hσ'_apply, hτu, hτ_other (σ B.v) hvu_ne hvv_ne]
    exact (B.hsym (σ B.v) hvu_ne hvv_ne).2
  have hother : ∀ x : α, x ≠ B.u → x ≠ B.v → A x (σ' x) = A x (σ x) := by
    intro x hxu hxv
    rw [hσ'_apply, hτ_other x hxu hxv]
    by_cases h1 : σ x = B.u
    · rw [h1, hτu]; exact (B.hsym x hxu hxv).1.symm
    · by_cases h2 : σ x = B.v
      · rw [h2, hτv]; exact (B.hsym x hxu hxv).1
      · rw [hτ_other (σ x) h1 h2]
  have hsplit : ∀ f : α → R, (∏ x : α, f x) =
      f B.u * (f B.v * ∏ x ∈ (Finset.univ.erase B.u).erase B.v, f x) := fun f => by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ B.u),
      ← Finset.mul_prod_erase (Finset.univ.erase B.u) f
        (Finset.mem_erase.mpr ⟨B.huv.symm, Finset.mem_univ B.v⟩)]
  rw [hsplit (fun x => A x (σ' x)), hsplit (fun x => A x (σ x))]
  have hrest : (∏ x ∈ (Finset.univ.erase B.u).erase B.v, A x (σ' x)) =
      ∏ x ∈ (Finset.univ.erase B.u).erase B.v, A x (σ x) :=
    Finset.prod_congr rfl fun x hx =>
      hother x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  rw [hrest, hσ'u, hσ'v, hAu]
  ring

/-- Single-block cancellation: for any `swap B.u B.v`-conjugation-invariant set `P` of
permutations, all permutations failing `GoodAtBlock B` cancel out of `∑ σ ∈ P, ∏ x, A x (σ x)`. -/
theorem sum_eq_sum_goodAtBlock {A : α → α → R} (B : CouplerBlock α R A)
    (P : Finset (Equiv.Perm α))
    (hP : ∀ σ, σ ∈ P ↔ Equiv.permCongr (Equiv.swap B.u B.v) σ ∈ P) :
    (∑ σ ∈ P, ∏ x : α, A x (σ x)) =
      ∑ σ ∈ P.filter (fun σ => GoodAtBlock B σ), ∏ x : α, A x (σ x) := by
  classical
  let τ : Equiv.Perm α := Equiv.swap B.u B.v
  let S_TF := P.filter fun σ => (σ B.u = B.u ∨ σ B.u = B.v) ∧ ¬(σ B.v = B.u ∨ σ B.v = B.v)
  let S_FT := P.filter fun σ => ¬(σ B.u = B.u ∨ σ B.u = B.v) ∧ (σ B.v = B.u ∨ σ B.v = B.v)
  have hdisj_bad : Disjoint S_TF S_FT := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  have hunion_bad : S_TF ∪ S_FT = P.filter fun σ => ¬GoodAtBlock B σ := by
    ext σ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold GoodAtBlock
    by_cases h1 : σ B.u = B.u ∨ σ B.u = B.v <;> by_cases h2 : σ B.v = B.u ∨ σ B.v = B.v <;> tauto
  have hsum_bad : (∑ σ ∈ P.filter fun σ => ¬GoodAtBlock B σ, ∏ x : α, A x (σ x)) = 0 := by
    rw [← hunion_bad, Finset.sum_union hdisj_bad]
    have hFT_eq : (∑ σ ∈ S_FT, ∏ x : α, A x (σ x)) = -∑ σ ∈ S_TF, ∏ x : α, A x (σ x) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun σ _ => Equiv.permCongr τ σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        obtain ⟨hσP, h1, h2⟩ := Finset.mem_filter.mp hσ
        refine Finset.mem_filter.mpr ⟨(hP σ).mp hσP, ?_, ?_⟩
        · intro h
          rw [Equiv.permCongr_apply, Equiv.symm_swap, Equiv.swap_apply_left] at h
          rcases h with h | h
          · apply h2; right
            have h' := congrArg τ h
            simp only [τ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
            exact h'
          · apply h2; left
            have h' := congrArg τ h
            simp only [τ, Equiv.swap_apply_self, Equiv.swap_apply_right] at h'
            exact h'
        · rw [Equiv.permCongr_apply, Equiv.symm_swap, Equiv.swap_apply_right]
          rcases h1 with h1 | h1 <;> rw [h1]
          · right; exact Equiv.swap_apply_left B.u B.v
          · left; exact Equiv.swap_apply_right B.u B.v
      · intro σ₁ _ σ₂ _ h; exact (Equiv.permCongr τ).injective h
      · intro σ hσ
        obtain ⟨hσP, h1, h2⟩ := Finset.mem_filter.mp hσ
        refine ⟨Equiv.permCongr τ σ, Finset.mem_filter.mpr ⟨(hP σ).mp hσP, ?_, ?_⟩, ?_⟩
        · rw [Equiv.permCongr_apply, Equiv.symm_swap, Equiv.swap_apply_left]
          rcases h2 with h2 | h2 <;> rw [h2]
          · right; exact Equiv.swap_apply_left B.u B.v
          · left; exact Equiv.swap_apply_right B.u B.v
        · intro h
          rw [Equiv.permCongr_apply, Equiv.symm_swap, Equiv.swap_apply_right] at h
          rcases h with h | h
          · apply h1; right
            have h' := congrArg τ h
            simp only [τ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
            exact h'
          · apply h1; left
            have h' := congrArg τ h
            simp only [τ, Equiv.swap_apply_self, Equiv.swap_apply_right] at h'
            exact h'
        · ext x; simp [τ]
      · intro σ hσ
        exact (prod_permCongr_swap_eq_neg B (Finset.mem_filter.mp hσ).2).symm
    rw [hFT_eq, add_neg_cancel]
  rw [← Finset.sum_filter_add_sum_filter_not P (fun σ => GoodAtBlock B σ), hsum_bad, add_zero]

/-- Multi-block cancellation: pairwise-disjoint coupler blocks can all be filtered to
`GoodAtBlock` simultaneously. -/
theorem sum_eq_sum_goodAtAllBlocks {A : α → α → R} {M : ℕ} (B : Fin M → CouplerBlock α R A)
    (hdisj : ∀ i j : Fin M, i ≠ j →
      (B i).u ≠ (B j).u ∧ (B i).u ≠ (B j).v ∧ (B i).v ≠ (B j).u ∧ (B i).v ≠ (B j).v)
    (P : Finset (Equiv.Perm α))
    (hP : ∀ (i : Fin M) (σ : Equiv.Perm α),
      σ ∈ P ↔ Equiv.permCongr (Equiv.swap (B i).u (B i).v) σ ∈ P) :
    (∑ σ ∈ P, ∏ x : α, A x (σ x)) =
      ∑ σ ∈ P.filter (fun σ => ∀ i : Fin M, GoodAtBlock (B i) σ), ∏ x : α, A x (σ x) := by
  classical
  suffices hstep : ∀ k : ℕ, k ≤ M →
      (∑ σ ∈ P, ∏ x : α, A x (σ x)) =
        ∑ σ ∈ P.filter (fun σ => ∀ i : Fin M, i.val < k → GoodAtBlock (B i) σ),
          ∏ x : α, A x (σ x) by
    convert hstep M le_rfl using 2
    ext σ; simp
  intro k hk
  induction k with
  | zero =>
    congr 1; ext σ; simp
  | succ k ih =>
    rw [ih (Nat.le_of_succ_le hk)]
    let idx : Fin M := ⟨k, hk⟩
    let Q := P.filter (fun σ => ∀ i : Fin M, i.val < k → GoodAtBlock (B i) σ)
    have hQ : ∀ σ, σ ∈ Q ↔ Equiv.permCongr (Equiv.swap (B idx).u (B idx).v) σ ∈ Q := by
      have hgood_pres : ∀ (σ : Equiv.Perm α) (i : Fin M), i ≠ idx →
          (GoodAtBlock (B i) (Equiv.permCongr (Equiv.swap (B idx).u (B idx).v) σ) ↔
            GoodAtBlock (B i) σ) := by
        intro σ i hine
        obtain ⟨h1, h2, h3, h4⟩ := hdisj i idx hine
        let τ := Equiv.swap (B idx).u (B idx).v
        have hτiu : τ (B i).u = (B i).u := Equiv.swap_apply_of_ne_of_ne h1 h2
        have hτiv : τ (B i).v = (B i).v := Equiv.swap_apply_of_ne_of_ne h3 h4
        have hτ_iff : ∀ y, (τ y = (B i).u ∨ τ y = (B i).v) ↔ (y = (B i).u ∨ y = (B i).v) := by
          intro y
          constructor <;> rintro (h | h)
          · left; exact τ.injective (h.trans hτiu.symm)
          · right; exact τ.injective (h.trans hτiv.symm)
          · left; rw [h, hτiu]
          · right; rw [h, hτiv]
        unfold GoodAtBlock
        simp only [Equiv.permCongr_apply, Equiv.symm_swap]
        rw [hτiu, hτiv, hτ_iff, hτ_iff]
      intro σ
      simp only [Q, Finset.mem_filter]
      constructor
      · rintro ⟨hσP, hall⟩
        refine ⟨(hP idx σ).mp hσP, fun i hi => (hgood_pres σ i (fun h => by
          have := congrArg Fin.val h; dsimp [idx] at this; omega)).mpr (hall i hi)⟩
      · rintro ⟨hσP, hall⟩
        refine ⟨(hP idx σ).mpr hσP, fun i hi => (hgood_pres σ i (fun h => by
          have := congrArg Fin.val h; dsimp [idx] at this; omega)).mp (hall i hi)⟩
    rw [sum_eq_sum_goodAtBlock (B idx) Q hQ]
    congr 1
    ext σ
    dsimp only [Q]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hσP, hall⟩, hidx⟩
      refine ⟨hσP, fun i hi => ?_⟩
      by_cases hlt : i.val < k
      · exact hall i hlt
      · have heq : i = idx := Fin.ext (by dsimp [idx]; omega)
        exact heq ▸ hidx
    · rintro ⟨hσP, hall⟩
      exact ⟨⟨hσP, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩, hall idx (Nat.lt_succ_self k)⟩

/-- Two open blocks are compatible iff their endpoint pairs `{p_i, q_i}` are pairwise disjoint. -/
@[expose] def CompatibleOpen {A : α → α → R} {M : ℕ} (B : Fin M → CouplerBlock α R A)
    (b : Fin M → Bool) : Prop :=
  ∀ i j : Fin M, i ≠ j → b i = true → b j = true →
    Disjoint ({(B i).p, (B i).q} : Finset α) {(B j).p, (B j).q}

omit [Fintype α] in
/-- Decidability of `CompatibleOpen B b` from `DecidableEq α`. -/
instance instDecidableCompatibleOpen {A : α → α → R} {M : ℕ}
    (B : Fin M → CouplerBlock α R A) (b : Fin M → Bool) :
    Decidable (CompatibleOpen B b) := by
  unfold CompatibleOpen
  infer_instance

/-- The finite set of vertices absorbed internally by the coupler blocks under open/closed choice
`b : Fin M → Bool`. -/
@[expose] def absorbedSet {A : α → α → R} {M : ℕ} (B : Fin M → CouplerBlock α R A)
    (b : Fin M → Bool) : Finset α :=
  Finset.univ.biUnion fun i =>
    if b i then {(B i).u, (B i).v, (B i).p, (B i).q} else {(B i).u, (B i).v}

omit [Fintype α] in
theorem absorbedSet_eq {A : α → α → R} {M : ℕ} (B : Fin M → CouplerBlock α R A)
    (b : Fin M → Bool) :
    absorbedSet B b = Finset.univ.biUnion fun i =>
      if b i then {(B i).u, (B i).v, (B i).p, (B i).q} else {(B i).u, (B i).v} := rfl

omit [Fintype α] in
/-- One of the 4 open-block permutations mapping `{u, v} ↔ {p, q}` via explicit swaps. -/
private def openBlockPerm {A : α → α → R} (B : CouplerBlock α R A) (c : Bool × Bool) :
    Equiv.Perm α :=
  (if c.1 then Equiv.swap B.p B.q else 1) *
    (if c.2 then Equiv.swap B.u B.v else 1) *
    (Equiv.swap B.u B.p * Equiv.swap B.v B.q)

omit [Fintype α] in
private theorem openBlockPerm_u {A : α → α → R} (B : CouplerBlock α R A) (c : Bool × Bool) :
    openBlockPerm B c B.u = if c.1 then B.q else B.p := by
  unfold openBlockPerm
  cases c.1 <;> cases c.2 <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
      B.huv, B.hpu, B.hpv, B.hqu.symm]

omit [Fintype α] in
private theorem openBlockPerm_v {A : α → α → R} (B : CouplerBlock α R A) (c : Bool × Bool) :
    openBlockPerm B c B.v = if c.1 then B.p else B.q := by
  unfold openBlockPerm
  cases c.1 <;> cases c.2 <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, B.hpq.symm, B.hqu, B.hqv]

omit [Fintype α] in
private theorem openBlockPerm_p {A : α → α → R} (B : CouplerBlock α R A) (c : Bool × Bool) :
    openBlockPerm B c B.p = if c.2 then B.v else B.u := by
  unfold openBlockPerm
  cases c.1 <;> cases c.2 <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
      B.hpq, B.hpu.symm, B.hpv, B.hpv.symm, B.hqu.symm, B.hqv.symm]

omit [Fintype α] in
private theorem openBlockPerm_q {A : α → α → R} (B : CouplerBlock α R A) (c : Bool × Bool) :
    openBlockPerm B c B.q = if c.2 then B.u else B.v := by
  unfold openBlockPerm
  cases c.1 <;> cases c.2 <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
      B.huv.symm, B.hpu.symm, B.hpv.symm, B.hqu.symm, B.hqv.symm]

omit [Fintype α] in
private theorem openBlockPerm_other {A : α → α → R} (B : CouplerBlock α R A) (c : Bool × Bool)
    {x : α} (hu : x ≠ B.u) (hv : x ≠ B.v) (hp : x ≠ B.p) (hq : x ≠ B.q) :
    openBlockPerm B c x = x := by
  unfold openBlockPerm
  cases c.1 <;> cases c.2 <;>
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hu, hv, hp, hq]

/-- **Coupler-Block Decomposition Theorem**: for `M` pairwise-disjoint coupler blocks whose
endpoints are disjoint from all internal `{u_j, v_j}` vertices, and any `4 ≤ c < K'`, the
bounded-cycle permanent reduces to a sum over compatible open/closed assignments `b : Fin M → Bool`
weighted by `∏ i, (if b i then 4 else -2)` times the bounded-cycle permanent on the complement
`{x : α // x ∉ absorbedSet B b}`. -/
theorem sum_boundedCycles_couplerBlocks {A : α → α → R} {M : ℕ}
    (B : Fin M → CouplerBlock α R A)
    (hdisjUV : ∀ i j : Fin M, i ≠ j →
      (B i).u ≠ (B j).u ∧ (B i).u ≠ (B j).v ∧ (B i).v ≠ (B j).u ∧ (B i).v ≠ (B j).v)
    (hdisjEP : ∀ i j : Fin M,
      (B i).p ≠ (B j).u ∧ (B i).p ≠ (B j).v ∧ (B i).q ≠ (B j).u ∧ (B i).q ≠ (B j).v)
    {c K' : ℕ} (hc4 : 4 ≤ c) (hck : c < K') :
    (∑ σ ∈ boundedCycleFinset α c K', ∏ x : α, A x (σ x)) =
      ∑ b ∈ Finset.univ.filter (CompatibleOpen B),
        (∏ i : Fin M, if b i then (4 : R) else (-2 : R)) *
        ∑ τ ∈ boundedCycleFinset {x : α // x ∉ absorbedSet B b} c K',
          ∏ x : {x : α // x ∉ absorbedSet B b}, A x.1 (τ x).1 := by
  classical
  simp_rw [boundedCycleFinset_eq_filter]
  by_cases h10 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  have : Nontrivial R := ⟨⟨1, 0, h10⟩⟩
  have hP_inv : ∀ (i : Fin M) (σ : Equiv.Perm α),
      σ ∈ Finset.univ.filter (HasBoundedCycles c K') ↔
      Equiv.permCongr (Equiv.swap (B i).u (B i).v) σ ∈ Finset.univ.filter (HasBoundedCycles c K') :=
    fun i σ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hasBoundedCycles_permCongr (Equiv.swap (B i).u (B i).v) c K' σ).symm
  rw [sum_eq_sum_goodAtAllBlocks B hdisjUV _ hP_inv]
  let NZGood : Finset (Equiv.Perm α) :=
    (Finset.univ.filter (HasBoundedCycles c K')).filter fun σ =>
      (∀ i : Fin M, GoodAtBlock (B i) σ) ∧ (∀ x : α, A x (σ x) ≠ 0)
  have hfilter_nz :
      (∑ σ ∈ (Finset.univ.filter (HasBoundedCycles c K')).filter
          (fun σ => ∀ i : Fin M, GoodAtBlock (B i) σ), ∏ x : α, A x (σ x)) =
      ∑ σ ∈ NZGood, ∏ x : α, A x (σ x) := by
    symm
    refine Finset.sum_subset (fun σ hσ => by
      obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hσ
      exact Finset.mem_filter.mpr ⟨h1, h2⟩) ?_
    intro σ hσ hnot
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
    have hex : ∃ x : α, A x (σ x) = 0 := by
      by_contra hall; push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨h1, h2, hall⟩)
    obtain ⟨x₀, hx₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) hx₀
  rw [hfilter_nz]
  let openBits (σ : Equiv.Perm α) : Fin M → Bool :=
    fun i => decide (σ (B i).u ≠ (B i).u ∧ σ (B i).u ≠ (B i).v)
  -- For any `σ ∈ NZGood`, every block `i` is either closed on `{u,v}` or open on `{u,v,p,q}`.
  have hclosed_map : ∀ {σ : Equiv.Perm α}, σ ∈ NZGood → ∀ i : Fin M, openBits σ i = false →
      (σ (B i).u = (B i).u ∧ σ (B i).v = (B i).v) ∨
      (σ (B i).u = (B i).v ∧ σ (B i).v = (B i).u) := by
    intro σ hσ i hbi
    have hgood := (Finset.mem_filter.mp hσ).2.1 i
    have hu : σ (B i).u = (B i).u ∨ σ (B i).u = (B i).v := by
      simp only [openBits, decide_eq_false_iff_not, not_and_or, not_not] at hbi
      exact hbi
    have hv : σ (B i).v = (B i).u ∨ σ (B i).v = (B i).v := hgood.mp hu
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (σ.injective (hu.trans hv.symm)) (B i).huv
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd (σ.injective (hu.trans hv.symm)) (B i).huv
  have hopen_uv_out : ∀ {σ : Equiv.Perm α}, σ ∈ NZGood → ∀ i : Fin M, openBits σ i = true →
      (σ (B i).u = (B i).p ∧ σ (B i).v = (B i).q) ∨
      (σ (B i).u = (B i).q ∧ σ (B i).v = (B i).p) := by
    intro σ hσ i hbi
    obtain ⟨_, hgood_all, hnz⟩ := Finset.mem_filter.mp hσ
    have hu_not : σ (B i).u ≠ (B i).u ∧ σ (B i).u ≠ (B i).v := by
      simpa [openBits] using hbi
    have hv_not : σ (B i).v ≠ (B i).u ∧ σ (B i).v ≠ (B i).v := by
      have h := (hgood_all i).not.mp (by push Not; exact hu_not)
      push Not at h; exact h
    have hu_pq : σ (B i).u = (B i).p ∨ σ (B i).u = (B i).q := by
      by_contra h; push Not at h
      exact hnz (B i).u ((B i).hzero (σ (B i).u) hu_not.1 hu_not.2 h.1 h.2).2
    have hv_pq : σ (B i).v = (B i).p ∨ σ (B i).v = (B i).q := by
      by_contra h; push Not at h
      have h0 := ((B i).hzero (σ (B i).v) hv_not.1 hv_not.2 h.1 h.2).2
      rw [(B i).hsym (σ (B i).v) hv_not.1 hv_not.2 |>.2] at h0
      exact hnz (B i).v h0
    rcases hu_pq with hu | hu <;> rcases hv_pq with hv | hv
    · exact absurd (σ.injective (hu.trans hv.symm)) (B i).huv
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd (σ.injective (hu.trans hv.symm)) (B i).huv
  have hopen_pq_in : ∀ {σ : Equiv.Perm α}, σ ∈ NZGood → ∀ i : Fin M, openBits σ i = true →
      (σ (B i).p = (B i).u ∧ σ (B i).q = (B i).v) ∨
      (σ (B i).p = (B i).v ∧ σ (B i).q = (B i).u) := by
    intro σ hσ i hbi
    obtain ⟨_, hgood_all, hnz⟩ := Finset.mem_filter.mp hσ
    have hu_not : σ (B i).u ≠ (B i).u ∧ σ (B i).u ≠ (B i).v := by
      simpa [openBits] using hbi
    have hv_not : σ (B i).v ≠ (B i).u ∧ σ (B i).v ≠ (B i).v := by
      have h := (hgood_all i).not.mp (by push Not; exact hu_not)
      push Not at h; exact h
    let x₁ := σ.symm (B i).u
    let x₂ := σ.symm (B i).v
    have hx₁_ne_uv : x₁ ≠ (B i).u ∧ x₁ ≠ (B i).v := ⟨fun h => hu_not.1 (by
      have := congrArg σ h; simpa [x₁] using this.symm), fun h => hv_not.1 (by
      have := congrArg σ h; simpa [x₁] using this.symm)⟩
    have hx₂_ne_uv : x₂ ≠ (B i).u ∧ x₂ ≠ (B i).v := ⟨fun h => hu_not.2 (by
      have := congrArg σ h; simpa [x₂] using this.symm), fun h => hv_not.2 (by
      have := congrArg σ h; simpa [x₂] using this.symm)⟩
    have hx₁_pq : x₁ = (B i).p ∨ x₁ = (B i).q := by
      by_contra h; push Not at h
      have h0 := ((B i).hzero x₁ hx₁_ne_uv.1 hx₁_ne_uv.2 h.1 h.2).1
      have hnz1 := hnz x₁
      simp only [x₁, Equiv.apply_symm_apply] at hnz1
      exact hnz1 h0
    have hx₂_pq : x₂ = (B i).p ∨ x₂ = (B i).q := by
      by_contra h; push Not at h
      have h0 := ((B i).hzero x₂ hx₂_ne_uv.1 hx₂_ne_uv.2 h.1 h.2).1
      rw [(B i).hsym x₂ hx₂_ne_uv.1 hx₂_ne_uv.2 |>.1] at h0
      have hnz2 := hnz x₂
      simp only [x₂, Equiv.apply_symm_apply] at hnz2
      exact hnz2 h0
    rcases hx₁_pq with h1 | h1 <;> rcases hx₂_pq with h2 | h2
    · exact absurd (σ.symm.injective (h1.trans h2.symm)) (B i).huv
    · left; exact ⟨by rw [← h1]; simp [x₁], by rw [← h2]; simp [x₂]⟩
    · right; exact ⟨by rw [← h2]; simp [x₂], by rw [← h1]; simp [x₁]⟩
    · exact absurd (σ.symm.injective (h1.trans h2.symm)) (B i).huv
  -- Every `σ ∈ NZGood` has `CompatibleOpen B (openBits σ)`.
  have hmaps_to : ∀ σ ∈ NZGood, openBits σ ∈ Finset.univ.filter (CompatibleOpen B) := by
    intro σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij hbi hbj => ?_⟩
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hxi' : σ x = (B i).u ∨ σ x = (B i).v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
      rcases hopen_pq_in hσ i hbi with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases hxi with rfl | rfl <;>
        simp [hp, hq]
    have hxj' : σ x = (B j).u ∨ σ x = (B j).v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxj
      rcases hopen_pq_in hσ j hbj with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases hxj with rfl | rfl <;>
        simp [hp, hq]
    obtain ⟨d1, d2, d3, d4⟩ := hdisjUV i j hij
    rcases hxi' with h1 | h1 <;> rcases hxj' with h2 | h2
    · exact d1 (h1.symm.trans h2)
    · exact d2 (h1.symm.trans h2)
    · exact d3 (h1.symm.trans h2)
    · exact d4 (h1.symm.trans h2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_to]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hcomp : CompatibleOpen B b := (Finset.mem_filter.mp hb).2
  -- Pairwise disjointness of the block domains `dom b i`.
  let dom (i : Fin M) : Finset α :=
    if b i then {(B i).u, (B i).v, (B i).p, (B i).q} else {(B i).u, (B i).v}
  have hdom_disj : ∀ i j : Fin M, i ≠ j → Disjoint (dom i) (dom j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨d1, d2, d3, d4⟩ := hdisjUV i j hij
    have hxi_uv_or_pq :
        (x = (B i).u ∨ x = (B i).v) ∨ (b i = true ∧ (x = (B i).p ∨ x = (B i).q)) := by
      dsimp only [dom] at hxi; split_ifs at hxi with hbi
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxi; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxi; tauto
    have hxj_uv_or_pq :
        (x = (B j).u ∨ x = (B j).v) ∨ (b j = true ∧ (x = (B j).p ∨ x = (B j).q)) := by
      dsimp only [dom] at hxj; split_ifs at hxj with hbj
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxj; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxj; tauto
    rcases hxi_uv_or_pq with (rfl | rfl) | ⟨hbi, (rfl | rfl)⟩
    · rcases hxj_uv_or_pq with (h | h) | ⟨_, (h | h)⟩
      · exact d1 h
      · exact d2 h
      · exact (hdisjEP j i).1 h.symm
      · exact (hdisjEP j i).2.2.1 h.symm
    · rcases hxj_uv_or_pq with (h | h) | ⟨_, (h | h)⟩
      · exact d3 h
      · exact d4 h
      · exact (hdisjEP j i).2.1 h.symm
      · exact (hdisjEP j i).2.2.2 h.symm
    · rcases hxj_uv_or_pq with (h | h) | ⟨hbj, (h | h)⟩
      · exact (hdisjEP i j).1 h
      · exact (hdisjEP i j).2.1 h
      · exact Finset.disjoint_left.mp (hcomp i j hij hbi hbj)
          (Finset.mem_insert_self _ _) (by rw [h]; simp)
      · exact Finset.disjoint_left.mp (hcomp i j hij hbi hbj)
          (Finset.mem_insert_self _ _) (by rw [h]; simp)
    · rcases hxj_uv_or_pq with (h | h) | ⟨hbj, (h | h)⟩
      · exact (hdisjEP i j).2.2.1 h
      · exact (hdisjEP i j).2.2.2 h
      · exact Finset.disjoint_left.mp (hcomp i j hij hbi hbj)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; simp)
      · exact Finset.disjoint_left.mp (hcomp i j hij hbi hbj)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; simp)
  -- Each internal block choice: `Bool × Fin 1` (size 2) if closed, `Bool × Fin 2` (size 4) if open.
  let Choice (i : Fin M) : Type := Bool × Fin (if b i then 2 else 1)
  let blockPerm (i : Fin M) (ch : Choice i) : Equiv.Perm α :=
    if b i then openBlockPerm (B i) (ch.1, decide (ch.2.val = 1))
    else if ch.1 then Equiv.swap (B i).u (B i).v else 1
  have hbp_outside : ∀ (i : Fin M) (ch : Choice i) (x : α), x ∉ dom i → blockPerm i ch x = x := by
    intro i ch x hx
    dsimp only [dom, blockPerm] at hx ⊢
    rcases (by cases b i <;> simp : b i = false ∨ b i = true) with hbi | hbi
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx ⊢
      cases ch.1
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
    · simp only [hbi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
      exact openBlockPerm_other (B i) _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  have hbp_inside : ∀ (i : Fin M) (ch : Choice i) (x : α),
      x ∈ dom i → blockPerm i ch x ∈ dom i := by
    intro i ch x hx
    dsimp only [dom, blockPerm] at hx ⊢
    rcases (by cases b i <;> simp : b i = false ∨ b i = true) with hbi | hbi
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      cases ch.1
      · exact hx
      · rcases hx with rfl | rfl <;> simp
    · simp only [hbi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · rw [openBlockPerm_u]; cases ch.1 <;> simp
      · rw [openBlockPerm_v]; cases ch.1 <;> simp
      · rw [openBlockPerm_p]; by_cases h : ch.2.val = 1 <;> simp [h]
      · rw [openBlockPerm_q]; by_cases h : ch.2.val = 1 <;> simp [h]
  have hbp_weight : ∀ (i : Fin M) (ch : Choice i),
      (∏ x ∈ dom i, A x (blockPerm i ch x)) = if b i then (1 : R) else (-1 : R) := by
    intro i ch
    have h1 := (B i).huv; have h2 := (B i).hpq
    have h3 := (B i).hpu; have h4 := (B i).hpv
    have h5 := (B i).hqu; have h6 := (B i).hqv
    have hvp : A (B i).v (B i).p = 1 := ((B i).hsym (B i).p h3 h4).2.symm.trans (B i).hup_w
    have hvq : A (B i).v (B i).q = 1 := ((B i).hsym (B i).q h5 h6).2.symm.trans (B i).huq_w
    have hpv_w : A (B i).p (B i).v = 1 := ((B i).hsym (B i).p h3 h4).1.symm.trans (B i).hpu_w
    have hqv_w : A (B i).q (B i).v = 1 := ((B i).hsym (B i).q h5 h6).1.symm.trans (B i).hqu_w
    dsimp only [dom, blockPerm]
    rcases (by cases b i <;> simp : b i = false ∨ b i = true) with hbi | hbi
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.prod_insert (by simp [h1]), Finset.prod_singleton]
      cases ch.1
      · simp [(B i).huu, (B i).hvv]
      · simp [(B i).huv_w, (B i).hvu_w]
    · simp only [hbi, ↓reduceIte]
      rw [Finset.prod_insert (by simp [h1, h3.symm, h5.symm]),
        Finset.prod_insert (by simp [h4.symm, h6.symm]),
        Finset.prod_insert (by simp [h2]), Finset.prod_singleton,
        openBlockPerm_u, openBlockPerm_v, openBlockPerm_p, openBlockPerm_q]
      cases ch.1 <;> cases decide (ch.2.val = 1) <;>
        simp [(B i).hup_w, (B i).huq_w, (B i).hpu_w, (B i).hqu_w, hvp, hvq, hpv_w, hqv_w]
  have hsum_choice : ∀ i : Fin M,
      (∑ _ch : Choice i, if b i then (1 : R) else (-1 : R)) =
        if b i then (4 : R) else (-2 : R) := fun i => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (Choice i) = if b i then 4 else 2 := by
      dsimp only [Choice]
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      cases b i <;> decide
    rw [hcard]
    cases b i <;> norm_num
  -- Restrict external permutations to nonzero-weight ones.
  let ExtNZ : Finset (Equiv.Perm {x : α // x ∉ absorbedSet B b}) :=
    (Finset.univ.filter (HasBoundedCycles c K')).filter fun τ =>
      ∀ x : {x : α // x ∉ absorbedSet B b}, A x.1 (τ x).1 ≠ 0
  have hRHS_nz :
      (∑ τ ∈ Finset.univ.filter (HasBoundedCycles c K' :
            Equiv.Perm {x : α // x ∉ absorbedSet B b} → Prop),
        ∏ x : {x : α // x ∉ absorbedSet B b}, A x.1 (τ x).1) =
      ∑ τ ∈ ExtNZ, ∏ x : {x : α // x ∉ absorbedSet B b}, A x.1 (τ x).1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun τ hτ hnot => ?_
    have hex : ∃ x : {x : α // x ∉ absorbedSet B b}, A x.1 (τ x).1 = 0 := by
      by_contra hall; push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨hτ, hall⟩)
    obtain ⟨x₀, hx₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) hx₀
  rw [hRHS_nz]
  -- Expand `(∏ i, if b i then 4 else -2) * ∑ τ ∈ ExtNZ, ...` as a sum over `(ch, τ)`.
  have hprod_choices : (∏ i : Fin M, if b i then (4 : R) else (-2 : R)) =
      ∑ ch : (i : Fin M) → Choice i, ∏ i : Fin M, if b i then (1 : R) else (-1 : R) := by
    rw [← Fintype.prod_sum (fun (i : Fin M) (_ : Choice i) => if b i then (1 : R) else (-1 : R))]
    exact Finset.prod_congr rfl fun i _ => (hsum_choice i).symm
  rw [hprod_choices, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [show (∑ ch : (i : Fin M) → Choice i, ∑ τ ∈ ExtNZ,
      (∏ i : Fin M, if b i then (1 : R) else (-1 : R)) *
        ∏ x : {x : α // x ∉ absorbedSet B b}, A x.1 (τ x).1) =
    ∑ p : ((i : Fin M) → Choice i) × {τ // τ ∈ ExtNZ},
      (∏ i : Fin M, if b i then (1 : R) else (-1 : R)) *
        ∏ x : {x : α // x ∉ absorbedSet B b}, A x.1 (p.2.1 x).1 from by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ch _ => (Finset.sum_coe_sort ExtNZ _).symm]
  -- Construct the global permutation `glue ch τ : Equiv.Perm α`.
  have habs_eq : absorbedSet B b = Finset.univ.biUnion dom := rfl
  let glue (ch : (i : Fin M) → Choice i)
      (τ : Equiv.Perm {x : α // x ∉ absorbedSet B b}) : Equiv.Perm α :=
    let f : α → α := fun x =>
      if hx : x ∈ absorbedSet B b then
        let i := Classical.choose (Finset.mem_biUnion.mp hx)
        blockPerm i (ch i) x
      else (τ ⟨x, hx⟩).1
    let g : α → α := fun x =>
      if hx : x ∈ absorbedSet B b then
        let i := Classical.choose (Finset.mem_biUnion.mp hx)
        (blockPerm i (ch i)).symm x
      else (τ.symm ⟨x, hx⟩).1
    have hmem_uniq : ∀ (x : α) (i j : Fin M), x ∈ dom i → x ∈ dom j → i = j :=
      fun x i j hi hj => by
        by_contra hne; exact Finset.disjoint_left.mp (hdom_disj i j hne) hi hj
    have hbp_symm_inside : ∀ (i : Fin M) (x : α),
        x ∈ dom i → (blockPerm i (ch i)).symm x ∈ dom i := by
      intro i x hx
      by_contra hnot
      have := hbp_outside i (ch i) _ hnot
      rw [Equiv.apply_symm_apply] at this
      exact hnot (this ▸ hx)
    have hf_dom : ∀ (i : Fin M) (x : α), x ∈ dom i → f x = blockPerm i (ch i) x := by
      intro i x hxi
      have hx : x ∈ absorbedSet B b := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩
      dsimp only [f]; simp only [hx, ↓reduceDIte]
      set j := Classical.choose (Finset.mem_biUnion.mp hx)
      have hxj : x ∈ dom j := (Classical.choose_spec (Finset.mem_biUnion.mp hx)).2
      rw [hmem_uniq x j i hxj hxi]
    have hg_dom : ∀ (i : Fin M) (x : α), x ∈ dom i → g x = (blockPerm i (ch i)).symm x := by
      intro i x hxi
      have hx : x ∈ absorbedSet B b := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩
      dsimp only [g]; simp only [hx, ↓reduceDIte]
      set j := Classical.choose (Finset.mem_biUnion.mp hx)
      have hxj : x ∈ dom j := (Classical.choose_spec (Finset.mem_biUnion.mp hx)).2
      rw [hmem_uniq x j i hxj hxi]
    have hf_ext : ∀ (x : α) (hx : x ∉ absorbedSet B b), f x = (τ ⟨x, hx⟩).1 := fun x hx => by
      dsimp only [f]; simp [hx]
    have hg_ext : ∀ (x : α) (hx : x ∉ absorbedSet B b), g x = (τ.symm ⟨x, hx⟩).1 := fun x hx => by
      dsimp only [g]; simp [hx]
    have hfg : Function.LeftInverse g f ∧ Function.RightInverse g f := by
      constructor
      · intro x
        by_cases hx : x ∈ absorbedSet B b
        · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
          rw [hf_dom i x hxi, hg_dom i _ (hbp_inside i (ch i) x hxi), Equiv.symm_apply_apply]
        · rw [hf_ext x hx, hg_ext _ (τ ⟨x, hx⟩).2]
          exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
      · intro x
        by_cases hx : x ∈ absorbedSet B b
        · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
          rw [hg_dom i x hxi, hf_dom i _ (hbp_symm_inside i x hxi), Equiv.apply_symm_apply]
        · rw [hg_ext x hx, hf_ext _ (τ.symm ⟨x, hx⟩).2]
          exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩)
    ⟨f, g, hfg.1, hfg.2⟩
  have hglue_dom : ∀ (ch : (i : Fin M) → Choice i)
      (τ : Equiv.Perm {x : α // x ∉ absorbedSet B b}) (i : Fin M) (x : α),
      x ∈ dom i → glue ch τ x = blockPerm i (ch i) x := by
    intro ch τ i x hxi
    have hx : x ∈ absorbedSet B b := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩
    dsimp only [glue, Equiv.coe_fn_mk]
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    set j := Classical.choose (Finset.mem_biUnion.mp hx)
    have hxj : x ∈ dom j := (Classical.choose_spec (Finset.mem_biUnion.mp hx)).2
    have hij : j = i := by
      by_contra hne; exact Finset.disjoint_left.mp (hdom_disj j i hne) hxj hxi
    rw [hij]
  have hglue_ext : ∀ (ch : (i : Fin M) → Choice i)
      (τ : Equiv.Perm {x : α // x ∉ absorbedSet B b}) (x : α) (hx : x ∉ absorbedSet B b),
      glue ch τ x = (τ ⟨x, hx⟩).1 := fun ch τ x hx => by
    dsimp only [glue]; simp [hx]
  have hdom_card_le : ∀ i : Fin M, (dom i).card ≤ 4 := fun i => by
    dsimp only [dom]; split_ifs
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    · exact (Finset.card_insert_le _ _).trans (by simp)
  -- Bijection between `NZGood.filter (openBits · = b)` and `((i : Fin M) → Choice i) × ExtNZ`.
  symm
  refine Finset.sum_bij (fun p _ => glue p.1 p.2.1) ?_ ?_ ?_ ?_
  · rintro ⟨ch, ⟨τ, hτ⟩⟩ _
    obtain ⟨hτ_cyc, hτ_nz⟩ := Finset.mem_filter.mp hτ
    have hτ_hb : HasBoundedCycles c K' τ := (Finset.mem_filter.mp hτ_cyc).2
    have hS_inv : ∀ x, glue ch τ x ∈ absorbedSet B b ↔ x ∈ absorbedSet B b := by
      intro x
      by_cases hx : x ∈ absorbedSet B b
      · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
        rw [hglue_dom ch τ i x hxi]
        exact ⟨fun _ => hx, fun _ =>
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hbp_inside i (ch i) x hxi⟩⟩
      · rw [hglue_ext ch τ x hx]
        exact ⟨fun h => absurd h (τ ⟨x, hx⟩).2, fun h => absurd h hx⟩
    have hScyc : ∀ x ∈ absorbedSet B b, cycleLen (glue ch τ) x ≤ c := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      have hdom_inv : ∀ y ∈ dom i, glue ch τ y ∈ dom i := fun y hy => by
        rw [hglue_dom ch τ i y hy]; exact hbp_inside i (ch i) y hy
      exact (cycleLen_le_card_of_invariant hdom_inv hxi).trans ((hdom_card_le i).trans hc4)
    have hsub_eq : (glue ch τ).subtypePerm (p := fun x => x ∉ absorbedSet B b)
        (fun x => not_iff_not.mpr (hS_inv x)) = τ := by
      ext ⟨x, hx⟩; exact hglue_ext ch τ x hx
    have hhb : HasBoundedCycles c K' (glue ch τ) := by
      rw [hasBoundedCycles_subtypePerm_compl hS_inv hck hScyc, hsub_eq]
      exact hτ_hb
    have hgood : ∀ i : Fin M, GoodAtBlock (B i) (glue ch τ) := fun i => by
      have hu : (B i).u ∈ dom i := by dsimp only [dom]; split_ifs <;> simp
      have hv : (B i).v ∈ dom i := by dsimp only [dom]; split_ifs <;> simp
      rw [GoodAtBlock, hglue_dom ch τ i _ hu, hglue_dom ch τ i _ hv]
      dsimp only [blockPerm]
      rcases (by cases b i <;> simp : b i = false ∨ b i = true) with hbi | hbi
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
        cases (ch i).1 <;> simp
      · simp only [hbi, ↓reduceIte, openBlockPerm_u, openBlockPerm_v]
        cases (ch i).1 <;> simp [(B i).hpu, (B i).hpv, (B i).hqu, (B i).hqv]
    have hob : openBits (glue ch τ) = b := by
      funext i
      have hu : (B i).u ∈ dom i := by dsimp only [dom]; split_ifs <;> simp
      dsimp only [openBits]
      rw [hglue_dom ch τ i _ hu]
      dsimp only [blockPerm]
      rcases (by cases b i <;> simp : b i = false ∨ b i = true) with hbi | hbi
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
        cases (ch i).1 <;> simp
      · simp only [hbi, ↓reduceIte, openBlockPerm_u]
        cases (ch i).1 <;> simp [(B i).hpu, (B i).hpv, (B i).hqu, (B i).hqv]
    have hnz : ∀ x : α, A x (glue ch τ x) ≠ 0 := by
      intro x
      by_cases hx : x ∈ absorbedSet B b
      · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
        rw [hglue_dom ch τ i x hxi]
        have hprod := hbp_weight i (ch i)
        intro h0
        have hprod0 := Finset.prod_eq_zero (f := fun y => A y (blockPerm i (ch i) y)) hxi h0
        rw [hprod] at hprod0
        have hne : (1 : R) ≠ 0 := one_ne_zero
        split_ifs at hprod0
        · exact hne hprod0
        · exact neg_ne_zero.mpr hne hprod0
      · rw [hglue_ext ch τ x hx]; exact hτ_nz ⟨x, hx⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhb⟩, hgood, hnz⟩, hob⟩
  · rintro ⟨ch₁, ⟨τ₁, hτ₁⟩⟩ _ ⟨ch₂, ⟨τ₂, hτ₂⟩⟩ _ hEq
    have hτ_eq : τ₁ = τ₂ := by
      ext ⟨x, hx⟩
      have := Equiv.congr_fun hEq x
      rwa [hglue_ext ch₁ τ₁ x hx, hglue_ext ch₂ τ₂ x hx] at this
    have hch_eq : ch₁ = ch₂ := by
      funext i
      have hu_mem : (B i).u ∈ dom i := by dsimp only [dom]; split_ifs <;> simp
      have hu_eq := Equiv.congr_fun hEq (B i).u
      rw [hglue_dom ch₁ τ₁ i _ hu_mem, hglue_dom ch₂ τ₂ i _ hu_mem] at hu_eq
      dsimp only [blockPerm] at hu_eq
      rcases (by cases b i <;> simp : b i = false ∨ b i = true) with hbi | hbi
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hu_eq
        have hc1 : (ch₁ i).1 = (ch₂ i).1 := by
          cases h1 : (ch₁ i).1 <;> cases h2 : (ch₂ i).1
          · rfl
          · simp [h1, h2, (B i).huv] at hu_eq
          · simp [h1, h2, (B i).huv.symm] at hu_eq
          · rfl
        have hc2 : (ch₁ i).2 = (ch₂ i).2 := by
          apply Fin.ext
          have hlt1 : (ch₁ i).2.val < 1 := by simpa [hbi] using (ch₁ i).2.isLt
          have hlt2 : (ch₂ i).2.val < 1 := by simpa [hbi] using (ch₂ i).2.isLt
          omega
        exact Prod.ext hc1 hc2
      · simp only [hbi, ↓reduceIte, openBlockPerm_u] at hu_eq
        have hp_mem : (B i).p ∈ dom i := by simp [dom, hbi]
        have hp_eq := Equiv.congr_fun hEq (B i).p
        rw [hglue_dom ch₁ τ₁ i _ hp_mem, hglue_dom ch₂ τ₂ i _ hp_mem] at hp_eq
        dsimp only [blockPerm] at hp_eq
        simp only [hbi, ↓reduceIte, openBlockPerm_p] at hp_eq
        have hc1 : (ch₁ i).1 = (ch₂ i).1 := by
          cases h1 : (ch₁ i).1 <;> cases h2 : (ch₂ i).1
          · rfl
          · simp [h1, h2, (B i).hpq] at hu_eq
          · simp [h1, h2, (B i).hpq.symm] at hu_eq
          · rfl
        have hc2 : (ch₁ i).2 = (ch₂ i).2 := by
          apply Fin.ext
          have hlt1 : (ch₁ i).2.val < 2 := by simpa [hbi] using (ch₁ i).2.isLt
          have hlt2 : (ch₂ i).2.val < 2 := by simpa [hbi] using (ch₂ i).2.isLt
          by_cases h1 : (ch₁ i).2.val = 1 <;> by_cases h2 : (ch₂ i).2.val = 1
          · omega
          · simp [h1, h2, (B i).huv.symm] at hp_eq
          · simp [h1, h2, (B i).huv] at hp_eq
          · omega
        exact Prod.ext hc1 hc2
    exact Prod.ext hch_eq (Subtype.ext hτ_eq)
  · intro σ hσ
    obtain ⟨hσNZ, hob⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hσ_hbM, hgood, hnz⟩ := Finset.mem_filter.mp hσNZ
    have hσ_hb : HasBoundedCycles c K' σ := (Finset.mem_filter.mp hσ_hbM).2
    let ch : (i : Fin M) → Choice i := fun i =>
      if hbi : b i = true then
        (decide (σ (B i).u = (B i).q),
          ⟨if σ (B i).p = (B i).v then 1 else 0, by simp [hbi]; split_ifs <;> omega⟩)
      else
        (decide (σ (B i).u = (B i).v), ⟨0, by simp [hbi]⟩)
    have hσ_dom : ∀ (i : Fin M) (x : α), x ∈ dom i → σ x = blockPerm i (ch i) x := by
      intro i x hxi
      have hbi_eq : openBits σ i = b i := congrFun hob i
      dsimp only [dom, blockPerm, ch] at hxi ⊢
      rcases (by cases b i <;> simp : b i = false ∨ b i = true) with hbi | hbi
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hxi ⊢
        rcases hclosed_map hσNZ i (hbi_eq.trans hbi) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxi <;>
          rcases hxi with rfl | rfl <;>
          simp [hu, hv, (B i).huv]
      · simp only [hbi, ↓reduceIte, ↓reduceDIte] at hxi ⊢
        have h1 := (B i).huv; have h2 := (B i).hpq
        rcases hopen_uv_out hσNZ i (hbi_eq.trans hbi) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          rcases hopen_pq_in hσNZ i (hbi_eq.trans hbi) with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxi <;>
          rcases hxi with rfl | rfl | rfl | rfl <;>
          simp [openBlockPerm_u, openBlockPerm_v, openBlockPerm_p, openBlockPerm_q,
            hu, hv, hp, hq, h1, h2]
    have hS_inv : ∀ x, σ x ∈ absorbedSet B b ↔ x ∈ absorbedSet B b := by
      intro x
      have hfwd : ∀ y, y ∈ absorbedSet B b → σ y ∈ absorbedSet B b := fun y hy => by
        obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hy
        rw [hσ_dom i y hyi]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hbp_inside i (ch i) y hyi⟩
      have himg : Finset.image σ (absorbedSet B b) = absorbedSet B b :=
        Finset.eq_of_subset_of_card_le
          (fun z hz => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact hfwd y hy)
          (by rw [Finset.card_image_of_injective _ σ.injective])
      constructor
      · intro h; rw [← himg] at h; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
        exact σ.injective hyx ▸ hy
      · exact hfwd x
    have hScyc : ∀ x ∈ absorbedSet B b, cycleLen σ x ≤ c := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      have hdom_inv : ∀ y ∈ dom i, σ y ∈ dom i := fun y hy => by
        rw [hσ_dom i y hy]; exact hbp_inside i (ch i) y hy
      exact (cycleLen_le_card_of_invariant hdom_inv hxi).trans ((hdom_card_le i).trans hc4)
    let τ : Equiv.Perm {x : α // x ∉ absorbedSet B b} :=
      σ.subtypePerm (p := fun x => x ∉ absorbedSet B b) (fun x => not_iff_not.mpr (hS_inv x))
    have hτ_mem : τ ∈ ExtNZ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun x => hnz x.1⟩
      exact (hasBoundedCycles_subtypePerm_compl hS_inv hck hScyc).mp hσ_hb
    refine ⟨(ch, ⟨τ, hτ_mem⟩), Finset.mem_univ _, ?_⟩
    ext x
    by_cases hx : x ∈ absorbedSet B b
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      rw [hglue_dom ch τ i x hxi, hσ_dom i x hxi]
    · rw [hglue_ext ch τ x hx]; rfl
  · rintro ⟨ch, ⟨τ, hτ⟩⟩ _
    have hsplit_all : (∏ x : α, A x (glue ch τ x)) =
        (∏ x ∈ absorbedSet B b, A x (glue ch τ x)) *
          (∏ x ∈ (Finset.univ.filter fun x : α => x ∉ absorbedSet B b), A x (glue ch τ x)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => x ∈ absorbedSet B b)]
      congr 1
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext x; simp
    rw [hsplit_all]
    congr 1
    · rw [habs_eq, Finset.prod_biUnion (fun i _ j _ hij => hdom_disj i j hij)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcongr : (∏ x ∈ dom i, A x (glue ch τ x)) = ∏ x ∈ dom i, A x (blockPerm i (ch i) x) :=
        Finset.prod_congr rfl fun x hxi => by rw [hglue_dom ch τ i x hxi]
      rw [hcongr, hbp_weight i (ch i)]
    · refine Finset.prod_bij (fun x _ => x.1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => by rw [hglue_ext ch τ x.1 x.2])

end CouplerBlocks

end Papers.lipics_ipec_2019_3
