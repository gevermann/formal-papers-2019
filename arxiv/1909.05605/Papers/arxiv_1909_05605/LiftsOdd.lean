module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myunghyun Jung, Donggyun Kim, "Dynamic
   Structures of Monomials on $p$-adic Integers for Small Primes $p$", arXiv:1909.05605,
   https://arxiv.org/abs/1909.05605. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_1909_05605.Cycles

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Cycle Lift Behavior and Splitting Classification for $p \ge 3$

This module formalizes under standard Lean axioms Section 2.2 of Myunghyun Jung and Donggyun
Kim, *Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$*
(`arXiv:1909.05605`), for $f \in \mathbb{Z}_p[X]$ with $p \ge 3$:

1. **Affine-step fiber dynamics and minimality**: `dvd_iterate_mul_add_pow_mul_sub`,
   `cycleMultiplier_mul`, and `isMinimalSubset_of_growsForeverFromLevel`.
2. **One-step lift classification (Proposition 2.5)**: `isLiftOfCycle_cycleLiftSet_of_growsAtLevel`,
   `growsAtLevel_cycleLiftSet`, `growsForeverFromLevel_of_growsAtLevel`,
   `isMinimalSubset_of_growsAtLevel`, `lifts_of_splitsAtLevel`, `lifts_of_growsTailsAtLevel`,
   `cycleMultiplierMod`, and `lifts_of_partiallySplitsAtLevel`.
3. **Multi-level lifts of splitting cycles (Proposition 2.6)**: constancy of `cycleValA` and
   `cycleValB` (`existsUnique_cycleValB_eq_of_lt`, `existsUnique_cycleValA_eq_of_le`,
   `forall_le_cycleValA_and_cycleValB_of_exists`) and the three splitting regimes
   (`splitsAtLevel_case_valB_lt_valA`, `splitsAtLevel_case_valA_le_valB`,
   `splitsAtLevel_case_level_le` plus their `_of_exists` wrappers).

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. Affine-Step Fiber Action, Lift Factorization, and Minimality -/

section FiberAndAffineStep

private lemma castHom_pow_comp_apply {p l₁ l₂ l₃ : ℕ} [Fact p.Prime]
    (h12 : l₁ ≤ l₂) (h23 : l₂ ≤ l₃) (z : ZMod (p ^ l₃)) :
    ZMod.castHom (pow_dvd_pow p h12) (ZMod (p ^ l₁))
      (ZMod.castHom (pow_dvd_pow p h23) (ZMod (p ^ l₂)) z) =
      ZMod.castHom (pow_dvd_pow p (h12.trans h23)) (ZMod (p ^ l₁)) z := by
  rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) l₃) z with ⟨x, rfl⟩
  simp only [ZMod.castHom_apply, PadicInt.cast_toZModPow l₂ l₃ h23,
    PadicInt.cast_toZModPow l₁ l₂ h12, PadicInt.cast_toZModPow l₁ l₃ (h12.trans h23)]

/-- Disjointness of residue-level subsets implies disjointness of their $p$-adic cylinders. -/
theorem disjoint_cycleCylinder_of_disjoint {p : ℕ} [Fact p.Prime] {l : ℕ}
    {τ₁ τ₂ : Finset (ZMod (p ^ l))} (hdisj : Disjoint τ₁ τ₂) :
    Disjoint (cycleCylinder l τ₁) (cycleCylinder l τ₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Finset.disjoint_left.mp hdisj hx₁ hx₂

private lemma biUnion_cycleCylinder_eq {p : ℕ} [Fact p.Prime] {l : ℕ}
    {L : Finset (Finset (ZMod (p ^ l)))} :
    cycleCylinder l (L.biUnion id) = ⋃ τ ∈ L, cycleCylinder l τ := by
  ext x; simp only [mem_cycleCylinder_iff, Finset.mem_biUnion, id_eq, Set.mem_iUnion, exists_prop]

private lemma mem_cycleCylinder_natCast_val {p : ℕ} [Fact p.Prime] {l : ℕ}
    {σ : Finset (ZMod (p ^ l))} {a : ZMod (p ^ l)} (ha : a ∈ σ) :
    (a.val : ℤ_[p]) ∈ cycleCylinder l σ := by
  rw [mem_cycleCylinder_iff, map_natCast, ZMod.natCast_zmod_val]; exact ha

/-- Iterated first-order Taylor expansion along multiples of the cycle period $k$: for every
$x \in \mathbb{X}_\sigma$, $z \in \mathbb{Z}_p$, and $i \in \mathbb{N}$,
$f^{[ik]}(x + p^l z) \equiv x + p^l \Phi_{a_l(x), b_l(x)}^{[i]}(z) \pmod{p^{2l}}$. -/
theorem dvd_iterate_mul_add_pow_mul_sub {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (z : ℤ_[p]) (i : ℕ) :
    (p : ℤ_[p]) ^ (2 * l) ∣
      (fun y ↦ f.eval y)^[i * k] (x + (p : ℤ_[p]) ^ l * z) -
        (x + (p : ℤ_[p]) ^ l *
          (Polynomial.affineStep (cycleMultiplier f k x) (cycleShift f l k x))^[i] z) := by
  let g : ℤ_[p] → ℤ_[p] := fun y ↦ f.eval y
  let α := cycleMultiplier f k x; let β := cycleShift f l k x
  induction i with | zero => simp | succ i ih =>
    rcases ih with ⟨w, hw⟩; let zi := (Polynomial.affineStep α β)^[i] z
    have hp2 : (p : ℤ_[p]) ^ (2 * l) = (p : ℤ_[p]) ^ l * (p : ℤ_[p]) ^ l := by
      rw [two_mul, pow_add]
    have hstep_eq : g^[i * k] (x + (p : ℤ_[p]) ^ l * z) =
        x + (p : ℤ_[p]) ^ l * (zi + (p : ℤ_[p]) ^ l * w) := (by linear_combination hw + hp2 * w)
    rcases dvd_iterate_add_pow_mul_sub hσ hx (zi + (p : ℤ_[p]) ^ l * w) with ⟨u, hu⟩
    rw [show (i + 1) * k = k + i * k by ring, Function.iterate_add_apply, hstep_eq]
    have hdiff : (x + (p : ℤ_[p]) ^ l *
          (cycleShift f l k x + cycleMultiplier f k x * (zi + (p : ℤ_[p]) ^ l * w))) -
        (x + (p : ℤ_[p]) ^ l * (Polynomial.affineStep α β)^[i + 1] z) =
        (p : ℤ_[p]) ^ (2 * l) * (α * w) := by
      rw [Function.iterate_succ_apply', Polynomial.affineStep_apply, two_mul, pow_add]
      dsimp only [α, β, zi]; ring
    exact ⟨u + α * w, by linear_combination hu + hdiff⟩

/-- Multiplicative block formula for the cycle multiplier along multiples of $k$:
$a_{mk}(x) = \prod_{j=0}^{m-1} a_k(f^{[jk]}(x))$. -/
theorem cycleMultiplier_mul {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (m k : ℕ) (x : ℤ_[p]) :
    cycleMultiplier f (m * k) x =
      ∏ j ∈ Finset.range m, cycleMultiplier f k ((fun y ↦ f.eval y)^[j * k] x) := by
  rw [cycleMultiplier_eq_eval_derivative_polyIterate, mul_comm m k, Polynomial.polyIterate_mul,
    Polynomial.eval_derivative_polyIterate]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← cycleMultiplier_eq_eval_derivative_polyIterate, show (fun y ↦ (f.polyIterate k).eval y) =
    (fun y ↦ f.eval y)^[k] from funext fun y ↦ Polynomial.eval_polyIterate f k y,
    ← Function.iterate_mul, mul_comm]

private def fiberLift {p : ℕ} (l : ℕ) (a : ZMod (p ^ l))
    (t : ZMod p) : ZMod (p ^ (l + 1)) :=
  ((a.val + p ^ l * t.val : ℕ) : ZMod (p ^ (l + 1)))

private lemma toZModPow_add_pow_mul_eq_fiberLift {p : ℕ} [Fact p.Prime] (l : ℕ)
    (a : ZMod (p ^ l)) (z : ℤ_[p]) :
    PadicInt.toZModPow (l + 1) ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ l * z) =
      fiberLift l a (PadicInt.toZMod z) := by
  have h1 : fiberLift l a (PadicInt.toZMod z) = PadicInt.toZModPow (l + 1)
      ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ l * ((PadicInt.toZMod z).val : ℤ_[p])) := by
    simp only [fiberLift, map_add, map_mul, map_pow, map_natCast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow]
  rw [h1, PadicInt.toZModPow_eq_iff_dvd_sub, show ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ l *
      ((PadicInt.toZMod z).val : ℤ_[p])) - ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ l * z) =
      (p : ℤ_[p]) ^ l * (((PadicInt.toZMod z).val : ℤ_[p]) - z) by ring, pow_succ]
  exact mul_dvd_mul_left _ (by rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_natCast,
    ZMod.natCast_zmod_val, sub_self])

private lemma castHom_fiberLift {p : ℕ} [Fact p.Prime] (l : ℕ) (a : ZMod (p ^ l)) (t : ZMod p) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) (fiberLift l a t) = a := by
  rw [show fiberLift l a t = PadicInt.toZModPow (l + 1) ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ l *
      (t.val : ℤ_[p])) by rw [toZModPow_add_pow_mul_eq_fiberLift, map_natCast,
        ZMod.natCast_zmod_val],
    ZMod.castHom_apply, PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l), map_add, map_mul,
    (PadicInt.toZModPow_eq_zero_iff_dvd l _).mpr dvd_rfl, zero_mul, add_zero, map_natCast,
    ZMod.natCast_zmod_val]

private lemma fiberLift_injective {p : ℕ} [Fact p.Prime] (l : ℕ) (a : ZMod (p ^ l)) :
    Function.Injective (fiberLift l a) := fun t₁ t₂ h ↦ by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpl_pos : 0 < p ^ l := pow_pos hp_pos l
  have : NeZero (p ^ l) := ⟨hpl_pos.ne'⟩; have : NeZero (p ^ (l + 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  have hlt : ∀ t : ZMod p, a.val + p ^ l * t.val < p ^ (l + 1) := fun t ↦
    calc a.val + p ^ l * t.val < p ^ l + p ^ l * t.val := Nat.add_lt_add_right (ZMod.val_lt a) _
      _ = p ^ l * (t.val + 1) := by ring
      _ ≤ p ^ l * p := Nat.mul_le_mul_left (p ^ l) (ZMod.val_lt t)
      _ = p ^ (l + 1) := (pow_succ p l).symm
  have hv := congrArg ZMod.val h; simp only [fiberLift] at hv
  rw [ZMod.val_natCast_of_lt (hlt t₁), ZMod.val_natCast_of_lt (hlt t₂)] at hv
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hpl_pos (Nat.add_left_cancel hv))

private lemma exists_fiberLift_of_castHom_eq {p : ℕ} [Fact p.Prime] {l : ℕ} {a : ZMod (p ^ l)}
    {y : ZMod (p ^ (l + 1))}
    (hy : ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y = a) :
    ∃ t : ZMod p, y = fiberLift l a t := by
  rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) (l + 1)) y with ⟨x, rfl⟩
  have hdvd : (p : ℤ_[p]) ^ l ∣ x - (a.val : ℤ_[p]) := by
    rw [← PadicInt.toZModPow_eq_iff_dvd_sub, map_natCast, ZMod.natCast_zmod_val, ← hy,
      ZMod.castHom_apply, PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l)]
  rcases hdvd with ⟨z, hz⟩
  exact ⟨PadicInt.toZMod z, by rw [eq_add_of_sub_eq' hz, toZModPow_add_pow_mul_eq_fiberLift]⟩

private lemma toZMod_affineStep_iterate {p : ℕ} [Fact p.Prime] (α₀ β₀ : ℤ_[p]) (i : ℕ)
    (z : ℤ_[p]) :
    PadicInt.toZMod ((Polynomial.affineStep α₀ β₀)^[i] z) =
      (Polynomial.affineStep (PadicInt.toZMod α₀) (PadicInt.toZMod β₀))^[i]
        (PadicInt.toZMod z) := by
  rw [Polynomial.affineStep_iterate, Polynomial.affineStep_iterate]
  simp only [map_add, map_mul, map_pow, map_sum]

private lemma evalModPow_iterate_mul_fiberLift {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {a : ZMod (p ^ l)} (ha : a ∈ σ)
    (t : ZMod p) (i : ℕ) :
    (evalModPow f (l + 1))^[i * k] (fiberLift l a t) =
      fiberLift l a ((Polynomial.affineStep
        (PadicInt.toZMod (cycleMultiplier f k (a.val : ℤ_[p])))
        (PadicInt.toZMod (cycleShift f l k (a.val : ℤ_[p]))))^[i] t) := by
  rw [show fiberLift l a t = PadicInt.toZModPow (l + 1) ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ l *
        (t.val : ℤ_[p])) by rw [toZModPow_add_pow_mul_eq_fiberLift, map_natCast,
          ZMod.natCast_zmod_val],
    evalModPow_iterate_toZModPow]
  have hdvd : (p : ℤ_[p]) ^ (l + 1) ∣
      (fun y ↦ f.eval y)^[i * k] ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ l * (t.val : ℤ_[p])) -
        ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ l *
          (Polynomial.affineStep (cycleMultiplier f k (a.val : ℤ_[p]))
            (cycleShift f l k (a.val : ℤ_[p])))^[i] (t.val : ℤ_[p])) :=
    (pow_dvd_pow (p : ℤ_[p]) (by have := hσ.one_le_level; omega : l + 1 ≤ 2 * l)).trans
      (dvd_iterate_mul_add_pow_mul_sub hσ (mem_cycleCylinder_natCast_val ha) (t.val : ℤ_[p]) i)
  rw [← (PadicInt.toZModPow_eq_iff_dvd_sub (l + 1)).mpr hdvd, toZModPow_add_pow_mul_eq_fiberLift,
    toZMod_affineStep_iterate, map_natCast, ZMod.natCast_zmod_val]

private lemma dvd_minimalPeriod_of_mem_cycleLiftSet {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ)
    {y : ZMod (p ^ (l + 1))} (hy : y ∈ cycleLiftSet l σ) :
    k ∣ Function.minimalPeriod (evalModPow f (l + 1)) y :=
  (hσ.minimalPeriod_eq (mem_cycleLiftSet_iff.mp hy)) ▸ Function.IsPeriodicPt.minimalPeriod_dvd
    (by change (evalModPow f l)^[_] _ = _
        rw [← castHom_evalModPow_iterate f (Nat.le_succ l), Function.iterate_minimalPeriod])

private lemma cyclePartition_of_forall_minimalPeriod {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) {S : Finset (ZMod (p ^ m))}
    (hmaps : Set.MapsTo (evalModPow f m) (S : Set (ZMod (p ^ m))) (S : Set (ZMod (p ^ m))))
    (hmin : ∀ y ∈ S, Function.minimalPeriod (evalModPow f m) y = d) :
    ∃ L : Finset (Finset (ZMod (p ^ m))), L.card * d = S.card ∧
      (L : Set (Finset (ZMod (p ^ m)))).PairwiseDisjoint id ∧
      (∀ τ ∈ L, τ ⊆ S ∧ IsCycleAtLevel f m d τ) ∧ S = L.biUnion id ∧
      (∀ k' τ, τ ⊆ S → IsCycleAtLevel f m k' τ → k' = d ∧ τ ∈ L) := by
  classical
  let orb : ZMod (p ^ m) → Finset (ZMod (p ^ m)) := fun y ↦
    (Finset.range d).image (fun j ↦ (evalModPow f m)^[j] y)
  let L : Finset (Finset (ZMod (p ^ m))) := S.image orb
  have hL_prop : ∀ τ ∈ L, τ ⊆ S ∧ IsCycleAtLevel f m d τ := fun τ hτ ↦ by
    rcases Finset.mem_image.mp hτ with ⟨y, hy, rfl⟩
    exact ⟨fun z hz ↦ by rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact hmaps.iterate j hy,
      isCycleAtLevel_of_minimalPeriod hm hd (hmin y hy)⟩
  have hL_disj : (L : Set (Finset (ZMod (p ^ m)))).PairwiseDisjoint id := fun τ₁ h₁ τ₂ h₂ hne ↦
    (hL_prop τ₁ h₁).2.eq_or_disjoint (hL_prop τ₂ h₂).2 |>.elim
      (fun ⟨heq, _⟩ ↦ False.elim (hne heq)) id
  have hbi : S = L.biUnion id := Finset.Subset.antisymm
    (fun y hy ↦ Finset.mem_biUnion.mpr ⟨orb y, Finset.mem_image_of_mem orb hy,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd, rfl⟩⟩)
    (Finset.biUnion_subset.mpr fun τ hτ ↦ (hL_prop τ hτ).1)
  have hcard : L.card * d = S.card := by
    rw [hbi, Finset.card_biUnion (fun τ₁ h₁ τ₂ h₂ hne ↦ hL_disj h₁ h₂ hne)]; simp only [id_eq]
    rw [Finset.sum_congr rfl fun τ hτ ↦ (hL_prop τ hτ).2.card_eq, Finset.sum_const, smul_eq_mul]
  have hchar : ∀ k' τ, τ ⊆ S → IsCycleAtLevel f m k' τ → k' = d ∧ τ ∈ L := fun k' τ hτS hτcyc ↦ by
    rcases hτcyc.nonempty with ⟨y, hyτ⟩
    have hy_orb : y ∈ orb y := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd, rfl⟩
    have horb_mem : orb y ∈ L := Finset.mem_image_of_mem orb (hτS hyτ)
    exact hτcyc.eq_or_disjoint (hL_prop (orb y) horb_mem).2 |>.elim
      (fun ⟨heq, hk'⟩ ↦ ⟨hk', heq ▸ horb_mem⟩)
      fun hdisj ↦ False.elim (Finset.disjoint_left.mp hdisj hyτ hy_orb)
  exact ⟨L, hcard, hL_disj, hL_prop, hbi, hchar⟩

private lemma isLiftAtLevel_factor {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l₁ l₂ l₃ k₁ k₃ : ℕ} {σ : Finset (ZMod (p ^ l₁))} {ρ : Finset (ZMod (p ^ l₃))}
    (hσ : IsCycleAtLevel f l₁ k₁ σ) (h13 : IsLiftAtLevel f l₁ l₃ σ k₃ ρ)
    (h12 : l₁ ≤ l₂) (h23 : l₂ ≤ l₃) :
    let π₂₃ := ZMod.castHom (pow_dvd_pow p h23) (ZMod (p ^ l₂))
    let τ := ρ.image π₂₃
    ∃ k₂ : ℕ, IsLiftAtLevel f l₁ l₂ σ k₂ τ ∧ IsLiftAtLevel f l₂ l₃ τ k₃ ρ ∧
      k₁ ∣ k₂ ∧ k₂ ∣ k₃ := by
  intro π₂₃ τ; rcases h13 with ⟨_, hρ_cyc, hρ_im⟩; rcases hρ_cyc.nonempty with ⟨y, hyρ⟩
  rcases hρ_cyc.forall_mem y hyρ with ⟨hyk₃, -, hρ_eq⟩
  let y₂ := π₂₃ y; let k₂ := Function.minimalPeriod (evalModPow f l₂) y₂
  have hper_y₂ : Function.IsPeriodicPt (evalModPow f l₂) k₃ y₂ := by
    change (evalModPow f l₂)^[k₃] y₂ = y₂; rw [← castHom_evalModPow_iterate f h23 k₃ y, hyk₃]
  have hk₂_pos : 1 ≤ k₂ := hper_y₂.minimalPeriod_pos hρ_cyc.one_le_length
  have hk₂_dvd : k₂ ∣ k₃ := hper_y₂.minimalPeriod_dvd
  have hk₂_le : k₂ ≤ k₃ := Nat.le_of_dvd hρ_cyc.one_le_length hk₂_dvd
  have hτ_eq : τ = (Finset.range k₂).image (fun j ↦ (evalModPow f l₂)^[j] y₂) := by
    refine Finset.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rcases Finset.mem_image.mp hz with ⟨w, hwρ, rfl⟩
      rcases Finset.mem_image.mp (hρ_eq ▸ hwρ) with ⟨j, _, rfl⟩
      have hper_k₂ : Function.IsPeriodicPt (evalModPow f l₂) k₂ y₂ :=
        Function.iterate_minimalPeriod
      rw [castHom_evalModPow_iterate f h23 j y, ← hper_k₂.iterate_mod_apply j]
      exact Finset.mem_image.mpr ⟨j % k₂, Finset.mem_range.mpr (Nat.mod_lt j hk₂_pos), rfl⟩
    · rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩; rw [Finset.mem_range] at hj
      refine Finset.mem_image.mpr ⟨(evalModPow f l₃)^[j] y, ?_,
        castHom_evalModPow_iterate f h23 j y⟩
      rw [hρ_eq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le hj hk₂_le), rfl⟩
  have hτ_cyc : IsCycleAtLevel f l₂ k₂ τ := by
    rw [hτ_eq]; exact isCycleAtLevel_of_minimalPeriod (hσ.one_le_level.trans h12) hk₂_pos rfl
  have hτ_im : τ.image (ZMod.castHom (pow_dvd_pow p h12) (ZMod (p ^ l₁))) = σ := by
    rw [← hρ_im, Finset.image_image]
    exact Finset.image_congr fun z _ ↦ castHom_pow_comp_apply h12 h23 z
  exact ⟨k₂, ⟨h12, hτ_cyc, hτ_im⟩, ⟨h23, hρ_cyc, rfl⟩,
    dvd_of_isLiftAtLevel hσ ⟨h12, hτ_cyc, hτ_im⟩, hk₂_dvd⟩

/-- If a cycle $\sigma$ at level $l$ grows forever (`GrowsForeverFromLevel f l k σ`), then $\sigma$
is indeed a $k$-cycle at level $l$. -/
theorem GrowsForeverFromLevel.isCycleAtLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hgf : GrowsForeverFromLevel f l k σ) :
    IsCycleAtLevel f l k σ := by
  rcases (hgf 0).exists with ⟨τ₀, ⟨_, hcyc₀, him₀⟩, -⟩
  have hτ₀ : τ₀ = σ := by simpa using him₀
  simpa [hτ₀] using hcyc₀

/-- Every cycle $\sigma$ that grows forever from level $l$ (`GrowsForeverFromLevel f l k σ`) has a
minimal closed forward-invariant cylinder `cycleCylinder l σ` under `fun x ↦ f.eval x`. -/
theorem isMinimalSubset_of_growsForeverFromLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hgf : GrowsForeverFromLevel f l k σ) :
    Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder l σ) := by
  have hσ := hgf.isCycleAtLevel
  refine isMinimalSubset_cycleCylinder_of_transitive_lifts hσ fun m ↦ ?_
  rcases (hgf m).exists with ⟨τ, hlift, hgrow⟩
  exact ⟨τ, hgrow.1, cycleCylinder_eq_of_isLiftAtLevel_pow_mul hσ hlift⟩

end FiberAndAffineStep

/-! ### 2. One-Step Lift Classification ($p \ge 3$ and General Primes) -/

section Proposition25

/-- **Growing cycle (orbit structure)**: if $\sigma$ grows at level $l$ (`GrowsAtLevel f l k σ`),
then `cycleLiftSet l σ` is the unique lift of $\sigma$ at level $l + 1$, forming a single cycle of
length $p k$. -/
theorem isLiftOfCycle_cycleLiftSet_of_growsAtLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hg : GrowsAtLevel f l k σ) :
    IsLiftOfCycle f l σ (p * k) (cycleLiftSet l σ) ∧
      ∀ k' τ, IsLiftOfCycle f l σ k' τ ↔ k' = p * k ∧ τ = cycleLiftSet l σ := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hmin : ∀ y ∈ cycleLiftSet l σ,
      Function.minimalPeriod (evalModPow f (l + 1)) y = p * k := fun y hy ↦ by
    let a := ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y
    have ha : a ∈ σ := mem_cycleLiftSet_iff.mp hy
    rcases exists_fiberLift_of_castHom_eq (a := a) (y := y) rfl with ⟨t, hy_eq⟩; rw [hy_eq]
    rcases hg.2 (a.val : ℤ_[p]) (mem_cycleCylinder_natCast_val ha) with ⟨hα1, hβ0⟩
    have hact : ∀ i : ℕ, (evalModPow f (l + 1))^[i * k] (fiberLift l a t) = fiberLift l a
        (t + (i : ZMod p) * PadicInt.toZMod (cycleShift f l k (a.val : ℤ_[p]))) := fun i ↦ by
      rw [evalModPow_iterate_mul_fiberLift hg.1 ha t i, Polynomial.affineStep_iterate, hα1,
        one_pow, one_mul]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_one]; congr 1; ring
    have hper_pk : Function.IsPeriodicPt (evalModPow f (l + 1)) (p * k) (fiberLift l a t) := by
      change (evalModPow f (l + 1))^[p * k] (fiberLift l a t) = fiberLift l a t
      rw [hact p, ZMod.natCast_self, zero_mul, add_zero]
    refine dvd_antisymm hper_pk.minimalPeriod_dvd ?_
    rcases hy_eq ▸ dvd_minimalPeriod_of_mem_cycleLiftSet hg.1 hy with ⟨i, hm_eq⟩
    have hfix : (evalModPow f (l + 1))^[i * k] (fiberLift l a t) = fiberLift l a t := by
      rw [mul_comm, ← hm_eq]; exact Function.iterate_minimalPeriod
    rw [hact i] at hfix
    have hmul0 : (i : ZMod p) * PadicInt.toZMod (cycleShift f l k (a.val : ℤ_[p])) = 0 := by
      linear_combination fiberLift_injective l a hfix
    rw [hm_eq, mul_comm k i]
    exact Nat.mul_dvd_mul_right ((ZMod.natCast_eq_zero_iff i p).mp
      ((mul_eq_zero.mp hmul0).resolve_right hβ0)) k
  rcases cyclePartition_of_forall_minimalPeriod (by omega : 1 ≤ l + 1)
    (Nat.mul_pos hp_pos hg.1.one_le_length) (mapsTo_evalModPow_cycleLiftSet hg.1) hmin with
    ⟨L, hcard, _, hprop, hbi, hchar⟩
  have hL_card : L.card = 1 := by
    rw [card_cycleLiftSet, hg.1.card_eq, ← mul_assoc, mul_comm p k, mul_assoc] at hcard
    exact mul_right_cancel₀ (Nat.mul_pos hg.1.one_le_length hp_pos).ne'
      (by simpa [mul_comm] using hcard)
  rcases Finset.card_eq_one.mp hL_card with ⟨τ, rfl⟩
  have hτ_eq : τ = cycleLiftSet l σ := by simpa using hbi.symm
  subst hτ_eq; have hlift := hprop _ (Finset.mem_singleton_self _)
  exact ⟨hlift, fun k' ρ ↦ ⟨fun hρ ↦ by simpa using hchar k' ρ hρ.1 hρ.2,
    fun ⟨hk', hρ⟩ ↦ hk' ▸ hρ ▸ hlift⟩⟩

/-- **Growing cycle preservation ($p \ge 3$, $l \ge 2$)**: if $p \ge 3$ and $\sigma$ grows at
level $l \ge 2$, then `cycleLiftSet l σ` grows at level $l + 1$. -/
theorem growsAtLevel_cycleLiftSet {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hl : 2 ≤ l) (hg : GrowsAtLevel f l k σ) :
    GrowsAtLevel f (l + 1) (p * k) (cycleLiftSet l σ) := by
  have hlift := (isLiftOfCycle_cycleLiftSet_of_growsAtLevel hg).1
  rw [growsAtLevel_iff_exists]; rcases nonempty_cycleCylinder hg.1.nonempty with ⟨x, hx⟩
  have hx' : x ∈ cycleCylinder (l + 1) (cycleLiftSet l σ) := by
    simpa [cycleCylinder_cycleLiftSet] using hx
  refine ⟨hlift.2, x, hx', ?_, ?_⟩
  · rw [cycleMultiplier_mul, map_prod]
    exact Finset.prod_eq_one fun j _ ↦ (hg.2 _ ((mapsTo_cycleCylinder hg.1).iterate (j * k) hx)).1
  · rcases hg.2 x hx with ⟨hα1, _⟩
    let α := cycleMultiplier f k x; let β := cycleShift f l k x
    rcases (by rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_one]; exact sub_eq_zero.mpr hα1 :
        (p : ℤ_[p]) ∣ α - 1) with ⟨u, hu⟩
    have hα_eq : α = 1 + (p : ℤ_[p]) * u := eq_add_of_sub_eq' hu
    rcases Ideal.mem_span_singleton.mp (Ideal.sum_pow_sub_natCast_mem_span_sq_of_odd
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)) u) with ⟨v, hv⟩
    rw [← hα_eq] at hv
    have hcore := dvd_iterate_mul_add_pow_mul_sub hg.1 hx 0 p
    rw [mul_zero, add_zero, Polynomial.affineStep_iterate_zero] at hcore
    have hcore' := (pow_dvd_pow (p : ℤ_[p]) (by omega : l + 2 ≤ 2 * l)).trans hcore
    have hlin : (x + (p : ℤ_[p]) ^ l * (β * ∑ j ∈ Finset.range p, α ^ j)) -
        (x + (p : ℤ_[p]) ^ (l + 1) * β) = (p : ℤ_[p]) ^ (l + 2) * (β * v) := by
      rw [eq_add_of_sub_eq' hv, pow_succ, show l + 2 = l + 2 by rfl, pow_add]; ring
    have hdvd_diff : (p : ℤ_[p]) ^ (l + 2) ∣
        (fun y ↦ f.eval y)^[p * k] x - (x + (p : ℤ_[p]) ^ (l + 1) * β) := by
      rcases hcore' with ⟨w, hw⟩; exact ⟨w + β * v, by linear_combination hw + hlin⟩
    have hdvd_b : (p : ℤ_[p]) ∣ cycleShift f (l + 1) (p * k) x - β := by
      rw [← pow_one (p : ℤ_[p]), cycleShift_def,
        dvd_sub_divideByPPow_iff (dvd_iterate_sub_of_mem_cycleCylinder hlift.2 hx'),
        show l + 1 + 1 = l + 2 by omega, sub_sub]; exact hdvd_diff
    rwa [show PadicInt.toZMod (cycleShift f (l + 1) (p * k) x) = PadicInt.toZMod β from
      sub_eq_zero.mp (by rw [← map_sub]; exact (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd_b)]

/-- For $p \ge 3$ and $l \ge 2$, every growing cycle (`GrowsAtLevel f l k σ`) grows forever
(`GrowsForeverFromLevel f l k σ`). -/
theorem growsForeverFromLevel_of_growsAtLevel {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hl : 2 ≤ l) (hg : GrowsAtLevel f l k σ) :
    GrowsForeverFromLevel f l k σ := by
  rw [growsForeverFromLevel_iff_forall_exists]
  intro m; induction m with
  | zero => exact ⟨σ, by simpa using hg.1.isLiftAtLevel_refl, by simpa using hg⟩
  | succ m ih =>
    rcases ih with ⟨τ, hlift, hgrow⟩
    have hnext := (isLiftOfCycle_cycleLiftSet_of_growsAtLevel hgrow).1
    rw [← isLiftAtLevel_succ_iff_isLiftOfCycle hgrow.1] at hnext
    refine ⟨cycleLiftSet (l + m) τ, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]; exact hlift.trans hnext
    · rw [pow_succ', mul_assoc]
      exact growsAtLevel_cycleLiftSet hp3 (by change 2 ≤ l + m; omega) hgrow

/-- For $p \ge 3$ and $l \ge 2$, the cylinder `cycleCylinder l σ` of any growing cycle $\sigma$ is a
minimal closed forward-invariant subset for `fun x ↦ f.eval x`. -/
theorem isMinimalSubset_of_growsAtLevel {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hl : 2 ≤ l) (hg : GrowsAtLevel f l k σ) :
    Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder l σ) :=
  isMinimalSubset_of_growsForeverFromLevel (growsForeverFromLevel_of_growsAtLevel hp3 hl hg)

/-- **Splitting cycle**: if $\sigma$ splits at level $l$ (`SplitsAtLevel f l k σ`), then every
point of `cycleLiftSet l σ` has minimal period $k$ under `evalModPow f (l + 1)`, and
`cycleLiftSet l σ` decomposes into $p$ pairwise-disjoint $k$-cycle lifts of $\sigma$ at level
$l + 1$. -/
theorem lifts_of_splitsAtLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hs : SplitsAtLevel f l k σ) :
    (∀ y ∈ cycleLiftSet l σ, Function.minimalPeriod (evalModPow f (l + 1)) y = k) ∧
      ∃ L : Finset (Finset (ZMod (p ^ (l + 1)))),
        L.card = p ∧ (L : Set (Finset (ZMod (p ^ (l + 1))))).PairwiseDisjoint id ∧
        (∀ τ ∈ L, IsLiftOfCycle f l σ k τ) ∧
        (∀ k' τ, IsLiftOfCycle f l σ k' τ ↔ k' = k ∧ τ ∈ L) ∧
        cycleLiftSet l σ = L.biUnion id ∧
        cycleCylinder l σ = ⋃ τ ∈ L, cycleCylinder (l + 1) τ := by
  have hmin : ∀ y ∈ cycleLiftSet l σ,
      Function.minimalPeriod (evalModPow f (l + 1)) y = k := fun y hy ↦ by
    let a := ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y
    have ha : a ∈ σ := mem_cycleLiftSet_iff.mp hy
    rcases exists_fiberLift_of_castHom_eq (a := a) (y := y) rfl with ⟨t, hy_eq⟩; rw [hy_eq]
    rcases hs.2 (a.val : ℤ_[p]) (mem_cycleCylinder_natCast_val ha) with ⟨hα1, hβ0⟩
    have hper_k : Function.IsPeriodicPt (evalModPow f (l + 1)) k (fiberLift l a t) := by
      change (evalModPow f (l + 1))^[k] (fiberLift l a t) = fiberLift l a t
      rw [show k = 1 * k by omega, evalModPow_iterate_mul_fiberLift hs.1 ha t 1,
        Function.iterate_one, Polynomial.affineStep_apply, hα1, hβ0, one_mul, add_zero]
    exact dvd_antisymm hper_k.minimalPeriod_dvd
      (hy_eq ▸ dvd_minimalPeriod_of_mem_cycleLiftSet hs.1 hy)
  rcases cyclePartition_of_forall_minimalPeriod (by omega : 1 ≤ l + 1) hs.1.one_le_length
    (mapsTo_evalModPow_cycleLiftSet hs.1) hmin with ⟨L, hcard, hdisj, hprop, hbi, hchar⟩
  have hL_card : L.card = p := by
    rw [card_cycleLiftSet, hs.1.card_eq] at hcard
    exact Nat.eq_of_mul_eq_mul_right hs.1.one_le_length hcard
  exact ⟨hmin, L, hL_card, hdisj, fun τ hτ ↦ hprop τ hτ,
    fun k' τ ↦ ⟨fun hτ ↦ hchar k' τ hτ.1 hτ.2, fun ⟨hk', hτL⟩ ↦ hk' ▸ hprop τ hτL⟩, hbi,
    by rw [← cycleCylinder_cycleLiftSet l σ, hbi, biUnion_cycleCylinder_eq]⟩

/-- **Growing-tails cycle**: if $\sigma$ grows tails at level $l$ (`GrowsTailsAtLevel f l k σ`),
then `cycleLiftSet l σ` contains a unique cycle lift $\tau$ of $\sigma$ at level $l + 1$, which
has length $k$ and captures every point of `cycleLiftSet l σ` under `(evalModPow f (l + 1))^[k]`.
-/
theorem lifts_of_growsTailsAtLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hgt : GrowsTailsAtLevel f l k σ) :
    (∃! τ : Finset (ZMod (p ^ (l + 1))), ∃ k', IsLiftOfCycle f l σ k' τ) ∧
      ∃ τ : Finset (ZMod (p ^ (l + 1))),
        IsLiftOfCycle f l σ k τ ∧
        (∀ k' τ', IsLiftOfCycle f l σ k' τ' ↔ k' = k ∧ τ' = τ) ∧
        ∀ y ∈ cycleLiftSet l σ, (evalModPow f (l + 1))^[k] y ∈ τ := by
  let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l))
  have hconst : ∀ a ∈ σ, ∀ t₁ t₂ : ZMod p,
      (evalModPow f (l + 1))^[k] (fiberLift l a t₁) =
        (evalModPow f (l + 1))^[k] (fiberLift l a t₂) := fun a ha t₁ t₂ ↦ by
    have hα0 := hgt.2 _ (mem_cycleCylinder_natCast_val ha)
    rw [show k = 1 * k by omega, evalModPow_iterate_mul_fiberLift hgt.1 ha t₁ 1,
      evalModPow_iterate_mul_fiberLift hgt.1 ha t₂ 1, Function.iterate_one,
      Polynomial.affineStep_apply, Polynomial.affineStep_apply, hα0, zero_mul, zero_mul]
  rcases hgt.1.nonempty with ⟨a₀, ha₀⟩
  let y₀ := (evalModPow f (l + 1))^[k] (fiberLift l a₀ 0)
  have hy₀_mem : y₀ ∈ cycleLiftSet l σ := (mapsTo_evalModPow_cycleLiftSet hgt.1).iterate k
    (by rw [Finset.mem_coe, mem_cycleLiftSet_iff, castHom_fiberLift]; exact ha₀)
  have hπy₀ : π y₀ = a₀ := by
    dsimp only [y₀, π]; rw [castHom_evalModPow_iterate f (Nat.le_succ l) k, castHom_fiberLift]
    exact (hgt.1.forall_mem a₀ ha₀).1
  rcases exists_fiberLift_of_castHom_eq hπy₀ with ⟨t₀, ht₀⟩
  have hy₀_fix : (evalModPow f (l + 1))^[k] y₀ = y₀ := by conv_lhs => rw [ht₀, hconst a₀ ha₀ t₀ 0]
  let τ := (Finset.range k).image (fun j ↦ (evalModPow f (l + 1))^[j] y₀)
  have hτ_cyc : IsCycleAtLevel f (l + 1) k τ := isCycleAtLevel_of_minimalPeriod
    (by omega : 1 ≤ l + 1) hgt.1.one_le_length (dvd_antisymm
      (Function.IsPeriodicPt.minimalPeriod_dvd hy₀_fix)
      (dvd_minimalPeriod_of_mem_cycleLiftSet hgt.1 hy₀_mem))
  have hτ_sub : τ ⊆ cycleLiftSet l σ := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact (mapsTo_evalModPow_cycleLiftSet hgt.1).iterate j hy₀_mem
  have hτ_lift : IsLiftOfCycle f l σ k τ := ⟨hτ_sub, hτ_cyc⟩
  have hcapture : ∀ y ∈ cycleLiftSet l σ, (evalModPow f (l + 1))^[k] y ∈ τ := fun y hy ↦ by
    let a := π y; have ha : a ∈ σ := mem_cycleLiftSet_iff.mp hy
    rcases exists_fiberLift_of_castHom_eq (a := a) (y := y) rfl with ⟨t, hy_eq⟩; rw [hy_eq]
    rcases Finset.mem_image.mp ((dvd_of_isLiftOfCycle hgt.1 hτ_lift).2 ▸ ha) with ⟨w, hwτ, hπw⟩
    rcases exists_fiberLift_of_castHom_eq hπw with ⟨tw, htw⟩
    have hw_fix : (evalModPow f (l + 1))^[k] (fiberLift l a tw) = fiberLift l a tw :=
      htw ▸ (hτ_cyc.forall_mem _ hwτ).1
    rw [hconst a ha t tw, hw_fix, ← htw]; exact hwτ
  have hchar : ∀ k' τ', IsLiftOfCycle f l σ k' τ' ↔ k' = k ∧ τ' = τ := fun k' τ' ↦
    ⟨fun hτ' ↦ by
      rcases hτ'.2.nonempty with ⟨w, hwτ'⟩; have hwk' := (hτ'.2.forall_mem w hwτ').1
      have hw_iter : w = (evalModPow f (l + 1))^[k] ((evalModPow f (l + 1))^[k' * k - k] w) := by
        rw [← Function.iterate_add_apply,
          Nat.add_sub_cancel' (Nat.le_mul_of_pos_left k hτ'.2.one_le_length), mul_comm]
        exact ((Function.IsPeriodicPt.const_mul hwk' k).eq).symm
      have hwτ : w ∈ τ := hw_iter ▸ hcapture _ ((mapsTo_evalModPow_cycleLiftSet hgt.1).iterate
        (k' * k - k) (hτ'.1 hwτ'))
      exact hτ'.2.eq_or_disjoint hτ_cyc |>.elim (fun ⟨heq, hk'⟩ ↦ ⟨hk', heq⟩)
        fun hdisj ↦ False.elim (Finset.disjoint_left.mp hdisj hwτ' hwτ),
    fun ⟨hk', hτ'⟩ ↦ hk' ▸ hτ' ▸ hτ_lift⟩
  exact ⟨⟨τ, ⟨k, hτ_lift⟩, fun τ' ⟨k', hτ'⟩ ↦ ((hchar k' τ').mp hτ').2⟩,
    τ, hτ_lift, hchar, hcapture⟩

/-- The common residue modulo $p$ of the cycle multiplier $a_l(x)$ on $\mathbb{X}_\sigma$, defined
explicitly from the level-$l$ cycle $\sigma$ via $\prod_{c \in \sigma} f'(c) \bmod p$. -/
noncomputable def cycleMultiplierMod {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) : ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hσ.one_le_level)) (ZMod p)
    (∏ c ∈ σ, evalModPow f.derivative l c)

lemma cycleMultiplierMod_def {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) :
    cycleMultiplierMod hσ =
      ZMod.castHom (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hσ.one_le_level)) (ZMod p)
        (∏ c ∈ σ, evalModPow f.derivative l c) := rfl

/-- On `cycleCylinder l σ`, `cycleMultiplierMod hσ` agrees with `PadicInt.toZMod` of
`cycleMultiplier f k x`. -/
theorem cycleMultiplierMod_eq_toZMod {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) :
    cycleMultiplierMod hσ = PadicInt.toZMod (cycleMultiplier f k x) := by
  have hprod : PadicInt.toZModPow l (cycleMultiplier f k x) =
      ∏ c ∈ σ, evalModPow f.derivative l c := by
    rw [cycleMultiplier_def, map_prod]
    simp_rw [fun j ↦ show PadicInt.toZModPow l (f.derivative.eval ((fun w ↦ f.eval w)^[j] x)) =
        evalModPow f.derivative l ((evalModPow f l)^[j] (PadicInt.toZModPow l x)) from by
      rw [← evalModPow_toZModPow, evalModPow_iterate_toZModPow]]
    rcases hσ.forall_mem (PadicInt.toZModPow l x) hx with ⟨-, hmin, hσ_eq⟩
    rw [hσ_eq, Finset.prod_image fun a ha b hb hab ↦
      Function.iterate_injOn_Iio_minimalPeriod (by simpa [← hmin] using ha)
        (by simpa [← hmin] using hb) hab]
  rw [cycleMultiplierMod_def, ← hprod, ZMod.castHom_apply,
    PadicInt.cast_toZModPow_eq_toZMod (Nat.pos_iff_ne_zero.mp hσ.one_le_level)]

theorem cycleMultiplierMod_ne_zero_of_partiallySplits {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hps : PartiallySplitsAtLevel f l k σ) :
    cycleMultiplierMod hps.1 ≠ 0 := by
  rcases nonempty_cycleCylinder hps.1.nonempty with ⟨x, hx⟩
  rw [cycleMultiplierMod_eq_toZMod hps.1 hx]; exact (hps.2 x hx).1

theorem cycleMultiplierMod_ne_one_of_partiallySplits {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hps : PartiallySplitsAtLevel f l k σ) :
    cycleMultiplierMod hps.1 ≠ 1 := by
  rcases nonempty_cycleCylinder hps.1.nonempty with ⟨x, hx⟩
  rw [cycleMultiplierMod_eq_toZMod hps.1 hx]; exact (hps.2 x hx).2

private lemma orderOf_units_mk0_eq_orderOf {p : ℕ} [Fact p.Prime] {α : ZMod p} (hα : α ≠ 0) :
    orderOf (Units.mk0 α hα) = orderOf α := by
  simpa using (orderOf_units (y := Units.mk0 α hα)).symm

theorem two_le_orderOf_cycleMultiplierMod {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hps : PartiallySplitsAtLevel f l k σ) :
    2 ≤ orderOf (cycleMultiplierMod hps.1) := by
  have hα0 := cycleMultiplierMod_ne_zero_of_partiallySplits hps
  have hpos : 0 < orderOf (cycleMultiplierMod hps.1) := by
    rw [← orderOf_units_mk0_eq_orderOf hα0]; exact orderOf_pos (Units.mk0 _ hα0)
  have hne1 := orderOf_eq_one_iff.not.mpr (cycleMultiplierMod_ne_one_of_partiallySplits hps)
  omega

theorem orderOf_cycleMultiplierMod_dvd {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hps : PartiallySplitsAtLevel f l k σ) :
    orderOf (cycleMultiplierMod hps.1) ∣ p - 1 := by
  have hα0 := cycleMultiplierMod_ne_zero_of_partiallySplits hps
  rw [← orderOf_units_mk0_eq_orderOf hα0, ← ZMod.card_units p]; exact orderOf_dvd_card

/-- **Partially splitting cycle**: if $\sigma$ partially splits at level $l$
(`PartiallySplitsAtLevel f l k σ`) and $d = \mathrm{orderOf}(\mathrm{cycleMultiplierMod}\,hps.1)$,
then $2 \le d$, $d \mid p - 1$, and `cycleLiftSet l σ` partitions into a unique $k$-cycle lift
$\tau_0$ and $(p - 1)/d$ pairwise-disjoint $(kd)$-cycle lifts at level $l + 1$. -/
theorem lifts_of_partiallySplitsAtLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hps : PartiallySplitsAtLevel f l k σ) :
    let α := cycleMultiplierMod hps.1
    let d := orderOf α
    2 ≤ d ∧ d ∣ p - 1 ∧
      ∃ (τ₀ : Finset (ZMod (p ^ (l + 1)))) (L_d : Finset (Finset (ZMod (p ^ (l + 1))))),
        IsLiftOfCycle f l σ k τ₀ ∧ L_d.card = (p - 1) / d ∧
        (L_d : Set (Finset (ZMod (p ^ (l + 1))))).PairwiseDisjoint id ∧
        (∀ τ ∈ L_d, IsLiftOfCycle f l σ (k * d) τ) ∧ (∀ τ ∈ L_d, Disjoint τ₀ τ) ∧
        cycleLiftSet l σ = τ₀ ∪ L_d.biUnion id ∧
        (∀ k' τ, IsLiftOfCycle f l σ k' τ ↔ (k' = k ∧ τ = τ₀) ∨ (k' = k * d ∧ τ ∈ L_d)) := by
  let α := cycleMultiplierMod hps.1; let d := orderOf α
  have hα0 : α ≠ 0 := cycleMultiplierMod_ne_zero_of_partiallySplits hps
  have hα1 : α ≠ 1 := cycleMultiplierMod_ne_one_of_partiallySplits hps
  have hd2 : 2 ≤ d := two_le_orderOf_cycleMultiplierMod hps
  have hd_dvd : d ∣ p - 1 := orderOf_cycleMultiplierMod_dvd hps
  have hd_pos : 0 < d := by omega
  let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l))
  let g := evalModPow f (l + 1)
  have hα_pt : ∀ a ∈ σ, PadicInt.toZMod (cycleMultiplier f k (a.val : ℤ_[p])) = α :=
    fun _ ha ↦ (cycleMultiplierMod_eq_toZMod hps.1 (mem_cycleCylinder_natCast_val ha)).symm
  rcases hps.1.nonempty with ⟨a₀, ha₀⟩
  let β₀ := PadicInt.toZMod (cycleShift f l k (a₀.val : ℤ_[p]))
  let z₀ : ZMod p := -β₀ * (α - 1)⁻¹
  have hz₀_fix : α * z₀ + β₀ = z₀ := by
    have hm := mul_inv_cancel₀ (sub_ne_zero.mpr hα1); dsimp only [z₀]; linear_combination -β₀ * hm
  let y₀ := fiberLift l a₀ z₀
  have hy₀_mem : y₀ ∈ cycleLiftSet l σ := by rw [mem_cycleLiftSet_iff, castHom_fiberLift]; exact ha₀
  have hy₀_fix : g^[k] y₀ = y₀ := by
    change (evalModPow f (l + 1))^[k] (fiberLift l a₀ z₀) = fiberLift l a₀ z₀
    rw [show k = 1 * k by omega, evalModPow_iterate_mul_fiberLift hps.1 ha₀ z₀ 1,
      Function.iterate_one, Polynomial.affineStep_apply, hα_pt a₀ ha₀, hz₀_fix]
  let τ₀ := (Finset.range k).image (fun j ↦ g^[j] y₀)
  have hτ₀_cyc : IsCycleAtLevel f (l + 1) k τ₀ := isCycleAtLevel_of_minimalPeriod
    (by omega : 1 ≤ l + 1) hps.1.one_le_length (dvd_antisymm
      (Function.IsPeriodicPt.minimalPeriod_dvd hy₀_fix)
      (dvd_minimalPeriod_of_mem_cycleLiftSet hps.1 hy₀_mem))
  have hτ₀_sub : τ₀ ⊆ cycleLiftSet l σ := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact (mapsTo_evalModPow_cycleLiftSet hps.1).iterate j hy₀_mem
  have hτ₀_lift : IsLiftOfCycle f l σ k τ₀ := ⟨hτ₀_sub, hτ₀_cyc⟩
  have haffine_conj : ∀ {β z w : ZMod p}, α * w + β = w → ∀ i : ℕ,
      (Polynomial.affineStep α β)^[i] z - w = α ^ i * (z - w) := fun hw i ↦ by
    induction i with | zero => simp | succ i ih =>
      rw [Function.iterate_succ_apply', Polynomial.affineStep_apply, pow_succ', mul_assoc, ← ih]
      linear_combination hw
  have hfix_fiber : ∀ a ∈ σ, ∃ zw : ZMod p, fiberLift l a zw ∈ τ₀ ∧
      α * zw + PadicInt.toZMod (cycleShift f l k (a.val : ℤ_[p])) = zw := fun a ha ↦ by
    have him : τ₀.image π = σ := (dvd_of_isLiftOfCycle hps.1 hτ₀_lift).2
    rcases Finset.mem_image.mp (him ▸ ha) with ⟨w, hwτ₀, hπw⟩
    rcases exists_fiberLift_of_castHom_eq hπw with ⟨zw, hzw⟩
    have hw_fix := hzw ▸ (hτ₀_cyc.forall_mem _ hwτ₀).1
    have hact := evalModPow_iterate_mul_fiberLift hps.1 ha zw 1
    rw [one_mul, Function.iterate_one, Polynomial.affineStep_apply, hα_pt a ha] at hact
    exact ⟨zw, hzw ▸ hwτ₀, fiberLift_injective l a (hact.symm.trans hw_fix)⟩
  have hmin_off : ∀ y ∈ cycleLiftSet l σ \ τ₀, Function.minimalPeriod g y = k * d := fun y hy ↦ by
    rcases Finset.mem_sdiff.mp hy with ⟨hyX, hyτ₀⟩
    let a := π y; have ha : a ∈ σ := mem_cycleLiftSet_iff.mp hyX
    rcases exists_fiberLift_of_castHom_eq (a := a) (y := y) rfl with ⟨z, hy_eq⟩
    rcases hfix_fiber a ha with ⟨zw, hwτ₀, hzw_fix⟩
    have hzne : z - zw ≠ 0 := sub_ne_zero.mpr fun hzzw ↦ hyτ₀ (by rw [hy_eq, hzzw]; exact hwτ₀)
    have hact_y : ∀ i : ℕ, g^[i * k] (fiberLift l a z) =
        fiberLift l a (zw + α ^ i * (z - zw)) := fun i ↦ by
      rw [evalModPow_iterate_mul_fiberLift hps.1 ha z i, hα_pt a ha]
      congr 1; linear_combination haffine_conj (z := z) hzw_fix i
    have hper_kd : Function.IsPeriodicPt g (k * d) y := by
      change g^[k * d] y = y
      rw [hy_eq, mul_comm k d, hact_y d, pow_orderOf_eq_one α, one_mul, add_sub_cancel]
    refine dvd_antisymm hper_kd.minimalPeriod_dvd ?_
    rcases dvd_minimalPeriod_of_mem_cycleLiftSet hps.1 hyX with ⟨i, hm_eq⟩
    have hfix_i : g^[i * k] (fiberLift l a z) = fiberLift l a z := by
      rw [← hy_eq, mul_comm, ← hm_eq]; exact Function.iterate_minimalPeriod
    rw [hact_y i] at hfix_i
    rw [hm_eq]; exact Nat.mul_dvd_mul_left k (orderOf_dvd_iff_pow_eq_one.mpr
      (mul_right_cancel₀ hzne (by linear_combination fiberLift_injective l a hfix_i)))
  have hmaps_off : Set.MapsTo g ((cycleLiftSet l σ \ τ₀ : Finset _) : Set (ZMod (p ^ (l + 1))))
      ((cycleLiftSet l σ \ τ₀ : Finset _) : Set (ZMod (p ^ (l + 1)))) := fun y hy ↦ by
    rw [Finset.mem_coe, Finset.mem_sdiff] at hy ⊢
    refine ⟨mapsTo_evalModPow_cycleLiftSet hps.1 hy.1, fun hgy ↦ hy.2 ?_⟩
    have hgk_in : g^[k] y ∈ τ₀ := by
      rw [(Nat.sub_add_cancel hps.1.one_le_length).symm, Function.iterate_succ_apply]
      exact hτ₀_cyc.evalModPow_iterate_mem (k - 1) hgy
    let a := π y; have ha : a ∈ σ := mem_cycleLiftSet_iff.mp hy.1
    rcases exists_fiberLift_of_castHom_eq (a := a) (y := y) rfl with ⟨z, hy_eq⟩
    rcases hfix_fiber a ha with ⟨zw, hwτ₀, hzw_fix⟩
    have hπ_eq : π (g^[k] y) = π (fiberLift l a zw) := by
      rw [castHom_fiberLift]; dsimp only [π, g]
      rw [castHom_evalModPow_iterate f (Nat.le_succ l) k, (hps.1.forall_mem a ha).1]
    have hgkw : g^[k] y = fiberLift l a zw := Finset.injOn_of_card_image_eq
      (by rw [(dvd_of_isLiftOfCycle hps.1 hτ₀_lift).2, hps.1.card_eq, hτ₀_cyc.card_eq])
      hgk_in hwτ₀ hπ_eq
    have hact1 : g^[k] y = fiberLift l a (zw + α * (z - zw)) := by
      rw [hy_eq, show k = 1 * k by omega, evalModPow_iterate_mul_fiberLift hps.1 ha z 1,
        Function.iterate_one, Polynomial.affineStep_apply, hα_pt a ha]
      congr 1; linear_combination hzw_fix
    rw [hact1] at hgkw
    have hz_eq : z = zw := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination fiberLift_injective l a hgkw)).resolve_left hα0)
    rw [hy_eq, hz_eq]; exact hwτ₀
  rcases cyclePartition_of_forall_minimalPeriod (by omega : 1 ≤ l + 1)
    (Nat.mul_pos hps.1.one_le_length hd_pos) hmaps_off hmin_off with
    ⟨L_d, hcard_d, hL_disj, hL_prop, hbi_d, hchar_d⟩
  have hL_lift : ∀ τ ∈ L_d, IsLiftOfCycle f l σ (k * d) τ := fun τ hτ ↦
    ⟨(hL_prop τ hτ).1.trans Finset.sdiff_subset, (hL_prop τ hτ).2⟩
  have hτ₀_disj : ∀ τ ∈ L_d, Disjoint τ₀ τ := fun τ hτ ↦
    Finset.disjoint_right.mpr fun z hzτ hnot ↦ (Finset.mem_sdiff.mp ((hL_prop τ hτ).1 hzτ)).2 hnot
  have hcard : L_d.card = (p - 1) / d := by
    have hsum := Finset.card_sdiff_add_card_eq_card hτ₀_sub
    rw [← hcard_d, card_cycleLiftSet, hps.1.card_eq, hτ₀_cyc.card_eq] at hsum
    have hsum' : (L_d.card * d + 1) * k = p * k := by
      rw [Nat.add_mul, one_mul]; simpa [mul_assoc, mul_left_comm, mul_comm] using hsum
    have hd1 : L_d.card * d + 1 = p := Nat.eq_of_mul_eq_mul_right hps.1.one_le_length hsum'
    have hmul_d : L_d.card * d = p - 1 := by omega
    rw [← hmul_d, Nat.mul_div_cancel _ hd_pos]
  refine ⟨hd2, hd_dvd, τ₀, L_d, hτ₀_lift, hcard, hL_disj, hL_lift, hτ₀_disj,
    by rw [← hbi_d, Finset.union_sdiff_of_subset hτ₀_sub], fun k' τ ↦ ⟨fun hτ ↦ ?_,
      fun h ↦ h.elim (fun ⟨hk', hτ⟩ ↦ hk' ▸ hτ ▸ hτ₀_lift) (fun ⟨hk', hτ⟩ ↦ hk' ▸ hL_lift τ hτ)⟩⟩
  rcases hτ.2.nonempty with ⟨y, hyτ⟩
  by_cases hyτ₀ : y ∈ τ₀
  · exact hτ.2.eq_or_disjoint hτ₀_cyc |>.elim (fun ⟨heq, hk'⟩ ↦ Or.inl ⟨hk', heq⟩)
      fun hdisj ↦ False.elim (Finset.disjoint_left.mp hdisj hyτ hyτ₀)
  · exact Or.inr (hchar_d k' τ (fun z hzτ ↦ Finset.mem_sdiff.mpr ⟨hτ.1 hzτ, fun hzτ₀ ↦
      hτ.2.eq_or_disjoint hτ₀_cyc |>.elim (fun ⟨heq, _⟩ ↦ hyτ₀ (heq ▸ hyτ))
        fun hdisj ↦ Finset.disjoint_left.mp hdisj hzτ hzτ₀⟩) hτ.2)

end Proposition25

/-! ### 3. Multi-Level Lifts of Splitting Cycles for $p \ge 3$ -/

section Proposition26

private lemma enatVal_eq_zero_iff_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} :
    PadicInt.enatVal x = 0 ↔ PadicInt.toZMod x ≠ 0 := by
  rw [ne_eq, PadicInt.toZMod_eq_zero_iff_dvd, ← pow_one (p : ℤ_[p]),
    ← PadicInt.le_enatVal_iff_pow_dvd]
  cases PadicInt.enatVal x with | top => simp | coe n => cases n <;> simp

private lemma enatVal_eq_natCast_iff {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ} :
    PadicInt.enatVal x = (n : ℕ∞) ↔
      (p : ℤ_[p]) ^ n ∣ x ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x := by
  rw [← PadicInt.le_enatVal_iff_pow_dvd, ← PadicInt.le_enatVal_iff_pow_dvd]
  cases PadicInt.enatVal x with
  | top => simp
  | coe m =>
    exact ⟨fun h ↦ by have hm : m = n := (by exact_mod_cast h); rw [hm]
                      exact ⟨le_rfl, fun hlt ↦
                        by have : n + 1 ≤ n := (by exact_mod_cast hlt); omega⟩,
      fun ⟨h1, h2⟩ ↦ by have hm1 : n ≤ m := (by exact_mod_cast h1)
                        have hm2 : ¬ n + 1 ≤ m := fun hlt ↦ h2 (by exact_mod_cast hlt)
                        have hm : m = n := (by omega); rw [hm]⟩

private lemma enatVal_eval_derivative_eq_zero_of_splits {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hs : SplitsAtLevel f l k σ) {w : ℤ_[p]}
    (hw : w ∈ cycleCylinder l σ) : PadicInt.enatVal (f.derivative.eval w) = 0 := by
  rw [enatVal_eq_zero_iff_toZMod_ne_zero]; intro hto0
  have hprod0 : PadicInt.toZMod (cycleMultiplier f k w) = 0 := by
    rw [cycleMultiplier_def, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hs.1.one_le_length) (by simpa using hto0)
  exact one_ne_zero ((hs.2 w hw).1.symm.trans hprod0)

private lemma cycleValA_invariance_of_cycle {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x y : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (hy : y ∈ cycleCylinder l σ) :
    (cycleValA f k x < (l : ℕ∞) → cycleValA f k y = cycleValA f k x) ∧
      ((l : ℕ∞) ≤ cycleValA f k x → (l : ℕ∞) ≤ cycleValA f k y) := by
  have hle_diff : (l : ℕ∞) ≤ PadicInt.enatVal (cycleMultiplier f k y - cycleMultiplier f k x) :=
    (PadicInt.le_enatVal_iff_pow_dvd _ l).mpr ((PadicInt.toZModPow_eq_iff_dvd_sub l).mp
      (toZModPow_cycleMultiplier_eq_of_mem_cycleCylinder hσ hx hy))
  have heq_split : cycleMultiplier f k y - 1 =
      (cycleMultiplier f k x - 1) + (cycleMultiplier f k y - cycleMultiplier f k x) := by ring
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hne : PadicInt.enatVal (cycleMultiplier f k x - 1) ≠
        PadicInt.enatVal (cycleMultiplier f k y - cycleMultiplier f k x) :=
      (lt_of_lt_of_le hlt hle_diff).ne
    simp only [cycleValA_def] at hlt ⊢
    rw [heq_split, PadicInt.enatVal_add_eq_min_of_ne hne, min_eq_left (hlt.le.trans hle_diff)]
  · rw [cycleValA_def, heq_split]
    exact (le_min hle hle_diff).trans (PadicInt.enatVal_add_ge_min _ _)

private lemma cycleValB_iterate_of_splits {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hs : SplitsAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (j : ℕ) :
    (cycleValB f l k x < (l : ℕ∞) →
      cycleValB f l k ((fun y ↦ f.eval y)^[j] x) = cycleValB f l k x) ∧
    (∀ m : ℕ, m ≤ l → (m : ℕ∞) ≤ cycleValB f l k x →
      (m : ℕ∞) ≤ cycleValB f l k ((fun y ↦ f.eval y)^[j] x)) := by
  have hstep : ∀ w ∈ cycleCylinder l σ,
      (cycleValB f l k w < (l : ℕ∞) → cycleValB f l k (f.eval w) = cycleValB f l k w) ∧
      (∀ m : ℕ, m ≤ l → (m : ℕ∞) ≤ cycleValB f l k w →
        (m : ℕ∞) ≤ cycleValB f l k (f.eval w)) := fun w hw ↦ by
    have hdiff : (l : ℕ∞) ≤ PadicInt.enatVal
        (cycleShift f l k (f.eval w) - f.derivative.eval w * cycleShift f l k w) :=
      (PadicInt.le_enatVal_iff_pow_dvd _ l).mpr (cycleShift_eval_sub hs.1 hw)
    have hmul : PadicInt.enatVal (f.derivative.eval w * cycleShift f l k w) =
        cycleValB f l k w := by
      rw [PadicInt.enatVal_mul, enatVal_eval_derivative_eq_zero_of_splits hs hw, zero_add]; rfl
    have hsplit : cycleShift f l k (f.eval w) = f.derivative.eval w * cycleShift f l k w +
        (cycleShift f l k (f.eval w) - f.derivative.eval w * cycleShift f l k w) := by ring
    refine ⟨fun hlt ↦ ?_, fun m hml hm ↦ ?_⟩
    · have hne : PadicInt.enatVal (f.derivative.eval w * cycleShift f l k w) ≠
          PadicInt.enatVal
            (cycleShift f l k (f.eval w) - f.derivative.eval w * cycleShift f l k w) := by
        rw [hmul]; exact (lt_of_lt_of_le hlt hdiff).ne
      rw [cycleValB_def, hsplit, PadicInt.enatVal_add_eq_min_of_ne hne, hmul,
        min_eq_left (hlt.le.trans hdiff)]
    · rw [cycleValB_def, hsplit]
      exact (le_min (hmul ▸ hm) ((Nat.cast_le.mpr hml).trans hdiff)).trans
        (PadicInt.enatVal_add_ge_min _ _)
  induction j with
  | zero => exact ⟨fun _ ↦ rfl, fun _ _ hm ↦ hm⟩
  | succ j ih =>
    rcases hstep _ ((mapsTo_cycleCylinder hs.1).iterate j hx) with ⟨hst1, hst2⟩
    exact ⟨fun hlt ↦ by rw [Function.iterate_succ_apply', hst1 ((ih.1 hlt).symm ▸ hlt), ih.1 hlt],
      fun m hml hm ↦ by rw [Function.iterate_succ_apply']; exact hst2 m hml (ih.2 m hml hm)⟩

private lemma exists_iterate_add_pow_mul_of_mem_cycleCylinder {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p][X]} {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ)
    {x y : ℤ_[p]} (hx : x ∈ cycleCylinder l σ) (hy : y ∈ cycleCylinder l σ) :
    ∃ j < k, ∃ z : ℤ_[p], y = (fun w ↦ f.eval w)^[j] x + (p : ℤ_[p]) ^ l * z := by
  rcases hσ.forall_mem (PadicInt.toZModPow l x) hx with ⟨-, -, hσ_eq⟩
  rw [mem_cycleCylinder_iff] at hy
  rcases Finset.mem_image.mp (hσ_eq ▸ hy) with ⟨j, hj, hy_mod⟩
  rw [Finset.mem_range] at hj; rw [evalModPow_iterate_toZModPow] at hy_mod
  rcases mem_padicBall_iff_exists.mp (mem_padicBall_iff_toZModPow.mpr hy_mod.symm) with ⟨z, rfl⟩
  exact ⟨j, hj, z, rfl⟩

private lemma le_cycleValB_of_forall_le {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k m : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ) (hm : m ≤ l) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (hBx : (m : ℕ∞) ≤ cycleValB f l k x)
    (hAw : ∀ w ∈ cycleCylinder l σ, (m : ℕ∞) ≤ cycleValA f k w) :
    ∀ y ∈ cycleCylinder l σ, (m : ℕ∞) ≤ cycleValB f l k y := fun y hy ↦ by
  rcases exists_iterate_add_pow_mul_of_mem_cycleCylinder hsp.1 hx hy with ⟨j, _, z, rfl⟩
  let w := (fun u ↦ f.eval u)^[j] x
  have hw : w ∈ cycleCylinder l σ := (mapsTo_cycleCylinder hsp.1).iterate j hx
  have hBw := (cycleValB_iterate_of_splits hsp hx j).2 m hm hBx
  rcases cycleShift_add_pow_mul hsp.1 hw z with ⟨r, hr⟩
  have hby_eq : cycleShift f l k (w + (p : ℤ_[p]) ^ l * z) =
      cycleShift f l k w + (cycleMultiplier f k w - 1) * z + (p : ℤ_[p]) ^ l * r := by
    linear_combination hr
  have hmul_ge : (m : ℕ∞) ≤ PadicInt.enatVal ((cycleMultiplier f k w - 1) * z) := by
    rw [PadicInt.enatVal_mul]; exact (hAw w hw).trans le_self_add
  have hrem_ge : (m : ℕ∞) ≤ PadicInt.enatVal ((p : ℤ_[p]) ^ l * r) := by
    rw [PadicInt.enatVal_mul, PadicInt.enatVal_pow, PadicInt.enatVal_p, mul_one]
    exact (Nat.cast_le.mpr hm).trans le_self_add
  rw [cycleValB_def, hby_eq]
  exact (le_min (le_min hBw hmul_ge) hrem_ge).trans
    ((min_le_min_right _ (PadicInt.enatVal_add_ge_min _ _)).trans (PadicInt.enatVal_add_ge_min _ _))

/-- **Constancy of $B_l$ when $B_l < A_l$ and $B_l < l$**: for a splitting cycle $\sigma$, if one
point in $\mathbb{X}_\sigma$ satisfies $B_l(x) < A_l(x)$ and $B_l(x) < l$, then there is a unique
$B \in \mathbb{N}$ with $1 \le B < l$ such that $B_l(y) = B < A_l(y)$ for all $y \in
\mathbb{X}_\sigma$. -/
theorem existsUnique_cycleValB_eq_of_lt {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ)
    (hex : ∃ x ∈ cycleCylinder l σ,
      cycleValB f l k x < cycleValA f k x ∧ cycleValB f l k x < (l : ℕ∞)) :
    ∃! B : ℕ, 1 ≤ B ∧ B < l ∧
      ∀ y ∈ cycleCylinder l σ, cycleValB f l k y = (B : ℕ∞) ∧ (B : ℕ∞) < cycleValA f k y := by
  rcases hex with ⟨x, hx, hBA, hBl⟩
  have hB1 : (1 : ℕ∞) ≤ cycleValB f l k x := by
    rw [cycleValB_def, ← Nat.cast_one, PadicInt.le_enatVal_iff_pow_dvd, pow_one,
      ← PadicInt.toZMod_eq_zero_iff_dvd]; exact (hsp.2 x hx).2
  let B : ℕ := (cycleValB f l k x).toNat
  have hBx : cycleValB f l k x = (B : ℕ∞) := (ENat.natCast_toNat hBl.ne_top).symm
  have hB_ge : 1 ≤ B := (by exact_mod_cast hBx ▸ hB1)
  have hB_lt : B < l := (by exact_mod_cast hBx ▸ hBl)
  have hA_gt : ∀ w ∈ cycleCylinder l σ, (B : ℕ∞) < cycleValA f k w := fun w hw ↦ by
    rcases lt_or_ge (cycleValA f k x) (l : ℕ∞) with hAlt | hAle
    · rw [(cycleValA_invariance_of_cycle hsp.1 hx hw).1 hAlt]; exact hBx ▸ hBA
    · exact (hBx ▸ hBl).trans_le ((cycleValA_invariance_of_cycle hsp.1 hx hw).2 hAle)
  refine ⟨B, ⟨hB_ge, hB_lt, fun y hy ↦ ?_⟩, fun B' ⟨_, _, hB'⟩ ↦
    by exact_mod_cast ((hB' x hx).1.symm.trans hBx)⟩
  rcases exists_iterate_add_pow_mul_of_mem_cycleCylinder hsp.1 hx hy with ⟨j, _, z, rfl⟩
  let w := (fun u ↦ f.eval u)^[j] x
  have hw : w ∈ cycleCylinder l σ := (mapsTo_cycleCylinder hsp.1).iterate j hx
  have hBw : cycleValB f l k w = (B : ℕ∞) :=
    hBx ▸ (cycleValB_iterate_of_splits hsp hx j).1 (hBx ▸ hBl)
  rcases cycleShift_add_pow_mul hsp.1 hw z with ⟨r, hr⟩
  have hby_eq : cycleShift f l k (w + (p : ℤ_[p]) ^ l * z) =
      cycleShift f l k w + ((cycleMultiplier f k w - 1) * z + (p : ℤ_[p]) ^ l * r) := by
    linear_combination hr
  have hpert_lt : (B : ℕ∞) < PadicInt.enatVal
      ((cycleMultiplier f k w - 1) * z + (p : ℤ_[p]) ^ l * r) :=
    (lt_min (by rw [PadicInt.enatVal_mul]; exact lt_of_lt_of_le (hA_gt w hw) le_self_add)
      (by rw [PadicInt.enatVal_mul, PadicInt.enatVal_pow, PadicInt.enatVal_p, mul_one]
          exact lt_of_lt_of_le (Nat.cast_lt.mpr hB_lt) le_self_add)).trans_le
      (PadicInt.enatVal_add_ge_min _ _)
  have hBy : cycleValB f l k (w + (p : ℤ_[p]) ^ l * z) = (B : ℕ∞) := by
    rw [cycleValB_def, hby_eq, PadicInt.enatVal_add_eq_min_of_ne]
    · rw [← cycleValB_def, hBw, min_eq_left hpert_lt.le]
    · rw [← cycleValB_def, hBw]; exact hpert_lt.ne
  exact ⟨hBy, hA_gt _ hy⟩

/-- **Constancy of $A_l$ when $A_l \le B_l$ and $A_l < l$**: for a splitting cycle $\sigma$, if one
point in $\mathbb{X}_\sigma$ satisfies $A_l(x) \le B_l(x)$ and $A_l(x) < l$, then there is a unique
$A \in \mathbb{N}$ with $1 \le A < l$ such that $A_l(y) = A \le B_l(y)$ for all $y \in
\mathbb{X}_\sigma$. -/
theorem existsUnique_cycleValA_eq_of_le {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ)
    (hex : ∃ x ∈ cycleCylinder l σ,
      cycleValA f k x ≤ cycleValB f l k x ∧ cycleValA f k x < (l : ℕ∞)) :
    ∃! A : ℕ, 1 ≤ A ∧ A < l ∧
      ∀ y ∈ cycleCylinder l σ, cycleValA f k y = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f l k y := by
  rcases hex with ⟨x, hx, hAB, hAl⟩
  have hA1 : (1 : ℕ∞) ≤ cycleValA f k x := by
    rw [cycleValA_def, ← Nat.cast_one, PadicInt.le_enatVal_iff_pow_dvd, pow_one,
      ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_one, sub_eq_zero]; exact (hsp.2 x hx).1
  let A : ℕ := (cycleValA f k x).toNat
  have hAx : cycleValA f k x = (A : ℕ∞) := (ENat.natCast_toNat hAl.ne_top).symm
  have hA_lt : A < l := (by exact_mod_cast hAx ▸ hAl)
  have hAy : ∀ y ∈ cycleCylinder l σ, cycleValA f k y = (A : ℕ∞) := fun y hy ↦
    hAx ▸ (cycleValA_invariance_of_cycle hsp.1 hx hy).1 hAl
  have hBy := le_cycleValB_of_forall_le hsp hA_lt.le hx (hAx ▸ hAB)
    (fun w hw ↦ (hAy w hw).symm.le)
  exact ⟨A, ⟨by exact_mod_cast hAx ▸ hA1, hA_lt, fun y hy ↦ ⟨hAy y hy, hBy y hy⟩⟩,
    fun A' ⟨_, _, hA'⟩ ↦ by exact_mod_cast ((hA' x hx).1.symm.trans hAx)⟩

/-- **Cylinder invariance when $l \le A_l$ and $l \le B_l$**: for a splitting cycle $\sigma$, if
one point $x \in \mathbb{X}_\sigma$ satisfies $l \le A_l(x)$ and $l \le B_l(x)$, then every point
$y \in \mathbb{X}_\sigma$ satisfies $l \le A_l(y)$ and $l \le B_l(y)$. -/
theorem forall_le_cycleValA_and_cycleValB_of_exists {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ)
    (hex : ∃ x ∈ cycleCylinder l σ,
      (l : ℕ∞) ≤ cycleValA f k x ∧ (l : ℕ∞) ≤ cycleValB f l k x) :
    ∀ y ∈ cycleCylinder l σ, (l : ℕ∞) ≤ cycleValA f k y ∧ (l : ℕ∞) ≤ cycleValB f l k y := by
  rcases hex with ⟨x, hx, hAl, hBl⟩
  have hAy : ∀ y ∈ cycleCylinder l σ, (l : ℕ∞) ≤ cycleValA f k y := fun y hy ↦
    (cycleValA_invariance_of_cycle hsp.1 hx hy).2 hAl
  exact fun y hy ↦ ⟨hAy y hy, le_cycleValB_of_forall_le hsp le_rfl hx hBl hAy y hy⟩

private lemma cycleValB_eq_add_one_succ {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hσ : IsCycleAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k τ) {x : ℤ_[p]}
    (hxτ : x ∈ cycleCylinder (l + 1) τ) :
    cycleValB f l k x = 1 + cycleValB f (l + 1) k x := by
  have hxσ := cycleCylinder_subset_of_isLiftAtLevel
    ((isLiftAtLevel_succ_iff_isLiftOfCycle hσ).mpr hτ) hxτ
  have hmul : (p : ℤ_[p]) ^ l * cycleShift f l k x =
      (p : ℤ_[p]) ^ l * ((p : ℤ_[p]) * cycleShift f (l + 1) k x) := by
    rw [← mul_assoc, ← pow_succ, pow_mul_cycleShift hσ hxσ, pow_mul_cycleShift hτ.2 hxτ]
  have hshift_eq := mul_left_cancel₀ (pow_ne_zero l (NeZero.ne (p : ℤ_[p]))) hmul
  rw [cycleValB_def, hshift_eq, PadicInt.enatVal_mul, PadicInt.enatVal_p, cycleValB_def]

private lemma cycleValB_succ_eq_of_eq_succ {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k n : ℕ} {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hσ : IsCycleAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k τ) {x : ℤ_[p]}
    (hxτ : x ∈ cycleCylinder (l + 1) τ) (hB : cycleValB f l k x = ((n + 1 : ℕ) : ℕ∞)) :
    cycleValB f (l + 1) k x = (n : ℕ∞) := by
  have heq := cycleValB_eq_add_one_succ hσ hτ hxτ; rw [hB] at heq
  cases hv : cycleValB f (l + 1) k x with | top => simp [hv] at heq | coe m =>
    rw [hv] at heq; have h1m : 1 + m = n + 1 := by exact_mod_cast heq.symm
    have hm : m = n := (by omega); rw [hm]

private lemma cycleValB_succ_ge_of_succ_le {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k n : ℕ} {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hσ : IsCycleAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k τ) {x : ℤ_[p]}
    (hxτ : x ∈ cycleCylinder (l + 1) τ) (hB : ((n + 1 : ℕ) : ℕ∞) ≤ cycleValB f l k x) :
    (n : ℕ∞) ≤ cycleValB f (l + 1) k x := by
  rw [cycleValB_eq_add_one_succ hσ hτ hxτ] at hB
  cases hv : cycleValB f (l + 1) k x with | top => simp | coe m =>
    rw [hv] at hB; have h1m : n + 1 ≤ 1 + m := by exact_mod_cast hB
    have hnm : n ≤ m := (by omega); exact_mod_cast hnm

private def liftGrowProp {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l₀ k m : ℕ)
    (τ₀ : Finset (ZMod (p ^ l₀))) (L : Finset (Finset (ZMod (p ^ m)))) : Prop :=
  L.card = p ^ (m - l₀) ∧ (L : Set (Finset (ZMod (p ^ m)))).PairwiseDisjoint id ∧
  (∀ ρ ∈ L, IsLiftAtLevel f l₀ m τ₀ k ρ) ∧
  (∀ k' ρ, IsLiftAtLevel f l₀ m τ₀ k' ρ ↔ k' = k ∧ ρ ∈ L) ∧
  cycleCylinder l₀ τ₀ = (⋃ ρ ∈ L, cycleCylinder m ρ) ∧
  (∀ ρ ∈ L, GrowsForeverFromLevel f m k ρ ∧
    Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder m ρ))

private lemma liftGrowProp_biUnion {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k m : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ)
    {L₁ : Finset (Finset (ZMod (p ^ (l + 1))))}
    (hL₁_disj : (L₁ : Set (Finset (ZMod (p ^ (l + 1))))).PairwiseDisjoint id)
    (hL₁_lift : ∀ τ ∈ L₁, IsLiftOfCycle f l σ k τ)
    (L_fn : {τ // τ ∈ L₁} → Finset (Finset (ZMod (p ^ m))))
    (hL_fn : ∀ τ : {τ // τ ∈ L₁}, liftGrowProp f (l + 1) k m τ.1 (L_fn τ)) :
    let L := L₁.attach.biUnion L_fn
    L.card = L₁.card * p ^ (m - (l + 1)) ∧ (L : Set (Finset (ZMod (p ^ m)))).PairwiseDisjoint id ∧
    (∀ ρ ∈ L, IsLiftAtLevel f l m σ k ρ) ∧
    (⋃ τ ∈ L₁, cycleCylinder (l + 1) τ) = (⋃ ρ ∈ L, cycleCylinder m ρ) ∧
    (∀ ρ ∈ L, GrowsForeverFromLevel f m k ρ ∧
      Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder m ρ)) := by
  intro L
  have hL_lift : ∀ ρ ∈ L, IsLiftAtLevel f l m σ k ρ := fun ρ hρ ↦ by
    rcases Finset.mem_biUnion.mp hρ with ⟨τ, _, hρL⟩
    exact ((isLiftAtLevel_succ_iff_isLiftOfCycle hσ).mpr (hL₁_lift τ.1 τ.2)).trans
      ((hL_fn τ).2.2.1 ρ hρL)
  have hL_disj : (L : Set (Finset (ZMod (p ^ m)))).PairwiseDisjoint id := fun ρ₁ h₁ ρ₂ h₂ hne ↦
    (hL_lift ρ₁ h₁).2.1.eq_or_disjoint (hL_lift ρ₂ h₂).2.1 |>.elim
      (fun ⟨heq, _⟩ ↦ False.elim (hne heq)) id
  have hL_pair : (L₁.attach : Set {τ // τ ∈ L₁}).PairwiseDisjoint L_fn :=
    fun τ₁ _ τ₂ _ hne ↦ Finset.disjoint_left.mpr fun ρ hρ₁ hρ₂ ↦ by
      rcases nonempty_cycleCylinder ((hL_fn τ₁).2.2.1 ρ hρ₁).2.1.nonempty with ⟨x, hxρ⟩
      exact Set.disjoint_left.mp (disjoint_cycleCylinder_of_disjoint
        (hL₁_disj τ₁.2 τ₂.2 (fun h ↦ hne (Subtype.ext h))))
        (cycleCylinder_subset_of_isLiftAtLevel ((hL_fn τ₁).2.2.1 ρ hρ₁) hxρ)
        (cycleCylinder_subset_of_isLiftAtLevel ((hL_fn τ₂).2.2.1 ρ hρ₂) hxρ)
  have hL_card : L.card = L₁.card * p ^ (m - (l + 1)) := by
    rw [Finset.card_biUnion (fun τ₁ h₁ τ₂ h₂ hne ↦ hL_pair h₁ h₂ hne),
      Finset.sum_congr rfl fun τ _ ↦ (hL_fn τ).1, Finset.sum_const, Finset.card_attach,
      smul_eq_mul]
  have hL_cyl : (⋃ τ ∈ L₁, cycleCylinder (l + 1) τ) = (⋃ ρ ∈ L, cycleCylinder m ρ) := by
    ext x; simp only [Set.mem_iUnion, exists_prop, L, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Subtype.exists]
    exact ⟨fun ⟨τ, hτL, hxτ⟩ ↦ by
      rcases Set.mem_iUnion₂.mp ((hL_fn ⟨τ, hτL⟩).2.2.2.2.1 ▸ hxτ) with ⟨ρ, hρL, hxρ⟩
      exact ⟨ρ, ⟨τ, hτL, hρL⟩, hxρ⟩,
      fun ⟨ρ, ⟨τ, hτL, hρL⟩, hxρ⟩ ↦
        ⟨τ, hτL, (hL_fn ⟨τ, hτL⟩).2.2.2.2.1 ▸ Set.mem_iUnion₂.mpr ⟨ρ, hρL, hxρ⟩⟩⟩
  exact ⟨hL_card, hL_disj, hL_lift, hL_cyl, fun ρ hρ ↦ by
    rcases Finset.mem_biUnion.mp hρ with ⟨τ, _, hρL⟩; exact (hL_fn τ).2.2.2.2.2 ρ hρL⟩

private lemma exists_finset_cast {p m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (P : ∀ m, Finset (Finset (ZMod (p ^ m))) → Prop)
    (h : ∃ L : Finset (Finset (ZMod (p ^ m₁))), P m₁ L) :
    ∃ L : Finset (Finset (ZMod (p ^ m₂))), P m₂ L := by subst hm; exact h

private lemma isLiftAtLevel_self_iff {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k k' : ℕ}
    {σ τ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) :
    IsLiftAtLevel f l l σ k' τ ↔ k' = k ∧ τ = σ :=
  ⟨fun ⟨_, hτ, him⟩ ↦ by
    have hτ_eq : τ = σ := by simpa using him
    subst hτ_eq; rcases hσ.nonempty with ⟨a, ha⟩
    exact hτ.eq_or_disjoint hσ |>.elim (fun ⟨_, hk'⟩ ↦ ⟨hk', rfl⟩)
      fun hdisj ↦ False.elim (Finset.disjoint_left.mp hdisj ha ha),
  fun ⟨hk', hτ⟩ ↦ hk' ▸ hτ ▸ hσ.isLiftAtLevel_refl⟩

private lemma splitsAtLevel_case_valB_lt_valA_aux :
    ∀ (B : ℕ) {p : ℕ} [Fact p.Prime], 3 ≤ p →
      ∀ {f : ℤ_[p][X]} {l k : ℕ} {σ : Finset (ZMod (p ^ l))},
        SplitsAtLevel f l k σ → 1 ≤ B → B < l →
        (∀ x ∈ cycleCylinder l σ,
          cycleValB f l k x = (B : ℕ∞) ∧ (B : ℕ∞) < cycleValA f k x) →
        (∀ r < B, ∀ k' (τ : Finset (ZMod (p ^ (l + r)))),
          IsLiftAtLevel f l (l + r) σ k' τ → k' = k ∧ SplitsAtLevel f (l + r) k τ) ∧
        ∃ L : Finset (Finset (ZMod (p ^ (l + B)))), liftGrowProp f l k (l + B) σ L := by
  intro B; induction B with
  | zero => intro _ _ _ _ _ _ _ hB0; omega
  | succ B ih =>
    intro p _ hp3 f l k σ hsp _ hBlt hB
    rcases lifts_of_splitsAtLevel hsp with
      ⟨_, L₁, hL₁_card, hL₁_disj, hL₁_lift, hL₁_char, _, hL₁_cyl⟩
    rcases Nat.eq_zero_or_pos B with rfl | hBpos
    · have hG : ∀ τ ∈ L₁, GrowsAtLevel f (l + 1) k τ := fun τ hτL ↦ by
        rw [growsAtLevel_iff_exists]; have hlift := hL₁_lift τ hτL
        rcases nonempty_cycleCylinder hlift.2.nonempty with ⟨x, hxτ⟩
        have hxσ := cycleCylinder_subset_of_isLiftAtLevel
          ((isLiftAtLevel_succ_iff_isLiftOfCycle hsp.1).mpr hlift) hxτ
        exact ⟨hlift.2, x, hxτ, (hsp.2 x hxσ).1, enatVal_eq_zero_iff_toZMod_ne_zero.mp
          (cycleValB_succ_eq_of_eq_succ hsp.1 hlift hxτ (hB x hxσ).1)⟩
      refine ⟨fun r hr k' τ hτ ↦ ?_, L₁, by simpa using hL₁_card, hL₁_disj,
        fun τ hτ ↦ (isLiftAtLevel_succ_iff_isLiftOfCycle hsp.1).mpr (hL₁_lift τ hτ),
        fun k' τ ↦ by rw [isLiftAtLevel_succ_iff_isLiftOfCycle hsp.1]; exact hL₁_char k' τ,
        hL₁_cyl, fun τ hτ ↦ ⟨growsForeverFromLevel_of_growsAtLevel hp3 (by omega) (hG τ hτ),
          isMinimalSubset_of_growsAtLevel hp3 (by omega) (hG τ hτ)⟩⟩
      have hr0 : r = 0 := (by omega)
      subst hr0; rcases (isLiftAtLevel_self_iff hsp.1).mp hτ with ⟨hk', hτ_eq⟩
      exact ⟨hk', hτ_eq ▸ hsp⟩
    · have hτ_sp : ∀ τ ∈ L₁, SplitsAtLevel f (l + 1) k τ ∧
          ∀ x ∈ cycleCylinder (l + 1) τ,
            cycleValB f (l + 1) k x = (B : ℕ∞) ∧ (B : ℕ∞) < cycleValA f k x := fun τ hτL ↦ by
        have hlift := hL₁_lift τ hτL
        have hsub := cycleCylinder_subset_of_isLiftAtLevel
          ((isLiftAtLevel_succ_iff_isLiftOfCycle hsp.1).mpr hlift)
        have hval : ∀ x ∈ cycleCylinder (l + 1) τ,
            cycleValB f (l + 1) k x = (B : ℕ∞) ∧ (B : ℕ∞) < cycleValA f k x := fun x hxτ ↦
          ⟨cycleValB_succ_eq_of_eq_succ hsp.1 hlift hxτ (hB x (hsub hxτ)).1,
            lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) (hB x (hsub hxτ)).2⟩
        refine ⟨⟨hlift.2, fun x hxτ ↦ ⟨(hsp.2 x (hsub hxτ)).1, ?_⟩⟩, hval⟩
        rw [PadicInt.toZMod_eq_zero_iff_dvd, ← pow_one (p : ℤ_[p]),
          ← PadicInt.le_enatVal_iff_pow_dvd, ← cycleValB_def, (hval x hxτ).1]
        exact_mod_cast hBpos
      have hIH (τ : {τ // τ ∈ L₁}) :
          (∀ r < B, ∀ k' (ρ : Finset (ZMod (p ^ (l + 1 + r)))),
            IsLiftAtLevel f (l + 1) (l + 1 + r) τ.1 k' ρ →
              k' = k ∧ SplitsAtLevel f (l + 1 + r) k ρ) ∧
          ∃ Lτ : Finset (Finset (ZMod (p ^ (l + (B + 1))))),
            liftGrowProp f (l + 1) k (l + (B + 1)) τ.1 Lτ := by
        rcases ih hp3 (hτ_sp τ.1 τ.2).1 hBpos (by omega) (hτ_sp τ.1 τ.2).2 with ⟨hr_part, hL_part⟩
        exact ⟨hr_part, exists_finset_cast (show l + 1 + B = l + (B + 1) by omega)
          (liftGrowProp f (l + 1) k · τ.1) hL_part⟩
      choose hr_fn Lτ_fn hLτ_fn using hIH
      rcases liftGrowProp_biUnion hsp.1 hL₁_disj hL₁_lift Lτ_fn hLτ_fn with
        ⟨hL_card, hL_disj, hL_lift, hL_cyl, hL_grow⟩
      let L := L₁.attach.biUnion Lτ_fn
      have hL_card' : L.card = p ^ (l + (B + 1) - l) := by
        rw [hL_card, hL₁_card, show l + (B + 1) - (l + 1) = B by omega,
          show l + (B + 1) - l = B + 1 by omega, pow_succ']
      have hL_char : ∀ k' ρ, IsLiftAtLevel f l (l + (B + 1)) σ k' ρ ↔ k' = k ∧ ρ ∈ L := fun k' ρ ↦
        ⟨fun hρ ↦ by
          rcases isLiftAtLevel_factor hsp.1 hρ (Nat.le_succ l) (by omega) with ⟨_, h12, h23, _, _⟩
          rw [isLiftAtLevel_succ_iff_isLiftOfCycle hsp.1, hL₁_char] at h12
          rcases h12 with ⟨_, hτL⟩
          rcases ((hLτ_fn ⟨_, hτL⟩).2.2.2.1 k' ρ).mp h23 with ⟨hk', hρL⟩
          exact ⟨hk', Finset.mem_biUnion.mpr ⟨⟨_, hτL⟩, Finset.mem_attach _ _, hρL⟩⟩,
        fun ⟨hk', hρ⟩ ↦ hk' ▸ hL_lift ρ hρ⟩
      refine ⟨fun r hr k' ρ hρ ↦ ?_, L, hL_card', hL_disj, hL_lift, hL_char, hL₁_cyl.trans hL_cyl,
        hL_grow⟩
      rcases r with _ | r
      · rcases (isLiftAtLevel_self_iff hsp.1).mp hρ with ⟨hk', hρ_eq⟩; exact ⟨hk', hρ_eq ▸ hsp⟩
      · rcases isLiftAtLevel_factor hsp.1 hρ (Nat.le_succ l) (by omega) with ⟨_, h12, h23, _, _⟩
        rw [isLiftAtLevel_succ_iff_isLiftOfCycle hsp.1, hL₁_char] at h12
        rcases h12 with ⟨_, hτL⟩
        let τ₀ := ρ.image
          (ZMod.castHom (pow_dvd_pow p (by omega : l + 1 ≤ l + (r + 1))) (ZMod (p ^ (l + 1))))
        have hcast_r : ∀ {m₂ : ℕ} (hm : l + 1 + r = m₂) (ρ' : Finset (ZMod (p ^ m₂))),
            IsLiftAtLevel f (l + 1) m₂ τ₀ k' ρ' → k' = k ∧ SplitsAtLevel f m₂ k ρ' :=
          fun {m₂} hm ↦ by subst hm; exact fun ρ' hρ' ↦ hr_fn ⟨τ₀, hτL⟩ r (by omega) k' ρ' hρ'
        exact hcast_r (show l + 1 + r = l + (r + 1) by omega) ρ h23

/-- If $p \ge 3$, $\sigma$ splits at level $l$, and on $\mathbb{X}_\sigma$ we have
$B_l(x) = B < A_l(x)$ and $B < l$, then $1 \le B$, every lift up to level $l + B - 1$ has length
$k$ and splits, and at level $l + B$ the lifts form $p^B$ pairwise-disjoint $k$-cycles partitioning
$\mathbb{X}_\sigma$, each of which grows forever and has a minimal cylinder. -/
theorem splitsAtLevel_case_valB_lt_valA {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {f : ℤ_[p][X]}
    {l k B : ℕ} {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ) (hB_lt_l : B < l)
    (hB : ∀ x ∈ cycleCylinder l σ,
      cycleValB f l k x = (B : ℕ∞) ∧ (B : ℕ∞) < cycleValA f k x) :
    1 ≤ B ∧
      (∀ r < B, ∀ k' (τ : Finset (ZMod (p ^ (l + r)))),
        IsLiftAtLevel f l (l + r) σ k' τ → k' = k ∧ SplitsAtLevel f (l + r) k τ) ∧
      ∃ L : Finset (Finset (ZMod (p ^ (l + B)))),
        L.card = p ^ B ∧ (L : Set (Finset (ZMod (p ^ (l + B))))).PairwiseDisjoint id ∧
        (∀ τ ∈ L, IsLiftAtLevel f l (l + B) σ k τ) ∧
        (∀ k' τ, IsLiftAtLevel f l (l + B) σ k' τ ↔ k' = k ∧ τ ∈ L) ∧
        cycleCylinder l σ = (⋃ τ ∈ L, cycleCylinder (l + B) τ) ∧
        (∀ τ ∈ L, GrowsForeverFromLevel f (l + B) k τ ∧
          Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder (l + B) τ)) := by
  rcases nonempty_cycleCylinder hsp.1.nonempty with ⟨x, hx⟩
  have hB1 : 1 ≤ B := by
    have h1 : (1 : ℕ∞) ≤ cycleValB f l k x := by
      rw [cycleValB_def, ← Nat.cast_one, PadicInt.le_enatVal_iff_pow_dvd, pow_one,
        ← PadicInt.toZMod_eq_zero_iff_dvd]; exact (hsp.2 x hx).2
    rw [(hB x hx).1] at h1; exact_mod_cast h1
  rcases splitsAtLevel_case_valB_lt_valA_aux B hp3 hsp hB1 hB_lt_l hB with
    ⟨hr, L, hcard, hdisj, hlift, hchar, hcyl, hgrow⟩
  exact ⟨hB1, hr, L, by simpa [Nat.add_sub_cancel_left] using hcard, hdisj, hlift, hchar, hcyl,
    hgrow⟩

/-- Existential wrapper for `splitsAtLevel_case_valB_lt_valA` using cylinder constancy of
$B_l$. -/
theorem splitsAtLevel_case_valB_lt_valA_of_exists {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : ℤ_[p][X]} {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ)
    (hex : ∃ x ∈ cycleCylinder l σ,
      cycleValB f l k x < cycleValA f k x ∧ cycleValB f l k x < (l : ℕ∞)) :
    ∃ B : ℕ, 1 ≤ B ∧ B < l ∧
      (∀ x ∈ cycleCylinder l σ, cycleValB f l k x = (B : ℕ∞) ∧ (B : ℕ∞) < cycleValA f k x) ∧
      (∀ r < B, ∀ k' (τ : Finset (ZMod (p ^ (l + r)))),
        IsLiftAtLevel f l (l + r) σ k' τ → k' = k ∧ SplitsAtLevel f (l + r) k τ) ∧
      ∃ L : Finset (Finset (ZMod (p ^ (l + B)))),
        L.card = p ^ B ∧ (L : Set (Finset (ZMod (p ^ (l + B))))).PairwiseDisjoint id ∧
        (∀ τ ∈ L, IsLiftAtLevel f l (l + B) σ k τ) ∧
        (∀ k' τ, IsLiftAtLevel f l (l + B) σ k' τ ↔ k' = k ∧ τ ∈ L) ∧
        cycleCylinder l σ = (⋃ τ ∈ L, cycleCylinder (l + B) τ) ∧
        (∀ τ ∈ L, GrowsForeverFromLevel f (l + B) k τ ∧
          Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder (l + B) τ)) := by
  rcases (existsUnique_cycleValB_eq_of_lt hsp hex).exists with ⟨B, hB1, hBlt, hB⟩
  rcases splitsAtLevel_case_valB_lt_valA hp3 hsp hBlt hB with ⟨_, hr, hL⟩
  exact ⟨B, hB1, hBlt, hB, hr, hL⟩

/-- If $p \ge 3$, $\sigma$ splits at level $l$, and on $\mathbb{X}_\sigma$ we have
$A_l(x) = A \le B_l(x)$ and $A < l$, then $1 \le A$, there is a unique $k$-lift $\tau_0$ at level
$l + 1$ that splits with $A \le B_{l+1}$, while the remaining $p - 1$ lifts of $\sigma$ at level
$l + 1$ split $A - 1$ times and their $(p - 1) p^{A - 1}$ lifts at level $l + A$ partition
$\mathbb{X}_\sigma \setminus \mathbb{X}_{\tau_0}$ and grow forever with minimal cylinders. -/
theorem splitsAtLevel_case_valA_le_valB {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {f : ℤ_[p][X]}
    {l k A : ℕ} {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ) (hA_lt_l : A < l)
    (hA : ∀ x ∈ cycleCylinder l σ,
      cycleValA f k x = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f l k x) :
    1 ≤ A ∧
      ∃ τ₀ : Finset (ZMod (p ^ (l + 1))),
        IsLiftOfCycle f l σ k τ₀ ∧ SplitsAtLevel f (l + 1) k τ₀ ∧
        (∀ x ∈ cycleCylinder (l + 1) τ₀,
          cycleValA f k x = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f (l + 1) k x) ∧
        (∀ τ', IsLiftOfCycle f l σ k τ' → SplitsAtLevel f (l + 1) k τ' →
          (∀ x ∈ cycleCylinder (l + 1) τ',
            cycleValA f k x = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f (l + 1) k x) → τ' = τ₀) ∧
        (∀ τ, IsLiftOfCycle f l σ k τ → τ ≠ τ₀ →
          ∀ r < A - 1, ∀ k' (ρ : Finset (ZMod (p ^ (l + 1 + r)))),
            IsLiftAtLevel f (l + 1) (l + 1 + r) τ k' ρ →
            k' = k ∧ SplitsAtLevel f (l + 1 + r) k ρ) ∧
        ∃ L : Finset (Finset (ZMod (p ^ (l + A)))),
          L.card = (p - 1) * p ^ (A - 1) ∧
          (L : Set (Finset (ZMod (p ^ (l + A))))).PairwiseDisjoint id ∧
          (∀ ρ ∈ L, IsLiftAtLevel f l (l + A) σ k ρ) ∧
          cycleCylinder l σ \ cycleCylinder (l + 1) τ₀ = (⋃ ρ ∈ L, cycleCylinder (l + A) ρ) ∧
          (∀ ρ ∈ L, GrowsForeverFromLevel f (l + A) k ρ ∧
            Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder (l + A) ρ)) := by
  rcases hsp.1.nonempty with ⟨a₀, ha₀⟩
  let x₀ : ℤ_[p] := (a₀.val : ℤ_[p])
  have hx₀ : x₀ ∈ cycleCylinder l σ := mem_cycleCylinder_natCast_val ha₀
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℕ∞) ≤ cycleValA f k x₀ := by
      rw [cycleValA_def, ← Nat.cast_one, PadicInt.le_enatVal_iff_pow_dvd, pow_one,
        ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_one, sub_eq_zero]; exact (hsp.2 x₀ hx₀).1
    rw [(hA x₀ hx₀).1] at h1; exact_mod_cast h1
  rcases hA x₀ hx₀ with ⟨hAx₀, hBx₀⟩
  have hA_dvd : (p : ℤ_[p]) ^ A ∣ cycleMultiplier f k x₀ - 1 :=
    (PadicInt.le_enatVal_iff_pow_dvd _ A).mp (by rw [← hAx₀, cycleValA_def])
  have hA_ndvd := (enatVal_eq_natCast_iff.mp hAx₀).2
  have hB_dvd := (PadicInt.le_enatVal_iff_pow_dvd _ A).mp hBx₀
  let u := divideByPPow p A (cycleMultiplier f k x₀ - 1)
  let c₀ := divideByPPow p A (cycleShift f l k x₀)
  have hu_spec : (p : ℤ_[p]) ^ A * u = cycleMultiplier f k x₀ - 1 := pow_mul_divideByPPow hA_dvd
  have hc₀_spec : (p : ℤ_[p]) ^ A * c₀ = cycleShift f l k x₀ := pow_mul_divideByPPow hB_dvd
  have hu0 : PadicInt.toZMod u ≠ 0 := by
    rw [ne_eq, PadicInt.toZMod_eq_zero_iff_dvd, ← pow_one (p : ℤ_[p]), ← sub_zero u,
      dvd_sub_divideByPPow_iff hA_dvd 0, mul_zero, sub_zero]; exact hA_ndvd
  have hBl_step : ∀ z : ℤ_[p], (p : ℤ_[p]) ^ (A + 1) ∣
      cycleShift f l k (x₀ + (p : ℤ_[p]) ^ l * z) - (p : ℤ_[p]) ^ A * (c₀ + u * z) := fun z ↦ by
    have hdvd := (pow_dvd_pow (p : ℤ_[p]) (by omega : A + 1 ≤ l)).trans
      (cycleShift_add_pow_mul hsp.1 hx₀ z)
    convert hdvd using 2; rw [← hu_spec, ← hc₀_spec]; ring
  rcases lifts_of_splitsAtLevel hsp with
    ⟨_, L₁, hL₁_card, hL₁_disj, hL₁_lift, hL₁_char, hL₁_bi, hL₁_cyl⟩
  let t₀ : ZMod p := -(PadicInt.toZMod c₀) * (PadicInt.toZMod u)⁻¹
  have hy₀_mem : fiberLift l a₀ t₀ ∈ cycleLiftSet l σ := by
    rw [mem_cycleLiftSet_iff, castHom_fiberLift]; exact ha₀
  rw [hL₁_bi, Finset.mem_biUnion] at hy₀_mem
  rcases hy₀_mem with ⟨τ₀, hτ₀L, hy₀τ₀⟩
  have ht₀_eq : PadicInt.toZMod c₀ + PadicInt.toZMod u * t₀ = 0 := by
    have hmul := mul_inv_cancel₀ hu0; dsimp only [t₀]; linear_combination -PadicInt.toZMod c₀ * hmul
  have hfiber_val : ∀ τ ∈ L₁, ∃ t : ZMod p,
      fiberLift l a₀ t ∈ τ ∧ ∀ t' : ZMod p, fiberLift l a₀ t' ∈ τ → t' = t := fun τ hτL ↦ by
    let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l))
    have him : τ.image π = σ := (dvd_of_isLiftOfCycle hsp.1 (hL₁_lift τ hτL)).2
    rcases Finset.mem_image.mp (him ▸ ha₀) with ⟨w, hwτ, hπw⟩
    rcases exists_fiberLift_of_castHom_eq hπw with ⟨t, hwt⟩; rw [hwt] at hwτ
    refine ⟨t, hwτ, fun t' ht' ↦ fiberLift_injective l a₀ (Finset.injOn_of_card_image_eq
      (by rw [him, hsp.1.card_eq, (hL₁_lift τ hτL).2.card_eq]) ht' hwτ
      (by rw [castHom_fiberLift, castHom_fiberLift]))⟩
  have hfiber_char : ∀ τ ∈ L₁, ∀ t : ZMod p, fiberLift l a₀ t ∈ τ → (t = t₀ ↔ τ = τ₀) :=
    fun τ hτL t htτ ↦ ⟨fun htt₀ ↦ by
      subst htt₀; exact hL₁_disj.eq_or_disjoint hτL hτ₀L |>.elim id
        fun hdisj ↦ False.elim (Finset.disjoint_left.mp hdisj htτ hy₀τ₀),
    fun hττ₀ ↦ by
      subst hττ₀; rcases hfiber_val τ hτ₀L with ⟨t', _, huniq⟩
      exact (huniq t htτ).trans (huniq t₀ hy₀τ₀).symm⟩
  let liftPt (t : ZMod p) : ℤ_[p] := x₀ + (p : ℤ_[p]) ^ l * (t.val : ℤ_[p])
  have hpt_mem : ∀ {τ} {t : ZMod p}, fiberLift l a₀ t ∈ τ →
      liftPt t ∈ cycleCylinder (l + 1) τ := fun htτ ↦ by
    rw [mem_cycleCylinder_iff, toZModPow_add_pow_mul_eq_fiberLift, map_natCast,
      ZMod.natCast_zmod_val]; exact htτ
  have hτ₀_prop : SplitsAtLevel f (l + 1) k τ₀ ∧ ∀ x ∈ cycleCylinder (l + 1) τ₀,
      cycleValA f k x = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f (l + 1) k x := by
    let xt₀ := liftPt t₀
    have hxt₀_mem := hpt_mem hy₀τ₀
    have hxt₀_σ := cycleCylinder_subset_of_isLiftAtLevel
      ((isLiftAtLevel_succ_iff_isLiftOfCycle hsp.1).mpr (hL₁_lift τ₀ hτ₀L)) hxt₀_mem
    have hcu_zero : PadicInt.toZMod (c₀ + u * (t₀.val : ℤ_[p])) = 0 := by
      simpa only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val] using ht₀_eq
    have hdvd_A1 : (p : ℤ_[p]) ^ (A + 1) ∣ cycleShift f l k xt₀ := by
      have hd1 : (p : ℤ_[p]) ^ (A + 1) ∣ (p : ℤ_[p]) ^ A * (c₀ + u * (t₀.val : ℤ_[p])) := by
        rw [pow_succ]; exact mul_dvd_mul_left _ ((PadicInt.toZMod_eq_zero_iff_dvd _).mp hcu_zero)
      convert dvd_add (hBl_step (t₀.val : ℤ_[p])) hd1 using 1; ring
    have hB_xt₀ := cycleValB_succ_ge_of_succ_le hsp.1 (hL₁_lift τ₀ hτ₀L) hxt₀_mem
      ((PadicInt.le_enatVal_iff_pow_dvd _ (A + 1)).mpr hdvd_A1)
    have hsp₀ : SplitsAtLevel f (l + 1) k τ₀ := by
      rw [splitsAtLevel_iff_exists]
      refine ⟨(hL₁_lift τ₀ hτ₀L).2, xt₀, hxt₀_mem, (hsp.2 xt₀ hxt₀_σ).1, ?_⟩
      rw [PadicInt.toZMod_eq_zero_iff_dvd, ← pow_one (p : ℤ_[p]),
        ← PadicInt.le_enatVal_iff_pow_dvd, ← cycleValB_def]
      exact (Nat.cast_le.mpr hA1).trans hB_xt₀
    have hA_xt₀ : cycleValA f k xt₀ = (A : ℕ∞) := (hA xt₀ hxt₀_σ).1
    rcases (existsUnique_cycleValA_eq_of_le hsp₀ ⟨xt₀, hxt₀_mem, hA_xt₀.symm ▸ hB_xt₀,
      hA_xt₀.symm ▸ (Nat.cast_lt.mpr (by omega : A < l + 1))⟩).exists with ⟨A', _, _, hA'⟩
    have hAeq : A' = A := by
      have h1 := (hA' xt₀ hxt₀_mem).1; rw [hA_xt₀] at h1; exact_mod_cast h1.symm
    subst hAeq; exact ⟨hsp₀, hA'⟩
  have hother_witness : ∀ τ ∈ L₁, τ ≠ τ₀ → ∃ xt ∈ cycleCylinder (l + 1) τ,
      xt ∈ cycleCylinder l σ ∧ cycleValB f (l + 1) k xt = ((A - 1 : ℕ) : ℕ∞) :=
    fun τ hτL hne ↦ by
      rcases hfiber_val τ hτL with ⟨t, htτ, _⟩
      have ht_ne : t ≠ t₀ := fun htt₀ ↦ hne ((hfiber_char τ hτL t htτ).mp htt₀)
      let xt := liftPt t; have hxt_mem := hpt_mem htτ
      have hxt_σ := cycleCylinder_subset_of_isLiftAtLevel
        ((isLiftAtLevel_succ_iff_isLiftOfCycle hsp.1).mpr (hL₁_lift τ hτL)) hxt_mem
      have hcu_ne : PadicInt.toZMod (c₀ + u * (t.val : ℤ_[p])) ≠ 0 := by
        simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val]
        intro h0; exact ht_ne (mul_left_cancel₀ hu0 (by linear_combination h0 - ht₀_eq))
      have hval_cu : PadicInt.enatVal ((p : ℤ_[p]) ^ A * (c₀ + u * (t.val : ℤ_[p]))) =
          (A : ℕ∞) := by
        rw [PadicInt.enatVal_mul, PadicInt.enatVal_pow, PadicInt.enatVal_p, mul_one,
          enatVal_eq_zero_iff_toZMod_ne_zero.mpr hcu_ne, add_zero]
      have hBl_xt : cycleValB f l k xt = (((A - 1) + 1 : ℕ) : ℕ∞) := by
        rw [Nat.sub_add_cancel hA1]
        have hdiff_val : ((A + 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal
            (cycleShift f l k xt - (p : ℤ_[p]) ^ A * (c₀ + u * (t.val : ℤ_[p]))) :=
          (PadicInt.le_enatVal_iff_pow_dvd _ (A + 1)).mpr (hBl_step (t.val : ℤ_[p]))
        have hsplit : cycleShift f l k xt = (p : ℤ_[p]) ^ A * (c₀ + u * (t.val : ℤ_[p])) +
            (cycleShift f l k xt - (p : ℤ_[p]) ^ A * (c₀ + u * (t.val : ℤ_[p]))) := by ring
        have hne_val : PadicInt.enatVal ((p : ℤ_[p]) ^ A * (c₀ + u * (t.val : ℤ_[p]))) ≠
            PadicInt.enatVal
              (cycleShift f l k xt - (p : ℤ_[p]) ^ A * (c₀ + u * (t.val : ℤ_[p]))) := by
          rw [hval_cu]; exact (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self A)) hdiff_val).ne
        rw [cycleValB_def, hsplit, PadicInt.enatVal_add_eq_min_of_ne hne_val, hval_cu,
          min_eq_left (le_trans (Nat.cast_le.mpr (Nat.le_succ A)) hdiff_val)]
      exact ⟨xt, hxt_mem, hxt_σ,
        cycleValB_succ_eq_of_eq_succ hsp.1 (hL₁_lift τ hτL) hxt_mem hBl_xt⟩
  have hother (τ : {τ // τ ∈ L₁.erase τ₀}) :
      (∀ r < A - 1, ∀ k' (ρ : Finset (ZMod (p ^ (l + 1 + r)))),
        IsLiftAtLevel f (l + 1) (l + 1 + r) τ.1 k' ρ →
        k' = k ∧ SplitsAtLevel f (l + 1 + r) k ρ) ∧
      ∃ Lτ : Finset (Finset (ZMod (p ^ (l + A)))), liftGrowProp f (l + 1) k (l + A) τ.1 Lτ := by
    have hτL := Finset.mem_of_mem_erase τ.2
    rcases hother_witness τ.1 hτL (Finset.ne_of_mem_erase τ.2) with ⟨xt, hxt_mem, hxt_σ, hB_succ⟩
    rcases Nat.eq_or_lt_of_le hA1 with hAeq1 | hA2
    · have hB0 : PadicInt.toZMod (cycleShift f (l + 1) k xt) ≠ 0 := by
        rw [← enatVal_eq_zero_iff_toZMod_ne_zero, ← cycleValB_def, hB_succ, ← hAeq1]; rfl
      have hgrow : GrowsAtLevel f (l + 1) k τ.1 :=
        growsAtLevel_iff_exists.mpr ⟨(hL₁_lift τ.1 hτL).2, xt, hxt_mem, (hsp.2 xt hxt_σ).1, hB0⟩
      refine ⟨fun r hr ↦ False.elim (by omega),
        exists_finset_cast (show l + 1 = l + A by omega) (liftGrowProp f (l + 1) k · τ.1)
          ⟨{τ.1}, by simp, Finset.coe_singleton τ.1 ▸ Set.pairwiseDisjoint_singleton τ.1 id,
            fun ρ hρ ↦ (Finset.mem_singleton.mp hρ) ▸ (hL₁_lift τ.1 hτL).2.isLiftAtLevel_refl,
            fun k' ρ ↦ by rw [isLiftAtLevel_self_iff (hL₁_lift τ.1 hτL).2, Finset.mem_singleton],
            by simp, fun ρ hρ ↦ (Finset.mem_singleton.mp hρ) ▸
              ⟨growsForeverFromLevel_of_growsAtLevel hp3 (by omega : 2 ≤ l + 1) hgrow,
                isMinimalSubset_of_growsAtLevel hp3 (by omega : 2 ≤ l + 1) hgrow⟩⟩⟩
    · have hspτ : SplitsAtLevel f (l + 1) k τ.1 := by
        rw [splitsAtLevel_iff_exists]
        refine ⟨(hL₁_lift τ.1 hτL).2, xt, hxt_mem, (hsp.2 xt hxt_σ).1, ?_⟩
        rw [PadicInt.toZMod_eq_zero_iff_dvd, ← pow_one (p : ℤ_[p]),
          ← PadicInt.le_enatVal_iff_pow_dvd, ← cycleValB_def, hB_succ, ← Nat.cast_one,
          Nat.cast_le]; omega
      rcases existsUnique_cycleValB_eq_of_lt hspτ ⟨xt, hxt_mem,
        by rw [hB_succ, (hA xt hxt_σ).1, Nat.cast_lt]; omega,
        by rw [hB_succ, Nat.cast_lt]; omega⟩ with ⟨B', ⟨_, hB'lt, hB'⟩, _⟩
      have hB'eq : B' = A - 1 := by
        have h1 := (hB' xt hxt_mem).1; rw [hB_succ] at h1; exact_mod_cast h1.symm
      subst hB'eq
      rcases splitsAtLevel_case_valB_lt_valA hp3 hspτ hB'lt hB' with
        ⟨_, hr_part, Lτ, hcard, hdisj, hlift, hchar, hcyl, hgrow⟩
      refine ⟨hr_part, exists_finset_cast (show l + 1 + (A - 1) = l + A by omega)
        (liftGrowProp f (l + 1) k · τ.1)
        ⟨Lτ, by simpa [Nat.add_sub_cancel_left] using hcard, hdisj, hlift, hchar, hcyl, hgrow⟩⟩
  have huniq : ∀ τ', IsLiftOfCycle f l σ k τ' → SplitsAtLevel f (l + 1) k τ' →
      (∀ x ∈ cycleCylinder (l + 1) τ',
        cycleValA f k x = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f (l + 1) k x) → τ' = τ₀ :=
    fun τ' hτ' _ hτ'val ↦ by_contra fun hne ↦ by
      rcases hother_witness τ' ((hL₁_char k τ').mp hτ').2 hne with ⟨xt, hxt_mem, _, hB_succ⟩
      have hle := (hτ'val xt hxt_mem).2; rw [hB_succ, Nat.cast_le] at hle; omega
  choose hr_fn L_sub hL_sub using hother
  let L_rest := L₁.erase τ₀
  rcases liftGrowProp_biUnion hsp.1 (hL₁_disj.subset (Finset.erase_subset _ _))
    (fun τ hτ ↦ hL₁_lift τ (Finset.mem_of_mem_erase hτ)) L_sub hL_sub with
    ⟨hL_card, hL_disj, hL_lift, hL_cyl, hL_grow⟩
  have hL_card' : (L_rest.attach.biUnion L_sub).card = (p - 1) * p ^ (A - 1) := by
    rw [hL_card, Finset.card_erase_of_mem hτ₀L, hL₁_card, show l + A - (l + 1) = A - 1 by omega]
  have hrest_cyl : cycleCylinder l σ \ cycleCylinder (l + 1) τ₀ =
      ⋃ τ ∈ L_rest, cycleCylinder (l + 1) τ := by
    rw [hL₁_cyl]; ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, L_rest,
      Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨⟨τ, hτL, hxτ⟩, hx0⟩ ↦ ⟨τ, ⟨fun h ↦ hx0 (h ▸ hxτ), hτL⟩, hxτ⟩,
      fun ⟨τ, ⟨hne, hτL⟩, hxτ⟩ ↦ ⟨⟨τ, hτL, hxτ⟩, fun hx0 ↦ Set.disjoint_left.mp
        (disjoint_cycleCylinder_of_disjoint (hL₁_disj hτL hτ₀L hne)) hxτ hx0⟩⟩
  exact ⟨hA1, τ₀, hL₁_lift τ₀ hτ₀L, hτ₀_prop.1, hτ₀_prop.2, huniq,
    fun τ hτ hne ↦ hr_fn ⟨τ, Finset.mem_erase.mpr ⟨hne, ((hL₁_char k τ).mp hτ).2⟩⟩,
    L_rest.attach.biUnion L_sub, hL_card', hL_disj, hL_lift, hrest_cyl.trans hL_cyl, hL_grow⟩

/-- Existential wrapper for `splitsAtLevel_case_valA_le_valB` using cylinder constancy of
$A_l$. -/
theorem splitsAtLevel_case_valA_le_valB_of_exists {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : ℤ_[p][X]} {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ)
    (hex : ∃ x ∈ cycleCylinder l σ,
      cycleValA f k x ≤ cycleValB f l k x ∧ cycleValA f k x < (l : ℕ∞)) :
    ∃ A : ℕ, 1 ≤ A ∧ A < l ∧
      (∀ x ∈ cycleCylinder l σ, cycleValA f k x = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f l k x) ∧
      ∃ τ₀ : Finset (ZMod (p ^ (l + 1))),
        IsLiftOfCycle f l σ k τ₀ ∧ SplitsAtLevel f (l + 1) k τ₀ ∧
        (∀ x ∈ cycleCylinder (l + 1) τ₀,
          cycleValA f k x = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f (l + 1) k x) ∧
        (∀ τ', IsLiftOfCycle f l σ k τ' → SplitsAtLevel f (l + 1) k τ' →
          (∀ x ∈ cycleCylinder (l + 1) τ',
            cycleValA f k x = (A : ℕ∞) ∧ (A : ℕ∞) ≤ cycleValB f (l + 1) k x) → τ' = τ₀) ∧
        (∀ τ, IsLiftOfCycle f l σ k τ → τ ≠ τ₀ →
          ∀ r < A - 1, ∀ k' (ρ : Finset (ZMod (p ^ (l + 1 + r)))),
            IsLiftAtLevel f (l + 1) (l + 1 + r) τ k' ρ →
            k' = k ∧ SplitsAtLevel f (l + 1 + r) k ρ) ∧
        ∃ L : Finset (Finset (ZMod (p ^ (l + A)))),
          L.card = (p - 1) * p ^ (A - 1) ∧
          (L : Set (Finset (ZMod (p ^ (l + A))))).PairwiseDisjoint id ∧
          (∀ ρ ∈ L, IsLiftAtLevel f l (l + A) σ k ρ) ∧
          cycleCylinder l σ \ cycleCylinder (l + 1) τ₀ = (⋃ ρ ∈ L, cycleCylinder (l + A) ρ) ∧
          (∀ ρ ∈ L, GrowsForeverFromLevel f (l + A) k ρ ∧
            Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder (l + A) ρ)) := by
  rcases (existsUnique_cycleValA_eq_of_le hsp hex).exists with ⟨A, hA1, hAlt, hA⟩
  rcases splitsAtLevel_case_valA_le_valB hp3 hsp hAlt hA with ⟨_, hrest⟩
  exact ⟨A, hA1, hAlt, hA, hrest⟩

private lemma splitsAtLevel_case_level_le_at {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ)
    (hle : ∀ x ∈ cycleCylinder l σ,
      (l : ℕ∞) ≤ cycleValA f k x ∧ (l : ℕ∞) ≤ cycleValB f l k x) (r : ℕ) (hr : r ≤ l) :
    ∃ L : Finset (Finset (ZMod (p ^ (l + r)))),
      L.card = p ^ r ∧ (L : Set (Finset (ZMod (p ^ (l + r))))).PairwiseDisjoint id ∧
      (∀ τ ∈ L, IsLiftAtLevel f l (l + r) σ k τ) ∧
      (∀ k' τ, IsLiftAtLevel f l (l + r) σ k' τ ↔ k' = k ∧ τ ∈ L) ∧
      cycleCylinder l σ = ⋃ τ ∈ L, cycleCylinder (l + r) τ := by
  let m := l + r
  have hm1 : 1 ≤ m := by dsimp [m]; have := hsp.1.one_le_level; omega
  let π : ZMod (p ^ m) →+* ZMod (p ^ l) := ZMod.castHom (pow_dvd_pow p (Nat.le_add_right l r)) _
  let Fseq : ∀ n : ℕ, Finset (ZMod (p ^ (l + n))) := fun n ↦ Finset.univ.filter fun y ↦
    ZMod.castHom (pow_dvd_pow p (Nat.le_add_right l n)) (ZMod (p ^ l)) y ∈ σ
  have hF_card : ∀ n : ℕ, (Fseq n).card = p ^ n * σ.card := fun n ↦ by
    induction n with
    | zero => rw [show Fseq 0 = σ by ext y; simp [Fseq], pow_zero, one_mul]
    | succ n ih =>
      have heq_succ : Fseq (n + 1) = cycleLiftSet (l + n) (Fseq n) := by
        ext y; simp only [Fseq, mem_cycleLiftSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [castHom_pow_comp_apply (Nat.le_add_right l n) (Nat.le_succ (l + n)) y]
      rw [heq_succ, card_cycleLiftSet, ih, ← mul_assoc, ← pow_succ']
  have hmaps : Set.MapsTo (evalModPow f m) (Fseq r : Set (ZMod (p ^ m)))
      (Fseq r : Set (ZMod (p ^ m))) := fun y hy ↦ by
    simp only [Fseq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [castHom_evalModPow f (Nat.le_add_right l r)]; exact hsp.1.evalModPow_mem hy
  have hmin : ∀ y ∈ Fseq r, Function.minimalPeriod (evalModPow f m) y = k := fun y hy ↦ by
    simp only [Fseq, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) m) y with ⟨x, rfl⟩
    have hxσ : x ∈ cycleCylinder l σ := by
      rw [mem_cycleCylinder_iff, ← PadicInt.cast_toZModPow l m (Nat.le_add_right l r) x]; exact hy
    have hdvd_m : (p : ℤ_[p]) ^ m ∣ (fun z ↦ f.eval z)^[k] x - x :=
      (pow_dvd_pow (p : ℤ_[p]) (by omega : m ≤ 2 * l)).trans (by
        rw [← pow_mul_cycleShift hsp.1 hxσ, two_mul, pow_add]
        exact mul_dvd_mul_left _ ((PadicInt.le_enatVal_iff_pow_dvd _ l).mp (hle x hxσ).2))
    have hper_k : Function.IsPeriodicPt (evalModPow f m) k (PadicInt.toZModPow m x) := by
      change (evalModPow f m)^[k] (PadicInt.toZModPow m x) = PadicInt.toZModPow m x
      rw [evalModPow_iterate_toZModPow, eq_comm, PadicInt.toZModPow_eq_iff_dvd_sub]; exact hdvd_m
    refine dvd_antisymm hper_k.minimalPeriod_dvd ?_
    have hper_l : Function.IsPeriodicPt (evalModPow f l)
        (Function.minimalPeriod (evalModPow f m) (PadicInt.toZModPow m x))
        (PadicInt.toZModPow l x) := by
      change (evalModPow f l)^[_] (PadicInt.toZModPow l x) = PadicInt.toZModPow l x
      rw [← PadicInt.cast_toZModPow l m (Nat.le_add_right l r) x, ← ZMod.castHom_apply,
        ← castHom_evalModPow_iterate f (Nat.le_add_right l r), Function.iterate_minimalPeriod]
    exact (hsp.1.minimalPeriod_eq hxσ) ▸ hper_l.minimalPeriod_dvd
  rcases cyclePartition_of_forall_minimalPeriod hm1 hsp.1.one_le_length hmaps hmin with
    ⟨L, hcard_L, hL_disj, hL_prop, hbi, hchar_L⟩
  have hL_lift : ∀ τ ∈ L, IsLiftAtLevel f l m σ k τ := fun τ hτ ↦
    ⟨Nat.le_add_right l r, (hL_prop τ hτ).2, Finset.Subset.antisymm
      (fun a ha ↦ by rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩
                     exact (Finset.mem_filter.mp ((hL_prop τ hτ).1 hz)).2)
      (fun a ha ↦ by
        rcases (hL_prop τ hτ).2.nonempty with ⟨y, hyτ⟩
        have hπy : π y ∈ σ := (Finset.mem_filter.mp ((hL_prop τ hτ).1 hyτ)).2
        rcases Finset.mem_image.mp ((hsp.1.forall_mem (π y) hπy).2.2 ▸ ha) with ⟨j, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(evalModPow f m)^[j] y,
          (hL_prop τ hτ).2.evalModPow_iterate_mem j hyτ,
          castHom_evalModPow_iterate f (Nat.le_add_right l r) j y⟩)⟩
  have hcard : L.card = p ^ r := by
    rw [hF_card r, hsp.1.card_eq] at hcard_L
    exact Nat.eq_of_mul_eq_mul_right hsp.1.one_le_length hcard_L
  refine ⟨L, hcard, hL_disj, hL_lift, fun k' τ ↦
    ⟨fun hτ ↦ hchar_L k' τ (fun z hz ↦ by
      rcases hτ with ⟨_, _, him⟩
      simp only [Fseq, Finset.mem_filter, Finset.mem_univ, true_and]
      change π z ∈ σ; rw [← him]; exact Finset.mem_image_of_mem π hz) hτ.2.1,
    fun ⟨hk', hτL⟩ ↦ hk' ▸ hL_lift τ hτL⟩, by
    rw [← biUnion_cycleCylinder_eq, ← hbi]; ext x
    simp only [Fseq, mem_cycleCylinder_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.castHom_apply, PadicInt.cast_toZModPow l m (Nat.le_add_right l r)]⟩

/-- If $\sigma$ splits at level $l$ and $l \le A_l(x), B_l(x)$ on $\mathbb{X}_\sigma$, then for
every $r < l$, every lift of $\sigma$ at level $l + r$ has length $k$ and splits, and at level
$2 l$ the lifts form $p^l$ pairwise-disjoint $k$-cycles partitioning $\mathbb{X}_\sigma$. -/
theorem splitsAtLevel_case_level_le {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ)
    (hle : ∀ x ∈ cycleCylinder l σ,
      (l : ℕ∞) ≤ cycleValA f k x ∧ (l : ℕ∞) ≤ cycleValB f l k x) :
    (∀ r < l, ∀ k' (τ : Finset (ZMod (p ^ (l + r)))),
      IsLiftAtLevel f l (l + r) σ k' τ → k' = k ∧ SplitsAtLevel f (l + r) k τ) ∧
      ∃ L : Finset (Finset (ZMod (p ^ (2 * l)))),
        L.card = p ^ l ∧ (L : Set (Finset (ZMod (p ^ (2 * l))))).PairwiseDisjoint id ∧
        (∀ τ ∈ L, IsLiftAtLevel f l (2 * l) σ k τ) ∧
        (∀ k' τ, IsLiftAtLevel f l (2 * l) σ k' τ ↔ k' = k ∧ τ ∈ L) ∧
        cycleCylinder l σ = ⋃ τ ∈ L, cycleCylinder (2 * l) τ := by
  refine ⟨fun r hr k' τ hτ ↦ ?_, exists_finset_cast (show l + l = 2 * l by omega)
    (fun m L ↦ L.card = p ^ l ∧ (L : Set (Finset (ZMod (p ^ m)))).PairwiseDisjoint id ∧
      (∀ τ ∈ L, IsLiftAtLevel f l m σ k τ) ∧
      (∀ k' τ, IsLiftAtLevel f l m σ k' τ ↔ k' = k ∧ τ ∈ L) ∧
      cycleCylinder l σ = ⋃ τ ∈ L, cycleCylinder m τ)
    (splitsAtLevel_case_level_le_at hsp hle l le_rfl)⟩
  rcases splitsAtLevel_case_level_le_at hsp hle r hr.le with ⟨_, _, _, hL_lift, hL_char, _⟩
  rcases (hL_char k' τ).mp hτ with ⟨hk', hτL⟩; refine ⟨hk', ?_⟩
  rw [splitsAtLevel_iff_exists]; have hlift := hL_lift τ hτL
  rcases nonempty_cycleCylinder hlift.2.1.nonempty with ⟨x, hxτ⟩
  have hxσ := cycleCylinder_subset_of_isLiftAtLevel hlift hxτ
  have hdvd_lr1 : (p : ℤ_[p]) ^ (l + r + 1) ∣ (fun y ↦ f.eval y)^[k] x - x :=
    (pow_dvd_pow (p : ℤ_[p]) (by omega : l + r + 1 ≤ 2 * l)).trans (by
      rw [← pow_mul_cycleShift hsp.1 hxσ, two_mul, pow_add]
      exact mul_dvd_mul_left _ ((PadicInt.le_enatVal_iff_pow_dvd _ l).mp (hle x hxσ).2))
  have hb_lr : (p : ℤ_[p]) ∣ cycleShift f (l + r) k x := by
    rw [← pow_one (p : ℤ_[p]), ← sub_zero (cycleShift f (l + r) k x), cycleShift_def,
      dvd_sub_divideByPPow_iff (dvd_iterate_sub_of_mem_cycleCylinder hlift.2.1 hxτ) 0,
      mul_zero, sub_zero]; exact hdvd_lr1
  exact ⟨hlift.2.1, x, hxτ, (hsp.2 x hxσ).1, (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hb_lr⟩

/-- Existential wrapper for `splitsAtLevel_case_level_le` using cylinder invariance of
$l \le A_l, B_l$. -/
theorem splitsAtLevel_case_level_le_of_exists {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hsp : SplitsAtLevel f l k σ)
    (hex : ∃ x ∈ cycleCylinder l σ,
      (l : ℕ∞) ≤ cycleValA f k x ∧ (l : ℕ∞) ≤ cycleValB f l k x) :
    (∀ r < l, ∀ k' (τ : Finset (ZMod (p ^ (l + r)))),
      IsLiftAtLevel f l (l + r) σ k' τ → k' = k ∧ SplitsAtLevel f (l + r) k τ) ∧
      ∃ L : Finset (Finset (ZMod (p ^ (2 * l)))),
        L.card = p ^ l ∧ (L : Set (Finset (ZMod (p ^ (2 * l))))).PairwiseDisjoint id ∧
        (∀ τ ∈ L, IsLiftAtLevel f l (2 * l) σ k τ) ∧
        (∀ k' τ, IsLiftAtLevel f l (2 * l) σ k' τ ↔ k' = k ∧ τ ∈ L) ∧
        cycleCylinder l σ = ⋃ τ ∈ L, cycleCylinder (2 * l) τ :=
  splitsAtLevel_case_level_le hsp (forall_le_cycleValA_and_cycleValB_of_exists hsp hex)

end Proposition26

end Papers.arxiv_1909_05605
