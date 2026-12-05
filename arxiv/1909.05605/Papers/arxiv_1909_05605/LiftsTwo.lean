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

public import Papers.arxiv_1909_05605.Cycles

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Cycle Lift Behavior for $p = 2$

This module formalizes under standard Lean axioms the $p = 2$ cycle-lift dynamics of
Section 2.2 and Section 3 of Myunghyun Jung and Donggyun Kim, *Dynamic Structures of Monomials on
$p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`):

1. **Multiplier and lift helpers**: additivity of `cycleMultiplier`, doubling congruences modulo
   $2^{l+2}$, projection of multi-level lifts, and the general doubling and splitting-partition
   lemmas for cycles over $\mathbb{Z}_2$.
2. **Strongly growing cycles**: unique doubling of lifts at every level $l + m$, preservation of
   strong growth, and minimality of `cycleCylinder l σ` (`isMinimalSubset_of_stronglyGrowsAtLevel`).
3. **Strongly splitting cycles**: exact binary splitting through levels $l + r$ ($r < s$) into
   $2^r$ strongly splitting lifts, and strong growth and minimality of all $2^s$ lifts at level
   $l + s$ (`lifts_of_stronglySplitsAtLevel`).
4. **Weakly growing and weakly splitting cycles**: unique doubling of weakly growing cycles to
   strongly splitting lifts (`stronglySplitsAtLevel_of_weaklyGrowsAtLevel`), and the splitting of
   weakly splitting cycles into one weakly splitting lift and one weakly growing lift whose lift at
   level $n + 2$ strongly splits (`exists_lifts_of_weaklySplitsAtLevel`).
5. **Growing-tails cycles**: periodic orbits and attracting-basin containment for $p = 2$
   (`exists_periodicOrbit_of_growsTailsAtLevelTwo`).

## Main declarations

- `Papers.arxiv_1909_05605.cycleMultiplier_add`,
  `Papers.arxiv_1909_05605.toZModPow_le_cycleMultiplier_two_mul`,
  `Papers.arxiv_1909_05605.exists_splitting_lifts_of_toZMod_cycleShift_eq_zero`.
- `Papers.arxiv_1909_05605.stronglyGrowsAtLevel_cycleLiftSet`,
  `Papers.arxiv_1909_05605.exists_unique_lift_stronglyGrowsAtLevel`,
  `Papers.arxiv_1909_05605.isLiftAtLevel_of_stronglyGrowsAtLevel`,
  `Papers.arxiv_1909_05605.isMinimalSubset_of_stronglyGrowsAtLevel`.
- `Papers.arxiv_1909_05605.isLiftAtLevel_stronglySplitsAtLevel_lt`,
  `Papers.arxiv_1909_05605.isLiftAtLevel_stronglyGrowsAtLevel_eq`,
  `Papers.arxiv_1909_05605.lifts_of_stronglySplitsAtLevel`.
- `Papers.arxiv_1909_05605.stronglySplitsAtLevel_of_weaklyGrowsAtLevel`,
  `Papers.arxiv_1909_05605.exists_lifts_of_weaklySplitsAtLevel`.
- `Papers.arxiv_1909_05605.exists_periodicOrbit_of_growsTailsAtLevelTwo`,
  `Papers.arxiv_1909_05605.padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevelTwo`.

## Source correspondence

- Section 2.2, Proposition 2.3 (1):
  `stronglyGrowsAtLevel_cycleLiftSet`, `exists_unique_lift_stronglyGrowsAtLevel`,
  `isLiftAtLevel_of_stronglyGrowsAtLevel`, `isMinimalSubset_of_stronglyGrowsAtLevel`.
- Section 2.2, Proposition 2.3 (2):
  `isLiftAtLevel_stronglySplitsAtLevel_lt`, `isLiftAtLevel_stronglyGrowsAtLevel_eq`,
  `lifts_of_stronglySplitsAtLevel`.
- Section 2.2, Proposition 2.3 (3):
  `stronglySplitsAtLevel_of_weaklyGrowsAtLevel`.
- Section 2.2, Proposition 2.3 (4) and Section 3, Proposition 3.4:
  `exists_lifts_of_weaklySplitsAtLevel`.
- Section 2.2, Proposition 2.3 (5):
  `exists_periodicOrbit_of_growsTailsAtLevelTwo`,
  `padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevelTwo`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. Multiplier, Doubling, Projection, and Splitting Helpers -/

section Helpers

/-- Multiplicativity of `cycleMultiplier` across concatenated iterate blocks. -/
theorem cycleMultiplier_add {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (k₁ k₂ : ℕ) (x : ℤ_[p]) :
    cycleMultiplier f (k₁ + k₂) x =
      cycleMultiplier f k₁ x * cycleMultiplier f k₂ ((fun y ↦ f.eval y)^[k₁] x) := by
  simp only [cycleMultiplier_def, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [add_comm k₁ j, Function.iterate_add_apply]

/-- Doubling formula for `cycleMultiplier` at `2 * k`. -/
theorem cycleMultiplier_two_mul {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (k : ℕ) (x : ℤ_[p]) :
    cycleMultiplier f (2 * k) x =
      cycleMultiplier f k x * cycleMultiplier f k ((fun y ↦ f.eval y)^[k] x) := by
  rw [two_mul, cycleMultiplier_add]

/-- On `cycleCylinder l σ`, the reduction modulo $p^m$ ($m \le l$) of the doubled cycle
multiplier at $2k$ is the square of the reduction at $k$. -/
theorem toZModPow_le_cycleMultiplier_two_mul {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {m l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hml : m ≤ l) (hσ : IsCycleAtLevel f l k σ)
    {x : ℤ_[p]} (hx : x ∈ cycleCylinder l σ) :
    PadicInt.toZModPow m (cycleMultiplier f (2 * k) x) =
      PadicInt.toZModPow m (cycleMultiplier f k x) ^ 2 := by
  have hfx : (fun y ↦ f.eval y)^[k] x ∈ cycleCylinder l σ :=
    (mapsTo_cycleCylinder hσ).iterate k hx
  rw [cycleMultiplier_two_mul, map_mul,
    toZModPow_le_cycleMultiplier_eq_of_mem_cycleCylinder hml hσ hfx hx, sq]

private lemma two_dvd_iff_toZMod (x : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  simpa using (PadicInt.toZMod_eq_zero_iff_dvd x).symm

private lemma two_pow_dvd_iff_toZModPow (n : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  simpa using (PadicInt.toZModPow_eq_zero_iff_dvd n x).symm

private lemma toZModPow_two_eq_iff_dvd_sub (n : ℕ) {x y : ℤ_[2]} :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (2 : ℤ_[2]) ^ n ∣ y - x := by
  simpa using PadicInt.toZModPow_eq_iff_dvd_sub (p := 2) n

private lemma two_pow_dvd_iff_le_enatVal (n : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ n ∣ x ↔ (n : ℕ∞) ≤ PadicInt.enatVal x := by
  simpa using (PadicInt.le_enatVal_iff_pow_dvd x n).symm

private lemma dvd_sub_divideByPPow_two_iff {l m : ℕ} {x : ℤ_[2]}
    (hx : (2 : ℤ_[2]) ^ l ∣ x) (q : ℤ_[2]) :
    (2 : ℤ_[2]) ^ m ∣ divideByPPow 2 l x - q ↔
      (2 : ℤ_[2]) ^ (l + m) ∣ x - (2 : ℤ_[2]) ^ l * q := by
  simpa using dvd_sub_divideByPPow_iff (p := 2) (by simpa using hx) q

private lemma dvd_iterate_two_mul_sub {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hl : 2 ≤ l) (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) :
    (p : ℤ_[p]) ^ (l + 2) ∣
      (fun y ↦ f.eval y)^[2 * k] x -
        (x + (p : ℤ_[p]) ^ l * (cycleShift f l k x * (1 + cycleMultiplier f k x))) := by
  have htay := dvd_iterate_add_pow_mul_sub hσ hx (cycleShift f l k x)
  rw [pow_mul_cycleShift hσ hx, add_sub_cancel, ← Function.iterate_add_apply, ← two_mul] at htay
  have hpow : (p : ℤ_[p]) ^ (l + 2) ∣ (p : ℤ_[p]) ^ (2 * l) := pow_dvd_pow _ (by omega)
  refine hpow.trans ?_
  convert htay using 2
  ring

private lemma isLiftAtLevel_proj {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l L₁ L₂ k' : ℕ}
    {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ L₂))}
    (hl1 : l ≤ L₁) (hL1 : 1 ≤ L₁) (h12 : L₁ ≤ L₂) (hτ : IsLiftAtLevel f l L₂ σ k' τ) :
    ∃ k'' : ℕ, k'' ∣ k' ∧
      IsLiftAtLevel f l L₁ σ k''
        (τ.image (ZMod.castHom (pow_dvd_pow p h12) (ZMod (p ^ L₁)))) ∧
      IsLiftAtLevel f L₁ L₂
        (τ.image (ZMod.castHom (pow_dvd_pow p h12) (ZMod (p ^ L₁)))) k' τ := by
  rcases hτ with ⟨hle, hcyc, him⟩
  let π := ZMod.castHom (pow_dvd_pow p h12) (ZMod (p ^ L₁))
  let τ' : Finset (ZMod (p ^ L₁)) := τ.image π
  rcases hcyc.nonempty with ⟨y, hyτ⟩
  rcases hcyc.forall_mem y hyτ with ⟨hyk', -, hτ_eq⟩
  have hper : Function.IsPeriodicPt (evalModPow f L₁) k' (π y) := by
    change (evalModPow f L₁)^[k'] (π y) = π y
    rw [← castHom_evalModPow_iterate f h12 k' y, hyk']
  let k'' : ℕ := Function.minimalPeriod (evalModPow f L₁) (π y)
  have hk''_pos : 1 ≤ k'' := hper.minimalPeriod_pos hcyc.one_le_length
  have hk''_dvd : k'' ∣ k' := hper.minimalPeriod_dvd
  have hk''_le : k'' ≤ k' := Nat.le_of_dvd hcyc.one_le_length hk''_dvd
  have hτ'_eq : τ' = (Finset.range k'').image (fun j ↦ (evalModPow f L₁)^[j] (π y)) := by
    refine Finset.Subset.antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · rcases Finset.mem_image.mp ha with ⟨z, hzτ, rfl⟩
      rcases Finset.mem_image.mp (hτ_eq ▸ hzτ) with ⟨j, _, rfl⟩
      rw [castHom_evalModPow_iterate f h12 j y]
      have hmin_per : Function.IsPeriodicPt (evalModPow f L₁) k'' (π y) :=
        Function.iterate_minimalPeriod
      rw [← hmin_per.iterate_mod_apply j]
      exact Finset.mem_image.mpr ⟨j % k'', Finset.mem_range.mpr (Nat.mod_lt j hk''_pos), rfl⟩
    · rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine Finset.mem_image.mpr ⟨(evalModPow f L₂)^[j] y, ?_,
        castHom_evalModPow_iterate f h12 j y⟩
      rw [hτ_eq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le hj hk''_le), rfl⟩
  have hcyc' : IsCycleAtLevel f L₁ k'' τ' := by
    rw [hτ'_eq]
    exact isCycleAtLevel_of_minimalPeriod hL1 hk''_pos rfl
  have him' : τ'.image (ZMod.castHom (pow_dvd_pow p hl1) (ZMod (p ^ l))) = σ := by
    rw [← him, Finset.image_image]
    refine Finset.image_congr fun z _ ↦ ?_
    rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) L₂) z with ⟨x, rfl⟩
    dsimp only [Function.comp_apply, π]
    rw [ZMod.castHom_apply, ZMod.castHom_apply, PadicInt.cast_toZModPow L₁ L₂ h12,
      ZMod.castHom_apply, PadicInt.cast_toZModPow l L₁ hl1, PadicInt.cast_toZModPow l L₂ hle]
  exact ⟨k'', hk''_dvd, ⟨hl1, hcyc', him'⟩, ⟨h12, hcyc, rfl⟩⟩

private lemma zmod_two_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide

private lemma injOn_castHom_of_isLiftOfCycle_same {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hσ : IsCycleAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k τ) :
    Set.InjOn (ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l))) (τ : Set _) := by
  exact Finset.injOn_of_card_image_eq
    (by rw [(dvd_of_isLiftOfCycle hσ hτ).2, hσ.card_eq, hτ.2.card_eq])

private lemma not_two_pow_succ_dvd_two_pow (l : ℕ) : ¬ (2 : ℤ_[2]) ^ (l + 1) ∣ (2 : ℤ_[2]) ^ l := by
  intro hdvd
  rw [pow_succ, ← mul_one ((2 : ℤ_[2]) ^ l), mul_assoc, one_mul] at hdvd
  have h21 : (2 : ℤ_[2]) ∣ 1 :=
    (mul_dvd_mul_iff_left (pow_ne_zero l (NeZero.ne (2 : ℤ_[2])))).mp hdvd
  have h0 : (1 : ZMod 2) = 0 := by simpa using (two_dvd_iff_toZMod 1).mp h21
  exact one_ne_zero h0

private lemma isLiftOfCycle_unique_doubling {f : ℤ_[2][X]} {l k : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hσ : IsCycleAtLevel f l k σ)
    (hb_odd : ∀ x ∈ cycleCylinder l σ, PadicInt.toZMod (cycleShift f l k x) = 1)
    (h2k : ∀ x ∈ cycleCylinder l σ,
      (2 : ℤ_[2]) ^ (l + 1) ∣ (fun y ↦ f.eval y)^[2 * k] x - x) :
    IsLiftOfCycle f l σ (2 * k) (cycleLiftSet l σ) ∧
      ∀ k' τ, IsLiftOfCycle f l σ k' τ → τ = cycleLiftSet l σ ∧ k' = 2 * k := by
  have hmin_all : ∀ y ∈ cycleLiftSet l σ,
      Function.minimalPeriod (evalModPow f (l + 1)) y = 2 * k := by
    intro y hy
    rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) (l + 1)) y with ⟨x, rfl⟩
    have hx : x ∈ cycleCylinder l σ := by
      simpa [mem_cycleLiftSet_iff, ZMod.castHom_apply,
        PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l)] using hy
    have hper2k : Function.IsPeriodicPt (evalModPow f (l + 1)) (2 * k)
        (PadicInt.toZModPow (l + 1) x) := by
      change (evalModPow f (l + 1))^[2 * k] (PadicInt.toZModPow (l + 1) x) =
        PadicInt.toZModPow (l + 1) x
      rw [evalModPow_iterate_toZModPow, toZModPow_two_eq_iff_dvd_sub, dvd_sub_comm]
      exact h2k x hx
    have hnotk : (evalModPow f (l + 1))^[k] (PadicInt.toZModPow (l + 1) x) ≠
        PadicInt.toZModPow (l + 1) x := by
      intro heq
      rw [evalModPow_iterate_toZModPow, toZModPow_two_eq_iff_dvd_sub, dvd_sub_comm] at heq
      rw [← pow_mul_cycleShift hσ hx, pow_succ] at heq
      have h2b : (2 : ℤ_[2]) ∣ cycleShift f l k x :=
        (mul_dvd_mul_iff_left (pow_ne_zero l (NeZero.ne (2 : ℤ_[2])))).mp heq
      have h0 := (two_dvd_iff_toZMod _).mp h2b
      rw [hb_odd x hx] at h0
      exact one_ne_zero h0
    let d := Function.minimalPeriod (evalModPow f (l + 1)) (PadicInt.toZModPow (l + 1) x)
    have hd_dvd : d ∣ 2 * k := hper2k.minimalPeriod_dvd
    have hper_proj : Function.IsPeriodicPt (evalModPow f l) d (PadicInt.toZModPow l x) := by
      change (evalModPow f l)^[d] (PadicInt.toZModPow l x) = PadicInt.toZModPow l x
      rw [← PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l) x, ← ZMod.castHom_apply,
        ← castHom_evalModPow_iterate f (Nat.le_succ l) d,
        show (evalModPow f (l + 1))^[d] (PadicInt.toZModPow (l + 1) x) =
          PadicInt.toZModPow (l + 1) x from Function.iterate_minimalPeriod]
    have hk_dvd : k ∣ d := (hσ.minimalPeriod_eq hx) ▸ hper_proj.minimalPeriod_dvd
    rcases hk_dvd with ⟨m, hm⟩
    rw [hm] at hd_dvd
    have hm_dvd : m ∣ 2 :=
      (Nat.mul_dvd_mul_iff_left hσ.one_le_length).mp (by simpa [mul_comm] using hd_dvd)
    rcases (Nat.dvd_prime Nat.prime_two).mp hm_dvd with rfl | rfl
    · exfalso
      have hd_eq : d = k := by simpa using hm
      exact hnotk (hd_eq ▸ Function.iterate_minimalPeriod)
    · simpa [mul_comm] using hm
  have hcyc : IsCycleAtLevel f (l + 1) (2 * k) (cycleLiftSet l σ) := by
    rcases nonempty_cycleCylinder hσ.nonempty with ⟨x₀, hx₀⟩
    let y₀ := PadicInt.toZModPow (l + 1) x₀
    have hy₀ : y₀ ∈ cycleLiftSet l σ := by
      simpa [y₀, mem_cycleLiftSet_iff, ZMod.castHom_apply,
        PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l)] using hx₀
    let O := (Finset.range (2 * k)).image (fun j ↦ (evalModPow f (l + 1))^[j] y₀)
    have hO_cyc : IsCycleAtLevel f (l + 1) (2 * k) O :=
      isCycleAtLevel_of_minimalPeriod (by omega) (by have := hσ.one_le_length; omega)
        (hmin_all y₀ hy₀)
    have hO_sub : O ⊆ cycleLiftSet l σ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      exact (mapsTo_evalModPow_cycleLiftSet hσ).iterate j hy₀
    have hO_eq : O = cycleLiftSet l σ :=
      Finset.eq_of_subset_of_card_le hO_sub
        (by rw [card_cycleLiftSet, hσ.card_eq, hO_cyc.card_eq])
    rwa [← hO_eq]
  refine ⟨⟨Finset.Subset.refl _, hcyc⟩, fun k' τ hτ ↦ ?_⟩
  rcases hτ.2.nonempty with ⟨z, hzτ⟩
  rcases hτ.2.eq_or_disjoint hcyc with hEq | hDisj
  · exact hEq
  · exact False.elim (Finset.disjoint_left.mp hDisj hzτ (hτ.1 hzτ))

/-- General binary-splitting partition theorem over $\mathbb{Z}_2$: whenever a level-$l$
$k$-cycle $\sigma$ satisfies $b_l(x) \equiv 0 \pmod 2$ for all $x \in \mathbb{X}_\sigma$, every
element of `cycleLiftSet l σ` has minimal period $k$ under `evalModPow f (l + 1)`, and
`cycleLiftSet l σ` partitions into exactly two disjoint level-$(l + 1)$ lifts $\tau_1, \tau_2$
of length $k$. -/
theorem exists_splitting_lifts_of_toZMod_cycleShift_eq_zero {f : ℤ_[2][X]} {l k : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hσ : IsCycleAtLevel f l k σ)
    (hb_even : ∀ x ∈ cycleCylinder l σ, PadicInt.toZMod (cycleShift f l k x) = 0) :
    (∀ y ∈ cycleLiftSet l σ, Function.minimalPeriod (evalModPow f (l + 1)) y = k) ∧
      ∃ τ₁ τ₂ : Finset (ZMod (2 ^ (l + 1))),
        τ₁ ≠ τ₂ ∧ Disjoint τ₁ τ₂ ∧ τ₁ ∪ τ₂ = cycleLiftSet l σ ∧
        (∀ k' τ, IsLiftOfCycle f l σ k' τ ↔ k' = k ∧ (τ = τ₁ ∨ τ = τ₂)) := by
  let π := ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ l)) (ZMod (2 ^ l))
  have hmin_all : ∀ y ∈ cycleLiftSet l σ,
      Function.minimalPeriod (evalModPow f (l + 1)) y = k := by
    intro y hy
    rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) (l + 1)) y with ⟨x, rfl⟩
    have hx : x ∈ cycleCylinder l σ := by
      simpa [mem_cycleLiftSet_iff, ZMod.castHom_apply,
        PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l)] using hy
    have h2b : (2 : ℤ_[2]) ∣ cycleShift f l k x :=
      (two_dvd_iff_toZMod _).mpr (hb_even x hx)
    have hperk : Function.IsPeriodicPt (evalModPow f (l + 1)) k
        (PadicInt.toZModPow (l + 1) x) := by
      change (evalModPow f (l + 1))^[k] (PadicInt.toZModPow (l + 1) x) =
        PadicInt.toZModPow (l + 1) x
      rw [evalModPow_iterate_toZModPow, toZModPow_two_eq_iff_dvd_sub, dvd_sub_comm,
        ← pow_mul_cycleShift hσ hx, pow_succ]
      exact mul_dvd_mul_left ((2 : ℤ_[2]) ^ l) h2b
    let d := Function.minimalPeriod (evalModPow f (l + 1)) (PadicInt.toZModPow (l + 1) x)
    have hd_dvd : d ∣ k := hperk.minimalPeriod_dvd
    have hper_proj : Function.IsPeriodicPt (evalModPow f l) d (PadicInt.toZModPow l x) := by
      change (evalModPow f l)^[d] (PadicInt.toZModPow l x) = PadicInt.toZModPow l x
      rw [← PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l) x, ← ZMod.castHom_apply,
        ← castHom_evalModPow_iterate f (Nat.le_succ l) d,
        show (evalModPow f (l + 1))^[d] (PadicInt.toZModPow (l + 1) x) =
          PadicInt.toZModPow (l + 1) x from Function.iterate_minimalPeriod]
    have hk_dvd : k ∣ d := (hσ.minimalPeriod_eq hx) ▸ hper_proj.minimalPeriod_dvd
    exact Nat.dvd_antisymm hd_dvd hk_dvd
  rcases nonempty_cycleCylinder hσ.nonempty with ⟨x₀, hx₀⟩
  let x₁ : ℤ_[2] := x₀ + (2 : ℤ_[2]) ^ l
  have hx₁ : x₁ ∈ cycleCylinder l σ := by
    have hmem : x₁ ∈ padicBall 2 x₀ l := mem_padicBall_iff_exists.mpr ⟨1, by simp [x₁]⟩
    rwa [mem_cycleCylinder_iff, mem_padicBall_iff_toZModPow.mp hmem]
  let y₀ := PadicInt.toZModPow (l + 1) x₀
  let y₁ := PadicInt.toZModPow (l + 1) x₁
  have hy₀ : y₀ ∈ cycleLiftSet l σ := by
    simpa [y₀, mem_cycleLiftSet_iff, ZMod.castHom_apply,
      PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l)] using hx₀
  have hy₁ : y₁ ∈ cycleLiftSet l σ := by
    simpa [y₁, mem_cycleLiftSet_iff, ZMod.castHom_apply,
      PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l)] using hx₁
  have hy_ne : y₀ ≠ y₁ := fun heq ↦ by
    have hdvd : (2 : ℤ_[2]) ^ (l + 1) ∣ x₁ - x₀ :=
      (toZModPow_two_eq_iff_dvd_sub (l + 1)).mp heq
    rw [show x₁ - x₀ = (2 : ℤ_[2]) ^ l by simp [x₁]] at hdvd
    exact not_two_pow_succ_dvd_two_pow l hdvd
  have hproj_eq : π y₀ = π y₁ := by
    simp only [π, y₀, y₁, ZMod.castHom_apply,
      PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l)]
    have hmem : x₁ ∈ padicBall 2 x₀ l := mem_padicBall_iff_exists.mpr ⟨1, by simp [x₁]⟩
    exact (mem_padicBall_iff_toZModPow.mp hmem).symm
  let τ₁ := (Finset.range k).image (fun j ↦ (evalModPow f (l + 1))^[j] y₀)
  let τ₂ := (Finset.range k).image (fun j ↦ (evalModPow f (l + 1))^[j] y₁)
  have hcyc₁ : IsCycleAtLevel f (l + 1) k τ₁ :=
    isCycleAtLevel_of_minimalPeriod (by omega) hσ.one_le_length (hmin_all y₀ hy₀)
  have hcyc₂ : IsCycleAtLevel f (l + 1) k τ₂ :=
    isCycleAtLevel_of_minimalPeriod (by omega) hσ.one_le_length (hmin_all y₁ hy₁)
  have hsub₁ : τ₁ ⊆ cycleLiftSet l σ := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact (mapsTo_evalModPow_cycleLiftSet hσ).iterate j hy₀
  have hsub₂ : τ₂ ⊆ cycleLiftSet l σ := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact (mapsTo_evalModPow_cycleLiftSet hσ).iterate j hy₁
  have hlift₁ : IsLiftOfCycle f l σ k τ₁ := ⟨hsub₁, hcyc₁⟩
  have hlift₂ : IsLiftOfCycle f l σ k τ₂ := ⟨hsub₂, hcyc₂⟩
  have hy₀_mem : y₀ ∈ τ₁ := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hσ.one_le_length, rfl⟩
  have hy₁_mem : y₁ ∈ τ₂ := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hσ.one_le_length, rfl⟩
  have hy₁_not : y₁ ∉ τ₁ := fun hy₁τ₁ ↦
    hy_ne (injOn_castHom_of_isLiftOfCycle_same hσ hlift₁ hy₀_mem hy₁τ₁ hproj_eq)
  have hne : τ₁ ≠ τ₂ := fun heq ↦ hy₁_not (heq ▸ hy₁_mem)
  have hdisj : Disjoint τ₁ τ₂ := by
    rcases hcyc₁.eq_or_disjoint hcyc₂ with ⟨hEq, -⟩ | hD
    · exact False.elim (hne hEq)
    · exact hD
  have hunion : τ₁ ∪ τ₂ = cycleLiftSet l σ := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset hsub₁ hsub₂) ?_
    rw [Finset.card_union_of_disjoint hdisj, hcyc₁.card_eq, hcyc₂.card_eq, card_cycleLiftSet,
      hσ.card_eq, two_mul]
  refine ⟨hmin_all, τ₁, τ₂, hne, hdisj, hunion, fun k' τ ↦ ⟨fun hτ ↦ ?_, ?_⟩⟩
  · rcases hτ.2.nonempty with ⟨z, hzτ⟩
    have hz_union : z ∈ τ₁ ∪ τ₂ := hunion ▸ hτ.1 hzτ
    rcases Finset.mem_union.mp hz_union with hz₁ | hz₂
    · rcases hτ.2.eq_or_disjoint hcyc₁ with ⟨hEq, hk'⟩ | hD
      · exact ⟨hk', Or.inl hEq⟩
      · exact False.elim (Finset.disjoint_left.mp hD hzτ hz₁)
    · rcases hτ.2.eq_or_disjoint hcyc₂ with ⟨hEq, hk'⟩ | hD
      · exact ⟨hk', Or.inr hEq⟩
      · exact False.elim (Finset.disjoint_left.mp hD hzτ hz₂)
  · rintro ⟨rfl, rfl | rfl⟩
    · exact hlift₁
    · exact hlift₂

end Helpers

/-! ### 2. Strongly Growing Cycles ($p = 2$) -/

section StronglyGrowing

/-- One-step lift theorem for a strongly growing cycle at level $l \ge 2$: `cycleLiftSet l σ` is
the unique lift of $\sigma$ at level $l + 1$, has length $2k$, and strongly grows at level $l + 1$.
-/
theorem stronglyGrowsAtLevel_cycleLiftSet {f : ℤ_[2][X]} {l k : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hl : 2 ≤ l) (hsg : StronglyGrowsAtLevel f l k σ) :
    IsLiftOfCycle f l σ (2 * k) (cycleLiftSet l σ) ∧
      StronglyGrowsAtLevel f (l + 1) (2 * k) (cycleLiftSet l σ) ∧
      ∀ k' τ, IsLiftOfCycle f l σ k' τ → τ = cycleLiftSet l σ ∧ k' = 2 * k := by
  rcases hsg with ⟨hσ, hcond⟩
  have hshift_mod : ∀ x ∈ cycleCylinder l σ,
      (2 : ℤ_[2]) ^ (l + 2) ∣
        (fun y ↦ f.eval y)^[2 * k] x - x - (2 : ℤ_[2]) ^ (l + 1) := by
    intro x hx
    rcases hcond x hx with ⟨ha, hb⟩
    have ha4 : (2 : ℤ_[2]) ^ 2 ∣ cycleMultiplier f k x - 1 := by
      rw [two_pow_dvd_iff_toZModPow, map_sub, map_one, ha, sub_self]
    have hb2 : (2 : ℤ_[2]) ∣ cycleShift f l k x - 1 := by
      rw [two_dvd_iff_toZMod, map_sub, map_one, hb, sub_self]
    rcases ha4 with ⟨q, hq⟩
    rcases hb2 with ⟨r, hr⟩
    have hmul : cycleShift f l k x * (1 + cycleMultiplier f k x) =
        2 + 4 * (r + q + 2 * r * q) := by
      have ha' : cycleMultiplier f k x = 1 + (2 : ℤ_[2]) ^ 2 * q := eq_add_of_sub_eq' hq
      have hb' : cycleShift f l k x = 1 + 2 * r := eq_add_of_sub_eq' hr
      rw [ha', hb']
      ring
    have ht : (2 : ℤ_[2]) ^ (l + 2) ∣
        (fun y ↦ f.eval y)^[2 * k] x -
          (x + (2 : ℤ_[2]) ^ l * (cycleShift f l k x * (1 + cycleMultiplier f k x))) := by
      simpa using dvd_iterate_two_mul_sub hl hσ hx
    rw [hmul] at ht
    have heq : (fun y ↦ f.eval y)^[2 * k] x - x - (2 : ℤ_[2]) ^ (l + 1) =
        ((fun y ↦ f.eval y)^[2 * k] x -
          (x + (2 : ℤ_[2]) ^ l * (2 + 4 * (r + q + 2 * r * q)))) +
          (2 : ℤ_[2]) ^ (l + 2) * (r + q + 2 * r * q) := by
      rw [pow_succ, pow_succ]
      ring
    rw [heq]
    exact dvd_add ht ⟨r + q + 2 * r * q, rfl⟩
  have h2k : ∀ x ∈ cycleCylinder l σ,
      (2 : ℤ_[2]) ^ (l + 1) ∣ (fun y ↦ f.eval y)^[2 * k] x - x := by
    intro x hx
    have ht := hshift_mod x hx
    have hdiv : (2 : ℤ_[2]) ^ (l + 1) ∣
        (fun y ↦ f.eval y)^[2 * k] x - x - (2 : ℤ_[2]) ^ (l + 1) :=
      (pow_dvd_pow (2 : ℤ_[2]) (Nat.le_succ (l + 1))).trans ht
    simpa using dvd_add hdiv dvd_rfl
  rcases isLiftOfCycle_unique_doubling hσ (fun x hx ↦ (hcond x hx).2) h2k with
    ⟨hlift, huniq⟩
  refine ⟨hlift, ⟨hlift.2, fun x hx ↦ ?_⟩, huniq⟩
  rw [cycleCylinder_cycleLiftSet] at hx
  refine ⟨?_, ?_⟩
  · rw [toZModPow_le_cycleMultiplier_two_mul hl hσ hx, (hcond x hx).1, one_pow]
  · rw [← sub_eq_zero, ← map_one (PadicInt.toZMod (p := 2)), ← map_sub, ← two_dvd_iff_toZMod,
      ← pow_one (2 : ℤ_[2]), cycleShift_def, dvd_sub_divideByPPow_two_iff (h2k x hx)]
    simpa [mul_one] using hshift_mod x hx

/-- Every multi-level lift of a strongly growing cycle at level $l \ge 2$ to level $l + m$ has
length $2^m k$, strongly grows at level $l + m$, and fills the cylinder `cycleCylinder l σ`. -/
theorem isLiftAtLevel_of_stronglyGrowsAtLevel {f : ℤ_[2][X]} {l k m k' : ℕ}
    {σ : Finset (ZMod (2 ^ l))} {τ : Finset (ZMod (2 ^ (l + m)))}
    (hl : 2 ≤ l) (hsg : StronglyGrowsAtLevel f l k σ)
    (hτ : IsLiftAtLevel f l (l + m) σ k' τ) :
    k' = 2 ^ m * k ∧
      StronglyGrowsAtLevel f (l + m) (2 ^ m * k) τ ∧
      cycleCylinder (l + m) τ = cycleCylinder l σ := by
  induction m generalizing k' with
  | zero =>
    rcases hτ with ⟨_, hcyc, him⟩
    have hτ_eq : τ = σ := by simpa using him
    subst hτ_eq
    have hk' : k' = k := hcyc.card_eq.symm.trans hsg.1.card_eq
    simpa [hk'] using hsg
  | succ m ih =>
    rcases isLiftAtLevel_proj (Nat.le_add_right l m) (by omega)
      (Nat.le_succ (l + m)) hτ with ⟨k'', -, hlift_m, hstep⟩
    rcases ih hlift_m with ⟨-, hsg_m, hcyl_m⟩
    rcases stronglyGrowsAtLevel_cycleLiftSet (by omega : 2 ≤ l + m) hsg_m with
      ⟨_, hsg_lift, huniq⟩
    have hstep' : IsLiftOfCycle f (l + m)
        (τ.image (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (l + m))) (ZMod (2 ^ (l + m)))))
        k' τ :=
      (isLiftAtLevel_succ_iff_isLiftOfCycle hsg_m.1).mp hstep
    rcases huniq k' τ hstep' with ⟨hτ_eq, hk'⟩
    refine ⟨by rw [hk', pow_succ', mul_assoc], ?_, ?_⟩
    · rw [hτ_eq]
      change StronglyGrowsAtLevel f (l + m + 1) (2 ^ (m + 1) * k) _
      rw [pow_succ', mul_assoc]
      exact hsg_lift
    · rw [hτ_eq]
      change cycleCylinder (l + m + 1) _ = _
      rw [cycleCylinder_cycleLiftSet, hcyl_m]

/-- Multi-step lift theorem for a strongly growing cycle at level $l \ge 2$: for every
$m \in \mathbb{N}$ there is a unique lift $\tau$ of $\sigma$ at level $l + m$ of length $2^m k$,
and it strongly grows at level $l + m$ with `cycleCylinder (l + m) τ = cycleCylinder l σ`. -/
theorem exists_unique_lift_stronglyGrowsAtLevel {f : ℤ_[2][X]} {l k : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hl : 2 ≤ l) (hsg : StronglyGrowsAtLevel f l k σ) (m : ℕ) :
    ∃! τ : Finset (ZMod (2 ^ (l + m))),
      IsLiftAtLevel f l (l + m) σ (2 ^ m * k) τ ∧
        StronglyGrowsAtLevel f (l + m) (2 ^ m * k) τ ∧
        cycleCylinder (l + m) τ = cycleCylinder l σ := by
  have hex : ∃ τ : Finset (ZMod (2 ^ (l + m))),
      IsLiftAtLevel f l (l + m) σ (2 ^ m * k) τ ∧
        StronglyGrowsAtLevel f (l + m) (2 ^ m * k) τ ∧
        cycleCylinder (l + m) τ = cycleCylinder l σ := by
    induction m with
    | zero => simpa using ⟨σ, hsg.1.isLiftAtLevel_refl, hsg, rfl⟩
    | succ m ih =>
      rcases ih with ⟨τ, hlift, hsg_τ, hcyl_τ⟩
      rcases stronglyGrowsAtLevel_cycleLiftSet (by omega : 2 ≤ l + m) hsg_τ with
        ⟨hlift_step, hsg_step, -⟩
      have hlift_next : IsLiftAtLevel f l (l + m + 1) σ (2 ^ (m + 1) * k)
          (cycleLiftSet (l + m) τ) := by
        rw [pow_succ', mul_assoc]
        exact hlift.trans ((isLiftAtLevel_succ_iff_isLiftOfCycle hsg_τ.1).mpr hlift_step)
      refine ⟨cycleLiftSet (l + m) τ, hlift_next, ?_, ?_⟩
      · change StronglyGrowsAtLevel f (l + m + 1) (2 ^ (m + 1) * k) _
        rw [pow_succ', mul_assoc]
        exact hsg_step
      · change cycleCylinder (l + m + 1) (cycleLiftSet (l + m) τ) = _
        rw [cycleCylinder_cycleLiftSet, hcyl_τ]
  rcases hex with ⟨τ, hlift, hsg_τ, hcyl_τ⟩
  refine ⟨τ, ⟨hlift, hsg_τ, hcyl_τ⟩, fun τ' ⟨hlift', _, hcyl'⟩ ↦ ?_⟩
  ext a
  have hmem : ∀ ρ : Finset (ZMod (2 ^ (l + m))),
      a ∈ ρ ↔ (a.val : ℤ_[2]) ∈ cycleCylinder (l + m) ρ := fun ρ ↦ by simp
  rw [hmem τ', hcyl', ← hcyl_τ, ← hmem τ]

/-- Every strongly growing cycle $\sigma$ at level $l \ge 2$ over $\mathbb{Z}_2$ defines a
minimal closed forward-invariant subset `cycleCylinder l σ` for `fun x ↦ f.eval x`. -/
theorem isMinimalSubset_of_stronglyGrowsAtLevel {f : ℤ_[2][X]} {l k : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hl : 2 ≤ l) (hsg : StronglyGrowsAtLevel f l k σ) :
    Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder l σ) := by
  refine isMinimalSubset_cycleCylinder_of_transitive_lifts hsg.1 fun m ↦ ?_
  rcases exists_unique_lift_stronglyGrowsAtLevel hl hsg m with ⟨τ, ⟨hlift, _, hcyl⟩, -⟩
  exact ⟨τ, hlift.2.1, hcyl⟩

end StronglyGrowing

/-! ### 3. Strongly Splitting Cycles ($p = 2$) -/

section StronglySplitting

private lemma cycleValB_lift_of_stronglySplits {f : ℤ_[2][X]} {l k s r : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hσ : IsCycleAtLevel f l k σ)
    (hval : ∀ x ∈ cycleCylinder l σ, cycleValB f l k x = (s : ℕ∞))
    (hrs : r ≤ s) {x : ℤ_[2]} (hx : x ∈ cycleCylinder l σ) :
    (2 : ℤ_[2]) ^ (l + r) ∣ (fun y ↦ f.eval y)^[k] x - x ∧
      cycleValB f (l + r) k x = ((s - r : ℕ) : ℕ∞) := by
  have hval_sub : PadicInt.enatVal ((fun y ↦ f.eval y)^[k] x - x) = ((l + s : ℕ) : ℕ∞) := by
    rw [enatVal_iterate_sub_eq_add_cycleValB hσ hx, hval x hx, Nat.cast_add]
  have hdvd : (2 : ℤ_[2]) ^ (l + r) ∣ (fun y ↦ f.eval y)^[k] x - x := by
    rw [two_pow_dvd_iff_le_enatVal, hval_sub]
    exact Nat.cast_le.mpr (Nat.add_le_add_left hrs l)
  refine ⟨hdvd, ?_⟩
  have heq := enatVal_divideByPPow (p := 2) (by simpa using hdvd)
  rw [hval_sub] at heq
  change ((l + s : ℕ) : ℕ∞) = ((l + r : ℕ) : ℕ∞) + cycleValB f (l + r) k x at heq
  cases hv : cycleValB f (l + r) k x with
  | top =>
    rw [hv, add_top] at heq
    exact False.elim (ENat.natCast_ne_top _ heq)
  | coe n =>
    rw [hv, ← Nat.cast_add] at heq
    have hnat : l + s = l + r + n := Nat.cast_injective heq
    exact congrArg Nat.cast (by omega)

/-- Every lift of a strongly splitting cycle with constant shift valuation `s` at an
intermediate level $l + r$ ($r < s$) has length $k$ and strongly splits at level $l + r$. -/
theorem isLiftAtLevel_stronglySplitsAtLevel_lt {f : ℤ_[2][X]} {l k s r k' : ℕ}
    {σ : Finset (ZMod (2 ^ l))} {τ : Finset (ZMod (2 ^ (l + r)))}
    (hss : StronglySplitsAtLevel f l k σ)
    (hval : ∀ x ∈ cycleCylinder l σ, cycleValB f l k x = (s : ℕ∞)) (hr : r < s)
    (hτ : IsLiftAtLevel f l (l + r) σ k' τ) :
    k' = k ∧ StronglySplitsAtLevel f (l + r) k τ := by
  induction r generalizing k' with
  | zero =>
    rcases hτ with ⟨_, hcyc, him⟩
    have hτ_eq : τ = σ := by simpa using him
    subst hτ_eq
    exact ⟨hcyc.card_eq.symm.trans hss.1.card_eq, hss⟩
  | succ r ih =>
    have hl1 : 1 ≤ l := hss.1.one_le_level
    rcases isLiftAtLevel_proj (Nat.le_add_right l r) (by omega)
      (Nat.le_succ (l + r)) hτ with ⟨k'', -, hlift_r, hstep⟩
    rcases ih (Nat.lt_of_succ_lt hr) hlift_r with ⟨-, hss_r⟩
    rcases exists_splitting_lifts_of_toZMod_cycleShift_eq_zero hss_r.1
      (fun x hx ↦ (hss_r.2 x hx).2) with ⟨-, τ₁, τ₂, -, -, -, hiff⟩
    have hstep_lift : IsLiftOfCycle f (l + r)
        (τ.image (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (l + r))) (ZMod (2 ^ (l + r)))))
        k' τ :=
      (isLiftAtLevel_succ_iff_isLiftOfCycle hss_r.1).mp hstep
    have hk' : k' = k := ((hiff k' τ).mp hstep_lift).1
    have hcyc_k : IsCycleAtLevel f (l + r + 1) k τ := hk' ▸ hτ.2.1
    have hlift_succ : IsLiftAtLevel f l (l + r + 1) σ k τ := hk' ▸ hτ
    refine ⟨hk', hcyc_k, fun x hx ↦ ?_⟩
    have hx_σ : x ∈ cycleCylinder l σ := cycleCylinder_subset_of_isLiftAtLevel hlift_succ hx
    refine ⟨(hss.2 x hx_σ).1, ?_⟩
    have hval_r1 := (cycleValB_lift_of_stronglySplits hss.1 hval hr.le hx_σ).2
    rw [← two_dvd_iff_toZMod, ← pow_one (2 : ℤ_[2]), two_pow_dvd_iff_le_enatVal]
    change (1 : ℕ∞) ≤ cycleValB f (l + (r + 1)) k x
    rw [hval_r1]
    exact Nat.cast_le.mpr (by omega)

/-- Every lift of a strongly splitting cycle with constant shift valuation `s` at the terminal
level $l + s$ has length $k$, strongly grows at level $l + s$, and defines a minimal subset on its
cylinder. -/
theorem isLiftAtLevel_stronglyGrowsAtLevel_eq {f : ℤ_[2][X]} {l k s k' : ℕ}
    {σ : Finset (ZMod (2 ^ l))} {τ : Finset (ZMod (2 ^ (l + s)))}
    (hl : 2 ≤ l) (hss : StronglySplitsAtLevel f l k σ) (hs : 1 ≤ s)
    (hval : ∀ x ∈ cycleCylinder l σ, cycleValB f l k x = (s : ℕ∞))
    (hτ : IsLiftAtLevel f l (l + s) σ k' τ) :
    k' = k ∧
      StronglyGrowsAtLevel f (l + s) k τ ∧
      Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder (l + s) τ) := by
  rcases Nat.exists_eq_add_of_le' hs with ⟨r, rfl⟩
  rcases isLiftAtLevel_proj (Nat.le_add_right l r) (by omega)
    (Nat.le_succ (l + r)) hτ with ⟨k'', -, hlift_r, hstep⟩
  rcases isLiftAtLevel_stronglySplitsAtLevel_lt hss hval (Nat.lt_succ_self r) hlift_r with
    ⟨-, hss_r⟩
  rcases exists_splitting_lifts_of_toZMod_cycleShift_eq_zero hss_r.1
    (fun x hx ↦ (hss_r.2 x hx).2) with ⟨-, τ₁, τ₂, -, -, -, hiff⟩
  have hstep_lift : IsLiftOfCycle f (l + r)
      (τ.image (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (l + r))) (ZMod (2 ^ (l + r)))))
      k' τ :=
    (isLiftAtLevel_succ_iff_isLiftOfCycle hss_r.1).mp hstep
  have hk' : k' = k := ((hiff k' τ).mp hstep_lift).1
  have hcyc_k : IsCycleAtLevel f (l + (r + 1)) k τ := hk' ▸ hτ.2.1
  have hsg : StronglyGrowsAtLevel f (l + (r + 1)) k τ := by
    refine ⟨hcyc_k, fun x hx ↦ ?_⟩
    have hx_σ : x ∈ cycleCylinder l σ := cycleCylinder_subset_of_isLiftAtLevel hτ hx
    refine ⟨(hss.2 x hx_σ).1, ?_⟩
    have hval0 := (cycleValB_lift_of_stronglySplits hss.1 hval le_rfl hx_σ).2
    rw [Nat.sub_self, Nat.cast_zero] at hval0
    have hnot_dvd : ¬ (2 : ℤ_[2]) ∣ cycleShift f (l + (r + 1)) k x := fun hdvd ↦ by
      have hle : (1 : ℕ∞) ≤ cycleValB f (l + (r + 1)) k x := by
        rw [← pow_one (2 : ℤ_[2])] at hdvd
        exact (two_pow_dvd_iff_le_enatVal 1 _).mp hdvd
      rw [hval0] at hle
      exact absurd (Nat.cast_le.mp hle) (by decide)
    have hne0 : PadicInt.toZMod (cycleShift f (l + (r + 1)) k x) ≠ 0 :=
      mt (two_dvd_iff_toZMod _).mpr hnot_dvd
    rcases zmod_two_eq_zero_or_one (PadicInt.toZMod (cycleShift f (l + (r + 1)) k x)) with h0 | h1
    · exact False.elim (hne0 h0)
    · exact h1
  exact ⟨hk', hsg, isMinimalSubset_of_stronglyGrowsAtLevel (by omega : 2 ≤ l + (r + 1)) hsg⟩

private lemma lifts_partition_of_stronglySplits {f : ℤ_[2][X]} {l k s : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hss : StronglySplitsAtLevel f l k σ)
    (hval : ∀ x ∈ cycleCylinder l σ, cycleValB f l k x = (s : ℕ∞)) :
    ∀ m ≤ s, ∃ L : Finset (Finset (ZMod (2 ^ (l + m)))),
      L.card = 2 ^ m ∧
      (L : Set (Finset (ZMod (2 ^ (l + m))))).PairwiseDisjoint id ∧
      (L : Set (Finset (ZMod (2 ^ (l + m))))).PairwiseDisjoint (cycleCylinder (l + m)) ∧
      cycleCylinder l σ = ⋃ τ ∈ L, cycleCylinder (l + m) τ ∧
      (∀ k' τ, IsLiftAtLevel f l (l + m) σ k' τ ↔ k' = k ∧ τ ∈ L) := by
  classical
  let L : ∀ m : ℕ, Finset (Finset (ZMod (2 ^ (l + m)))) := fun m ↦
    Finset.univ.filter (fun τ ↦ IsLiftAtLevel f l (l + m) σ k τ)
  have hmem_L : ∀ m τ, τ ∈ L m ↔ IsLiftAtLevel f l (l + m) σ k τ := fun m τ ↦ by
    simp [L]
  intro m hm
  refine ⟨L m, ?_⟩
  induction m with
  | zero =>
    have hL0 : L 0 = {σ} := by
      ext τ
      rw [Finset.mem_singleton, hmem_L]
      refine ⟨fun ⟨_, _, him⟩ ↦ by simpa using him, fun hτ ↦ hτ ▸ hss.1.isLiftAtLevel_refl⟩
    refine ⟨by rw [hL0, Finset.card_singleton, pow_zero], ?_, ?_, ?_, fun k' τ ↦ ?_⟩
    · rw [hL0, Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
    · rw [hL0, Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
    · rw [hL0]; simp
    · rw [hL0, Finset.mem_singleton]
      refine ⟨fun ⟨_, hcyc, him⟩ ↦ ?_, fun ⟨hk', hτ⟩ ↦ ?_⟩
      · have hτ_eq : τ = σ := by simpa using him
        subst hτ_eq
        exact ⟨hcyc.card_eq.symm.trans hss.1.card_eq, rfl⟩
      · subst hk' hτ; exact hss.1.isLiftAtLevel_refl
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hm) with ⟨hcard_m, hdisj_m, _, hcyl_m, hiff_m⟩
    have hm_lt : m < s := hm
    have hl1 : 1 ≤ l := hss.1.one_le_level
    have hss_m : ∀ τ ∈ L m, StronglySplitsAtLevel f (l + m) k τ := fun τ hτ ↦
      (isLiftAtLevel_stronglySplitsAtLevel_lt hss hval hm_lt ((hiff_m k τ).mpr ⟨rfl, hτ⟩)).2
    have hproj_mem : ∀ {k' : ℕ} {ρ : Finset (ZMod (2 ^ (l + m + 1)))},
        IsLiftAtLevel f l (l + m + 1) σ k' ρ →
        k' = k ∧ ∃ τ ∈ L m, IsLiftOfCycle f (l + m) τ k ρ := by
      intro k' ρ hρ
      rcases isLiftAtLevel_proj (Nat.le_add_right l m) (by omega)
        (Nat.le_succ (l + m)) hρ with ⟨k'', -, hlift_m, hstep⟩
      rcases (hiff_m k'' _).mp hlift_m with ⟨-, hτ_mem⟩
      rcases exists_splitting_lifts_of_toZMod_cycleShift_eq_zero (hss_m _ hτ_mem).1
        (fun x hx ↦ ((hss_m _ hτ_mem).2 x hx).2) with ⟨-, ρ₁, ρ₂, -, -, -, hiff_step⟩
      have hstep_lift : IsLiftOfCycle f (l + m)
          (ρ.image (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (l + m))) (ZMod (2 ^ (l + m)))))
          k' ρ :=
        (isLiftAtLevel_succ_iff_isLiftOfCycle (hss_m _ hτ_mem).1).mp hstep
      have hk' : k' = k := ((hiff_step k' ρ).mp hstep_lift).1
      exact ⟨hk', _, hτ_mem, hk' ▸ hstep_lift⟩
    let liftsOf : Finset (ZMod (2 ^ (l + m))) → Finset (Finset (ZMod (2 ^ (l + m + 1)))) :=
      fun τ ↦ (L (m + 1)).filter (fun ρ ↦ IsLiftOfCycle f (l + m) τ k ρ)
    have hbiUnion : L (m + 1) = (L m).biUnion liftsOf := by
      ext ρ
      simp only [Finset.mem_biUnion, liftsOf, Finset.mem_filter]
      refine ⟨fun hρ ↦ ?_, fun ⟨τ, _, hρ, _⟩ ↦ hρ⟩
      rcases hproj_mem ((hmem_L (m + 1) ρ).mp hρ) with ⟨-, τ, hτ, hlift_ρ⟩
      exact ⟨τ, hτ, hρ, hlift_ρ⟩
    have hpwd_liftsOf : (L m : Set _).PairwiseDisjoint liftsOf := by
      intro τ₁ hτ₁ τ₂ hτ₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ρ hρ₁ hρ₂
      rw [Finset.mem_filter] at hρ₁ hρ₂
      rcases hρ₁.2.2.nonempty with ⟨z, hzρ⟩
      let π := ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (l + m))) (ZMod (2 ^ (l + m)))
      have hz₁ : π z ∈ τ₁ := mem_cycleLiftSet_iff.mp (hρ₁.2.1 hzρ)
      have hz₂ : π z ∈ τ₂ := mem_cycleLiftSet_iff.mp (hρ₂.2.1 hzρ)
      exact Finset.disjoint_left.mp (hdisj_m hτ₁ hτ₂ hne) hz₁ hz₂
    have hcard_liftsOf : ∀ τ ∈ L m, (liftsOf τ).card = 2 := by
      intro τ hτ
      have hτ_cyc := (hss_m τ hτ).1
      have hτ_lift : IsLiftAtLevel f l (l + m) σ k τ := (hmem_L m τ).mp hτ
      rcases exists_splitting_lifts_of_toZMod_cycleShift_eq_zero hτ_cyc
        (fun x hx ↦ ((hss_m τ hτ).2 x hx).2) with ⟨-, ρ₁, ρ₂, hne, -, -, hiff_step⟩
      have hset_eq : liftsOf τ = {ρ₁, ρ₂} := by
        ext ρ
        simp only [liftsOf, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmem_L]
        refine ⟨fun ⟨_, hlift_ρ⟩ ↦ ((hiff_step k ρ).mp hlift_ρ).2, fun hρ ↦ ?_⟩
        have hlift_ρ : IsLiftOfCycle f (l + m) τ k ρ := (hiff_step k ρ).mpr ⟨rfl, hρ⟩
        have hlift_next : IsLiftAtLevel f l (l + m + 1) σ k ρ :=
          hτ_lift.trans ((isLiftAtLevel_succ_iff_isLiftOfCycle hτ_cyc).mpr hlift_ρ)
        exact ⟨hlift_next, hlift_ρ⟩
      rw [hset_eq, Finset.card_pair hne]
    have hcard_next : (L (m + 1)).card = 2 ^ (m + 1) := by
      rw [hbiUnion, Finset.card_biUnion hpwd_liftsOf]
      calc ∑ τ ∈ L m, (liftsOf τ).card
        _ = ∑ _ ∈ L m, 2 := Finset.sum_congr rfl fun τ hτ ↦ hcard_liftsOf τ hτ
        _ = (L m).card * 2 := by simp
        _ = 2 ^ (m + 1) := by rw [hcard_m, pow_succ]
    have hdisj_next : (L (m + 1) : Set (Finset (ZMod (2 ^ (l + m + 1))))).PairwiseDisjoint id := by
      intro ρ₁ hρ₁ ρ₂ hρ₂ hne
      have hcyc₁ := ((hmem_L (m + 1) ρ₁).mp hρ₁).2.1
      have hcyc₂ := ((hmem_L (m + 1) ρ₂).mp hρ₂).2.1
      rcases hcyc₁.eq_or_disjoint hcyc₂ with ⟨hEq, -⟩ | hD
      · exact False.elim (hne hEq)
      · exact hD
    have hdisj_cyl_next :
        (L (m + 1) : Set (Finset (ZMod (2 ^ (l + m + 1))))).PairwiseDisjoint
          (cycleCylinder (l + m + 1)) := by
      intro ρ₁ hρ₁ ρ₂ hρ₂ hne
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        Finset.disjoint_left.mp (hdisj_next hρ₁ hρ₂ hne) hx₁ hx₂
    have hcyl_next :
        cycleCylinder l σ = ⋃ ρ ∈ L (m + 1), cycleCylinder (l + m + 1) ρ := by
      rw [hcyl_m]
      refine Set.Subset.antisymm (Set.iUnion₂_subset fun τ hτ ↦ ?_)
        (Set.iUnion₂_subset fun ρ hρ ↦ ?_)
      · have hτ_cyc := (hss_m τ hτ).1
        have hτ_lift : IsLiftAtLevel f l (l + m) σ k τ := (hmem_L m τ).mp hτ
        rcases exists_splitting_lifts_of_toZMod_cycleShift_eq_zero hτ_cyc
          (fun x hx ↦ ((hss_m τ hτ).2 x hx).2) with ⟨-, ρ₁, ρ₂, -, -, hunion, hiff_step⟩
        have hρ₁_mem : ρ₁ ∈ L (m + 1) := (hmem_L (m + 1) ρ₁).mpr <|
          hτ_lift.trans ((isLiftAtLevel_succ_iff_isLiftOfCycle hτ_cyc).mpr
            ((hiff_step k ρ₁).mpr ⟨rfl, Or.inl rfl⟩))
        have hρ₂_mem : ρ₂ ∈ L (m + 1) := (hmem_L (m + 1) ρ₂).mpr <|
          hτ_lift.trans ((isLiftAtLevel_succ_iff_isLiftOfCycle hτ_cyc).mpr
            ((hiff_step k ρ₂).mpr ⟨rfl, Or.inr rfl⟩))
        intro x hx
        rw [← cycleCylinder_cycleLiftSet (l + m) τ, ← hunion, mem_cycleCylinder_iff,
          Finset.mem_union] at hx
        rcases hx with hx₁ | hx₂
        · exact Set.mem_iUnion₂.mpr ⟨ρ₁, hρ₁_mem, hx₁⟩
        · exact Set.mem_iUnion₂.mpr ⟨ρ₂, hρ₂_mem, hx₂⟩
      · rcases hproj_mem ((hmem_L (m + 1) ρ).mp hρ) with ⟨-, τ, hτ, hlift_ρ⟩
        intro x hx
        refine Set.mem_iUnion₂.mpr ⟨τ, hτ, ?_⟩
        rw [← cycleCylinder_cycleLiftSet (l + m) τ]
        exact hlift_ρ.1 hx
    refine ⟨hcard_next, hdisj_next, hdisj_cyl_next, hcyl_next, fun k' ρ ↦ ⟨fun hρ ↦ ?_, ?_⟩⟩
    · rcases hproj_mem hρ with ⟨hk', -⟩
      exact ⟨hk', (hmem_L (m + 1) ρ).mpr (hk' ▸ hρ)⟩
    · rintro ⟨rfl, hρ⟩
      exact (hmem_L (m + 1) ρ).mp hρ

/-- Complete lift classification for a strongly splitting cycle at level $l \ge 2$ with constant
shift valuation $s \ge 1$ on `cycleCylinder l σ`: every lift splits through levels $l + r$
($r < s$) into $2^r$ strongly splitting $k$-cycles partitioning `cycleCylinder l σ`, and at level
$l + s$ the $2^s$ lifts all strongly grow and yield pairwise-disjoint minimal subsystems
partitioning `cycleCylinder l σ`. -/
theorem lifts_of_stronglySplitsAtLevel {f : ℤ_[2][X]} {l k s : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hl : 2 ≤ l) (hss : StronglySplitsAtLevel f l k σ)
    (hs : 1 ≤ s) (hval : ∀ x ∈ cycleCylinder l σ, cycleValB f l k x = (s : ℕ∞)) :
    (∀ r < s, ∃ Lr : Finset (Finset (ZMod (2 ^ (l + r)))),
      Lr.card = 2 ^ r ∧
      (Lr : Set (Finset (ZMod (2 ^ (l + r))))).PairwiseDisjoint id ∧
      (Lr : Set (Finset (ZMod (2 ^ (l + r))))).PairwiseDisjoint (cycleCylinder (l + r)) ∧
      cycleCylinder l σ = ⋃ τ ∈ Lr, cycleCylinder (l + r) τ ∧
      (∀ k' τ, IsLiftAtLevel f l (l + r) σ k' τ ↔ k' = k ∧ τ ∈ Lr) ∧
      (∀ τ ∈ Lr, IsLiftAtLevel f l (l + r) σ k τ ∧ StronglySplitsAtLevel f (l + r) k τ)) ∧
    ∃ L : Finset (Finset (ZMod (2 ^ (l + s)))),
      L.card = 2 ^ s ∧
      (L : Set (Finset (ZMod (2 ^ (l + s))))).PairwiseDisjoint id ∧
      (L : Set (Finset (ZMod (2 ^ (l + s))))).PairwiseDisjoint (cycleCylinder (l + s)) ∧
      cycleCylinder l σ = ⋃ τ ∈ L, cycleCylinder (l + s) τ ∧
      (∀ k' τ, IsLiftAtLevel f l (l + s) σ k' τ ↔ k' = k ∧ τ ∈ L) ∧
      (∀ τ ∈ L, IsLiftAtLevel f l (l + s) σ k τ ∧
        StronglyGrowsAtLevel f (l + s) k τ ∧
        Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder (l + s) τ)) := by
  have hpart := lifts_partition_of_stronglySplits hss hval
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rcases hpart r hr.le with ⟨Lr, hcard, hdisj, hdisj_cyl, hcyl, hiff⟩
    refine ⟨Lr, hcard, hdisj, hdisj_cyl, hcyl, hiff, fun τ hτ ↦ ?_⟩
    have hlift := (hiff k τ).mpr ⟨rfl, hτ⟩
    exact ⟨hlift, (isLiftAtLevel_stronglySplitsAtLevel_lt hss hval hr hlift).2⟩
  · rcases hpart s le_rfl with ⟨L, hcard, hdisj, hdisj_cyl, hcyl, hiff⟩
    refine ⟨L, hcard, hdisj, hdisj_cyl, hcyl, hiff, fun τ hτ ↦ ?_⟩
    have hlift := (hiff k τ).mpr ⟨rfl, hτ⟩
    rcases isLiftAtLevel_stronglyGrowsAtLevel_eq hl hss hs hval hlift with ⟨-, hsg, hmin⟩
    exact ⟨hlift, hsg, hmin⟩

end StronglySplitting

/-! ### 4. Weakly Growing and Weakly Splitting Cycles ($p = 2$) -/

section WeaklyGrowingAndSplitting

/-- For a weakly growing cycle at level $n \ge 2$, `cycleLiftSet n σ` is the unique lift of
$\sigma$ at level $n + 1$, has length $2k$, and strongly splits at level $n + 1$. -/
theorem stronglySplitsAtLevel_of_weaklyGrowsAtLevel {f : ℤ_[2][X]} {n k : ℕ}
    {σ : Finset (ZMod (2 ^ n))} (hn : 2 ≤ n) (hwg : WeaklyGrowsAtLevel f n k σ) :
    IsLiftOfCycle f n σ (2 * k) (cycleLiftSet n σ) ∧
      StronglySplitsAtLevel f (n + 1) (2 * k) (cycleLiftSet n σ) ∧
      ∀ k' τ, IsLiftOfCycle f n σ k' τ → τ = cycleLiftSet n σ ∧ k' = 2 * k := by
  rcases hwg with ⟨hσ, hcond⟩
  have h2k : ∀ x ∈ cycleCylinder n σ,
      (2 : ℤ_[2]) ^ (n + 2) ∣ (fun y ↦ f.eval y)^[2 * k] x - x := by
    intro x hx
    rcases hcond x hx with ⟨ha, _⟩
    have ha4 : (2 : ℤ_[2]) ^ 2 ∣ cycleMultiplier f k x + 1 := by
      rw [two_pow_dvd_iff_toZModPow, map_add, map_one, ha]
      decide
    rcases ha4 with ⟨q, hq⟩
    have h1a : 1 + cycleMultiplier f k x = (2 : ℤ_[2]) ^ 2 * q := by
      rw [add_comm, hq]
    have hmul : (2 : ℤ_[2]) ^ n * (cycleShift f n k x * (1 + cycleMultiplier f k x)) =
        (2 : ℤ_[2]) ^ (n + 2) * (cycleShift f n k x * q) := by
      rw [h1a, pow_add]
      ring
    have ht : (2 : ℤ_[2]) ^ (n + 2) ∣
        (fun y ↦ f.eval y)^[2 * k] x -
          (x + (2 : ℤ_[2]) ^ n * (cycleShift f n k x * (1 + cycleMultiplier f k x))) := by
      simpa using dvd_iterate_two_mul_sub hn hσ hx
    have heq : (fun y ↦ f.eval y)^[2 * k] x - x =
        ((fun y ↦ f.eval y)^[2 * k] x -
          (x + (2 : ℤ_[2]) ^ n * (cycleShift f n k x * (1 + cycleMultiplier f k x)))) +
          (2 : ℤ_[2]) ^ (n + 2) * (cycleShift f n k x * q) := by
      rw [← hmul]
      ring
    rw [heq]
    exact dvd_add ht ⟨cycleShift f n k x * q, rfl⟩
  have h2k_1 : ∀ x ∈ cycleCylinder n σ,
      (2 : ℤ_[2]) ^ (n + 1) ∣ (fun y ↦ f.eval y)^[2 * k] x - x := fun x hx ↦
    (pow_dvd_pow (2 : ℤ_[2]) (Nat.le_succ (n + 1))).trans (h2k x hx)
  rcases isLiftOfCycle_unique_doubling hσ (fun x hx ↦ (hcond x hx).2) h2k_1 with
    ⟨hlift, huniq⟩
  refine ⟨hlift, ⟨hlift.2, fun x hx ↦ ?_⟩, huniq⟩
  rw [cycleCylinder_cycleLiftSet] at hx
  refine ⟨?_, ?_⟩
  · rw [toZModPow_le_cycleMultiplier_two_mul hn hσ hx, (hcond x hx).1]
    decide
  · rw [← two_dvd_iff_toZMod, ← pow_one (2 : ℤ_[2]), cycleShift_def,
      ← sub_zero (divideByPPow 2 (n + 1) _), dvd_sub_divideByPPow_two_iff (h2k_1 x hx)]
    simpa [mul_zero, sub_zero] using h2k x hx

/-- For a weakly splitting cycle at level $n \ge 2$, `cycleLiftSet n σ` partitions into two
disjoint lifts $\tau_1, \tau_2$ of length $k$ at level $n + 1$, where $\tau_1$ weakly splits at
level $n + 1$, $\tau_2$ weakly grows at level $n + 1$, and the unique lift of $\tau_2$ at level
$n + 2$ strongly splits with length $2k$. -/
theorem exists_lifts_of_weaklySplitsAtLevel {f : ℤ_[2][X]} {n k : ℕ}
    {σ : Finset (ZMod (2 ^ n))} (hn : 2 ≤ n) (hws : WeaklySplitsAtLevel f n k σ) :
    ∃ τ₁ τ₂ : Finset (ZMod (2 ^ (n + 1))),
      τ₁ ≠ τ₂ ∧ Disjoint τ₁ τ₂ ∧ τ₁ ∪ τ₂ = cycleLiftSet n σ ∧
      (∀ k' τ, IsLiftOfCycle f n σ k' τ ↔ k' = k ∧ (τ = τ₁ ∨ τ = τ₂)) ∧
      (IsLiftOfCycle f n σ k τ₁ ∧ WeaklySplitsAtLevel f (n + 1) k τ₁) ∧
      (IsLiftOfCycle f n σ k τ₂ ∧ WeaklyGrowsAtLevel f (n + 1) k τ₂) ∧
      (IsLiftOfCycle f (n + 1) τ₂ (2 * k) (cycleLiftSet (n + 1) τ₂) ∧
        StronglySplitsAtLevel f (n + 2) (2 * k) (cycleLiftSet (n + 1) τ₂)) := by
  rcases hws with ⟨hσ, hcond⟩
  rcases exists_splitting_lifts_of_toZMod_cycleShift_eq_zero hσ (fun x hx ↦ (hcond x hx).2) with
    ⟨-, ρ₁, ρ₂, hne, hdisj, hunion, hiff⟩
  rcases nonempty_cycleCylinder hσ.nonempty with ⟨x, hx⟩
  let x' : ℤ_[2] := x + (2 : ℤ_[2]) ^ n
  have hx' : x' ∈ cycleCylinder n σ := by
    have hmem : x' ∈ padicBall 2 x n := mem_padicBall_iff_exists.mpr ⟨1, by simp [x']⟩
    rwa [mem_cycleCylinder_iff, mem_padicBall_iff_toZModPow.mp hmem]
  have hshift_double : ∀ y ∈ cycleCylinder n σ,
      cycleShift f n k y = 2 * cycleShift f (n + 1) k y := fun y hy ↦ by
    have h2b : (2 : ℤ_[2]) ∣ cycleShift f n k y :=
      (two_dvd_iff_toZMod _).mpr (hcond y hy).2
    have hdvd : (2 : ℤ_[2]) ^ (n + 1) ∣ (fun w ↦ f.eval w)^[k] y - y := by
      have hmul_s : (2 : ℤ_[2]) ^ n * cycleShift f n k y = (fun w ↦ f.eval w)^[k] y - y := by
        simpa using pow_mul_cycleShift hσ hy
      rw [← hmul_s, pow_succ]
      exact mul_dvd_mul_left ((2 : ℤ_[2]) ^ n) h2b
    apply mul_left_cancel₀ (pow_ne_zero n (NeZero.ne (2 : ℤ_[2])))
    have hmul_s : (2 : ℤ_[2]) ^ n * cycleShift f n k y = (fun w ↦ f.eval w)^[k] y - y := by
      simpa using pow_mul_cycleShift hσ hy
    have hmul_s1 : (2 : ℤ_[2]) ^ (n + 1) * cycleShift f (n + 1) k y =
        (fun w ↦ f.eval w)^[k] y - y := by
      simpa [cycleShift_def] using pow_mul_divideByPPow (p := 2) (by simpa using hdvd)
    rw [hmul_s, ← mul_assoc, ← pow_succ, hmul_s1]
  have htay : (2 : ℤ_[2]) ^ n ∣
      cycleShift f n k x' - (cycleShift f n k x + (cycleMultiplier f k x - 1)) := by
    simpa [x'] using cycleShift_add_pow_mul hσ hx 1
  rw [hshift_double x hx, hshift_double x' hx'] at htay
  have h4_tay : (2 : ℤ_[2]) ^ 2 ∣
      2 * cycleShift f (n + 1) k x' -
        (2 * cycleShift f (n + 1) k x + (cycleMultiplier f k x - 1)) :=
    (pow_dvd_pow (2 : ℤ_[2]) hn).trans htay
  have ha3 : (2 : ℤ_[2]) ^ 2 ∣ cycleMultiplier f k x - 3 := by
    rw [two_pow_dvd_iff_toZModPow, map_sub, map_ofNat, (hcond x hx).1, sub_self]
  have h4_diff : (2 : ℤ_[2]) ^ 2 ∣
      2 * (cycleShift f (n + 1) k x' - cycleShift f (n + 1) k x - 1) := by
    convert dvd_add h4_tay ha3 using 1
    ring
  have h2_diff : (2 : ℤ_[2]) ∣ cycleShift f (n + 1) k x' - cycleShift f (n + 1) k x - 1 := by
    rw [sq] at h4_diff
    exact (mul_dvd_mul_iff_left (NeZero.ne (2 : ℤ_[2]))).mp h4_diff
  have hzmod_step : PadicInt.toZMod (cycleShift f (n + 1) k x') =
      PadicInt.toZMod (cycleShift f (n + 1) k x) + 1 := by
    have h0 := (two_dvd_iff_toZMod _).mp h2_diff
    rw [map_sub, map_sub, map_one, sub_eq_zero, sub_eq_iff_eq_add] at h0
    rw [h0, add_comm]
  have hy_mem : PadicInt.toZModPow (n + 1) x ∈ ρ₁ ∨ PadicInt.toZModPow (n + 1) x ∈ ρ₂ := by
    rw [← Finset.mem_union, hunion, mem_cycleLiftSet_iff, ZMod.castHom_apply,
      PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]
    exact hx
  have hy'_mem : PadicInt.toZModPow (n + 1) x' ∈ ρ₁ ∨ PadicInt.toZModPow (n + 1) x' ∈ ρ₂ := by
    rw [← Finset.mem_union, hunion, mem_cycleLiftSet_iff, ZMod.castHom_apply,
      PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]
    exact hx'
  have hy_ne : PadicInt.toZModPow (n + 1) x ≠ PadicInt.toZModPow (n + 1) x' := fun heq ↦ by
    have hdvd : (2 : ℤ_[2]) ^ (n + 1) ∣ x' - x :=
      (toZModPow_two_eq_iff_dvd_sub (n + 1)).mp heq
    rw [show x' - x = (2 : ℤ_[2]) ^ n by simp [x']] at hdvd
    exact not_two_pow_succ_dvd_two_pow n hdvd
  have hproj_eq :
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
        (PadicInt.toZModPow (n + 1) x) =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
        (PadicInt.toZModPow (n + 1) x') := by
    simp only [ZMod.castHom_apply, PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]
    have hmem : x' ∈ padicBall 2 x n := mem_padicBall_iff_exists.mpr ⟨1, by simp [x']⟩
    exact (mem_padicBall_iff_toZModPow.mp hmem).symm
  have hlift₁ : IsLiftOfCycle f n σ k ρ₁ := (hiff k ρ₁).mpr ⟨rfl, Or.inl rfl⟩
  have hlift₂ : IsLiftOfCycle f n σ k ρ₂ := (hiff k ρ₂).mpr ⟨rfl, Or.inr rfl⟩
  have hinj₁ := injOn_castHom_of_isLiftOfCycle_same hσ hlift₁
  have hinj₂ := injOn_castHom_of_isLiftOfCycle_same hσ hlift₂
  have hfinish :
      ∀ {τ_ws τ_wg : Finset (ZMod (2 ^ (n + 1)))} {x_ws x_wg : ℤ_[2]},
        τ_ws ≠ τ_wg → Disjoint τ_ws τ_wg → τ_ws ∪ τ_wg = cycleLiftSet n σ →
        (∀ k' τ, IsLiftOfCycle f n σ k' τ ↔ k' = k ∧ (τ = τ_ws ∨ τ = τ_wg)) →
        IsLiftOfCycle f n σ k τ_ws → IsLiftOfCycle f n σ k τ_wg →
        x_ws ∈ cycleCylinder n σ → x_wg ∈ cycleCylinder n σ →
        PadicInt.toZModPow (n + 1) x_ws ∈ τ_ws → PadicInt.toZModPow (n + 1) x_wg ∈ τ_wg →
        PadicInt.toZMod (cycleShift f (n + 1) k x_ws) = 0 →
        PadicInt.toZMod (cycleShift f (n + 1) k x_wg) = 1 →
        ∃ τ₁ τ₂ : Finset (ZMod (2 ^ (n + 1))),
          τ₁ ≠ τ₂ ∧ Disjoint τ₁ τ₂ ∧ τ₁ ∪ τ₂ = cycleLiftSet n σ ∧
          (∀ k' τ, IsLiftOfCycle f n σ k' τ ↔ k' = k ∧ (τ = τ₁ ∨ τ = τ₂)) ∧
          (IsLiftOfCycle f n σ k τ₁ ∧ WeaklySplitsAtLevel f (n + 1) k τ₁) ∧
          (IsLiftOfCycle f n σ k τ₂ ∧ WeaklyGrowsAtLevel f (n + 1) k τ₂) ∧
          (IsLiftOfCycle f (n + 1) τ₂ (2 * k) (cycleLiftSet (n + 1) τ₂) ∧
            StronglySplitsAtLevel f (n + 2) (2 * k) (cycleLiftSet (n + 1) τ₂)) := by
    intro τ_ws τ_wg x_ws x_wg hne' hdisj' hunion' hiff' hws_l hwg_l hxs hxg hm_ws hm_wg hb0 hb1
    have hws' : WeaklySplitsAtLevel f (n + 1) k τ_ws :=
      (weaklySplitsAtLevel_iff_exists (by omega : 2 ≤ n + 1)).mpr
        ⟨hws_l.2, x_ws, hm_ws, (hcond x_ws hxs).1, hb0⟩
    have hwg' : WeaklyGrowsAtLevel f (n + 1) k τ_wg :=
      (weaklyGrowsAtLevel_iff_exists (by omega : 2 ≤ n + 1)).mpr
        ⟨hwg_l.2, x_wg, hm_wg, (hcond x_wg hxg).1, hb1⟩
    rcases stronglySplitsAtLevel_of_weaklyGrowsAtLevel (by omega : 2 ≤ n + 1) hwg' with
      ⟨hlift_ss, hss', -⟩
    exact ⟨τ_ws, τ_wg, hne', hdisj', hunion', hiff', ⟨hws_l, hws'⟩, ⟨hwg_l, hwg'⟩,
      hlift_ss, hss'⟩
  have hiff_sym : ∀ k' τ, IsLiftOfCycle f n σ k' τ ↔ k' = k ∧ (τ = ρ₂ ∨ τ = ρ₁) := fun k' τ ↦ by
    rw [hiff, or_comm]
  have hunion_sym : ρ₂ ∪ ρ₁ = cycleLiftSet n σ := by rw [Finset.union_comm, hunion]
  rcases hy_mem with hx₁ | hx₂
  · have hx'₂ : PadicInt.toZModPow (n + 1) x' ∈ ρ₂ := by
      rcases hy'_mem with hx'₁ | hx'₂
      · exact False.elim (hy_ne (hinj₁ hx₁ hx'₁ hproj_eq))
      · exact hx'₂
    rcases zmod_two_eq_zero_or_one (PadicInt.toZMod (cycleShift f (n + 1) k x)) with h0 | h1
    · exact hfinish hne hdisj hunion hiff hlift₁ hlift₂ hx hx' hx₁ hx'₂ h0
        (by rw [hzmod_step, h0]; decide)
    · exact hfinish hne.symm hdisj.symm hunion_sym hiff_sym hlift₂ hlift₁ hx' hx hx'₂ hx₁
        (by rw [hzmod_step, h1]; decide) h1
  · have hx'₁ : PadicInt.toZModPow (n + 1) x' ∈ ρ₁ := by
      rcases hy'_mem with hx'₁ | hx'₂
      · exact hx'₁
      · exact False.elim (hy_ne (hinj₂ hx₂ hx'₂ hproj_eq))
    rcases zmod_two_eq_zero_or_one (PadicInt.toZMod (cycleShift f (n + 1) k x)) with h0 | h1
    · exact hfinish hne.symm hdisj.symm hunion_sym hiff_sym hlift₂ hlift₁ hx hx' hx₂ hx'₁ h0
        (by rw [hzmod_step, h0]; decide)
    · exact hfinish hne hdisj hunion hiff hlift₁ hlift₂ hx' hx hx'₁ hx₂
        (by rw [hzmod_step, h1]; decide) h1

end WeaklyGrowingAndSplitting

/-! ### 5. Growing-Tails Cycles ($p = 2$) -/

section GrowingTails

/-- If a $k$-cycle $\sigma$ of $f \in \mathbb{Z}_2[X]$ at level $l \ge 1$ grows tails, then each
level-$l$ ball $a + 2^l \mathbb{Z}_2$ ($a \in \sigma$) contains a unique fixed point of $f^{[k]}$,
forming a $k$-periodic orbit $O \subseteq \mathbb{X}_\sigma$ whose attracting basin contains
$\mathbb{X}_\sigma$. -/
theorem exists_periodicOrbit_of_growsTailsAtLevelTwo {f : ℤ_[2][X]} {l k : ℕ}
    {σ : Finset (ZMod (2 ^ l))} (hgt : GrowsTailsAtLevelTwo f l k σ) :
    (∀ a ∈ σ, ∃! z : ℤ_[2],
      z ∈ padicBall 2 (a.val : ℤ_[2]) l ∧ Function.IsFixedPt ((fun y ↦ f.eval y)^[k]) z) ∧
    ∃ z₀ ∈ cycleCylinder l σ,
      let O := Set.range fun n : ℕ ↦ (fun y ↦ f.eval y)^[n] z₀
      O ⊆ cycleCylinder l σ ∧ O.Finite ∧ O.ncard = k ∧
      (∀ y ∈ O, Function.IsPeriodicPt (fun w ↦ f.eval w) k y) ∧
      O ⊆ Function.periodicPts (fun w ↦ f.eval w) ∧
      cycleCylinder l σ ⊆ attractingBasin (fun w ↦ f.eval w) O ∧
      ∀ a ∈ σ, ∃! z : ℤ_[2], z ∈ O ∧ z ∈ padicBall 2 (a.val : ℤ_[2]) l :=
  exists_periodicOrbit_of_growsTailsAtLevel
    ((growsTailsAtLevelTwo_iff_growsTailsAtLevel f l k σ).mp hgt)

/-- Specialization of `exists_periodicOrbit_of_growsTailsAtLevelTwo` to a known fixed point $z$
whose level-$l$ $1$-cycle grows tails: the ball $z + 2^l \mathbb{Z}_2$ lies in the attracting
basin of $\{z\}$. -/
theorem padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevelTwo {f : ℤ_[2][X]}
    {l : ℕ} {z : ℤ_[2]} (hfix : Function.IsFixedPt (fun y ↦ f.eval y) z)
    (hgt : GrowsTailsAtLevelTwo f l 1 {PadicInt.toZModPow l z}) :
    padicBall 2 z l ⊆ attractingBasin (fun y ↦ f.eval y) {z} :=
  padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevel hfix
    ((growsTailsAtLevelTwo_iff_growsTailsAtLevel f l 1 {PadicInt.toZModPow l z}).mp hgt)

end GrowingTails

end Papers.arxiv_1909_05605
