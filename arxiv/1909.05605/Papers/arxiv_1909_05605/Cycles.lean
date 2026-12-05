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

public import PaperLib.Dynamics.Polynomial.IterateTaylorCongruence
public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.NumberTheory.Padics.UltrametricRoot
public import Papers.arxiv_1909_05605.Defs
public import TauCeti.NumberTheory.Padics.Division

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.NumberTheory.Padics.Disc
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Residue-Ring Cycles, Lifts, Multipliers, Shifts, Movement Classes, and Dynamical Engines

This module continues `Papers.arxiv_1909_05605.Defs` by formalizing under standard Lean axioms
the residue-ring cycle machinery of Section 2.2 of Myunghyun Jung and Donggyun Kim,
*Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`):

1. **Residue-ring cycles, lifts, and cylinders**: reduction maps `evalModPow f l` on
   $\mathrm{ZMod}(p^l)$, level-$l$ $k$-cycles `IsCycleAtLevel`, lift sets `cycleLiftSet`, one-step
   and multi-step cycle lifts (`IsLiftOfCycle`, `IsLiftAtLevel`), and cylinder sets
   `cycleCylinder`.
2. **Exact division, multipliers, shifts, and Taylor congruences**: iterated exact division
   `divideByPPow`, cycle multipliers and shifts (`cycleMultiplier`, `cycleShift`, `cycleValA`,
   `cycleValB`), first-order Taylor congruences on cylinders (`dvd_iterate_add_pow_mul_sub`,
   `cycleShift_add_pow_mul`), and the semiconjugacy congruence (`cycleShift_eval_sub`).
3. **Cycle movement classes ($p = 2$ and general $p$)**: `StronglyGrowsAtLevel`,
   `StronglySplitsAtLevel`, `WeaklyGrowsAtLevel`, `WeaklySplitsAtLevel`, `GrowsTailsAtLevelTwo`,
   `GrowsAtLevel`, `SplitsAtLevel`, `GrowsTailsAtLevel`, `PartiallySplitsAtLevel`,
   `GrowsForeverFromLevel`, and single-point cylinder reduction lemmas.
4. **Shared dynamical engines**: Banach contraction on growing-tails cylinders
   (`exists_periodicOrbit_of_growsTailsAtLevel`,
   `padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevel`) and minimality from
   transitive lifts (`isMinimalSubset_cycleCylinder_of_transitive_lifts`).

## Main declarations

- `Papers.arxiv_1909_05605.evalModPow`, `Papers.arxiv_1909_05605.IsCycleAtLevel`,
  `Papers.arxiv_1909_05605.cycleLiftSet`, `Papers.arxiv_1909_05605.IsLiftOfCycle`,
  `Papers.arxiv_1909_05605.IsLiftAtLevel`, `Papers.arxiv_1909_05605.cycleCylinder`,
  `Papers.arxiv_1909_05605.divideByPPow`, `Papers.arxiv_1909_05605.cycleMultiplier`,
  `Papers.arxiv_1909_05605.cycleShift`, `Papers.arxiv_1909_05605.cycleValA`,
  `Papers.arxiv_1909_05605.cycleValB`.
- `Papers.arxiv_1909_05605.StronglyGrowsAtLevel`,
  `Papers.arxiv_1909_05605.StronglySplitsAtLevel`,
  `Papers.arxiv_1909_05605.WeaklyGrowsAtLevel`,
  `Papers.arxiv_1909_05605.WeaklySplitsAtLevel`,
  `Papers.arxiv_1909_05605.GrowsTailsAtLevelTwo`,
  `Papers.arxiv_1909_05605.GrowsAtLevel`, `Papers.arxiv_1909_05605.SplitsAtLevel`,
  `Papers.arxiv_1909_05605.GrowsTailsAtLevel`,
  `Papers.arxiv_1909_05605.PartiallySplitsAtLevel`,
  `Papers.arxiv_1909_05605.GrowsForeverFromLevel`.
- `Papers.arxiv_1909_05605.exists_periodicOrbit_of_growsTailsAtLevel`,
  `Papers.arxiv_1909_05605.padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevel`,
  `Papers.arxiv_1909_05605.isMinimalSubset_cycleCylinder_of_transitive_lifts`.

## Source correspondence

- Section 2.2, equations `(\ref{a_l})`--`(\ref{b_l})` and `(\ref{def: A_l and B_l})`:
  `evalModPow`, `IsCycleAtLevel`, `cycleLiftSet`, `IsLiftOfCycle`, `IsLiftAtLevel`,
  `cycleCylinder`, `divideByPPow`, `cycleMultiplier`, `cycleShift`, `cycleValA`, `cycleValB`,
  `dvd_of_isLiftOfCycle`, `toZModPow_cycleMultiplier_eq_of_mem_cycleCylinder`,
  `cycleShift_add_pow_mul`, `cycleShift_eval_sub`.
- Section 2.2, Definition 2.2: `StronglyGrowsAtLevel`,
  `StronglySplitsAtLevel`, `WeaklyGrowsAtLevel`, `WeaklySplitsAtLevel`, `GrowsTailsAtLevelTwo`.
- Section 2.2, Definition 2.4: `GrowsAtLevel`, `SplitsAtLevel`,
  `GrowsTailsAtLevel`, `PartiallySplitsAtLevel`, `GrowsForeverFromLevel`.
- Section 2.2, shared dynamical engines for Proposition 2.3 (1), (5) and Proposition 2.5 (3):
  `exists_periodicOrbit_of_growsTailsAtLevel`,
  `padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevel`,
  `isMinimalSubset_cycleCylinder_of_transitive_lifts`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. Residue-Ring Cycles, Lifts, and Cylinders -/

section CyclesAndLifts

/-- Evaluation of a polynomial $f \in \mathbb{Z}_p[X]$ on the finite residue ring
$\mathrm{ZMod}(p^l)$ induced by `PadicInt.toZModPow l`. -/
noncomputable def evalModPow {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l : ℕ) :
    ZMod (p ^ l) → ZMod (p ^ l) :=
  fun a ↦ (f.map (PadicInt.toZModPow l)).eval a

lemma evalModPow_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l : ℕ) :
    evalModPow f l = fun a ↦ (f.map (PadicInt.toZModPow l)).eval a := rfl

@[simp]
theorem evalModPow_toZModPow {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l : ℕ) (x : ℤ_[p]) :
    evalModPow f l (PadicInt.toZModPow l x) = PadicInt.toZModPow l (f.eval x) := by
  change (f.map (PadicInt.toZModPow l)).eval (PadicInt.toZModPow l x) =
    PadicInt.toZModPow l (f.eval x)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

@[simp]
theorem evalModPow_iterate_toZModPow {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l n : ℕ)
    (x : ℤ_[p]) :
    (evalModPow f l)^[n] (PadicInt.toZModPow l x) =
      PadicInt.toZModPow l ((fun y ↦ f.eval y)^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, evalModPow_toZModPow, Function.iterate_succ_apply']

/-- Compatibility of `evalModPow` with the canonical projection
$\mathrm{ZMod}(p^{l_2}) \to \mathrm{ZMod}(p^{l_1})$ for $l_1 \le l_2$. -/
theorem castHom_evalModPow {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂)
    (a : ZMod (p ^ l₂)) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ l₁)) (evalModPow f l₂ a) =
      evalModPow f l₁ (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ l₁)) a) := by
  rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) l₂) a with ⟨x, rfl⟩
  simp only [evalModPow_toZModPow, ZMod.castHom_apply, PadicInt.cast_toZModPow l₁ l₂ hle]

/-- Iterated compatibility of `evalModPow` with the canonical projection
$\mathrm{ZMod}(p^{l_2}) \to \mathrm{ZMod}(p^{l_1})$ for $l_1 \le l_2$. -/
theorem castHom_evalModPow_iterate {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) {l₁ l₂ : ℕ}
    (hle : l₁ ≤ l₂) (n : ℕ) (a : ZMod (p ^ l₂)) :
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ l₁)) ((evalModPow f l₂)^[n] a) =
      (evalModPow f l₁)^[n] (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ l₁)) a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', castHom_evalModPow f hle, ih, Function.iterate_succ_apply']

@[simp]
theorem evalModPow_monomialPoly {p : ℕ} [Fact p.Prime] (m l : ℕ) (a : ZMod (p ^ l)) :
    evalModPow (monomialPoly p m) l a = a ^ m := by
  change ((monomialPoly p m).map (PadicInt.toZModPow l)).eval a = a ^ m
  rw [monomialPoly_def, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- A finite subset $\sigma \subseteq \mathrm{ZMod}(p^l)$ is a $k$-cycle of $f \in \mathbb{Z}_p[X]$
at level $l$ if $l \ge 1$, $k \ge 1$, $|\sigma| = k$, and $\sigma$ is generated as the length-$k$
periodic orbit of an element $x \in \sigma$ under `evalModPow f l`. -/
def IsCycleAtLevel {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) : Prop :=
  1 ≤ l ∧ 1 ≤ k ∧ σ.card = k ∧
    ∃ x ∈ σ, (evalModPow f l)^[k] x = x ∧
      σ = (Finset.range k).image (fun j ↦ (evalModPow f l)^[j] x)

lemma isCycleAtLevel_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) :
    IsCycleAtLevel f l k σ =
      (1 ≤ l ∧ 1 ≤ k ∧ σ.card = k ∧
        ∃ x ∈ σ, (evalModPow f l)^[k] x = x ∧
          σ = (Finset.range k).image (fun j ↦ (evalModPow f l)^[j] x)) := rfl

lemma IsCycleAtLevel.one_le_level {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) : 1 ≤ l := hσ.1

lemma IsCycleAtLevel.one_le_length {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) : 1 ≤ k := hσ.2.1

lemma IsCycleAtLevel.card_eq {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) : σ.card = k := hσ.2.2.1

lemma IsCycleAtLevel.nonempty {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) : σ.Nonempty :=
  Finset.card_pos.mp (hσ.card_eq ▸ hσ.one_le_length)

/-- Every element $y \in \sigma$ of a level-$l$ $k$-cycle has minimal period $k$ under
`evalModPow f l`, is fixed by `(evalModPow f l)^[k]`, and generates $\sigma$ as its length-$k$
forward orbit. -/
theorem IsCycleAtLevel.forall_mem {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) :
    ∀ y ∈ σ, (evalModPow f l)^[k] y = y ∧
      Function.minimalPeriod (evalModPow f l) y = k ∧
      σ = (Finset.range k).image (fun j ↦ (evalModPow f l)^[j] y) := by
  rcases hσ with ⟨_, hk, hcard, x, _, hxk, hσ_eq⟩
  let g := evalModPow f l
  have hper_x : Function.IsPeriodicPt g k x := hxk
  have hinj : Set.InjOn (fun j ↦ g^[j] x) (Finset.range k) :=
    Finset.injOn_of_card_image_eq (by rw [← hσ_eq, hcard, Finset.card_range])
  have hmin_x : Function.minimalPeriod g x = k := by
    have hle : Function.minimalPeriod g x ≤ k := hper_x.minimalPeriod_le hk
    by_contra hne
    have hlt : Function.minimalPeriod g x < k := lt_of_le_of_ne hle hne
    have h0 := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) (by simp)
    have hpos : 0 < Function.minimalPeriod g x := hper_x.minimalPeriod_pos hk
    omega
  intro y hy
  rcases Finset.mem_image.mp (hσ_eq ▸ hy) with ⟨i, _, rfl⟩
  have hper_y : Function.IsPeriodicPt g k (g^[i] x) := hper_x.apply_iterate i
  have hmin_y : Function.minimalPeriod g (g^[i] x) = k := by
    rw [Function.minimalPeriod_apply_iterate ⟨k, hk, hper_x⟩ i, hmin_x]
  refine ⟨hper_y, hmin_y, Eq.symm (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_)⟩
  · rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    rw [← Function.iterate_add_apply, ← hper_x.iterate_mod_apply (j + i), hσ_eq]
    exact Finset.mem_image.mpr ⟨(j + i) % k, Finset.mem_range.mpr (Nat.mod_lt _ hk), rfl⟩
  · have hinj_y : Set.InjOn (fun j ↦ g^[j] (g^[i] x)) (Finset.range k) := fun a ha b hb hab ↦ by
      rw [Finset.coe_range, ← hmin_y] at ha hb
      exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab
    rw [hcard, Finset.card_image_of_injOn hinj_y, Finset.card_range]

lemma IsCycleAtLevel.minimalPeriod_eq {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {y : ZMod (p ^ l)} (hy : y ∈ σ) :
    Function.minimalPeriod (evalModPow f l) y = k :=
  (hσ.forall_mem y hy).2.1

lemma IsCycleAtLevel.evalModPow_mem {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {y : ZMod (p ^ l)} (hy : y ∈ σ) :
    evalModPow f l y ∈ σ := by
  rcases hσ.forall_mem y hy with ⟨hyk, -, hσ_eq⟩
  have hper : Function.IsPeriodicPt (evalModPow f l) k y := hyk
  have heq : evalModPow f l y = (evalModPow f l)^[1 % k] y := by
    rw [hper.iterate_mod_apply 1, Function.iterate_one]
  rw [heq, hσ_eq]
  exact Finset.mem_image.mpr ⟨1 % k, Finset.mem_range.mpr (Nat.mod_lt 1 hσ.one_le_length), rfl⟩

lemma IsCycleAtLevel.evalModPow_iterate_mem {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) (n : ℕ) {y : ZMod (p ^ l)}
    (hy : y ∈ σ) : (evalModPow f l)^[n] y ∈ σ := by
  induction n with
  | zero => simpa using hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact hσ.evalModPow_mem ih

/-- Constructor for `IsCycleAtLevel` from an element of minimal period $k$. -/
theorem isCycleAtLevel_of_minimalPeriod {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {x : ZMod (p ^ l)} (hl : 1 ≤ l) (hk : 1 ≤ k)
    (hmin : Function.minimalPeriod (evalModPow f l) x = k) :
    IsCycleAtLevel f l k ((Finset.range k).image (fun j ↦ (evalModPow f l)^[j] x)) := by
  have hinj : Set.InjOn (fun j ↦ (evalModPow f l)^[j] x) (Finset.range k) := fun a ha b hb hab ↦ by
    rw [Finset.coe_range, ← hmin] at ha hb
    exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab
  exact ⟨hl, hk, by rw [Finset.card_image_of_injOn hinj, Finset.card_range], x,
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩,
    by rw [← hmin, Function.iterate_minimalPeriod], rfl⟩

/-- Characterization of $1$-cycles `{a}` at level $l$. -/
theorem isCycleAtLevel_singleton_iff {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l : ℕ}
    {a : ZMod (p ^ l)} :
    IsCycleAtLevel f l 1 {a} ↔ 1 ≤ l ∧ evalModPow f l a = a :=
  ⟨fun hσ ↦ ⟨hσ.one_le_level, by simpa using (hσ.forall_mem a (Finset.mem_singleton_self a)).1⟩,
    fun ⟨hl, ha⟩ ↦ ⟨hl, le_rfl, Finset.card_singleton a, a, Finset.mem_singleton_self a,
      by simpa using ha, by simp⟩⟩

/-- Characterization of $2$-cycles `{a, b}` at level $l$. -/
theorem isCycleAtLevel_pair_iff {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l : ℕ}
    {a b : ZMod (p ^ l)} :
    IsCycleAtLevel f l 2 {a, b} ↔
      1 ≤ l ∧ a ≠ b ∧ evalModPow f l a = b ∧ evalModPow f l b = a := by
  constructor
  · intro hσ
    have hab : a ≠ b := fun h ↦ by subst h; have hc := hσ.card_eq; simp at hc
    rcases hσ.forall_mem a (by simp) with ⟨ha2, -, _⟩
    have hmem : evalModPow f l a ∈ ({a, b} : Finset (ZMod (p ^ l))) :=
      hσ.evalModPow_mem (by simp)
    have hfa_ne : evalModPow f l a ≠ a := fun hfix ↦ by
      have hmin := hσ.minimalPeriod_eq (y := a) (by simp)
      rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix] at hmin; omega
    have hfa : evalModPow f l a = b := by
      rcases Finset.mem_insert.mp hmem with h | hb
      · exact False.elim (hfa_ne h)
      · exact Finset.mem_singleton.mp hb
    exact ⟨hσ.one_le_level, hab, hfa, by simpa [Function.iterate_succ_apply', hfa] using ha2⟩
  · rintro ⟨hl, hab, hfa, hfb⟩
    refine ⟨hl, by omega, Finset.card_pair hab, a, by simp,
      by simp [Function.iterate_succ_apply', hfa, hfb], ?_⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨0, by omega, hz.symm⟩)
        (fun hz ↦ ⟨1, by omega, by simpa [hz] using hfa⟩),
      fun ⟨j, hj, hjz⟩ ↦ by
        interval_cases j
        · exact Or.inl hjz.symm
        · exact Or.inr (by simpa [← hjz] using hfa)⟩

/-- Two cycles of $f$ at the same level $l$ are either identical (with the same length) or
disjoint. -/
theorem IsCycleAtLevel.eq_or_disjoint {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k₁ k₂ : ℕ}
    {σ₁ σ₂ : Finset (ZMod (p ^ l))} (h₁ : IsCycleAtLevel f l k₁ σ₁)
    (h₂ : IsCycleAtLevel f l k₂ σ₂) :
    (σ₁ = σ₂ ∧ k₁ = k₂) ∨ Disjoint σ₁ σ₂ := by
  by_cases hdisj : Disjoint σ₁ σ₂
  · exact Or.inr hdisj
  · rcases Finset.not_disjoint_iff.mp hdisj with ⟨y, hy₁, hy₂⟩
    have hk : k₁ = k₂ := (h₁.minimalPeriod_eq hy₁).symm.trans (h₂.minimalPeriod_eq hy₂)
    subst hk
    exact Or.inl ⟨(h₁.forall_mem y hy₁).2.2.trans (h₂.forall_mem y hy₂).2.2.symm, rfl⟩

/-- The lift set $X_\sigma \subseteq \mathrm{ZMod}(p^{l+1})$ consisting of all level-$(l + 1)$
residues projecting into $\sigma \subseteq \mathrm{ZMod}(p^l)$. -/
def cycleLiftSet {p : ℕ} [Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) :
    Finset (ZMod (p ^ (l + 1))) :=
  Finset.univ.filter (fun y ↦
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y ∈ σ)

lemma cycleLiftSet_def {p : ℕ} [Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) :
    cycleLiftSet l σ =
      Finset.univ.filter (fun y ↦
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y ∈ σ) := rfl

@[simp, grind =]
lemma mem_cycleLiftSet_iff {p : ℕ} [Fact p.Prime] {l : ℕ} {σ : Finset (ZMod (p ^ l))}
    {y : ZMod (p ^ (l + 1))} :
    y ∈ cycleLiftSet l σ ↔
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y ∈ σ := by
  rw [cycleLiftSet_def, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ y, h⟩⟩

/-- If $\sigma$ is a cycle of $f$ at level $l$, then `evalModPow f (l + 1)` maps `cycleLiftSet l σ`
into itself. -/
theorem mapsTo_evalModPow_cycleLiftSet {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) :
    Set.MapsTo (evalModPow f (l + 1)) (cycleLiftSet l σ : Set (ZMod (p ^ (l + 1))))
      (cycleLiftSet l σ : Set (ZMod (p ^ (l + 1)))) := by
  intro y hy
  simp only [Finset.mem_coe, mem_cycleLiftSet_iff] at hy ⊢
  rw [castHom_evalModPow f (Nat.le_succ l)]
  exact hσ.evalModPow_mem hy

/-- The lift set $X_\sigma \subseteq \mathrm{ZMod}(p^{l+1})$ has cardinality $p |\sigma|$. -/
theorem card_cycleLiftSet {p : ℕ} [hp : Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) :
    (cycleLiftSet l σ).card = p * σ.card := by
  have hp_pos : 0 < p := hp.out.pos
  have hpl_pos : 0 < p ^ l := pow_pos hp_pos l
  have : NeZero (p ^ l) := ⟨hpl_pos.ne'⟩
  have : NeZero (p ^ (l + 1)) := ⟨(pow_pos hp_pos (l + 1)).ne'⟩
  let φ : ZMod (p ^ l) × ℕ → ZMod (p ^ (l + 1)) :=
    fun q ↦ ((q.1.val + p ^ l * q.2 : ℕ) : ZMod (p ^ (l + 1)))
  have hlt : ∀ a : ZMod (p ^ l), ∀ t < p, a.val + p ^ l * t < p ^ (l + 1) := fun a t ht ↦
    calc a.val + p ^ l * t
      _ < p ^ l + p ^ l * t := Nat.add_lt_add_right (ZMod.val_lt a) _
      _ = p ^ l * (t + 1) := by ring
      _ ≤ p ^ l * p := Nat.mul_le_mul_left (p ^ l) (Nat.succ_le_of_lt ht)
      _ = p ^ (l + 1) := (pow_succ p l).symm
  have heq_set : cycleLiftSet l σ = (σ ×ˢ Finset.range p).image φ := by
    ext y
    simp only [mem_cycleLiftSet_iff, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists, φ]
    refine ⟨fun hy ↦ ⟨ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y,
        y.val / p ^ l, ⟨hy, Nat.div_lt_of_lt_mul (by simpa [pow_succ] using ZMod.val_lt y)⟩, ?_⟩,
      fun ⟨a, t, ⟨ha, _⟩, hy⟩ ↦ ?_⟩
    · have hcast_val : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y).val =
          y.val % p ^ l := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.val_natCast]
      rw [hcast_val, Nat.mod_add_div, ZMod.natCast_zmod_val]
    · subst hy
      have hproj : ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l))
          ((a.val + p ^ l * t : ℕ) : ZMod (p ^ (l + 1))) = a := by
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
      rwa [hproj]
  have hinj : Set.InjOn φ ↑(σ ×ˢ Finset.range p) := by
    rintro ⟨a₁, t₁⟩ h₁ ⟨a₂, t₂⟩ h₂ hφ
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    have hv := congrArg ZMod.val hφ
    rw [ZMod.val_natCast_of_lt (hlt a₁ t₁ h₁.2), ZMod.val_natCast_of_lt (hlt a₂ t₂ h₂.2)] at hv
    have hmod := congrArg (· % p ^ l) hv
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a₁),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a₂)] at hmod
    have ha_eq : a₁ = a₂ := ZMod.val_injective _ hmod
    subst ha_eq
    have ht_eq : t₁ = t₂ := Nat.eq_of_mul_eq_mul_left hpl_pos (Nat.add_left_cancel hv)
    subst ht_eq; rfl
  rw [heq_set, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, mul_comm]

/-- A level-$(l + 1)$ cycle $\tau \subseteq \mathrm{ZMod}(p^{l+1})$ of length $k'$ is a lift of
$\sigma \subseteq \mathrm{ZMod}(p^l)$ if $\tau \subseteq X_\sigma$ and $\tau$ is a $k'$-cycle of
$f$ at level $l + 1$. -/
def IsLiftOfCycle {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l : ℕ)
    (σ : Finset (ZMod (p ^ l))) (k' : ℕ) (τ : Finset (ZMod (p ^ (l + 1)))) : Prop :=
  τ ⊆ cycleLiftSet l σ ∧ IsCycleAtLevel f (l + 1) k' τ

lemma isLiftOfCycle_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l : ℕ)
    (σ : Finset (ZMod (p ^ l))) (k' : ℕ) (τ : Finset (ZMod (p ^ (l + 1)))) :
    IsLiftOfCycle f l σ k' τ = (τ ⊆ cycleLiftSet l σ ∧ IsCycleAtLevel f (l + 1) k' τ) := rfl

/-- Every lift $\tau$ of a $k$-cycle $\sigma$ from level $l$ to level $l + 1$ has length $k'$
divisible by $k$ and projects surjectively onto $\sigma$. -/
theorem dvd_of_isLiftOfCycle {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k k' : ℕ}
    {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hσ : IsCycleAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k' τ) :
    k ∣ k' ∧
      τ.image (ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l))) = σ := by
  let π := ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l))
  rcases hτ.2.nonempty with ⟨y, hyτ⟩
  have hxσ : π y ∈ σ := mem_cycleLiftSet_iff.mp (hτ.1 hyτ)
  rcases hτ.2.forall_mem y hyτ with ⟨hyk', -, hτ_eq⟩
  have hper_πy : Function.IsPeriodicPt (evalModPow f l) k' (π y) := by
    change (evalModPow f l)^[k'] (π y) = π y
    rw [← castHom_evalModPow_iterate f (Nat.le_succ l) k' y, hyk']
  have hdvd : k ∣ k' := (hσ.minimalPeriod_eq hxσ) ▸ hper_πy.minimalPeriod_dvd
  refine ⟨hdvd, Finset.Subset.antisymm (fun a ha ↦ ?_) ?_⟩
  · rcases Finset.mem_image.mp ha with ⟨z, hzτ, rfl⟩
    exact mem_cycleLiftSet_iff.mp (hτ.1 hzτ)
  · have hkle : k ≤ k' := Nat.le_of_dvd hτ.2.one_le_length hdvd
    rw [(hσ.forall_mem (π y) hxσ).2.2]
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    refine Finset.mem_image.mpr ⟨(evalModPow f (l + 1))^[j] y, ?_,
      castHom_evalModPow_iterate f (Nat.le_succ l) j y⟩
    rw [hτ_eq]
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hkle), rfl⟩

/-- Multi-level cycle lift predicate: $\tau \subseteq \mathrm{ZMod}(p^L)$ is a lift of $\sigma
\subseteq \mathrm{ZMod}(p^l)$ of length $k'$ at level $L \ge l$ if $\tau$ is a $k'$-cycle at level
$L$ whose reduction modulo $p^l$ equals $\sigma$. -/
def IsLiftAtLevel {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l L : ℕ)
    (σ : Finset (ZMod (p ^ l))) (k' : ℕ) (τ : Finset (ZMod (p ^ L))) : Prop :=
  ∃ h : l ≤ L, IsCycleAtLevel f L k' τ ∧
    τ.image (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ l))) = σ

lemma isLiftAtLevel_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l L : ℕ)
    (σ : Finset (ZMod (p ^ l))) (k' : ℕ) (τ : Finset (ZMod (p ^ L))) :
    IsLiftAtLevel f l L σ k' τ =
      ∃ h : l ≤ L, IsCycleAtLevel f L k' τ ∧
        τ.image (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ l))) = σ := rfl

/-- Equivalence between `IsLiftAtLevel` at $L = l + 1$ and `IsLiftOfCycle`. -/
theorem isLiftAtLevel_succ_iff_isLiftOfCycle {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k k' : ℕ}
    {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hσ : IsCycleAtLevel f l k σ) :
    IsLiftAtLevel f l (l + 1) σ k' τ ↔ IsLiftOfCycle f l σ k' τ :=
  ⟨fun ⟨_, hτ, him⟩ ↦ ⟨fun _ hy ↦ mem_cycleLiftSet_iff.mpr (him ▸ Finset.mem_image_of_mem _ hy),
      hτ⟩,
    fun hτ ↦ ⟨Nat.le_succ l, hτ.2, (dvd_of_isLiftOfCycle hσ hτ).2⟩⟩

/-- Every cycle $\sigma$ at level $l$ is a lift of itself at level $l$. -/
theorem IsCycleAtLevel.isLiftAtLevel_refl {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) :
    IsLiftAtLevel f l l σ k σ := ⟨le_rfl, hσ, by simp⟩

private lemma castHom_pow_comp_apply {p l₁ l₂ l₃ : ℕ} [Fact p.Prime]
    (h12 : l₁ ≤ l₂) (h23 : l₂ ≤ l₃) (z : ZMod (p ^ l₃)) :
    ZMod.castHom (pow_dvd_pow p h12) (ZMod (p ^ l₁))
      (ZMod.castHom (pow_dvd_pow p h23) (ZMod (p ^ l₂)) z) =
      ZMod.castHom (pow_dvd_pow p (h12.trans h23)) (ZMod (p ^ l₁)) z := by
  rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) l₃) z with ⟨x, rfl⟩
  simp only [ZMod.castHom_apply, PadicInt.cast_toZModPow l₂ l₃ h23,
    PadicInt.cast_toZModPow l₁ l₂ h12, PadicInt.cast_toZModPow l₁ l₃ (h12.trans h23)]

/-- Transitivity of multi-level cycle lifts across $l_1 \le l_2 \le l_3$. -/
theorem IsLiftAtLevel.trans {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l₁ l₂ l₃ k₂ k₃ : ℕ}
    {σ₁ : Finset (ZMod (p ^ l₁))} {σ₂ : Finset (ZMod (p ^ l₂))} {σ₃ : Finset (ZMod (p ^ l₃))}
    (h12 : IsLiftAtLevel f l₁ l₂ σ₁ k₂ σ₂) (h23 : IsLiftAtLevel f l₂ l₃ σ₂ k₃ σ₃) :
    IsLiftAtLevel f l₁ l₃ σ₁ k₃ σ₃ := by
  rcases h12 with ⟨hle12, _, him12⟩
  rcases h23 with ⟨hle23, hcyc3, him23⟩
  refine ⟨hle12.trans hle23, hcyc3, ?_⟩
  rw [← him12, ← him23, Finset.image_image]
  exact Finset.image_congr fun z _ ↦ (castHom_pow_comp_apply hle12 hle23 z).symm

/-- Every multi-level lift $\tau$ of a $k$-cycle $\sigma$ has length divisible by $k$. -/
theorem dvd_of_isLiftAtLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l L k k' : ℕ}
    {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ L))}
    (hσ : IsCycleAtLevel f l k σ) (hτ : IsLiftAtLevel f l L σ k' τ) :
    k ∣ k' := by
  rcases hτ with ⟨hle, hcyc, him⟩
  rcases hcyc.nonempty with ⟨y, hyτ⟩
  let π := ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ l))
  have hxσ : π y ∈ σ := him ▸ Finset.mem_image_of_mem π hyτ
  have hper : Function.IsPeriodicPt (evalModPow f l) k' (π y) := by
    change (evalModPow f l)^[k'] (π y) = π y
    rw [← castHom_evalModPow_iterate f hle k' y, (hcyc.forall_mem y hyτ).1]
  exact (hσ.minimalPeriod_eq hxσ) ▸ hper.minimalPeriod_dvd

/-- The cylinder set $\mathbb{X}_\sigma = \{x \in \mathbb{Z}_p \mid (x \bmod p^l) \in \sigma\}$
associated with a residue set $\sigma \subseteq \mathrm{ZMod}(p^l)$. -/
def cycleCylinder {p : ℕ} [Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) : Set ℤ_[p] :=
  {x : ℤ_[p] | PadicInt.toZModPow l x ∈ σ}

lemma cycleCylinder_def {p : ℕ} [Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) :
    cycleCylinder l σ = {x : ℤ_[p] | PadicInt.toZModPow l x ∈ σ} := rfl

@[simp, grind =]
lemma mem_cycleCylinder_iff {p : ℕ} [Fact p.Prime] {l : ℕ} {σ : Finset (ZMod (p ^ l))}
    {x : ℤ_[p]} :
    x ∈ cycleCylinder l σ ↔ PadicInt.toZModPow l x ∈ σ := Iff.rfl

/-- For a singleton residue $\{a\} \subseteq \mathrm{ZMod}(p^l)$, `cycleCylinder l {a}` coincides
with the $p$-adic ball `padicBall p (a.val : ℤ_[p]) l`. -/
theorem cycleCylinder_singleton {p : ℕ} [Fact p.Prime] (l : ℕ) (a : ZMod (p ^ l)) :
    cycleCylinder l {a} = padicBall p (a.val : ℤ_[p]) l := by
  ext x
  rw [mem_cycleCylinder_iff, Finset.mem_singleton, mem_padicBall_iff_toZModPow,
    map_natCast, ZMod.natCast_zmod_val]

/-- Decomposition of `cycleCylinder l σ` into a finite union of level-$l$ $p$-adic balls. -/
theorem cycleCylinder_eq_biUnion_padicBall {p : ℕ} [Fact p.Prime] (l : ℕ)
    (σ : Finset (ZMod (p ^ l))) :
    cycleCylinder l σ = ⋃ a ∈ σ, padicBall p (a.val : ℤ_[p]) l := by
  ext x
  simp only [mem_cycleCylinder_iff, Set.mem_iUnion, exists_prop, mem_padicBall_iff_toZModPow,
    map_natCast, ZMod.natCast_zmod_val]
  exact ⟨fun hx ↦ ⟨PadicInt.toZModPow l x, hx, rfl⟩, fun ⟨a, ha, hxa⟩ ↦ hxa ▸ ha⟩

/-- Every `cycleCylinder l σ` admits a finite-ball union presentation matching the minimal-component
clause of `IsMinimalDecomposition`. -/
theorem exists_finset_padicBall_cycleCylinder {p : ℕ} [Fact p.Prime] (l : ℕ)
    (σ : Finset (ZMod (p ^ l))) :
    ∃ S : Finset (ℤ_[p] × ℕ), cycleCylinder l σ = ⋃ cl ∈ S, padicBall p cl.1 cl.2 := by
  classical
  refine ⟨σ.image (fun a ↦ ((a.val : ℤ_[p]), l)), ?_⟩
  rw [cycleCylinder_eq_biUnion_padicBall]
  ext x; simp

/-- Every `cycleCylinder l σ` is clopen in $\mathbb{Z}_p$. -/
theorem isClopen_cycleCylinder {p : ℕ} [Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) :
    IsClopen (cycleCylinder l σ) :=
  (isClopen_discrete (σ : Set (ZMod (p ^ l)))).preimage (PadicInt.continuous_toZModPow l)

theorem isOpen_cycleCylinder {p : ℕ} [Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) :
    IsOpen (cycleCylinder l σ) := (isClopen_cycleCylinder l σ).isOpen

theorem isClosed_cycleCylinder {p : ℕ} [Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) :
    IsClosed (cycleCylinder l σ) := (isClopen_cycleCylinder l σ).isClosed

/-- If $\sigma \subseteq \mathrm{ZMod}(p^l)$ is nonempty, then `cycleCylinder l σ` is nonempty. -/
theorem nonempty_cycleCylinder {p : ℕ} [Fact p.Prime] {l : ℕ} {σ : Finset (ZMod (p ^ l))}
    (hσ : σ.Nonempty) : (cycleCylinder l σ).Nonempty := by
  rcases hσ with ⟨a, ha⟩
  exact ⟨(a.val : ℤ_[p]), by simpa using ha⟩

/-- If $\sigma$ is a cycle of $f$ at level $l$, then `cycleCylinder l σ` is forward invariant under
`fun x ↦ f.eval x`. -/
theorem mapsTo_cycleCylinder {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) :
    Set.MapsTo (fun x ↦ f.eval x) (cycleCylinder l σ) (cycleCylinder l σ) := by
  intro x hx
  rw [mem_cycleCylinder_iff] at hx ⊢
  rw [← evalModPow_toZModPow]
  exact hσ.evalModPow_mem hx

@[simp]
theorem cycleCylinder_cycleLiftSet {p : ℕ} [Fact p.Prime] (l : ℕ) (σ : Finset (ZMod (p ^ l))) :
    cycleCylinder (l + 1) (cycleLiftSet l σ) = cycleCylinder l σ := by
  ext x; simp [mem_cycleCylinder_iff, mem_cycleLiftSet_iff]

/-- The cylinder of any lift $\tau$ at level $L \ge l$ is contained in `cycleCylinder l σ`. -/
theorem cycleCylinder_subset_of_isLiftAtLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l L k' : ℕ} {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ L))}
    (hτ : IsLiftAtLevel f l L σ k' τ) :
    cycleCylinder L τ ⊆ cycleCylinder l σ := by
  rcases hτ with ⟨hle, _, him⟩
  intro x hx
  rw [mem_cycleCylinder_iff] at hx ⊢
  rw [← him, ← PadicInt.cast_toZModPow l L hle x, ← ZMod.castHom_apply]
  exact Finset.mem_image_of_mem _ hx

/-- Any lift $\tau$ of a $k$-cycle $\sigma$ at level $l + m$ having maximal possible length
$p^m k$ fills the entire preimage of $\sigma$ in $\mathrm{ZMod}(p^{l+m})$, hence satisfies
`cycleCylinder (l + m) τ = cycleCylinder l σ`. -/
theorem cycleCylinder_eq_of_isLiftAtLevel_pow_mul {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k m : ℕ} {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + m)))}
    (hσ : IsCycleAtLevel f l k σ) (hτ : IsLiftAtLevel f l (l + m) σ (p ^ m * k) τ) :
    cycleCylinder (l + m) τ = cycleCylinder l σ := by
  let F : ∀ n : ℕ, Finset (ZMod (p ^ (l + n))) := fun n ↦
    Finset.univ.filter (fun y ↦
      ZMod.castHom (pow_dvd_pow p (Nat.le_add_right l n)) (ZMod (p ^ l)) y ∈ σ)
  have hF_card : ∀ n : ℕ, (F n).card = p ^ n * σ.card := fun n ↦ by
    induction n with
    | zero =>
      have heq0 : F 0 = σ := by ext y; simp [F]
      rw [heq0, pow_zero, one_mul]
    | succ n ih =>
      have heq_succ : F (n + 1) = cycleLiftSet (l + n) (F n) := by
        ext y
        simp only [F, mem_cycleLiftSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [castHom_pow_comp_apply (Nat.le_add_right l n) (Nat.le_succ (l + n)) y]
      rw [heq_succ, card_cycleLiftSet, ih, ← mul_assoc, ← pow_succ']
  rcases hτ with ⟨hle, hcyc, him⟩
  have hsub : τ ⊆ F m := fun y hy ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ l)) y ∈ σ
    rw [← him]; exact Finset.mem_image_of_mem _ hy
  have hτ_eq : τ = F m := Finset.eq_of_subset_of_card_le hsub
    (by rw [hF_card m, hσ.card_eq, hcyc.card_eq])
  rw [hτ_eq]
  ext x
  rw [mem_cycleCylinder_iff, mem_cycleCylinder_iff]
  dsimp only [F]
  rw [Finset.mem_filter, ZMod.castHom_apply,
    PadicInt.cast_toZModPow l (l + m) (Nat.le_add_right l m)]
  exact ⟨And.right, fun hx ↦ ⟨Finset.mem_univ _, hx⟩⟩

end CyclesAndLifts

/-! ### 2. Exact Division by $p^l$, Cycle Multipliers, Shifts, and Taylor Congruences -/

section MultipliersAndShifts

/-- Iterated continuous exact division by $p^l$ on $\mathbb{Z}_p$, defined via
`(PadicInt.divideByP p)^[l]`. -/
noncomputable def divideByPPow (p : ℕ) [Fact p.Prime] (l : ℕ) (x : ℤ_[p]) : ℤ_[p] :=
  (PadicInt.divideByP p)^[l] x

lemma divideByPPow_def (p : ℕ) [Fact p.Prime] (l : ℕ) (x : ℤ_[p]) :
    divideByPPow p l x = (PadicInt.divideByP p)^[l] x := rfl

@[simp]
theorem divideByPPow_zero (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    divideByPPow p 0 x = x := rfl

/-- Dividing $p^l x$ by $p^l$ via `divideByPPow` recovers $x$. -/
@[simp]
theorem divideByPPow_pow_mul (p : ℕ) [Fact p.Prime] (l : ℕ) (x : ℤ_[p]) :
    divideByPPow p l ((p : ℤ_[p]) ^ l * x) = x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [divideByPPow_def, Function.iterate_succ_apply, pow_succ', mul_assoc,
      PadicInt.divideByP_mul]
    exact ih

/-- Multiplying `divideByPPow p l x` by $p^l$ recovers $x$ whenever $p^l \mid x$. -/
theorem pow_mul_divideByPPow {p : ℕ} [Fact p.Prime] {l : ℕ} {x : ℤ_[p]}
    (hx : (p : ℤ_[p]) ^ l ∣ x) : (p : ℤ_[p]) ^ l * divideByPPow p l x = x := by
  rcases hx with ⟨y, rfl⟩; rw [divideByPPow_pow_mul]

/-- Extended-natural valuation shift under `divideByPPow`: when $p^l \mid x$,
$v_p(x) = l + v_p(x / p^l)$. -/
theorem enatVal_divideByPPow {p : ℕ} [Fact p.Prime] {l : ℕ} {x : ℤ_[p]}
    (hx : (p : ℤ_[p]) ^ l ∣ x) :
    PadicInt.enatVal x = (l : ℕ∞) + PadicInt.enatVal (divideByPPow p l x) := by
  conv_lhs => rw [← pow_mul_divideByPPow hx]
  rw [PadicInt.enatVal_mul, PadicInt.enatVal_pow, PadicInt.enatVal_p, mul_one]

/-- Congruence characterization for `divideByPPow`: when $p^l \mid x$,
$p^m \mid (x / p^l) - q \iff p^{l + m} \mid x - p^l q$. -/
theorem dvd_sub_divideByPPow_iff {p : ℕ} [Fact p.Prime] {l m : ℕ} {x : ℤ_[p]}
    (hx : (p : ℤ_[p]) ^ l ∣ x) (q : ℤ_[p]) :
    (p : ℤ_[p]) ^ m ∣ divideByPPow p l x - q ↔ (p : ℤ_[p]) ^ (l + m) ∣ x - (p : ℤ_[p]) ^ l * q := by
  have hne : (p : ℤ_[p]) ^ l ≠ 0 := pow_ne_zero l (NeZero.ne (p : ℤ_[p]))
  conv_rhs => rw [pow_add, ← pow_mul_divideByPPow hx, ← mul_sub]
  exact (mul_dvd_mul_iff_left hne).symm

/-- The cycle multiplier $a_l(x) = \prod_{j=0}^{k-1} f'(f^{[j]}(x))$ along the first $k$ iterates of
$f \in \mathbb{Z}_p[X]$ starting at $x \in \mathbb{Z}_p$. -/
noncomputable def cycleMultiplier {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (k : ℕ) (x : ℤ_[p]) :
    ℤ_[p] :=
  ∏ j ∈ Finset.range k, f.derivative.eval ((fun y ↦ f.eval y)^[j] x)

lemma cycleMultiplier_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (k : ℕ) (x : ℤ_[p]) :
    cycleMultiplier f k x =
      ∏ j ∈ Finset.range k, f.derivative.eval ((fun y ↦ f.eval y)^[j] x) := rfl

@[simp]
theorem cycleMultiplier_one {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (x : ℤ_[p]) :
    cycleMultiplier f 1 x = f.derivative.eval x := by simp [cycleMultiplier_def]

theorem cycleMultiplier_two {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (x : ℤ_[p]) :
    cycleMultiplier f 2 x = f.derivative.eval x * f.derivative.eval (f.eval x) := by
  simp [cycleMultiplier_def, Finset.prod_range_succ]

/-- Chain-rule identification of `cycleMultiplier f k x` with $(f^{[k]})'(x)$. -/
theorem cycleMultiplier_eq_eval_derivative_polyIterate {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X])
    (k : ℕ) (x : ℤ_[p]) :
    cycleMultiplier f k x = (f.polyIterate k).derivative.eval x :=
  (Polynomial.eval_derivative_polyIterate f k x).symm

/-- The cycle shift $b_l(x) = (f^{[k]}(x) - x) / p^l$ at level $l$ and period $k$. -/
noncomputable def cycleShift {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ) (x : ℤ_[p]) :
    ℤ_[p] :=
  divideByPPow p l ((fun y ↦ f.eval y)^[k] x - x)

lemma cycleShift_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ) (x : ℤ_[p]) :
    cycleShift f l k x = divideByPPow p l ((fun y ↦ f.eval y)^[k] x - x) := rfl

/-- For every point $x$ in the cylinder of a level-$l$ $k$-cycle $\sigma$, $p^l$ divides
$f^{[k]}(x) - x$. -/
theorem dvd_iterate_sub_of_mem_cycleCylinder {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) :
    (p : ℤ_[p]) ^ l ∣ (fun y ↦ f.eval y)^[k] x - x := by
  rw [← PadicInt.toZModPow_eq_iff_dvd_sub, ← evalModPow_iterate_toZModPow]
  exact ((hσ.forall_mem (PadicInt.toZModPow l x) hx).1).symm

/-- Fundamental identity $p^l b_l(x) = f^{[k]}(x) - x$ on `cycleCylinder l σ`. -/
theorem pow_mul_cycleShift {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) :
    (p : ℤ_[p]) ^ l * cycleShift f l k x = (fun y ↦ f.eval y)^[k] x - x :=
  pow_mul_divideByPPow (dvd_iterate_sub_of_mem_cycleCylinder hσ hx)

/-- The valuation $A_l(x) = v_p(a_l(x) - 1)$ of the shifted cycle multiplier. -/
noncomputable def cycleValA {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (k : ℕ) (x : ℤ_[p]) : ℕ∞ :=
  PadicInt.enatVal (cycleMultiplier f k x - 1)

lemma cycleValA_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (k : ℕ) (x : ℤ_[p]) :
    cycleValA f k x = PadicInt.enatVal (cycleMultiplier f k x - 1) := rfl

/-- The valuation $B_l(x) = v_p(b_l(x))$ of the cycle shift at level $l$. -/
noncomputable def cycleValB {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ) (x : ℤ_[p]) : ℕ∞ :=
  PadicInt.enatVal (cycleShift f l k x)

lemma cycleValB_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ) (x : ℤ_[p]) :
    cycleValB f l k x = PadicInt.enatVal (cycleShift f l k x) := rfl

/-- On `cycleCylinder l σ`, $v_p(f^{[k]}(x) - x) = l + B_l(x)$. -/
theorem enatVal_iterate_sub_eq_add_cycleValB {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) :
    PadicInt.enatVal ((fun y ↦ f.eval y)^[k] x - x) = (l : ℕ∞) + cycleValB f l k x :=
  enatVal_divideByPPow (dvd_iterate_sub_of_mem_cycleCylinder hσ hx)

/-- On `cycleCylinder l σ`, the truncation of `cycleMultiplier f k x` modulo $p^l$ is independent of
the choice of point $x \in \mathbb{X}_\sigma$. -/
theorem toZModPow_cycleMultiplier_eq_of_mem_cycleCylinder {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x y : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (hy : y ∈ cycleCylinder l σ) :
    PadicInt.toZModPow l (cycleMultiplier f k x) =
      PadicInt.toZModPow l (cycleMultiplier f k y) := by
  have hprod : ∀ z ∈ cycleCylinder l σ,
      PadicInt.toZModPow l (cycleMultiplier f k z) = ∏ c ∈ σ, evalModPow f.derivative l c := by
    intro z hz
    rw [cycleMultiplier_def, map_prod]
    have hstep : ∀ j : ℕ,
        PadicInt.toZModPow l (f.derivative.eval ((fun w ↦ f.eval w)^[j] z)) =
          evalModPow f.derivative l ((evalModPow f l)^[j] (PadicInt.toZModPow l z)) := fun j ↦ by
      rw [← evalModPow_toZModPow, evalModPow_iterate_toZModPow]
    simp_rw [hstep]
    rcases hσ.forall_mem (PadicInt.toZModPow l z) hz with ⟨-, hmin, hσ_eq⟩
    have hinj : Set.InjOn (fun j ↦ (evalModPow f l)^[j] (PadicInt.toZModPow l z))
        (Finset.range k) := fun a ha b hb hab ↦ by
      rw [Finset.coe_range, ← hmin] at ha hb
      exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab
    rw [hσ_eq, Finset.prod_image hinj]
  rw [hprod x hx, hprod y hy]

theorem toZModPow_le_cycleMultiplier_eq_of_mem_cycleCylinder {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p][X]} {m l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hml : m ≤ l)
    (hσ : IsCycleAtLevel f l k σ) {x y : ℤ_[p]} (hx : x ∈ cycleCylinder l σ)
    (hy : y ∈ cycleCylinder l σ) :
    PadicInt.toZModPow m (cycleMultiplier f k x) =
      PadicInt.toZModPow m (cycleMultiplier f k y) := by
  rw [← PadicInt.cast_toZModPow m l hml (cycleMultiplier f k x),
    ← PadicInt.cast_toZModPow m l hml (cycleMultiplier f k y),
    toZModPow_cycleMultiplier_eq_of_mem_cycleCylinder hσ hx hy]

theorem toZMod_cycleMultiplier_eq_of_mem_cycleCylinder {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x y : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (hy : y ∈ cycleCylinder l σ) :
    PadicInt.toZMod (cycleMultiplier f k x) = PadicInt.toZMod (cycleMultiplier f k y) := by
  have hl0 : l ≠ 0 := Nat.pos_iff_ne_zero.mp hσ.one_le_level
  rw [← PadicInt.cast_toZModPow_eq_toZMod hl0 (cycleMultiplier f k x),
    ← PadicInt.cast_toZModPow_eq_toZMod hl0 (cycleMultiplier f k y),
    toZModPow_cycleMultiplier_eq_of_mem_cycleCylinder hσ hx hy]

/-- First-order Taylor expansion of the $k$-th iterate on `cycleCylinder l σ` modulo $p^{2l}$:
$f^{[k]}(x + p^l z) \equiv x + p^l (b_l(x) + a_l(x) z) \pmod{p^{2l}}$. -/
theorem dvd_iterate_add_pow_mul_sub {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ (2 * l) ∣
      (fun y ↦ f.eval y)^[k] (x + (p : ℤ_[p]) ^ l * z) -
        (x + (p : ℤ_[p]) ^ l * (cycleShift f l k x + cycleMultiplier f k x * z)) := by
  have htay := Ideal.mem_span_singleton.mp
    (Polynomial.eval_add_mul_sub_mem_span_sq (f.polyIterate k) x ((p : ℤ_[p]) ^ l) z)
  rw [← pow_mul, mul_comm l 2, Polynomial.eval_polyIterate, Polynomial.eval_polyIterate,
    ← cycleMultiplier_eq_eval_derivative_polyIterate] at htay
  have hshift := pow_mul_cycleShift hσ hx
  have heq : (fun y ↦ f.eval y)^[k] (x + (p : ℤ_[p]) ^ l * z) -
        (x + (p : ℤ_[p]) ^ l * (cycleShift f l k x + cycleMultiplier f k x * z)) =
      (fun y ↦ f.eval y)^[k] (x + (p : ℤ_[p]) ^ l * z) -
        ((fun y ↦ f.eval y)^[k] x + cycleMultiplier f k x * ((p : ℤ_[p]) ^ l * z)) := by
    linear_combination -hshift
  rwa [heq]

/-- First-order variation of the cycle shift within a $p^l$-ball of `cycleCylinder l σ`:
$b_l(x + p^l z) \equiv b_l(x) + (a_l(x) - 1) z \pmod{p^l}$. -/
theorem cycleShift_add_pow_mul {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ l ∣
      cycleShift f l k (x + (p : ℤ_[p]) ^ l * z) -
        (cycleShift f l k x + (cycleMultiplier f k x - 1) * z) := by
  have hx' : x + (p : ℤ_[p]) ^ l * z ∈ cycleCylinder l σ := by
    have hmem : x + (p : ℤ_[p]) ^ l * z ∈ padicBall p x l :=
      mem_padicBall_iff_exists.mpr ⟨z, rfl⟩
    rw [mem_cycleCylinder_iff, mem_padicBall_iff_toZModPow.mp hmem]
    exact hx
  rw [cycleShift_def, dvd_sub_divideByPPow_iff (dvd_iterate_sub_of_mem_cycleCylinder hσ hx'),
    show l + l = 2 * l by omega]
  convert dvd_iterate_add_pow_mul_sub hσ hx z using 1
  ring

/-- Semiconjugacy congruence for the cycle shift along one step of $f$:
$b_l(f(x)) \equiv f'(x) b_l(x) \pmod{p^l}$ for all $x \in \mathbb{X}_\sigma$. -/
theorem cycleShift_eval_sub {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) :
    (p : ℤ_[p]) ^ l ∣ cycleShift f l k (f.eval x) - f.derivative.eval x * cycleShift f l k x := by
  have hfx : f.eval x ∈ cycleCylinder l σ := mapsTo_cycleCylinder hσ hx
  rw [cycleShift_def, dvd_sub_divideByPPow_iff (dvd_iterate_sub_of_mem_cycleCylinder hσ hfx)]
  have htay := Ideal.mem_span_singleton.mp
    (Polynomial.eval_add_mul_sub_mem_span_sq f x ((p : ℤ_[p]) ^ l) (cycleShift f l k x))
  rw [← pow_mul, show l * 2 = l + l by omega] at htay
  have hshift := pow_mul_cycleShift hσ hx
  have hiter : (fun y ↦ f.eval y)^[k] (f.eval x) =
      f.eval (x + (p : ℤ_[p]) ^ l * cycleShift f l k x) := by
    rw [← Function.iterate_succ_apply (fun y ↦ f.eval y) k x,
      Function.iterate_succ_apply' (fun y ↦ f.eval y) k x, hshift, add_sub_cancel]
  rw [hiter]
  convert htay using 1
  ring

private lemma exists_unit_mul_toZMod_cycleShift_eq {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) {x y : ℤ_[p]}
    (hx : x ∈ cycleCylinder l σ) (hy : y ∈ cycleCylinder l σ)
    (ha1 : PadicInt.toZMod (cycleMultiplier f k x) = 1) :
    ∃ u : ZMod p, u ≠ 0 ∧
      PadicInt.toZMod (cycleShift f l k y) = u * PadicInt.toZMod (cycleShift f l k x) := by
  have hp_dvd_pow : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ l :=
    dvd_pow_self (p : ℤ_[p]) (Nat.pos_iff_ne_zero.mp hσ.one_le_level)
  have hstep_eval : ∀ w ∈ cycleCylinder l σ,
      PadicInt.toZMod (cycleShift f l k (f.eval w)) =
        PadicInt.toZMod (f.derivative.eval w) * PadicInt.toZMod (cycleShift f l k w) :=
    fun w hw ↦ sub_eq_zero.mp <| by
      rw [← map_mul, ← map_sub]
      exact (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (hp_dvd_pow.trans (cycleShift_eval_sub hσ hw))
  have hiter_eval : ∀ j : ℕ,
      PadicInt.toZMod (cycleShift f l k ((fun w ↦ f.eval w)^[j] x)) =
        (∏ i ∈ Finset.range j, PadicInt.toZMod (f.derivative.eval ((fun w ↦ f.eval w)^[i] x))) *
          PadicInt.toZMod (cycleShift f l k x) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',
        hstep_eval ((fun w ↦ f.eval w)^[j] x) ((mapsTo_cycleCylinder hσ).iterate j hx), ih,
        Finset.prod_range_succ]
      ring
  rcases hσ.forall_mem (PadicInt.toZModPow l x) hx with ⟨-, -, hσ_eq⟩
  have hy_mem : PadicInt.toZModPow l y ∈
      (Finset.range k).image (fun j ↦ (evalModPow f l)^[j] (PadicInt.toZModPow l x)) :=
    hσ_eq ▸ hy
  rcases Finset.mem_image.mp hy_mem with ⟨j, hj, hy_mod⟩
  rw [Finset.mem_range] at hj
  rw [evalModPow_iterate_toZModPow] at hy_mod
  rcases mem_padicBall_iff_exists.mp (mem_padicBall_iff_toZModPow.mpr hy_mod.symm) with ⟨z, rfl⟩
  have hfjx : (fun w ↦ f.eval w)^[j] x ∈ cycleCylinder l σ :=
    (mapsTo_cycleCylinder hσ).iterate j hx
  have ha_fjx : PadicInt.toZMod (cycleMultiplier f k ((fun w ↦ f.eval w)^[j] x)) = 1 := by
    rw [toZMod_cycleMultiplier_eq_of_mem_cycleCylinder hσ hfjx hx, ha1]
  have hball_eq :
      PadicInt.toZMod (cycleShift f l k ((fun w ↦ f.eval w)^[j] x + (p : ℤ_[p]) ^ l * z)) =
        PadicInt.toZMod (cycleShift f l k ((fun w ↦ f.eval w)^[j] x)) := by
    have h0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr
      (hp_dvd_pow.trans (cycleShift_add_pow_mul hσ hfjx z))
    rw [map_sub, map_add, map_mul, map_sub, map_one, ha_fjx, sub_self, zero_mul, add_zero,
      sub_eq_zero] at h0
    exact h0
  refine ⟨∏ i ∈ Finset.range j, PadicInt.toZMod (f.derivative.eval ((fun w ↦ f.eval w)^[i] x)),
    fun hprod0 ↦ ?_, by rw [hball_eq, hiter_eval j]⟩
  rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i, hi, hi0⟩
  have hfull0 : PadicInt.toZMod (cycleMultiplier f k x) = 0 := by
    rw [cycleMultiplier_def, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hj)) hi0
  exact one_ne_zero (ha1 ▸ hfull0)

end MultipliersAndShifts

/-! ### 3. Cycle Movement Definitions ($p = 2$ and General $p$) -/

section MovementDefinitions

/-- For $p = 2$, a cycle $\sigma$ at level $l$ **strongly grows** if $a_l(x) \equiv 1 \pmod 4$ and
$b_l(x) \equiv 1 \pmod 2$ for all $x \in \mathbb{X}_\sigma$. -/
def StronglyGrowsAtLevel (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ,
      PadicInt.toZModPow 2 (cycleMultiplier f k x) = 1 ∧
        PadicInt.toZMod (cycleShift f l k x) = 1

lemma stronglyGrowsAtLevel_def (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) :
    StronglyGrowsAtLevel f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = 1 ∧
            PadicInt.toZMod (cycleShift f l k x) = 1) := rfl

/-- For $p = 2$, a cycle $\sigma$ at level $l$ **strongly splits** if $a_l(x) \equiv 1 \pmod 4$ and
$b_l(x) \equiv 0 \pmod 2$ for all $x \in \mathbb{X}_\sigma$. -/
def StronglySplitsAtLevel (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ,
      PadicInt.toZModPow 2 (cycleMultiplier f k x) = 1 ∧
        PadicInt.toZMod (cycleShift f l k x) = 0

lemma stronglySplitsAtLevel_def (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) :
    StronglySplitsAtLevel f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = 1 ∧
            PadicInt.toZMod (cycleShift f l k x) = 0) := rfl

/-- For $p = 2$, a cycle $\sigma$ at level $l$ **weakly grows** if $a_l(x) \equiv 3 \pmod 4$ and
$b_l(x) \equiv 1 \pmod 2$ for all $x \in \mathbb{X}_\sigma$. -/
def WeaklyGrowsAtLevel (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ,
      PadicInt.toZModPow 2 (cycleMultiplier f k x) = 3 ∧
        PadicInt.toZMod (cycleShift f l k x) = 1

lemma weaklyGrowsAtLevel_def (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) :
    WeaklyGrowsAtLevel f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = 3 ∧
            PadicInt.toZMod (cycleShift f l k x) = 1) := rfl

/-- For $p = 2$, a cycle $\sigma$ at level $l$ **weakly splits** if $a_l(x) \equiv 3 \pmod 4$ and
$b_l(x) \equiv 0 \pmod 2$ for all $x \in \mathbb{X}_\sigma$. -/
def WeaklySplitsAtLevel (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ,
      PadicInt.toZModPow 2 (cycleMultiplier f k x) = 3 ∧
        PadicInt.toZMod (cycleShift f l k x) = 0

lemma weaklySplitsAtLevel_def (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) :
    WeaklySplitsAtLevel f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = 3 ∧
            PadicInt.toZMod (cycleShift f l k x) = 0) := rfl

/-- For $p = 2$, a cycle $\sigma$ at level $l$ **grows tails** if $a_l(x) \equiv 0 \pmod 2$ for all
$x \in \mathbb{X}_\sigma$. -/
def GrowsTailsAtLevelTwo (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ, PadicInt.toZMod (cycleMultiplier f k x) = 0

lemma growsTailsAtLevelTwo_def (f : ℤ_[2][X]) (l k : ℕ) (σ : Finset (ZMod (2 ^ l))) :
    GrowsTailsAtLevelTwo f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ, PadicInt.toZMod (cycleMultiplier f k x) = 0) := rfl

/-- Over $\mathbb{Z}_p$, a cycle $\sigma$ at level $l$ **grows** if $a_l(x) \equiv 1 \pmod p$ and
$b_l(x) \not\equiv 0 \pmod p$ for all $x \in \mathbb{X}_\sigma$. -/
def GrowsAtLevel {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ,
      PadicInt.toZMod (cycleMultiplier f k x) = 1 ∧
        PadicInt.toZMod (cycleShift f l k x) ≠ 0

lemma growsAtLevel_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) :
    GrowsAtLevel f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ,
          PadicInt.toZMod (cycleMultiplier f k x) = 1 ∧
            PadicInt.toZMod (cycleShift f l k x) ≠ 0) := rfl

/-- Over $\mathbb{Z}_p$, a cycle $\sigma$ at level $l$ **splits** if $a_l(x) \equiv 1 \pmod p$ and
$b_l(x) \equiv 0 \pmod p$ for all $x \in \mathbb{X}_\sigma$. -/
def SplitsAtLevel {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ,
      PadicInt.toZMod (cycleMultiplier f k x) = 1 ∧
        PadicInt.toZMod (cycleShift f l k x) = 0

lemma splitsAtLevel_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) :
    SplitsAtLevel f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ,
          PadicInt.toZMod (cycleMultiplier f k x) = 1 ∧
            PadicInt.toZMod (cycleShift f l k x) = 0) := rfl

/-- Over $\mathbb{Z}_p$, a cycle $\sigma$ at level $l$ **grows tails** if $a_l(x) \equiv 0 \pmod p$
for all $x \in \mathbb{X}_\sigma$. -/
def GrowsTailsAtLevel {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ, PadicInt.toZMod (cycleMultiplier f k x) = 0

lemma growsTailsAtLevel_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) :
    GrowsTailsAtLevel f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ, PadicInt.toZMod (cycleMultiplier f k x) = 0) := rfl

@[simp]
theorem growsTailsAtLevelTwo_iff_growsTailsAtLevel (f : ℤ_[2][X]) (l k : ℕ)
    (σ : Finset (ZMod (2 ^ l))) :
    GrowsTailsAtLevelTwo f l k σ ↔ GrowsTailsAtLevel f l k σ := Iff.rfl

/-- Over $\mathbb{Z}_p$, a cycle $\sigma$ at level $l$ **partially splits** if
$a_l(x) \not\equiv 0, 1 \pmod p$ for all $x \in \mathbb{X}_\sigma$. -/
def PartiallySplitsAtLevel {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) : Prop :=
  IsCycleAtLevel f l k σ ∧
    ∀ x ∈ cycleCylinder l σ,
      PadicInt.toZMod (cycleMultiplier f k x) ≠ 0 ∧
        PadicInt.toZMod (cycleMultiplier f k x) ≠ 1

lemma partiallySplitsAtLevel_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) :
    PartiallySplitsAtLevel f l k σ =
      (IsCycleAtLevel f l k σ ∧
        ∀ x ∈ cycleCylinder l σ,
          PadicInt.toZMod (cycleMultiplier f k x) ≠ 0 ∧
            PadicInt.toZMod (cycleMultiplier f k x) ≠ 1) := rfl

/-- A cycle $\sigma$ at level $l$ **grows forever** from level $l$ if at every level $l + m$
($m \ge 0$) there is a unique lift $\tau$ of length $p^m k$, and $\tau$ grows at level $l + m$. -/
def GrowsForeverFromLevel {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) : Prop :=
  ∀ m : ℕ, ∃! τ : Finset (ZMod (p ^ (l + m))),
    IsLiftAtLevel f l (l + m) σ (p ^ m * k) τ ∧ GrowsAtLevel f (l + m) (p ^ m * k) τ

lemma growsForeverFromLevel_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (l k : ℕ)
    (σ : Finset (ZMod (p ^ l))) :
    GrowsForeverFromLevel f l k σ =
      ∀ m : ℕ, ∃! τ : Finset (ZMod (p ^ (l + m))),
        IsLiftAtLevel f l (l + m) σ (p ^ m * k) τ ∧ GrowsAtLevel f (l + m) (p ^ m * k) τ := rfl

/-- Existence of a growing lift of length $p^m k$ at every level $l + m$ automatically implies
uniqueness (`GrowsForeverFromLevel`), since any lift of length $p^m k$ fills the entire preimage of
$\sigma$. -/
theorem growsForeverFromLevel_iff_forall_exists {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} :
    GrowsForeverFromLevel f l k σ ↔
      ∀ m : ℕ, ∃ τ : Finset (ZMod (p ^ (l + m))),
        IsLiftAtLevel f l (l + m) σ (p ^ m * k) τ ∧ GrowsAtLevel f (l + m) (p ^ m * k) τ := by
  refine ⟨fun h m ↦ (h m).exists, fun h ↦ ?_⟩
  rcases h 0 with ⟨τ₀, ⟨_, hcyc₀, him₀⟩, -⟩
  have hσ_cyc : IsCycleAtLevel f l k σ := by
    have hτ₀ : τ₀ = σ := by simpa using him₀
    simpa [hτ₀] using hcyc₀
  intro m
  rcases h m with ⟨τ, hτ⟩
  refine ⟨τ, hτ, fun τ' hτ' ↦ ?_⟩
  have hcyl : cycleCylinder (l + m) τ' = cycleCylinder (l + m) τ :=
    (cycleCylinder_eq_of_isLiftAtLevel_pow_mul hσ_cyc hτ'.1).trans
      (cycleCylinder_eq_of_isLiftAtLevel_pow_mul hσ_cyc hτ.1).symm
  ext a
  have hmem : ∀ ρ : Finset (ZMod (p ^ (l + m))),
      a ∈ ρ ↔ (a.val : ℤ_[p]) ∈ cycleCylinder (l + m) ρ := fun ρ ↦ by simp
  rw [hmem τ', hcyl, ← hmem τ]

private lemma zmod_two_eq_one_of_ne_zero {u : ZMod 2} (hu : u ≠ 0) : u = 1 := by
  revert u hu; decide

private lemma toZMod_cycleShift_eq_two {f : ℤ_[2][X]} {l k : ℕ} {σ : Finset (ZMod (2 ^ l))}
    (hσ : IsCycleAtLevel f l k σ) {x y : ℤ_[2]} (hx : x ∈ cycleCylinder l σ)
    (hy : y ∈ cycleCylinder l σ) (ha1 : PadicInt.toZMod (cycleMultiplier f k x) = 1) :
    PadicInt.toZMod (cycleShift f l k y) = PadicInt.toZMod (cycleShift f l k x) := by
  rcases exists_unit_mul_toZMod_cycleShift_eq hσ hx hy ha1 with ⟨u, hu0, heq⟩
  rw [heq, zmod_two_eq_one_of_ne_zero hu0, one_mul]

private lemma movement_two_iff_exists {f : ℤ_[2][X]} {l k : ℕ} {σ : Finset (ZMod (2 ^ l))}
    (hl : 2 ≤ l) (α : ZMod (2 ^ 2)) (β : ZMod 2)
    (hα : (ZMod.cast α : ZMod 2) = 1) :
    (IsCycleAtLevel f l k σ ∧
      ∀ x ∈ cycleCylinder l σ,
        PadicInt.toZModPow 2 (cycleMultiplier f k x) = α ∧
          PadicInt.toZMod (cycleShift f l k x) = β) ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = α ∧
            PadicInt.toZMod (cycleShift f l k x) = β := by
  refine ⟨fun ⟨hσ, hall⟩ ↦ ?_, fun ⟨hσ, x, hx, ha, hb⟩ ↦ ⟨hσ, fun y hy ↦ ?_⟩⟩
  · rcases nonempty_cycleCylinder hσ.nonempty with ⟨x, hx⟩
    exact ⟨hσ, x, hx, hall x hx⟩
  · have ha1 : PadicInt.toZMod (cycleMultiplier f k x) = 1 := by
      rw [← PadicInt.cast_toZModPow_eq_toZMod (by decide : (2 : ℕ) ≠ 0), ha, hα]
    exact ⟨(toZModPow_le_cycleMultiplier_eq_of_mem_cycleCylinder hl hσ hy hx).trans ha,
      (toZMod_cycleShift_eq_two hσ hx hy ha1).trans hb⟩

/-- At level $l \ge 2$, checking `StronglyGrowsAtLevel` on $\mathbb{X}_\sigma$ reduces to checking a
single point $x \in \mathbb{X}_\sigma$. -/
theorem stronglyGrowsAtLevel_iff_exists {f : ℤ_[2][X]} {l k : ℕ} {σ : Finset (ZMod (2 ^ l))}
    (hl : 2 ≤ l) :
    StronglyGrowsAtLevel f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = 1 ∧
            PadicInt.toZMod (cycleShift f l k x) = 1 :=
  movement_two_iff_exists hl 1 1 (by decide)

/-- At level $l \ge 2$, checking `StronglySplitsAtLevel` on $\mathbb{X}_\sigma$ reduces to checking
a single point $x \in \mathbb{X}_\sigma$. -/
theorem stronglySplitsAtLevel_iff_exists {f : ℤ_[2][X]} {l k : ℕ} {σ : Finset (ZMod (2 ^ l))}
    (hl : 2 ≤ l) :
    StronglySplitsAtLevel f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = 1 ∧
            PadicInt.toZMod (cycleShift f l k x) = 0 :=
  movement_two_iff_exists hl 1 0 (by decide)

/-- At level $l \ge 2$, checking `WeaklyGrowsAtLevel` on $\mathbb{X}_\sigma$ reduces to checking a
single point $x \in \mathbb{X}_\sigma$. -/
theorem weaklyGrowsAtLevel_iff_exists {f : ℤ_[2][X]} {l k : ℕ} {σ : Finset (ZMod (2 ^ l))}
    (hl : 2 ≤ l) :
    WeaklyGrowsAtLevel f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = 3 ∧
            PadicInt.toZMod (cycleShift f l k x) = 1 :=
  movement_two_iff_exists hl 3 1 (by decide)

/-- At level $l \ge 2$, checking `WeaklySplitsAtLevel` on $\mathbb{X}_\sigma$ reduces to checking a
single point $x \in \mathbb{X}_\sigma$. -/
theorem weaklySplitsAtLevel_iff_exists {f : ℤ_[2][X]} {l k : ℕ} {σ : Finset (ZMod (2 ^ l))}
    (hl : 2 ≤ l) :
    WeaklySplitsAtLevel f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ,
          PadicInt.toZModPow 2 (cycleMultiplier f k x) = 3 ∧
            PadicInt.toZMod (cycleShift f l k x) = 0 :=
  movement_two_iff_exists hl 3 0 (by decide)

/-- Checking `GrowsTailsAtLevel` on $\mathbb{X}_\sigma$ reduces to checking a single point
$x \in \mathbb{X}_\sigma$. -/
theorem growsTailsAtLevel_iff_exists {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} :
    GrowsTailsAtLevel f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ, PadicInt.toZMod (cycleMultiplier f k x) = 0 := by
  refine ⟨fun ⟨hσ, hall⟩ ↦ ?_, fun ⟨hσ, x, hx, ha⟩ ↦ ⟨hσ, fun y hy ↦ ?_⟩⟩
  · rcases nonempty_cycleCylinder hσ.nonempty with ⟨x, hx⟩
    exact ⟨hσ, x, hx, hall x hx⟩
  · exact (toZMod_cycleMultiplier_eq_of_mem_cycleCylinder hσ hy hx).trans ha

/-- Checking `GrowsTailsAtLevelTwo` on $\mathbb{X}_\sigma$ reduces to checking a single point
$x \in \mathbb{X}_\sigma$. -/
theorem growsTailsAtLevelTwo_iff_exists {f : ℤ_[2][X]} {l k : ℕ} {σ : Finset (ZMod (2 ^ l))} :
    GrowsTailsAtLevelTwo f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ, PadicInt.toZMod (cycleMultiplier f k x) = 0 :=
  growsTailsAtLevel_iff_exists

/-- Checking `GrowsAtLevel` on $\mathbb{X}_\sigma$ reduces to checking a single point
$x \in \mathbb{X}_\sigma$. -/
theorem growsAtLevel_iff_exists {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} :
    GrowsAtLevel f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ,
          PadicInt.toZMod (cycleMultiplier f k x) = 1 ∧
            PadicInt.toZMod (cycleShift f l k x) ≠ 0 := by
  refine ⟨fun ⟨hσ, hall⟩ ↦ ?_, fun ⟨hσ, x, hx, ha, hb⟩ ↦ ⟨hσ, fun y hy ↦ ?_⟩⟩
  · rcases nonempty_cycleCylinder hσ.nonempty with ⟨x, hx⟩
    exact ⟨hσ, x, hx, hall x hx⟩
  · rcases exists_unit_mul_toZMod_cycleShift_eq hσ hx hy ha with ⟨u, hu0, heq⟩
    exact ⟨(toZMod_cycleMultiplier_eq_of_mem_cycleCylinder hσ hy hx).trans ha,
      heq ▸ mul_ne_zero hu0 hb⟩

/-- Checking `SplitsAtLevel` on $\mathbb{X}_\sigma$ reduces to checking a single point
$x \in \mathbb{X}_\sigma$. -/
theorem splitsAtLevel_iff_exists {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} :
    SplitsAtLevel f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ,
          PadicInt.toZMod (cycleMultiplier f k x) = 1 ∧
            PadicInt.toZMod (cycleShift f l k x) = 0 := by
  refine ⟨fun ⟨hσ, hall⟩ ↦ ?_, fun ⟨hσ, x, hx, ha, hb⟩ ↦ ⟨hσ, fun y hy ↦ ?_⟩⟩
  · rcases nonempty_cycleCylinder hσ.nonempty with ⟨x, hx⟩
    exact ⟨hσ, x, hx, hall x hx⟩
  · rcases exists_unit_mul_toZMod_cycleShift_eq hσ hx hy ha with ⟨u, _, heq⟩
    exact ⟨(toZMod_cycleMultiplier_eq_of_mem_cycleCylinder hσ hy hx).trans ha,
      by rw [heq, hb, mul_zero]⟩

/-- Checking `PartiallySplitsAtLevel` on $\mathbb{X}_\sigma$ reduces to checking a single point
$x \in \mathbb{X}_\sigma$. -/
theorem partiallySplitsAtLevel_iff_exists {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} :
    PartiallySplitsAtLevel f l k σ ↔
      IsCycleAtLevel f l k σ ∧
        ∃ x ∈ cycleCylinder l σ,
          PadicInt.toZMod (cycleMultiplier f k x) ≠ 0 ∧
            PadicInt.toZMod (cycleMultiplier f k x) ≠ 1 := by
  refine ⟨fun ⟨hσ, hall⟩ ↦ ?_, fun ⟨hσ, x, hx, ha0, ha1⟩ ↦ ⟨hσ, fun y hy ↦ ?_⟩⟩
  · rcases nonempty_cycleCylinder hσ.nonempty with ⟨x, hx⟩
    exact ⟨hσ, x, hx, hall x hx⟩
  · have heq := toZMod_cycleMultiplier_eq_of_mem_cycleCylinder hσ hy hx
    exact ⟨heq ▸ ha0, heq ▸ ha1⟩

end MovementDefinitions

/-! ### 4. Shared Dynamical Engines: Growing-Tails Contraction and Transitive-Lift Minimality -/

section DynamicalEngines

private lemma toZModPow_eq_of_mem_padicBall_val {p : ℕ} [Fact p.Prime] {l : ℕ}
    {a : ZMod (p ^ l)} {x : ℤ_[p]} (hx : x ∈ padicBall p (a.val : ℤ_[p]) l) :
    PadicInt.toZModPow l x = a := by
  rw [mem_padicBall_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val] at hx
  exact hx

private lemma mem_padicBall_toZModPow_val {p : ℕ} [Fact p.Prime] (l : ℕ) (x : ℤ_[p]) :
    x ∈ padicBall p ((PadicInt.toZModPow l x).val : ℤ_[p]) l := by
  rw [mem_padicBall_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val]

private lemma ball_contracting_fixedPt_of_growsTails {p : ℕ} [hp : Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hgt : GrowsTailsAtLevel f l k σ)
    {a : ZMod (p ^ l)} (ha : a ∈ σ) :
    ∃ z : ℤ_[p],
      z ∈ padicBall p (a.val : ℤ_[p]) l ∧
      Function.IsFixedPt ((fun y ↦ f.eval y)^[k]) z ∧
      (∀ w ∈ padicBall p (a.val : ℤ_[p]) l,
        Function.IsFixedPt ((fun y ↦ f.eval y)^[k]) w → w = z) ∧
      (∀ x ∈ padicBall p (a.val : ℤ_[p]) l,
        Filter.Tendsto (fun n : ℕ ↦ ((fun y ↦ f.eval y)^[k])^[n] x) Filter.atTop (nhds z)) := by
  let g : ℤ_[p] → ℤ_[p] := (fun y ↦ f.eval y)^[k]
  let B : Set ℤ_[p] := padicBall p (a.val : ℤ_[p]) l
  have hmaps : Set.MapsTo g B B := fun x hx ↦ by
    rw [mem_padicBall_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val,
      ← evalModPow_iterate_toZModPow, toZModPow_eq_of_mem_padicBall_val hx]
    exact (hgt.1.forall_mem a ha).1
  let K : NNReal := ⟨(p : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg p)⟩
  have hKlt : K < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hlip : LipschitzWith K (hmaps.restrict g B B) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (g x.1) (g y.1) ≤ (p : ℝ)⁻¹ * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    let h : ℤ_[p] := x.1 - y.1
    have hy_cyl : y.1 ∈ cycleCylinder l σ := by
      rw [mem_cycleCylinder_iff, toZModPow_eq_of_mem_padicBall_val y.2]; exact ha
    have hp_mult : (p : ℤ_[p]) ∣ cycleMultiplier f k y.1 :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mp (hgt.2 y.1 hy_cyl)
    have hp_h : (p : ℤ_[p]) ∣ h := by
      have hl_h : (p : ℤ_[p]) ^ l ∣ h := by
        rw [← PadicInt.toZModPow_eq_iff_dvd_sub, toZModPow_eq_of_mem_padicBall_val x.2,
          toZModPow_eq_of_mem_padicBall_val y.2]
      exact (dvd_pow_self (p : ℤ_[p]) (Nat.pos_iff_ne_zero.mp hgt.1.one_le_level)).trans hl_h
    rcases Polynomial.exists_eval_add_eq_taylor_one (f.polyIterate k) y.1 h with ⟨r, hr⟩
    rw [add_sub_cancel y.1 x.1, Polynomial.eval_polyIterate, Polynomial.eval_polyIterate,
      ← cycleMultiplier_eq_eval_derivative_polyIterate] at hr
    have hdiff : g x.1 - g y.1 = (cycleMultiplier f k y.1 + r * h) * h := by linear_combination hr
    rcases dvd_add hp_mult (dvd_mul_of_dvd_right hp_h r) with ⟨w, hw⟩
    rw [hdiff, hw, show (p : ℤ_[p]) * w * h = (p : ℤ_[p]) * h * w by ring, norm_mul, norm_mul,
      PadicInt.norm_p]
    exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (norm_nonneg h))
      (PadicInt.norm_le_one w)
  have hcontr : ContractingWith K (hmaps.restrict g B B) := ⟨hKlt, hlip⟩
  have hcomp : IsComplete B := (isClosed_padicBall p (a.val : ℤ_[p]) l).isComplete
  have : CompleteSpace B := hcomp.completeSpace_coe
  have : Nonempty B := ⟨⟨(a.val : ℤ_[p]), center_mem_padicBall p (a.val : ℤ_[p]) l⟩⟩
  let zB : B := hcontr.fixedPoint (hmaps.restrict g B B)
  refine ⟨zB.1, zB.2, Subtype.ext_iff.mp hcontr.fixedPoint_isFixedPt,
    fun w hwB hfw ↦ ?_, fun x hxB ↦ ?_⟩
  · have hfwB : Function.IsFixedPt (hmaps.restrict g B B) ⟨w, hwB⟩ := Subtype.ext hfw
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hfwB)
  · exact ((continuous_subtype_val.tendsto zB).comp
      (hcontr.tendsto_iterate_fixedPoint ⟨x, hxB⟩)).congr fun n ↦ by
      simp only [Function.comp_apply, MapsTo.iterate_restrict, MapsTo.val_restrict_apply, g]

/-- **Growing-tails periodic-orbit engine**: if a $k$-cycle $\sigma$ of $f \in \mathbb{Z}_p[X]$ at
level $l$ grows tails (`GrowsTailsAtLevel f l k σ`), then each level-$l$ ball
$a + p^l \mathbb{Z}_p$ ($a \in \sigma$) contains a unique fixed point of $f^{[k]}$, and these $k$
points form a single $k$-periodic orbit $O \subseteq \mathbb{X}_\sigma$ of $f$ whose attracting
basin contains $\mathbb{X}_\sigma$. -/
theorem exists_periodicOrbit_of_growsTailsAtLevel {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hgt : GrowsTailsAtLevel f l k σ) :
    (∀ a ∈ σ, ∃! z : ℤ_[p],
      z ∈ padicBall p (a.val : ℤ_[p]) l ∧ Function.IsFixedPt ((fun y ↦ f.eval y)^[k]) z) ∧
    ∃ z₀ ∈ cycleCylinder l σ,
      let O := Set.range fun n : ℕ ↦ (fun y ↦ f.eval y)^[n] z₀
      O ⊆ cycleCylinder l σ ∧ O.Finite ∧ O.ncard = k ∧
      (∀ y ∈ O, Function.IsPeriodicPt (fun w ↦ f.eval w) k y) ∧
      O ⊆ Function.periodicPts (fun w ↦ f.eval w) ∧
      cycleCylinder l σ ⊆ attractingBasin (fun w ↦ f.eval w) O ∧
      ∀ a ∈ σ, ∃! z : ℤ_[p], z ∈ O ∧ z ∈ padicBall p (a.val : ℤ_[p]) l := by
  classical
  let F : ℤ_[p] → ℤ_[p] := fun y ↦ f.eval y
  rcases hgt with ⟨hσ, hgt_mult⟩
  have hex : ∀ a : {a // a ∈ σ}, ∃ z : ℤ_[p],
      z ∈ padicBall p (a.1.val : ℤ_[p]) l ∧ Function.IsFixedPt (F^[k]) z ∧
      (∀ w ∈ padicBall p (a.1.val : ℤ_[p]) l, Function.IsFixedPt (F^[k]) w → w = z) ∧
      (∀ x ∈ padicBall p (a.1.val : ℤ_[p]) l,
        Filter.Tendsto (fun n : ℕ ↦ (F^[k])^[n] x) Filter.atTop (nhds z)) :=
    fun a ↦ ball_contracting_fixedPt_of_growsTails ⟨hσ, hgt_mult⟩ a.2
  choose zPt hzBall hzFix hzUniq hzTend using hex
  have huniq_all : ∀ a ∈ σ, ∃! z : ℤ_[p],
      z ∈ padicBall p (a.val : ℤ_[p]) l ∧ Function.IsFixedPt (F^[k]) z :=
    fun a ha ↦ ⟨zPt ⟨a, ha⟩, ⟨hzBall ⟨a, ha⟩, hzFix ⟨a, ha⟩⟩,
      fun w ⟨hwB, hwF⟩ ↦ hzUniq ⟨a, ha⟩ w hwB hwF⟩
  have hzMod : ∀ (a : ZMod (p ^ l)) (ha : a ∈ σ), PadicInt.toZModPow l (zPt ⟨a, ha⟩) = a :=
    fun a ha ↦ toZModPow_eq_of_mem_padicBall_val (hzBall ⟨a, ha⟩)
  have hzStep : ∀ (a : ZMod (p ^ l)) (ha : a ∈ σ),
      F (zPt ⟨a, ha⟩) = zPt ⟨evalModPow f l a, hσ.evalModPow_mem ha⟩ := by
    intro a ha
    apply hzUniq ⟨evalModPow f l a, hσ.evalModPow_mem ha⟩
    · rw [mem_padicBall_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val,
        ← evalModPow_toZModPow, hzMod a ha]
    · change F^[k] (F (zPt ⟨a, ha⟩)) = F (zPt ⟨a, ha⟩)
      rw [← Function.iterate_succ_apply F k, Function.iterate_succ_apply' F k, (hzFix ⟨a, ha⟩).eq]
  have hzIter : ∀ (n : ℕ) (a : ZMod (p ^ l)) (ha : a ∈ σ),
      F^[n] (zPt ⟨a, ha⟩) = zPt ⟨(evalModPow f l)^[n] a, hσ.evalModPow_iterate_mem n ha⟩ := by
    intro n
    induction n with
    | zero => intro a ha; rfl
    | succ n ih =>
      intro a ha
      rw [Function.iterate_succ_apply', ih a ha, hzStep]
      exact congrArg zPt (Subtype.ext (Function.iterate_succ_apply' (evalModPow f l) n a).symm)
  rcases hσ.nonempty with ⟨a₀, ha₀⟩
  let z₀ := zPt ⟨a₀, ha₀⟩
  let OFin : Finset ℤ_[p] := σ.attach.image zPt
  have hO_eq : (Set.range fun n : ℕ ↦ F^[n] z₀) = (OFin : Set ℤ_[p]) := by
    ext y
    simp only [Set.mem_range, OFin, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨(evalModPow f l)^[n] a₀, hσ.evalModPow_iterate_mem n ha₀,
        (hzIter n a₀ ha₀).symm.trans hn⟩,
      fun ⟨a, ha, hay⟩ ↦ ?_⟩
    rcases Finset.mem_image.mp ((hσ.forall_mem a₀ ha₀).2.2 ▸ ha) with ⟨j, _, rfl⟩
    exact ⟨j, (hzIter j a₀ ha₀).trans hay⟩
  have hinj_zPt : Set.InjOn zPt (σ.attach : Set {a // a ∈ σ}) := fun u _ v _ huv ↦
    Subtype.ext (by rw [← hzMod u.1 u.2, ← hzMod v.1 v.2, huv])
  have hO_sub : (OFin : Set ℤ_[p]) ⊆ cycleCylinder l σ := fun y hy ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨u, _, rfl⟩
    rw [mem_cycleCylinder_iff, hzMod u.1 u.2]; exact u.2
  have hO_per : ∀ y ∈ (OFin : Set ℤ_[p]), Function.IsPeriodicPt F k y := fun y hy ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨u, _, rfl⟩
    exact hzFix u
  refine ⟨huniq_all, z₀, by rw [mem_cycleCylinder_iff, hzMod a₀ ha₀]; exact ha₀, ?_⟩
  dsimp only
  rw [hO_eq]
  refine ⟨hO_sub, OFin.finite_toSet, ?_, hO_per, fun y hy ↦ ⟨k, hσ.one_le_length, hO_per y hy⟩,
    ?_, fun a ha ↦ ⟨zPt ⟨a, ha⟩, ⟨Finset.mem_coe.mpr
      (Finset.mem_image_of_mem zPt (Finset.mem_attach σ ⟨a, ha⟩)), hzBall ⟨a, ha⟩⟩,
      fun w ⟨hwO, hwB⟩ ↦ hzUniq ⟨a, ha⟩ w hwB (hO_per w hwO)⟩⟩
  · rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj_zPt, Finset.card_attach, hσ.card_eq]
  · intro x hx
    refine ⟨⟨z₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem zPt (Finset.mem_attach σ ⟨a₀, ha₀⟩))⟩,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hk_pos : 0 < k := hσ.one_le_length
    have hconv_r : ∀ r : ℕ, ∃ Q : ℕ, ∀ q ≥ Q,
        Metric.infDist (F^[q * k + r] x) (OFin : Set ℤ_[p]) < ε := fun r ↦ by
      let xr := F^[r] x
      let ar := PadicInt.toZModPow l xr
      have har : ar ∈ σ := (mapsTo_cycleCylinder hσ).iterate r hx
      have hxrB : xr ∈ padicBall p (ar.val : ℤ_[p]) l := mem_padicBall_toZModPow_val l xr
      rcases Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp (hzTend ⟨ar, har⟩ xr hxrB) ε hε) with ⟨Q, hQ⟩
      refine ⟨Q, fun q hq ↦ ?_⟩
      have hiter_eq : (F^[k])^[q] xr = F^[q * k + r] x := by
        rw [← Function.iterate_mul, mul_comm k q, Function.iterate_add_apply]
      have hzar_mem : zPt ⟨ar, har⟩ ∈ (OFin : Set ℤ_[p]) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem zPt (Finset.mem_attach σ ⟨ar, har⟩))
      have hle := Metric.infDist_le_dist_of_mem hzar_mem (x := F^[q * k + r] x)
      have hlt_dist : dist (F^[q * k + r] x) (zPt ⟨ar, har⟩) < ε := by
        simpa only [hiter_eq] using hQ q hq
      exact hle.trans_lt hlt_dist
    choose Qfn hQfn using hconv_r
    let Qmax : ℕ := (Finset.range k).sup Qfn
    rw [Filter.eventually_atTop]
    refine ⟨Qmax * k, fun n hn ↦ ?_⟩
    let q := n / k
    let r := n % k
    have hr : r ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt n hk_pos)
    have hq1 : Qfn r ≤ Qmax := Finset.le_sup hr
    have hq2 : Qmax ≤ q := by
      simpa only [Nat.mul_div_cancel _ hk_pos] using Nat.div_le_div_right hn (c := k)
    have hdiv : q * k + r = n := by dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
    have hlt := hQfn r q (hq1.trans hq2)
    rw [hdiv] at hlt
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hlt

/-- Specialization of `exists_periodicOrbit_of_growsTailsAtLevel` to a known fixed point $z$ whose
level-$l$ $1$-cycle grows tails: the entire ball $z + p^l \mathbb{Z}_p$ lies in the attracting basin
of $\{z\}$. -/
theorem padicBall_subset_attractingBasin_of_isFixedPt_of_growsTailsAtLevel {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p][X]} {l : ℕ} {z : ℤ_[p]} (hfix : Function.IsFixedPt (fun y ↦ f.eval y) z)
    (hgt : GrowsTailsAtLevel f l 1 {PadicInt.toZModPow l z}) :
    padicBall p z l ⊆ attractingBasin (fun y ↦ f.eval y) {z} := by
  rcases exists_periodicOrbit_of_growsTailsAtLevel hgt with
    ⟨huniq_fix, z₀, _, hO_sub, _, _, hO_per, _, hbas, huniq_ball⟩
  let a := PadicInt.toZModPow l z
  have hz_ball : z ∈ padicBall p (a.val : ℤ_[p]) l := mem_padicBall_toZModPow_val l z
  rcases huniq_ball a (Finset.mem_singleton_self a) with ⟨w, ⟨hwO, hwB⟩, hwUniq⟩
  have hwz : w = z := by
    rcases huniq_fix a (Finset.mem_singleton_self a) with ⟨u, -, huUniq⟩
    have hw_fix : Function.IsFixedPt ((fun y ↦ f.eval y)^[1]) w := hO_per w hwO
    have hz_fix : Function.IsFixedPt ((fun y ↦ f.eval y)^[1]) z := by
      change (fun y ↦ f.eval y)^[1] z = z; simpa using hfix.eq
    exact (huUniq w ⟨hwB, hw_fix⟩).trans (huUniq z ⟨hz_ball, hz_fix⟩).symm
  subst hwz
  have hz₀_ball : z₀ ∈ padicBall p (a.val : ℤ_[p]) l := by
    have hz₀_cyl : z₀ ∈ cycleCylinder l {a} := hO_sub ⟨0, rfl⟩
    rwa [cycleCylinder_singleton] at hz₀_cyl
  have hz₀_eq : z₀ = w := hwUniq z₀ ⟨⟨0, rfl⟩, hz₀_ball⟩
  subst hz₀_eq
  have hO_eq_singleton : (Set.range fun n : ℕ ↦ (fun y ↦ f.eval y)^[n] z₀) = {z₀} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hfix.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩
  rw [hO_eq_singleton, cycleCylinder_singleton] at hbas
  rwa [padicBall_eq_of_mem hz_ball]

/-- **Transitive-lift minimality engine**: if $\sigma$ is a $k$-cycle of $f \in \mathbb{Z}_p[X]$ at
level $l$ and at every level $l + m$ ($m \in \mathbb{N}$) there is a $p^m k$-cycle $\tau$ with the
same cylinder $\mathbb{X}_\tau = \mathbb{X}_\sigma$, then $\mathbb{X}_\sigma$ is a minimal closed
forward-invariant subset for `fun x ↦ f.eval x`. -/
theorem isMinimalSubset_cycleCylinder_of_transitive_lifts {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k : ℕ} {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ)
    (hlifts : ∀ m : ℕ, ∃ τ : Finset (ZMod (p ^ (l + m))),
      IsCycleAtLevel f (l + m) (p ^ m * k) τ ∧ cycleCylinder (l + m) τ = cycleCylinder l σ) :
    Dynamics.IsMinimalSubset (fun x ↦ f.eval x) (cycleCylinder l σ) := by
  rw [Dynamics.isMinimalSubset_iff_forall_closure_orbit_eq f.continuous]
  refine ⟨nonempty_cycleCylinder hσ.nonempty, isClosed_cycleCylinder l σ, mapsTo_cycleCylinder hσ,
    fun x hx ↦ Subset.antisymm (closure_minimal
      (by rintro _ ⟨n, rfl⟩; exact (mapsTo_cycleCylinder hσ).iterate n hx)
      (isClosed_cycleCylinder l σ)) fun y hy ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases PadicInt.exists_pow_neg_lt (p := p) hε with ⟨m, hm⟩
  rcases hlifts m with ⟨τ, hτ, hcyl⟩
  have hxτ : x ∈ cycleCylinder (l + m) τ := hcyl.symm ▸ hx
  have hyτ : y ∈ cycleCylinder (l + m) τ := hcyl.symm ▸ hy
  have hy_im : PadicInt.toZModPow (l + m) y ∈ (Finset.range (p ^ m * k)).image
      (fun j ↦ (evalModPow f (l + m))^[j] (PadicInt.toZModPow (l + m) x)) :=
    (hτ.forall_mem (PadicInt.toZModPow (l + m) x) hxτ).2.2 ▸ hyτ
  rcases Finset.mem_image.mp hy_im with ⟨j, _, hj_eq⟩
  rw [evalModPow_iterate_toZModPow] at hj_eq
  have hdvd : (p : ℤ_[p]) ^ (l + m) ∣ y - (fun z ↦ f.eval z)^[j] x :=
    (PadicInt.toZModPow_eq_iff_dvd_sub (l + m)).mp hj_eq
  have hnorm1 : ‖y - (fun z ↦ f.eval z)^[j] x‖ ≤ (p : ℝ) ^ (-((l + m : ℕ) : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ (l + m)).mpr (Ideal.mem_span_singleton.mpr hdvd)
  have hnorm2 : (p : ℝ) ^ (-((l + m : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)
  refine ⟨(fun z ↦ f.eval z)^[j] x, ⟨j, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  exact (hnorm1.trans hnorm2).trans_lt hm

end DynamicalEngines

end Papers.arxiv_1909_05605
