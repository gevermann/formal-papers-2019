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

public import Papers.arxiv_1909_05605.LiftsOdd
public import Papers.arxiv_1909_05605.LiftsTwo

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Fan--Liao Minimal Decomposition Theorem for $p$-adic Polynomials

This module proves under standard Lean axioms the general minimal decomposition theorem of Fan and
Liao cited as Section 1, Theorem 1.1 of Myunghyun Jung and Donggyun
Kim, *Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$*
(`arXiv:1909.05605`):

1. **Eventual cycle towers**: for every $f \in \mathbb{Z}_p[X]$ and $x \in \mathbb{Z}_p$, the
   reductions of the forward orbit of $x$ modulo $p^l$ ($l \ge 1$) eventually enter a coherent
   tower of residue-ring cycles $\sigma_l \subseteq \mathrm{ZMod}(p^l)$ such that each
   $\sigma_{l+1}$ is a one-step lift of $\sigma_l$.
2. **Exhaustive movement classification and tower stabilization**: combining the dyadic
   ($p = 2$) and odd-prime ($p \ge 3$) cycle-lift classifications from
   `Papers.arxiv_1909_05605.LiftsTwo` and `Papers.arxiv_1909_05605.LiftsOdd`, any cycle tower
   that never hits a minimal growing cylinder stabilizes in cycle length from some level $L_0 \ge 2$
   onward and has cycle lengths uniformly bounded by $p^3$ for all $l \ge 2$.
3. **Uniform period bound and finiteness of periodic points**: every periodic point of
   $f \in \mathbb{Z}_p[X]$ has minimal period at most $p^3$
   (`minimalPeriod_le_cube_of_mem_periodicPts`), and whenever $\deg f \ge 2$ the set of periodic
   points is finite (`finite_periodicPts_of_two_le_natDegree`).
4. **Tower dichotomy and clopen minimal components**: every $x \in \mathbb{Z}_p$ lies in the
   attracting basin of either a periodic orbit or a minimal cycle cylinder
   (`mem_attractingBasin_periodicOrbit_or_cycleCylinder`); consequently every clopen minimal subset
   coincides with a cycle cylinder (`exists_cycleCylinder_eq_of_isClopen_isMinimalSubset`), and
   there are at most countably many clopen minimal subsets (`countable_clopen_isMinimalSubset`).
5. **Main theorem**: assembly of the Fan--Liao minimal decomposition
   (`thm_fanLiao_minimal_decomposition`).

## Main declarations

- `Papers.arxiv_1909_05605.minimalPeriod_le_cube_of_mem_periodicPts`
- `Papers.arxiv_1909_05605.finite_periodicPts_of_two_le_natDegree`
- `Papers.arxiv_1909_05605.mem_attractingBasin_periodicOrbit_or_cycleCylinder`
- `Papers.arxiv_1909_05605.exists_cycleCylinder_eq_of_isClopen_isMinimalSubset`
- `Papers.arxiv_1909_05605.countable_clopen_isMinimalSubset`
- `Papers.arxiv_1909_05605.thm_fanLiao_minimal_decomposition`

## Source correspondence

- Section 1, Theorem 1.1:
  `finite_periodicPts_of_two_le_natDegree`,
  `exists_cycleCylinder_eq_of_isClopen_isMinimalSubset`,
  `countable_clopen_isMinimalSubset`, `thm_fanLiao_minimal_decomposition`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. Metric, Topological, and Eventual-Cycle-Tower Helpers -/

section EventualCycleTower

private lemma norm_sub_le_pow_neg_of_toZModPow_eq {p : ℕ} [Fact p.Prime] {l : ℕ} {x y : ℤ_[p]}
    (h : PadicInt.toZModPow l x = PadicInt.toZModPow l y) :
    ‖x - y‖ ≤ (p : ℝ) ^ (-(l : ℤ)) := by
  rw [norm_sub_rev]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) l).mpr
    (Ideal.mem_span_singleton.mpr ((PadicInt.toZModPow_eq_iff_dvd_sub l).mp h))

private lemma pow_neg_le_pow_neg {p : ℕ} [hp : Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) :
    (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ (-(m : ℤ)) :=
  zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

private lemma eq_of_forall_toZModPow_eq {p : ℕ} [Fact p.Prime] {L₀ : ℕ} {x y : ℤ_[p]}
    (h : ∀ m : ℕ, PadicInt.toZModPow (L₀ + m) x = PadicInt.toZModPow (L₀ + m) y) :
    x = y := by
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rcases PadicInt.exists_pow_neg_lt (p := p) hpos with ⟨m, hm⟩
  have hle : ‖x - y‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    (norm_sub_le_pow_neg_of_toZModPow_eq (h m)).trans (pow_neg_le_pow_neg (Nat.le_add_left m L₀))
  exact (hle.trans_lt hm).false

private lemma exists_toZModPow_ne_of_ne {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hxy : x ≠ y) :
    ∃ l : ℕ, PadicInt.toZModPow l x ≠ PadicInt.toZModPow l y := by
  by_contra hall
  push Not at hall
  exact hxy (eq_of_forall_toZModPow_eq (L₀ := 0) fun m ↦ by rw [Nat.zero_add]; exact hall m)

private lemma isOpen_infinite_of_nonempty' {p : ℕ} [Fact p.Prime] {U : Set ℤ_[p]}
    (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  rcases hne with ⟨c, hc⟩
  rcases Metric.isOpen_iff.mp hU c hc with ⟨ε, hε, hball⟩
  rcases PadicInt.exists_pow_neg_lt p hε with ⟨l, hl⟩
  refine (padicBall_infinite p c l).mono (fun x hx ↦ hball ?_)
  rw [Metric.mem_ball, dist_eq_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow (x - c) l).mpr
    (Ideal.mem_span_singleton.mpr hx)).trans_lt hl

private lemma orbit_finite_of_mem_periodicPts' {X : Type*} {g : X → X} {y : X}
    (hy : y ∈ Function.periodicPts g) : (Set.range fun n : ℕ ↦ g^[n] y).Finite := by
  classical
  rcases hy with ⟨k, hk, hper⟩
  refine ((Finset.range k).image (fun j ↦ g^[j] y)).finite_toSet.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨n % k, Finset.mem_range.mpr (Nat.mod_lt n hk), hper.iterate_mod_apply n⟩

private lemma exists_pos_forall_le_infDist_of_isCompact_disjoint' {p : ℕ} [Fact p.Prime]
    {K A : Set ℤ_[p]} (hK : IsCompact K) (hKne : K.Nonempty) (hAcl : IsClosed A)
    (hAne : A.Nonempty) (hdisj : Disjoint K A) :
    ∃ ε > 0, ∀ z ∈ K, ε ≤ Metric.infDist z A := by
  rcases hK.exists_isMinOn hKne (Metric.continuous_infDist_pt A).continuousOn with ⟨z₀, hz₀K, hmin⟩
  have hz₀A : z₀ ∉ A := Disjoint.notMem_of_mem_left hdisj hz₀K
  exact ⟨Metric.infDist z₀ A, (hAcl.notMem_iff_infDist_pos hAne).mp hz₀A, fun z hz ↦ hmin hz⟩

private lemma exists_eventual_cycle_at_level {p : ℕ} [hp : Fact p.Prime] (f : ℤ_[p][X])
    (x : ℤ_[p]) {l : ℕ} (hl : 1 ≤ l) :
    ∃ (k : ℕ) (σ : Finset (ZMod (p ^ l))),
      IsCycleAtLevel f l k σ ∧ ∃ N : ℕ, (fun y ↦ f.eval y)^[N] x ∈ cycleCylinder l σ := by
  have : NeZero (p ^ l) := ⟨(pow_pos hp.out.pos l).ne'⟩
  let φ : ZMod (p ^ l) → ZMod (p ^ l) := evalModPow f l
  let a : ZMod (p ^ l) := PadicInt.toZModPow l x
  rcases Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ φ^[n] a) with ⟨i, j, hij, heq⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let y : ZMod (p ^ l) := φ^[i] a
  have hper : Function.IsPeriodicPt φ (j - i) y := by
    change φ^[j - i] (φ^[i] a) = φ^[i] a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq.symm]
  let k : ℕ := Function.minimalPeriod φ y
  have hk : 1 ≤ k := hper.minimalPeriod_pos (Nat.sub_pos_of_lt hlt)
  let σ : Finset (ZMod (p ^ l)) := (Finset.range k).image (fun r ↦ φ^[r] y)
  refine ⟨k, σ, isCycleAtLevel_of_minimalPeriod hl hk rfl, i, ?_⟩
  rw [mem_cycleCylinder_iff, ← evalModPow_iterate_toZModPow]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩

private lemma isLiftOfCycle_of_eventual_mem {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {x : ℤ_[p]}
    {l k k' : ℕ} {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hσ : IsCycleAtLevel f l k σ) (hτ : IsCycleAtLevel f (l + 1) k' τ)
    (hreachσ : ∃ N₁ : ℕ, (fun y ↦ f.eval y)^[N₁] x ∈ cycleCylinder l σ)
    (hreachτ : ∃ N₂ : ℕ, (fun y ↦ f.eval y)^[N₂] x ∈ cycleCylinder (l + 1) τ) :
    IsLiftOfCycle f l σ k' τ := by
  let g : ℤ_[p] → ℤ_[p] := fun y ↦ f.eval y
  rcases hreachσ with ⟨N₁, hN₁⟩
  rcases hreachτ with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have hNσ : g^[N] x ∈ cycleCylinder l σ := by
    have h1 : N - N₁ + N₁ = N := Nat.sub_add_cancel (le_max_left N₁ N₂)
    rw [← h1, Function.iterate_add_apply]
    exact (mapsTo_cycleCylinder hσ).iterate (N - N₁) hN₁
  have hNτ : g^[N] x ∈ cycleCylinder (l + 1) τ := by
    have h2 : N - N₂ + N₂ = N := Nat.sub_add_cancel (le_max_right N₁ N₂)
    rw [← h2, Function.iterate_add_apply]
    exact (mapsTo_cycleCylinder hτ).iterate (N - N₂) hN₂
  refine ⟨fun w hw ↦ ?_, hτ⟩
  let y := PadicInt.toZModPow (l + 1) (g^[N] x)
  have hyτ : y ∈ τ := hNτ
  have hπy : ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) y ∈ σ := by
    simpa [y, ZMod.castHom_apply, PadicInt.cast_toZModPow l (l + 1) (Nat.le_succ l)] using hNσ
  rcases Finset.mem_image.mp ((hτ.forall_mem y hyτ).2.2 ▸ hw) with ⟨j, _, rfl⟩
  rw [mem_cycleLiftSet_iff, castHom_evalModPow_iterate f (Nat.le_succ l) j y]
  exact hσ.evalModPow_iterate_mem j hπy

private lemma exists_eventual_cycle_tower {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) (x : ℤ_[p]) :
    ∃ (k : ℕ → ℕ) (σ : ∀ l : ℕ, Finset (ZMod (p ^ l))),
      (∀ l : ℕ, 1 ≤ l → IsCycleAtLevel f l (k l) (σ l)) ∧
      (∀ l : ℕ, 1 ≤ l → ∃ N : ℕ, (fun y ↦ f.eval y)^[N] x ∈ cycleCylinder l (σ l)) ∧
      (∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1))) := by
  have hex : ∀ l : ℕ, ∃ pσ : Σ _ : ℕ, Finset (ZMod (p ^ l)),
      1 ≤ l → IsCycleAtLevel f l pσ.1 pσ.2 ∧
        ∃ N : ℕ, (fun y ↦ f.eval y)^[N] x ∈ cycleCylinder l pσ.2 := fun l ↦ by
    by_cases hl : 1 ≤ l
    · rcases exists_eventual_cycle_at_level f x hl with ⟨k, σ, hcyc, hreach⟩
      exact ⟨⟨k, σ⟩, fun _ ↦ ⟨hcyc, hreach⟩⟩
    · exact ⟨⟨0, ∅⟩, fun h ↦ False.elim (hl h)⟩
  choose pσ hpσ using hex
  refine ⟨fun l ↦ (pσ l).1, fun l ↦ (pσ l).2,
    fun l hl ↦ (hpσ l hl).1,
    fun l hl ↦ (hpσ l hl).2,
    fun l hl ↦ isLiftOfCycle_of_eventual_mem (hpσ l hl).1 (hpσ (l + 1) (by omega)).1
      (hpσ l hl).2 (hpσ (l + 1) (by omega)).2⟩

private lemma exists_periodic_cycle_tower {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) {x : ℤ_[p]}
    (hx : x ∈ Function.periodicPts (fun y ↦ f.eval y)) :
    ∃ (k : ℕ → ℕ) (σ : ∀ l : ℕ, Finset (ZMod (p ^ l))),
      (∀ l : ℕ, 1 ≤ l → IsCycleAtLevel f l (k l) (σ l)) ∧
      (∀ l : ℕ, 1 ≤ l → x ∈ cycleCylinder l (σ l)) ∧
      (∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1))) ∧
      ∃ L : ℕ, 2 ≤ L ∧ k L = Function.minimalPeriod (fun y ↦ f.eval y) x := by
  let g : ℤ_[p] → ℤ_[p] := fun y ↦ f.eval y
  rcases hx with ⟨m, hm, hper_m⟩
  let k₀ : ℕ := Function.minimalPeriod g x
  have hk₀_pos : 1 ≤ k₀ := hper_m.minimalPeriod_pos hm
  have hper_k₀ : Function.IsPeriodicPt g k₀ x := Function.iterate_minimalPeriod
  let k : ℕ → ℕ := fun l ↦ Function.minimalPeriod (evalModPow f l) (PadicInt.toZModPow l x)
  let σ : ∀ l : ℕ, Finset (ZMod (p ^ l)) := fun l ↦
    (Finset.range (k l)).image (fun r ↦ (evalModPow f l)^[r] (PadicInt.toZModPow l x))
  have hper_l : ∀ l : ℕ, Function.IsPeriodicPt (evalModPow f l) k₀ (PadicInt.toZModPow l x) :=
    fun l ↦ by
      change (evalModPow f l)^[k₀] (PadicInt.toZModPow l x) = PadicInt.toZModPow l x
      rw [evalModPow_iterate_toZModPow, hper_k₀.eq]
  have hk_pos : ∀ l : ℕ, 1 ≤ k l := fun l ↦ (hper_l l).minimalPeriod_pos hk₀_pos
  have hcyc : ∀ l : ℕ, 1 ≤ l → IsCycleAtLevel f l (k l) (σ l) := fun l hl ↦
    isCycleAtLevel_of_minimalPeriod hl (hk_pos l) rfl
  have hx_mem : ∀ l : ℕ, 1 ≤ l → x ∈ cycleCylinder l (σ l) := fun l _ ↦ by
    rw [mem_cycleCylinder_iff]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hk_pos l), rfl⟩
  have hlift : ∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1)) := fun l hl ↦
    isLiftOfCycle_of_eventual_mem (hcyc l hl) (hcyc (l + 1) (by omega))
      ⟨0, hx_mem l hl⟩ ⟨0, hx_mem (l + 1) (by omega)⟩
  have hsep : ∀ j : ℕ, ∃ lj : ℕ, 1 ≤ j → j < k₀ →
      PadicInt.toZModPow lj (g^[j] x) ≠ PadicInt.toZModPow lj x := fun j ↦ by
    by_cases hj : 1 ≤ j ∧ j < k₀
    · have hne : g^[j] x ≠ x := fun heq ↦ by
        have h0 := Function.iterate_injOn_Iio_minimalPeriod
          (f := g) (x := x) (Set.mem_Iio.mpr hj.2) (Set.mem_Iio.mpr hk₀_pos)
          (by simpa using heq)
        omega
      rcases exists_toZModPow_ne_of_ne hne with ⟨lj, hlj⟩
      exact ⟨lj, fun _ _ ↦ hlj⟩
    · exact ⟨0, fun h1 h2 ↦ False.elim (hj ⟨h1, h2⟩)⟩
  choose lj hlj using hsep
  let L : ℕ := max 2 ((Finset.range k₀).sup lj)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hkL : k L = k₀ := by
    have hdvd : k L ∣ k₀ := (hper_l L).minimalPeriod_dvd
    have hle : k L ≤ k₀ := Nat.le_of_dvd hk₀_pos hdvd
    by_contra hne
    have hlt : k L < k₀ := lt_of_le_of_ne hle hne
    have hlj_le : lj (k L) ≤ L :=
      (Finset.le_sup (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
    have hmod_L : PadicInt.toZModPow L (g^[k L] x) = PadicInt.toZModPow L x := by
      rw [← evalModPow_iterate_toZModPow]
      exact Function.iterate_minimalPeriod
    have hmod_lj : PadicInt.toZModPow (lj (k L)) (g^[k L] x) =
        PadicInt.toZModPow (lj (k L)) x := by
      rw [← PadicInt.cast_toZModPow (lj (k L)) L hlj_le,
        ← PadicInt.cast_toZModPow (lj (k L)) L hlj_le, hmod_L]
    exact hlj (k L) (hk_pos L) hlt hmod_lj
  exact ⟨k, σ, hcyc, hx_mem, hlift, L, hL2, hkL⟩

end EventualCycleTower

/-! ### 2. Exhaustive Movement Classification and Tower Stabilization -/

section TowerStabilization

private lemma mem_cycleCylinder_of_isLiftOfCycle {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {l k' : ℕ} {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hτ : IsLiftOfCycle f l σ k' τ) {x : ℤ_[p]} (hx : x ∈ cycleCylinder (l + 1) τ) :
    x ∈ cycleCylinder l σ := by
  rw [← cycleCylinder_cycleLiftSet l σ, mem_cycleCylinder_iff]
  exact hτ.1 hx

private lemma growsTails_lift_const {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k k' : ℕ}
    {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hgt : GrowsTailsAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k' τ) :
    k' = k ∧ GrowsTailsAtLevel f (l + 1) k' τ := by
  rcases lifts_of_growsTailsAtLevel hgt with ⟨-, _, -, hchar, -⟩
  have hk' : k' = k := ((hchar k' τ).mp hτ).1
  refine ⟨hk', hτ.2, fun x hx ↦ ?_⟩
  rw [hk']
  exact hgt.2 x (mem_cycleCylinder_of_isLiftOfCycle hτ hx)

private lemma tower_growsTails_const {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {k : ℕ → ℕ} {σ : ∀ l : ℕ, Finset (ZMod (p ^ l))}
    (hlift : ∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1)))
    {L : ℕ} (hL : 1 ≤ L) (hgt : GrowsTailsAtLevel f L (k L) (σ L)) :
    ∀ l : ℕ, L ≤ l → GrowsTailsAtLevel f l (k l) (σ l) ∧ k l = k L := by
  intro l hLl
  induction hLl with
  | refl => exact ⟨hgt, rfl⟩
  | @step l hLl ih =>
    rcases growsTails_lift_const ih.1 (hlift l (hL.trans hLl)) with ⟨hk_step, hgt_step⟩
    exact ⟨hgt_step, hk_step.trans ih.2⟩

private lemma zmod_four_cases (u : ZMod (2 ^ 2)) :
    (ZMod.cast u : ZMod 2) = 0 ∨ u = 1 ∨ u = 3 := by
  revert u; decide

private lemma zmod_two_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide

private lemma movement_dichotomy_two {f : ℤ_[2][X]} {l k : ℕ} {σ : Finset (ZMod (2 ^ l))}
    (hl : 2 ≤ l) (hσ : IsCycleAtLevel f l k σ) :
    GrowsTailsAtLevelTwo f l k σ ∨ StronglyGrowsAtLevel f l k σ ∨
      StronglySplitsAtLevel f l k σ ∨ WeaklyGrowsAtLevel f l k σ ∨
      WeaklySplitsAtLevel f l k σ := by
  rcases nonempty_cycleCylinder hσ.nonempty with ⟨x, hx⟩
  rcases zmod_four_cases (PadicInt.toZModPow 2 (cycleMultiplier f k x)) with h0 | h1 | h3
  · left
    rw [growsTailsAtLevelTwo_iff_exists]
    refine ⟨hσ, x, hx, ?_⟩
    rw [← PadicInt.cast_toZModPow_eq_toZMod (by decide : (2 : ℕ) ≠ 0), h0]
  · rcases zmod_two_cases (PadicInt.toZMod (cycleShift f l k x)) with hb0 | hb1
    · exact Or.inr (Or.inr (Or.inl
        ((stronglySplitsAtLevel_iff_exists hl).mpr ⟨hσ, x, hx, h1, hb0⟩)))
    · exact Or.inr (Or.inl ((stronglyGrowsAtLevel_iff_exists hl).mpr ⟨hσ, x, hx, h1, hb1⟩))
  · rcases zmod_two_cases (PadicInt.toZMod (cycleShift f l k x)) with hb0 | hb1
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ((weaklySplitsAtLevel_iff_exists hl).mpr ⟨hσ, x, hx, h3, hb0⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ((weaklyGrowsAtLevel_iff_exists hl).mpr ⟨hσ, x, hx, h3, hb1⟩))))

private lemma stronglySplits_lift_two {f : ℤ_[2][X]} {l k k' : ℕ}
    {σ : Finset (ZMod (2 ^ l))} {τ : Finset (ZMod (2 ^ (l + 1)))}
    (hl : 2 ≤ l) (hss : StronglySplitsAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k' τ) :
    k' = k ∧ (StronglyGrowsAtLevel f (l + 1) k' τ ∨ StronglySplitsAtLevel f (l + 1) k' τ) := by
  rcases exists_splitting_lifts_of_toZMod_cycleShift_eq_zero hss.1
    (fun x hx ↦ (hss.2 x hx).2) with ⟨-, _, _, -, -, -, hiff⟩
  have hk' : k' = k := ((hiff k' τ).mp hτ).1
  refine ⟨hk', ?_⟩
  rcases nonempty_cycleCylinder hτ.2.nonempty with ⟨x, hx⟩
  have hxσ : x ∈ cycleCylinder l σ := mem_cycleCylinder_of_isLiftOfCycle hτ hx
  have ha1 : PadicInt.toZModPow 2 (cycleMultiplier f k' x) = 1 := by
    rw [hk']; exact (hss.2 x hxσ).1
  rcases zmod_two_cases (PadicInt.toZMod (cycleShift f (l + 1) k' x)) with hb0 | hb1
  · exact Or.inr ((stronglySplitsAtLevel_iff_exists (by omega)).mpr ⟨hτ.2, x, hx, ha1, hb0⟩)
  · exact Or.inl ((stronglyGrowsAtLevel_iff_exists (by omega)).mpr ⟨hτ.2, x, hx, ha1, hb1⟩)

private lemma tower_stronglySplits_const_two {f : ℤ_[2][X]}
    {k : ℕ → ℕ} {σ : ∀ l : ℕ, Finset (ZMod (2 ^ l))}
    (hlift : ∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1)))
    (hnoSG : ∀ l : ℕ, 2 ≤ l → ¬ StronglyGrowsAtLevel f l (k l) (σ l))
    {L : ℕ} (hL : 2 ≤ L) (hss : StronglySplitsAtLevel f L (k L) (σ L)) :
    ∀ l : ℕ, L ≤ l → StronglySplitsAtLevel f l (k l) (σ l) ∧ k l = k L := by
  intro l hLl
  refine Nat.le_induction ⟨hss, rfl⟩ (fun l hLl ih ↦ ?_) l hLl
  rcases stronglySplits_lift_two (hL.trans hLl) ih.1 (hlift l (by omega)) with
    ⟨hk_step, hsg | hss_step⟩
  · exact False.elim (hnoSG (l + 1) (by omega) hsg)
  · exact ⟨hss_step, hk_step.trans ih.2⟩

private lemma tower_stabilizes_two {f : ℤ_[2][X]}
    {k : ℕ → ℕ} {σ : ∀ l : ℕ, Finset (ZMod (2 ^ l))}
    (hcyc : ∀ l : ℕ, 1 ≤ l → IsCycleAtLevel f l (k l) (σ l))
    (hlift : ∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1)))
    (hnoMin : ∀ l : ℕ, 2 ≤ l →
      ¬ Dynamics.IsMinimalSubset (fun y ↦ f.eval y) (cycleCylinder l (σ l))) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ (∀ l : ℕ, L₀ ≤ l → k l = k L₀) ∧ (∀ l : ℕ, 2 ≤ l → k l ≤ 2 ^ 3) := by
  classical
  have hnoSG : ∀ l : ℕ, 2 ≤ l → ¬ StronglyGrowsAtLevel f l (k l) (σ l) := fun l hl hsg ↦
    hnoMin l hl (isMinimalSubset_of_stronglyGrowsAtLevel hl hsg)
  have hk2_le : k 2 ≤ 4 := by
    have hcard := (hcyc 2 (by omega)).card_eq
    have hle : (σ 2).card ≤ Fintype.card (ZMod (2 ^ 2)) := Finset.card_le_univ (σ 2)
    simpa [hcard] using hle
  rcases movement_dichotomy_two (by omega : 2 ≤ 2) (hcyc 2 (by omega)) with
    hgt | hsg | hss | hwg | hws
  · have hconst := tower_growsTails_const hlift (by omega : 1 ≤ 2)
      ((growsTailsAtLevelTwo_iff_growsTailsAtLevel f 2 (k 2) (σ 2)).mp hgt)
    exact ⟨2, le_rfl, fun l hl ↦ (hconst l hl).2, fun l hl ↦ by rw [(hconst l hl).2]; omega⟩
  · exact False.elim (hnoSG 2 le_rfl hsg)
  · have hconst := tower_stronglySplits_const_two hlift hnoSG le_rfl hss
    exact ⟨2, le_rfl, fun l hl ↦ (hconst l hl).2, fun l hl ↦ by rw [(hconst l hl).2]; omega⟩
  · rcases stronglySplitsAtLevel_of_weaklyGrowsAtLevel le_rfl hwg with ⟨-, hss3, huniq⟩
    rcases huniq (k 3) (σ 3) (hlift 2 (by omega)) with ⟨hσ3, hk3⟩
    have hss3' : StronglySplitsAtLevel f 3 (k 3) (σ 3) := by rw [hk3, hσ3]; exact hss3
    have hconst := tower_stronglySplits_const_two hlift hnoSG (by omega : 2 ≤ 3) hss3'
    refine ⟨3, by omega, fun l hl ↦ (hconst l hl).2, fun l hl ↦ ?_⟩
    rcases eq_or_lt_of_le hl with rfl | hlt
    · omega
    · rw [(hconst l hlt).2, hk3]; omega
  · by_cases hall : ∀ m : ℕ, WeaklySplitsAtLevel f (2 + m) (k (2 + m)) (σ (2 + m))
    · have hconst : ∀ m : ℕ, k (2 + m) = k 2 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rcases exists_lifts_of_weaklySplitsAtLevel (by omega : 2 ≤ 2 + m) (hall m) with
            ⟨_, _, -, -, -, hiff, -⟩
          exact (((hiff (k (2 + m + 1)) (σ (2 + m + 1))).mp (hlift (2 + m) (by omega))).1).trans ih
      refine ⟨2, le_rfl, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · rcases Nat.exists_eq_add_of_le hl with ⟨m, rfl⟩; exact hconst m
      · rcases Nat.exists_eq_add_of_le hl with ⟨m, rfl⟩; rw [hconst m]; omega
    · push Not at hall
      let m₀ : ℕ := Nat.find hall
      have hm₀_not : ¬ WeaklySplitsAtLevel f (2 + m₀) (k (2 + m₀)) (σ (2 + m₀)) :=
        Nat.find_spec hall
      have hm₀_lt : ∀ m < m₀, WeaklySplitsAtLevel f (2 + m) (k (2 + m)) (σ (2 + m)) :=
        fun m hm ↦ by by_contra hnot; exact (Nat.find_min hall hm) hnot
      have hm₀_pos : 1 ≤ m₀ := by
        by_contra h0
        have hm0 : m₀ = 0 := by omega
        rw [hm0] at hm₀_not
        exact hm₀_not hws
      have hconst_lt : ∀ m ≤ m₀, k (2 + m) = k 2 := fun m hm ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rcases exists_lifts_of_weaklySplitsAtLevel (by omega : 2 ≤ 2 + m)
            (hm₀_lt m (by omega)) with ⟨_, _, -, -, -, hiff, -⟩
          exact (((hiff (k (2 + m + 1)) (σ (2 + m + 1))).mp
            (hlift (2 + m) (by omega))).1).trans (ih (by omega))
      have hwg_m₀ : WeaklyGrowsAtLevel f (2 + m₀) (k (2 + m₀)) (σ (2 + m₀)) := by
        have hws_prev := hm₀_lt (m₀ - 1) (by omega)
        have hsucc : 2 + (m₀ - 1) + 1 = 2 + m₀ := by omega
        rcases exists_lifts_of_weaklySplitsAtLevel (by omega : 2 ≤ 2 + (m₀ - 1)) hws_prev with
          ⟨_, _, -, -, -, hiff, ⟨-, hws₁⟩, ⟨-, hwg₂⟩, -⟩
        have hlift_prev : IsLiftOfCycle f (2 + (m₀ - 1)) (σ (2 + (m₀ - 1)))
            (k (2 + (m₀ - 1) + 1)) (σ (2 + (m₀ - 1) + 1)) := hlift (2 + (m₀ - 1)) (by omega)
        rcases (hiff _ _).mp hlift_prev with ⟨hk_eq, hτ_eq | hτ_eq⟩
        · exfalso
          have hws_next : WeaklySplitsAtLevel f (2 + (m₀ - 1) + 1)
              (k (2 + (m₀ - 1) + 1)) (σ (2 + (m₀ - 1) + 1)) := by
            rw [hk_eq, hτ_eq]; exact hws₁
          rw [hsucc] at hws_next
          exact hm₀_not hws_next
        · have hwg_next : WeaklyGrowsAtLevel f (2 + (m₀ - 1) + 1)
              (k (2 + (m₀ - 1) + 1)) (σ (2 + (m₀ - 1) + 1)) := by
            rw [hk_eq, hτ_eq]; exact hwg₂
          rwa [hsucc] at hwg_next
      rcases stronglySplitsAtLevel_of_weaklyGrowsAtLevel (by omega : 2 ≤ 2 + m₀) hwg_m₀ with
        ⟨-, hss_next, huniq⟩
      rcases huniq (k (2 + m₀ + 1)) (σ (2 + m₀ + 1)) (hlift (2 + m₀) (by omega)) with
        ⟨hσ_next, hk_next⟩
      have hss_next' : StronglySplitsAtLevel f (2 + m₀ + 1) (k (2 + m₀ + 1)) (σ (2 + m₀ + 1)) := by
        rw [hk_next, hσ_next]; exact hss_next
      have hconst_ge := tower_stronglySplits_const_two hlift hnoSG (by omega : 2 ≤ 2 + m₀ + 1)
        hss_next'
      refine ⟨2 + m₀ + 1, by omega, fun l hl ↦ (hconst_ge l hl).2, fun l hl ↦ ?_⟩
      by_cases hle : l ≤ 2 + m₀
      · have hkl := hconst_lt (l - 2) (by omega)
        rw [show 2 + (l - 2) = l by omega] at hkl
        rw [hkl]; omega
      · rw [(hconst_ge l (by omega)).2, hk_next, hconst_lt m₀ le_rfl]; omega

private lemma movement_dichotomy_odd {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k : ℕ}
    {σ : Finset (ZMod (p ^ l))} (hσ : IsCycleAtLevel f l k σ) :
    GrowsTailsAtLevel f l k σ ∨ GrowsAtLevel f l k σ ∨
      SplitsAtLevel f l k σ ∨ PartiallySplitsAtLevel f l k σ := by
  rcases nonempty_cycleCylinder hσ.nonempty with ⟨x, hx⟩
  by_cases ha0 : PadicInt.toZMod (cycleMultiplier f k x) = 0
  · exact Or.inl (growsTailsAtLevel_iff_exists.mpr ⟨hσ, x, hx, ha0⟩)
  · by_cases ha1 : PadicInt.toZMod (cycleMultiplier f k x) = 1
    · by_cases hb0 : PadicInt.toZMod (cycleShift f l k x) = 0
      · exact Or.inr (Or.inr (Or.inl (splitsAtLevel_iff_exists.mpr ⟨hσ, x, hx, ha1, hb0⟩)))
      · exact Or.inr (Or.inl (growsAtLevel_iff_exists.mpr ⟨hσ, x, hx, ha1, hb0⟩))
    · exact Or.inr (Or.inr (Or.inr (partiallySplitsAtLevel_iff_exists.mpr ⟨hσ, x, hx, ha0, ha1⟩)))

private lemma splits_lift_odd {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k k' : ℕ}
    {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hs : SplitsAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k' τ) :
    k' = k ∧ (GrowsAtLevel f (l + 1) k' τ ∨ SplitsAtLevel f (l + 1) k' τ) := by
  rcases lifts_of_splitsAtLevel hs with ⟨-, _, -, -, -, hiff, -⟩
  have hk' : k' = k := ((hiff k' τ).mp hτ).1
  refine ⟨hk', ?_⟩
  rcases nonempty_cycleCylinder hτ.2.nonempty with ⟨x, hx⟩
  have hxσ : x ∈ cycleCylinder l σ := mem_cycleCylinder_of_isLiftOfCycle hτ hx
  have ha1 : PadicInt.toZMod (cycleMultiplier f k' x) = 1 := by
    rw [hk']; exact (hs.2 x hxσ).1
  by_cases hb0 : PadicInt.toZMod (cycleShift f (l + 1) k' x) = 0
  · exact Or.inr (splitsAtLevel_iff_exists.mpr ⟨hτ.2, x, hx, ha1, hb0⟩)
  · exact Or.inl (growsAtLevel_iff_exists.mpr ⟨hτ.2, x, hx, ha1, hb0⟩)

private lemma partiallySplits_lift_odd {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]} {l k k' : ℕ}
    {σ : Finset (ZMod (p ^ l))} {τ : Finset (ZMod (p ^ (l + 1)))}
    (hps : PartiallySplitsAtLevel f l k σ) (hτ : IsLiftOfCycle f l σ k' τ) :
    (k' = k ∧ PartiallySplitsAtLevel f (l + 1) k' τ) ∨
      (∃ d : ℕ, d ∣ p - 1 ∧ k' = k * d ∧
        (GrowsAtLevel f (l + 1) k' τ ∨ SplitsAtLevel f (l + 1) k' τ)) := by
  rcases lifts_of_partiallySplitsAtLevel hps with
    ⟨-, hd_dvd, _, _, -, -, -, -, -, -, hiff⟩
  rcases nonempty_cycleCylinder hτ.2.nonempty with ⟨x, hx⟩
  have hxσ : x ∈ cycleCylinder l σ := mem_cycleCylinder_of_isLiftOfCycle hτ hx
  rcases (hiff k' τ).mp hτ with ⟨hk', -⟩ | ⟨hk', -⟩
  · left
    refine ⟨hk', partiallySplitsAtLevel_iff_exists.mpr ⟨hτ.2, x, hx, ?_, ?_⟩⟩
    · rw [hk']; exact (hps.2 x hxσ).1
    · rw [hk']; exact (hps.2 x hxσ).2
  · right
    let α := cycleMultiplierMod hps.1
    let d := orderOf α
    refine ⟨d, hd_dvd, hk', ?_⟩
    have ha1 : PadicInt.toZMod (cycleMultiplier f k' x) = 1 := by
      rw [hk', mul_comm, cycleMultiplier_mul, map_prod]
      have hcongr : ∏ j ∈ Finset.range d,
            PadicInt.toZMod (cycleMultiplier f k ((fun y ↦ f.eval y)^[j * k] x)) =
          ∏ _ ∈ Finset.range d, α :=
        Finset.prod_congr rfl fun j _ ↦
          (cycleMultiplierMod_eq_toZMod hps.1
            ((mapsTo_cycleCylinder hps.1).iterate (j * k) hxσ)).symm
      rw [hcongr, Finset.prod_const, Finset.card_range]
      exact pow_orderOf_eq_one α
    by_cases hb0 : PadicInt.toZMod (cycleShift f (l + 1) k' x) = 0
    · exact Or.inr (splitsAtLevel_iff_exists.mpr ⟨hτ.2, x, hx, ha1, hb0⟩)
    · exact Or.inl (growsAtLevel_iff_exists.mpr ⟨hτ.2, x, hx, ha1, hb0⟩)

private lemma tower_splits_const_odd {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {k : ℕ → ℕ} {σ : ∀ l : ℕ, Finset (ZMod (p ^ l))}
    (hlift : ∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1)))
    (hnoG : ∀ l : ℕ, 2 ≤ l → ¬ GrowsAtLevel f l (k l) (σ l))
    {L : ℕ} (hL : 2 ≤ L) (hs : SplitsAtLevel f L (k L) (σ L)) :
    ∀ l : ℕ, L ≤ l → SplitsAtLevel f l (k l) (σ l) ∧ k l = k L := by
  intro l hLl
  refine Nat.le_induction ⟨hs, rfl⟩ (fun l hLl ih ↦ ?_) l hLl
  rcases splits_lift_odd ih.1 (hlift l (by omega)) with ⟨hk_step, hg | hs_step⟩
  · exact False.elim (hnoG (l + 1) (by omega) hg)
  · exact ⟨hs_step, hk_step.trans ih.2⟩

private lemma tower_stabilizes_odd {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {f : ℤ_[p][X]}
    {k : ℕ → ℕ} {σ : ∀ l : ℕ, Finset (ZMod (p ^ l))}
    (hcyc : ∀ l : ℕ, 1 ≤ l → IsCycleAtLevel f l (k l) (σ l))
    (hlift : ∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1)))
    (hnoMin : ∀ l : ℕ, 2 ≤ l →
      ¬ Dynamics.IsMinimalSubset (fun y ↦ f.eval y) (cycleCylinder l (σ l))) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ (∀ l : ℕ, L₀ ≤ l → k l = k L₀) ∧ (∀ l : ℕ, 2 ≤ l → k l ≤ p ^ 3) := by
  classical
  have hnoG : ∀ l : ℕ, 2 ≤ l → ¬ GrowsAtLevel f l (k l) (σ l) := fun l hl hg ↦
    hnoMin l hl (isMinimalSubset_of_growsAtLevel hp3 hl hg)
  have hk2_le : k 2 ≤ p ^ 2 := by
    have : NeZero (p ^ 2) := ⟨(pow_pos hp.out.pos 2).ne'⟩
    have hcard := (hcyc 2 (by omega)).card_eq
    have hle : (σ 2).card ≤ Fintype.card (ZMod (p ^ 2)) := Finset.card_le_univ (σ 2)
    simpa [hcard] using hle
  have hk2_le_cube : k 2 ≤ p ^ 3 :=
    hk2_le.trans (Nat.pow_le_pow_right hp.out.pos (by omega : 2 ≤ 3))
  rcases movement_dichotomy_odd (hcyc 2 (by omega)) with hgt | hg | hs | hps
  · have hconst := tower_growsTails_const hlift (by omega : 1 ≤ 2) hgt
    exact ⟨2, le_rfl, fun l hl ↦ (hconst l hl).2,
      fun l hl ↦ by rw [(hconst l hl).2]; exact hk2_le_cube⟩
  · exact False.elim (hnoG 2 le_rfl hg)
  · have hconst := tower_splits_const_odd hlift hnoG le_rfl hs
    exact ⟨2, le_rfl, fun l hl ↦ (hconst l hl).2,
      fun l hl ↦ by rw [(hconst l hl).2]; exact hk2_le_cube⟩
  · by_cases hall : ∀ m : ℕ, PartiallySplitsAtLevel f (2 + m) (k (2 + m)) (σ (2 + m))
    · have hconst : ∀ m : ℕ, k (2 + m) = k 2 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rcases partiallySplits_lift_odd (hall m) (hlift (2 + m) (by omega)) with
            ⟨hk_eq, -⟩ | ⟨-, -, -, hg_next | hs_next⟩
          · exact hk_eq.trans ih
          · exact False.elim (hnoG (2 + m + 1) (by omega) hg_next)
          · exfalso
            rcases nonempty_cycleCylinder hs_next.1.nonempty with ⟨x, hx⟩
            exact (hall (m + 1) |>.2 x hx).2 (hs_next.2 x hx).1
      refine ⟨2, le_rfl, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · rcases Nat.exists_eq_add_of_le hl with ⟨m, rfl⟩; exact hconst m
      · rcases Nat.exists_eq_add_of_le hl with ⟨m, rfl⟩; rw [hconst m]; exact hk2_le_cube
    · push Not at hall
      let m₀ : ℕ := Nat.find hall
      have hm₀_not : ¬ PartiallySplitsAtLevel f (2 + m₀) (k (2 + m₀)) (σ (2 + m₀)) :=
        Nat.find_spec hall
      have hm₀_lt : ∀ m < m₀, PartiallySplitsAtLevel f (2 + m) (k (2 + m)) (σ (2 + m)) :=
        fun m hm ↦ by by_contra hnot; exact (Nat.find_min hall hm) hnot
      have hm₀_pos : 1 ≤ m₀ := by
        by_contra h0
        have hm0 : m₀ = 0 := by omega
        rw [hm0] at hm₀_not
        exact hm₀_not hps
      have hconst_lt : ∀ m < m₀, k (2 + m) = k 2 := fun m hm ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rcases partiallySplits_lift_odd (hm₀_lt m (by omega)) (hlift (2 + m) (by omega)) with
            ⟨hk_eq, -⟩ | ⟨-, -, -, hg_next | hs_next⟩
          · exact hk_eq.trans (ih (by omega))
          · exact False.elim (hnoG (2 + m + 1) (by omega) hg_next)
          · exfalso
            rcases nonempty_cycleCylinder hs_next.1.nonempty with ⟨x, hx⟩
            exact (hm₀_lt (m + 1) hm |>.2 x hx).2 (hs_next.2 x hx).1
      have hsucc : 2 + (m₀ - 1) + 1 = 2 + m₀ := by omega
      have hps_prev := hm₀_lt (m₀ - 1) (by omega)
      have hlift_prev : IsLiftOfCycle f (2 + (m₀ - 1)) (σ (2 + (m₀ - 1)))
          (k (2 + (m₀ - 1) + 1)) (σ (2 + (m₀ - 1) + 1)) := hlift (2 + (m₀ - 1)) (by omega)
      rcases partiallySplits_lift_odd hps_prev hlift_prev with
        ⟨-, hps_next⟩ | ⟨d, hd_dvd, hk_next, hg_next | hs_next⟩
      · rw [hsucc] at hps_next
        exact False.elim (hm₀_not hps_next)
      · rw [hsucc] at hg_next
        exact False.elim (hnoG (2 + m₀) (by omega) hg_next)
      · rw [hsucc] at hs_next hk_next
        have hconst_ge := tower_splits_const_odd hlift hnoG (by omega : 2 ≤ 2 + m₀) hs_next
        have hd_le : d ≤ p := (Nat.le_of_dvd (by omega) hd_dvd).trans (Nat.sub_le p 1)
        have hkm₀_le : k (2 + m₀) ≤ p ^ 3 := by
          rw [hk_next, hconst_lt (m₀ - 1) (by omega), show p ^ 3 = p ^ 2 * p by ring]
          exact Nat.mul_le_mul hk2_le hd_le
        refine ⟨2 + m₀, by omega, fun l hl ↦ (hconst_ge l hl).2, fun l hl ↦ ?_⟩
        by_cases hlt : l < 2 + m₀
        · have hkl := hconst_lt (l - 2) (by omega)
          rw [show 2 + (l - 2) = l by omega] at hkl
          rw [hkl]; exact hk2_le_cube
        · rw [(hconst_ge l (by omega)).2]; exact hkm₀_le

private lemma tower_stabilizes {p : ℕ} [hp : Fact p.Prime] {f : ℤ_[p][X]}
    {k : ℕ → ℕ} {σ : ∀ l : ℕ, Finset (ZMod (p ^ l))}
    (hcyc : ∀ l : ℕ, 1 ≤ l → IsCycleAtLevel f l (k l) (σ l))
    (hlift : ∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1)))
    (hnoMin : ∀ l : ℕ, 2 ≤ l →
      ¬ Dynamics.IsMinimalSubset (fun y ↦ f.eval y) (cycleCylinder l (σ l))) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ (∀ l : ℕ, L₀ ≤ l → k l = k L₀) ∧ (∀ l : ℕ, 2 ≤ l → k l ≤ p ^ 3) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact tower_stabilizes_two hcyc hlift hnoMin
  · exact tower_stabilizes_odd (by have := hp.out.two_le; omega) hcyc hlift hnoMin

end TowerStabilization

/-! ### 3. Uniform Period Bound and Finiteness of Periodic Points -/

section FinitePeriodicPts

private lemma not_isMinimalSubset_of_mem_periodicPts {p : ℕ} [Fact p.Prime] {g : ℤ_[p] → ℤ_[p]}
    {K : Set ℤ_[p]} (hKopen : IsOpen K) {x : ℤ_[p]} (hxK : x ∈ K)
    (hxPer : x ∈ Function.periodicPts g) : ¬ Dynamics.IsMinimalSubset g K := by
  intro hmin
  let O : Set ℤ_[p] := Set.range fun n : ℕ ↦ g^[n] x
  have hO_fin : O.Finite := orbit_finite_of_mem_periodicPts' hxPer
  have hOK : O = K := hmin.eq_of_subset
    (by rintro _ ⟨n, rfl⟩; exact hmin.mapsTo.iterate n hxK)
    ⟨x, 0, rfl⟩ hO_fin.isClosed
    (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' g n x⟩)
  exact isOpen_infinite_of_nonempty' hKopen hmin.nonempty (hOK ▸ hO_fin)

/-- Every periodic point of any polynomial $f \in \mathbb{Z}_p[X]$ has minimal period at most
$p^3$. -/
theorem minimalPeriod_le_cube_of_mem_periodicPts {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    {x : ℤ_[p]} (hx : x ∈ Function.periodicPts (fun y ↦ f.eval y)) :
    Function.minimalPeriod (fun y ↦ f.eval y) x ≤ p ^ 3 := by
  rcases exists_periodic_cycle_tower f hx with ⟨k, σ, hcyc, hx_mem, hlift, L, hL2, hkL⟩
  have hnoMin : ∀ l : ℕ, 2 ≤ l →
      ¬ Dynamics.IsMinimalSubset (fun y ↦ f.eval y) (cycleCylinder l (σ l)) := fun l hl ↦
    not_isMinimalSubset_of_mem_periodicPts (isOpen_cycleCylinder l (σ l))
      (hx_mem l (by omega)) hx
  rcases tower_stabilizes hcyc hlift hnoMin with ⟨_, -, -, hbound⟩
  rw [← hkL]
  exact hbound L hL2

/-- For every polynomial $f \in \mathbb{Z}_p[X]$ with $\deg f \ge 2$, the set of periodic points
`Function.periodicPts (fun x ↦ f.eval x)` is finite. -/
theorem finite_periodicPts_of_two_le_natDegree {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    (hdeg : 2 ≤ f.natDegree) :
    (Function.periodicPts (fun x ↦ f.eval x)).Finite := by
  classical
  let g : ℤ_[p] → ℤ_[p] := fun x ↦ f.eval x
  have hne : ∀ k : ℕ, 1 ≤ k → f.polyIterate k - Polynomial.X ≠ 0 := fun k hk h0 ↦ by
    have heq : f.polyIterate k = Polynomial.X := sub_eq_zero.mp h0
    have hnd := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_polyIterate, Polynomial.natDegree_X] at hnd
    have h2 : 2 ≤ f.natDegree ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ f.natDegree ^ 1 := pow_le_pow_left' hdeg 1
        _ ≤ f.natDegree ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hsub : Function.periodicPts g ⊆
      ⋃ k ∈ Finset.Icc 1 (p ^ 3),
        ((f.polyIterate k - Polynomial.X).roots.toFinset : Set ℤ_[p]) := by
    intro x hx
    rcases hx with ⟨m, hm, hper_m⟩
    let k := Function.minimalPeriod g x
    have hk1 : 1 ≤ k := hper_m.minimalPeriod_pos hm
    have hk2 : k ≤ p ^ 3 := minimalPeriod_le_cube_of_mem_periodicPts ⟨m, hm, hper_m⟩
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hne k hk1),
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_polyIterate, Polynomial.eval_X,
      sub_eq_zero]
    exact Function.iterate_minimalPeriod
  exact ((Finset.Icc 1 (p ^ 3)).finite_toSet.biUnion fun k _ ↦
    ((f.polyIterate k - Polynomial.X).roots.toFinset).finite_toSet).subset hsub

end FinitePeriodicPts

/-! ### 4. Tower Dichotomy and Clopen Minimal Subsets -/

section ClopenMinimalSubsets

private lemma exists_periodic_attractingBasin_of_stabilized_tower {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p][X]} {x : ℤ_[p]} {k : ℕ → ℕ} {σ : ∀ l : ℕ, Finset (ZMod (p ^ l))}
    (hcyc : ∀ l : ℕ, 1 ≤ l → IsCycleAtLevel f l (k l) (σ l))
    (hreach : ∀ l : ℕ, 1 ≤ l → ∃ N : ℕ, (fun y ↦ f.eval y)^[N] x ∈ cycleCylinder l (σ l))
    (hlift : ∀ l : ℕ, 1 ≤ l → IsLiftOfCycle f l (σ l) (k (l + 1)) (σ (l + 1)))
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hstab : ∀ l : ℕ, L₀ ≤ l → k l = k L₀) :
    ∃ y ∈ Function.periodicPts (fun z ↦ f.eval z),
      x ∈ attractingBasin (fun z ↦ f.eval z) (Set.range fun n : ℕ ↦ (fun z ↦ f.eval z)^[n] y) := by
  let g : ℤ_[p] → ℤ_[p] := fun z ↦ f.eval z
  let k₀ : ℕ := k L₀
  have hk₀_pos : 1 ≤ k₀ := (hcyc L₀ (by omega)).one_le_length
  rcases (hcyc L₀ (by omega)).nonempty with ⟨a₀, ha₀⟩
  have hstep : ∀ (m : ℕ) (a : {a : ZMod (p ^ (L₀ + m)) // a ∈ σ (L₀ + m)}),
      ∃ b : {b : ZMod (p ^ (L₀ + m + 1)) // b ∈ σ (L₀ + m + 1)},
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ (L₀ + m))) (ZMod (p ^ (L₀ + m))) b.1 = a.1 := by
    intro m a
    have him := (dvd_of_isLiftOfCycle (hcyc (L₀ + m) (by omega)) (hlift (L₀ + m) (by omega))).2
    have ha_im : a.1 ∈ (σ (L₀ + m + 1)).image
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (L₀ + m))) (ZMod (p ^ (L₀ + m)))) := by
      rw [him]; exact a.2
    rcases Finset.mem_image.mp ha_im with ⟨b, hb, hba⟩
    exact ⟨⟨b, hb⟩, hba⟩
  let next : ∀ m : ℕ, {a : ZMod (p ^ (L₀ + m)) // a ∈ σ (L₀ + m)} →
      {b : ZMod (p ^ (L₀ + m + 1)) // b ∈ σ (L₀ + m + 1)} :=
    fun m a ↦ Classical.choose (hstep m a)
  have hnext : ∀ (m : ℕ) (a : {a : ZMod (p ^ (L₀ + m)) // a ∈ σ (L₀ + m)}),
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ (L₀ + m))) (ZMod (p ^ (L₀ + m))) (next m a).1 =
        a.1 :=
    fun m a ↦ Classical.choose_spec (hstep m a)
  let u : ∀ m : ℕ, {a : ZMod (p ^ (L₀ + m)) // a ∈ σ (L₀ + m)} :=
    Nat.rec ⟨a₀, ha₀⟩ next
  let z : ℕ → ℤ_[p] := fun m ↦ ((u m).1.val : ℤ_[p])
  have hz_self : ∀ m : ℕ, PadicInt.toZModPow (L₀ + m) (z m) = (u m).1 := fun m ↦ by
    dsimp only [z]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hz_mod : ∀ {m n : ℕ}, m ≤ n → PadicInt.toZModPow (L₀ + m) (z n) = (u m).1 := by
    intro m n hmn
    refine Nat.le_induction (hz_self m) (fun n hmn ih ↦ ?_) n hmn
    have h1 : PadicInt.toZModPow (L₀ + n) (z (n + 1)) = PadicInt.toZModPow (L₀ + n) (z n) := by
      rw [hz_self n, ← PadicInt.cast_toZModPow (L₀ + n) (L₀ + n + 1) (Nat.le_succ (L₀ + n))]
      change (PadicInt.toZModPow (L₀ + (n + 1)) (z (n + 1))).cast = (u n).1
      rw [hz_self (n + 1)]
      exact hnext n (u n)
    rw [← PadicInt.cast_toZModPow (L₀ + m) (L₀ + n) (Nat.add_le_add_left hmn L₀), h1,
      PadicInt.cast_toZModPow (L₀ + m) (L₀ + n) (Nat.add_le_add_left hmn L₀), ih]
  have hcauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases PadicInt.exists_pow_neg_lt (p := p) hε with ⟨N, hN⟩
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [dist_eq_norm]
    have heq : PadicInt.toZModPow (L₀ + N) (z a) = PadicInt.toZModPow (L₀ + N) (z b) :=
      (hz_mod ha).trans (hz_mod hb).symm
    exact ((norm_sub_le_pow_neg_of_toZModPow_eq heq).trans
      (pow_neg_le_pow_neg (Nat.le_add_left N L₀))).trans_lt hN
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨y, hy_tend⟩
  have hy_mod : ∀ m : ℕ, PadicInt.toZModPow (L₀ + m) y = (u m).1 := fun m ↦ by
    have ht1 : Tendsto (fun n : ℕ ↦ PadicInt.toZModPow (L₀ + m) (z n)) atTop
        (nhds (PadicInt.toZModPow (L₀ + m) y)) :=
      ((PadicInt.continuous_toZModPow (L₀ + m)).tendsto y).comp hy_tend
    have ht2 : Tendsto (fun n : ℕ ↦ PadicInt.toZModPow (L₀ + m) (z n)) atTop (nhds (u m).1) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop m] with n hn
        exact (hz_mod hn).symm
    exact tendsto_nhds_unique ht1 ht2
  have hy_per : g^[k₀] y = y := by
    refine eq_of_forall_toZModPow_eq (L₀ := L₀) fun m ↦ ?_
    dsimp only [k₀]
    rw [← evalModPow_iterate_toZModPow, hy_mod m, ← hstab (L₀ + m) (Nat.le_add_right L₀ m)]
    exact ((hcyc (L₀ + m) (by omega)).forall_mem (u m).1 (u m).2).1
  refine ⟨y, ⟨k₀, hk₀_pos, hy_per⟩, ⟨y, 0, rfl⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  rcases PadicInt.exists_pow_neg_lt (p := p) hε with ⟨m, hm⟩
  let l := L₀ + m
  rcases hreach l (by omega) with ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgn : g^[n] x ∈ cycleCylinder l (σ l) := by
    rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply]
    exact (mapsTo_cycleCylinder (hcyc l (by omega))).iterate (n - N) hN
  have hy_l : PadicInt.toZModPow l y ∈ σ l := hy_mod m ▸ (u m).2
  have hgn_im : PadicInt.toZModPow l (g^[n] x) ∈
      (Finset.range (k l)).image (fun j ↦ (evalModPow f l)^[j] (PadicInt.toZModPow l y)) :=
    ((hcyc l (by omega)).forall_mem (PadicInt.toZModPow l y) hy_l).2.2 ▸ hgn
  rcases Finset.mem_image.mp hgn_im with ⟨j, -, hj⟩
  rw [evalModPow_iterate_toZModPow] at hj
  have hdist : dist (g^[n] x) (g^[j] y) < ε := by
    rw [dist_eq_norm]
    exact ((norm_sub_le_pow_neg_of_toZModPow_eq hj.symm).trans
      (pow_neg_le_pow_neg (Nat.le_add_left m L₀))).trans_lt hm
  have hinf : Metric.infDist (g^[n] x) (Set.range fun r : ℕ ↦ g^[r] y) < ε :=
    (Metric.infDist_le_dist_of_mem (s := Set.range fun r : ℕ ↦ g^[r] y) ⟨j, rfl⟩).trans_lt hdist
  simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hinf

/-- Every point $x \in \mathbb{Z}_p$ lies in the attracting basin of either a periodic orbit of
`fun z ↦ f.eval z` or a minimal cycle cylinder `cycleCylinder l σ` with $l \ge 2$. -/
theorem mem_attractingBasin_periodicOrbit_or_cycleCylinder {p : ℕ} [Fact p.Prime]
    (f : ℤ_[p][X]) (x : ℤ_[p]) :
    (∃ y ∈ Function.periodicPts (fun z ↦ f.eval z),
      x ∈ attractingBasin (fun z ↦ f.eval z) (Set.range fun n : ℕ ↦ (fun z ↦ f.eval z)^[n] y)) ∨
    (∃ (l k : ℕ) (σ : Finset (ZMod (p ^ l))),
      2 ≤ l ∧ IsCycleAtLevel f l k σ ∧
        Dynamics.IsMinimalSubset (fun z ↦ f.eval z) (cycleCylinder l σ) ∧
        x ∈ attractingBasin (fun z ↦ f.eval z) (cycleCylinder l σ)) := by
  rcases exists_eventual_cycle_tower f x with ⟨k, σ, hcyc, hreach, hlift⟩
  by_cases hMin : ∃ l : ℕ, 2 ≤ l ∧
      Dynamics.IsMinimalSubset (fun z ↦ f.eval z) (cycleCylinder l (σ l))
  · rcases hMin with ⟨l, hl, hmin⟩
    rcases hreach l (by omega) with ⟨N, hN⟩
    exact Or.inr ⟨l, k l, σ l, hl, hcyc l (by omega), hmin,
      mem_attractingBasin_of_mapsTo_of_mem_iterate (mapsTo_cycleCylinder (hcyc l (by omega))) hN⟩
  · push Not at hMin
    rcases tower_stabilizes hcyc hlift hMin with ⟨L₀, hL₀, hstab, -⟩
    exact Or.inl (exists_periodic_attractingBasin_of_stabilized_tower hcyc hreach hlift hL₀ hstab)

/-- Every clopen minimal subset of a polynomial map $f \in \mathbb{Z}_p[X]$ coincides with a
cycle cylinder `cycleCylinder l σ` at some level $l \ge 2$. -/
theorem exists_cycleCylinder_eq_of_isClopen_isMinimalSubset {p : ℕ} [Fact p.Prime]
    (f : ℤ_[p][X]) {K : Set ℤ_[p]} (hKclop : IsClopen K)
    (hKmin : Dynamics.IsMinimalSubset (fun z ↦ f.eval z) K) :
    ∃ (l k : ℕ) (σ : Finset (ZMod (p ^ l))),
      2 ≤ l ∧ IsCycleAtLevel f l k σ ∧ K = cycleCylinder l σ := by
  let g : ℤ_[p] → ℤ_[p] := fun z ↦ f.eval z
  rcases hKmin.nonempty with ⟨x, hxK⟩
  rcases mem_attractingBasin_periodicOrbit_or_cycleCylinder f x with
    ⟨y, hyPer, hxBas⟩ | ⟨l, k, σ, hl, hσ, hmin_cyl, hxBas⟩
  · exfalso
    let O : Set ℤ_[p] := Set.range fun n : ℕ ↦ g^[n] y
    have hO_fin : O.Finite := orbit_finite_of_mem_periodicPts' hyPer
    have hnotDisj : ¬ Disjoint K O := fun hdisj ↦ by
      rcases exists_pos_forall_le_infDist_of_isCompact_disjoint'
        hKmin.isClosed.isCompact hKmin.nonempty hO_fin.isClosed ⟨y, 0, rfl⟩ hdisj
        with ⟨ε, hε, hle⟩
      rcases Filter.eventually_atTop.mp ((tendsto_order.mp hxBas.2).2 ε hε) with ⟨N, hN⟩
      exact (hle (g^[N] x) (hKmin.mapsTo.iterate N hxK)).not_gt (hN N le_rfl)
    rcases Set.not_disjoint_iff.mp hnotDisj with ⟨z, hzK, ⟨m, rfl⟩⟩
    rcases hyPer with ⟨d, hd, hper_y⟩
    have hzPer : g^[m] y ∈ Function.periodicPts g := ⟨d, hd, hper_y.apply_iterate m⟩
    exact not_isMinimalSubset_of_mem_periodicPts hKclop.isOpen hzK hzPer hKmin
  · rcases Filter.eventually_atTop.mp
      ((mem_attractingBasin_clopen_iff (isClopen_cycleCylinder l σ) hmin_cyl.nonempty).mp hxBas)
      with ⟨N, hN⟩
    rcases hKmin.eq_or_disjoint hmin_cyl with hEq | hDisj
    · exact ⟨l, k, σ, hl, hσ, hEq⟩
    · exact False.elim (Disjoint.notMem_of_mem_left hDisj
        (hKmin.mapsTo.iterate N hxK) (hN N le_rfl))

/-- Every polynomial map $f \in \mathbb{Z}_p[X]$ has at most countably many clopen minimal
subsets. -/
theorem countable_clopen_isMinimalSubset {p : ℕ} [hp : Fact p.Prime] (f : ℤ_[p][X]) :
    Countable {K : Set ℤ_[p] // IsClopen K ∧ Dynamics.IsMinimalSubset (fun x ↦ f.eval x) K} := by
  have : ∀ l : ℕ, NeZero (p ^ l) := fun l ↦ ⟨(pow_pos hp.out.pos l).ne'⟩
  have hEx : ∀ i : {K : Set ℤ_[p] // IsClopen K ∧ Dynamics.IsMinimalSubset (fun x ↦ f.eval x) K},
      ∃ pσ : Σ l : ℕ, Finset (ZMod (p ^ l)), i.1 = cycleCylinder pσ.1 pσ.2 := fun i ↦ by
    rcases exists_cycleCylinder_eq_of_isClopen_isMinimalSubset f i.2.1 i.2.2 with
      ⟨l, -, σ, -, -, hEq⟩
    exact ⟨⟨l, σ⟩, hEq⟩
  choose ψ hψ using hEx
  have hinj : Function.Injective ψ := fun i j hij ↦ Subtype.ext <| by
    rw [hψ i, hψ j, hij]
  exact hinj.countable

end ClopenMinimalSubsets

/-! ### 5. The Fan--Liao Minimal Decomposition Theorem -/

section FanLiaoTheorem

/-- Fan--Liao minimal decomposition theorem for any polynomial $f \in \mathbb{Z}_p[X]$ with
$\deg f \ge 2$: $\mathbb{Z}_p$ admits a decomposition $\mathbb{Z}_p = \mathcal{P} \sqcup
(\bigsqcup_i \mathcal{M}_i) \sqcup \mathcal{B}$ with at most countably many clopen minimal
components $\mathcal{M}_i$ (each a finite union of $p$-adic balls), finite periodic-point set
$\mathcal{P}$, and remainder $\mathcal{B}$ consisting of points attracted to a periodic orbit or a
minimal component. -/
theorem thm_fanLiao_minimal_decomposition {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    (hdeg : 2 ≤ f.natDegree) :
    ∃ (ι : Type) (_ : Countable ι) (P : Set ℤ_[p]) (M : ι → Set ℤ_[p]) (B : Set ℤ_[p]),
      IsMinimalDecomposition (fun x ↦ f.eval x) P M B := by
  let g : ℤ_[p] → ℤ_[p] := fun x ↦ f.eval x
  let ι : Type := {K : Set ℤ_[p] // IsClopen K ∧ Dynamics.IsMinimalSubset g K}
  let P : Set ℤ_[p] := Function.periodicPts g
  let M : ι → Set ℤ_[p] := Subtype.val
  let B : Set ℤ_[p] := (P ∪ ⋃ i : ι, M i)ᶜ
  refine ⟨ι, countable_clopen_isMinimalSubset f, P, M, B, ?_⟩
  rw [isMinimalDecomposition_def]
  refine ⟨Set.union_compl_self _, ⟨?_, disjoint_compl_right.mono_left Set.subset_union_left,
      disjoint_compl_right.mono_left Set.subset_union_right⟩, ?_,
    ⟨rfl, finite_periodicPts_of_two_le_natDegree hdeg⟩, ?_,
    fun K hKclop hKmin ↦ ⟨⟨K, hKclop, hKmin⟩, rfl⟩, ?_⟩
  · refine Set.disjoint_left.mpr fun x hxP hxM ↦ ?_
    rcases Set.mem_iUnion.mp hxM with ⟨i, hxi⟩
    exact not_isMinimalSubset_of_mem_periodicPts i.2.1.isOpen hxi hxP i.2.2
  · intro i j hij
    rcases i.2.2.eq_or_disjoint j.2.2 with hEq | hDisj
    · exact False.elim (hij (Subtype.ext hEq))
    · exact hDisj
  · intro i
    rcases exists_cycleCylinder_eq_of_isClopen_isMinimalSubset f i.2.1 i.2.2 with
      ⟨l, -, σ, -, -, hEq⟩
    exact ⟨i.2.1, by simpa [M, hEq] using exists_finset_padicBall_cycleCylinder l σ, i.2.2⟩
  · intro x _
    rcases mem_attractingBasin_periodicOrbit_or_cycleCylinder f x with
      ⟨y, hyP, hxBas⟩ | ⟨l, -, σ, -, -, hmin_cyl, hxBas⟩
    · exact Or.inl ⟨y, hyP, hxBas⟩
    · exact Or.inr ⟨⟨cycleCylinder l σ, isClopen_cycleCylinder l σ, hmin_cyl⟩, hxBas⟩

end FanLiaoTheorem

end Papers.arxiv_1909_05605
