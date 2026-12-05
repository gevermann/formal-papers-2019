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
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.NumberTheory.Padics.Division

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.NumberTheory.Padics.Disc
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Foundations for $p$-adic Balls, Minimal Decompositions, and Monomial Maps

This module develops the foundational analytic and topological definitions for the formalization
under standard Lean axioms of Myunghyun Jung and Donggyun Kim, *Dynamic Structures of Monomials on
$p$-adic Integers for Small Primes $p$* (`arXiv:1909.05605`):

1. **$p$-adic balls and extended-natural valuation laws**: congruential $p$-adic balls
   `padicBall p c l` ($c + p^l \mathbb{Z}_p$), clopenness, ultrametric ball dichotomy, infinitude,
   and the multiplicative and ultrametric laws for `PadicInt.enatVal`.
2. **Attracting basins and minimal decompositions**: nonempty-guarded attracting basins
   `attractingBasin f A` via `Metric.infDist`, the Fan--Liao minimal decomposition predicate
   `IsMinimalDecomposition f P M B`, and the componentwise assembly criterion
   `isMinimalDecomposition_of_components`.
3. **Monomial maps and the maximal-ideal basin**: monomial polynomials `monomialPoly p m` ($X^m$),
   monomial self-maps `monomialMap p m` ($x \mapsto x^m$), and the attracting-basin property of
   $p \mathbb{Z}_p$ around $0$ for $m \ge 2$ (`prop_pZp_attracting_basin`).

## Main declarations

- `Papers.arxiv_1909_05605.padicBall`, `Papers.arxiv_1909_05605.enatVal_mul_eq`,
  `Papers.arxiv_1909_05605.enatVal_add_min_and_eq_of_ne`.
- `Papers.arxiv_1909_05605.attractingBasin`,
  `Papers.arxiv_1909_05605.IsMinimalDecomposition`,
  `Papers.arxiv_1909_05605.isMinimalDecomposition_of_components`.
- `Papers.arxiv_1909_05605.monomialPoly`, `Papers.arxiv_1909_05605.monomialMap`,
  `Papers.arxiv_1909_05605.prop_pZp_attracting_basin`.

## Source correspondence

- Section 1, Theorem 1.1: `attractingBasin`,
  `IsMinimalDecomposition`, `isMinimalDecomposition_of_components`.
- Section 2.1, $p$-adic balls and Proposition 2.1: `padicBall`, `enatVal_mul_eq`,
  `enatVal_add_min_and_eq_of_ne`.
- Section 3, Proposition 3.1: `monomialPoly`, `monomialMap`,
  `prop_pZp_attracting_basin`.

## Formalization Notes

None in the definitions and results formalized in this module.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

/-! ### 1. $p$-adic Balls and Extended-Natural Valuation Laws -/

section PadicBalls

/-- The $p$-adic ball $c + p^l \mathbb{Z}_p = \{x \in \mathbb{Z}_p \mid p^l \mid x - c\}$ of level
$l \in \mathbb{N}$ centered at $c \in \mathbb{Z}_p$. -/
def padicBall (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (l : ℕ) : Set ℤ_[p] :=
  {x : ℤ_[p] | (p : ℤ_[p]) ^ l ∣ x - c}

lemma padicBall_def (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (l : ℕ) :
    padicBall p c l = {x : ℤ_[p] | (p : ℤ_[p]) ^ l ∣ x - c} := rfl

@[simp, grind =]
lemma mem_padicBall_iff {p : ℕ} [Fact p.Prime] {c x : ℤ_[p]} {l : ℕ} :
    x ∈ padicBall p c l ↔ (p : ℤ_[p]) ^ l ∣ x - c := Iff.rfl

/-- Membership in `padicBall p c l` is equivalent to equality of truncations modulo $p^l$. -/
theorem mem_padicBall_iff_toZModPow {p : ℕ} [Fact p.Prime] {c x : ℤ_[p]} {l : ℕ} :
    x ∈ padicBall p c l ↔ PadicInt.toZModPow l x = PadicInt.toZModPow l c := by
  rw [mem_padicBall_iff, eq_comm, PadicInt.toZModPow_eq_iff_dvd_sub]

/-- Explicit coset parameterization $x = c + p^l z$ for elements of `padicBall p c l`. -/
theorem mem_padicBall_iff_exists {p : ℕ} [Fact p.Prime] {c x : ℤ_[p]} {l : ℕ} :
    x ∈ padicBall p c l ↔ ∃ z : ℤ_[p], x = c + (p : ℤ_[p]) ^ l * z := by
  rw [mem_padicBall_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, eq_add_of_sub_eq' hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩
  rw [hz, add_sub_cancel_left]

/-- Valuation characterization $l \le v_p(x - c)$ of membership in `padicBall p c l`. -/
theorem mem_padicBall_iff_enatVal {p : ℕ} [Fact p.Prime] {c x : ℤ_[p]} {l : ℕ} :
    x ∈ padicBall p c l ↔ (l : ℕ∞) ≤ PadicInt.enatVal (x - c) := by
  rw [mem_padicBall_iff, ← PadicInt.le_enatVal_iff_pow_dvd]

/-- Every $p$-adic ball contains its center. -/
theorem center_mem_padicBall (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (l : ℕ) :
    c ∈ padicBall p c l := by simp

/-- Every $p$-adic ball `padicBall p c l` is nonempty. -/
theorem padicBall_nonempty (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (l : ℕ) :
    (padicBall p c l).Nonempty := ⟨c, center_mem_padicBall p c l⟩

/-- At level $0$, `padicBall p c 0` is all of $\mathbb{Z}_p$. -/
@[simp]
theorem padicBall_zero (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) :
    padicBall p c 0 = Set.univ := by ext x; simp

/-- $p$-adic balls shrink monotonically as the level $l$ increases. -/
theorem padicBall_anti {p : ℕ} [Fact p.Prime] {c : ℤ_[p]} {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) :
    padicBall p c l₂ ⊆ padicBall p c l₁ :=
  fun _ hx ↦ (pow_dvd_pow (p : ℤ_[p]) hle).trans hx

/-- Any element $y \in c + p^l \mathbb{Z}_p$ serves as a center of the same level-$l$ ball. -/
theorem padicBall_eq_of_mem {p : ℕ} [Fact p.Prime] {c y : ℤ_[p]} {l : ℕ}
    (hy : y ∈ padicBall p c l) : padicBall p y l = padicBall p c l := by
  ext x
  rw [mem_padicBall_iff_toZModPow, mem_padicBall_iff_toZModPow,
    mem_padicBall_iff_toZModPow.mp hy]

/-- Ultrametric dichotomy: two $p$-adic balls of the same level $l$ are either equal or disjoint. -/
theorem padicBall_eq_or_disjoint (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℤ_[p]) (l : ℕ) :
    padicBall p c₁ l = padicBall p c₂ l ∨ Disjoint (padicBall p c₁ l) (padicBall p c₂ l) := by
  by_cases hdisj : Disjoint (padicBall p c₁ l) (padicBall p c₂ l)
  · exact Or.inr hdisj
  · rcases Set.not_disjoint_iff.mp hdisj with ⟨x, hx₁, hx₂⟩
    exact Or.inl ((padicBall_eq_of_mem hx₁).symm.trans (padicBall_eq_of_mem hx₂))

/-- Every $p$-adic ball `padicBall p c l` is clopen in $\mathbb{Z}_p$. -/
theorem isClopen_padicBall (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (l : ℕ) :
    IsClopen (padicBall p c l) := by
  have heq : padicBall p c l = PadicInt.toZModPow l ⁻¹' {PadicInt.toZModPow l c} := by
    ext x; exact mem_padicBall_iff_toZModPow
  rw [heq]
  exact (isClopen_discrete _).preimage (PadicInt.continuous_toZModPow l)

/-- Every $p$-adic ball `padicBall p c l` is open in $\mathbb{Z}_p$. -/
theorem isOpen_padicBall (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (l : ℕ) :
    IsOpen (padicBall p c l) := (isClopen_padicBall p c l).isOpen

/-- Every $p$-adic ball `padicBall p c l` is closed in $\mathbb{Z}_p$. -/
theorem isClosed_padicBall (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (l : ℕ) :
    IsClosed (padicBall p c l) := (isClopen_padicBall p c l).isClosed

/-- Every $p$-adic ball `padicBall p c l` is infinite. -/
theorem padicBall_infinite (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (l : ℕ) :
    (padicBall p c l).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ c + (p : ℤ_[p]) ^ l * (n : ℤ_[p]))
    (fun m n hmn ↦ Nat.cast_injective <|
      mul_left_cancel₀ (pow_ne_zero l (NeZero.ne (p : ℤ_[p]))) (add_left_cancel hmn))
    (fun n ↦ mem_padicBall_iff_exists.mpr ⟨(n : ℤ_[p]), rfl⟩)

/-- Multiplicativity of the extended-natural $p$-adic valuation on $\mathbb{Z}_p$:
$v_p(x y) = v_p(x) + v_p(y)$. -/
theorem enatVal_mul_eq {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    PadicInt.enatVal (x * y) = PadicInt.enatVal x + PadicInt.enatVal y :=
  PadicInt.enatVal_mul x y

/-- Ultrametric inequality and strict minimum law for the extended-natural $p$-adic valuation on
$\mathbb{Z}_p$: $\min(v_p(x), v_p(y)) \le v_p(x + y)$, with equality whenever
$v_p(x) \neq v_p(y)$. -/
theorem enatVal_add_min_and_eq_of_ne {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    min (PadicInt.enatVal x) (PadicInt.enatVal y) ≤ PadicInt.enatVal (x + y) ∧
      (PadicInt.enatVal x ≠ PadicInt.enatVal y →
        PadicInt.enatVal (x + y) = min (PadicInt.enatVal x) (PadicInt.enatVal y)) :=
  ⟨PadicInt.enatVal_add_ge_min x y, PadicInt.enatVal_add_eq_min_of_ne⟩

end PadicBalls

/-! ### 2. Attracting Basins and Minimal Decompositions -/

section MinimalDecomposition

/-- The attracting basin of a subset $A \subseteq \mathbb{Z}_p$ under $f : \mathbb{Z}_p \to
\mathbb{Z}_p$, guarded by `A.Nonempty` so that the empty set has empty attracting basin:
$\{x \in \mathbb{Z}_p \mid A \neq \emptyset \wedge \lim_{n \to \infty} \mathrm{dist}(f^{[n]}(x), A)
= 0\}$. -/
def attractingBasin {p : ℕ} [Fact p.Prime] (f : ℤ_[p] → ℤ_[p]) (A : Set ℤ_[p]) : Set ℤ_[p] :=
  {x : ℤ_[p] | A.Nonempty ∧
    Filter.Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) Filter.atTop (nhds 0)}

lemma attractingBasin_def {p : ℕ} [Fact p.Prime] (f : ℤ_[p] → ℤ_[p]) (A : Set ℤ_[p]) :
    attractingBasin f A =
      {x : ℤ_[p] | A.Nonempty ∧
        Filter.Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) Filter.atTop (nhds 0)} := rfl

@[simp, grind =]
lemma mem_attractingBasin_iff {p : ℕ} [Fact p.Prime] {f : ℤ_[p] → ℤ_[p]} {A : Set ℤ_[p]}
    {x : ℤ_[p]} :
    x ∈ attractingBasin f A ↔
      A.Nonempty ∧ Filter.Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) Filter.atTop (nhds 0) :=
  Iff.rfl

@[simp]
theorem attractingBasin_empty {p : ℕ} [Fact p.Prime] (f : ℤ_[p] → ℤ_[p]) :
    attractingBasin f ∅ = ∅ := by ext x; simp

/-- A point $x \in \mathbb{Z}_p$ lies in the attracting basin of a singleton $\{z\}$ if and only if
its forward iterates $f^{[n]}(x)$ converge to $z$. -/
theorem mem_attractingBasin_singleton_iff {p : ℕ} [Fact p.Prime] {f : ℤ_[p] → ℤ_[p]}
    {z x : ℤ_[p]} :
    x ∈ attractingBasin f {z} ↔ Filter.Tendsto (fun n : ℕ ↦ f^[n] x) Filter.atTop (nhds z) := by
  rw [mem_attractingBasin_iff]
  simp_rw [Metric.infDist_singleton]
  exact ⟨fun h ↦ tendsto_iff_dist_tendsto_zero.mpr h.2,
    fun h ↦ ⟨Set.singleton_nonempty z, tendsto_iff_dist_tendsto_zero.mp h⟩⟩

/-- Any point whose $n_0$-th iterate enters a forward-invariant set $A$ belongs to
`attractingBasin f A`. -/
theorem mem_attractingBasin_of_mapsTo_of_mem_iterate {p : ℕ} [Fact p.Prime] {f : ℤ_[p] → ℤ_[p]}
    {A : Set ℤ_[p]} {x : ℤ_[p]} {n₀ : ℕ} (hmaps : Set.MapsTo f A A) (hmem : f^[n₀] x ∈ A) :
    x ∈ attractingBasin f A := by
  refine ⟨⟨f^[n₀] x, hmem⟩, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hfn : f^[n] x ∈ A := by
    rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply]
    exact hmaps.iterate (n - n₀) hmem
  exact (Metric.infDist_zero_of_mem hfn).symm

private lemma exists_pos_forall_le_infDist_of_isCompact_disjoint {p : ℕ} [Fact p.Prime]
    {K A : Set ℤ_[p]} (hK : IsCompact K) (hKne : K.Nonempty) (hAcl : IsClosed A)
    (hAne : A.Nonempty) (hdisj : Disjoint K A) :
    ∃ ε > 0, ∀ z ∈ K, ε ≤ Metric.infDist z A := by
  rcases hK.exists_isMinOn hKne (Metric.continuous_infDist_pt A).continuousOn with ⟨z₀, hz₀K, hmin⟩
  have hz₀A : z₀ ∉ A := Disjoint.notMem_of_mem_left hdisj hz₀K
  exact ⟨Metric.infDist z₀ A, (hAcl.notMem_iff_infDist_pos hAne).mp hz₀A, fun z hz ↦ hmin hz⟩

/-- For a nonempty clopen subset $A \subseteq \mathbb{Z}_p$, $x \in \mathrm{attractingBasin}\,f\,A$
if and only if $f^{[n]}(x) \in A$ eventually as $n \to \infty$. -/
theorem mem_attractingBasin_clopen_iff {p : ℕ} [Fact p.Prime] {f : ℤ_[p] → ℤ_[p]}
    {A : Set ℤ_[p]} (hA : IsClopen A) (hAne : A.Nonempty) {x : ℤ_[p]} :
    x ∈ attractingBasin f A ↔ ∀ᶠ n in Filter.atTop, f^[n] x ∈ A := by
  constructor
  · rintro ⟨-, htend⟩
    rcases (Aᶜ : Set ℤ_[p]).eq_empty_or_nonempty with hAc | hAc_ne
    · have hAuniv : A = Set.univ := compl_empty_iff.mp hAc
      exact Eventually.of_forall fun n ↦ by simp [hAuniv]
    · rcases exists_pos_forall_le_infDist_of_isCompact_disjoint
        hA.isOpen.isClosed_compl.isCompact hAc_ne hA.isClosed hAne disjoint_compl_left
        with ⟨ε, hε, hle⟩
      filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn
      by_contra hnot
      exact (hle (f^[n] x) hnot).not_gt hn
  · intro hev
    refine ⟨hAne, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hev] with n hn
    exact (Metric.infDist_zero_of_mem hn).symm

/-- Shifting by one step under $f$ preserves membership in `attractingBasin f A`. -/
theorem preimage_subset_attractingBasin {p : ℕ} [Fact p.Prime] {f : ℤ_[p] → ℤ_[p]}
    {A : Set ℤ_[p]} {x : ℤ_[p]} :
    x ∈ attractingBasin f A ↔ f x ∈ attractingBasin f A := by
  simp_rw [mem_attractingBasin_iff]
  refine and_congr_right' ?_
  have heq : (fun n : ℕ ↦ Metric.infDist (f^[n] (f x)) A) =
      fun n : ℕ ↦ Metric.infDist (f^[n + 1] x) A := by
    ext n; rw [Function.iterate_succ_apply]
  rw [heq]
  exact (Filter.tendsto_add_atTop_iff_nat (f := fun n ↦ Metric.infDist (f^[n] x) A) 1).symm

/-- Shifting by any iterate $f^{[k]}$ preserves membership in `attractingBasin f A`. -/
theorem mem_attractingBasin_iterate_iff {p : ℕ} [Fact p.Prime] {f : ℤ_[p] → ℤ_[p]}
    {A : Set ℤ_[p]} {x : ℤ_[p]} (k : ℕ) :
    f^[k] x ∈ attractingBasin f A ↔ x ∈ attractingBasin f A := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, ← preimage_subset_attractingBasin]

/-- Fan--Liao minimal decomposition predicate for a self-map $f : \mathbb{Z}_p \to \mathbb{Z}_p$:
$\mathbb{Z}_p = P \sqcup (\bigsqcup_i M_i) \sqcup B$, where $P$ is the finite set of all periodic
points of $f$, $\{M_i\}_i$ is the pairwise-disjoint family of all clopen minimal subsets of $f$
(each expressible as a finite union of $p$-adic balls), and every $x \in B$ lies in the attracting
basin of a periodic orbit in $P$ or of a minimal component $M_i$. -/
def IsMinimalDecomposition {p : ℕ} [Fact p.Prime] {ι : Type*} (f : ℤ_[p] → ℤ_[p])
    (P : Set ℤ_[p]) (M : ι → Set ℤ_[p]) (B : Set ℤ_[p]) : Prop :=
  P ∪ (⋃ i, M i) ∪ B = Set.univ ∧
  (Disjoint P (⋃ i, M i) ∧ Disjoint P B ∧ Disjoint (⋃ i, M i) B) ∧
  Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧
  (P = Function.periodicPts f ∧ P.Finite) ∧
  (∀ i, IsClopen (M i) ∧ (∃ S : Finset (ℤ_[p] × ℕ), M i = ⋃ cl ∈ S, padicBall p cl.1 cl.2) ∧
    Dynamics.IsMinimalSubset f (M i)) ∧
  (∀ K : Set ℤ_[p], IsClopen K → Dynamics.IsMinimalSubset f K → ∃ i, K = M i) ∧
  (∀ x ∈ B, (∃ y ∈ P, x ∈ attractingBasin f (Set.range fun n : ℕ ↦ f^[n] y)) ∨
    (∃ i, x ∈ attractingBasin f (M i)))

lemma isMinimalDecomposition_def {p : ℕ} [Fact p.Prime] {ι : Type*} (f : ℤ_[p] → ℤ_[p])
    (P : Set ℤ_[p]) (M : ι → Set ℤ_[p]) (B : Set ℤ_[p]) :
    IsMinimalDecomposition f P M B =
      (P ∪ (⋃ i, M i) ∪ B = Set.univ ∧
      (Disjoint P (⋃ i, M i) ∧ Disjoint P B ∧ Disjoint (⋃ i, M i) B) ∧
      Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧
      (P = Function.periodicPts f ∧ P.Finite) ∧
      (∀ i, IsClopen (M i) ∧ (∃ S : Finset (ℤ_[p] × ℕ), M i = ⋃ cl ∈ S, padicBall p cl.1 cl.2) ∧
        Dynamics.IsMinimalSubset f (M i)) ∧
      (∀ K : Set ℤ_[p], IsClopen K → Dynamics.IsMinimalSubset f K → ∃ i, K = M i) ∧
      (∀ x ∈ B, (∃ y ∈ P, x ∈ attractingBasin f (Set.range fun n : ℕ ↦ f^[n] y)) ∨
        (∃ i, x ∈ attractingBasin f (M i)))) := rfl

private lemma isOpen_infinite_of_nonempty {p : ℕ} [Fact p.Prime] {U : Set ℤ_[p]}
    (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  rcases hne with ⟨c, hc⟩
  rcases Metric.isOpen_iff.mp hU c hc with ⟨ε, hε, hball⟩
  rcases PadicInt.exists_pow_neg_lt p hε with ⟨l, hl⟩
  refine (padicBall_infinite p c l).mono (fun x hx ↦ hball ?_)
  rw [Metric.mem_ball, dist_eq_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow (x - c) l).mpr
    (Ideal.mem_span_singleton.mpr hx)).trans_lt hl

private lemma orbit_finite_of_mem_periodicPts {X : Type*} {f : X → X} {y : X}
    (hy : y ∈ Function.periodicPts f) : (Set.range fun n : ℕ ↦ f^[n] y).Finite := by
  classical
  rcases hy with ⟨k, hk, hper⟩
  refine ((Finset.range k).image (fun j ↦ f^[j] y)).finite_toSet.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨n % k, Finset.mem_range.mpr (Nat.mod_lt n hk), hper.iterate_mod_apply n⟩

/-- Ergonomic assembly criterion for `IsMinimalDecomposition`: once $\mathbb{Z}_p$ is partitioned
into a finite forward-invariant periodic subset $P \subseteq \mathrm{periodicPts}(f)$, pairwise
disjoint clopen minimal finite-ball unions $M_i$, and an attracting-basin remainder $B$, $P$ is
automatically the full set of periodic points of $f$ and $\{M_i\}_i$ exhausts all clopen minimal
subsets of $f$. -/
theorem isMinimalDecomposition_of_components {p : ℕ} [Fact p.Prime] {ι : Type*}
    {f : ℤ_[p] → ℤ_[p]} {P : Set ℤ_[p]} {M : ι → Set ℤ_[p]} {B : Set ℤ_[p]}
    (huniv : P ∪ (⋃ i, M i) ∪ B = Set.univ)
    (hPM : Disjoint P (⋃ i, M i)) (hPB : Disjoint P B) (hMB : Disjoint (⋃ i, M i) B)
    (hMpair : Pairwise (fun i j ↦ Disjoint (M i) (M j)))
    (hPsub : P ⊆ Function.periodicPts f) (hPmaps : Set.MapsTo f P P) (hPfin : P.Finite)
    (hM : ∀ i, IsClopen (M i) ∧
      (∃ S : Finset (ℤ_[p] × ℕ), M i = ⋃ cl ∈ S, padicBall p cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset f (M i))
    (hB : ∀ x ∈ B, (∃ y ∈ P, x ∈ attractingBasin f (Set.range fun n : ℕ ↦ f^[n] y)) ∨
      (∃ i, x ∈ attractingBasin f (M i))) :
    IsMinimalDecomposition f P M B := by
  have hPerEq : P = Function.periodicPts f := by
    refine Subset.antisymm hPsub fun x hxPer ↦ ?_
    rcases (huniv.symm ▸ Set.mem_univ x : x ∈ P ∪ (⋃ i, M i) ∪ B) with (hxP | hxM) | hxB
    · exact hxP
    · rcases Set.mem_iUnion.mp hxM with ⟨i, hxi⟩
      let O : Set ℤ_[p] := Set.range fun n : ℕ ↦ f^[n] x
      have hO_fin : O.Finite := orbit_finite_of_mem_periodicPts hxPer
      have hOM : O = M i := (hM i).2.2.eq_of_subset
        (by rintro _ ⟨n, rfl⟩; exact (hM i).2.2.mapsTo.iterate n hxi)
        ⟨x, 0, rfl⟩ hO_fin.isClosed
        (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' f n x⟩)
      exact False.elim ((isOpen_infinite_of_nonempty (hM i).1.isOpen (hM i).2.2.nonempty)
        (hOM ▸ hO_fin))
    · rcases hxPer with ⟨k, hk, hper⟩
      rcases hB x hxB with ⟨y, hyP, hxBas⟩ | ⟨i, hxBas⟩
      · let A : Set ℤ_[p] := Set.range fun n : ℕ ↦ f^[n] y
        have hA_sub : A ⊆ P := by rintro _ ⟨n, rfl⟩; exact hPmaps.iterate n hyP
        have hA_fin : A.Finite := hPfin.subset hA_sub
        have hsubseq : Tendsto (fun r : ℕ ↦ r * k) atTop atTop :=
          StrictMono.tendsto_atTop fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab hk
        have htend : Tendsto (fun _ : ℕ ↦ Metric.infDist x A) atTop (nhds 0) :=
          (hxBas.2.comp hsubseq).congr fun r ↦ by rw [Function.comp_apply, (hper.const_mul r).eq]
        have hdist0 : Metric.infDist x A = 0 := tendsto_nhds_unique tendsto_const_nhds htend
        have hxA : x ∈ A := (hA_fin.isClosed.mem_iff_infDist_zero ⟨y, 0, rfl⟩).mpr hdist0
        exact False.elim (Disjoint.notMem_of_mem_left hPB (hA_sub hxA) hxB)
      · rcases Filter.eventually_atTop.mp
          ((mem_attractingBasin_clopen_iff (hM i).1 (hM i).2.2.nonempty).mp hxBas) with ⟨N, hN⟩
        have hmem_i : f^[(N + 1) * k] x ∈ M i := hN ((N + 1) * k) (by nlinarith)
        rw [(hper.const_mul (N + 1)).eq] at hmem_i
        exact False.elim (Disjoint.notMem_of_mem_left hMB (Set.mem_iUnion.mpr ⟨i, hmem_i⟩) hxB)
  have hMinExh : ∀ K : Set ℤ_[p], IsClopen K → Dynamics.IsMinimalSubset f K → ∃ i, K = M i := by
    intro K hKclop hKmin
    have hKinf : K.Infinite := isOpen_infinite_of_nonempty hKclop.isOpen hKmin.nonempty
    rcases Set.not_subset.mp (fun hKP ↦ hKinf (hPfin.subset hKP) : ¬ K ⊆ P) with ⟨x, hxK, hxnotP⟩
    rcases (huniv.symm ▸ Set.mem_univ x : x ∈ P ∪ (⋃ i, M i) ∪ B) with (hxP | hxM) | hxB
    · exact False.elim (hxnotP hxP)
    · rcases Set.mem_iUnion.mp hxM with ⟨i, hxi⟩
      rcases hKmin.eq_or_disjoint (hM i).2.2 with hEq | hDisj
      · exact ⟨i, hEq⟩
      · exact False.elim (Disjoint.notMem_of_mem_left hDisj hxK hxi)
    · rcases hB x hxB with ⟨y, hyP, hxBas⟩ | ⟨i, hxBas⟩
      · let A : Set ℤ_[p] := Set.range fun n : ℕ ↦ f^[n] y
        have hA_sub : A ⊆ P := by rintro _ ⟨n, rfl⟩; exact hPmaps.iterate n hyP
        have hA_fin : A.Finite := hPfin.subset hA_sub
        have hnotDisj : ¬ Disjoint K A := fun hdisj ↦ by
          rcases exists_pos_forall_le_infDist_of_isCompact_disjoint
            hKmin.isClosed.isCompact hKmin.nonempty hA_fin.isClosed ⟨y, 0, rfl⟩ hdisj
            with ⟨ε, hε, hle⟩
          rcases Filter.eventually_atTop.mp ((tendsto_order.mp hxBas.2).2 ε hε) with ⟨N, hN⟩
          exact (hle (f^[N] x) (hKmin.mapsTo.iterate N hxK)).not_gt (hN N le_rfl)
        rcases Set.not_disjoint_iff.mp hnotDisj with ⟨z, hzK, hzA⟩
        let Oz : Set ℤ_[p] := Set.range fun n : ℕ ↦ f^[n] z
        have hOz_fin : Oz.Finite :=
          hPfin.subset (by rintro _ ⟨n, rfl⟩; exact hPmaps.iterate n (hA_sub hzA))
        have hOzK : Oz = K := hKmin.eq_of_subset
          (by rintro _ ⟨n, rfl⟩; exact hKmin.mapsTo.iterate n hzK) ⟨z, 0, rfl⟩ hOz_fin.isClosed
          (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' f n z⟩)
        exact False.elim (hKinf (hOzK ▸ hOz_fin))
      · rcases Filter.eventually_atTop.mp
          ((mem_attractingBasin_clopen_iff (hM i).1 (hM i).2.2.nonempty).mp hxBas) with ⟨N, hN⟩
        rcases hKmin.eq_or_disjoint (hM i).2.2 with hEq | hDisj
        · exact ⟨i, hEq⟩
        · exact False.elim (Disjoint.notMem_of_mem_left hDisj
            (hKmin.mapsTo.iterate N hxK) (hN N le_rfl))
  exact ⟨huniv, ⟨hPM, hPB, hMB⟩, hMpair, ⟨hPerEq, hPfin⟩, hM, hMinExh, hB⟩

end MinimalDecomposition

/-! ### 3. Monomial Maps and the Maximal-Ideal Basin -/

section MonomialMaps

/-- The monomial polynomial $X^m \in \mathbb{Z}_p[X]$. -/
noncomputable def monomialPoly (p : ℕ) [Fact p.Prime] (m : ℕ) : ℤ_[p][X] :=
  Polynomial.X ^ m

lemma monomialPoly_def (p : ℕ) [Fact p.Prime] (m : ℕ) :
    monomialPoly p m = Polynomial.X ^ m := rfl

/-- The monomial self-map $x \mapsto x^m$ on $\mathbb{Z}_p$. -/
noncomputable def monomialMap (p : ℕ) [Fact p.Prime] (m : ℕ) : ℤ_[p] → ℤ_[p] :=
  fun x ↦ x ^ m

lemma monomialMap_def (p : ℕ) [Fact p.Prime] (m : ℕ) :
    monomialMap p m = fun x ↦ x ^ m := rfl

@[simp, grind =]
lemma monomialMap_apply {p : ℕ} [Fact p.Prime] (m : ℕ) (x : ℤ_[p]) :
    monomialMap p m x = x ^ m := rfl

@[simp]
theorem eval_monomialPoly_apply {p : ℕ} [Fact p.Prime] (m : ℕ) (x : ℤ_[p]) :
    (monomialPoly p m).eval x = monomialMap p m x := by
  simp [monomialPoly_def]

theorem eval_monomialPoly {p : ℕ} [Fact p.Prime] (m : ℕ) :
    (fun x ↦ (monomialPoly p m).eval x) = monomialMap p m := by
  funext x; exact eval_monomialPoly_apply m x

/-- The monomial self-map `monomialMap p m` is continuous on $\mathbb{Z}_p$. -/
theorem continuous_monomialMap (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Continuous (monomialMap p m) := continuous_pow m

/-- The $n$-th iterate of $x \mapsto x^m$ on $\mathbb{Z}_p$ is $x \mapsto x^{m^n}$. -/
@[simp]
theorem monomialMap_iterate {p : ℕ} [Fact p.Prime] (m n : ℕ) (x : ℤ_[p]) :
    (monomialMap p m)^[n] x = x ^ (m ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, monomialMap_apply, ← pow_mul, pow_succ]

/-- Formal derivative of `monomialPoly p m`: $(X^m)' = m X^{m - 1}$. -/
theorem derivative_monomialPoly (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (monomialPoly p m).derivative = (m : ℤ_[p][X]) * Polynomial.X ^ (m - 1) := by
  rw [monomialPoly_def, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]

@[simp]
theorem eval_derivative_monomialPoly {p : ℕ} [Fact p.Prime] (m : ℕ) (x : ℤ_[p]) :
    (monomialPoly p m).derivative.eval x = (m : ℤ_[p]) * x ^ (m - 1) := by
  rw [derivative_monomialPoly]; simp

/-- For every prime $p$ and every exponent $m \ge 2$, the monomial map $x \mapsto x^m$ on
$\mathbb{Z}_p$ fixes $0 \in p \mathbb{Z}_p$, and the clopen ball $p \mathbb{Z}_p$ lies in the
attracting basin of $\{0\}$. -/
theorem prop_pZp_attracting_basin (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) :
    0 ∈ padicBall p 0 1 ∧
      IsClopen (padicBall p 0 1) ∧
      Function.IsFixedPt (monomialMap p m) 0 ∧
      padicBall p 0 1 ⊆ attractingBasin (monomialMap p m) {0} := by
  refine ⟨center_mem_padicBall p 0 1, isClopen_padicBall p 0 1,
    zero_pow (by omega : m ≠ 0), fun x hx ↦ ?_⟩
  rw [mem_attractingBasin_singleton_iff, tendsto_iff_norm_sub_tendsto_zero]
  have hdvd : (p : ℤ_[p]) ∣ x := by simpa using hx
  rcases hdvd with ⟨z, rfl⟩
  have hnorm_le : ‖(p : ℤ_[p]) * z‖ ≤ ‖(p : ℤ_[p])‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one z)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (PadicInt.norm_p_lt_one (p := p)))
  rw [sub_zero, monomialMap_iterate, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le (m ^ n)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (PadicInt.norm_p_lt_one (p := p)).le
      (Nat.lt_pow_self (by omega : 1 < m)).le)

end MonomialMaps

end Papers.arxiv_1909_05605
