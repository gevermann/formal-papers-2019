module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Long Peng, Ze-Qiong Zhang, Junyuan
   Yang, Zhen Jin, "An SIS epidemic model with vaccination in a dynamical contact network of
   mobile individuals with heterogeneous spatial constraints", arXiv:1902.06393 (v1),
   https://arxiv.org/abs/1902.06393, DOI: https://doi.org/10.1016/j.cnsns.2019.02.004. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for the Heterogeneous-Radius SIS Epidemic Model with Vaccination

This module formalizes the mathematical setup of the spatial contact network and the
susceptible-infected-vaccinated (SIS with vaccination) ODE model with heterogeneous interaction
radii from `arXiv:1902.06393v1` (Section 2 and Section 3).

## Main declarations

* `Papers.arxiv_1902_06393.hasDirectedContact`, `inDegree`, `outDegree`: directed contact network
  induced by heterogeneous susceptibility radii on planar agent positions (Section 2.1).
* `Papers.arxiv_1902_06393.ModelParams`: model parameters `(r, P, β, lam, φ, ρ, θ₀, α)` for `m`
  distinct interaction radius classes.
* `Papers.arxiv_1902_06393.ModelParams.vaccRate`: radius-dependent vaccination rate `θ(r_j)`
  (Eq. `(1)` / `\label{func0}`).
* `Papers.arxiv_1902_06393.ModelParams.basicReprodNum`: basic reproduction number `R₀`
  (Eq. `(9)` / `\label{func9}`).
* `Papers.arxiv_1902_06393.fullDiscreteContagionField`, `fullSystemField`, `reducedSystemField`:
  the full `3m`-dimensional ODE systems and the `2m`-dimensional
  reduced ODE system.
* `Papers.arxiv_1902_06393.initialSimplex`, `feasibleRegion`, `positiveInfectedRegion`,
  `extinctionBoundary`, `dfePoint`: invariant regions and the
  disease-free equilibrium `E₀`.

## Source correspondence

* Section 2.1: planar Euclidean distance, directed neighbor relation, and
  in-degree / out-degree definitions.
* Section 2.2: vaccination
  rate `θ(r)`, full `3m`-dimensional ODE systems, and initial simplex conditions.
* Section 3 (`\label{section3}`, Remarks 1–2): reduced `2m`-dimensional ODE system, feasible
  region `Γ`, disease-free equilibrium `E₀`, total infected density `I`, and basic reproduction
  number `R₀`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_1902_06393

open Finset Real

/-! ### 1. Directed Contact Network of Mobile Individuals (Section 2.1) -/

public section

/-- Euclidean distance between two planar positions `(x₁, y₁)` and `(x₂, y₂)` in `ℝ × ℝ`
(Section 2.1). -/
noncomputable def planarDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

theorem planarDist_def (p q : ℝ × ℝ) :
    planarDist p q = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by rfl

lemma planarDist_nonneg (p q : ℝ × ℝ) : 0 ≤ planarDist p q :=
  Real.sqrt_nonneg _

lemma planarDist_symm (p q : ℝ × ℝ) : planarDist p q = planarDist q p := by
  simp only [planarDist_def]
  congr 1
  ring

/-- Directed contact predicate in Section 2.1: individual `j` is an effective neighbor of
individual `i` (`j → i`) iff `j ≠ i` and `planarDist (pos i) (pos j) ≤ rad i`. -/
def hasDirectedContact {N : ℕ} (pos : Fin N → ℝ × ℝ) (rad : Fin N → ℝ) (i j : Fin N) : Prop :=
  j ≠ i ∧ planarDist (pos i) (pos j) ≤ rad i

theorem hasDirectedContact_def {N : ℕ} (pos : Fin N → ℝ × ℝ) (rad : Fin N → ℝ) (i j : Fin N) :
    hasDirectedContact pos rad i j = (j ≠ i ∧ planarDist (pos i) (pos j) ≤ rad i) := by rfl

/-- In-degree `k_in(i)` of node `i` in the directed contact network: number of other nodes `j ≠ i`
falling within node `i`'s interaction radius `rad i` (Section 2.1). -/
noncomputable def inDegree {N : ℕ} (pos : Fin N → ℝ × ℝ) (rad : Fin N → ℝ) (i : Fin N) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j ↦ hasDirectedContact pos rad i j)).card

/-- Out-degree `k_out(i)` of node `i` in the directed contact network: number of other nodes `j ≠ i`
whose interaction circle contains node `i` (Section 2.1). -/
noncomputable def outDegree {N : ℕ} (pos : Fin N → ℝ × ℝ) (rad : Fin N → ℝ) (i : Fin N) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j ↦ hasDirectedContact pos rad j i)).card

/-- Handshaking identity for the directed spatial contact network: the sum of in-degrees equals
the sum of out-degrees. -/
theorem sum_inDegree_eq_sum_outDegree {N : ℕ} (pos : Fin N → ℝ × ℝ) (rad : Fin N → ℝ) :
    ∑ i : Fin N, inDegree pos rad i = ∑ i : Fin N, outDegree pos rad i := by
  classical
  simp only [inDegree, outDegree, Finset.card_filter]
  exact Finset.sum_comm

/-! ### 2. Epidemiological and Heterogeneous Radius Parameters (Section 2.2) -/

/-- Standing parameters for the heterogeneous-radius SIS epidemic model with vaccination across
`m` distinct interaction radius classes (`arXiv:1902.06393v1`, Sections 2–3). -/
@[ext]
structure ModelParams (m : ℕ) where
  /-- Effective interaction radius `r_j > 0` of radius class `j`. -/
  r : Fin m → ℝ
  /-- Preassigned probability `P(r_j) > 0` of radius class `j`. -/
  P : Fin m → ℝ
  /-- Per-contact disease transmission rate `β > 0`. -/
  β : ℝ
  /-- Recovery rate `λ > 0` of infected individuals. -/
  lam : ℝ
  /-- Resusceptibility (waning-immunity) rate `φ > 0` of vaccinated individuals. -/
  φ : ℝ
  /-- Spatial population density `ρ = N / D² > 0`. -/
  ρ : ℝ
  /-- Baseline vaccination rate `0 < θ₀ < 1`. -/
  θ₀ : ℝ
  /-- Vaccination heterogeneity exponent `α ∈ ℝ`. -/
  α : ℝ
  /-- Every interaction radius `r_j` is strictly positive. -/
  r_pos : ∀ j, 0 < r j
  /-- Every radius class `j` has strictly positive proportion `P(r_j) > 0`. -/
  P_pos : ∀ j, 0 < P j
  /-- The radius distribution `P` sums to `1`. -/
  P_sum : ∑ j, P j = 1
  /-- Transmission rate `β` is strictly positive. -/
  β_pos : 0 < β
  /-- Recovery rate `λ` is strictly positive. -/
  lam_pos : 0 < lam
  /-- Resusceptibility rate `φ` is strictly positive. -/
  φ_pos : 0 < φ
  /-- Population density `ρ` is strictly positive. -/
  ρ_pos : 0 < ρ
  /-- Baseline vaccination rate `θ₀` is strictly positive. -/
  θ₀_pos : 0 < θ₀
  /-- Baseline vaccination rate `θ₀` is strictly less than `1`. -/
  θ₀_lt_one : θ₀ < 1

namespace ModelParams

variable {m : ℕ} (p : ModelParams m)

/-- Radius-dependent vaccination rate `θ(r_j) = θ₀ P(r_j) r_j^α / ∑_k P(r_k) r_k^α`
(Eq. `\label{func0}`). -/
noncomputable def vaccRate (j : Fin m) : ℝ :=
  p.θ₀ * (p.P j * (p.r j) ^ p.α) / ∑ k, p.P k * (p.r k) ^ p.α

theorem vaccRate_def (j : Fin m) :
    p.vaccRate j = p.θ₀ * (p.P j * (p.r j) ^ p.α) / ∑ k, p.P k * (p.r k) ^ p.α := by rfl

lemma vaccWeightSum_pos [NeZero m] : 0 < ∑ k, p.P k * (p.r k) ^ p.α :=
  Finset.sum_pos (fun k _ ↦ mul_pos (p.P_pos k) (Real.rpow_pos_of_pos (p.r_pos k) p.α))
    Finset.univ_nonempty

lemma vaccRate_pos [NeZero m] (j : Fin m) : 0 < p.vaccRate j := by
  rw [vaccRate_def]
  exact div_pos (mul_pos p.θ₀_pos (mul_pos (p.P_pos j) (Real.rpow_pos_of_pos (p.r_pos j) p.α)))
    p.vaccWeightSum_pos

lemma vaccRate_le_θ₀ [NeZero m] (j : Fin m) : p.vaccRate j ≤ p.θ₀ := by
  rw [vaccRate_def, div_le_iff₀ p.vaccWeightSum_pos]
  have hle : p.P j * (p.r j) ^ p.α ≤ ∑ k, p.P k * (p.r k) ^ p.α :=
    Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (p.P_pos k).le (Real.rpow_nonneg (p.r_pos k).le p.α))
      (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_left hle p.θ₀_pos.le

lemma vaccRate_lt_one [NeZero m] (j : Fin m) : p.vaccRate j < 1 :=
  (p.vaccRate_le_θ₀ j).trans_lt p.θ₀_lt_one

lemma φ_add_vaccRate_pos [NeZero m] (j : Fin m) : 0 < p.φ + p.vaccRate j :=
  add_pos p.φ_pos (p.vaccRate_pos j)

/-- When all classes share a common radius `r₀`, the vaccination rate simplifies to `θ₀ P(r_j)`. -/
theorem vaccRate_eq_θ₀_mul_P_of_const_radius {r₀ : ℝ} (hr : ∀ j, p.r j = r₀)
    (j : Fin m) : p.vaccRate j = p.θ₀ * p.P j := by
  rw [vaccRate_def]
  have hsum : ∑ k, p.P k * (p.r k) ^ p.α = r₀ ^ p.α := by
    calc ∑ k, p.P k * (p.r k) ^ p.α
      _ = ∑ k, p.P k * r₀ ^ p.α := Finset.sum_congr rfl fun k _ ↦ by rw [hr k]
      _ = (∑ k, p.P k) * r₀ ^ p.α := (Finset.sum_mul _ _ _).symm
      _ = r₀ ^ p.α := by rw [p.P_sum, one_mul]
  rw [hr j, hsum]
  have hr₀ : r₀ ^ p.α ≠ 0 := (hr j ▸ Real.rpow_pos_of_pos (p.r_pos j) p.α).ne'
  field_simp [hr₀]

/-- For a Kronecker-delta radius distribution (`m = 1`), the vaccination rate equals `θ₀`
(Remark 2 and Section 6). -/
theorem vaccRate_eq_θ₀_of_unique [Unique (Fin m)] (j : Fin m) : p.vaccRate j = p.θ₀ := by
  have h := p.vaccRate_eq_θ₀_mul_P_of_const_radius
    (r₀ := p.r j) (fun k ↦ congrArg p.r (Subsingleton.elim k j)) j
  have hP : p.P j = 1 := by
    have := p.P_sum
    rw [Fintype.sum_unique] at this
    exact (congrArg p.P (Subsingleton.elim j _)).trans this
  rw [h, hP, mul_one]

/-- Basic reproduction number parameterized by an arbitrary vaccination rate schedule
`θ : Fin m → ℝ`: `R₀(θ) = (β φ ρ π / λ) ∑_{j=1}^m P(r_j) r_j² / (φ + θ_j)`. -/
noncomputable def basicReprodNumWith (θ : Fin m → ℝ) : ℝ :=
  (p.β * p.φ * p.ρ * Real.pi / p.lam) * ∑ j, p.P j * ((p.r j) ^ 2 / (p.φ + θ j))

theorem basicReprodNumWith_def (θ : Fin m → ℝ) :
    p.basicReprodNumWith θ =
      (p.β * p.φ * p.ρ * Real.pi / p.lam) * ∑ j, p.P j * ((p.r j) ^ 2 / (p.φ + θ j)) := by
  rfl

/-- Basic reproduction number `R₀ = (β φ ρ π / λ) ∑_{j=1}^m P(r_j) r_j² / (φ + θ(r_j))`
(Eq. `\label{func9}`). -/
noncomputable def basicReprodNum : ℝ :=
  p.basicReprodNumWith p.vaccRate

theorem basicReprodNum_eq_basicReprodNumWith :
    p.basicReprodNum = p.basicReprodNumWith p.vaccRate := by rfl

theorem basicReprodNum_def :
    p.basicReprodNum =
      (p.β * p.φ * p.ρ * Real.pi / p.lam) * ∑ j, p.P j * ((p.r j) ^ 2 / (p.φ + p.vaccRate j)) := by
  rfl

lemma basicReprodNum_pos [NeZero m] : 0 < p.basicReprodNum := by
  rw [basicReprodNum_def]
  have hnum : 0 < p.β * p.φ * p.ρ * Real.pi :=
    mul_pos (mul_pos (mul_pos p.β_pos p.φ_pos) p.ρ_pos) Real.pi_pos
  refine mul_pos (div_pos hnum p.lam_pos) ?_
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  exact mul_pos (p.P_pos j) (div_pos (sq_pos_of_pos (p.r_pos j)) (p.φ_add_vaccRate_pos j))

/-- Epidemiological seed-infection interpretation of `R₀` when `ρ = N / D²` (Remark 1,
Section 3). -/
theorem basicReprodNum_eq_seed_infections {N D : ℝ} (hD : D ≠ 0) (hρ : p.ρ = N / D ^ 2) :
    p.basicReprodNum =
      (p.β / p.lam) * ∑ j, p.P j * (N * (p.φ / (p.φ + p.vaccRate j))) *
        (Real.pi * (p.r j) ^ 2 / D ^ 2) := by
  rw [basicReprodNum_def, hρ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [p.lam_pos.ne', hD]

/-- Under a random (uniform) vaccination scheme `θ(r) ≡ θ₀`, `R₀` is proportional to the second
moment `⟨r²⟩ = ∑_j P(r_j) r_j²` for every `m ≥ 1` (Remark 2, Section 3). -/
theorem basicReprodNumWith_const_vacc :
    p.basicReprodNumWith (fun _ ↦ p.θ₀) =
      (p.β * p.φ * p.ρ * Real.pi / (p.lam * (p.φ + p.θ₀))) * ∑ j, p.P j * (p.r j) ^ 2 := by
  rw [basicReprodNumWith_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : p.φ + p.θ₀ ≠ 0 := (add_pos p.φ_pos p.θ₀_pos).ne'
  field_simp [p.lam_pos.ne', hne]

/-- In the no-vaccination limit `θ ≡ 0`, the basic reproduction number reduces to the SIS
threshold `R₀ = (β ρ π / λ) ⟨r²⟩` (Remark 2, Section 3). -/
theorem basicReprodNumWith_zero_vacc :
    p.basicReprodNumWith (fun _ ↦ 0) =
      (p.β * p.ρ * Real.pi / p.lam) * ∑ j, p.P j * (p.r j) ^ 2 := by
  rw [basicReprodNumWith_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_zero]
  field_simp [p.lam_pos.ne', p.φ_pos.ne']

/-- For a Kronecker-delta radius distribution (`m = 1`), `p.basicReprodNum` matches the uniform
vaccination formula `R₀ = (β φ ρ π / (λ(φ + θ₀))) ∑_j P(r_j) r_j²` (Remark 2, Section 3). -/
theorem basicReprodNum_of_unique [Unique (Fin m)] :
    p.basicReprodNum =
      (p.β * p.φ * p.ρ * Real.pi / (p.lam * (p.φ + p.θ₀))) * ∑ j, p.P j * (p.r j) ^ 2 := by
  rw [basicReprodNum_eq_basicReprodNumWith,
    show p.vaccRate = fun _ ↦ p.θ₀ from funext p.vaccRate_eq_θ₀_of_unique]
  exact p.basicReprodNumWith_const_vacc

/-! ### 3. State Spaces and ODE Vector Fields (Sections 2.2 & 3) -/

/-- State space `ℝ^{3m}` for the full `(s, i, v)` compartment variables across `m` radius
classes. -/
abbrev FullState (m : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin m ⊕ Fin m)

/-- Susceptible coordinate `s(r_j)` of a full state `x : FullState m`. -/
@[expose] noncomputable def sComp {m : ℕ} (x : FullState m) (j : Fin m) : ℝ :=
  x (Sum.inl j)

/-- Infected coordinate `i(r_j)` of a full state `x : FullState m`. -/
@[expose] noncomputable def iComp {m : ℕ} (x : FullState m) (j : Fin m) : ℝ :=
  x (Sum.inr (Sum.inl j))

/-- Vaccinated coordinate `v(r_j)` of a full state `x : FullState m`. -/
@[expose] noncomputable def vComp {m : ℕ} (x : FullState m) (j : Fin m) : ℝ :=
  x (Sum.inr (Sum.inr j))

lemma sComp_apply {m : ℕ} (x : FullState m) (j : Fin m) : sComp x j = x (Sum.inl j) := by rfl

lemma iComp_apply {m : ℕ} (x : FullState m) (j : Fin m) :
    iComp x j = x (Sum.inr (Sum.inl j)) := by rfl

lemma vComp_apply {m : ℕ} (x : FullState m) (j : Fin m) :
    vComp x j = x (Sum.inr (Sum.inr j)) := by rfl

/-- Total infected fraction `I = ∑_{j=1}^m P(r_j) i(r_j)` on `FullState m` (Eq. `\label{func7}`). -/
noncomputable def fullTotalInfected (x : FullState m) : ℝ :=
  ∑ j, p.P j * iComp x j

theorem fullTotalInfected_def (x : FullState m) :
    p.fullTotalInfected x = ∑ j, p.P j * iComp x j := by rfl

/-- Nonlinear discrete-contagion full `3m`-dimensional vector field (Eq. `\label{func1}`), valid
for `0 < β < 1`. -/
noncomputable def fullDiscreteContagionField (x : FullState m) : FullState m :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl j =>
        p.lam * iComp x j + p.φ * vComp x j - sComp x j * p.vaccRate j -
          sComp x j * (1 - (1 - p.β) ^ (p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected x))
    | Sum.inr (Sum.inl j) =>
        -p.lam * iComp x j +
          sComp x j * (1 - (1 - p.β) ^ (p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected x))
    | Sum.inr (Sum.inr j) =>
        p.vaccRate j * sComp x j - p.φ * vComp x j

/-- Every radius class `j` in the discrete-contagion system satisfies
conservation of total compartment derivative `ds_j/dt + di_j/dt + dv_j/dt = 0`. -/
theorem sum_fullDiscreteContagionField_eq_zero (x : FullState m) (j : Fin m) :
    sComp (p.fullDiscreteContagionField x) j + iComp (p.fullDiscreteContagionField x) j +
      vComp (p.fullDiscreteContagionField x) j = 0 := by
  change (p.lam * iComp x j + p.φ * vComp x j - sComp x j * p.vaccRate j -
      sComp x j * (1 - (1 - p.β) ^ (p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected x))) +
    (-p.lam * iComp x j +
      sComp x j * (1 - (1 - p.β) ^ (p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected x))) +
    (p.vaccRate j * sComp x j - p.φ * vComp x j) = 0
  ring

/-- Linearized-contagion full `3m`-dimensional ODE vector field (Eq. `\label{func2}`). -/
noncomputable def fullSystemField (x : FullState m) : FullState m :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl j =>
        p.lam * iComp x j - sComp x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected x +
          p.φ * vComp x j - sComp x j * p.vaccRate j
    | Sum.inr (Sum.inl j) =>
        -p.lam * iComp x j + sComp x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected x
    | Sum.inr (Sum.inr j) =>
        sComp x j * p.vaccRate j - p.φ * vComp x j

@[simp]
lemma fullSystemField_sComp (x : FullState m) (j : Fin m) :
    sComp (p.fullSystemField x) j =
      p.lam * iComp x j - sComp x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected x +
        p.φ * vComp x j - sComp x j * p.vaccRate j := by rfl

@[simp]
lemma fullSystemField_iComp (x : FullState m) (j : Fin m) :
    iComp (p.fullSystemField x) j =
      -p.lam * iComp x j +
        sComp x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected x := by rfl

@[simp]
lemma fullSystemField_vComp (x : FullState m) (j : Fin m) :
    vComp (p.fullSystemField x) j = sComp x j * p.vaccRate j - p.φ * vComp x j := by rfl

/-- Initial condition simplex: `0 ≤ s_j, i_j, v_j ≤ 1` and `s_j + i_j + v_j = 1`
for every `j`. -/
@[expose] def initialSimplex (m : ℕ) : Set (FullState m) :=
  {x | ∀ j : Fin m,
    0 ≤ sComp x j ∧ sComp x j ≤ 1 ∧
    0 ≤ iComp x j ∧ iComp x j ≤ 1 ∧
    0 ≤ vComp x j ∧ vComp x j ≤ 1 ∧
    sComp x j + iComp x j + vComp x j = 1}

theorem mem_initialSimplex_iff {m : ℕ} {x : FullState m} :
    x ∈ initialSimplex m ↔ ∀ j : Fin m,
      0 ≤ sComp x j ∧ sComp x j ≤ 1 ∧
      0 ≤ iComp x j ∧ iComp x j ≤ 1 ∧
      0 ≤ vComp x j ∧ vComp x j ≤ 1 ∧
      sComp x j + iComp x j + vComp x j = 1 := Iff.rfl

/-- State space `ℝ^{2m}` for the reduced `(s, i)` compartment variables after eliminating
`v_j = 1 - s_j - i_j` (Section 3). -/
abbrev ReducedState (m : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin m)

/-- Susceptible coordinate `s(r_j)` of a reduced state `x : ReducedState m`. -/
@[expose] noncomputable def redS {m : ℕ} (x : ReducedState m) (j : Fin m) : ℝ :=
  x (Sum.inl j)

/-- Infected coordinate `i(r_j)` of a reduced state `x : ReducedState m`. -/
@[expose] noncomputable def redI {m : ℕ} (x : ReducedState m) (j : Fin m) : ℝ :=
  x (Sum.inr j)

lemma redS_apply {m : ℕ} (x : ReducedState m) (j : Fin m) : redS x j = x (Sum.inl j) := by rfl

lemma redI_apply {m : ℕ} (x : ReducedState m) (j : Fin m) : redI x j = x (Sum.inr j) := by rfl

/-- Constructor for `ReducedState m` from coordinate functions `s i : Fin m → ℝ`. -/
@[expose] noncomputable def mkReducedState {m : ℕ} (s i : Fin m → ℝ) : ReducedState m :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl j => s j
    | Sum.inr j => i j

@[simp]
lemma redS_mkReducedState {m : ℕ} (s i : Fin m → ℝ) (j : Fin m) :
    redS (mkReducedState s i) j = s j := by rfl

@[simp]
lemma redI_mkReducedState {m : ℕ} (s i : Fin m → ℝ) (j : Fin m) :
    redI (mkReducedState s i) j = i j := by rfl

/-- Total infected fraction `I = ∑_{j=1}^m P(r_j) i(r_j)` on `ReducedState m`
(Eq. `\label{func7}`). -/
noncomputable def totalInfected (x : ReducedState m) : ℝ :=
  ∑ j, p.P j * redI x j

theorem totalInfected_def (x : ReducedState m) :
    p.totalInfected x = ∑ j, p.P j * redI x j := by rfl

/-- Reduced `2m`-dimensional ODE vector field (Eq. `\label{func4}`). -/
noncomputable def reducedSystemField (x : ReducedState m) : ReducedState m :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl j =>
        p.lam * redI x j - redS x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x -
          redS x j * p.vaccRate j + p.φ * (1 - redS x j - redI x j)
    | Sum.inr j =>
        -p.lam * redI x j +
          redS x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x

@[simp]
lemma reducedSystemField_redS (x : ReducedState m) (j : Fin m) :
    redS (p.reducedSystemField x) j =
      p.lam * redI x j - redS x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x -
        redS x j * p.vaccRate j + p.φ * (1 - redS x j - redI x j) := by rfl

@[simp]
lemma reducedSystemField_redI (x : ReducedState m) (j : Fin m) :
    redI (p.reducedSystemField x) j =
      -p.lam * redI x j +
        redS x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x := by rfl

/-- Predicate that `x : ℝ → ReducedState m` is a forward solution on `[0, ∞)` of the reduced
system. -/
@[expose] def IsReducedSolution (x : ℝ → ReducedState m) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (p.reducedSystemField (x t)) t

theorem isReducedSolution_iff {x : ℝ → ReducedState m} :
    p.IsReducedSolution x ↔ ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (p.reducedSystemField (x t)) t :=
  Iff.rfl

/-- Equilibrium predicate for the reduced system. -/
@[expose] def IsReducedEquilibrium (x : ReducedState m) : Prop :=
  p.reducedSystemField x = 0

theorem isReducedEquilibrium_iff {x : ReducedState m} :
    p.IsReducedEquilibrium x ↔ p.reducedSystemField x = 0 := Iff.rfl

/-- Feasible region `Γ ⊂ ℝ^{2m}` for the reduced system (Eq. `\label{func4b}`). -/
@[expose] def feasibleRegion (m : ℕ) : Set (ReducedState m) :=
  {x | ∀ j : Fin m, 0 ≤ redS x j ∧ redS x j ≤ 1 ∧ 0 ≤ redI x j ∧ redI x j ≤ 1 ∧
    0 ≤ redS x j + redI x j ∧ redS x j + redI x j ≤ 1}

theorem mem_feasibleRegion_iff {m : ℕ} {x : ReducedState m} :
    x ∈ feasibleRegion m ↔ ∀ j : Fin m,
      0 ≤ redS x j ∧ redS x j ≤ 1 ∧ 0 ≤ redI x j ∧ redI x j ≤ 1 ∧
      0 ≤ redS x j + redI x j ∧ redS x j + redI x j ≤ 1 := Iff.rfl

/-- Positive-infection interior/stratum `Γ* = {x ∈ Γ | I(x) > 0}` (Section 5). -/
@[expose] def positiveInfectedRegion : Set (ReducedState m) :=
  {x ∈ feasibleRegion m | 0 < p.totalInfected x}

theorem mem_positiveInfectedRegion_iff {x : ReducedState m} :
    x ∈ p.positiveInfectedRegion ↔ x ∈ feasibleRegion m ∧ 0 < p.totalInfected x := Iff.rfl

/-- Disease-free boundary `∂Γ* = Γ \ Γ* = {x ∈ Γ | I(x) = 0}` (Section 5). -/
@[expose] def extinctionBoundary : Set (ReducedState m) :=
  feasibleRegion m \ p.positiveInfectedRegion

/-- Disease-free equilibrium `E₀ = (φ / (φ + θ(r_j)), 0)_{j=1}^m` (Eq. `\label{func5}`). -/
noncomputable def dfePoint : ReducedState m :=
  mkReducedState (fun j ↦ p.φ / (p.φ + p.vaccRate j)) (fun _ ↦ 0)

@[simp]
lemma redS_dfePoint (j : Fin m) : redS p.dfePoint j = p.φ / (p.φ + p.vaccRate j) := by rfl

@[simp]
lemma redI_dfePoint (j : Fin m) : redI p.dfePoint j = 0 := by rfl

@[simp]
lemma totalInfected_dfePoint : p.totalInfected p.dfePoint = 0 := by
  rw [totalInfected_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [redI_dfePoint, mul_zero]

end ModelParams

end

end Papers.arxiv_1902_06393
