module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Stefanie Jegelka, "Optimal
   approximation for unconstrained non-submodular minimization", arXiv:1905.12145 (v4),
   https://arxiv.org/abs/1905.12145. Original paper copyright (c) 2019-2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1905_12145.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured Sparse Learning Applications

This module formalizes the structured sparse learning results from Section 4.1
(`applications.tex:5-93`, `experiments.tex:59-60`) and Appendix C.1 (`appendix.tex:227-295`) of El
Halabi and Jegelka (`arXiv:1905.12145 (v4)`), under standard Lean axioms.

## Main declarations

* `vecSupport`, `IsRSCOn`, `IsRSMOn`, `sparsePairSet`, `IsSparsityRSC`, `IsSparsityRSM`,
  `supportLossGain`: support, restricted strong convexity / smoothness, and support-gain set
  function definitions (`appendix.tex:235-240`, `applications.tex:21-28`).
* `lem_ls_marginals`, `lem_ls_marginals_singleton`, `lem_ls_marginals_counterexample`: repaired
  marginal-gain bounds for `supportLossGain` (Lemma 2, `appendix.tex:249-252`) and a smooth
  convex counterexample to the prose `ν_{|A|, |B|}` smoothness hypothesis.
* `lem_dense_opt_supp`: full-support almost-everywhere property of the minimizer of
  `x ↦ L x - ⟪z, x⟫_ℝ` (Lemma 3, `appendix.tex:256-277`).
* `prop_ls_wdr_mod_on`, `prop_ls_wdr_mod`, `prop_ls_wdr_mod_sanity_fin2`: almost-everywhere weak
  DR-modularity of `supportLossGain` (Proposition 8, `appendix.tex:280-295`; Proposition 5,
  `applications.tex:40-48`) and a concrete coupled `Fin 2` quadratic sanity check.
* `rangeCost`, `rangeCost_isWeaklyDRSubmodular`, `expensiveFeatureCost`,
  `expensiveFeatureCost_isWeaklyDRSubmodular`: non-submodular structured sparsity regularizer
  examples (`applications.tex:71-93`, `experiments.tex:59-60`).

## Source correspondence

* `applications.tex:9-11, 21-28` (Equations (3)–(4)): `supportLossGain`.
* `appendix.tex:235-240` (Definition 3): `IsRSCOn`, `IsRSMOn`, `sparsePairSet`, `IsSparsityRSC`,
  `IsSparsityRSM`.
* `appendix.tex:249-252` (Lemma 2): `lem_ls_marginals`, `lem_ls_marginals_singleton`, and
  `lem_ls_marginals_counterexample`.
* `appendix.tex:256-277` (Lemma 3): `lem_dense_opt_supp`.
* `appendix.tex:280-295` (Proposition 8): `prop_ls_wdr_mod_on`.
* `applications.tex:40-48` (Proposition 5): `prop_ls_wdr_mod`, `prop_ls_wdr_mod_sanity_fin2`.
* `applications.tex:71-93`, `experiments.tex:59-60`: `rangeCost`, `rangeCost_isWeaklyDRSubmodular`,
  `expensiveFeatureCost`, `expensiveFeatureCost_isWeaklyDRSubmodular`.
-/

public section

namespace Papers.arxiv_1905_12145

open scoped InnerProductSpace MeasureTheory

section RSCRSMDefs

variable {V : Type*} [Fintype V]

/-- Support of a Euclidean vector `x : EuclideanSpace ℝ V` as a `Finset V`. -/
noncomputable def vecSupport (x : EuclideanSpace ℝ V) : Finset V :=
  let _ := Classical.propDecidable
  Finset.univ.filter (fun i ↦ x i ≠ 0)

@[simp]
theorem mem_vecSupport_iff (x : EuclideanSpace ℝ V) (i : V) :
    i ∈ vecSupport x ↔ x i ≠ 0 := by
  dsimp only [vecSupport]
  simp

theorem vecSupport_subset_iff (x : EuclideanSpace ℝ V) (S : Finset V) :
    vecSupport x ⊆ S ↔ ∀ i, i ∉ S → x i = 0 := by
  constructor
  · intro h i hi; by_contra hne; exact hi (h ((mem_vecSupport_iff x i).mpr hne))
  · intro h i hi; by_contra hiS; exact (mem_vecSupport_iff x i).mp hi (h i hiS)

@[simp]
theorem vecSupport_zero : vecSupport (0 : EuclideanSpace ℝ V) = ∅ := by
  ext i; simp

/-- Restricted strong convexity (`μ`-RSC) of `ℓ` with gradient `g` on a set of pairs `Ω`. -/
def IsRSCOn (ℓ : EuclideanSpace ℝ V → ℝ) (g : EuclideanSpace ℝ V → EuclideanSpace ℝ V)
    (μ : ℝ) (Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)) : Prop :=
  ∀ p ∈ Ω, (μ / 2) * ‖p.1 - p.2‖ ^ 2 ≤ ℓ p.2 - ℓ p.1 - ⟪g p.1, p.2 - p.1⟫_ℝ

theorem isRSCOn_def (ℓ : EuclideanSpace ℝ V → ℝ) (g : EuclideanSpace ℝ V → EuclideanSpace ℝ V)
    (μ : ℝ) (Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)) :
    IsRSCOn ℓ g μ Ω ↔
      ∀ p ∈ Ω, (μ / 2) * ‖p.1 - p.2‖ ^ 2 ≤ ℓ p.2 - ℓ p.1 - ⟪g p.1, p.2 - p.1⟫_ℝ :=
  Iff.rfl

@[simp]
theorem isRSCOn_iff {ℓ : EuclideanSpace ℝ V → ℝ} {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    {μ : ℝ} {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} :
    IsRSCOn ℓ g μ Ω ↔
      ∀ p ∈ Ω, (μ / 2) * ‖p.1 - p.2‖ ^ 2 ≤ ℓ p.2 - ℓ p.1 - ⟪g p.1, p.2 - p.1⟫_ℝ :=
  Iff.rfl

/-- Restricted smoothness (`ν`-RSM) of `ℓ` with gradient `g` on a set of pairs `Ω`. -/
def IsRSMOn (ℓ : EuclideanSpace ℝ V → ℝ) (g : EuclideanSpace ℝ V → EuclideanSpace ℝ V)
    (ν : ℝ) (Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)) : Prop :=
  ∀ p ∈ Ω, ℓ p.2 - ℓ p.1 - ⟪g p.1, p.2 - p.1⟫_ℝ ≤ (ν / 2) * ‖p.1 - p.2‖ ^ 2

theorem isRSMOn_def (ℓ : EuclideanSpace ℝ V → ℝ) (g : EuclideanSpace ℝ V → EuclideanSpace ℝ V)
    (ν : ℝ) (Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)) :
    IsRSMOn ℓ g ν Ω ↔
      ∀ p ∈ Ω, ℓ p.2 - ℓ p.1 - ⟪g p.1, p.2 - p.1⟫_ℝ ≤ (ν / 2) * ‖p.1 - p.2‖ ^ 2 :=
  Iff.rfl

@[simp]
theorem isRSMOn_iff {ℓ : EuclideanSpace ℝ V → ℝ} {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    {ν : ℝ} {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} :
    IsRSMOn ℓ g ν Ω ↔
      ∀ p ∈ Ω, ℓ p.2 - ℓ p.1 - ⟪g p.1, p.2 - p.1⟫_ℝ ≤ (ν / 2) * ‖p.1 - p.2‖ ^ 2 :=
  Iff.rfl

/-- Pairs `(x, y)` of Euclidean vectors with `|supp(x)| ≤ k₁`, `|supp(y)| ≤ k₁`, and
`|supp(x - y)| ≤ k₂`. -/
def sparsePairSet (k₁ k₂ : ℕ) :
    Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V) :=
  {p | (vecSupport p.1).card ≤ k₁ ∧ (vecSupport p.2).card ≤ k₁ ∧
    (vecSupport (p.1 - p.2)).card ≤ k₂}

@[simp]
theorem mem_sparsePairSet_iff {k₁ k₂ : ℕ}
    {p : EuclideanSpace ℝ V × EuclideanSpace ℝ V} :
    p ∈ sparsePairSet k₁ k₂ ↔
      (vecSupport p.1).card ≤ k₁ ∧ (vecSupport p.2).card ≤ k₁ ∧
        (vecSupport (p.1 - p.2)).card ≤ k₂ :=
  Iff.rfl

/-- Sparsity-restricted strong convexity (`μ_{k₁, k₂}`-RSC). -/
def IsSparsityRSC (ℓ : EuclideanSpace ℝ V → ℝ)
    (g : EuclideanSpace ℝ V → EuclideanSpace ℝ V) (μ : ℝ) (k₁ k₂ : ℕ) : Prop :=
  IsRSCOn ℓ g μ (sparsePairSet k₁ k₂)

@[simp]
theorem isSparsityRSC_iff {ℓ : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {μ : ℝ} {k₁ k₂ : ℕ} :
    IsSparsityRSC ℓ g μ k₁ k₂ ↔ IsRSCOn ℓ g μ (sparsePairSet k₁ k₂) :=
  Iff.rfl

/-- Sparsity-restricted smoothness (`ν_{k₁, k₂}`-RSM). -/
def IsSparsityRSM (ℓ : EuclideanSpace ℝ V → ℝ)
    (g : EuclideanSpace ℝ V → EuclideanSpace ℝ V) (ν : ℝ) (k₁ k₂ : ℕ) : Prop :=
  IsRSMOn ℓ g ν (sparsePairSet k₁ k₂)

@[simp]
theorem isSparsityRSM_iff {ℓ : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {ν : ℝ} {k₁ k₂ : ℕ} :
    IsSparsityRSM ℓ g ν k₁ k₂ ↔ IsRSMOn ℓ g ν (sparsePairSet k₁ k₂) :=
  Iff.rfl

/-- Support-restricted loss-reduction set function `G^ℓ(S) = ℓ(0) - inf_{supp(x) ⊆ S} ℓ(x)`. -/
noncomputable def supportLossGain (ℓ : EuclideanSpace ℝ V → ℝ)
    (S : Finset V) : ℝ :=
  ℓ 0 - sInf (ℓ '' {x | vecSupport x ⊆ S})

theorem supportLossGain_def (ℓ : EuclideanSpace ℝ V → ℝ) (S : Finset V) :
    supportLossGain ℓ S = ℓ 0 - sInf (ℓ '' {x | vecSupport x ⊆ S}) := by
  rw [supportLossGain]

theorem supportLossGain_eq_sub_of_isMinOn {ℓ : EuclideanSpace ℝ V → ℝ}
    {S : Finset V} {xS : EuclideanSpace ℝ V} (hsupp : vecSupport xS ⊆ S)
    (hmin : ∀ x, vecSupport x ⊆ S → ℓ xS ≤ ℓ x) :
    supportLossGain ℓ S = ℓ 0 - ℓ xS := by
  rw [supportLossGain_def]
  have hinf : sInf (ℓ '' {x | vecSupport x ⊆ S}) = ℓ xS := le_antisymm
    (csInf_le ⟨ℓ xS, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩ ⟨xS, hsupp, rfl⟩)
    (le_csInf ⟨ℓ xS, ⟨xS, hsupp, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))
  rw [hinf]

@[simp]
theorem supportLossGain_empty (ℓ : EuclideanSpace ℝ V → ℝ) :
    supportLossGain ℓ ∅ = 0 := by
  have hmin : ∀ x : EuclideanSpace ℝ V, vecSupport x ⊆ ∅ → ℓ 0 ≤ ℓ x := fun x hx ↦ by
    have h0 : x = 0 := by
      ext i; exact (vecSupport_subset_iff x ∅).mp hx i (Finset.notMem_empty i)
    rw [h0]
  rw [supportLossGain_eq_sub_of_isMinOn (by simp) hmin, sub_self]

private lemma bregman_sub_inner (L : EuclideanSpace ℝ V → ℝ)
    (g : EuclideanSpace ℝ V → EuclideanSpace ℝ V) (z x y : EuclideanSpace ℝ V) :
    (L y - ⟪z, y⟫_ℝ) - (L x - ⟪z, x⟫_ℝ) - ⟪g x - z, y - x⟫_ℝ = L y - L x - ⟪g x, y - x⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring

theorem isRSCOn_sub_inner {L : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {μ : ℝ}
    {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} (hL : IsRSCOn L g μ Ω)
    (z : EuclideanSpace ℝ V) :
    IsRSCOn (fun x ↦ L x - ⟪z, x⟫_ℝ) (fun x ↦ g x - z) μ Ω := fun p hp ↦ by
  simpa only [bregman_sub_inner] using hL p hp

theorem isRSMOn_sub_inner {L : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {ν : ℝ}
    {Ω : Set (EuclideanSpace ℝ V × EuclideanSpace ℝ V)} (hL : IsRSMOn L g ν Ω)
    (z : EuclideanSpace ℝ V) :
    IsRSMOn (fun x ↦ L x - ⟪z, x⟫_ℝ) (fun x ↦ g x - z) ν Ω := fun p hp ↦ by
  simpa only [bregman_sub_inner] using hL p hp

private lemma vecSupport_sub_subset_union (x y : EuclideanSpace ℝ V) {S : Finset V}
    (hx : vecSupport x ⊆ S) (hy : vecSupport y ⊆ S) :
    vecSupport (x - y) ⊆ S := by
  rw [vecSupport_subset_iff] at hx hy ⊢
  intro i hi; simp [hx i hi, hy i hi]

private lemma stationarity_on_support {ℓ : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {A : Finset V} {xA : EuclideanSpace ℝ V}
    (hgrad : HasGradientAt ℓ (g xA) xA) (hsupp : vecSupport xA ⊆ A)
    (hmin : ∀ x, vecSupport x ⊆ A → ℓ xA ≤ ℓ x) {i : V} (hi : i ∈ A) :
    g xA i = 0 := by
  classical
  let e : EuclideanSpace ℝ V := EuclideanSpace.single i (1 : ℝ)
  let S : Set (EuclideanSpace ℝ V) := {x | vecSupport x ⊆ A}
  have hloc : IsLocalMinOn ℓ S xA := by
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff]
    exact Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ hmin x hx
  have hseg : ∀ v : EuclideanSpace ℝ V, vecSupport v ⊆ A → v ∈ posTangentConeAt S xA := fun v hv ↦
    mem_posTangentConeAt_of_segment_subset <| by
      rintro _ ⟨a, b, _, _, _, rfl⟩
      change vecSupport (a • xA + b • (xA + v)) ⊆ A
      rw [vecSupport_subset_iff]
      intro j hj
      simp [(vecSupport_subset_iff xA A).mp hsupp j hj, (vecSupport_subset_iff v A).mp hv j hj]
  have he_supp : vecSupport e ⊆ A := (vecSupport_subset_iff e A).mpr fun j hj ↦ by
    have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [e, hji]
  have hne_supp : vecSupport (-e) ⊆ A := (vecSupport_subset_iff (-e) A).mpr fun j hj ↦ by
    have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [e, hji]
  have hzero := hloc.hasFDerivWithinAt_eq_zero hgrad.hasFDerivAt.hasFDerivWithinAt
    (hseg e he_supp) (hseg (-e) hne_supp)
  simpa [InnerProductSpace.toDual_apply_apply, e, EuclideanSpace.inner_single_right] using hzero

end RSCRSMDefs

section Lemma2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Marginal-gain bounds for `supportLossGain`:
for disjoint `A, B ⊆ V`, minimizers `xA` on `A` and `xAB` on `A ∪ B`, `μ`-RSC on `(xA, xAB)`
and `ν`-RSM on pairs `(x, y)` with `supp(x) ⊆ A`, `supp(y) ⊆ A ∪ B`, and `supp(x - y) ⊆ B`,
the marginal gain `supportLossGain ℓ (A ∪ B) - supportLossGain ℓ A` is sandwiched between
`(∑ i ∈ B, (g xA i) ^ 2) / (2 * ν)` and `(∑ i ∈ B, (g xA i) ^ 2) / (2 * μ)`. -/
theorem lem_ls_marginals {ℓ : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {A B : Finset V} (hdisj : Disjoint A B)
    {xA xAB : EuclideanSpace ℝ V} (hgrad : HasGradientAt ℓ (g xA) xA)
    (hxA_supp : vecSupport xA ⊆ A) (hxA_min : ∀ x, vecSupport x ⊆ A → ℓ xA ≤ ℓ x)
    (hxAB_supp : vecSupport xAB ⊆ A ∪ B) (hxAB_min : ∀ x, vecSupport x ⊆ A ∪ B → ℓ xAB ≤ ℓ x)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hRSC : IsRSCOn ℓ g μ {(xA, xAB)})
    (hRSM : IsRSMOn ℓ g ν
      {p | vecSupport p.1 ⊆ A ∧ vecSupport p.2 ⊆ A ∪ B ∧ vecSupport (p.1 - p.2) ⊆ B}) :
    (∑ i ∈ B, (g xA i) ^ 2) / (2 * ν) ≤
        supportLossGain ℓ (A ∪ B) - supportLossGain ℓ A ∧
      supportLossGain ℓ (A ∪ B) - supportLossGain ℓ A ≤
        (∑ i ∈ B, (g xA i) ^ 2) / (2 * μ) := by
  have hgain : supportLossGain ℓ (A ∪ B) - supportLossGain ℓ A = ℓ xA - ℓ xAB := by
    rw [supportLossGain_eq_sub_of_isMinOn hxAB_supp hxAB_min,
      supportLossGain_eq_sub_of_isMinOn hxA_supp hxA_min]; ring
  rw [hgain]
  have hstat : ∀ i ∈ A, g xA i = 0 := fun i hi ↦ stationarity_on_support hgrad hxA_supp hxA_min hi
  constructor
  · let u : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (fun i : V ↦ if i ∈ B then -(1 / ν) * g xA i else 0)
    let y : EuclideanSpace ℝ V := xA + u
    have hy_supp : vecSupport y ⊆ A ∪ B := (vecSupport_subset_iff y (A ∪ B)).mpr fun i hi ↦ by
      have hiA : i ∉ A := fun h ↦ hi (Finset.mem_union_left B h)
      have hiB : i ∉ B := fun h ↦ hi (Finset.mem_union_right A h)
      simp [y, u, (vecSupport_subset_iff xA A).mp hxA_supp i hiA, hiB]
    have hdiff_supp : vecSupport (xA - y) ⊆ B :=
      (vecSupport_subset_iff (xA - y) B).mpr fun i hiB ↦ by
        change xA i - y i = 0; simp [y, u, hiB]
    have hrsm_y := hRSM (xA, y) ⟨hxA_supp, hy_supp, hdiff_supp⟩
    have hinner : ⟪g xA, y - xA⟫_ℝ = -(1 / ν) * ∑ i ∈ B, (g xA i) ^ 2 := by
      rw [show y - xA = u by simp [y], PiLp.inner_apply, Finset.mul_sum]
      calc ∑ i : V, ⟪g xA i, u i⟫_ℝ
          = ∑ i : V, if i ∈ B then -(1 / ν) * (g xA i) ^ 2 else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              by_cases hiB : i ∈ B
              · simp only [u, hiB, ↓reduceIte, RCLike.inner_apply, conj_trivial]; ring
              · simp [u, hiB]
        _ = ∑ i ∈ B, (-(1 / ν) * (g xA i) ^ 2) := by rw [← Finset.sum_filter]; simp
    have hnorm : ‖xA - y‖ ^ 2 = (1 / ν) ^ 2 * ∑ i ∈ B, (g xA i) ^ 2 := by
      rw [show xA - y = -u by simp [y], norm_neg, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      calc ∑ i : V, (u i) ^ 2
          = ∑ i : V, if i ∈ B then (1 / ν) ^ 2 * (g xA i) ^ 2 else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              by_cases hiB : i ∈ B
              · simp only [u, hiB, ↓reduceIte]; ring
              · simp [u, hiB]
        _ = ∑ i ∈ B, ((1 / ν) ^ 2 * (g xA i) ^ 2) := by rw [← Finset.sum_filter]; simp
    have hS_eq :
        -(1 / ν) * (∑ i ∈ B, (g xA i) ^ 2) + (ν / 2) * ((1 / ν) ^ 2 * ∑ i ∈ B, (g xA i) ^ 2) =
          -((∑ i ∈ B, (g xA i) ^ 2) / (2 * ν)) := by field_simp [hν.ne']; ring
    rw [hinner, hnorm] at hrsm_y
    linarith [hxAB_min y hy_supp]
  · have hrsc := hRSC (xA, xAB) (Set.mem_singleton (xA, xAB))
    have hinner : ⟪g xA, xAB - xA⟫_ℝ = ∑ i ∈ B, g xA i * xAB i := by
      rw [PiLp.inner_apply]
      have hsum : ∑ i : V, ⟪g xA i, (xAB - xA) i⟫_ℝ =
          ∑ i : V, if i ∈ B then g xA i * xAB i else 0 := Finset.sum_congr rfl fun i _ ↦ by
        by_cases hiB : i ∈ B
        · have hxAi : xA i = 0 :=
            (vecSupport_subset_iff xA A).mp hxA_supp i (Finset.disjoint_right.mp hdisj hiB)
          simp only [hiB, ↓reduceIte, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hxAi,
            sub_zero]; ring
        · simp only [hiB, ↓reduceIte, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
          by_cases hiA : i ∈ A
          · simp [hstat i hiA]
          · simp [(vecSupport_subset_iff xA A).mp hxA_supp i hiA,
              (vecSupport_subset_iff xAB (A ∪ B)).mp hxAB_supp i (by simp [hiA, hiB])]
      rw [hsum, ← Finset.sum_filter]; simp
    have hnorm_ge : ∑ i ∈ B, (xAB i) ^ 2 ≤ ‖xA - xAB‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i ∈ B, (xAB i) ^ 2
          = ∑ i ∈ B, ((xA - xAB) i) ^ 2 := Finset.sum_congr rfl fun i hiB ↦ by
            have hxAi : xA i = 0 :=
              (vecSupport_subset_iff xA A).mp hxA_supp i (Finset.disjoint_right.mp hdisj hiB)
            simp only [PiLp.sub_apply, hxAi, zero_sub, neg_sq]
        _ ≤ ∑ i : V, ((xA - xAB) i) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hquad :
        -(∑ i ∈ B, g xA i * xAB i) - (μ / 2) * ∑ i ∈ B, (xAB i) ^ 2 ≤
          (∑ i ∈ B, (g xA i) ^ 2) / (2 * μ) := by
      calc -(∑ i ∈ B, g xA i * xAB i) - (μ / 2) * ∑ i ∈ B, (xAB i) ^ 2
          = ∑ i ∈ B, (-(g xA i * xAB i) - (μ / 2) * (xAB i) ^ 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        _ ≤ ∑ i ∈ B, ((g xA i) ^ 2 / (2 * μ)) := Finset.sum_le_sum fun i _ ↦ by
            have hsq : 0 ≤ (μ / 2) * (xAB i + g xA i / μ) ^ 2 := by positivity
            have hexp : (μ / 2) * (xAB i + g xA i / μ) ^ 2 =
                (μ / 2) * (xAB i) ^ 2 + g xA i * xAB i + (g xA i) ^ 2 / (2 * μ) := by
              field_simp [hμ.ne']; ring
            linarith
        _ = (∑ i ∈ B, (g xA i) ^ 2) / (2 * μ) := by rw [← Finset.sum_div]
    rw [hinner] at hrsc
    linarith [mul_le_mul_of_nonneg_left hnorm_ge (by linarith : 0 ≤ μ / 2)]

/-- Sparsity-parameterized specialization of `lem_ls_marginals` for singleton `B = {i}`. -/
theorem lem_ls_marginals_singleton {ℓ : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {A : Finset V} {i : V} (hi : i ∉ A)
    {xA xAi : EuclideanSpace ℝ V} (hgrad : HasGradientAt ℓ (g xA) xA)
    (hxA_supp : vecSupport xA ⊆ A) (hxA_min : ∀ x, vecSupport x ⊆ A → ℓ xA ≤ ℓ x)
    (hxAi_supp : vecSupport xAi ⊆ insert i A)
    (hxAi_min : ∀ x, vecSupport x ⊆ insert i A → ℓ xAi ≤ ℓ x)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hRSC : IsSparsityRSC ℓ g μ (A.card + 1) (A.card + 1))
    (hRSM : IsSparsityRSM ℓ g ν (A.card + 1) 1) :
    (g xA i) ^ 2 / (2 * ν) ≤ marginalReturn (supportLossGain ℓ) i A ∧
      marginalReturn (supportLossGain ℓ) i A ≤ (g xA i) ^ 2 / (2 * μ) := by
  have hunion : A ∪ {i} = insert i A := by rw [Finset.union_comm, Finset.singleton_union]
  have hcard : (A ∪ {i}).card = A.card + 1 := by rw [hunion, Finset.card_insert_of_notMem hi]
  have hRSC' : IsRSCOn ℓ g μ {(xA, xAi)} := fun p hp ↦ by
    rcases Set.mem_singleton_iff.mp hp with rfl
    exact hRSC (xA, xAi) ⟨(Finset.card_le_card hxA_supp).trans (Nat.le_succ _),
      (Finset.card_le_card (hunion ▸ hxAi_supp)).trans_eq hcard,
      (Finset.card_le_card (vecSupport_sub_subset_union xA xAi
        (hxA_supp.trans Finset.subset_union_left) (hunion ▸ hxAi_supp))).trans_eq hcard⟩
  have hRSM' : IsRSMOn ℓ g ν
      {p | vecSupport p.1 ⊆ A ∧ vecSupport p.2 ⊆ A ∪ {i} ∧ vecSupport (p.1 - p.2) ⊆ {i}} :=
    fun p ⟨h1, h2, h3⟩ ↦ hRSM p ⟨(Finset.card_le_card h1).trans (Nat.le_succ _),
      (Finset.card_le_card h2).trans_eq hcard,
      (Finset.card_le_card h3).trans_eq (Finset.card_singleton i)⟩
  simpa only [Finset.sum_singleton, hunion, marginalReturn_def] using
    lem_ls_marginals (Finset.disjoint_singleton_right.mpr hi) hgrad hxA_supp hxA_min
      (hunion ▸ hxAi_supp) (fun x hx ↦ hxAi_min x (hunion ▸ hx)) hμ hν hRSC' hRSM'

private lemma card_vecSupport_ge_two_of_ne {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) : 2 ≤ (vecSupport x).card := by
  have hsub : ({0, 1} : Finset (Fin 2)) ⊆ vecSupport x := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact (mem_vecSupport_iff x 0).mpr h0
    · exact (mem_vecSupport_iff x 1).mpr h1
  exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 2)).card).trans (Finset.card_le_card hsub)

/-- Counterexample showing why assuming only `ν_{|A|, |B|}`-RSM (`IsSparsityRSM ℓ g ν |A| |B|`)
instead of `ν_{|A ∪ B|, |B|}`-RSM does not imply
`(‖[∇ℓ(x^A)]_B‖₂^2) / (2 * ν_{|A|, |B|}) ≤ G^ℓ(B | A)`.
For `a(t) = √(t^2 + 49)` and
`ℓ(x₀, x₁) = (1/2) * (x₀^2 + x₁^2) + (1/2) * (a(x₀) + a(x₁))^2 - (1368/25) * x₀ - x₁`
on `ℝ²` with `A = {0}`, `B = {1}`, `ℓ` is smooth, globally `1`-RSC on `Set.univ`, and `3`-RSM on
`sparsePairSet 1 1`, with `x^A = (24, 0)` minimizing `ℓ` on `{0}` and `∇ℓ(x^A)_1 = -1`, yet
`G^ℓ({1} | {0}) ≤ 1/8 < 1/6 = (∇ℓ(x^A)_1)^2 / (2 * 3)`. -/
theorem lem_ls_marginals_counterexample :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xA : EuclideanSpace ℝ (Fin 2)),
      (∀ x, HasGradientAt ℓ (g x) x) ∧
      IsRSCOn ℓ g 1 Set.univ ∧
      IsSparsityRSM ℓ g 3 1 1 ∧
      vecSupport xA ⊆ ({0} : Finset (Fin 2)) ∧
      (∀ x, vecSupport x ⊆ ({0} : Finset (Fin 2)) → ℓ xA ≤ ℓ x) ∧
      supportLossGain ℓ ({0} ∪ {1}) - supportLossGain ℓ {0} < (g xA 1) ^ 2 / (2 * 3) := by
  let a : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + 49)
  have ha_pos : ∀ t, 0 < a t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have ha_sq : ∀ t, (a t) ^ 2 = t ^ 2 + 49 := fun t ↦ Real.sq_sqrt (by positivity)
  have ha_ge7 : ∀ t, 7 ≤ a t := fun t ↦ by nlinarith [ha_pos t, ha_sq t]
  have ha0_eq : a 0 = 7 := by nlinarith [ha_pos 0, ha_sq 0]
  have ha24 : a 24 = 25 := by nlinarith [ha_pos 24, ha_sq 24]
  have ha_conv : ∀ u v, 0 ≤ a v - a u - (u / a u) * (v - u) := fun u v ↦ by
    have hau := ha_pos u; have hav := ha_pos v
    have hmul : a u * (a v - a u - (u / a u) * (v - u)) = a u * a v - (u * v + 49) := by
      field_simp [hau.ne']; nlinarith [ha_sq u]
    have hsq : (u * v + 49) ^ 2 ≤ (a u * a v) ^ 2 := by
      have : (a u * a v) ^ 2 - (u * v + 49) ^ 2 = 49 * (u - v) ^ 2 := by
        calc (a u * a v) ^ 2 - (u * v + 49) ^ 2
            = (a u) ^ 2 * (a v) ^ 2 - (u * v + 49) ^ 2 := by ring
          _ = (u ^ 2 + 49) * (v ^ 2 + 49) - (u * v + 49) ^ 2 := by rw [ha_sq, ha_sq]
          _ = 49 * (u - v) ^ 2 := by ring
      nlinarith [sq_nonneg (u - v)]
    have hnn : 0 ≤ a u * a v - (u * v + 49) := by
      nlinarith [abs_le_of_sq_le_sq hsq (by positivity : 0 ≤ a u * a v), le_abs_self (u * v + 49)]
    exact nonneg_of_mul_nonneg_right (by linarith) hau
  have ha_smooth : ∀ u v, 7 * (a v - a u - (u / a u) * (v - u)) ≤ (1 / 2) * (v - u) ^ 2 := by
    intro u v; have hau := ha_pos u
    have hid : 2 * a u * (a v - a u - (u / a u) * (v - u)) = (v - u) ^ 2 - (a u - a v) ^ 2 := by
      field_simp [hau.ne']; nlinarith [ha_sq u, ha_sq v]
    nlinarith [ha_ge7 u, ha_conv u v, sq_nonneg (a u - a v)]
  have ha_deriv : ∀ t, HasDerivAt a (t / a t) t := fun t ↦ by
    have hsq := ((hasDerivAt_pow 2 t).add_const (49 : ℝ)).sqrt (by positivity : t ^ 2 + 49 ≠ 0)
    convert hsq using 1; dsimp [a]; ring
  let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (1 / 2) * ((x 0) ^ 2 + (x 1) ^ 2) + (1 / 2) * (a (x 0) + a (x 1)) ^ 2 - (1368 / 25) * x 0 - x 1
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2
    ![x 0 + (a (x 0) + a (x 1)) * (x 0 / a (x 0)) - 1368 / 25,
      x 1 + (a (x 0) + a (x 1)) * (x 1 / a (x 1)) - 1]
  let xA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24, 0]
  have hxA_supp : vecSupport xA ⊆ ({0} : Finset (Fin 2)) :=
    (vecSupport_subset_iff xA {0}).mpr fun i hi ↦ by
      fin_cases i
      · exact absurd (Finset.mem_singleton_self 0) hi
      · simp [xA]
  have hxA_min : ∀ x, vecSupport x ⊆ ({0} : Finset (Fin 2)) → ℓ xA ≤ ℓ x := fun x hx ↦ by
    have hx1 : x 1 = 0 := (vecSupport_subset_iff x {0}).mp hx 1 (by decide)
    have hdiff : ℓ x - ℓ xA = (1 / 2) * (x 0 - 24) ^ 2 + (1 / 2) * (a (x 0) - 25) ^ 2 +
        32 * (a (x 0) - 25 - (24 / 25) * (x 0 - 24)) := by
      simp only [ℓ, hx1, show xA 0 = 24 by simp [xA], show xA 1 = 0 by simp [xA], ha24, ha0_eq]
      ring
    have hc : 0 ≤ a (x 0) - 25 - (24 / 25) * (x 0 - 24) := by simpa [ha24] using ha_conv 24 (x 0)
    nlinarith [sq_nonneg (x 0 - 24), sq_nonneg (a (x 0) - 25)]
  have hnorm2 : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply]
  have hinner2 : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪g x, y - x⟫_ℝ =
      (x 0 + (a (x 0) + a (x 1)) * (x 0 / a (x 0)) - 1368 / 25) * (y 0 - x 0) +
        (x 1 + (a (x 0) + a (x 1)) * (x 1 / a (x 1)) - 1) * (y 1 - x 1) := fun x y ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, g, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨ℓ, g, xA, ?_, ?_, ?_, hxA_supp, hxA_min, ?_⟩
  · intro x; rw [hasGradientAt_iff_hasFDerivAt]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have ha0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a (y 0))
        ((x 0 / a (x 0)) • p0) x :=
      (ha_deriv (x 0)).comp_hasFDerivAt (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x
        p0.hasFDerivAt
    have ha1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a (y 1))
        ((x 1 / a (x 1)) • p1) x :=
      (ha_deriv (x 1)).comp_hasFDerivAt (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x
        p1.hasFDerivAt
    have hall := (((((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ)).add
      (((ha0.add ha1).pow 2).const_mul (1 / 2 : ℝ))).sub
      (p0.hasFDerivAt.const_mul (1368 / 25 : ℝ))).sub p1.hasFDerivAt
    have hfun : ((((fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) *
          ((fun z : EuclideanSpace ℝ (Fin 2) ↦ p0 z ^ 2) +
            fun z : EuclideanSpace ℝ (Fin 2) ↦ p1 z ^ 2) y) +
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) *
          ((fun z : EuclideanSpace ℝ (Fin 2) ↦ a (z 0)) +
            fun z : EuclideanSpace ℝ (Fin 2) ↦ a (z 1)) y ^ 2) -
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (1368 / 25 : ℝ) * p0 y) - ⇑p1) = ℓ := by
      funext y; simp [ℓ, p0, p1]
    have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g x) =
        (1 / 2 : ℝ) • ((2 • p0 x ^ (2 - 1)) • p0 + (2 • p1 x ^ (2 - 1)) • p1) +
          (1 / 2 : ℝ) • (2 • ((fun z : EuclideanSpace ℝ (Fin 2) ↦ a (z 0)) +
            fun z : EuclideanSpace ℝ (Fin 2) ↦ a (z 1)) x ^ (2 - 1)) •
              ((x 0 / a (x 0)) • p0 + (x 1 / a (x 1)) • p1) - (1368 / 25 : ℝ) • p0 - p1 := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, p0, p1, EuclideanSpace.coe_proj, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat, g, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hder, ← hfun]; exact hall
  · rintro ⟨x, y⟩ _
    have hdiff : ℓ y - ℓ x - ⟪g x, y - x⟫_ℝ = (1 / 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) +
        (1 / 2) * ((a (y 0) + a (y 1)) - (a (x 0) + a (x 1))) ^ 2 +
        (a (x 0) + a (x 1)) * (a (y 0) - a (x 0) - (x 0 / a (x 0)) * (y 0 - x 0)) +
        (a (x 0) + a (x 1)) * (a (y 1) - a (x 1) - (x 1 / a (x 1)) * (y 1 - x 1)) := by
      rw [hinner2]; simp only [ℓ]; ring
    have hS : 0 ≤ a (x 0) + a (x 1) := by linarith [ha_pos (x 0), ha_pos (x 1)]
    rw [hdiff, hnorm2]
    nlinarith [mul_nonneg hS (ha_conv (x 0) (y 0)), mul_nonneg hS (ha_conv (x 1) (y 1)),
      sq_nonneg ((a (y 0) + a (y 1)) - (a (x 0) + a (x 1)))]
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    have haxes : (x 1 = 0 ∧ y 1 = 0) ∨ (x 0 = 0 ∧ y 0 = 0) := by
      by_cases hx1 : x 1 = 0
      · by_cases hy1 : y 1 = 0
        · exact Or.inl ⟨hx1, hy1⟩
        · have hy0 : y 0 = 0 := by
            by_contra h; exact absurd ((card_vecSupport_ge_two_of_ne h hy1).trans hy) (by decide)
          have hx0 : x 0 = 0 := by
            by_contra h
            exact absurd ((card_vecSupport_ge_two_of_ne (by simp [PiLp.sub_apply, hy0, h])
              (by simp [PiLp.sub_apply, hx1, hy1])).trans hxy) (by decide)
          exact Or.inr ⟨hx0, hy0⟩
      · have hx0 : x 0 = 0 := by
          by_contra h; exact absurd ((card_vecSupport_ge_two_of_ne h hx1).trans hx) (by decide)
        have hy0 : y 0 = 0 := by
          by_contra h
          have hy1 : y 1 = 0 := by
            by_contra h1; exact absurd ((card_vecSupport_ge_two_of_ne h h1).trans hy) (by decide)
          exact absurd ((card_vecSupport_ge_two_of_ne (by simp [PiLp.sub_apply, hx0, h])
            (by simp [PiLp.sub_apply, hy1, hx1])).trans hxy) (by decide)
        exact Or.inr ⟨hx0, hy0⟩
    have hax : ∀ u v : ℝ, (1 / 2) * v ^ 2 + (1 / 2) * (a v + 7) ^ 2 -
        ((1 / 2) * u ^ 2 + (1 / 2) * (a u + 7) ^ 2) - (u + (a u + 7) * (u / a u)) * (v - u) =
        (v - u) ^ 2 + 7 * (a v - a u - (u / a u) * (v - u)) := fun u v ↦ by
      have hring : (1 / 2) * v ^ 2 + (1 / 2) * (a v + 7) ^ 2 -
          ((1 / 2) * u ^ 2 + (1 / 2) * (a u + 7) ^ 2) - (u + (a u + 7) * (u / a u)) * (v - u) =
          (1 / 2) * v ^ 2 - (1 / 2) * u ^ 2 + (1 / 2) * ((a v) ^ 2 - (a u) ^ 2) +
            7 * (a v - a u) - u * (v - u) - (a u * (u / a u)) * (v - u) -
            7 * (u / a u) * (v - u) := by ring
      rw [hring, ha_sq u, ha_sq v, mul_div_cancel₀ u (ha_pos u).ne']; ring
    rw [hinner2, hnorm2]
    rcases haxes with ⟨hx1, hy1⟩ | ⟨hx0, hy0⟩
    · have hd : ℓ y - ℓ x -
          ((x 0 + (a (x 0) + a (x 1)) * (x 0 / a (x 0)) - 1368 / 25) * (y 0 - x 0) +
            (x 1 + (a (x 0) + a (x 1)) * (x 1 / a (x 1)) - 1) * (y 1 - x 1)) =
          (y 0 - x 0) ^ 2 + 7 * (a (y 0) - a (x 0) - (x 0 / a (x 0)) * (y 0 - x 0)) := by
        rw [← hax (x 0) (y 0)]; simp only [ℓ, hx1, hy1, ha0_eq]; ring
      rw [hd, hx1, hy1]; linarith [ha_smooth (x 0) (y 0)]
    · have hd : ℓ y - ℓ x -
          ((x 0 + (a (x 0) + a (x 1)) * (x 0 / a (x 0)) - 1368 / 25) * (y 0 - x 0) +
            (x 1 + (a (x 0) + a (x 1)) * (x 1 / a (x 1)) - 1) * (y 1 - x 1)) =
          (y 1 - x 1) ^ 2 + 7 * (a (y 1) - a (x 1) - (x 1 / a (x 1)) * (y 1 - x 1)) := by
        rw [← hax (x 1) (y 1)]; simp only [ℓ, hx0, hy0, ha0_eq]; ring
      rw [hd, hx0, hy0]; linarith [ha_smooth (x 1) (y 1)]
  · have h1d : ∀ t : ℝ, -(1 / 8 : ℝ) ≤ (1 / 2) * t ^ 2 + 32 * (a t - 7) - t := fun t ↦ by
      have hge := ha_ge7 t
      by_cases hneg : t ≤ 0
      · nlinarith [sq_nonneg t]
      · push Not at hneg
        by_cases hbig : 2 ≤ t
        · nlinarith
        · push Not at hbig
          have hle8 : a t ≤ 8 := by nlinarith [ha_pos t, ha_sq t]
          have hlb_a : t ^ 2 / 15 ≤ a t - 7 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 15)).mpr
            (by nlinarith [ha_sq t])
          nlinarith [sq_nonneg (t - 15 / 79)]
    have hlb : ∀ x : EuclideanSpace ℝ (Fin 2), ℓ xA - 1 / 8 ≤ ℓ x := fun x ↦ by
      have hdiff : ℓ x - ℓ xA = (1 / 2) * (x 0 - 24) ^ 2 + (1 / 2) * (x 1) ^ 2 +
          (1 / 2) * ((a (x 0) + a (x 1)) - 32) ^ 2 + 32 * (a (x 0) - 25 - (24 / 25) * (x 0 - 24)) +
          32 * (a (x 1) - 7) - x 1 := by
        simp only [ℓ, show xA 0 = 24 by simp [xA], show xA 1 = 0 by simp [xA], ha24, ha0_eq]; ring
      have hc0 : 0 ≤ a (x 0) - 25 - (24 / 25) * (x 0 - 24) := by simpa [ha24] using ha_conv 24 (x 0)
      nlinarith [h1d (x 1), sq_nonneg (x 0 - 24), sq_nonneg ((a (x 0) + a (x 1)) - 32)]
    have hinf_ge : ℓ xA - 1 / 8 ≤
        sInf (ℓ '' {x | vecSupport x ⊆ ({0} ∪ {1} : Finset (Fin 2))}) :=
      le_csInf ⟨ℓ xA, xA, hxA_supp.trans Finset.subset_union_left, rfl⟩
        (by rintro _ ⟨x, _, rfl⟩; exact hlb x)
    rw [supportLossGain_def, supportLossGain_eq_sub_of_isMinOn hxA_supp hxA_min,
      show g xA 1 = -1 by simp [g, xA, ha24, ha0_eq]]
    linarith

end Lemma2

section Lemma3

variable {V : Type*} [Fintype V]

private lemma hasGradientAt_sub_inner {L : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    (hgrad : ∀ x, HasGradientAt L (g x) x) (z x : EuclideanSpace ℝ V) :
    HasGradientAt (fun y ↦ L y - ⟪z, y⟫_ℝ) (g x - z) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL' := (hgrad x).hasFDerivAt
  have hlin' := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) z).hasFDerivAt (x := x)
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) (g x - z) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) (g x) -
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) z := map_sub _ _ _
  rw [hder]
  exact hL'.sub hlin'

/-- Existence and uniqueness of the minimizer of `x ↦ L x - ⟪z, x⟫_ℝ` on `{x | ∀ i ∈ Z, x i = 0}`
for a `μ`-strongly convex differentiable function `L`. -/
private lemma existsUnique_min_on_zeroCoords
    {L : EuclideanSpace ℝ V → ℝ} {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {μ : ℝ}
    (hμ : 0 < μ) (hgrad : ∀ x, HasGradientAt L (g x) x)
    (hRSC : IsRSCOn L g μ Set.univ) (Z : Set V) (z : EuclideanSpace ℝ V) :
    ∃! x : EuclideanSpace ℝ V, (∀ i ∈ Z, x i = 0) ∧
      ∀ y : EuclideanSpace ℝ V, (∀ i ∈ Z, y i = 0) →
        L x - ⟪z, x⟫_ℝ ≤ L y - ⟪z, y⟫_ℝ := by
  let f : EuclideanSpace ℝ V → ℝ := fun x ↦ L x - ⟪z, x⟫_ℝ
  let gf : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun x ↦ g x - z
  have hf_rsc : IsRSCOn f gf μ Set.univ := isRSCOn_sub_inner hRSC z
  have hf_cont : Continuous f :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).differentiableAt.continuousAt).sub
      (continuous_const.inner continuous_id)
  let S : Set (EuclideanSpace ℝ V) := {x | ∀ i ∈ Z, x i = 0}
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ i ∈ Z, {x : EuclideanSpace ℝ V | x i = 0} := by ext x; simp [S]
    rw [hEq]
    exact isClosed_biInter fun i _ ↦ isClosed_eq (EuclideanSpace.proj i).continuous continuous_const
  have h0_mem : (0 : EuclideanSpace ℝ V) ∈ S := fun _ _ ↦ rfl
  let R : ℝ := (2 / μ) * ‖gf 0‖ + 1
  have hR_pos : 0 < R := by linarith [show 0 ≤ (2 / μ) * ‖gf 0‖ by positivity]
  have hK_compact : IsCompact (S ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ V) R).inter_left hS_closed
  obtain ⟨xStar, hxStarK, hxStar_min⟩ := hK_compact.exists_isMinOn
    ⟨0, h0_mem, Metric.mem_closedBall_self hR_pos.le⟩ hf_cont.continuousOn
  have hglob : ∀ y ∈ S, f xStar ≤ f y := by
    intro y hyS
    by_cases hyR : ‖y‖ ≤ R
    · exact hxStar_min ⟨hyS, by simpa [Metric.mem_closedBall, dist_zero_right] using hyR⟩
    · have hlt : R < ‖y‖ := not_le.mp hyR
      have h0y := hf_rsc (0, y) (Set.mem_univ _)
      simp only [zero_sub, sub_zero, norm_neg] at h0y
      have hcs : -⟪gf 0, y⟫_ℝ ≤ ‖gf 0‖ * ‖y‖ := by
        linarith [abs_real_inner_le_norm (gf 0) y, neg_le_abs ⟪gf 0, y⟫_ℝ]
      have h1 : ‖gf 0‖ ≤ (μ / 2) * R := by
        have : (μ / 2) * R = ‖gf 0‖ + μ / 2 := by dsimp [R]; field_simp [hμ.ne']
        linarith
      have h2 : ‖gf 0‖ ≤ (μ / 2) * ‖y‖ :=
        h1.trans (mul_le_mul_of_nonneg_left hlt.le (by linarith))
      have hf0_le : f 0 ≤ f y := by nlinarith [norm_nonneg y]
      exact (hxStar_min ⟨h0_mem, Metric.mem_closedBall_self hR_pos.le⟩).trans hf0_le
  refine ⟨xStar, ⟨hxStarK.1, hglob⟩, ?_⟩
  rintro x' ⟨hx'S, hx'_min⟩
  have hloc : IsLocalMinOn f S x' := by
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff]
    exact Filter.mem_of_superset self_mem_nhdsWithin fun y hy ↦ hx'_min y hy
  have hseg : ∀ v ∈ S, v ∈ posTangentConeAt S x' := fun v hv ↦
    mem_posTangentConeAt_of_segment_subset <| by
      rintro _ ⟨a, b, _, _, _, rfl⟩ i hi; simp [hx'S i hi, hv i hi]
  have hzero : ⟪gf x', xStar - x'⟫_ℝ = 0 := by
    have h := hloc.hasFDerivWithinAt_eq_zero
      (hasGradientAt_sub_inner hgrad z x').hasFDerivAt.hasFDerivWithinAt
      (hseg (xStar - x') fun i hi ↦ by simp [hxStarK.1 i hi, hx'S i hi])
      (hseg (-(xStar - x')) fun i hi ↦ by simp [hxStarK.1 i hi, hx'S i hi])
    simpa [gf, inner_sub_left] using h
  have hrsc := hf_rsc (x', xStar) (Set.mem_univ _)
  have hle1 : f xStar ≤ f x' := hglob x' hx'S
  have hnorm_sq : ‖x' - xStar‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith : (μ / 2) * ‖x' - xStar‖ ^ 2 ≤ 0) (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith [sq_nonneg ‖x' - xStar‖, norm_nonneg (x' - xStar)]))

/-- Measure zero of the graph `{z : EuclideanSpace ℝ V | z i = φ (rest z)}` of a continuous
function of the remaining coordinates, proved via Fubini and `Real.volume_singleton`. -/
private lemma volume_graph_coord_eq_zero (i : V)
    (φ : ({j : V // j ≠ i} → ℝ) → ℝ) (hφ : Continuous φ) :
    MeasureTheory.volume
      {z : EuclideanSpace ℝ V | z i = φ (fun j : {j : V // j ≠ i} ↦ z j.1)} = 0 := by
  classical
  let e1 : EuclideanSpace ℝ V ≃ᵐ (V → ℝ) := (MeasurableEquiv.toLp 2 (V → ℝ)).symm
  let e2 : (V → ℝ) ≃ᵐ (({j : V // j ≠ i} → ℝ) × ({j : V // ¬ (j ≠ i)} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun j ↦ j ≠ i)
  let huniq : Unique {j : V // ¬ (j ≠ i)} :=
    { default := ⟨i, not_not.mpr rfl⟩
      uniq := fun ⟨j, hj⟩ ↦ Subtype.ext (not_not.mp hj) }
  let e3 : ({j : V // ¬ (j ≠ i)} → ℝ) ≃ᵐ ℝ :=
    @MeasurableEquiv.funUnique {j : V // ¬ (j ≠ i)} ℝ huniq _
  have he3 : MeasureTheory.MeasurePreserving e3 MeasureTheory.volume MeasureTheory.volume := by
    have hmp := @MeasureTheory.volume_preserving_funUnique {j : V // ¬ (j ≠ i)} ℝ huniq _
    exact ⟨e3.measurable, by convert hmp.map_eq⟩
  let e : EuclideanSpace ℝ V ≃ᵐ (({j : V // j ≠ i} → ℝ) × ℝ) :=
    e1.trans (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e3))
  have he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp V).trans
      ((MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun j ↦ j ≠ i)).trans
        ((MeasureTheory.MeasurePreserving.id _).prod he3))
  let G : Set (({j : V // j ≠ i} → ℝ) × ℝ) := {p | p.2 = φ p.1}
  have hpre : {z : EuclideanSpace ℝ V | z i = φ (fun j : {j : V // j ≠ i} ↦ z j.1)} =
      e ⁻¹' G := by
    ext z
    have h1 : (e z).1 = (fun j : {j : V // j ≠ i} ↦ z j.1) := rfl
    have h2 : (e z).2 = z i := rfl
    simp [G, h1, h2]
  rw [hpre, he.measure_preimage_equiv]
  have hG_meas : MeasurableSet G :=
    (isClosed_eq continuous_snd (hφ.comp continuous_fst)).measurableSet
  change (MeasureTheory.volume.prod MeasureTheory.volume) G = 0
  rw [MeasureTheory.Measure.prod_apply hG_meas]
  have hslice : ∀ w : {j : V // j ≠ i} → ℝ, MeasureTheory.volume (Prod.mk w ⁻¹' G) = 0 := fun w ↦ by
    have hEq : Prod.mk w ⁻¹' G = {φ w} := by ext t; simp [G]
    rw [hEq, Real.volume_singleton]
  simp [hslice]

/-- Full-support almost-everywhere theorem for strongly convex smooth linear-tilted losses:
for `L : EuclideanSpace ℝ V → ℝ` with gradient `g`, `μ`-strongly convex (`μ > 0`), and `M`-Lipschitz
gradient, there exists a unique minimizer `E z` of `x ↦ L x - ⟪z, x⟫_ℝ` for every `z`,
characterized by `g (E z) = z`, the map `E` is `(1/μ)`-Lipschitz, and for each coordinate `i : V`
the set `{z | E z i = 0}` has Lebesgue volume zero. Consequently, for any measure `ℙ ≪ volume`,
`E z` has full support `ℙ`-almost everywhere. -/
theorem lem_dense_opt_supp {L : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {μ M : ℝ}
    (hμ : 0 < μ) (hgrad : ∀ x, HasGradientAt L (g x) x)
    (hRSC : IsRSCOn L g μ Set.univ)
    (hLip : ∀ x y, ‖g x - g y‖ ≤ M * ‖x - y‖) :
    ∃ E : EuclideanSpace ℝ V → EuclideanSpace ℝ V,
      (∀ z, (∀ x, L (E z) - ⟪z, E z⟫_ℝ ≤ L x - ⟪z, x⟫_ℝ) ∧ g (E z) = z) ∧
      (∀ z₁ z₂, ‖E z₁ - E z₂‖ ≤ (1 / μ) * ‖z₁ - z₂‖) ∧
      (∀ i : V, MeasureTheory.volume {z : EuclideanSpace ℝ V | E z i = 0} = 0) ∧
      (∀ ℙ : MeasureTheory.Measure (EuclideanSpace ℝ V),
        ℙ ≪ MeasureTheory.volume →
        ℙ {z : EuclideanSpace ℝ V | ∃ i : V, E z i = 0} = 0) := by
  classical
  have hex : ∀ z : EuclideanSpace ℝ V,
      ∃! x : EuclideanSpace ℝ V, ∀ y, L x - ⟪z, x⟫_ℝ ≤ L y - ⟪z, y⟫_ℝ := fun z ↦ by
    obtain ⟨x, ⟨_, hmin⟩, huniq⟩ := existsUnique_min_on_zeroCoords hμ hgrad hRSC ∅ z
    exact ⟨x, fun y ↦ hmin y (by simp), fun y hy ↦ huniq y ⟨by simp, fun w _ ↦ hy w⟩⟩
  let E : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun z ↦ (hex z).choose
  have hE_min : ∀ z x, L (E z) - ⟪z, E z⟫_ℝ ≤ L x - ⟪z, x⟫_ℝ := fun z ↦ (hex z).choose_spec.1
  have hE_grad : ∀ z, g (E z) = z := fun z ↦ by
    have hloc : IsLocalMin (fun x ↦ L x - ⟪z, x⟫_ℝ) (E z) :=
      Filter.Eventually.of_forall (hE_min z)
    have hzero := hloc.hasFDerivAt_eq_zero (hasGradientAt_sub_inner hgrad z (E z)).hasFDerivAt
    exact sub_eq_zero.mp ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)).injective
      (by simpa using hzero))
  have hmono : ∀ x y : EuclideanSpace ℝ V, μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := fun x y ↦ by
    have h1 := hRSC (x, y) (Set.mem_univ _)
    have h2 := hRSC (y, x) (Set.mem_univ _)
    have hinner : ⟪g x - g y, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
    rw [norm_sub_rev] at h2; linarith
  have hlip_of_mono : ∀ {a b c : EuclideanSpace ℝ V},
      μ * ‖a - b‖ ^ 2 ≤ ⟪c, a - b⟫_ℝ → ‖a - b‖ ≤ (1 / μ) * ‖c‖ := by
    intro a b c hm
    have hcs := real_inner_le_norm c (a - b)
    by_cases h0 : ‖a - b‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ]; nlinarith
  have hE_lip : ∀ z₁ z₂, ‖E z₁ - E z₂‖ ≤ (1 / μ) * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
    hlip_of_mono (by simpa [hE_grad] using hmono (E z₁) (E z₂))
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let K : ℝ := max M 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨ε / K, div_pos hε hK_pos, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖g y - g x‖ ≤ M * ‖y - x‖ := hLip y x
      _ ≤ K * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left M 1) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hy hK_pos
      _ = ε := by field_simp [hK_pos.ne']
  have hvol_i : ∀ i : V, MeasureTheory.volume {z : EuclideanSpace ℝ V | E z i = 0} = 0 := by
    intro i
    let lift : ({j : V // j ≠ i} → ℝ) → EuclideanSpace ℝ V := fun w ↦
      WithLp.toLp 2 (fun j : V ↦ if h : j ≠ i then w ⟨j, h⟩ else 0)
    have hex_red : ∀ w : {j : V // j ≠ i} → ℝ,
        ∃! x : EuclideanSpace ℝ V, x i = 0 ∧
          ∀ y : EuclideanSpace ℝ V, y i = 0 →
            L x - ⟪lift w, x⟫_ℝ ≤ L y - ⟪lift w, y⟫_ℝ := fun w ↦ by
      obtain ⟨x, ⟨hx0, hmin⟩, huniq⟩ := existsUnique_min_on_zeroCoords hμ hgrad hRSC {i} (lift w)
      exact ⟨x, ⟨hx0 i (Set.mem_singleton i), fun y hy ↦ hmin y (by simpa using hy)⟩,
        fun y ⟨hy0, hymin⟩ ↦ huniq y ⟨by simpa using hy0, fun u hu ↦ hymin u (hu i rfl)⟩⟩
    let Ered : ({j : V // j ≠ i} → ℝ) → EuclideanSpace ℝ V := fun w ↦ (hex_red w).choose
    have hEred_zero : ∀ w, Ered w i = 0 := fun w ↦ (hex_red w).choose_spec.1.1
    have hEred_min : ∀ w y, y i = 0 → L (Ered w) - ⟪lift w, Ered w⟫_ℝ ≤ L y - ⟪lift w, y⟫_ℝ :=
      fun w ↦ (hex_red w).choose_spec.1.2
    have hEred_stat : ∀ w (j : V), j ≠ i → g (Ered w) j = lift w j := by
      intro w j hji
      let f_w : EuclideanSpace ℝ V → ℝ := fun x ↦ L x - ⟪lift w, x⟫_ℝ
      let g_w : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun x ↦ g x - lift w
      have hsupp : vecSupport (Ered w) ⊆ Finset.univ.erase i := by
        rw [vecSupport_subset_iff]
        intro k hk
        have hki : k = i := by
          by_contra hne; exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
        subst hki; exact hEred_zero w
      have h0 : g_w (Ered w) j = 0 := stationarity_on_support (ℓ := f_w) (g := g_w)
        (hasGradientAt_sub_inner hgrad (lift w) (Ered w)) hsupp
        (fun y hy ↦ hEred_min w y ((vecSupport_subset_iff y _).mp hy i
          (Finset.notMem_erase i Finset.univ)))
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      exact sub_eq_zero.mp h0
    have hEred_cont : Continuous Ered := by
      have hlift_cont : Continuous lift :=
        (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ)).comp <| continuous_pi fun j ↦ by
          by_cases hji : j ≠ i
          · simpa only [dite_eq_left hji] using continuous_apply (⟨j, hji⟩ : {j : V // j ≠ i})
          · simpa only [dite_eq_right hji] using (continuous_const : Continuous fun _ ↦ (0 : ℝ))
      have hEred_lip : ∀ w₁ w₂, ‖Ered w₁ - Ered w₂‖ ≤ (1 / μ) * ‖lift w₁ - lift w₂‖ := by
        intro w₁ w₂
        refine hlip_of_mono ?_
        have hinner_eq : ⟪g (Ered w₁) - g (Ered w₂), Ered w₁ - Ered w₂⟫_ℝ =
            ⟪lift w₁ - lift w₂, Ered w₁ - Ered w₂⟫_ℝ := by
          simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji; simp [hEred_zero w₁, hEred_zero w₂]
          · simp only [hEred_stat w₁ j hji, hEred_stat w₂ j hji]
        rw [← hinner_eq]; exact hmono (Ered w₁) (Ered w₂)
      rw [Metric.continuous_iff]
      intro w ε hε
      rcases Metric.continuous_iff.mp hlift_cont w (μ * ε) (mul_pos hμ hε) with ⟨δ, hδ, hmap⟩
      refine ⟨δ, hδ, fun w' hw' ↦ ?_⟩
      have h2 : ‖lift w' - lift w‖ < μ * ε := by simpa [dist_eq_norm] using hmap w' hw'
      rw [dist_eq_norm]
      calc ‖Ered w' - Ered w‖ ≤ (1 / μ) * ‖lift w' - lift w‖ := hEred_lip w' w
        _ < (1 / μ) * (μ * ε) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ε := by field_simp [hμ.ne']
    let φ : ({j : V // j ≠ i} → ℝ) → ℝ := fun w ↦ g (Ered w) i
    have hsub : {z : EuclideanSpace ℝ V | E z i = 0} ⊆
        {z : EuclideanSpace ℝ V | z i = φ (fun j : {j : V // j ≠ i} ↦ z j.1)} := by
      intro z hz
      change z i = g (Ered (fun j : {j : V // j ≠ i} ↦ z j.1)) i
      let w : {j : V // j ≠ i} → ℝ := fun j ↦ z j.1
      have hinner_eq : ∀ y : EuclideanSpace ℝ V, y i = 0 → ⟪lift w, y⟫_ℝ = ⟪z, y⟫_ℝ := by
        intro y hy
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [hy]
        · simp [lift, w, hji]
      have hEz_eq : E z = Ered w :=
        (hex_red w).unique ⟨hz, fun y hy ↦ by
          rw [hinner_eq (E z) hz, hinner_eq y hy]; exact hE_min z y⟩ (hex_red w).choose_spec.1
      rw [← hEz_eq, hE_grad z]
    exact MeasureTheory.measure_mono_null hsub
      (volume_graph_coord_eq_zero i φ
        ((EuclideanSpace.proj i).continuous.comp (hg_cont.comp hEred_cont)))
  refine ⟨E, fun z ↦ ⟨hE_min z, hE_grad z⟩, hE_lip, hvol_i, fun ℙ hℙ ↦ hℙ ?_⟩
  have hEq : {z : EuclideanSpace ℝ V | ∃ i : V, E z i = 0} =
      ⋃ i : V, {z : EuclideanSpace ℝ V | E z i = 0} := by ext z; simp
  rw [hEq]; exact MeasureTheory.measure_iUnion_null hvol_i

end Lemma3

section Prop3And4

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def embedSupportLinear (A : Finset V) :
    EuclideanSpace ℝ A →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun u := WithLp.toLp 2 (fun i : V ↦ if h : i ∈ A then u ⟨i, h⟩ else 0)
  map_add' u v := by ext i; by_cases hi : i ∈ A <;> simp [hi]
  map_smul' c u := by ext i; by_cases hi : i ∈ A <;> simp [hi]

private noncomputable def embedSupport (A : Finset V) :
    EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ V :=
  (embedSupportLinear A).toContinuousLinearMap

private lemma embedSupport_apply (A : Finset V) (u : EuclideanSpace ℝ A) (i : V) :
    embedSupport A u i = if h : i ∈ A then u ⟨i, h⟩ else 0 :=
  rfl

private lemma vecSupport_embedSupport (A : Finset V) (u : EuclideanSpace ℝ A) :
    vecSupport (embedSupport A u) ⊆ A := by
  rw [vecSupport_subset_iff]
  intro i hi
  simp [embedSupport_apply, hi]

private lemma sum_dite_finset (A : Finset V) (f : A → ℝ) :
    (∑ i : V, if h : i ∈ A then f ⟨i, h⟩ else 0) = ∑ j : A, f j := by
  calc (∑ i : V, if h : i ∈ A then f ⟨i, h⟩ else 0)
      = ∑ i ∈ Finset.univ.filter (· ∈ A), if h : i ∈ A then f ⟨i, h⟩ else 0 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ A <;> simp [hi]
    _ = ∑ i ∈ A, if h : i ∈ A then f ⟨i, h⟩ else 0 := by congr 1; ext i; simp
    _ = ∑ i ∈ A.attach, if h : i.1 ∈ A then f ⟨i.1, h⟩ else 0 := (Finset.sum_attach A _).symm
    _ = ∑ i ∈ A.attach, f i := Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    _ = ∑ j : A, f j := (Finset.sum_coe_sort_eq_attach A f).symm

private lemma norm_embedSupport (A : Finset V) (u : EuclideanSpace ℝ A) :
    ‖embedSupport A u‖ = ‖u‖ := by
  have hsq : ‖embedSupport A u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : V, (embedSupport A u i) ^ 2
        = ∑ i : V, if h : i ∈ A then (u ⟨i, h⟩) ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ A <;> simp [embedSupport_apply, hi]
      _ = ∑ j : A, (u j) ^ 2 := sum_dite_finset A (fun j ↦ (u j) ^ 2)
  nlinarith [norm_nonneg (embedSupport A u), norm_nonneg u]

private lemma inner_embedSupport (A : Finset V) (w : EuclideanSpace ℝ V)
    (u : EuclideanSpace ℝ A) :
    ⟪w, embedSupport A u⟫_ℝ = ⟪WithLp.toLp 2 (fun j : A ↦ w j.1), u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ i : V, embedSupport A u i * w i
      = ∑ i : V, if h : i ∈ A then u ⟨i, h⟩ * w i else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ A <;> simp [embedSupport_apply, hi]
    _ = ∑ j : A, u j * w j.1 := sum_dite_finset A (fun j ↦ u j * w j.1)

/-- Lipschitzness of the gradient of a smooth (`ν`-RSM) and convex (`μ`-RSC, `μ ≥ 0`) function. -/
private lemma gradient_lipschitz_of_rsc_rsm {W : Type*} [Fintype W]
    {L : EuclideanSpace ℝ W → ℝ} {g : EuclideanSpace ℝ W → EuclideanSpace ℝ W} {μ ν : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 < ν)
    (hRSC : IsRSCOn L g μ Set.univ) (hRSM : IsRSMOn L g ν Set.univ) :
    ∀ x y, ‖g x - g y‖ ≤ ν * ‖x - y‖ := by
  intro x y
  let f : EuclideanSpace ℝ W → ℝ := fun u ↦ L u - L x - ⟪g x, u - x⟫_ℝ
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u ↦ by
    have h := hRSC (x, u) (Set.mem_univ _)
    have : 0 ≤ (μ / 2) * ‖x - u‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  let d : EuclideanSpace ℝ W := g y - g x
  let v : EuclideanSpace ℝ W := y - (1 / ν) • d
  have h1 : f v - f y - ⟪d, v - y⟫_ℝ ≤ (ν / 2) * ‖y - v‖ ^ 2 := by
    have h := hRSM (y, v) (Set.mem_univ _)
    have hlin : f v - f y - ⟪d, v - y⟫_ℝ = L v - L y - ⟪g y, v - y⟫_ℝ := by
      have hsub : ⟪g x, v - x⟫_ℝ - ⟪g x, y - x⟫_ℝ = ⟪g x, v - y⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      dsimp [f, d]; rw [inner_sub_left]; linarith
    linarith
  have hinner : ⟪d, v - y⟫_ℝ = -(1 / ν) * ‖d‖ ^ 2 := by
    rw [show v - y = -(1 / ν) • d by simp only [v, sub_sub_cancel_left, neg_smul],
      inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖y - v‖ ^ 2 = (1 / ν) ^ 2 * ‖d‖ ^ 2 := by
    rw [show y - v = (1 / ν) • d by simp only [v, sub_sub_cancel],
      norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hν), mul_pow]
  rw [hinner, hnorm] at h1
  have hfy : f y ≤ (ν / 2) * ‖x - y‖ ^ 2 := hRSM (x, y) (Set.mem_univ _)
  have hsimp : -(1 / ν) * ‖d‖ ^ 2 + (ν / 2) * ((1 / ν) ^ 2 * ‖d‖ ^ 2) = -(‖d‖ ^ 2 / (2 * ν)) := by
    field_simp [hν.ne']; ring
  have hd_le : ‖d‖ ^ 2 ≤ (ν * ‖x - y‖) ^ 2 := by
    have hle1 : ‖d‖ ^ 2 / (2 * ν) ≤ (ν / 2) * ‖x - y‖ ^ 2 := by linarith [hf_nonneg v]
    have hle2 := (div_le_iff₀ (by positivity : 0 < 2 * ν)).mp hle1
    have hring : (ν / 2) * ‖x - y‖ ^ 2 * (2 * ν) = (ν * ‖x - y‖) ^ 2 := by ring
    linarith
  have hd_norm : ‖d‖ ≤ ν * ‖x - y‖ := by
    nlinarith [norm_nonneg d, mul_nonneg hν.le (norm_nonneg (x - y)),
      sq_nonneg (‖d‖ - ν * ‖x - y‖)]
  simpa [d, norm_sub_rev] using hd_norm

/-- Almost-everywhere restricted weak DR-modularity of `supportLossGain`:
if `L : EuclideanSpace ℝ V → ℝ` has gradient `g`, is `μ`-RSC and `ν`-RSM on pairs supported in
`U : Finset V`, and `ℙ ≪ MeasureTheory.volume`, then for `ℙ`-almost every `z`, there exist
`αG, βG > 0` such that `supportLossGain (fun x ↦ L x - ⟪z, x⟫_ℝ)` is `(αG, βG)`-weakly DR-modular
on `U`. -/
theorem prop_ls_wdr_mod_on {L : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {U : Finset V} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hgrad : ∀ x, HasGradientAt L (g x) x)
    (hRSC : IsRSCOn L g μ {p | vecSupport p.1 ⊆ U ∧ vecSupport p.2 ⊆ U})
    (hRSM : IsRSMOn L g ν {p | vecSupport p.1 ⊆ U ∧ vecSupport p.2 ⊆ U})
    {ℙ : MeasureTheory.Measure (EuclideanSpace ℝ V)}
    (hℙ : ℙ ≪ MeasureTheory.volume) :
    ∀ᵐ z ∂ℙ, ∃ αG βG : ℝ,
      IsWeaklyDRModularOn (supportLossGain (fun x ↦ L x - ⟪z, x⟫_ℝ)) αG βG U := by
  let restrictGrad (S : Finset V) (u : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
    WithLp.toLp 2 (fun j : S ↦ g (embedSupport S u) j.1)
  have hsub_grad : ∀ (S : Finset V) (u : EuclideanSpace ℝ S),
      HasGradientAt (fun v : EuclideanSpace ℝ S ↦ L (embedSupport S v)) (restrictGrad S u) u := by
    intro S u
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hgrad (embedSupport S u)).hasFDerivAt.comp u (embedSupport S).hasFDerivAt
    have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) (restrictGrad S u) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) (g (embedSupport S u))).comp
          (embedSupport S) := by
      ext v
      exact (inner_embedSupport S (g (embedSupport S u)) v).symm
    rw [hder]; exact hcomp
  have hsub_rsc : ∀ S ⊆ U,
      IsRSCOn (fun v : EuclideanSpace ℝ S ↦ L (embedSupport S v)) (restrictGrad S) μ Set.univ := by
    intro S hSU p _
    have h1 := hRSC (embedSupport S p.1, embedSupport S p.2)
      ⟨(vecSupport_embedSupport S p.1).trans hSU, (vecSupport_embedSupport S p.2).trans hSU⟩
    dsimp only at h1
    rw [← map_sub, norm_embedSupport, ← map_sub, inner_embedSupport] at h1
    exact h1
  have hsub_rsm : ∀ S ⊆ U,
      IsRSMOn (fun v : EuclideanSpace ℝ S ↦ L (embedSupport S v)) (restrictGrad S) ν Set.univ := by
    intro S hSU p _
    have h1 := hRSM (embedSupport S p.1, embedSupport S p.2)
      ⟨(vecSupport_embedSupport S p.1).trans hSU, (vecSupport_embedSupport S p.2).trans hSU⟩
    dsimp only at h1
    rw [← map_sub, inner_embedSupport, ← map_sub, norm_embedSupport] at h1
    exact h1
  let projS (S : Finset V) : EuclideanSpace ℝ V → EuclideanSpace ℝ S :=
    fun z ↦ WithLp.toLp 2 (fun j : S ↦ z j.1)
  have hS_data : ∀ S : {S : Finset V // S ⊆ U},
      ∃ ES : EuclideanSpace ℝ S.1 → EuclideanSpace ℝ S.1,
        (∀ w, (∀ u, L (embedSupport S.1 (ES w)) - ⟪w, ES w⟫_ℝ ≤
            L (embedSupport S.1 u) - ⟪w, u⟫_ℝ) ∧ restrictGrad S.1 (ES w) = w) ∧
        MeasureTheory.volume
          {z : EuclideanSpace ℝ V | ∃ j : S.1, ES (projS S.1 z) j = 0} = 0 := by
    rintro ⟨S, hSU⟩
    have hLip := gradient_lipschitz_of_rsc_rsm hμ.le hν (hsub_rsc S hSU) (hsub_rsm S hSU)
    obtain ⟨ES, hES_min, _, hES_vol_i, _⟩ :=
      lem_dense_opt_supp hμ (hsub_grad S) (hsub_rsc S hSU) hLip
    refine ⟨ES, hES_min, ?_⟩
    have hnull_S : MeasureTheory.volume {w : EuclideanSpace ℝ S | ∃ j : S, ES w j = 0} = 0 := by
      have hEq : {w : EuclideanSpace ℝ S | ∃ j : S, ES w j = 0} =
          ⋃ j : S, {w : EuclideanSpace ℝ S | ES w j = 0} := by ext w; simp
      rw [hEq]; exact MeasureTheory.measure_iUnion_null hES_vol_i
    let e1 : EuclideanSpace ℝ V ≃ᵐ (V → ℝ) := (MeasurableEquiv.toLp 2 (V → ℝ)).symm
    let e2 : (V → ℝ) ≃ᵐ (({j : V // j ∈ S} → ℝ) × ({j : V // j ∉ S} → ℝ)) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun j ↦ j ∈ S)
    have he2 : MeasureTheory.MeasurePreserving e2 MeasureTheory.volume MeasureTheory.volume := by
      have hmp := MeasureTheory.volume_preserving_piEquivPiSubtypeProd
        (fun _ : V ↦ ℝ) (fun j ↦ j ∈ S)
      exact ⟨e2.measurable, by convert hmp.map_eq⟩
    let e3 : ({j : V // j ∈ S} → ℝ) ≃ᵐ EuclideanSpace ℝ {j : V // j ∈ S} :=
      MeasurableEquiv.toLp 2 ({j : V // j ∈ S} → ℝ)
    let e : EuclideanSpace ℝ V ≃ᵐ
        (EuclideanSpace ℝ {j : V // j ∈ S} × ({j : V // j ∉ S} → ℝ)) :=
      e1.trans (e2.trans (MeasurableEquiv.prodCongr e3 (MeasurableEquiv.refl _)))
    have he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp V).trans
        (he2.trans ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
          {j : V // j ∈ S}).symm.prod (MeasureTheory.MeasurePreserving.id _)))
    let B : Set (EuclideanSpace ℝ {j : V // j ∈ S}) := {w | ∃ j : S, ES w j = 0}
    have hpre : {z : EuclideanSpace ℝ V | ∃ j : S, ES (projS S z) j = 0} =
        e ⁻¹' (B ×ˢ Set.univ) := by
      ext z
      have hfst : (e z).1 = projS S z := rfl
      simp [Set.mem_preimage, Set.mem_prod, hfst, B]
    rw [hpre, he.measure_preimage_equiv]
    change (MeasureTheory.volume.prod MeasureTheory.volume) (B ×ˢ Set.univ) = 0
    rw [MeasureTheory.Measure.prod_prod, hnull_S, zero_mul]
  choose ES hES_min hES_null using hS_data
  let Bad : Set (EuclideanSpace ℝ V) :=
    ⋃ S : {S : Finset V // S ⊆ U}, {z | ∃ j : S.1, ES S (projS S.1 z) j = 0}
  have hBad_P : ℙ Bad = 0 := hℙ (MeasureTheory.measure_iUnion_null hES_null)
  have hae : ∀ᵐ z ∂ℙ, z ∉ Bad := by
    rw [MeasureTheory.ae_iff]
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using hBad_P
  filter_upwards [hae] with z hz
  let ℓz : EuclideanSpace ℝ V → ℝ := fun x ↦ L x - ⟪z, x⟫_ℝ
  let gz : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun x ↦ g x - z
  have hmin_emb : ∀ (S : {S : Finset V // S ⊆ U}) (x : EuclideanSpace ℝ V),
      vecSupport x ⊆ S.1 → ℓz (embedSupport S.1 (ES S (projS S.1 z))) ≤ ℓz x := by
    intro S x hx
    let u : EuclideanSpace ℝ S.1 := WithLp.toLp 2 (fun j : S.1 ↦ x j.1)
    have hux : embedSupport S.1 u = x := by
      ext j
      by_cases hj : j ∈ S.1
      · simp [embedSupport_apply, u, hj]
      · simp [embedSupport_apply, hj, (vecSupport_subset_iff x S.1).mp hx j hj]
    change L (embedSupport S.1 (ES S (projS S.1 z))) -
        ⟪z, embedSupport S.1 (ES S (projS S.1 z))⟫_ℝ ≤ L x - ⟪z, x⟫_ℝ
    rw [← hux, inner_embedSupport, inner_embedSupport]
    exact (hES_min S (projS S.1 z)).1 u
  have hmarg_pos : ∀ (A : Finset V) (i : V), A ⊆ U → i ∈ U → i ∉ A →
      0 < marginalReturn (supportLossGain ℓz) i A := by
    intro A i hAU hiU hiA
    let SA : {S : Finset V // S ⊆ U} := ⟨A, hAU⟩
    let SAi : {S : Finset V // S ⊆ U} := ⟨insert i A, Finset.insert_subset hiU hAU⟩
    let xA : EuclideanSpace ℝ V := embedSupport A (ES SA (projS A z))
    let xAi : EuclideanSpace ℝ V := embedSupport (insert i A) (ES SAi (projS (insert i A) z))
    have hxA_supp : vecSupport xA ⊆ A := vecSupport_embedSupport A _
    have hxAi_supp : vecSupport xAi ⊆ insert i A := vecSupport_embedSupport (insert i A) _
    have hxAi_min : ∀ x, vecSupport x ⊆ insert i A → ℓz xAi ≤ ℓz x := hmin_emb SAi
    have hdisj : Disjoint A {i} := Finset.disjoint_singleton_right.mpr hiA
    have hunion : A ∪ {i} = insert i A := by rw [Finset.union_comm, Finset.singleton_union]
    have hRSCz : IsRSCOn ℓz gz μ {(xA, xAi)} := fun p hp ↦ by
      rcases Set.mem_singleton_iff.mp hp with rfl
      exact isRSCOn_sub_inner hRSC z (xA, xAi)
        ⟨hxA_supp.trans hAU, hxAi_supp.trans (Finset.insert_subset hiU hAU)⟩
    have hRSMz : IsRSMOn ℓz gz ν
        {p | vecSupport p.1 ⊆ A ∧ vecSupport p.2 ⊆ A ∪ {i} ∧ vecSupport (p.1 - p.2) ⊆ {i}} :=
      fun p ⟨h1, h2, _⟩ ↦ isRSMOn_sub_inner hRSM z p
        ⟨h1.trans hAU, h2.trans (hunion ▸ Finset.insert_subset hiU hAU)⟩
    have hlem := lem_ls_marginals (ℓ := ℓz) (g := gz) hdisj
      (hasGradientAt_sub_inner hgrad z xA) hxA_supp (hmin_emb SA)
      (hunion ▸ hxAi_supp) (fun x hx ↦ hxAi_min x (hunion ▸ hx)) hμ hν hRSCz hRSMz
    have hlow : (gz xA i) ^ 2 / (2 * ν) ≤ marginalReturn (supportLossGain ℓz) i A := by
      simpa only [Finset.sum_singleton, hunion, marginalReturn_def] using hlem.1
    have hup : marginalReturn (supportLossGain ℓz) i A ≤ (gz xA i) ^ 2 / (2 * μ) := by
      simpa only [Finset.sum_singleton, hunion, marginalReturn_def] using hlem.2
    have hgz_ne : gz xA i ≠ 0 := by
      intro hzero
      have hmarg_le0 : marginalReturn (supportLossGain ℓz) i A ≤ 0 := by simpa [hzero] using hup
      have hmarg_eq : marginalReturn (supportLossGain ℓz) i A = ℓz xA - ℓz xAi := by
        rw [marginalReturn_def, supportLossGain_eq_sub_of_isMinOn hxAi_supp hxAi_min,
          supportLossGain_eq_sub_of_isMinOn hxA_supp (hmin_emb SA)]; ring
      have hstat_Ai : ∀ j ∈ insert i A, gz xAi j = 0 := fun j hj ↦
        stationarity_on_support (ℓ := ℓz) (g := gz)
          (hasGradientAt_sub_inner hgrad z xAi) hxAi_supp hxAi_min hj
      have hinner0 : ⟪gz xAi, xA - xAi⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j ∈ insert i A
        · simp [hstat_Ai j hj]
        · have hxAj : xA j = 0 :=
            (vecSupport_subset_iff xA A).mp hxA_supp j (fun h ↦ hj (Finset.mem_insert_of_mem h))
          simp [hxAj, (vecSupport_subset_iff xAi (insert i A)).mp hxAi_supp j hj]
      have hrsc_back := isRSCOn_sub_inner hRSC z (xAi, xA)
        ⟨hxAi_supp.trans (Finset.insert_subset hiU hAU), hxA_supp.trans hAU⟩
      have hnorm_sq : ‖xAi - xA‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith : (μ / 2) * ‖xAi - xA‖ ^ 2 ≤ 0) (by linarith)
      have heq_x : xAi = xA := sub_eq_zero.mp (norm_eq_zero.mp
        (by nlinarith [sq_nonneg ‖xAi - xA‖, norm_nonneg (xAi - xA)]))
      have hxAi_i : ES SAi (projS (insert i A) z) ⟨i, Finset.mem_insert_self i A⟩ = 0 := by
        have h1 : xAi i = 0 := heq_x ▸ (vecSupport_subset_iff xA A).mp hxA_supp i hiA
        simpa [xAi, embedSupport_apply, Finset.mem_insert_self i A] using h1
      exact hz (Set.mem_iUnion.mpr ⟨SAi, ⟨⟨i, Finset.mem_insert_self i A⟩, hxAi_i⟩⟩)
    exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hgz_ne) (by positivity)) hlow
  let Triples : Finset ((Finset V × Finset V) × V) :=
    ((U.powerset ×ˢ U.powerset) ×ˢ U).filter fun t ↦ t.1.1 ⊆ t.1.2 ∧ t.2 ∉ t.1.2
  have hmemT : ∀ {A B : Finset V} {i : V}, A ⊆ B → B ⊆ U → i ∈ U → i ∉ B →
      ((A, B), i) ∈ Triples := fun hAB hBU hiU hiB ↦ by
    simp only [Triples, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨⟨hAB.trans hBU, hBU⟩, hiU⟩, hAB, hiB⟩
  have hratio_pos : ∀ t ∈ Triples,
      0 < marginalReturn (supportLossGain ℓz) t.2 t.1.1 /
          marginalReturn (supportLossGain ℓz) t.2 t.1.2 ∧
      0 < marginalReturn (supportLossGain ℓz) t.2 t.1.2 /
          marginalReturn (supportLossGain ℓz) t.2 t.1.1 := by
    intro t ht
    simp only [Triples, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at ht
    rcases ht with ⟨⟨⟨hAU, hBU⟩, hiU⟩, hAB, hiB⟩
    have hposA := hmarg_pos t.1.1 t.2 hAU hiU (fun h ↦ hiB (hAB h))
    have hposB := hmarg_pos t.1.2 t.2 hBU hiU hiB
    exact ⟨div_pos hposA hposB, div_pos hposB hposA⟩
  by_cases hne : Triples.Nonempty
  · let αG : ℝ := Triples.inf' hne (fun t ↦
      marginalReturn (supportLossGain ℓz) t.2 t.1.1 /
        marginalReturn (supportLossGain ℓz) t.2 t.1.2)
    let βG : ℝ := Triples.inf' hne (fun t ↦
      marginalReturn (supportLossGain ℓz) t.2 t.1.2 /
        marginalReturn (supportLossGain ℓz) t.2 t.1.1)
    refine ⟨αG, βG, isWeaklyDRModularOn_iff.mpr
      ⟨isWeaklyDRSubmodularOn_iff.mpr
        ⟨(Finset.lt_inf'_iff hne).mpr fun t ht ↦ (hratio_pos t ht).1,
          fun A B i hAB hBU hiU hiB ↦ (le_div_iff₀ (hmarg_pos B i hBU hiU hiB)).mp
            (Finset.inf'_le _ (hmemT hAB hBU hiU hiB))⟩,
        isWeaklyDRSupermodularOn_iff.mpr
        ⟨(Finset.lt_inf'_iff hne).mpr fun t ht ↦ (hratio_pos t ht).2,
          fun A B i hAB hBU hiU hiB ↦
            (le_div_iff₀ (hmarg_pos A i (hAB.trans hBU) hiU (fun h ↦ hiB (hAB h)))).mp
              (Finset.inf'_le _ (hmemT hAB hBU hiU hiB))⟩⟩⟩
  · refine ⟨1, 1, isWeaklyDRModularOn_iff.mpr
      ⟨isWeaklyDRSubmodularOn_iff.mpr ⟨one_pos,
          fun _ _ _ hAB hBU hiU hiB ↦ absurd ⟨_, hmemT hAB hBU hiU hiB⟩ hne⟩,
        isWeaklyDRSupermodularOn_iff.mpr ⟨one_pos,
          fun _ _ _ hAB hBU hiU hiB ↦ absurd ⟨_, hmemT hAB hBU hiU hiB⟩ hne⟩⟩⟩

/-- Almost-everywhere global weak DR-modularity of `supportLossGain`:
for globally `μ`-strongly convex (`μ > 0`) and `ν`-smooth (`ν > 0`) `L : EuclideanSpace ℝ V → ℝ`
with gradient `g`, and any measure `ℙ ≪ MeasureTheory.volume`, for `ℙ`-almost every `z`, there
exist `αG, βG > 0` such that `supportLossGain (fun x ↦ L x - ⟪z, x⟫_ℝ)` is
`(αG, βG)`-weakly DR-modular. -/
theorem prop_ls_wdr_mod {L : EuclideanSpace ℝ V → ℝ}
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hgrad : ∀ x, HasGradientAt L (g x) x)
    (hRSC : IsRSCOn L g μ Set.univ) (hRSM : IsRSMOn L g ν Set.univ)
    {ℙ : MeasureTheory.Measure (EuclideanSpace ℝ V)}
    (hℙ : ℙ ≪ MeasureTheory.volume) :
    ∀ᵐ z ∂ℙ, ∃ αG βG : ℝ,
      IsWeaklyDRModular (supportLossGain (fun x ↦ L x - ⟪z, x⟫_ℝ)) αG βG := by
  have hU := prop_ls_wdr_mod_on (U := (Finset.univ : Finset V)) hμ hν hgrad
    (fun p _ ↦ hRSC p (Set.mem_univ p)) (fun p _ ↦ hRSM p (Set.mem_univ p)) hℙ
  filter_upwards [hU] with z ⟨αG, βG, hmod⟩
  exact ⟨αG, βG, isWeaklyDRModular_iff_on_univ.mpr hmod⟩

/-- Concrete non-diagonal sanity check on `EuclideanSpace ℝ (Fin 2)`: the coupled strongly
convex smooth quadratic `L x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2` (`μ = 2`, `ν = 6`)
with Lebesgue measure satisfies all hypotheses of `prop_ls_wdr_mod` jointly. -/
theorem prop_ls_wdr_mod_sanity_fin2 :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2
    ∀ᵐ z ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))),
      ∃ αG βG : ℝ,
        IsWeaklyDRModular (supportLossGain (fun x ↦ L x - ⟪z, x⟫_ℝ)) αG βG := by
  intro L
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![4 * x 0 + 2 * x 1, 2 * x 0 + 4 * x 1]
  have hgrad : ∀ x, HasGradientAt L (g x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hall :=
      ((((p0.hasFDerivAt (x := x)).add (p1.hasFDerivAt (x := x))).pow 2).add
        ((p0.hasFDerivAt (x := x)).pow 2)).add ((p1.hasFDerivAt (x := x)).pow 2)
    have hfun :
        (((fun z : EuclideanSpace ℝ (Fin 2) ↦ (p0 z + p1 z) ^ 2) +
          fun z : EuclideanSpace ℝ (Fin 2) ↦ p0 z ^ 2) +
          fun z : EuclideanSpace ℝ (Fin 2) ↦ p1 z ^ 2) = L := by
      funext z; simp [L, p0, p1]
    have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g x) =
        (2 • (p0 x + p1 x) ^ (2 - 1)) • (p0 + p1) +
          (2 • p0 x ^ (2 - 1)) • p0 + (2 • p1 x ^ (2 - 1)) • p1 := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, p0, p1, EuclideanSpace.coe_proj, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, g, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hder, ← hfun]; exact hall
  have hquad : ∀ x y : EuclideanSpace ℝ (Fin 2),
      L y - L x - ⟪g x, y - x⟫_ℝ =
        2 * (y 0 - x 0) ^ 2 + 2 * (y 0 - x 0) * (y 1 - x 1) + 2 * (y 1 - x 1) ^ 2 := fun x y ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, g, Matrix.cons_val_zero, Matrix.cons_val_one, L]; ring
  have hnorm : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖x - y‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := fun x y ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply]; ring
  exact prop_ls_wdr_mod (g := g) (μ := 2) (ν := 6) (by norm_num) (by norm_num) hgrad
    (fun p _ ↦ by
      rw [hquad, hnorm]
      nlinarith [sq_nonneg ((p.2 0 - p.1 0) + (p.2 1 - p.1 1))])
    (fun p _ ↦ by
      rw [hquad, hnorm]
      nlinarith [sq_nonneg ((p.2 0 - p.1 0) - (p.2 1 - p.1 1))])
    MeasureTheory.Measure.AbsolutelyContinuous.rfl

end Prop3And4

section Examples

/-- Range cost regularizer:
`F(S) = max(S) - min(S) + 1` if `S ≠ ∅`, and `F(∅) = 0`. -/
def rangeCost (d : ℕ) (S : Finset (Fin d)) : ℝ :=
  if h : S.Nonempty then ((S.max' h).val - (S.min' h).val + 1 : ℝ) else 0

theorem rangeCost_def (d : ℕ) (S : Finset (Fin d)) :
    rangeCost d S = if h : S.Nonempty then ((S.max' h).val - (S.min' h).val + 1 : ℝ) else 0 := by
  rw [rangeCost]

@[simp]
theorem rangeCost_empty (d : ℕ) : rangeCost d ∅ = 0 := by simp [rangeCost]

@[simp]
theorem rangeCost_of_nonempty {d : ℕ} {S : Finset (Fin d)} (h : S.Nonempty) :
    rangeCost d S = (S.max' h).val - (S.min' h).val + 1 := by simp [rangeCost, h]

theorem rangeCost_monotone (d : ℕ) : Monotone (rangeCost d) := by
  intro A B hAB
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    rw [rangeCost_of_nonempty hA, rangeCost_of_nonempty hB]
    have hmax : ((A.max' hA).val : ℝ) ≤ (B.max' hB).val :=
      Nat.cast_le.mpr (Finset.max'_subset hA hAB)
    have hmin : ((B.min' hB).val : ℝ) ≤ (A.min' hA).val :=
      Nat.cast_le.mpr (Finset.min'_subset hA hAB)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, rangeCost_empty]
    by_cases hB : B.Nonempty
    · rw [rangeCost_of_nonempty hB]
      have hle : ((B.min' hB).val : ℝ) ≤ (B.max' hB).val :=
        Nat.cast_le.mpr (Finset.min'_le B (B.max' hB) (Finset.max'_mem B hB))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, rangeCost_empty]

private lemma rangeCost_marginalReturn_le_sub_one {d : ℕ} (hd : 2 ≤ d)
    {B : Finset (Fin d)} {i : Fin d} :
    marginalReturn (rangeCost d) i B ≤ (d : ℝ) - 1 := by
  rw [marginalReturn_def]
  by_cases hB : B.Nonempty
  · have hBi : (insert i B).Nonempty := Finset.insert_nonempty i B
    rw [rangeCost_of_nonempty hBi, rangeCost_of_nonempty hB]
    have hmax_le : (((insert i B).max' hBi).val : ℝ) + 1 ≤ (d : ℝ) := by
      exact_mod_cast ((insert i B).max' hBi).isLt
    have hmin_nonneg : (0 : ℝ) ≤ ((insert i B).min' hBi).val := Nat.cast_nonneg _
    have hB_le : ((B.min' hB).val : ℝ) ≤ (B.max' hB).val :=
      Nat.cast_le.mpr (Finset.min'_le B (B.max' hB) (Finset.max'_mem B hB))
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, rangeCost_empty, sub_zero,
      rangeCost_of_nonempty (Finset.insert_nonempty i ∅)]
    have hsing : insert i (∅ : Finset (Fin d)) = {i} := rfl
    have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [hsing, Finset.max'_singleton, Finset.min'_singleton, sub_self, zero_add]
    linarith

/-- The range cost regularizer on `Fin d` (`d ≥ 2`) is `(1 / (d - 1))`-weakly DR-submodular. -/
theorem rangeCost_isWeaklyDRSubmodular {d : ℕ} (hd : 2 ≤ d) :
    IsWeaklyDRSubmodular (rangeCost d) (1 / ((d : ℝ) - 1)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [isWeaklyDRSubmodular_iff]
  refine ⟨div_pos one_pos hd_pos, fun A B i hAB _ ↦ ?_⟩
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    have hAi : (insert i A).Nonempty := Finset.insert_nonempty i A
    have hBi : (insert i B).Nonempty := Finset.insert_nonempty i B
    have hAB_max : ((A.max' hA).val : ℝ) ≤ (B.max' hB).val :=
      Nat.cast_le.mpr (Finset.max'_subset hA hAB)
    have hBA_min : ((B.min' hB).val : ℝ) ≤ (A.min' hA).val :=
      Nat.cast_le.mpr (Finset.min'_subset hA hAB)
    have hsubmod : marginalReturn (rangeCost d) i B ≤ marginalReturn (rangeCost d) i A := by
      rw [marginalReturn_def, marginalReturn_def,
        rangeCost_of_nonempty hBi, rangeCost_of_nonempty hB,
        rangeCost_of_nonempty hAi, rangeCost_of_nonempty hA]
      have hmaxAi : ((insert i A).max' hAi).val = max i.val (A.max' hA).val := by
        rw [Finset.max'_insert]; rfl
      have hminAi : ((insert i A).min' hAi).val = min i.val (A.min' hA).val := by
        rw [Finset.min'_insert]; rfl
      have hmaxBi : ((insert i B).max' hBi).val = max i.val (B.max' hB).val := by
        rw [Finset.max'_insert]; rfl
      have hminBi : ((insert i B).min' hBi).val = min i.val (B.min' hB).val := by
        rw [Finset.min'_insert]; rfl
      rw [hmaxAi, hminAi, hmaxBi, hminBi]; push_cast
      have h1 : max (i.val : ℝ) (B.max' hB).val - (B.max' hB).val ≤
          max (i.val : ℝ) (A.max' hA).val - (A.max' hA).val :=
        sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (i.val : ℝ) (A.max' hA).val])
          (by linarith [le_max_right (i.val : ℝ) (A.max' hA).val]))
      have h2 : (B.min' hB).val - min (i.val : ℝ) (B.min' hB).val ≤
          (A.min' hA).val - min (i.val : ℝ) (A.min' hA).val := by
        have : min (i.val : ℝ) (A.min' hA).val - (A.min' hA).val ≤
            min (i.val : ℝ) (B.min' hB).val - (B.min' hB).val :=
          le_sub_iff_add_le.mpr (le_min (by linarith [min_le_left (i.val : ℝ) (A.min' hA).val])
            (by linarith [min_le_right (i.val : ℝ) (A.min' hA).val]))
        linarith
      linarith
    have hα_le_one : 1 / ((d : ℝ) - 1) ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
    exact (mul_le_of_le_one_left ((rangeCost_monotone d).marginalReturn_nonneg i B)
      hα_le_one).trans hsubmod
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    have hmA : marginalReturn (rangeCost d) i ∅ = 1 := by
      rw [marginalReturn_def, rangeCost_empty, sub_zero,
        rangeCost_of_nonempty (Finset.insert_nonempty i ∅)]; simp
    rw [hmA]
    calc (1 / ((d : ℝ) - 1)) * marginalReturn (rangeCost d) i B
        ≤ (1 / ((d : ℝ) - 1)) * ((d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (rangeCost_marginalReturn_le_sub_one hd) (by positivity)
      _ = 1 := by field_simp [hd_pos.ne']

/-- Range cost on `Fin d` with `d ≤ 1` is `1`-weakly DR-submodular (in fact submodular). -/
theorem rangeCost_isWeaklyDRSubmodular_of_le_one {d : ℕ} (hd : d ≤ 1) :
    IsWeaklyDRSubmodular (rangeCost d) 1 := by
  rw [isWeaklyDRSubmodular_iff]
  refine ⟨one_pos, fun A B i hAB hiB ↦ ?_⟩
  have hB_empty : B = ∅ := by
    ext j
    simp only [Finset.notMem_empty, iff_false]
    exact fun hjB ↦ hiB ((Fin.ext (by omega) : j = i) ▸ hjB)
  subst hB_empty
  rw [Finset.subset_empty.mp hAB]; simp

/-- Expensive feature cost regularizer:
`F(S) = λ * (|S| + C(S))`, where `C(S) = b` if `S` hits both `B₁` and `B₂`, `a` if `S` hits
exactly one of `B₁, B₂`, and `0` otherwise. -/
def expensiveFeatureCost {V : Type*} [DecidableEq V] (B₁ B₂ : Finset V)
    (lam a b : ℝ) (S : Finset V) : ℝ :=
  lam * ((S.card : ℝ) +
    if (S ∩ B₁).Nonempty ∧ (S ∩ B₂).Nonempty then b
    else if (S ∩ B₁).Nonempty ∨ (S ∩ B₂).Nonempty then a
    else 0)

theorem expensiveFeatureCost_def {V : Type*} [DecidableEq V] (B₁ B₂ : Finset V) (lam a b : ℝ)
    (S : Finset V) :
    expensiveFeatureCost B₁ B₂ lam a b S =
      lam * ((S.card : ℝ) +
        if (S ∩ B₁).Nonempty ∧ (S ∩ B₂).Nonempty then b
        else if (S ∩ B₁).Nonempty ∨ (S ∩ B₂).Nonempty then a
        else 0) := by
  rw [expensiveFeatureCost]

@[simp]
theorem expensiveFeatureCost_empty {V : Type*} [DecidableEq V] (B₁ B₂ : Finset V) (lam a b : ℝ) :
    expensiveFeatureCost B₁ B₂ lam a b ∅ = 0 := by
  simp [expensiveFeatureCost]

private def penaltyC {V : Type*} [DecidableEq V] (B₁ B₂ : Finset V) (a b : ℝ)
    (S : Finset V) : ℝ :=
  if (S ∩ B₁).Nonempty ∧ (S ∩ B₂).Nonempty then b
  else if (S ∩ B₁).Nonempty ∨ (S ∩ B₂).Nonempty then a
  else 0

private lemma nonempty_insert_inter_iff {V : Type*} [DecidableEq V] (i : V) (S T : Finset V) :
    (insert i S ∩ T).Nonempty ↔ i ∈ T ∨ (S ∩ T).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).1 with rfl | hxS
    · exact Or.inl (Finset.mem_inter.mp hx).2
    · exact Or.inr ⟨x, Finset.mem_inter.mpr ⟨hxS, (Finset.mem_inter.mp hx).2⟩⟩
  · rintro (hiT | ⟨x, hx⟩)
    · exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_insert_self i S, hiT⟩⟩
    · exact ⟨x, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩

private lemma penaltyC_marginal_cases {V : Type*} [DecidableEq V] (B₁ B₂ : Finset V)
    {a b : ℝ} {A B : Finset V} {i : V} (hAB : A ⊆ B) :
    let mA := penaltyC B₁ B₂ a b (insert i A) - penaltyC B₁ B₂ a b A
    let mB := penaltyC B₁ B₂ a b (insert i B) - penaltyC B₁ B₂ a b B
    (mB = 0 ∧ (mA = 0 ∨ mA = a ∨ mA = b - a ∨ mA = b)) ∨
    (mB = a ∧ mA = a) ∨ (mB = b ∧ mA = b) ∨
    (mB = b - a ∧ (mA = a ∨ mA = b - a ∨ mA = b)) := by
  dsimp only [penaltyC]
  simp_rw [nonempty_insert_inter_iff]
  have h1 : (A ∩ B₁).Nonempty → (B ∩ B₁).Nonempty :=
    fun h ↦ h.mono (Finset.inter_subset_inter_right hAB)
  have h2 : (A ∩ B₂).Nonempty → (B ∩ B₂).Nonempty :=
    fun h ↦ h.mono (Finset.inter_subset_inter_right hAB)
  by_cases hA1 : (A ∩ B₁).Nonempty <;> by_cases hA2 : (A ∩ B₂).Nonempty <;>
    by_cases hB1 : (B ∩ B₁).Nonempty <;> by_cases hB2 : (B ∩ B₂).Nonempty <;>
    by_cases hi1 : i ∈ B₁ <;> by_cases hi2 : i ∈ B₂ <;>
    first
    | exact absurd (h1 hA1) hB1
    | exact absurd (h2 hA2) hB2
    | simp [hA1, hA2, hB1, hB2, hi1, hi2]

/-- The expensive feature cost regularizer is non-decreasing when `0 < lam`, `0 ≤ 2 * a`,
and `2 * a < b`. -/
theorem expensiveFeatureCost_monotone {V : Type*} [DecidableEq V] (B₁ B₂ : Finset V)
    {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 ≤ 2 * a) (hab : 2 * a < b) :
    Monotone (expensiveFeatureCost B₁ B₂ lam a b) := by
  intro A B hAB
  change lam * ((A.card : ℝ) + penaltyC B₁ B₂ a b A) ≤ lam * ((B.card : ℝ) + penaltyC B₁ B₂ a b B)
  have hcard : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
  have h1 : (A ∩ B₁).Nonempty → (B ∩ B₁).Nonempty :=
    fun h ↦ h.mono (Finset.inter_subset_inter_right hAB)
  have h2 : (A ∩ B₂).Nonempty → (B ∩ B₂).Nonempty :=
    fun h ↦ h.mono (Finset.inter_subset_inter_right hAB)
  have hpen : penaltyC B₁ B₂ a b A ≤ penaltyC B₁ B₂ a b B := by
    dsimp only [penaltyC]
    by_cases hA1 : (A ∩ B₁).Nonempty <;> by_cases hA2 : (A ∩ B₂).Nonempty <;>
      by_cases hB1 : (B ∩ B₁).Nonempty <;> by_cases hB2 : (B ∩ B₂).Nonempty <;>
      first
      | exact absurd (h1 hA1) hB1
      | exact absurd (h2 hA2) hB2
      | (simp only [hA1, hA2, hB1, hB2, and_self, and_true, and_false, or_self, or_true,
          or_false, ↓reduceIte]; linarith)
  exact mul_le_mul_of_nonneg_left (add_le_add hcard hpen) hlam.le

/-- The expensive feature cost regularizer is `((1 + a) / (1 + (b - a)))`-weakly DR-submodular
whenever `0 < lam`, `0 ≤ 2 * a`, and `2 * a < b`. -/
theorem expensiveFeatureCost_isWeaklyDRSubmodular {V : Type*} [DecidableEq V] (B₁ B₂ : Finset V)
    {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 ≤ 2 * a) (hab : 2 * a < b) :
    IsWeaklyDRSubmodular (expensiveFeatureCost B₁ B₂ lam a b) ((1 + a) / (1 + (b - a))) := by
  have hden : 0 < 1 + (b - a) := by linarith
  have hα_pos : 0 < (1 + a) / (1 + (b - a)) := div_pos (by linarith) hden
  have hα_le1 : (1 + a) / (1 + (b - a)) ≤ 1 := (div_le_one hden).mpr (by linarith)
  rw [isWeaklyDRSubmodular_iff]
  refine ⟨hα_pos, fun A B i hAB hiB ↦ ?_⟩
  have hmarg : ∀ {S : Finset V}, i ∉ S →
      marginalReturn (expensiveFeatureCost B₁ B₂ lam a b) i S =
        lam * (1 + (penaltyC B₁ B₂ a b (insert i S) - penaltyC B₁ B₂ a b S)) := by
    intro S hiS
    rw [marginalReturn_def]
    change lam * (((insert i S).card : ℝ) + penaltyC B₁ B₂ a b (insert i S)) -
        lam * ((S.card : ℝ) + penaltyC B₁ B₂ a b S) = _
    rw [Finset.card_insert_of_notMem hiS]; push_cast; ring
  rw [hmarg (fun h ↦ hiB (hAB h)), hmarg hiB]
  suffices hcore :
      ((1 + a) / (1 + (b - a))) * (1 + (penaltyC B₁ B₂ a b (insert i B) - penaltyC B₁ B₂ a b B)) ≤
        1 + (penaltyC B₁ B₂ a b (insert i A) - penaltyC B₁ B₂ a b A) by
    linarith [mul_le_mul_of_nonneg_left hcore hlam.le]
  rcases penaltyC_marginal_cases B₁ B₂ (a := a) (b := b) (i := i) hAB with
    ⟨hB, hA⟩ | ⟨hB, hA⟩ | ⟨hB, hA⟩ | ⟨hB, hA⟩
  · rw [hB, add_zero, mul_one]; rcases hA with hA | hA | hA | hA <;> rw [hA] <;> linarith
  · rw [hB, hA]; exact mul_le_of_le_one_left (by linarith) hα_le1
  · rw [hB, hA]; exact mul_le_of_le_one_left (by linarith) hα_le1
  · rw [hB, show ((1 + a) / (1 + (b - a))) * (1 + (b - a)) = 1 + a by field_simp [hden.ne']]
    rcases hA with hA | hA | hA <;> rw [hA] <;> linarith

end Examples

end Papers.arxiv_1905_12145
