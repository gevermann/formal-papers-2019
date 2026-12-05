/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Yuval Filmus, Sajin
   Koroth, Or Meir, Toniann Pitassi, "Query-To-Communication Lifting for BPP Using Inner
   Product", lipics-icalp-2019-35, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.35. Original
   paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Uniform

/-!
# Core Definitions for Query-to-Communication Lifting Using Inner Product

This module provides the foundational definitions from Chattopadhyay, Filmus, Koroth, Meir, and
Pitassi, *Query-To-Communication Lifting for BPP Using Inner Product* (ICALP 2019), Sections 1, 2,
and 5, built on canonical `Cslib`, `CslibFrontier`, `PaperLib`, and `Mathlib` carriers.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped Finset

/-! ### Inner product gadget and coordinate projections -/

/-- The inner product (mod 2) gadget `g : {0,1}^b × {0,1}^b → {0,1}`. -/
@[expose] def innerProdGadget (b : ℕ) (x y : BitString b) : Bool :=
  x ⬝ᵥ y

/-- `n` independent copies of the inner product gadget `G = g^n`. -/
@[expose] def gadgetN (n b : ℕ) (x y : Fin n → BitString b) : Fin n → Bool :=
  fun i => innerProdGadget b (x i) (y i)

/-- The inner product gadget restricted to a coordinate subset `I`. -/
@[expose] def gadgetSub {n b : ℕ} (I : Finset (Fin n)) (x y : I → BitString b) : I → Bool :=
  fun i => innerProdGadget b (x i) (y i)

theorem innerProdGadget_apply (b : ℕ) (x y : BitString b) :
    innerProdGadget b x y = x ⬝ᵥ y := rfl

theorem gadgetN_apply (n b : ℕ) (x y : Fin n → BitString b) (i : Fin n) :
    gadgetN n b x y i = x i ⬝ᵥ y i := rfl

theorem gadgetSub_apply {n b : ℕ} (I : Finset (Fin n)) (x y : I → BitString b) (i : I) :
    gadgetSub I x y i = x i ⬝ᵥ y i := rfl

/-- Marginal distribution of `X` on coordinate subset `I`. -/
@[expose] noncomputable def projPMF {n b : ℕ} (X : PMF (Fin n → BitString b))
    (I : Finset (Fin n)) : PMF (I → BitString b) :=
  X.map I.restrict

/-- Marginal distribution on `I ⊆ J` of a distribution supported on `J`-tuples. -/
@[expose] noncomputable def projPMFCoords {n b : ℕ} {J : Finset (Fin n)}
    (X : PMF (J → BitString b)) (I : Finset (Fin n)) (hIJ : I ⊆ J) : PMF (I → BitString b) :=
  X.map (fun x i => x ⟨i.1, hIJ i.2⟩)

/-! ### Blockwise min-entropy density (Definition 3) -/

/-- Definition 3 (`def:3`): `X` taking values in `({0,1}^b)^n` is `δ`-dense if for every
`I ⊆ [n]`, `H_∞(X_I) ≥ δ * b * |I|`. -/
def IsDeltaDense (n b : ℕ) (δ : ℝ) (X : PMF (Fin n → BitString b)) : Prop :=
  ∀ I : Finset (Fin n), δ * (b : ℝ) * (I.card : ℝ) ≤ PMF.minEntropy (projPMF X I)

/-- `δ`-density on a subset `J ⊆ [n]` of coordinates for `X` over `({0,1}^b)^n`. -/
def IsDeltaDenseOn {n : ℕ} (b : ℕ) (δ : ℝ) (J : Finset (Fin n))
    (X : PMF (Fin n → BitString b)) : Prop :=
  ∀ I ⊆ J, δ * (b : ℝ) * (I.card : ℝ) ≤ PMF.minEntropy (projPMF X I)

/-- `δ`-density for a random variable `X` over `({0,1}^b)^J`. -/
def IsDeltaDenseCoords {n : ℕ} (b : ℕ) (δ : ℝ) (J : Finset (Fin n))
    (X : PMF (J → BitString b)) : Prop :=
  ∀ (I : Finset (Fin n)) (hIJ : I ⊆ J),
    δ * (b : ℝ) * (I.card : ℝ) ≤ PMF.minEntropy (projPMFCoords X I hIJ)

theorem isDeltaDense_iff {n b : ℕ} {δ : ℝ} {X : PMF (Fin n → BitString b)} :
    IsDeltaDense n b δ X ↔
      ∀ I : Finset (Fin n), δ * (b : ℝ) * (I.card : ℝ) ≤ PMF.minEntropy (projPMF X I) :=
  Iff.rfl

theorem isDeltaDenseOn_iff {n b : ℕ} {δ : ℝ} {J : Finset (Fin n)}
    {X : PMF (Fin n → BitString b)} :
    IsDeltaDenseOn b δ J X ↔
      ∀ I ⊆ J, δ * (b : ℝ) * (I.card : ℝ) ≤ PMF.minEntropy (projPMF X I) :=
  Iff.rfl

theorem isDeltaDenseCoords_iff {n b : ℕ} {δ : ℝ} {J : Finset (Fin n)}
    {X : PMF (J → BitString b)} :
    IsDeltaDenseCoords b δ J X ↔
      ∀ (I : Finset (Fin n)) (hIJ : I ⊆ J),
        δ * (b : ℝ) * (I.card : ℝ) ≤ PMF.minEntropy (projPMFCoords X I hIJ) :=
  Iff.rfl

theorem projPMF_apply_toReal {n b : ℕ} (X : PMF (Fin n → BitString b))
    (I : Finset (Fin n)) (β : I → BitString b) :
    (projPMF X I β).toReal = (X.toOuterMeasure {x | I.restrict x = β}).toReal := by
  rw [projPMF, ← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply]
  rfl

theorem projPMFCoords_apply_toReal {n b : ℕ} {J : Finset (Fin n)}
    (X : PMF (J → BitString b)) (I : Finset (Fin n)) (hIJ : I ⊆ J) (β : I → BitString b) :
    (projPMFCoords X I hIJ β).toReal =
      (X.toOuterMeasure {x | (fun i : I => x ⟨i.1, hIJ i.2⟩) = β}).toReal := by
  rw [projPMFCoords, ← _root_.PMF.toOuterMeasure_apply_singleton,
    _root_.PMF.toOuterMeasure_map_apply]
  rfl

theorem isDeltaDenseOn_iff_mass_le {n b : ℕ} {δ : ℝ} {J : Finset (Fin n)}
    {X : PMF (Fin n → BitString b)} :
    IsDeltaDenseOn b δ J X ↔
      ∀ I ⊆ J, ∀ α : I → BitString b,
        (projPMF X I α).toReal ≤ (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) := by
  simp only [isDeltaDenseOn_iff, PMF.le_minEntropy_iff]

theorem isDeltaDenseCoords_iff_mass_le {n b : ℕ} {δ : ℝ} {J : Finset (Fin n)}
    {X : PMF (J → BitString b)} :
    IsDeltaDenseCoords b δ J X ↔
      ∀ (I : Finset (Fin n)) (hIJ : I ⊆ J) (α : I → BitString b),
        (projPMFCoords X I hIJ α).toReal ≤ (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) := by
  simp only [isDeltaDenseCoords_iff, PMF.le_minEntropy_iff]

@[simp] theorem isDeltaDense_iff_isDeltaDenseOn_univ {n b : ℕ} {δ : ℝ}
    {X : PMF (Fin n → BitString b)} :
    IsDeltaDense n b δ X ↔ IsDeltaDenseOn b δ Finset.univ X := by
  simp [IsDeltaDense, IsDeltaDenseOn]

theorem isDeltaDenseOn_mono {n b : ℕ} {δ : ℝ} {J₁ J₂ : Finset (Fin n)}
    {X : PMF (Fin n → BitString b)} (hJ : J₁ ⊆ J₂) (hX : IsDeltaDenseOn b δ J₂ X) :
    IsDeltaDenseOn b δ J₁ X :=
  fun I hI => hX I (hI.trans hJ)

theorem isDeltaDenseOn_of_le {n b : ℕ} {δ₁ δ₂ : ℝ} {J : Finset (Fin n)}
    {X : PMF (Fin n → BitString b)} (hδ : δ₁ ≤ δ₂) (hX : IsDeltaDenseOn b δ₂ J X) :
    IsDeltaDenseOn b δ₁ J X := by
  intro I hI
  refine le_trans ?_ (hX I hI)
  gcongr

/-! ### Restrictions and ρ-structuredness (Definitions 4–5) -/

/-- A restriction `ρ ∈ {0, 1, *}^n` represented via `PartialAssignment (Fin n)`. -/
abbrev Restriction (n : ℕ) : Type := PartialAssignment (Fin n)

/-- Definition 4 (`def:4`): fixed coordinates of a restriction `ρ`. -/
@[expose] def fixCoords {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  ρ.support

/-- Definition 4 (`def:4`): free coordinates of a restriction `ρ`. -/
@[expose] def freeCoords {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  ρ.free

@[simp] theorem mem_fixCoords {n : ℕ} {ρ : Restriction n} {i : Fin n} :
    i ∈ fixCoords ρ ↔ (ρ i).isSome :=
  PartialAssignment.mem_support

@[simp] theorem mem_freeCoords {n : ℕ} {ρ : Restriction n} {i : Fin n} :
    i ∈ freeCoords ρ ↔ ρ i = none :=
  PartialAssignment.mem_free

theorem compl_freeCoords {n : ℕ} (ρ : Restriction n) : (freeCoords ρ)ᶜ = fixCoords ρ :=
  PartialAssignment.compl_free ρ

theorem compl_fixCoords {n : ℕ} (ρ : Restriction n) : (fixCoords ρ)ᶜ = freeCoords ρ :=
  PartialAssignment.compl_support ρ

/-- Consistency of a string `z ∈ {0,1}^n` with a restriction `ρ`. -/
def IsConsistent {n : ℕ} (ρ : Restriction n) (z : Fin n → Bool) : Prop :=
  ρ.Agrees z

theorem isConsistent_iff {n : ℕ} {ρ : Restriction n} {z : Fin n → Bool} :
    IsConsistent ρ z ↔ ρ.Agrees z :=
  Iff.rfl

/-- Definition 5 (`def:5`): `X` and `Y` are `ρ`-structured if `X_{free(ρ)}` and `Y_{free(ρ)}`
are `0.9`-dense and `g^{fix(ρ)}(X_{fix(ρ)}, Y_{fix(ρ)}) = ρ_{fix(ρ)}` on the support. -/
structure IsRhoStructured {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) : Prop where
  X_dense : IsDeltaDenseOn b 0.9 (freeCoords ρ) X
  Y_dense : IsDeltaDenseOn b 0.9 (freeCoords ρ) Y
  fixed_eq : ∀ x ∈ X.support, ∀ y ∈ Y.support, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
    ρ i = some v → innerProdGadget b (x i) (y i) = v

/-! ### Badness, pointwise uniformity, and bias (Definitions 6, 9, 16, 18, 20) -/

/-- The event that `g^I(α_I, Y_I) = σ_I`. -/
@[expose] def gadgetEvent {n b : ℕ} (I : Finset (Fin n)) (α : Fin n → BitString b)
    (σ : I → Bool) : Set (Fin n → BitString b) :=
  {y | ∀ i : I, innerProdGadget b (α i.1) (y i.1) = σ i}

/-- Definition 6 / Definition 16 (`def:6`, `def:16`): `α` is `η`-bad for `Y` if there exist
`I ⊆ [n]` and `σ ∈ {0,1}^I` such that either `Pr[g^I(α_I, Y_I) = σ] < 2^{-|I|-1}` or
`Y_{[n] \ I} | g^I(α_I, Y_I) = σ` is not `η`-dense. -/
def IsEtaBad {n b : ℕ} (η : ℝ) (Y : PMF (Fin n → BitString b))
    (α : Fin n → BitString b) : Prop :=
  ∃ (I : Finset (Fin n)) (σ : I → Bool),
    (Y.toOuterMeasure (gadgetEvent I α σ)).toReal < (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ∨
      ∃ hE : ∃ y ∈ gadgetEvent I α σ, y ∈ Y.support,
        ¬ IsDeltaDenseCoords b η (Finset.univ \ I)
          ((Y.filter (gadgetEvent I α σ) hE).map (Finset.univ \ I).restrict)

theorem isEtaBad_iff {n b : ℕ} {η : ℝ} {Y : PMF (Fin n → BitString b)}
    {α : Fin n → BitString b} :
    IsEtaBad η Y α ↔ ∃ (I : Finset (Fin n)) (σ : I → Bool),
      (Y.toOuterMeasure (gadgetEvent I α σ)).toReal < (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ∨
        ∃ hE : ∃ y ∈ gadgetEvent I α σ, y ∈ Y.support,
          ¬ IsDeltaDenseCoords b η (Finset.univ \ I)
            ((Y.filter (gadgetEvent I α σ) hE).map (Finset.univ \ I).restrict) :=
  Iff.rfl

/-- Definition 9 (`def:9`): `V` is `ε`-pointwise close to uniform on `𝒱` if for every `v ∈ 𝒱`,
`Pr[V = v] ∈ (1 ± ε) / |𝒱|`. -/
def IsPointwiseCloseToUniform {α : Type*} [Fintype α]
    (ε : ℝ) (V : PMF α) : Prop :=
  ∀ v : α, (1 - ε) / (Fintype.card α : ℝ) ≤ (V v).toReal ∧
    (V v).toReal ≤ (1 + ε) / (Fintype.card α : ℝ)

theorem isPointwiseCloseToUniform_iff {α : Type*} [Fintype α]
    {ε : ℝ} {V : PMF α} :
    IsPointwiseCloseToUniform ε V ↔
      ∀ v : α, (1 - ε) / (Fintype.card α : ℝ) ≤ (V v).toReal ∧
        (V v).toReal ≤ (1 + ε) / (Fintype.card α : ℝ) :=
  Iff.rfl

/-- Definition 18 (`def:18`): `α` is `ε`-bad for `Y` on `J ⊆ [n]`. -/
def IsEpsBadOn {n b : ℕ} (ε : ℝ) (Y : PMF (Fin n → BitString b))
    (J : Finset (Fin n)) (α : Fin n → BitString b) : Prop :=
  ∃ (βJ : J → BitString b) (I : Finset (Fin n)),
    I.Nonempty ∧ Disjoint I J ∧ ∃ σ : I → Bool,
      |(Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal -
          (2 : ℝ) ^ (-(I.card : ℝ)) * (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal| >
        (2 : ℝ) ^ (-(I.card : ℝ)) * ε

theorem isEpsBadOn_iff {n b : ℕ} {ε : ℝ} {Y : PMF (Fin n → BitString b)}
    {J : Finset (Fin n)} {α : Fin n → BitString b} :
    IsEpsBadOn ε Y J α ↔ ∃ (βJ : J → BitString b) (I : Finset (Fin n)),
      I.Nonempty ∧ Disjoint I J ∧ ∃ σ : I → Bool,
        |(Y.toOuterMeasure ({y | J.restrict y = βJ} ∩ gadgetEvent I α σ)).toReal -
            (2 : ℝ) ^ (-(I.card : ℝ)) * (Y.toOuterMeasure {y | J.restrict y = βJ}).toReal| >
          (2 : ℝ) ^ (-(I.card : ℝ)) * ε :=
  Iff.rfl

/-- Joint slice probability mass `D_{I, β_J}(β_I) = Pr[Y_I = β_I ∧ Y_J = β_J]`. -/
@[expose] noncomputable def jointSlice {n b : ℕ} (Y : PMF (Fin n → BitString b))
    (I J : Finset (Fin n)) (βJ : J → BitString b) : (I → BitString b) → ℝ :=
  fun βI => (Y.toOuterMeasure {y | I.restrict y = βI ∧ J.restrict y = βJ}).toReal

/-- Normalized Hadamard/Fourier coefficient `f̂(γ) = q^{-|I|} ∑_{y ∈ Λ^I} f(y) (-1)^{⟨γ, y⟩}`. -/
@[expose] noncomputable def hadamardCoeff {n b : ℕ} {I : Finset (Fin n)}
    (f : (I → BitString b) → ℝ) (γ : I → BitString b) : ℝ :=
  ((2 : ℝ) ^ (b * I.card))⁻¹ *
    ∑ y : I → BitString b, f y * signVal (∑ i : I, innerProdGadget b (γ i) (y i))

/-- Definition 20 (`def:20`): `α` is `ε`-biased for `Y` with respect to `J ⊆ [n]` if for every
nonempty `I ⊆ [n] \ J` and every `β_J ∈ Λ^J`, `|D̂_{I, β_J}(α_I)| ≤ ε * q^{-1.1 * |I|}`. -/
def IsEpsBiasedWrt {n b : ℕ} (ε : ℝ) (Y : PMF (Fin n → BitString b))
    (J : Finset (Fin n)) (α : Fin n → BitString b) : Prop :=
  ∀ (I : Finset (Fin n)), I.Nonempty → Disjoint I J → ∀ βJ : J → BitString b,
    |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| ≤
      ε * ((2 : ℝ) ^ b) ^ (-((1.1 : ℝ) * (I.card : ℝ)))

theorem isEpsBiasedWrt_iff {n b : ℕ} {ε : ℝ} {Y : PMF (Fin n → BitString b)}
    {J : Finset (Fin n)} {α : Fin n → BitString b} :
    IsEpsBiasedWrt ε Y J α ↔
      ∀ (I : Finset (Fin n)), I.Nonempty → Disjoint I J → ∀ βJ : J → BitString b,
        |hadamardCoeff (jointSlice Y I J βJ) (I.restrict α)| ≤
          ε * ((2 : ℝ) ^ b) ^ (-((1.1 : ℝ) * (I.card : ℝ))) :=
  Iff.rfl

/-! ### Search problems, lifting, and deficiency -/

/-- Search problem `S ⊆ {0,1}^n × O`. -/
abbrev SearchProblem (n : ℕ) (O : Type*) : Type _ :=
  (Fin n → Bool) → O → Prop

/-- Composed search problem `S ∘ G`. -/
@[expose] def composeGadget {n b : ℕ} {O : Type*} (S : SearchProblem n O) :
    (Fin n → BitString b) → (Fin n → BitString b) → O → Prop :=
  fun x y o => S (gadgetN n b x y) o

/-- Deficiency `Δ = 2 * b * |free(ρ)| - H_∞(X_{free(ρ)}) - H_∞(Y_{free(ρ)})` (Sections 3.2, 4.3). -/
@[expose] noncomputable def deficiency {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) : ℝ :=
  2 * (b : ℝ) * ((freeCoords ρ).card : ℝ) -
    PMF.minEntropy (projPMF X (freeCoords ρ)) -
    PMF.minEntropy (projPMF Y (freeCoords ρ))

/-- The preimage `G⁻¹(z) ∩ (𝒳 × 𝒴)` as a `Finset`. -/
@[expose] def gadgetPreimage {n b : ℕ}
    (X Y : Finset (Fin n → BitString b)) (z : Fin n → Bool) :
    Finset ((Fin n → BitString b) × (Fin n → BitString b)) :=
  (X ×ˢ Y).filter (fun p => gadgetN n b p.1 p.2 = z)

@[simp] theorem mem_gadgetPreimage {n b : ℕ}
    {X Y : Finset (Fin n → BitString b)} {z : Fin n → Bool}
    {p : (Fin n → BitString b) × (Fin n → BitString b)} :
    p ∈ gadgetPreimage X Y z ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ gadgetN n b p.1 p.2 = z := by
  simp [gadgetPreimage, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem card_gadgetPreimage {n b : ℕ}
    (X Y : Finset (Fin n → BitString b)) (z : Fin n → Bool) :
    (gadgetPreimage X Y z).card = ∑ x ∈ X, (Y.filter fun y => gadgetN n b x y = z).card := by
  classical
  rw [gadgetPreimage, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

theorem projPMF_bind {n b : ℕ} {β : Type*} (X : PMF (Fin n → BitString b))
    (I : Finset (Fin n)) (k : (I → BitString b) → PMF β) :
    (projPMF X I).bind k = X.bind (fun x => k (I.restrict x)) :=
  PMF.bind_map X I.restrict k

theorem projPMF_map {n b : ℕ} {β : Type*} (X : PMF (Fin n → BitString b))
    (I : Finset (Fin n)) (f : (I → BitString b) → β) :
    (projPMF X I).map f = X.map (fun x => f (I.restrict x)) :=
  PMF.map_comp I.restrict X f

theorem projPMF_uniformOfFinset_toReal {n b : ℕ}
    (𝒳 : Finset (Fin n → BitString b)) (h𝒳 : 𝒳.Nonempty)
    (I : Finset (Fin n)) (β : I → BitString b) :
    (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) I β).toReal =
      (#(𝒳.filter fun x => I.restrict x = β) : ℝ) / (𝒳.card : ℝ) := by
  classical
  rw [projPMF_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  congr 1

end Papers.lipics_icalp_2019_35
