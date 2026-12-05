module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AR. Murugan, J. Dianavinnarasi, C. Ganesa
   Moorthy, "Statistical convergence of nets through directed sets", arXiv:1907.00777,
   https://arxiv.org/abs/1907.00777, DOI: https://doi.org/10.32323/ujma.539127. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.DirectedDensity
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid

/-!
# Directed-Set Asymptotic Density (Murugan–Dianavinnarasi–Moorthy, Sections 1–2)

Formalization of Sections 1–2 of AR. Murugan, J. Dianavinnarasi, and C. Ganesa Moorthy,
*Statistical convergence of nets through directed sets* (`arXiv:1907.00777`), establishing the
standing directed-set conditions (D1)–(D2), empirical and asymptotic densities, concrete Cartesian
product and divisibility directed-set examples, product rules, and condition (*).

## Main declarations

- `Papers.arxiv_1907_00777.IsDirectedDensityBase`: standing assumptions (D1) and (D2) from
  Section 1.
- `Papers.arxiv_1907_00777.lowerDensity`, `Papers.arxiv_1907_00777.upperDensity`,
  `Papers.arxiv_1907_00777.HasDensity`, `Papers.arxiv_1907_00777.lowerDensity_eq_sSup_sInf`,
  `Papers.arxiv_1907_00777.upperDensity_eq_sInf_sSup`,
  `Papers.arxiv_1907_00777.hasDensity_empty` (Definition 2.1).
- `Papers.arxiv_1907_00777.ncard_Iic_finThree_pnat`,
  `Papers.arxiv_1907_00777.hasDensity_diag_finThree_pnat` (Example 2.2).
- `Papers.arxiv_1907_00777.ncard_Iic_pnat`,
  `Papers.arxiv_1907_00777.pnat_density_classical` (Example 2.3).
- `Papers.arxiv_1907_00777.isDirectedDensityBase_prod`,
  `Papers.arxiv_1907_00777.isDirectedDensityBase_pi` (Definition 2.4).
- `Papers.arxiv_1907_00777.hasDensity_prod_univ`,
  `Papers.arxiv_1907_00777.hasDensity_prod_zero` (Remark 2.5).
- `Papers.arxiv_1907_00777.hasDensity_Ici_one_pnat`,
  `Papers.arxiv_1907_00777.hasDensity_compl_Ici_zero_pnat`,
  `Papers.arxiv_1907_00777.hasDensity_Ici_one_pnat_prod`,
  `Papers.arxiv_1907_00777.hasDensity_Ici_one_pnat_pi` (Proposition 2.6).
- `Papers.arxiv_1907_00777.DivPNat`, `Papers.arxiv_1907_00777.DivPNatGtOne`,
  `Papers.arxiv_1907_00777.divPNat_isDirectedDensityBase`,
  `Papers.arxiv_1907_00777.divPNatGtOne_isDirectedDensityBase`,
  `Papers.arxiv_1907_00777.divPNat_Iic_eq_divisors`,
  `Papers.arxiv_1907_00777.divPNat_not_mem_Ici_iff`,
  `Papers.arxiv_1907_00777.divPNat_hasDensity_Ici_one`,
  `Papers.arxiv_1907_00777.divPNat_hasDensity_compl_one`,
  `Papers.arxiv_1907_00777.divPNatGtOne_hasPosUpperUpsetDensity` (Example 2.7).
- `Papers.arxiv_1907_00777.SatisfiesConditionStar` (Definition 2.8).

## Source correspondence (`main.tex`)

- Section 1 (`ll. 141–142`, (D1)–(D2)): `Papers.arxiv_1907_00777.IsDirectedDensityBase`.
- Section 2, Definition 2.1 (`ll. 147–156`): `Papers.arxiv_1907_00777.lowerDensity`,
  `Papers.arxiv_1907_00777.upperDensity`, `Papers.arxiv_1907_00777.HasDensity`,
  `Papers.arxiv_1907_00777.lowerDensity_eq_sSup_sInf`,
  `Papers.arxiv_1907_00777.upperDensity_eq_sInf_sSup`,
  `Papers.arxiv_1907_00777.hasDensity_empty`.
- Section 2, Example 2.2 (`ll. 157–159`): `Papers.arxiv_1907_00777.ncard_Iic_finThree_pnat`,
  `Papers.arxiv_1907_00777.hasDensity_diag_finThree_pnat`.
- Section 2, Example 2.3 (`ll. 160–162`): `Papers.arxiv_1907_00777.ncard_Iic_pnat`,
  `Papers.arxiv_1907_00777.pnat_density_classical`.
- Section 2, Definition 2.4 (`ll. 163–165`):
  `Papers.arxiv_1907_00777.isDirectedDensityBase_prod`,
  `Papers.arxiv_1907_00777.isDirectedDensityBase_pi`.
- Section 2, Remark 2.5 (`ll. 166–168`): `Papers.arxiv_1907_00777.hasDensity_prod_univ`,
  `Papers.arxiv_1907_00777.hasDensity_prod_zero`.
- Section 2, Proposition 2.6 (`ll. 169–173`): `Papers.arxiv_1907_00777.hasDensity_Ici_one_pnat`,
  `Papers.arxiv_1907_00777.hasDensity_compl_Ici_zero_pnat`,
  `Papers.arxiv_1907_00777.hasDensity_Ici_one_pnat_prod`,
  `Papers.arxiv_1907_00777.hasDensity_Ici_one_pnat_pi`.
- Section 2, Example 2.7 (`ll. 174–178`): `Papers.arxiv_1907_00777.DivPNat`,
  `Papers.arxiv_1907_00777.DivPNatGtOne`,
  `Papers.arxiv_1907_00777.divPNat_isDirectedDensityBase`,
  `Papers.arxiv_1907_00777.divPNatGtOne_isDirectedDensityBase`,
  `Papers.arxiv_1907_00777.divPNat_hasDensity_Ici_one`,
  `Papers.arxiv_1907_00777.divPNat_hasDensity_compl_one`,
  `Papers.arxiv_1907_00777.divPNatGtOne_hasPosUpperUpsetDensity`.
- Section 2, Definition 2.8 (`ll. 179–181`): `Papers.arxiv_1907_00777.SatisfiesConditionStar`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_1907_00777/Errata.lean` for
statement discrepancies in Example 2.7 (`main.tex:175–177`, `arXiv:1907.00777`).
-/

public section

open Filter PaperLib.Order Set
open scoped Topology PaperLib.Order

namespace Papers.arxiv_1907_00777

/-! ### Section 1 & Definition 2.1: Directed density bases and asymptotic density -/

section Definitions

/-- Standing assumptions (D1) and (D2) on directed sets considered in `arXiv:1907.00777`:
every principal downset `Set.Iic β` is finite and every principal upset `Set.Ici β` is
infinite. -/
abbrev IsDirectedDensityBase (D : Type*) [Preorder D] : Prop :=
  Nonempty D ∧ IsDirectedOrder D ∧ HasFiniteIic D ∧ HasInfiniteIci D

/-- Lower asymptotic density of a subset `A ⊆ D` (`liminf_{α ∈ D} |A ∩ D_α| / |D_α|`). -/
noncomputable abbrev lowerDensity (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) : ℝ :=
  lowerAsymptoticDensity D A

/-- Upper asymptotic density of a subset `A ⊆ D` (`limsup_{α ∈ D} |A ∩ D_α| / |D_α|`). -/
noncomputable abbrev upperDensity (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) : ℝ :=
  upperAsymptoticDensity D A

/-- Asymptotic density `δ(A; D) = d` (for nonempty `A`, equality of lower and upper densities;
for `A = ∅`, `0` by Definition 2.1). -/
abbrev HasDensity (D : Type*) [Preorder D] [HasFiniteIic D] (A : Set D) (d : ℝ) : Prop :=
  HasAsymptoticDensity D A d

/-- Verification that the explicit `sSup (range β ↦ sInf_{α ≥ β} x_α)` formula in Definition 2.1
matches `Papers.arxiv_1907_00777.lowerDensity`. -/
theorem lowerDensity_eq_sSup_sInf (D : Type*) [Preorder D] [Nonempty D]
    [IsDirectedOrder D] [HasFiniteIic D] (A : Set D) :
    lowerDensity D A =
      sSup (Set.range fun β : D ↦ sInf (empiricalDensity D A '' Set.Ici β)) :=
  lowerAsymptoticDensity_eq_sSup_sInf A

/-- Verification that the explicit `sInf (range β ↦ sSup_{α ≥ β} x_α)` formula in Definition 2.1
matches `Papers.arxiv_1907_00777.upperDensity`. -/
theorem upperDensity_eq_sInf_sSup (D : Type*) [Preorder D] [Nonempty D]
    [IsDirectedOrder D] [HasFiniteIic D] (A : Set D) :
    upperDensity D A =
      sInf (Set.range fun β : D ↦ sSup (empiricalDensity D A '' Set.Ici β)) :=
  upperAsymptoticDensity_eq_sInf_sSup A

/-- Base case of Definition 2.1: the empty set has asymptotic density `0`. -/
theorem hasDensity_empty (D : Type*) [Preorder D] [HasFiniteIic D] : HasDensity D ∅ 0 :=
  hasAsymptoticDensity_empty

/-- Condition (*) from Definition 2.8: every principal upset `Set.Ici γ` has strictly positive
upper asymptotic density. -/
abbrev SatisfiesConditionStar (D : Type*) [Preorder D] [HasFiniteIic D] : Prop :=
  HasPosUpperUpsetDensity D

end Definitions

/-! ### Example 2.2 & Example 2.3: Classical sequences and finite coordinate powers of `ℕ+` -/

section Examples22And23

private def pnatOfNat (k : ℕ) : ℕ+ :=
  if hk : 0 < k then ⟨k, hk⟩ else 1

private lemma pnatOfNat_coe {k : ℕ} (hk : 0 < k) : ((pnatOfNat k : ℕ+) : ℕ) = k := by
  simp [pnatOfNat, hk]

private lemma pnatOfNat_coe_eq (x : ℕ+) : pnatOfNat (x : ℕ) = x :=
  PNat.coe_injective (pnatOfNat_coe x.pos)

/-- Every principal downset in `ℕ+` has cardinality equal to `(y : ℕ)`. -/
theorem ncard_Iic_pnat (y : ℕ+) : (Set.Iic y).ncard = (y : ℕ) := by
  have heq : Set.Iic y = ((Finset.Icc 1 (y : ℕ)).image pnatOfNat : Finset ℕ+) := by
    ext x
    simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hx
      exact ⟨(x : ℕ), ⟨x.pos, hx⟩, pnatOfNat_coe_eq x⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      change ((pnatOfNat k : ℕ+) : ℕ) ≤ (y : ℕ)
      rwa [pnatOfNat_coe hk1]
  have hinj : Set.InjOn pnatOfNat (Finset.Icc 1 (y : ℕ) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have h := congrArg (fun z : ℕ+ ↦ (z : ℕ)) hab
    rwa [pnatOfNat_coe ha.1, pnatOfNat_coe hb.1] at h
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  omega

/-- Classical asymptotic density on `ℕ+`: `HasDensity ℕ+ A d` agrees with convergence of
`|{k ∈ ℕ+ | k ≤ n ∧ k ∈ A}| / n` as `n → ∞`. -/
theorem pnat_density_classical (A : Set ℕ+) (d : ℝ) :
    HasDensity ℕ+ A d ↔
      Filter.Tendsto (fun n : ℕ+ ↦ ((A ∩ Set.Iic n).ncard : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 d) := by
  have heq : empiricalDensity ℕ+ A =
      fun n : ℕ+ ↦ ((A ∩ Set.Iic n).ncard : ℝ) / (n : ℝ) := by
    ext n
    rw [empiricalDensity_def, ncard_Iic_pnat]
  change HasAsymptoticDensity ℕ+ A d ↔ _
  rw [hasAsymptoticDensity_iff, heq]

/-- Cardinality of a principal downset in `Fin 3 → ℕ+` equals `y 0 * y 1 * y 2`. -/
theorem ncard_Iic_finThree_pnat (y : Fin 3 → ℕ+) :
    (Set.Iic y).ncard = (y 0 : ℕ) * (y 1 : ℕ) * (y 2 : ℕ) := by
  rw [ncard_Iic_pi]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, ncard_Iic_pnat, ncard_Iic_pnat, ncard_Iic_pnat, mul_assoc]

/-- On `Fin 3 → ℕ+`, the diagonal set `{(x, x, x) | x ∈ ℕ+}` has asymptotic density `0`. -/
theorem hasDensity_diag_finThree_pnat :
    HasDensity (Fin 3 → ℕ+) {f : Fin 3 → ℕ+ | ∃ x : ℕ+, f = fun _ ↦ x} 0 := by
  let A : Set (Fin 3 → ℕ+) := {f : Fin 3 → ℕ+ | ∃ x : ℕ+, f = fun _ ↦ x}
  change HasAsymptoticDensity (Fin 3 → ℕ+) A 0
  rw [hasAsymptoticDensity_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let y₀ : Fin 3 → ℕ+ := fun _ ↦ (N + 1).succPNat
  refine Filter.eventually_atTop.mpr ⟨y₀, fun y hy ↦ ?_⟩
  let m : ℕ+ := min (y 0) (min (y 1) (y 2))
  have hm_le0 : (m : ℕ) ≤ (y 0 : ℕ) := min_le_left _ _
  have hsub : A ∩ Set.Iic y ⊆ (fun x : ℕ+ ↦ fun _ : Fin 3 ↦ x) '' Set.Iic m := by
    rintro f ⟨⟨x, rfl⟩, hfy⟩
    refine ⟨x, ?_, rfl⟩
    exact le_min (hfy 0) (le_min (hfy 1) (hfy 2))
  have hcard_le : (A ∩ Set.Iic y).ncard ≤ (m : ℕ) := by
    calc (A ∩ Set.Iic y).ncard
        ≤ ((fun x : ℕ+ ↦ fun _ : Fin 3 ↦ x) '' Set.Iic m).ncard :=
          Set.ncard_le_ncard hsub ((HasFiniteIic.finite_Iic m).image _)
      _ ≤ (Set.Iic m).ncard := Set.ncard_image_le (HasFiniteIic.finite_Iic m)
      _ = (m : ℕ) := ncard_Iic_pnat m
  have hy0_pos : (0 : ℝ) < (y 0 : ℕ) := Nat.cast_pos.mpr (y 0).pos
  have hy1_pos : (0 : ℝ) < (y 1 : ℕ) := Nat.cast_pos.mpr (y 1).pos
  have hy2_pos : (0 : ℝ) < (y 2 : ℕ) := Nat.cast_pos.mpr (y 2).pos
  have hle_inv : empiricalDensity (Fin 3 → ℕ+) A y ≤ 1 / ((y 1 : ℝ) * (y 2 : ℝ)) := by
    rw [empiricalDensity_def, ncard_Iic_finThree_pnat]
    push_cast
    have hm_le0R : (m : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hm_le0
    have hnum : ((A ∩ Set.Iic y).ncard : ℝ) ≤ (y 0 : ℝ) :=
      (Nat.cast_le.mpr hcard_le).trans hm_le0R
    calc ((A ∩ Set.Iic y).ncard : ℝ) / ((y 0 : ℝ) * (y 1 : ℝ) * (y 2 : ℝ))
        ≤ (y 0 : ℝ) / ((y 0 : ℝ) * ((y 1 : ℝ) * (y 2 : ℝ))) := by
          rw [mul_assoc]
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / ((y 1 : ℝ) * (y 2 : ℝ)) := by
          field_simp [hy0_pos.ne', hy1_pos.ne', hy2_pos.ne']
  have hy1_ge : ((N : ℝ) + 1) < (y 1 : ℝ) := by
    have h1 : N + 1 < ((N + 1).succPNat : ℕ) := by
      rw [Nat.succPNat_coe]
      omega
    have h2 : N + 1 < (y 1 : ℕ) := h1.trans_le (hy 1)
    exact_mod_cast h2
  have hy2_ge : (1 : ℝ) ≤ (y 2 : ℝ) := by exact_mod_cast (y 2).pos
  have hinv_lt : 1 / ((y 1 : ℝ) * (y 2 : ℝ)) < ε := by
    have hmul : (N : ℝ) + 1 < (y 1 : ℝ) * (y 2 : ℝ) := by
      calc (N : ℝ) + 1 < (y 1 : ℝ) := hy1_ge
        _ = (y 1 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (y 1 : ℝ) * (y 2 : ℝ) := mul_le_mul_of_nonneg_left hy2_ge hy1_pos.le
    exact (one_div_lt_one_div_of_lt (by positivity) hmul).trans hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (empiricalDensity_nonneg _ _ _)]
  exact hle_inv.trans_lt hinv_lt

end Examples22And23

/-! ### Definition 2.4, Remark 2.5 & Proposition 2.6: Product density bases and `ℕ+` powers -/

section ProductsAndProp26

/-- Binary product closure of the standing directed density-base conditions (D1) and (D2). -/
theorem isDirectedDensityBase_prod {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    (h₁ : IsDirectedDensityBase D₁) (h₂ : IsDirectedDensityBase D₂) :
    IsDirectedDensityBase (D₁ × D₂) := by
  rcases h₁ with ⟨⟨d₁⟩, hdir₁, hfin₁, hinf₁⟩
  rcases h₂ with ⟨⟨d₂⟩, hdir₂, hfin₂, hinf₂⟩
  exact ⟨⟨(d₁, d₂)⟩, inferInstance, inferInstance, inferInstance⟩

/-- Finite dependent product closure of the standing directed density-base conditions (D1)–(D2). -/
theorem isDirectedDensityBase_pi {ι : Type*} [Finite ι] [Nonempty ι] {D : ι → Type*}
    [∀ i, Preorder (D i)] (h : ∀ i, IsDirectedDensityBase (D i)) :
    IsDirectedDensityBase (∀ i, D i) := by
  have _hne : ∀ i, Nonempty (D i) := fun i ↦ (h i).1
  have _hdir : ∀ i, IsDirectedOrder (D i) := fun i ↦ (h i).2.1
  have _hfin : ∀ i, HasFiniteIic (D i) := fun i ↦ (h i).2.2.1
  have _hinf : ∀ i, HasInfiniteIci (D i) := fun i ↦ (h i).2.2.2
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- First statement of Remark 2.5: if `δ(A; D₁) = d`, then `δ(A × D₂; D₁ × D₂) = d`. -/
theorem hasDensity_prod_univ {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] {A : Set D₁} {d : ℝ} (hA : HasDensity D₁ A d) :
    HasDensity (D₁ × D₂) (A ×ˢ Set.univ) d :=
  hA.prod_univ

/-- Second statement of Remark 2.5: if `δ(A; D₁) = 0`, then `δ(A × B; D₁ × D₂) = 0` for any
`B ⊆ D₂`. -/
theorem hasDensity_prod_zero {D₁ D₂ : Type*} [Preorder D₁] [Preorder D₂]
    [HasFiniteIic D₁] [HasFiniteIic D₂] {A : Set D₁} (B : Set D₂) (hA : HasDensity D₁ A 0) :
    HasDensity (D₁ × D₂) (A ×ˢ B) 0 :=
  hA.prod_zero_left B

/-- Proposition 2.6 for `ℕ+`: every principal upset has density `1`. -/
theorem hasDensity_Ici_one_pnat (γ : ℕ+) : HasDensity ℕ+ (Set.Ici γ) 1 :=
  PNat.hasAsymptoticDensity_Ici γ

/-- Proposition 2.6 complement form for `ℕ+`: `{α | ¬ γ ≤ α}` has density `0`. -/
theorem hasDensity_compl_Ici_zero_pnat (γ : ℕ+) : HasDensity ℕ+ {α : ℕ+ | ¬ γ ≤ α} 0 := by
  simpa [Set.compl_def, sub_self] using (PNat.hasAsymptoticDensity_Ici γ).compl

/-- Proposition 2.6 for `ℕ+ × ℕ+`: every principal upset has density `1` and its complement has
density `0`. -/
theorem hasDensity_Ici_one_pnat_prod (γ : ℕ+ × ℕ+) :
    HasDensity (ℕ+ × ℕ+) {p : ℕ+ × ℕ+ | ¬ γ ≤ p} 0 ∧
      HasDensity (ℕ+ × ℕ+) (Set.Ici γ) 1 := by
  have hIci : HasDensity (ℕ+ × ℕ+) (Set.Ici γ) 1 := by
    rw [Set.Ici_prod_eq]
    simpa only [mul_one] using
      (PNat.hasAsymptoticDensity_Ici γ.1).prod (PNat.hasAsymptoticDensity_Ici γ.2)
  exact ⟨by simpa [Set.compl_def, sub_self] using hIci.compl, hIci⟩

/-- Proposition 2.6 for any finite product `Fin k → ℕ+`: every principal upset has density `1`
and its complement has density `0`. -/
theorem hasDensity_Ici_one_pnat_pi {k : ℕ} (γ : Fin k → ℕ+) :
    HasDensity (Fin k → ℕ+) {f : Fin k → ℕ+ | ¬ γ ≤ f} 0 ∧
      HasDensity (Fin k → ℕ+) (Set.Ici γ) 1 := by
  have hIci : HasDensity (Fin k → ℕ+) (Set.Ici γ) 1 := by
    have hemp : empiricalDensity (Fin k → ℕ+) (Set.Ici γ) =
        fun f : Fin k → ℕ+ ↦ ∏ j : Fin k, empiricalDensity ℕ+ (Set.Ici (γ j)) (f j) := by
      ext f
      rw [← Set.pi_univ_Ici, empiricalDensity_pi_univ]
    change HasAsymptoticDensity (Fin k → ℕ+) (Set.Ici γ) 1
    rw [hasAsymptoticDensity_iff, hemp]
    have hprod : Filter.Tendsto
        (fun f : Fin k → ℕ+ ↦ ∏ j : Fin k, empiricalDensity ℕ+ (Set.Ici (γ j)) (f j))
        Filter.atTop (𝓝 (∏ j : Fin k, (1 : ℝ))) := by
      refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
      have hj : Filter.Tendsto (fun n : ℕ+ ↦ empiricalDensity ℕ+ (Set.Ici (γ j)) n)
          Filter.atTop (𝓝 1) :=
        (hasAsymptoticDensity_iff _ _ 1).mp (PNat.hasAsymptoticDensity_Ici (γ j))
      have hev : Filter.Tendsto (fun f : Fin k → ℕ+ ↦ f j) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop]
        intro b
        refine Filter.eventually_atTop.mpr ⟨Function.update (fun _ ↦ 1) j b, fun f hf ↦ ?_⟩
        simpa only [Function.update_self] using hf j
      exact hj.comp hev
    simpa only [Finset.prod_const_one] using hprod
  exact ⟨by simpa [Set.compl_def, sub_self] using hIci.compl, hIci⟩

end ProductsAndProp26

/-! ### Example 2.7: Positive integers ordered by divisibility -/

section DivisibilityOrder

/-- Positive integers ordered by divisibility: `m ≤ n ↔ (m : ℕ) ∣ (n : ℕ)`. -/
@[ext]
structure DivPNat where
  /-- Underlying positive natural number. -/
  val : ℕ+
  deriving DecidableEq

/-- Positive integers greater than `1`, ordered by divisibility. -/
@[ext]
structure DivPNatGtOne where
  /-- Underlying positive natural number. -/
  val : ℕ+
  /-- Strict lower bound `1 < val`. -/
  one_lt : (1 : ℕ+) < val
  deriving DecidableEq

namespace DivPNat

instance : Nonempty DivPNat := ⟨⟨1⟩⟩

instance : PartialOrder DivPNat where
  le a b := (a.val : ℕ) ∣ (b.val : ℕ)
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm a b hab hba := by
    ext
    exact PNat.coe_injective (Nat.dvd_antisymm hab hba)

@[simp, grind =]
lemma le_iff (a b : DivPNat) : a ≤ b ↔ (a.val : ℕ) ∣ (b.val : ℕ) :=
  Iff.rfl

instance : IsDirectedOrder DivPNat where
  directed a b := by
    let l := Nat.lcm (a.val : ℕ) (b.val : ℕ)
    have hl : 0 < l := Nat.lcm_pos a.val.pos b.val.pos
    refine ⟨⟨⟨l, hl⟩⟩, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩

private def ofNat (d : ℕ) : DivPNat := ⟨pnatOfNat d⟩

private lemma ofNat_coe {d : ℕ} (hd : 0 < d) : ((ofNat d).val : ℕ) = d :=
  pnatOfNat_coe hd

private lemma ofNat_val (x : DivPNat) : ofNat (x.val : ℕ) = x := by
  ext
  exact pnatOfNat_coe_eq x.val

instance : HasFiniteIic DivPNat where
  finite_Iic m := by
    have heq : Set.Iic m = (Finset.image ofNat (m.val : ℕ).divisors : Finset DivPNat) := by
      ext x
      simp only [Set.mem_Iic, le_iff, Finset.mem_coe, Finset.mem_image, Nat.mem_divisors]
      constructor
      · intro hx
        exact ⟨(x.val : ℕ), ⟨hx, m.val.ne_zero⟩, ofNat_val x⟩
      · rintro ⟨d, ⟨hd_dvd, _⟩, rfl⟩
        have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd m.val.pos
        rwa [ofNat_coe hdp]
    rw [heq]
    exact Finset.finite_toSet _

instance : HasInfiniteIci DivPNat where
  infinite_Ici m := Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ (⟨⟨(k + 1) * (m.val : ℕ), Nat.mul_pos (Nat.succ_pos k) m.val.pos⟩⟩ :
      DivPNat))
    (fun a b hab ↦ by
      have h1 : (a + 1) * (m.val : ℕ) = (b + 1) * (m.val : ℕ) :=
        congrArg (fun x : DivPNat ↦ (x.val : ℕ)) hab
      exact Nat.succ_injective (mul_right_cancel₀ m.val.ne_zero h1))
    (fun k ↦ by
      change (m.val : ℕ) ∣ (k + 1) * (m.val : ℕ)
      exact dvd_mul_left _ _)

/-- The principal downset of `m` in `(ℕ+, ∣)` corresponds bijectively to `(m.val : ℕ).divisors`. -/
theorem ncard_Iic_eq_card_divisors (m : DivPNat) :
    (Set.Iic m).ncard = (m.val : ℕ).divisors.card := by
  have heq : Set.Iic m = (Finset.image ofNat (m.val : ℕ).divisors : Finset DivPNat) := by
    ext x
    simp only [Set.mem_Iic, le_iff, Finset.mem_coe, Finset.mem_image, Nat.mem_divisors]
    constructor
    · intro hx
      exact ⟨(x.val : ℕ), ⟨hx, m.val.ne_zero⟩, ofNat_val x⟩
    · rintro ⟨d, ⟨hd_dvd, _⟩, rfl⟩
      have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd m.val.pos
      rwa [ofNat_coe hdp]
  have hinj : Set.InjOn ofNat ((m.val : ℕ).divisors : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Nat.mem_divisors] at ha hb
    have hap : 0 < a := Nat.pos_of_dvd_of_pos ha.1 m.val.pos
    have hbp : 0 < b := Nat.pos_of_dvd_of_pos hb.1 m.val.pos
    have h := congrArg (fun x : DivPNat ↦ (x.val : ℕ)) hab
    rwa [ofNat_coe hap, ofNat_coe hbp] at h
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

/-- The principal downset of `m` in `DivPNat` equals the embedded `Nat.divisors` set. -/
theorem divPNat_Iic_eq_divisors (m : DivPNat) :
    (Set.Iic m : Set DivPNat) = {d : DivPNat | (d.val : ℕ) ∈ (m.val : ℕ).divisors} := by
  ext d
  simp [Nat.mem_divisors, m.val.ne_zero]

private lemma card_divisors_filter_not_prime_pow {m p e : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    ((m.divisors.filter fun d ↦ ¬ p ^ e ∣ d).card : ℝ) / (m.divisors.card : ℝ) ≤
      (e : ℝ) / ((m.factorization p : ℝ) + 1) := by
  let a := m.factorization p
  let q := m / p ^ a
  have hpa : p ^ a * q = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : Nat.Coprime (p ^ a) q := (Nat.coprime_ordCompl hp hm).pow_left a
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpa
    exact hm hpa.symm
  let f : ℕ × ℕ → ℕ := fun x ↦ p ^ x.1 * x.2
  let S := Finset.range e ×ˢ q.divisors
  have hsub : m.divisors.filter (fun d ↦ ¬ p ^ e ∣ d) ⊆ S.image f := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hd_dvd, -⟩, hd_not⟩
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd_dvd
    let t := d.factorization p
    have ht_lt : t < e := by
      by_contra! hle
      exact hd_not ((hp.pow_dvd_iff_le_factorization hd0).mpr hle)
    let r := d / p ^ t
    have hder : p ^ t * r = d := Nat.ordProj_mul_ordCompl_eq_self d p
    have hr_dvd_d : r ∣ d := Nat.div_dvd_of_dvd ((hp.pow_dvd_iff_le_factorization hd0).mpr le_rfl)
    have hr_dvd_m : r ∣ m := dvd_trans hr_dvd_d hd_dvd
    have hr_cop : Nat.Coprime r (p ^ a) := (Nat.coprime_ordCompl hp hd0).symm.pow_right a
    have hr_dvd_q : r ∣ q := hr_cop.dvd_of_dvd_mul_left (hpa.symm ▸ hr_dvd_m)
    rw [Finset.mem_image]
    exact ⟨(t, r), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ht_lt, Nat.mem_divisors.mpr ⟨hr_dvd_q, hq0⟩⟩, hder⟩
  have hcard_le : (m.divisors.filter fun d ↦ ¬ p ^ e ∣ d).card ≤ e * q.divisors.card := by
    calc (m.divisors.filter fun d ↦ ¬ p ^ e ∣ d).card
        ≤ (S.image f).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ = e * q.divisors.card := by rw [Finset.card_product, Finset.card_range]
  have hm_card : m.divisors.card = (a + 1) * q.divisors.card := by
    have h1 := hcop.card_divisors_mul
    rw [hpa] at h1
    rw [h1, Nat.card_divisors (pow_ne_zero a hp.ne_zero)]
    by_cases ha0 : a = 0
    · simp [ha0]
    · simp [Nat.primeFactors_prime_pow ha0 hp, Nat.Prime.factorization hp, a]
  have hq_pos : 0 < (q.divisors.card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_pos]
    exact ⟨1, Nat.one_mem_divisors.mpr hq0⟩
  have hleR : ((m.divisors.filter fun d ↦ ¬ p ^ e ∣ d).card : ℝ) ≤
      (e : ℝ) * (q.divisors.card : ℝ) := by
    exact_mod_cast hcard_le
  have hm_cardR : (m.divisors.card : ℝ) = ((a : ℝ) + 1) * (q.divisors.card : ℝ) := by
    exact_mod_cast hm_card
  rw [hm_cardR, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((m.divisors.filter fun d ↦ ¬ p ^ e ∣ d).card : ℝ) * ((a : ℝ) + 1)
      ≤ ((e : ℝ) * (q.divisors.card : ℝ)) * ((a : ℝ) + 1) := by gcongr
    _ = (e : ℝ) * (((a : ℝ) + 1) * (q.divisors.card : ℝ)) := by ring

/-- On `(ℕ+, ∣)`, every principal upset `Set.Ici k` has asymptotic density `1` (and hence its
complement has density `0`, so `(ℕ+, ∣)` satisfies condition (*)). -/
theorem hasDensity_Ici_one (k : DivPNat) : HasDensity DivPNat (Set.Ici k) 1 := by
  have hzero : HasDensity DivPNat (Set.Ici k)ᶜ 0 := by
    change HasAsymptoticDensity DivPNat (Set.Ici k)ᶜ 0
    rw [hasAsymptoticDensity_iff, Metric.tendsto_nhds]
    intro ε hε
    let P := (k.val : ℕ).primeFactors
    have hP_pos : ∀ p ∈ P, 1 ≤ (k.val : ℕ).factorization p := fun p hp ↦
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd k.val.ne_zero
        (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨a, ha⟩ := exists_nat_gt ((P.card : ℝ) / ε)
    let βval : ℕ := (k.val : ℕ) ^ (a + 1)
    have hβ_pos : 0 < βval := pow_pos k.val.pos _
    let β : DivPNat := ⟨⟨βval, hβ_pos⟩⟩
    refine Filter.eventually_atTop.mpr ⟨β, fun m hm ↦ ?_⟩
    have hk_pow_dvd : (k.val : ℕ) ^ (a + 1) ∣ (m.val : ℕ) := hm
    have hinter_le : ((Set.Ici k)ᶜ ∩ Set.Iic m).ncard ≤
        ∑ p ∈ P, ((m.val : ℕ).divisors.filter
          fun d ↦ ¬ p ^ ((k.val : ℕ).factorization p) ∣ d).card := by
      let S : Finset DivPNat := P.biUnion fun p ↦
        ((m.val : ℕ).divisors.filter
          fun d ↦ ¬ p ^ ((k.val : ℕ).factorization p) ∣ d).image ofNat
      have hsub : (Set.Ici k)ᶜ ∩ Set.Iic m ⊆ (S : Set DivPNat) := by
        intro d ⟨hd_not, hd_le⟩
        have hd_mem : (d.val : ℕ) ∈ (m.val : ℕ).divisors :=
          Nat.mem_divisors.mpr ⟨hd_le, m.val.ne_zero⟩
        have hex_p : ∃ p ∈ P, ¬ p ^ ((k.val : ℕ).factorization p) ∣ (d.val : ℕ) := by
          by_contra! hall
          apply hd_not
          change (k.val : ℕ) ∣ (d.val : ℕ)
          rw [← Nat.factorization_le_iff_dvd k.val.ne_zero d.val.ne_zero]
          intro p
          by_cases hpP : p ∈ P
          · exact ((Nat.prime_of_mem_primeFactors hpP).pow_dvd_iff_le_factorization
              d.val.ne_zero).mp (hall p hpP)
          · have hfp0 : (k.val : ℕ).factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (by simpa [P, Nat.support_factorization] using hpP)
            simp [hfp0]
        obtain ⟨p, hpP, hp_not⟩ := hex_p
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨p, hpP, Finset.mem_image.mpr
          ⟨(d.val : ℕ), Finset.mem_filter.mpr ⟨hd_mem, hp_not⟩, ofNat_val d⟩⟩
      calc ((Set.Ici k)ᶜ ∩ Set.Iic m).ncard
          ≤ (S : Set DivPNat).ncard := Set.ncard_le_ncard hsub S.finite_toSet
        _ = S.card := Set.ncard_coe_finset S
        _ ≤ ∑ p ∈ P, (((m.val : ℕ).divisors.filter fun d ↦
              ¬ p ^ ((k.val : ℕ).factorization p) ∣ d).image ofNat).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, ((m.val : ℕ).divisors.filter fun d ↦
              ¬ p ^ ((k.val : ℕ).factorization p) ∣ d).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    have hden_pos : (0 : ℝ) < ((Set.Iic m).ncard : ℝ) := Nat.cast_pos.mpr (ncard_Iic_pos m)
    have hemp_le : empiricalDensity DivPNat (Set.Ici k)ᶜ m ≤ (P.card : ℝ) / ((a : ℝ) + 1) := by
      rw [empiricalDensity_def, ncard_Iic_eq_card_divisors]
      calc (((Set.Ici k)ᶜ ∩ Set.Iic m).ncard : ℝ) / ((m.val : ℕ).divisors.card : ℝ)
          ≤ (∑ p ∈ P, (((m.val : ℕ).divisors.filter fun d ↦
                ¬ p ^ ((k.val : ℕ).factorization p) ∣ d).card : ℝ)) /
              ((m.val : ℕ).divisors.card : ℝ) := by
            gcongr
            exact_mod_cast hinter_le
        _ = ∑ p ∈ P, (((m.val : ℕ).divisors.filter fun d ↦
                ¬ p ^ ((k.val : ℕ).factorization p) ∣ d).card : ℝ) /
              ((m.val : ℕ).divisors.card : ℝ) := by
            rw [Finset.sum_div]
        _ ≤ ∑ p ∈ P, ((k.val : ℕ).factorization p : ℝ) /
              (((m.val : ℕ).factorization p : ℝ) + 1) := by
            refine Finset.sum_le_sum fun p hpP ↦ ?_
            exact card_divisors_filter_not_prime_pow m.val.ne_zero
              (Nat.prime_of_mem_primeFactors hpP)
        _ ≤ ∑ _p ∈ P, (1 : ℝ) / ((a : ℝ) + 1) := by
            refine Finset.sum_le_sum fun p hpP ↦ ?_
            let e := (k.val : ℕ).factorization p
            have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (hP_pos p hpP)
            have hm_ge : (a + 1) * e ≤ (m.val : ℕ).factorization p := by
              have hfac := (Nat.prime_of_mem_primeFactors hpP).pow_dvd_iff_le_factorization
                (k := (a + 1) * e) m.val.ne_zero
              have hpow : p ^ ((a + 1) * e) ∣ (m.val : ℕ) := by
                have h1 : p ^ e ∣ (k.val : ℕ) :=
                  ((Nat.prime_of_mem_primeFactors hpP).pow_dvd_iff_le_factorization
                    k.val.ne_zero).mpr le_rfl
                have h2 : (p ^ e) ^ (a + 1) ∣ (k.val : ℕ) ^ (a + 1) := pow_dvd_pow_of_dvd h1 _
                rw [← pow_mul, mul_comm] at h2
                exact h2.trans hk_pow_dvd
              exact hfac.mp hpow
            have hm_geR : ((a : ℝ) + 1) * (e : ℝ) ≤ ((m.val : ℕ).factorization p : ℝ) := by
              exact_mod_cast hm_ge
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ = (P.card : ℝ) / ((a : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have ha_lt : (P.card : ℝ) / ((a : ℝ) + 1) < ε := by
      have ha1 : (P.card : ℝ) / ε < (a : ℝ) + 1 := ha.trans (lt_add_one _)
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) + 1)).mpr <|
        (mul_comm ((a : ℝ) + 1) ε) ▸ ((div_lt_iff₀ hε).mp ha1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (empiricalDensity_nonneg _ _ _)]
    exact hemp_le.trans_lt ha_lt
  simpa only [compl_compl, sub_zero] using hzero.compl

instance : HasPosUpperUpsetDensity DivPNat :=
  { pos_upperDensity_Ici := fun γ ↦ by
      have h1 := ((hasAsymptoticDensity_iff_lower_eq_upper (Set.Ici γ) 1).mp
        (hasDensity_Ici_one γ)).2
      rw [h1]
      exact zero_lt_one }

end DivPNat

namespace DivPNatGtOne

instance : Nonempty DivPNatGtOne := ⟨⟨2, by decide⟩⟩

instance : PartialOrder DivPNatGtOne where
  le a b := (a.val : ℕ) ∣ (b.val : ℕ)
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm a b hab hba := by
    ext
    exact PNat.coe_injective (Nat.dvd_antisymm hab hba)

@[simp, grind =]
lemma le_iff (a b : DivPNatGtOne) : a ≤ b ↔ (a.val : ℕ) ∣ (b.val : ℕ) :=
  Iff.rfl

instance : IsDirectedOrder DivPNatGtOne where
  directed a b := by
    let l := Nat.lcm (a.val : ℕ) (b.val : ℕ)
    have hl : 0 < l := Nat.lcm_pos a.val.pos b.val.pos
    have hgt : (1 : ℕ+) < ⟨l, hl⟩ := by
      change (1 : ℕ) < l
      exact lt_of_lt_of_le a.one_lt (Nat.le_of_dvd hl (Nat.dvd_lcm_left _ _))
    refine ⟨⟨⟨l, hl⟩, hgt⟩, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩

private def ofNat (d : ℕ) : DivPNatGtOne :=
  if hd : 1 < d then ⟨⟨d, lt_trans Nat.zero_lt_one hd⟩, hd⟩ else ⟨2, by decide⟩

private lemma ofNat_coe {d : ℕ} (hd : 1 < d) : ((ofNat d).val : ℕ) = d := by
  simp [ofNat, hd]

private lemma ofNat_val (x : DivPNatGtOne) : ofNat (x.val : ℕ) = x :=
  DivPNatGtOne.ext (PNat.coe_injective (ofNat_coe x.one_lt))

instance : HasFiniteIic DivPNatGtOne where
  finite_Iic m := by
    have heq : Set.Iic m = (Finset.image ofNat ((m.val : ℕ).divisors.filter (1 < ·)) :
        Finset DivPNatGtOne) := by
      ext x
      simp only [Set.mem_Iic, le_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
        Nat.mem_divisors]
      constructor
      · intro hx
        exact ⟨(x.val : ℕ), ⟨⟨hx, m.val.ne_zero⟩, x.one_lt⟩, ofNat_val x⟩
      · rintro ⟨d, ⟨⟨hd_dvd, _⟩, hd1⟩, rfl⟩
        rwa [ofNat_coe hd1]
    rw [heq]
    exact Finset.finite_toSet _

instance : HasInfiniteIci DivPNatGtOne where
  infinite_Ici m := Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦
      let v : ℕ := (k + 1) * (m.val : ℕ)
      have hv : 1 < v := by
        have hm1 : 1 < (m.val : ℕ) := m.one_lt
        exact lt_of_lt_of_le hm1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
      (⟨⟨v, lt_trans Nat.zero_lt_one hv⟩, hv⟩ : DivPNatGtOne))
    (fun a b hab ↦ by
      have h1 : (a + 1) * (m.val : ℕ) = (b + 1) * (m.val : ℕ) :=
        congrArg (fun x : DivPNatGtOne ↦ (x.val : ℕ)) hab
      exact Nat.succ_injective (mul_right_cancel₀ m.val.ne_zero h1))
    (fun k ↦ by
      change (m.val : ℕ) ∣ (k + 1) * (m.val : ℕ)
      exact dvd_mul_left _ _)

private def toDivPNat (x : DivPNatGtOne) : DivPNat := ⟨x.val⟩

private lemma toDivPNat_injective : Function.Injective toDivPNat := fun _ _ hab ↦ by
  ext
  exact PNat.coe_injective (congrArg (fun z : DivPNat ↦ (z.val : ℕ)) hab)

/-- Every principal upset `Set.Ici γ` in `DivPNatGtOne = (ℕ+ \ {1}, ∣)` has asymptotic density `1`,
and in particular `upperDensity > 0` (`1 > 0`). -/
theorem hasDensity_Ici_one (γ : DivPNatGtOne) : HasDensity DivPNatGtOne (Set.Ici γ) 1 := by
  let g : DivPNatGtOne → DivPNat := toDivPNat
  have hinj := toDivPNat_injective
  have hinter_eq : ∀ m : DivPNatGtOne,
      (Set.Ici γ ∩ Set.Iic m).ncard = (Set.Ici (g γ) ∩ Set.Iic (g m)).ncard := by
    intro m
    have himg : Set.Ici (g γ) ∩ Set.Iic (g m) = g '' (Set.Ici γ ∩ Set.Iic m) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_image]
      constructor
      · rintro ⟨hz1, hz2⟩
        have hz_gt : (1 : ℕ) < (z.val : ℕ) := lt_of_lt_of_le γ.one_lt (Nat.le_of_dvd z.val.pos hz1)
        exact ⟨⟨z.val, hz_gt⟩, ⟨hz1, hz2⟩, rfl⟩
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨hx1, hx2⟩
    rw [himg, Set.ncard_image_of_injective _ hinj]
  have hden_le : ∀ m : DivPNatGtOne,
      (Set.Iic m).ncard ≤ (Set.Iic (g m)).ncard := by
    intro m
    have himg : g '' Set.Iic m ⊆ Set.Iic (g m) := by
      rintro z ⟨x, hx, rfl⟩
      exact hx
    rw [← Set.ncard_image_of_injective (Set.Iic m) hinj]
    exact Set.ncard_le_ncard himg (HasFiniteIic.finite_Iic (g m))
  have hemp_ge : ∀ m : DivPNatGtOne,
      empiricalDensity DivPNat (Set.Ici (g γ)) (g m) ≤
        empiricalDensity DivPNatGtOne (Set.Ici γ) m := by
    intro m
    rw [empiricalDensity_def, empiricalDensity_def, hinter_eq m]
    have hnum_nonneg : (0 : ℝ) ≤ ((Set.Ici (g γ) ∩ Set.Iic (g m)).ncard : ℝ) :=
      Nat.cast_nonneg _
    have hden_pos : (0 : ℝ) < ((Set.Iic m).ncard : ℝ) :=
      Nat.cast_pos.mpr (ncard_Iic_pos m)
    have hden_leR : ((Set.Iic m).ncard : ℝ) ≤ ((Set.Iic (g m)).ncard : ℝ) := by
      exact_mod_cast hden_le m
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_leR
  have hg_tend : Filter.Tendsto g Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    by_cases hb1 : (1 : ℕ+) < b.val
    · refine Filter.eventually_atTop.mpr ⟨⟨b.val, hb1⟩, fun m hm ↦ hm⟩
    · have hb_eq1 : (b.val : ℕ) = 1 := by
        have hbp : 0 < (b.val : ℕ) := b.val.pos
        have hb_le : (b.val : ℕ) ≤ 1 := not_lt.mp hb1
        omega
      refine Filter.eventually_atTop.mpr ⟨⟨2, by decide⟩, fun m _ ↦ ?_⟩
      change (b.val : ℕ) ∣ (m.val : ℕ)
      rw [hb_eq1]
      exact one_dvd _
  have hlim1 : Filter.Tendsto (fun m : DivPNatGtOne ↦
      empiricalDensity DivPNat (Set.Ici (g γ)) (g m)) Filter.atTop (𝓝 1) :=
    ((hasAsymptoticDensity_iff DivPNat (Set.Ici (g γ)) 1).mp
      (DivPNat.hasDensity_Ici_one (g γ))).comp hg_tend
  change HasAsymptoticDensity DivPNatGtOne (Set.Ici γ) 1
  rw [hasAsymptoticDensity_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim1 tendsto_const_nhds
    hemp_ge (empiricalDensity_le_one DivPNatGtOne (Set.Ici γ))

instance : HasPosUpperUpsetDensity DivPNatGtOne :=
  { pos_upperDensity_Ici := fun γ ↦ by
      have h1 := ((hasAsymptoticDensity_iff_lower_eq_upper (Set.Ici γ) 1).mp
        (hasDensity_Ici_one γ)).2
      rw [h1]
      exact zero_lt_one }

end DivPNatGtOne

/-- `(ℕ+, ∣)` satisfies the standing directed density-base conditions (D1) and (D2). -/
theorem divPNat_isDirectedDensityBase : IsDirectedDensityBase DivPNat :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `(ℕ+ \ {1}, ∣)` satisfies the standing directed density-base conditions (D1) and (D2). -/
theorem divPNatGtOne_isDirectedDensityBase : IsDirectedDensityBase DivPNatGtOne :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- In `(ℕ+, ∣)`, `{n | ¬ (k ≤ n)}` is precisely `{n | ¬ ((k.val : ℕ) ∣ (n.val : ℕ))}`. -/
theorem divPNat_not_mem_Ici_iff (k n : DivPNat) :
    n ∉ Set.Ici k ↔ ¬ ((k.val : ℕ) ∣ (n.val : ℕ)) :=
  Iff.rfl

/-- Positive density claim in Example 2.7 for `(ℕ+, ∣)`: `{n ∈ ℕ+ | ¬ (1 ≤ n)}` is empty and
every principal upset `Set.Ici k` has asymptotic density `1`. -/
theorem divPNat_hasDensity_Ici_one (k : DivPNat) : HasDensity DivPNat (Set.Ici k) 1 :=
  DivPNat.hasDensity_Ici_one k

/-- In `(ℕ+, ∣)`, the complement `ℕ+ \ {1}` has asymptotic density `1`. -/
theorem divPNat_hasDensity_compl_one : HasDensity DivPNat ({⟨1⟩} : Set DivPNat)ᶜ 1 := by
  have hfin : ({⟨1⟩} : Set DivPNat).Finite := Set.finite_singleton (⟨1⟩ : DivPNat)
  simpa only [sub_zero] using (hasAsymptoticDensity_zero_of_finite hfin).compl

/-- Positive upper upset density claim in Example 2.7 for `D = ℕ+ \ {1}` under divisibility:
every principal upset has upper asymptotic density `1 > 0` (indeed exact density `1`), so
`(ℕ+ \ {1}, ∣)` satisfies condition (*). -/
theorem divPNatGtOne_hasPosUpperUpsetDensity :
    SatisfiesConditionStar DivPNatGtOne ∧
      ∀ γ : DivPNatGtOne, upperDensity DivPNatGtOne (Set.Ici γ) = 1 ∧
        0 < upperDensity DivPNatGtOne (Set.Ici γ) :=
  ⟨inferInstance, fun γ ↦
    let h := ((hasAsymptoticDensity_iff_lower_eq_upper (Set.Ici γ) 1).mp
      (DivPNatGtOne.hasDensity_Ici_one γ)).2
    ⟨h, by change 0 < upperAsymptoticDensity DivPNatGtOne (Set.Ici γ); rw [h]; exact zero_lt_one⟩⟩

end DivisibilityOrder

end Papers.arxiv_1907_00777
