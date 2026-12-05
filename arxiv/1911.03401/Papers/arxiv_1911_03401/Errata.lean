module

public import Papers.arxiv_1911_03401.ProjectivePlaneShadow
public import Papers.arxiv_1911_03401.Quadrangles

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Papers.arxiv_1911_03401.LineShadows

/-!
# Counterexamples to Unrepaired Source Statements (`Errata`)

Establishes compiling Lean disproofs (under standard Lean axioms) of the three statement
discrepancies in Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, and Audie Warren, *An Energy
Bound in the Affine Group* (`main.tex`) whose literal printed
formulations fail, paired with their sharp repaired counterparts in
`Papers/arxiv_1911_03401/AffineEnergy.lean`, `Papers/arxiv_1911_03401/LineShadows.lean`, and
`Papers/arxiv_1911_03401/Quadrangles.lean`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1911_03401`:

- **Disproofs of the additive product/ratio growth bound**:
  - `not_exists_const_min_card_mul_inv_mul_ge_add_allLines_zmod`: refutes the `+` bound
    `\min\{|AA|, |A^{-1}A|\} \ge c (m^{-1/2}|A|^{3/2} + M^{-1}|A|^2)` for every `c > 0` even when
    `M` bounds incidences on *all* `1`-dimensional affine lines (including vertical lines).
  - `not_exists_const_min_card_mul_inv_mul_ge_add_zmod`: refutes the printed coset `+` bound of
     for every `c > 0` (repaired with `\min` in
    `exists_const_min_card_mul_inv_mul_ge_zmod`).
- **Disproofs of the unguarded singleton Cartesian shadow bound**:
  - `not_exists_const_card_lineShadow_cartesian_ge_unrestricted` and
    `not_exists_const_card_projShadow_cartesian_ge_unrestricted`: refute
    `|L(A \times A) \cap \ell| \ge c |A|^{2 + 1/14}` without `A.card ≠ 1` (repaired in
    `exists_const_card_lineShadow_cartesian_ge` and `exists_const_card_projShadow_cartesian_ge`).
- **Disproofs of the constant-free quadrangle bound**:
  - `not_forall_card_rootedQuadrangles_le_one` and
    `not_forall_card_projRootedQuadrangles_le_one`: refute
    `|\mathcal{Q}(P)| \le m^{1/2}|P|^{5/2} + M|P|^2` with unit constant (`\le` instead of `\ll`)
    on an explicit off-`y`-axis grid `P = H × D ⊆ (ZMod 241)²` (`|P| = 2640`, `m = 22`, `M = 120`,
    `m |P| = 58080 ≤ 241²`, `2529702000 ≤ |\mathcal{Q}(P)|`, `RHS < 2516025600`; repaired with an
    explicit `K > 0` in `exists_const_card_rootedQuadrangles_le` and
    `exists_const_card_projRootedQuadrangles_le`), together with unrestricted corollaries
    `not_forall_card_rootedQuadrangles_le_one_unrestricted` and
    `not_forall_card_projRootedQuadrangles_le_one_unrestricted`.

## Source correspondence

- `main.tex`:
  -  (lines 146–150): `not_exists_const_min_card_mul_inv_mul_ge_add_zmod`,
    `not_exists_const_min_card_mul_inv_mul_ge_add_allLines_zmod`.
  -  (lines 196–199):
    `not_exists_const_card_lineShadow_cartesian_ge_unrestricted`,
    `not_exists_const_card_projShadow_cartesian_ge_unrestricted`.
  -  (lines 202, 235–239):
    `not_forall_card_rootedQuadrangles_le_one`,
    `not_forall_card_projRootedQuadrangles_le_one`,
    `not_forall_card_rootedQuadrangles_le_one_unrestricted`,
    `not_forall_card_projRootedQuadrangles_le_one_unrestricted`.

## Formalization Notes

1.  (line 149): `+` printed instead of `\min` when inverting ;
   taking `A = maximalTorus 0` (`|A| = p - 1`, `m = 1`, `M = p - 1`) gives `|AA| = |A⁻¹A| = p - 1`
   against `(p - 1)^{3/2} + (p - 1)`.
2.  (lines 196–199): missing `|A| ≥ 2` (`A.card ≠ 1`) guard;
   `A = {0}` spans zero lines so its shadow is empty while `c · 1^{2 + 1/14} = c > 0`.
3.  (line 237): `\leq` printed instead of `\ll`; over `ZMod 241`, the grid of
   nonzero squares (`120`) by `{0, ..., 21}` (`22`) violates the `K = 1` bound.
-/

public section

namespace Papers.arxiv_1911_03401

open scoped Pointwise LinearAlgebra.Projectivization Affine

/-! ### 1. Disproof of the Additive Growth Bound in  -/

section AdditiveGrowthDisproof

open Finset

/-- No positive constant `c > 0` satisfies the additive product/ratio-set lower bound
`c * (m ^ (-1/2) * |A| ^ (3/2) + M ^ (-1) * |A| ^ 2) ≤ min |A * A| |A⁻¹ * A|` uniformly over
prime fields `ZMod p`, even when `M` bounds incidences on *every* `1`-dimensional planar affine
line (including vertical lines). -/
theorem not_exists_const_min_card_mul_inv_mul_ge_add_allLines_zmod :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime]
        (A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)) (M m : ℕ),
        (∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
          Module.finrank (ZMod p) ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ M) →
        (∀ d : ZMod p,
          AffineSubspace.pointLineIncidences (A.map toPoint) {verticalLine d} ≤ m) →
        m * A.card ≤ p ^ 2 →
        c * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ (3 / 2 : ℝ) +
            (M : ℝ) ^ (-1 : ℝ) * (A.card : ℝ) ^ 2) ≤
          min (((A * A).card : ℕ) : ℝ) (((A⁻¹ * A).card : ℕ) : ℝ) := by
  classical
  rintro ⟨c, hc, hbound⟩
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (Nat.ceil ((1 / c) ^ 2) + 3)
  let _ : Fact p.Prime := ⟨hp⟩
  let A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p) :=
    affineCartesian (univ : Finset (ZMod p)ˣ) {(0 : ZMod p)}
  have hA_card : A.card = p - 1 := by
    rw [card_affineCartesian, card_univ, card_singleton, mul_one, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have hM : ∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
      Module.finrank (ZMod p) ℓ.direction = 1 →
      AffineSubspace.pointLineIncidences (A.map toPoint) {ℓ} ≤ p - 1 := fun ℓ _ ↦ by
    rw [AffineSubspace.pointLineIncidences_singleton_right, ← hA_card, ← card_map toPoint]
    exact card_filter_le _ _
  have hm : ∀ d : ZMod p,
      AffineSubspace.pointLineIncidences (A.map toPoint) {verticalLine d} ≤ 1 := fun d ↦ by
    simpa only [A, card_singleton] using
      pointLineIncidences_affineCartesian_verticalLine_le (univ : Finset (ZMod p)ˣ) {(0 : ZMod p)} d
  have hp_cond : 1 * A.card ≤ p ^ 2 := by
    rw [one_mul, hA_card]; exact (Nat.sub_le p 1).trans (Nat.le_self_pow two_ne_zero p)
  have hone_mem : (1 : ZMod p ≃ᵃ[ZMod p] ZMod p) ∈ A :=
    mem_affineCartesian_iff.mpr ⟨mem_univ _, by simp⟩
  have hAA : A * A = A := Subset.antisymm
    (mul_subset_iff.mpr fun g hg h hh ↦ by
      rw [mem_affineCartesian_iff, mem_singleton] at hg hh ⊢
      exact ⟨mem_univ _, by rw [intercept_mul, hh.2, hg.2, mul_zero, add_zero]⟩)
    fun g hg ↦ by simpa only [one_mul] using mul_mem_mul hone_mem hg
  have hAiA : A⁻¹ * A = A := Subset.antisymm
    (mul_subset_iff.mpr fun g hg h hh ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_inv.mp hg
      rw [mem_affineCartesian_iff, mem_singleton] at hy hh ⊢
      exact ⟨mem_univ _, by rw [intercept_mul, intercept_inv, hh.2, hy.2,
        zero_div, neg_zero, mul_zero, add_zero]⟩)
    fun g hg ↦ by
      simpa only [one_mul] using mul_mem_mul (mem_inv.mpr ⟨1, hone_mem, inv_one⟩) hg
  have hineq := hbound p A (p - 1) 1 hM hm hp_cond
  rw [hAA, hAiA, hA_card, min_self, Nat.cast_one, Real.one_rpow, one_mul] at hineq
  have hnat : Nat.ceil ((1 / c) ^ 2) + 2 ≤ p - 1 := by omega
  have hcast : (Nat.ceil ((1 / c) ^ 2) : ℝ) + 2 ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  set X : ℝ := ((p - 1 : ℕ) : ℝ)
  have hX_gt_sq : (1 / c) ^ 2 < X := by linarith [Nat.le_ceil ((1 / c) ^ 2)]
  have hX_pos : 0 < X := lt_of_le_of_lt (sq_nonneg _) hX_gt_sq
  have hsqrt_gt : 1 / c < X ^ (1 / 2 : ℝ) := by
    have hsq_eq : (X ^ (1 / 2 : ℝ)) ^ 2 = X := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hX_pos.le]; norm_num
    nlinarith [show 0 ≤ X ^ (1 / 2 : ℝ) by positivity, show 0 < 1 / c by positivity]
  have hc_sqrt : 1 < c * X ^ (1 / 2 : ℝ) := (div_lt_iff₀' hc).mp hsqrt_gt
  have hX32 : X ^ (3 / 2 : ℝ) = X ^ (1 / 2 : ℝ) * X := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hX_pos, Real.rpow_one]
  have hM_nonneg : 0 ≤ X ^ (-1 : ℝ) * X ^ 2 := by positivity
  have hgt : X < c * (X ^ (3 / 2 : ℝ) + X ^ (-1 : ℝ) * X ^ 2) := by
    calc X = 1 * X := (one_mul X).symm
      _ < (c * X ^ (1 / 2 : ℝ)) * X := mul_lt_mul_of_pos_right hc_sqrt hX_pos
      _ = c * X ^ (3 / 2 : ℝ) := by rw [hX32]; ring
      _ ≤ c * (X ^ (3 / 2 : ℝ) + X ^ (-1 : ℝ) * X ^ 2) := by nlinarith
  linarith

/-- Disproof of the additive product/ratio-set growth bound (with `+` instead of `min`,
contrasting with `exists_const_min_card_mul_inv_mul_ge_zmod`): no constant `c > 0` satisfies
`c * (m ^ (-1/2) * |A| ^ (3/2) + M ^ (-1) * |A| ^ 2) ≤ min |A * A| |A⁻¹ * A|` for all prime fields
`ZMod p` and finite subsets `A` with torus-coset multiplicity `≤ M`, unipotent-coset multiplicity
`≤ m`, and `m * |A| ≤ p^2`. -/
theorem not_exists_const_min_card_mul_inv_mul_ge_add_zmod :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime]
        (A : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p)) (M m : ℕ),
        (∀ (g : ZMod p ≃ᵃ[ZMod p] ZMod p) (x : ZMod p),
          {a | a ∈ A ∧ a ∈ g • (maximalTorus x : Set _)}.ncard ≤ M) →
        (∀ g : ZMod p ≃ᵃ[ZMod p] ZMod p,
          {a | a ∈ A ∧ a ∈ g • (unipotentSubgroup (ZMod p) : Set _)}.ncard ≤ m) →
        m * A.card ≤ p ^ 2 →
        c * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (A.card : ℝ) ^ (3 / 2 : ℝ) +
            (M : ℝ) ^ (-1 : ℝ) * (A.card : ℝ) ^ 2) ≤
          min (((A * A).card : ℕ) : ℝ) (((A⁻¹ * A).card : ℕ) : ℝ) := by
  rintro ⟨c, hc, hcoset⟩
  refine not_exists_const_min_card_mul_inv_mul_ge_add_allLines_zmod ⟨c, hc, fun p _ A M m hM hm ↦
    hcoset p A M m
      ((forall_pointLineIncidences_nonVerticalLine_le_iff_leftTorus A M).mp
        fun s b ↦ hM _ (finrank_direction_nonVerticalLine s b))
      ((forall_pointLineIncidences_verticalLine_le_iff A m).mp hm)⟩

end AdditiveGrowthDisproof

/-! ### 2. Disproof of the Unguarded Singleton Case in  -/

section SingletonShadowDisproof

open Projectivization

/-- Without the non-singleton guard `A.card ≠ 1` (present in
`exists_const_card_lineShadow_cartesian_ge`), no positive constant `c > 0` satisfies
`c * |A| ^ (2 + 1 / 14) ≤ |lineShadow ℝ (A ×ˢ A) ℓ|` for all finite `A : Finset ℝ` and all
non-excluded `1`-dimensional affine lines `ℓ` in `ℝ × ℝ`. -/
theorem not_exists_const_card_lineShadow_cartesian_ge_unrestricted :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (A : Finset ℝ) (ℓ : AffineSubspace ℝ (ℝ × ℝ)),
        Module.finrank ℝ ℓ.direction = 1 →
        ℓ ≠ nonVerticalLine 1 0 →
        (∀ k : ℝ, ℓ ≠ nonVerticalLine (-1) k) →
        c * (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤ ((lineShadow ℝ (A ×ˢ A) ℓ).card : ℝ) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨A, ℓ, _, hdim, h1, h2, _, hnot⟩ := exists_cartesian_singleton_lineShadow_empty
  exact hnot c hc (h A ℓ hdim h1 h2)

/-- Without the non-singleton guard `A.card ≠ 1` (present in
`exists_const_card_projShadow_cartesian_ge`), no positive constant `c > 0` satisfies
`c * |A| ^ (2 + 1 / 14) ≤ |projShadow ((A ×ˢ A).map (affinePlaneToProj ℝ)) (affineLineToProj ℝ ℓ)|`
for all finite `A : Finset ℝ` and all non-excluded `1`-dimensional affine lines `ℓ` in `ℝ × ℝ`. -/
theorem not_exists_const_card_projShadow_cartesian_ge_unrestricted :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (A : Finset ℝ) (ℓ : AffineSubspace ℝ (ℝ × ℝ)),
        Module.finrank ℝ ℓ.direction = 1 →
        ℓ ≠ nonVerticalLine 1 0 →
        (∀ k : ℝ, ℓ ≠ nonVerticalLine (-1) k) →
        c * (A.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
          ((projShadow ((A ×ˢ A).map (affinePlaneToProj ℝ))
            (affineLineToProj ℝ ℓ)).card : ℝ) := by
  rintro ⟨c, hc, h⟩
  let A : Finset ℝ := {0}
  have hle := h A (nonVerticalLine 2 0)
    (finrank_direction_nonVerticalLine 2 0)
    (fun heq ↦ by norm_num [nonVerticalLine_inj] at heq)
    (fun k heq ↦ by norm_num [nonVerticalLine_inj] at heq)
  have hprod : A ×ˢ A = {((0 : ℝ), (0 : ℝ))} := Finset.singleton_product_singleton
  rw [hprod, Finset.map_singleton, projShadow_singleton, Finset.card_empty,
    show A.card = 1 from Finset.card_singleton 0, Nat.cast_one, Nat.cast_zero, Real.one_rpow,
    mul_one] at hle
  linarith

end SingletonShadowDisproof

/-! ### 3. Disproof of the Constant-Free Quadrangle Bound in  -/

section QuadrangleDisproof

open Finset

section Counterexample241

private lemma card_filter_eq_prod_eq_sum_sq {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (φ : α → β) (hφ : ∀ x ∈ S, φ x ∈ T) :
    ((S ×ˢ S).filter fun xy ↦ φ xy.1 = φ xy.2).card =
      ∑ w ∈ T, (S.filter fun x ↦ φ x = w).card ^ 2 := by
  have h1 : ((S ×ˢ S).filter fun xy ↦ φ xy.1 = φ xy.2).card =
      ∑ x ∈ S, (S.filter fun y ↦ φ y = φ x).card := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun x _ ↦ by
      rw [← card_filter]; exact congrArg card (filter_congr fun _ _ ↦ eq_comm)
  rw [h1, ← sum_fiberwise_of_maps_to hφ (fun x ↦ (S.filter fun y ↦ φ y = φ x).card)]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [sum_congr rfl fun _ hx ↦ by rw [(mem_filter.mp hx).2], sum_const, smul_eq_mul, sq]

private lemma card_filter_eq_prod_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (φ : α → β) (B : ℕ)
    (hB : ∀ w : β, (S.filter fun x ↦ φ x = w).card ≤ B) :
    ((S ×ˢ S).filter fun xy ↦ φ xy.1 = φ xy.2).card ≤ B * S.card := by
  have h1 : ((S ×ˢ S).filter fun xy ↦ φ xy.1 = φ xy.2).card =
      ∑ x ∈ S, (S.filter fun y ↦ φ y = φ x).card := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun x _ ↦ by
      rw [← card_filter]; exact congrArg card (filter_congr fun _ _ ↦ eq_comm)
  exact h1.trans_le ((sum_le_sum fun x _ ↦ hB (φ x)).trans_eq
    (by rw [sum_const, smul_eq_mul, mul_comm]))

private def smallSqVal : Fin 14 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 8
  | 7 => 9 | 8 => 10 | 9 => 12 | 10 => 15 | 11 => 16 | 12 => 18 | 13 => 20

private def smallSqRoot : Fin 14 → ℕ
  | 0 => 1 | 1 => 22 | 2 => 56 | 3 => 2 | 4 => 103 | 5 => 27 | 6 => 44
  | 7 => 3 | 8 => 97 | 9 => 112 | 10 => 16 | 11 => 4 | 12 => 66 | 13 => 35

private lemma smallSq_props (i : Fin 14) :
    1 ≤ smallSqVal i ∧ smallSqVal i ≤ 20 ∧ 1 ≤ smallSqRoot i ∧ smallSqRoot i < 241 ∧
      smallSqRoot i ^ 2 % 241 = smallSqVal i % 241 := by
  fin_cases i <;> norm_num [smallSqVal, smallSqRoot]

private lemma smallSqVal_strictMono : StrictMono smallSqVal :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp [smallSqVal]

section PrimeParam

variable {p : ℕ} [Fact p.Prime]

variable (p) in
private def sqUnits : Finset (ZMod p)ˣ :=
  univ.image fun u : (ZMod p)ˣ ↦ u ^ 2

private lemma one_mem_sqUnits : (1 : (ZMod p)ˣ) ∈ sqUnits p :=
  mem_image.mpr ⟨1, mem_univ _, one_pow 2⟩

private lemma mul_mem_sqUnits {u v : (ZMod p)ˣ} (hu : u ∈ sqUnits p) (hv : v ∈ sqUnits p) :
    u * v ∈ sqUnits p := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hu; obtain ⟨y, _, rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨x * y, mem_univ _, mul_pow x y 2⟩

private lemma mul_mem_sqUnits_iff {u v : (ZMod p)ˣ} (hv : v ∈ sqUnits p) :
    u * v ∈ sqUnits p ↔ u ∈ sqUnits p := by
  refine ⟨fun huv ↦ ?_, fun hu ↦ mul_mem_sqUnits hu hv⟩
  obtain ⟨y, _, rfl⟩ := mem_image.mp hv
  simpa only [mul_inv_cancel_right] using
    mul_mem_sqUnits huv (mem_image.mpr ⟨y⁻¹, mem_univ _, inv_pow y 2⟩)

private lemma zmod_natCast_ne_zero (hp241 : p = 241) {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 241) :
    (n : ZMod p) ≠ 0 := fun h0 ↦ by
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt (by omega : n < p), ZMod.val_zero] at hv; omega

private lemma zmod_natCast_sq_eq (hp241 : p = 241) {r k : ℕ} (hmod : r ^ 2 % 241 = k % 241) :
    (r : ZMod p) ^ 2 = (k : ZMod p) := by
  rw [← Nat.cast_pow]; apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast, hp241, hmod]

private lemma card_sqUnits (hp241 : p = 241) : (sqUnits p).card = 120 := by
  have htot : (univ : Finset (ZMod p)ˣ).card = 240 := by
    rw [card_univ, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, hp241]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero hp241 (n := 2) (by omega) (by omega)
  have hfib : ∀ y ∈ sqUnits p, (univ.filter fun x : (ZMod p)ˣ ↦ x ^ 2 = y).card = 2 := by
    intro y hy; obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    have hset : (univ.filter fun x : (ZMod p)ˣ ↦ x ^ 2 = u ^ 2) = {u, -u} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Units.ext_iff,
        Units.val_pow_eq_pow_val, Units.val_neg, sq_eq_sq_iff_eq_or_eq_neg]
    have hne : u ≠ -u := fun heq ↦ by
      have hval : (u : ZMod p) = -(u : ZMod p) := by simpa using congrArg Units.val heq
      exact Units.ne_zero u ((mul_eq_zero.mp (by linear_combination hval :
        (2 : ZMod p) * (u : ZMod p) = 0)).resolve_left h2_ne)
    rw [hset, card_pair hne]
  have hsum : (univ : Finset (ZMod p)ˣ).card =
      ∑ y ∈ sqUnits p, (univ.filter fun x : (ZMod p)ˣ ↦ x ^ 2 = y).card := by
    simpa only [sqUnits] using
      card_eq_sum_card_image (fun x : (ZMod p)ˣ ↦ x ^ 2) (univ : Finset (ZMod p)ˣ)
  rw [htot, sum_congr rfl hfib, sum_const, smul_eq_mul] at hsum; omega

private lemma neg_one_mem_sqUnits (hp241 : p = 241) : (-1 : (ZMod p)ˣ) ∈ sqUnits p := by
  let u64 : (ZMod p)ˣ := Units.mk0 ((64 : ℕ) : ZMod p)
    (zmod_natCast_ne_zero hp241 (by omega) (by omega))
  refine mem_image.mpr ⟨u64, mem_univ _, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have h4096 : ((64 : ℕ) : ZMod p) ^ 2 = ((240 : ℕ) : ZMod p) :=
    zmod_natCast_sq_eq hp241 (by norm_num)
  have h241 : ((240 : ℕ) : ZMod p) + 1 = 0 := by
    rw [show ((240 : ℕ) : ZMod p) + 1 = ((241 : ℕ) : ZMod p) by push_cast; ring, ← hp241,
      ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left (by simpa [u64] using h4096 ▸ h241)

private lemma sum_zmod_eq_zero_add_units {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ b : ZMod p, f b =
      f 0 + ∑ u ∈ sqUnits p, f (u : ZMod p) + ∑ u ∈ univ \ sqUnits p, f (u : ZMod p) := by
  have herase : (univ : Finset (ZMod p)).erase 0 =
      (univ : Finset (ZMod p)ˣ).map ⟨Units.val, Units.val_injective⟩ := by
    ext x; rw [mem_erase, mem_map]
    exact ⟨fun ⟨hx, _⟩ ↦ ⟨Units.mk0 x hx, mem_univ _, rfl⟩,
      fun ⟨u, _, hu⟩ ↦ ⟨hu ▸ Units.ne_zero u, mem_univ _⟩⟩
  rw [← add_sum_erase (univ : Finset (ZMod p)) f (mem_univ 0), herase, sum_map]
  have hunion : (univ : Finset (ZMod p)ˣ) = sqUnits p ∪ (univ \ sqUnits p) :=
    (union_sdiff_of_subset (subset_univ (sqUnits p))).symm
  conv_lhs => rw [hunion, sum_union disjoint_sdiff_self_right]
  rw [add_assoc]; rfl

private def fin22Emb (hp241 : p = 241) : Fin 22 ↪ ZMod p where
  toFun i := (i.1 : ZMod p)
  inj' i j h := by
    have hi := i.2; have hj := j.2; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : i.1 < p),
      ZMod.val_natCast_of_lt (by omega : j.1 < p)] at hv
    exact Fin.ext hv

private def interval22 (hp241 : p = 241) : Finset (ZMod p) := univ.map (fin22Emb hp241)

private def diffCount (hp241 : p = 241) (c : ZMod p) : ℕ :=
  ((interval22 hp241 ×ˢ interval22 hp241).filter fun yz ↦ yz.2 - yz.1 = c).card

private lemma diffCount_natCast (hp241 : p = 241) {k : ℕ} (hk21 : k ≤ 21) :
    diffCount hp241 (k : ZMod p) = 22 - k := by
  have hprod : interval22 hp241 ×ˢ interval22 hp241 =
      univ.map ((fin22Emb hp241).prodMap (fin22Emb hp241)) := by
    ext ⟨x, y⟩; simp [interval22, Function.Embedding.prodMap]
  rw [diffCount, hprod, filter_map, card_map]
  change (univ.filter fun ij : Fin 22 × Fin 22 ↦
    (ij.2.1 : ZMod p) - (ij.1.1 : ZMod p) = (k : ZMod p)).card = 22 - k
  let emb : Fin (22 - k) ↪ Fin 22 × Fin 22 :=
    ⟨fun n ↦ (⟨n.1, by have := n.2; omega⟩, ⟨n.1 + k, by have := n.2; omega⟩),
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (Prod.mk.inj h).1)⟩
  have hset : (univ.filter fun ij : Fin 22 × Fin 22 ↦
      ((ij.2.1 : ZMod p) - (ij.1.1 : ZMod p) = (k : ZMod p))) = univ.map emb := by
    ext ⟨i, j⟩; rw [mem_filter, mem_map]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨mem_univ _, ?_⟩⟩
    · have hi := i.2; have hj := j.2
      have hv := congrArg ZMod.val (show (j.1 : ZMod p) = ((i.1 + k : ℕ) : ZMod p) by
        rw [Nat.cast_add]; linear_combination h)
      rw [ZMod.val_natCast_of_lt (by omega : j.1 < p),
        ZMod.val_natCast_of_lt (by omega : i.1 + k < p)] at hv
      exact ⟨⟨i.1, by omega⟩, mem_univ _, Prod.ext rfl (Fin.ext hv.symm)⟩
    · obtain ⟨hi_eq, hj_eq⟩ := Prod.mk.inj hn
      change (j.1 : ZMod p) - (i.1 : ZMod p) = (k : ZMod p)
      rw [← congrArg Fin.val hi_eq, ← congrArg Fin.val hj_eq, Nat.cast_add]; ring
  rw [hset, card_map, card_univ, Fintype.card_fin]

private lemma diffCount_zero (hp241 : p = 241) : diffCount hp241 0 = 22 := by
  simpa using diffCount_natCast hp241 (Nat.zero_le 21)

private lemma diffCount_neg (hp241 : p = 241) (c : ZMod p) :
    diffCount hp241 (-c) = diffCount hp241 c := by
  rw [diffCount, diffCount]
  refine card_bij (fun yz _ ↦ (yz.2, yz.1)) (fun yz hyz ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun yz hyz ↦ ⟨(yz.2, yz.1), ?_, by simp⟩) <;>
  · obtain ⟨hmem, heq⟩ := mem_filter.mp hyz; obtain ⟨h1, h2⟩ := mem_product.mp hmem
    exact mem_filter.mpr ⟨mk_mem_product h2 h1, by dsimp; linear_combination -heq⟩

private lemma sum_univ_diffCount (hp241 : p = 241) : ∑ c : ZMod p, diffCount hp241 c = 484 := by
  have hsum := sum_card_fiberwise_eq_card_filter (interval22 hp241 ×ˢ interval22 hp241)
    (univ : Finset (ZMod p)) (fun yz : ZMod p × ZMod p ↦ yz.2 - yz.1)
  have hc22 : (interval22 hp241).card = 22 := by simp [interval22]
  rw [filter_true_of_mem (fun _ _ ↦ mem_univ _), card_product, hc22] at hsum; exact hsum

private def signedUnit21Emb (hp241 : p = 241) : Bool × Fin 21 ↪ (ZMod p)ˣ where
  toFun bi :=
    let u := Units.mk0 ((bi.2.1 + 1 : ℕ) : ZMod p)
      (zmod_natCast_ne_zero hp241 (by omega) (by have := bi.2.2; omega))
    if bi.1 then -u else u
  inj' a b h := by
    rcases a with ⟨sa, ia⟩; rcases b with ⟨sb, ib⟩
    have ha := ia.2; have hb := ib.2
    have hval : ∀ (s : Bool) (i : Fin 21), (((if s then
        -Units.mk0 ((i.1 + 1 : ℕ) : ZMod p)
          (zmod_natCast_ne_zero hp241 (by omega) (by have := i.2; omega))
        else Units.mk0 ((i.1 + 1 : ℕ) : ZMod p)
          (zmod_natCast_ne_zero hp241 (by omega) (by have := i.2; omega))) : (ZMod p)ˣ) :
        ZMod p).val = if s then 241 - (i.1 + 1) else i.1 + 1 := fun s i ↦ by
      have hi := i.2
      have hne : ((i.1 + 1 : ℕ) : ZMod p) ≠ 0 := zmod_natCast_ne_zero hp241 (by omega) (by omega)
      cases s
      · exact ZMod.val_natCast_of_lt (by omega)
      · change (-((i.1 + 1 : ℕ) : ZMod p)).val = 241 - (i.1 + 1)
        rw [ZMod.neg_val]; split_ifs with hz
        · exact absurd hz hne
        · rw [ZMod.val_natCast_of_lt (by omega), hp241]
    have hv := congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p).val) h
    dsimp only at hv; rw [hval sa ia, hval sb ib] at hv
    cases sa <;> cases sb <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
    · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · omega
    · omega
    · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

private lemma diffCount_signedUnit21Emb (hp241 : p = 241) (bi : Bool × Fin 21) :
    diffCount hp241 (signedUnit21Emb hp241 bi : ZMod p) = 22 - (bi.2.1 + 1) := by
  have hi := bi.2.2
  rcases bi with ⟨sgn, i⟩; cases sgn
  · exact diffCount_natCast hp241 (by omega)
  · change diffCount hp241 (-((i.1 + 1 : ℕ) : ZMod p)) = 22 - (i.1 + 1)
    rw [diffCount_neg hp241]; exact diffCount_natCast hp241 (by omega)

private lemma sum_univ_sq_diffCount (hp241 : p = 241) :
    ∑ c : ZMod p, (diffCount hp241 c) ^ 2 = 7106 := by
  let valEmb : Bool × Fin 21 ↪ ZMod p :=
    (signedUnit21Emb hp241).trans ⟨Units.val, Units.val_injective⟩
  let S : Finset (ZMod p) := univ.map valEmb
  have h0_not : (0 : ZMod p) ∉ S := fun h0 ↦ by
    obtain ⟨bi, _, hbi⟩ := mem_map.mp h0; exact Units.ne_zero _ hbi
  have hsum_S : ∑ c ∈ insert 0 S, diffCount hp241 c = 484 := by
    rw [sum_insert h0_not, sum_map, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [valEmb, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      diffCount_signedUnit21Emb hp241, diffCount_zero hp241, Finset.sum_fin_eq_sum_range]
    simp [sum_range_succ]
  have hzero_out : ∀ c ∈ (univ : Finset (ZMod p)) \ insert 0 S, diffCount hp241 c = 0 := by
    have hsdiff := sum_sdiff (subset_univ (insert 0 S)) (f := diffCount hp241)
    rw [sum_univ_diffCount hp241, hsum_S] at hsdiff
    exact sum_eq_zero_iff.mp (by omega : ∑ c ∈ univ \ insert 0 S, diffCount hp241 c = 0)
  rw [← sum_sdiff (subset_univ (insert 0 S)),
    sum_eq_zero (fun c hc ↦ by rw [hzero_out c hc]; rfl :
      ∀ c ∈ univ \ insert 0 S, (diffCount hp241 c) ^ 2 = 0),
    zero_add, sum_insert h0_not, sum_map, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [valEmb, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    diffCount_signedUnit21Emb hp241, diffCount_zero hp241, Finset.sum_fin_eq_sum_range]
  simp [sum_range_succ]

private lemma sum_sqUnits_diffCount_ge (hp241 : p = 241) :
    358 ≤ ∑ u ∈ sqUnits p, diffCount hp241 (u : ZMod p) := by
  let idxEmb : Fin 14 ↪ Fin 21 :=
    ⟨fun i ↦ ⟨smallSqVal i - 1, by have := smallSq_props i; omega⟩, fun i j h ↦ by
      have hi := (smallSq_props i).1; have hj := (smallSq_props j).1
      have hv := Fin.mk.inj h; exact smallSqVal_strictMono.injective (by omega)⟩
  let emb14 : Bool × Fin 14 ↪ (ZMod p)ˣ :=
    ((Function.Embedding.refl Bool).prodMap idxEmb).trans (signedUnit21Emb hp241)
  have hsub : (univ : Finset (Bool × Fin 14)).map emb14 ⊆ sqUnits p := fun _ hu ↦ by
    obtain ⟨⟨sgn, i⟩, _, rfl⟩ := mem_map.mp hu
    obtain ⟨hv1, _, hr1, hr2, hmod⟩ := smallSq_props i
    let ur : (ZMod p)ˣ := Units.mk0 (smallSqRoot i : ZMod p) (zmod_natCast_ne_zero hp241 hr1 hr2)
    have hpos_sq : signedUnit21Emb hp241 (false, idxEmb i) ∈ sqUnits p :=
      mem_image.mpr ⟨ur, mem_univ _, Units.ext (by
        change (smallSqRoot i : ZMod p) ^ 2 = ((smallSqVal i - 1 + 1 : ℕ) : ZMod p)
        rw [Nat.sub_add_cancel hv1]; exact zmod_natCast_sq_eq hp241 hmod)⟩
    cases sgn
    · exact hpos_sq
    · change -signedUnit21Emb hp241 (false, idxEmb i) ∈ sqUnits p
      rw [neg_eq_neg_one_mul]; exact mul_mem_sqUnits (neg_one_mem_sqUnits hp241) hpos_sq
  have hterm : ∀ (s : Bool) (i : Fin 14),
      diffCount hp241 (emb14 (s, i) : ZMod p) = 22 - smallSqVal i := fun s i ↦ by
    change diffCount hp241 (signedUnit21Emb hp241 (s, idxEmb i) : ZMod p) = 22 - smallSqVal i
    rw [diffCount_signedUnit21Emb hp241]
    change 22 - (smallSqVal i - 1 + 1) = 22 - smallSqVal i
    rw [Nat.sub_add_cancel (smallSq_props i).1]
  have hsum_358 : ∑ u ∈ (univ : Finset (Bool × Fin 14)).map emb14, diffCount hp241 (u : ZMod p) =
      358 := by
    rw [sum_map, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hterm, Finset.sum_fin_eq_sum_range]
    simp [sum_range_succ, smallSqVal]
  exact hsum_358 ▸ sum_le_sum_of_subset hsub

private def gridAff (hp241 : p = 241) : Finset (ZMod p ≃ᵃ[ZMod p] ZMod p) :=
  affineCartesian (sqUnits p) (interval22 hp241)

private def pairFiber (hp241 : p = 241) (a : (ZMod p)ˣ) (b : ZMod p) :
    Finset ((ZMod p ≃ᵃ[ZMod p] ZMod p) × (ZMod p ≃ᵃ[ZMod p] ZMod p)) :=
  (gridAff hp241 ×ˢ gridAff hp241).filter
    fun gh ↦ gh.1⁻¹ * gh.2 = ofSlopeIntercept a b

private lemma pairFiber_ext_fst {hp241 : p = 241} {a : (ZMod p)ˣ} {b : ZMod p}
    {gh₁ gh₂ : (ZMod p ≃ᵃ[ZMod p] ZMod p) × (ZMod p ≃ᵃ[ZMod p] ZMod p)}
    (h₁ : gh₁ ∈ pairFiber hp241 a b) (h₂ : gh₂ ∈ pairFiber hp241 a b) (hg : gh₁.1 = gh₂.1) :
    gh₁ = gh₂ := by
  have heq := (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
  rw [hg] at heq; exact Prod.ext hg (mul_left_cancel heq)

private def fiberCount (hp241 : p = 241) (b : ZMod p) : ℕ :=
  ∑ u ∈ sqUnits p, diffCount hp241 (b * (u : ZMod p))

private lemma mem_pairFiber_iff (hp241 : p = 241) {a : (ZMod p)ˣ} (ha : a ∈ sqUnits p)
    {b : ZMod p} {g h : ZMod p ≃ᵃ[ZMod p] ZMod p} :
    (g, h) ∈ pairFiber hp241 a b ↔
      slope g ∈ sqUnits p ∧ slope h = slope g * a ∧
        intercept g ∈ interval22 hp241 ∧
        intercept h ∈ interval22 hp241 ∧
        intercept h - intercept g = b * (slope g : ZMod p) := by
  rw [pairFiber, mem_filter, mem_product, gridAff, mem_affineCartesian_iff,
    mem_affineCartesian_iff]
  have hs0 : (slope g : ZMod p) ≠ 0 := Units.ne_zero _
  refine ⟨fun ⟨⟨⟨hg1, hg2⟩, ⟨_, hh2⟩⟩, heq⟩ ↦ ?_, fun ⟨hg1, hsl, hg2, hh2, hin⟩ ↦ ?_⟩
  · have hsl := congrArg slope heq; have hin := congrArg intercept heq
    rw [slope_inv_mul, slope_ofSlopeIntercept, inv_mul_eq_iff_eq_mul] at hsl
    rw [intercept_inv_mul, intercept_ofSlopeIntercept, div_eq_iff hs0] at hin
    exact ⟨hg1, hsl, hg2, hh2, hin⟩
  · refine ⟨⟨⟨hg1, hg2⟩, ⟨hsl ▸ mul_mem_sqUnits hg1 ha, hh2⟩⟩,
      ext_slope_intercept ?_ ?_⟩
    · rw [slope_inv_mul, slope_ofSlopeIntercept, hsl, inv_mul_cancel_left]
    · rw [intercept_inv_mul, intercept_ofSlopeIntercept, hin, mul_div_cancel_right₀ _ hs0]

private lemma card_pairFiber_slope (hp241 : p = 241) {a : (ZMod p)ˣ} (ha : a ∈ sqUnits p)
    (b : ZMod p) {u : (ZMod p)ˣ} (hu : u ∈ sqUnits p) :
    ((pairFiber hp241 a b).filter fun gh ↦ slope gh.1 = u).card =
      diffCount hp241 (b * (u : ZMod p)) := by
  rw [diffCount]
  refine card_bij (fun gh _ ↦ (intercept gh.1, intercept gh.2))
    (fun gh hgh ↦ ?_) (fun gh₁ h₁ gh₂ h₂ heq ↦ ?_) (fun yz hyz ↦ ?_)
  · obtain ⟨hmem, hsu⟩ := mem_filter.mp hgh
    obtain ⟨_, _, hg2, hh2, hin⟩ := (mem_pairFiber_iff hp241 ha).mp hmem
    exact mem_filter.mpr ⟨mk_mem_product hg2 hh2, by rwa [hsu] at hin⟩
  · obtain ⟨hm₁, hs₁⟩ := mem_filter.mp h₁; obtain ⟨hm₂, hs₂⟩ := mem_filter.mp h₂
    exact pairFiber_ext_fst hm₁ hm₂
      (ext_slope_intercept (hs₁.trans hs₂.symm) (Prod.mk.inj heq).1)
  · obtain ⟨hprod, hdiff⟩ := mem_filter.mp hyz; obtain ⟨hy1, hy2⟩ := mem_product.mp hprod
    let g := ofSlopeIntercept u yz.1
    let h := ofSlopeIntercept (u * a) yz.2
    refine ⟨(g, h), mem_filter.mpr ⟨(mem_pairFiber_iff hp241 ha).mpr ?_, by simp [g]⟩,
      by simp [g, h]⟩
    exact ⟨by simpa [g] using hu, by simp [g, h], by simpa [g] using hy1, by simpa [h] using hy2,
      by simpa [g, h] using hdiff⟩

private lemma card_pairFiber (hp241 : p = 241) {a : (ZMod p)ˣ} (ha : a ∈ sqUnits p) (b : ZMod p) :
    (pairFiber hp241 a b).card = fiberCount hp241 b := by
  have hsum := sum_card_fiberwise_eq_card_filter (pairFiber hp241 a b) (sqUnits p)
    (fun gh ↦ slope gh.1)
  rw [filter_true_of_mem (fun _ hgh ↦ ((mem_pairFiber_iff hp241 ha).mp hgh).1)] at hsum
  rw [← hsum, fiberCount]
  exact sum_congr rfl fun u hu ↦ card_pairFiber_slope hp241 ha b hu

private lemma fiberCount_sums (hp241 : p = 241) :
    fiberCount hp241 0 = 2640 ∧
      ∑ b ∈ univ.erase 0, fiberCount hp241 b = 55440 ∧
      23647200 ≤ ∑ b : ZMod p, (fiberCount hp241 b) ^ 2 := by
  have hf0 : fiberCount hp241 0 = 2640 := by
    simp only [fiberCount, zero_mul, diffCount_zero hp241, sum_const, card_sqUnits hp241,
      smul_eq_mul]
  have hcard_nsq : (univ \ sqUnits p).card = 120 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out, card_sqUnits hp241, hp241]
  let N₁ := ∑ x ∈ sqUnits p, diffCount hp241 (x : ZMod p)
  let N₂ := ∑ x ∈ univ \ sqUnits p, diffCount hp241 (x : ZMod p)
  have hf_sq : ∀ u ∈ sqUnits p, fiberCount hp241 (u : ZMod p) = N₁ := fun u hu ↦ by
    have hmap : (sqUnits p).map (Equiv.mulLeft u).toEmbedding = sqUnits p :=
      eq_of_subset_of_card_le (fun _ hy ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hy; exact mul_mem_sqUnits hu hv) (by rw [card_map])
    have h := sum_map (sqUnits p) (Equiv.mulLeft u).toEmbedding
      (fun x : (ZMod p)ˣ ↦ diffCount hp241 (x : ZMod p))
    rw [hmap] at h; exact h.symm
  have hf_nsq : ∀ u ∈ univ \ sqUnits p, fiberCount hp241 (u : ZMod p) = N₂ := fun u hu ↦ by
    have hmap : (sqUnits p).map (Equiv.mulLeft u).toEmbedding = univ \ sqUnits p :=
      eq_of_subset_of_card_le (fun _ hy ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _,
          fun huv ↦ (mem_sdiff.mp hu).2 ((mul_mem_sqUnits_iff hv).mp huv)⟩)
        (by rw [card_map, card_sqUnits hp241, hcard_nsq])
    have h := sum_map (sqUnits p) (Equiv.mulLeft u).toEmbedding
      (fun x : (ZMod p)ˣ ↦ diffCount hp241 (x : ZMod p))
    rw [hmap] at h; exact h.symm
  have hpart := sum_zmod_eq_zero_add_units (diffCount hp241)
  rw [sum_univ_diffCount hp241, diffCount_zero hp241] at hpart
  change 484 = 22 + N₁ + N₂ at hpart
  have hfpart := sum_zmod_eq_zero_add_units (fiberCount hp241)
  rw [← add_sum_erase (univ : Finset (ZMod p)) (fiberCount hp241) (mem_univ 0), add_assoc,
    sum_congr rfl hf_sq, sum_congr rfl hf_nsq, sum_const, sum_const, card_sqUnits hp241, hcard_nsq,
    smul_eq_mul, smul_eq_mul] at hfpart
  have hsq_ge : 138980 ≤ N₁ ^ 2 + N₂ ^ 2 := by
    have h358 : (358 : ℤ) ≤ (N₁ : ℤ) := by exact_mod_cast sum_sqUnits_diffCount_ge hp241
    have hpart_z : (484 : ℤ) = 22 + (N₁ : ℤ) + (N₂ : ℤ) := by exact_mod_cast hpart
    exact_mod_cast (show (138980 : ℤ) ≤ (N₁ : ℤ) ^ 2 + (N₂ : ℤ) ^ 2 by nlinarith)
  have hs1 : ∑ u ∈ sqUnits p, (fiberCount hp241 (u : ZMod p)) ^ 2 = 120 * N₁ ^ 2 := by
    rw [sum_congr rfl fun u hu ↦ by rw [hf_sq u hu], sum_const, card_sqUnits hp241, smul_eq_mul]
  have hs2 : ∑ u ∈ univ \ sqUnits p, (fiberCount hp241 (u : ZMod p)) ^ 2 = 120 * N₂ ^ 2 := by
    rw [sum_congr rfl fun u hu ↦ by rw [hf_nsq u hu], sum_const, hcard_nsq, smul_eq_mul]
  have hsqpart := sum_zmod_eq_zero_add_units (fun b ↦ (fiberCount hp241 b) ^ 2)
  rw [hf0, hs1, hs2] at hsqpart
  exact ⟨hf0, by omega, by omega⟩

private lemma sum_bad_sameSlope_eq (hp241 : p = 241) {a : (ZMod p)ˣ} (ha : a ∈ sqUnits p) :
    (∑ b : ZMod p, ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
      fun q ↦ slope q.1.1 = slope q.2.1).card) = 852720 := by
  have h_each : ∀ b : ZMod p, ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
      fun q ↦ slope q.1.1 = slope q.2.1).card =
      ∑ u ∈ sqUnits p, (diffCount hp241 (b * (u : ZMod p))) ^ 2 := fun b ↦ by
    rw [card_filter_eq_prod_eq_sum_sq (pairFiber hp241 a b) (sqUnits p)
      (fun gh ↦ slope gh.1) (fun _ hgh ↦ ((mem_pairFiber_iff hp241 ha).mp hgh).1)]
    exact sum_congr rfl fun u hu ↦ by rw [card_pairFiber_slope hp241 ha b hu]
  simp_rw [h_each]; rw [sum_comm]
  have hu_sum : ∀ u ∈ sqUnits p, ∑ b : ZMod p, (diffCount hp241 (b * (u : ZMod p))) ^ 2 = 7106 :=
    fun u _ ↦ (Equiv.sum_comp (Equiv.mulRight₀ (u : ZMod p) (Units.ne_zero u))
      (fun c ↦ (diffCount hp241 c) ^ 2)).trans (sum_univ_sq_diffCount hp241)
  rw [sum_congr rfl hu_sum, sum_const, card_sqUnits hp241, smul_eq_mul]

private def lineInvariant (a : (ZMod p)ˣ) (b : ZMod p) (g : ZMod p ≃ᵃ[ZMod p] ZMod p) : ZMod p :=
  ((a : ZMod p) - 1) * intercept g - b * (slope g : ZMod p)

private lemma lineInvariant_eq_of_collinear (hp241 : p = 241) {a : (ZMod p)ˣ} (ha : a ∈ sqUnits p)
    {b : ZMod p} {g h u v : ZMod p ≃ᵃ[ZMod p] ZMod p} (hgh : (g, h) ∈ pairFiber hp241 a b)
    (hcol : Collinear (ZMod p) ({toPoint g, toPoint h,
      toPoint u, toPoint v} : Set (ZMod p × ZMod p))) :
    lineInvariant a b g = lineInvariant a b u := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, w, hw⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hw (toPoint g) (by simp)
  obtain ⟨r₂, hr₂⟩ := hw (toPoint h) (by simp)
  obtain ⟨r₃, hr₃⟩ := hw (toPoint u) (by simp)
  have hdet : ((toPoint h).1 - (toPoint g).1) * ((toPoint u).2 - (toPoint g).2) =
      ((toPoint h).2 - (toPoint g).2) * ((toPoint u).1 - (toPoint g).1) := by
    rw [hr₁, hr₂, hr₃]
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp only [toPoint_apply] at hdet
  obtain ⟨_, hsl, _, _, hin⟩ := (mem_pairFiber_iff hp241 ha).mp hgh
  rw [show (slope h : ZMod p) = (slope g : ZMod p) * (a : ZMod p) by
    rw [hsl, Units.val_mul], hin] at hdet
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (by dsimp only [lineInvariant]; linear_combination hdet :
    (slope g : ZMod p) *
      (lineInvariant a b u - lineInvariant a b g) = 0)).resolve_left (Units.ne_zero _))).symm

private lemma sum_bad_lineInvariant_le (hp241 : p = 241) {a : (ZMod p)ˣ} (ha : a ∈ sqUnits p)
    (ha1 : a ≠ 1) :
    (∑ b : ZMod p, ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
      fun q ↦ lineInvariant a b q.1.1 = lineInvariant a b q.2.1).card) ≤ 1536480 := by
  have ha_sub : (a : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ha1 (Units.ext h)
  obtain ⟨hf0, hfnz, _⟩ := fiberCount_sums hp241
  have hc22 : (interval22 hp241).card = 22 := by simp [interval22]
  have hb0_le : ((pairFiber hp241 a 0 ×ˢ pairFiber hp241 a 0).filter
      fun q ↦ lineInvariant a 0 q.1.1 = lineInvariant a 0 q.2.1).card ≤ 316800 := by
    have hle := card_filter_eq_prod_le (pairFiber hp241 a 0) (fun gh ↦ lineInvariant a 0 gh.1) 120
      fun w ↦ by
        rw [← card_sqUnits hp241]
        refine card_le_card_of_injOn (fun gh ↦ slope gh.1)
          (fun gh hgh ↦ ((mem_pairFiber_iff hp241 ha).mp (mem_filter.mp hgh).1).1)
          fun gh₁ h₁ gh₂ h₂ hsl ↦ ?_
        obtain ⟨hm₁, hw₁⟩ := mem_filter.mp h₁; obtain ⟨hm₂, hw₂⟩ := mem_filter.mp h₂
        dsimp only [lineInvariant] at hw₁ hw₂; simp only [zero_mul, sub_zero] at hw₁ hw₂
        exact pairFiber_ext_fst hm₁ hm₂
          (ext_slope_intercept hsl (mul_left_cancel₀ ha_sub (hw₁.trans hw₂.symm)))
    rwa [card_pairFiber hp241 ha 0, hf0] at hle
  have hbnz_le : ∀ b ∈ univ.erase (0 : ZMod p),
      ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
        fun q ↦ lineInvariant a b q.1.1 = lineInvariant a b q.2.1).card ≤
      22 * fiberCount hp241 b := fun b hb ↦ by
    have hb0 : b ≠ 0 := (mem_erase.mp hb).1
    have hle := card_filter_eq_prod_le (pairFiber hp241 a b) (fun gh ↦ lineInvariant a b gh.1) 22
      fun w ↦ by
        rw [← hc22]
        refine card_le_card_of_injOn (fun gh ↦ intercept gh.1)
          (fun gh hgh ↦ ((mem_pairFiber_iff hp241 ha).mp (mem_filter.mp hgh).1).2.2.1)
          fun gh₁ h₁ gh₂ h₂ hint ↦ ?_
        dsimp only at hint
        obtain ⟨hm₁, hw₁⟩ := mem_filter.mp h₁; obtain ⟨hm₂, hw₂⟩ := mem_filter.mp h₂
        have hlin := hw₁.trans hw₂.symm; dsimp only [lineInvariant] at hlin
        exact pairFiber_ext_fst hm₁ hm₂ (ext_slope_intercept
          (Units.ext (mul_left_cancel₀ hb0
            (by linear_combination -hlin + ((a : ZMod p) - 1) * hint))) hint)
    rwa [card_pairFiber hp241 ha b] at hle
  rw [← add_sum_erase (univ : Finset (ZMod p)) _ (mem_univ 0)]
  have hsum_nz := (sum_le_sum hbnz_le).trans_eq
    (by rw [← mul_sum, hfnz] : ∑ b ∈ univ.erase 0, 22 * fiberCount hp241 b = 22 * 55440)
  omega

private noncomputable def goodQuadruples (hp241 : p = 241) (a : (ZMod p)ˣ) (b : ZMod p) :
    Finset (((ZMod p ≃ᵃ[ZMod p] ZMod p) × (ZMod p ≃ᵃ[ZMod p] ZMod p)) ×
      ((ZMod p ≃ᵃ[ZMod p] ZMod p) × (ZMod p ≃ᵃ[ZMod p] ZMod p))) := by
  classical
  exact (pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter fun q ↦
    slope q.1.1 ≠ slope q.2.1 ∧
      ¬ Collinear (ZMod p) ({toPoint q.1.1, toPoint q.1.2,
        toPoint q.2.1, toPoint q.2.2} : Set (ZMod p × ZMod p))

private lemma sum_card_goodQuadruples_ge (hp241 : p = 241) {a : (ZMod p)ˣ} (ha : a ∈ sqUnits p)
    (ha1 : a ≠ 1) :
    21258000 ≤ ∑ b : ZMod p, (goodQuadruples hp241 a b).card := by
  classical
  have hpointwise : ∀ b : ZMod p, (fiberCount hp241 b) ^ 2 ≤
      (goodQuadruples hp241 a b).card +
        ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
          fun q ↦ slope q.1.1 = slope q.2.1).card +
        ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
          fun q ↦ lineInvariant a b q.1.1 = lineInvariant a b q.2.1).card := fun b ↦ by
    have hQ : (pairFiber hp241 a b ×ˢ pairFiber hp241 a b).card = (fiberCount hp241 b) ^ 2 := by
      rw [card_product, card_pairFiber hp241 ha b, sq]
    rw [← hQ]
    have hsub : pairFiber hp241 a b ×ˢ pairFiber hp241 a b ⊆ goodQuadruples hp241 a b ∪
        (((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
            fun q ↦ slope q.1.1 = slope q.2.1) ∪
          ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
            fun q ↦ lineInvariant a b q.1.1 = lineInvariant a b q.2.1)) := fun q hq ↦ by
      by_cases hs : slope q.1.1 = slope q.2.1
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hq, hs⟩))
      · by_cases hc : Collinear (ZMod p) ({toPoint q.1.1, toPoint q.1.2,
            toPoint q.2.1, toPoint q.2.2} : Set (ZMod p × ZMod p))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
            ⟨hq, lineInvariant_eq_of_collinear hp241 ha (mem_product.mp hq).1 hc⟩))
        · unfold goodQuadruples; rw [filter_congr_decidable _ _ _]
          exact mem_union_left _ (mem_filter.mpr ⟨hq, hs, hc⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (by have := card_union_le
            ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
              fun q ↦ slope q.1.1 = slope q.2.1)
            ((pairFiber hp241 a b ×ˢ pairFiber hp241 a b).filter
              fun q ↦ lineInvariant a b q.1.1 = lineInvariant a b q.2.1)
          omega))
  have hsum := sum_le_sum fun b (_ : b ∈ (univ : Finset (ZMod p))) ↦ hpointwise b
  rw [sum_add_distrib, sum_add_distrib, sum_bad_sameSlope_eq hp241 ha] at hsum
  have htot := (fiberCount_sums hp241).2.2
  have hlin := sum_bad_lineInvariant_le hp241 ha ha1
  omega

private lemma counterexample_rootedQuadrangles (hp241 : p = 241) :
    ∃ P : Finset (ZMod p × ZMod p),
      P.card = 2640 ∧ (∀ q ∈ P, q.1 ≠ 0) ∧
      (∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
        Module.finrank (ZMod p) ℓ.direction = 1 →
        AffineSubspace.pointLineIncidences P {ℓ} ≤ 120) ∧
      (∀ c : ZMod p, AffineSubspace.pointLineIncidences P {verticalLine c} ≤ 22) ∧
      2529702000 ≤ (rootedQuadrangles P).card := by
  classical
  let P : Finset (ZMod p × ZMod p) := (gridAff hp241).map toPoint
  have hc22 : (interval22 hp241).card = 22 := by simp [interval22]
  have hP_card : P.card = 2640 := by
    rw [card_map, gridAff, card_affineCartesian, card_sqUnits hp241, hc22]
  have hP_off : ∀ q ∈ P, q.1 ≠ 0 := fun q hq ↦ by
    obtain ⟨g, _, rfl⟩ := mem_map.mp hq; exact toPoint_fst_ne_zero g
  have hvert : ∀ c : ZMod p,
      AffineSubspace.pointLineIncidences P {verticalLine c} ≤ 22 := fun c ↦ by
    simpa only [P, gridAff, hc22] using
      pointLineIncidences_affineCartesian_verticalLine_le (sqUnits p) (interval22 hp241) c
  have hall : ∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
      Module.finrank (ZMod p) ℓ.direction = 1 →
      AffineSubspace.pointLineIncidences P {ℓ} ≤ 120 := fun ℓ hℓ ↦ by
    rcases eq_verticalLine_or_nonVerticalLine_of_finrank_eq_one hℓ with
      ⟨c, rfl⟩ | ⟨s, b, rfl⟩
    · exact (hvert c).trans (by omega)
    · simpa only [P, gridAff, card_sqUnits hp241] using
        pointLineIncidences_affineCartesian_nonVerticalLine_le (sqUnits p) (interval22 hp241) s b
  let idx : Finset ((ZMod p)ˣ × ZMod p) := ((sqUnits p).erase 1) ×ˢ univ
  let goodAll := idx.biUnion fun ab ↦ goodQuadruples hp241 ab.1 ab.2
  have hdisj : (idx : Set ((ZMod p)ˣ × ZMod p)).PairwiseDisjoint
      (fun ab ↦ goodQuadruples hp241 ab.1 ab.2) := by
    intro ab₁ _ ab₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro q hq₁ hq₂; dsimp only at hq₁ hq₂
    unfold goodQuadruples at hq₁ hq₂; rw [filter_congr_decidable _ _ _] at hq₁ hq₂
    have hp₁ := (mem_product.mp (mem_filter.mp hq₁).1).1
    have hp₂ := (mem_product.mp (mem_filter.mp hq₂).1).1
    rw [pairFiber, mem_filter] at hp₁ hp₂
    obtain ⟨ha, hb⟩ := ofSlopeIntercept_inj.mp (hp₁.2.symm.trans hp₂.2)
    exact hne (Prod.ext ha hb)
  have hgood_card : 2529702000 ≤ goodAll.card := by
    rw [card_biUnion hdisj, sum_product]
    have hcard_er : ((sqUnits p).erase 1).card = 119 := by
      rw [card_erase_of_mem one_mem_sqUnits, card_sqUnits hp241]
    calc 2529702000 = ∑ _a ∈ (sqUnits p).erase 1, 21258000 := by
            rw [sum_const, hcard_er, smul_eq_mul]
      _ ≤ ∑ a ∈ (sqUnits p).erase 1, ∑ b : ZMod p, (goodQuadruples hp241 a b).card :=
            sum_le_sum fun a ha ↦
              sum_card_goodQuadruples_ge hp241 (mem_erase.mp ha).2 (mem_erase.mp ha).1
  let e : (ZMod p ≃ᵃ[ZMod p] ZMod p) ↪ ZMod p × ZMod p := toPoint
  let emb4 := (e.prodMap e).prodMap (e.prodMap e)
  have hmap_sub : goodAll.map emb4 ⊆ rootedQuadrangles P := fun q' hq' ↦ by
    obtain ⟨⟨⟨g, h⟩, ⟨u, v⟩⟩, hq, rfl⟩ := mem_map.mp hq'
    obtain ⟨⟨a, b⟩, _, hab⟩ := mem_biUnion.mp hq
    unfold goodQuadruples at hab; rw [filter_congr_decidable _ _ _] at hab
    obtain ⟨hprod, hsl_ne, hncol⟩ := mem_filter.mp hab
    obtain ⟨hgh, huv⟩ := mem_product.mp hprod
    rw [pairFiber, mem_filter, mem_product] at hgh huv
    change ((e g, e h), (e u, e v)) ∈ rootedQuadrangles P
    exact mem_rootedQuadrangles_iff.mpr ⟨mem_map_of_mem e hgh.1.1, mem_map_of_mem e hgh.1.2,
      mem_map_of_mem e huv.1.1, mem_map_of_mem e huv.1.2,
      (isRootedQuadrangle_toPoint_iff g h u v).mpr
        ⟨hgh.2.trans huv.2.symm, hncol, hsl_ne⟩⟩
  exact ⟨P, hP_card, hP_off, hall, hvert,
    hgood_card.trans ((card_map emb4).symm.le.trans (card_le_card hmap_sub))⟩

end PrimeParam

private lemma rhs_241_lt :
    (22 : ℝ) ^ (1 / 2 : ℝ) * (2640 : ℝ) ^ (5 / 2 : ℝ) + (120 : ℝ) * (2640 : ℝ) ^ 2 <
      (2529702000 : ℝ) := by
  have h52 : (2640 : ℝ) ^ (5 / 2 : ℝ) = (2640 : ℝ) ^ (1 / 2 : ℝ) * (2640 : ℝ) ^ 2 := by
    rw [show (5 / 2 : ℝ) = 1 / 2 + (2 : ℕ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_natCast]
  have hsqrt : (22 : ℝ) ^ (1 / 2 : ℝ) * (2640 : ℝ) ^ (1 / 2 : ℝ) ≤ 241 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    calc ((22 : ℝ) * 2640) ^ (1 / 2 : ℝ)
        ≤ ((241 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 241 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hterm1 : (22 : ℝ) ^ (1 / 2 : ℝ) * (2640 : ℝ) ^ (5 / 2 : ℝ) ≤ 241 * (2640 : ℝ) ^ 2 := by
    rw [h52, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hsqrt (by positivity)
  linarith [show (241 : ℝ) * (2640 : ℝ) ^ 2 + (120 : ℝ) * (2640 : ℝ) ^ 2 = 2516025600 by norm_num]

end Counterexample241

/-- Disproof of the unit-constant bound `|𝒬(P)| ≤ m ^ (1/2) * |P| ^ (5/2) + M * |P| ^ 2`
(omitting the implicit multiplicative constant `K > 0` present in
`exists_const_card_rootedQuadrangles_le`): even for planar point sets `P ⊆ (ZMod p)²` disjoint
from the `y`-axis `x = 0`, the inequality fails at `p = 241`, `m = 22`, `M = 120`, `|P| = 2640`. -/
theorem not_forall_card_rootedQuadrangles_le_one :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p)) (M m : ℕ),
        (∀ q ∈ P, q.1 ≠ 0) →
        (∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
          Module.finrank (ZMod p) ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences P {ℓ} ≤ M) →
        (∀ c : ZMod p,
          AffineSubspace.pointLineIncidences P {verticalLine c} ≤ m) →
        m * P.card ≤ p ^ 2 →
        ((rootedQuadrangles P).card : ℝ) ≤
          (m : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) + (M : ℝ) * (P.card : ℝ) ^ 2 := by
  intro hall
  obtain ⟨p, hp_prime, hp241⟩ : ∃ p : ℕ, p.Prime ∧ p = 241 := ⟨241, by norm_num, rfl⟩
  let _ : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨P, hcard, hoff, hM, hm, hQ_ge⟩ := counterexample_rootedQuadrangles hp241
  have hp_le : 22 * P.card ≤ p ^ 2 := by rw [hcard, hp241]; norm_num
  have hle := hall p P 120 22 hoff hM hm hp_le
  rw [hcard] at hle
  have hQ_real : (2529702000 : ℝ) ≤ ((rootedQuadrangles P).card : ℝ) := by exact_mod_cast hQ_ge
  linarith [rhs_241_lt]

/-- Disproof of the unit-constant projective rooted quadrangle bound
`|projRootedQuadrangles P| ≤ m ^ (1/2) * |P| ^ (5/2) + M * |P| ^ 2` on off-`y`-axis planar point
sets `P ⊆ (ZMod p)²` (contrasting with `exists_const_card_projRootedQuadrangles_le`). -/
theorem not_forall_card_projRootedQuadrangles_le_one :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p)) (M m : ℕ),
        (∀ q ∈ P, q.1 ≠ 0) →
        (∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
          Module.finrank (ZMod p) ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences P {ℓ} ≤ M) →
        (∀ c : ZMod p,
          AffineSubspace.pointLineIncidences P {verticalLine c} ≤ m) →
        m * P.card ≤ p ^ 2 →
        ((projRootedQuadrangles P).card : ℝ) ≤
          (m : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) + (M : ℝ) * (P.card : ℝ) ^ 2 := by
  intro hall
  refine not_forall_card_rootedQuadrangles_le_one fun p _ P M m hoff hM hm hp ↦ ?_
  have hsub : ((rootedQuadrangles P).card : ℝ) ≤ ((projRootedQuadrangles P).card : ℝ) := by
    exact_mod_cast card_le_card (rootedQuadrangles_subset_projRootedQuadrangles P)
  exact hsub.trans (hall p P M m hoff hM hm hp)

/-- Disproof of the unit-constant bound `|𝒬(P)| ≤ m ^ (1/2) * |P| ^ (5/2) + M * |P| ^ 2` over
unrestricted planar point sets `P ⊆ (ZMod p)²`. -/
theorem not_forall_card_rootedQuadrangles_le_one_unrestricted :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p)) (M m : ℕ),
        (∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
          Module.finrank (ZMod p) ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences P {ℓ} ≤ M) →
        (∀ c : ZMod p,
          AffineSubspace.pointLineIncidences P {verticalLine c} ≤ m) →
        m * P.card ≤ p ^ 2 →
        ((rootedQuadrangles P).card : ℝ) ≤
          (m : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) + (M : ℝ) * (P.card : ℝ) ^ 2 :=
  fun hall ↦ not_forall_card_rootedQuadrangles_le_one fun p _ P M m _ hM hm hp ↦
    hall p P M m hM hm hp

/-- Disproof of the unit-constant bound
`|projRootedQuadrangles P| ≤ m ^ (1/2) * |P| ^ (5/2) + M * |P| ^ 2` over unrestricted planar
point sets `P ⊆ (ZMod p)²`. -/
theorem not_forall_card_projRootedQuadrangles_le_one_unrestricted :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p)) (M m : ℕ),
        (∀ ℓ : AffineSubspace (ZMod p) (ZMod p × ZMod p),
          Module.finrank (ZMod p) ℓ.direction = 1 →
          AffineSubspace.pointLineIncidences P {ℓ} ≤ M) →
        (∀ c : ZMod p,
          AffineSubspace.pointLineIncidences P {verticalLine c} ≤ m) →
        m * P.card ≤ p ^ 2 →
        ((projRootedQuadrangles P).card : ℝ) ≤
          (m : ℝ) ^ (1 / 2 : ℝ) * (P.card : ℝ) ^ (5 / 2 : ℝ) + (M : ℝ) * (P.card : ℝ) ^ 2 :=
  fun hall ↦ not_forall_card_projRootedQuadrangles_le_one fun p _ P M m _ hM hm hp ↦
    hall p P M m hM hm hp

end QuadrangleDisproof

end Papers.arxiv_1911_03401
