module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moshayedi, Fabio Musio, "Computation
   of Kontsevich Weights of Connection and Curvature Graphs for Symplectic Poisson Structures",
   arXiv:1912.08742, https://arxiv.org/abs/1912.08742, DOI:
   https://doi.org/10.4310/ATMP.2021.v25.n5.a5. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_08742.FedosovGlobalization
public import Papers.arxiv_1912_08742.CotangentLift

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Nat.Choose.Sum

/-!
# Lifted Cotangent Curvature Simplification and Source Discrepancy Disproofs

Formalization of the Section 3.5 simplification of the lifted deformed connection and Weyl
curvature 2-form on the cotangent bundle `N = T^* M` — including the sharper vanishing theorem
`weylCurv (cotangentLift φ) (C ∘ darbouxPoisson d) = 0` — together with four public standard-axiom
disproofs documenting minor source discrepancies in Moshayedi and Musio (`arXiv:1912.08742v2`).

## Main declarations

- **Section 3.5 (lifted connection and curvature)**:
  - `iterPDerivFin_grothendieckR_cotangentLift_eq_zero`
  - `deformedConnTerm_cotangentLift_eq_zero_of_two_right`,
    `deformedConnTerm_cotangentLift_eq_filter`
  - `weylCurvTerm_cotangentLift_eq_zero_of_three_le`, `weylCurv_cotangentLift_eq`,
    `weylCurv_cotangentLift_explicit`
  - `weylCurvTerm_one_cotangentLift_eq_zero`, `weylCurv_cotangentLift_eq_zero`
- **Source discrepancy disproofs (standard Lean axioms only)**:
  - `shearFormalExpMap`, `pullbackBivector_shearFormalExpMap`,
    `weylCurvTerm_one_shearFormalExpMap`, `fedosov_curvature_sign_disproof`
  - `upsilonWeight_zero_ne_zero`
  - `grothendieckConnOneForm_closed_not_pullback`
  - `appendixA3_intermediate_eq_false`

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Section 3.5 (Eqs. `(106)`–`(107)`,
lines `1656–1668`), and documents minor source discrepancies at Section 2.2 (line `1400`),
Section 3.4 Eqs. `(95)` & `(101)` (lines `1599–1601`, `1628–1630`), Section 3.4 prose after
Eq. `(99)` (lines `1620–1626`), and Appendix A.3 Eq. `(125)` (line `1757`).

## Formalization notes

All four documented discrepancies are minor, repairable discrepancies disproved here under
standard Lean axioms; see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

/-! ### Part A: Section 3.5 — Lifted Connection and Curvature 2-Form on `T^* M` -/

section CotangentCurvature

private lemma iterPDerivFin_eq_iterPDeriv {ι : Type*} :
    ∀ (n : ℕ) (I : Fin n → ι) (σ : MvPowerSeries ι ℝ),
      iterPDerivFin n I σ = iterPDeriv (List.ofFn I) σ
  | 0, I, σ => by simp [iterPDerivFin_zero]
  | n + 1, I, σ => by
    rw [iterPDerivFin_succ, List.ofFn_succ, iterPDeriv_cons,
      iterPDerivFin_eq_iterPDeriv n (Fin.tail I) σ]
    rfl

private lemma length_filter_ofFn {α : Type*} (P : α → Bool) :
    ∀ {n : ℕ} (I : Fin n → α),
      ((List.ofFn I).filter P).length = (Finset.univ.filter fun r : Fin n ↦ P (I r)).card
  | 0, I => by simp
  | n + 1, I => by
    rw [List.ofFn_succ, List.filter_cons, Finset.card_filter, Fin.sum_univ_succ]
    have ih : ((List.ofFn fun i : Fin n ↦ I i.succ).filter P).length =
        ∑ i : Fin n, if P (I i.succ) = true then 1 else 0 := by
      rw [← Finset.card_filter]
      exact length_filter_ofFn P (fun i ↦ I i.succ)
    cases h0 : P (I 0) <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ih] <;> omega

/-- Any `Fin n`-indexed iterated partial derivative of `(R̄)^k_a` with at least two vertical
(`Sum.isRight`) indices vanishes identically (Section 3.5, line `1662`). -/
theorem iterPDerivFin_grothendieckR_cotangentLift_eq_zero {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a k : Fin d ⊕ Fin d) {n : ℕ} {I : Fin n → Fin d ⊕ Fin d}
    (hI : 2 ≤ (Finset.univ.filter fun r : Fin n ↦ (I r).isRight).card) :
    iterPDerivFin n I (grothendieckR (cotangentLift φ) x a k) = 0 := by
  rw [iterPDerivFin_eq_iterPDeriv]
  exact iterPDeriv_grothendieckR_cotangentLift_eq_zero φ x a k
    (by rwa [length_filter_ofFn Sum.isRight I])

/-- Every summand in `deformedConnTerm` for `cotangentLift φ` with at least two `p̄`-derivatives
on `R̄` vanishes identically (Section 3.5, line `1662`). -/
theorem deformedConnTerm_cotangentLift_eq_zero_of_two_right {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (σ : MvPowerSeries (Fin d ⊕ Fin d) ℝ) (a k : Fin d ⊕ Fin d)
    {n : ℕ} {I J : Fin n → Fin d ⊕ Fin d}
    (hI : 2 ≤ (Finset.univ.filter fun r : Fin n ↦ (I r).isRight).card) :
    (∏ r : Fin n, C (darbouxPoisson d (I r) (J r))) *
        iterPDerivFin n I (grothendieckR (cotangentLift φ) x a k) *
        pderiv (R := ℝ) k (iterPDerivFin n J σ) = 0 := by
  rw [iterPDerivFin_grothendieckR_cotangentLift_eq_zero φ x a k hI, mul_zero, zero_mul]

/-- Filtered expansion of `deformedConnTerm` for `cotangentLift φ`, keeping only multi-indices `I`
with at most one `Sum.isRight` derivative (Section 3.5, Eq. `(106)`, line `1662`). -/
theorem deformedConnTerm_cotangentLift_eq_filter {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (σ : MvPowerSeries (Fin d ⊕ Fin d) ℝ) (a : Fin d ⊕ Fin d) (n : ℕ) :
    deformedConnTerm n (grothendieckR (cotangentLift φ) x)
        (fun i j ↦ C (darbouxPoisson d i j)) σ a =
      (((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ * upsilonWeight n) •
        ∑ k : Fin d ⊕ Fin d,
          ∑ I ∈ Finset.univ.filter
              (fun I : Fin n → Fin d ⊕ Fin d ↦
                (Finset.univ.filter fun r : Fin n ↦ (I r).isRight).card ≤ 1),
            ∑ J : Fin n → Fin d ⊕ Fin d,
              (∏ r : Fin n, C (darbouxPoisson d (I r) (J r))) *
                iterPDerivFin n I (grothendieckR (cotangentLift φ) x a k) *
                pderiv (R := ℝ) k (iterPDerivFin n J σ) := by
  rw [deformedConnTerm_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hI ↦ ?_
  have hge : 2 ≤ (Finset.univ.filter fun r : Fin n ↦ (I r).isRight).card := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hI; omega
  exact Finset.sum_eq_zero fun J _ ↦
    deformedConnTerm_cotangentLift_eq_zero_of_two_right φ x σ a k hge

/-- For `n ≥ 3`, the order-`n` Weyl curvature coefficient vanishes on the cotangent bundle
`T^* M` by the Darboux pairing pigeonhole argument (Section 3.5, line `1663`). -/
theorem weylCurvTerm_cotangentLift_eq_zero_of_three_le {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a b : Fin d ⊕ Fin d) {n : ℕ} (hn : 3 ≤ n) :
    weylCurvTerm n (grothendieckR (cotangentLift φ) x)
      (fun i j ↦ C (darbouxPoisson d i j)) a b = 0 := by
  rw [weylCurvTerm_def]
  suffices hsum : (∑ k : Fin d ⊕ Fin d, ∑ l : Fin d ⊕ Fin d,
      ∑ I : Fin n → Fin d ⊕ Fin d, ∑ J : Fin n → Fin d ⊕ Fin d,
        (∏ r : Fin n, C (darbouxPoisson d (I r) (J r))) *
          pderiv (R := ℝ) l (iterPDerivFin n I (grothendieckR (cotangentLift φ) x a k)) *
          pderiv (R := ℝ) k (iterPDerivFin n J (grothendieckR (cotangentLift φ) x b l))) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
    Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_
  by_cases hzero : ∃ r : Fin n, darbouxPoisson d (I r) (J r) = 0
  · obtain ⟨r, hr⟩ := hzero
    have hprod : (∏ s : Fin n,
        (C (darbouxPoisson d (I s) (J s)) : MvPowerSeries (Fin d ⊕ Fin d) ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr, map_zero])
    rw [hprod, zero_mul, zero_mul]
  · push Not at hzero
    have hpair : ∀ r : Fin n,
        (if (I r).isRight then (1 : ℕ) else 0) + (if (J r).isRight then 1 else 0) = 1 := by
      intro r
      obtain ⟨p, ⟨hI, hJ⟩ | ⟨hI, hJ⟩⟩ := (darbouxPoisson_ne_zero_iff d (I r) (J r)).mp (hzero r) <;>
        simp [hI, hJ]
    have hcard : (Finset.univ.filter fun r : Fin n ↦ (I r).isRight).card +
        (Finset.univ.filter fun r : Fin n ↦ (J r).isRight).card = n := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      simpa using Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦ hpair r
    have hcase : 2 ≤ (Finset.univ.filter fun r : Fin n ↦ (I r).isRight).card ∨
        2 ≤ (Finset.univ.filter fun r : Fin n ↦ (J r).isRight).card := by omega
    rcases hcase with hI | hJ
    · rw [iterPDerivFin_grothendieckR_cotangentLift_eq_zero φ x a k hI, map_zero, mul_zero,
        zero_mul]
    · rw [iterPDerivFin_grothendieckR_cotangentLift_eq_zero φ x b l hJ, map_zero, mul_zero]

/-- Truncation of the lifted Weyl curvature `F(R̄, R̄, Tφ̄* π)` to order `ħ^1` (Section 3.5,
Eq. `(107)`). -/
theorem weylCurv_cotangentLift_eq {d : ℕ} (φ : FormalExpMap (Fin d)) (x : (Fin d ⊕ Fin d) → ℝ)
    (a b : Fin d ⊕ Fin d) :
    weylCurv (cotangentLift φ) (fun _ i j ↦ C (darbouxPoisson d i j)) x a b =
      PowerSeries.X * PowerSeries.C (weylCurvTerm 1 (grothendieckR (cotangentLift φ) x)
        (fun i j ↦ C (darbouxPoisson d i j)) a b) := by
  apply PowerSeries.ext; intro n
  rw [coeff_weylCurv]
  match n with
  | 0 =>
    rw [PowerSeries.coeff_zero_X_mul]
    exact weylCurvTerm_even (by decide : Even 0) _ _ _ _
  | 1 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]
  | 2 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0)]
    exact weylCurvTerm_even (by decide : Even 2) _ _ _ _
  | m + 3 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_of_ne_zero (by omega)]
    exact weylCurvTerm_cotangentLift_eq_zero_of_three_le φ x a b (by omega)

/-- Explicit order-`ħ^1` formula for `F(R̄, R̄, Tφ̄* π)` omitting summands with at least two
`p̄`-derivatives on either `R̄` factor (Section 3.5, Eq. `(107)`). -/
theorem weylCurv_cotangentLift_explicit {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a b : Fin d ⊕ Fin d) :
    weylCurv (cotangentLift φ) (fun _ i j ↦ C (darbouxPoisson d i j)) x a b =
      PowerSeries.X * PowerSeries.C ((1 / 48 : ℝ) •
        ∑ k : Fin d ⊕ Fin d, ∑ l : Fin d ⊕ Fin d,
          ∑ r ∈ Finset.univ.filter (fun r : Fin d ⊕ Fin d ↦ !(l.isRight && r.isRight)),
            ∑ s ∈ Finset.univ.filter (fun s : Fin d ⊕ Fin d ↦ !(k.isRight && s.isRight)),
              C (darbouxPoisson d r s) *
                pderiv (R := ℝ) r (pderiv (R := ℝ) l (grothendieckR (cotangentLift φ) x a k)) *
                pderiv (R := ℝ) s (pderiv (R := ℝ) k (grothendieckR (cotangentLift φ) x b l))) := by
  rw [weylCurv_cotangentLift_eq, weylCurvTerm_one]
  refine congrArg
    (fun t : MvPowerSeries (Fin d ⊕ Fin d) ℝ ↦ PowerSeries.X * PowerSeries.C ((1 / 48 : ℝ) • t)) ?_
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  trans ∑ r ∈ Finset.univ.filter (fun r : Fin d ⊕ Fin d ↦ !(l.isRight && r.isRight)),
      ∑ s : Fin d ⊕ Fin d, C (darbouxPoisson d r s) *
        pderiv (R := ℝ) r (pderiv (R := ℝ) l (grothendieckR (cotangentLift φ) x a k)) *
        pderiv (R := ℝ) s (pderiv (R := ℝ) k (grothendieckR (cotangentLift φ) x b l))
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
    have hlr : l.isRight = true ∧ r.isRight = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hr
      exact hr
    have h0 : pderiv (R := ℝ) r (pderiv (R := ℝ) l (grothendieckR (cotangentLift φ) x a k)) = 0 :=
      ((grothendieckR_cotangentLift_hasFiberDegLeOne φ x a k).pderiv_P hlr.1).pderiv_P hlr.2
    exact Finset.sum_eq_zero fun s _ ↦ by rw [h0, mul_zero, zero_mul]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
    have hks : k.isRight = true ∧ s.isRight = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hs
      exact hs
    have h0 : pderiv (R := ℝ) s (pderiv (R := ℝ) k (grothendieckR (cotangentLift φ) x b l)) = 0 :=
      ((grothendieckR_cotangentLift_hasFiberDegLeOne φ x b l).pderiv_P hks.1).pderiv_P hks.2
    rw [h0, mul_zero]

/-- In fact, every summand in the order-`ħ^1` Weyl curvature `weylCurvTerm 1` of `cotangentLift φ`
vanishes because the base (`Sum.inl`) components of `R̄` are independent of `p̄`. -/
theorem weylCurvTerm_one_cotangentLift_eq_zero {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a b : Fin d ⊕ Fin d) :
    weylCurvTerm 1 (grothendieckR (cotangentLift φ) x)
      (fun i j ↦ C (darbouxPoisson d i j)) a b = 0 := by
  rw [weylCurvTerm_one]
  suffices hsum : (∑ k : Fin d ⊕ Fin d, ∑ l : Fin d ⊕ Fin d, ∑ r : Fin d ⊕ Fin d,
      ∑ s : Fin d ⊕ Fin d, C (darbouxPoisson d r s) *
        pderiv (R := ℝ) r (pderiv (R := ℝ) l (grothendieckR (cotangentLift φ) x a k)) *
        pderiv (R := ℝ) s (pderiv (R := ℝ) k (grothendieckR (cotangentLift φ) x b l))) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hrs : darbouxPoisson d r s = 0
  · rw [hrs, map_zero, zero_mul, zero_mul]
  · obtain ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (darbouxPoisson_ne_zero_iff d r s).mp hrs
    · cases l with
      | inl lq =>
        rw [pderiv_comm (Sum.inr p) k,
          (grothendieckR_cotangentLift_hasFiberDegZero_inl φ x b lq).pderiv_P rfl,
          map_zero, mul_zero]
      | inr lq =>
        cases k with
        | inl kt =>
          rw [(grothendieckR_cotangentLift_hasFiberDegZero_inl φ x a kt).pderiv_P rfl,
            map_zero, mul_zero, zero_mul]
        | inr kt =>
          rw [((grothendieckR_cotangentLift_hasFiberDegLeOne φ x b (Sum.inr lq)).pderiv_P
            rfl).pderiv_P rfl, mul_zero]
    · cases k with
      | inl kt =>
        rw [pderiv_comm (Sum.inr p) l,
          (grothendieckR_cotangentLift_hasFiberDegZero_inl φ x a kt).pderiv_P rfl,
          map_zero, mul_zero, zero_mul]
      | inr kt =>
        cases l with
        | inl lq =>
          rw [(grothendieckR_cotangentLift_hasFiberDegZero_inl φ x b lq).pderiv_P rfl,
            map_zero, mul_zero]
        | inr lq =>
          rw [((grothendieckR_cotangentLift_hasFiberDegLeOne φ x a (Sum.inr kt)).pderiv_P
            rfl).pderiv_P rfl, mul_zero, zero_mul]

/-- Complete vanishing of the lifted Weyl curvature 2-form `F(R̄, R̄, Tφ̄* π) = 0` on `T^* M`. -/
theorem weylCurv_cotangentLift_eq_zero {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a b : Fin d ⊕ Fin d) :
    weylCurv (cotangentLift φ) (fun _ i j ↦ C (darbouxPoisson d i j)) x a b = 0 := by
  rw [weylCurv_cotangentLift_eq, weylCurvTerm_one_cotangentLift_eq_zero, map_zero, mul_zero]

end CotangentCurvature

/-! ### Part B: Four Source Discrepancy Disproofs (Standard Lean Axioms Only) -/

section SourceDiscrepancyNotes

private abbrev I2 := Fin 1 ⊕ Fin 1
private abbrev i0 : I2 := Sum.inl 0
private abbrev i1 : I2 := Sum.inr 0

private lemma I2_eq_i0_or_i1 (i : I2) : i = i0 ∨ i = i1 := by
  rcases i with a | a
  · exact Or.inl (congrArg Sum.inl (Subsingleton.elim a 0))
  · exact Or.inr (congrArg Sum.inr (Subsingleton.elim a 0))

private lemma sum_I2 {M : Type*} [AddCommMonoid M] (f : I2 → M) :
    ∑ i : I2, f i = f i0 + f i1 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]

private lemma contDiff_coeff_mul_I2 {A B : (I2 → ℝ) → MvPowerSeries I2 ℝ}
    (hA : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (A x)))
    (hB : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (B x))) (α : I2 →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (A x * B x)) := by
  simp_rw [coeff_mul]
  exact ContDiff.sum fun p _ ↦ (hA p.1).mul (hB p.2)

private lemma coeff_single_eq_constantCoeff_pderiv {ι : Type*}
    (j : ι) (σ : MvPowerSeries ι ℝ) :
    coeff (Finsupp.single j 1) σ = constantCoeff (pderiv (R := ℝ) j σ) := by
  classical
  rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add]
  simp

private def shearU (x : I2 → ℝ) : MvPowerSeries I2 ℝ :=
  X i0 + C (x i1) * X i1 ^ 3

private lemma shearU_smooth (α : I2 →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (shearU x)) := by
  have hfn : (fun x ↦ coeff α (shearU x)) =
      fun x ↦ coeff α (X i0) + x i1 * coeff α (X i1 ^ 3) := by
    ext x; simp [shearU, coeff_C_mul]
  rw [hfn]
  exact contDiff_const.add ((contDiff_apply ℝ (fun _ : I2 ↦ ℝ) i1).mul contDiff_const)

private lemma constantCoeff_shearU (x : I2 → ℝ) : constantCoeff (shearU x) = 0 := by
  simp [shearU]

private lemma pderiv_i0_shearU (x : I2 → ℝ) : pderiv (R := ℝ) i0 (shearU x) = 1 := by
  have h1 : pderiv (R := ℝ) i0 (X i1 ^ 3 : MvPowerSeries I2 ℝ) = 0 := by
    rw [pow_succ, pow_succ, pow_one, Derivation.leibniz, Derivation.leibniz]
    simp [i0, i1]
  rw [shearU, map_add, Derivation.leibniz, pderiv_C, h1]
  simp

private lemma pderiv_i1_shearU (x : I2 → ℝ) :
    pderiv (R := ℝ) i1 (shearU x) = C (3 * x i1) * X i1 ^ 2 := by
  have h1 : pderiv (R := ℝ) i1 (X i1 ^ 3 : MvPowerSeries I2 ℝ) = C (3 : ℝ) * X i1 ^ 2 := by
    rw [pow_succ, pow_succ, pow_one, Derivation.leibniz, Derivation.leibniz]
    simp [smul_eq_mul, map_ofNat]
    ring
  rw [shearU, map_add, Derivation.leibniz, pderiv_C, h1]
  simp only [pderiv_X, Pi.single_apply, i0, i1, reduceCtorEq, ↓reduceIte, zero_add,
    smul_eq_mul, map_mul, map_ofNat]
  ring

private lemma pderiv_pow_three {ι : Type*} (j : ι) (f : MvPowerSeries ι ℝ) :
    pderiv (R := ℝ) j (f ^ 3) = C (3 : ℝ) * f ^ 2 * pderiv (R := ℝ) j f := by
  rw [pow_succ, pow_succ, pow_one, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, map_ofNat]
  ring

/-- Explicit polynomial symplectic formal exponential map on `ℝ²` (`Fin 1 ⊕ Fin 1`):
`φ₀(x, y) = x₀ + y₀ + x₁ y₁³`, `φ₁(x, y) = x₁ + y₁ + x₀ (y₀ + x₁ y₁³)³`. -/
def shearFormalExpMap : FormalExpMap (Fin 1 ⊕ Fin 1) where
  series x
    | Sum.inl _ => C (x i0) + shearU x
    | Sum.inr _ => C (x i1) + X i1 + C (x i0) * shearU x ^ 3
  smooth_coeff i α := by
    cases i with
    | inl a =>
      have hfn : (fun x ↦ coeff α (C (x i0) + shearU x)) =
          fun x ↦ coeff α (C (x i0)) + coeff α (shearU x) := by ext x; simp
      rw [hfn]
      refine ContDiff.add ?_ (shearU_smooth α)
      simp only [coeff_C]
      split_ifs
      · exact contDiff_apply ℝ (fun _ : I2 ↦ ℝ) i0
      · exact contDiff_const
    | inr a =>
      have hu2 : ∀ β, ContDiff ℝ ⊤ (fun x ↦ coeff β (shearU x * shearU x)) :=
        contDiff_coeff_mul_I2 shearU_smooth shearU_smooth
      have hu3 : ∀ β, ContDiff ℝ ⊤ (fun x ↦ coeff β (shearU x ^ 3)) := fun β ↦ by
        have hpow : ∀ x, shearU x ^ 3 = shearU x * shearU x * shearU x := fun x ↦ by ring
        simp_rw [hpow]
        exact contDiff_coeff_mul_I2 hu2 shearU_smooth β
      have hfn : (fun x ↦ coeff α (C (x i1) + X i1 + C (x i0) * shearU x ^ 3)) =
          fun x ↦ coeff α (C (x i1)) + coeff α (X i1) + x i0 * coeff α (shearU x ^ 3) := by
        ext x; simp [coeff_C_mul]
      rw [hfn]
      refine (ContDiff.add ?_ contDiff_const).add
        ((contDiff_apply ℝ (fun _ : I2 ↦ ℝ) i0).mul (hu3 α))
      simp only [coeff_C]
      split_ifs
      · exact contDiff_apply ℝ (fun _ : I2 ↦ ℝ) i1
      · exact contDiff_const
  constantCoeff_eq x i := by
    rcases I2_eq_i0_or_i1 i with rfl | rfl <;>
      simp [constantCoeff_shearU]
  linear_eq x i j := by
    rw [coeff_single_eq_constantCoeff_pderiv]
    rcases I2_eq_i0_or_i1 i with rfl | rfl
    · rcases I2_eq_i0_or_i1 j with rfl | rfl
      · simp [pderiv_i0_shearU]
      · simp [pderiv_i1_shearU, i0, i1]
    · rcases I2_eq_i0_or_i1 j with rfl | rfl
      · simp [Derivation.leibniz, constantCoeff_shearU, i0, i1]
      · simp [Derivation.leibniz, constantCoeff_shearU]

private lemma shearFormalExpMap_series_i0 (x : I2 → ℝ) :
    shearFormalExpMap.series x i0 = C (x i0) + shearU x := rfl

private lemma shearFormalExpMap_series_i1 (x : I2 → ℝ) :
    shearFormalExpMap.series x i1 = C (x i1) + X i1 + C (x i0) * shearU x ^ 3 := rfl

private lemma fiberJacobian_shearFormalExpMap (x : I2 → ℝ) :
    fiberJacobian shearFormalExpMap x i0 i0 = 1 ∧
    fiberJacobian shearFormalExpMap x i0 i1 = C (3 * x i1) * X i1 ^ 2 ∧
    fiberJacobian shearFormalExpMap x i1 i0 = C (3 * x i0) * shearU x ^ 2 ∧
    fiberJacobian shearFormalExpMap x i1 i1 =
      1 + (C (3 * x i1) * X i1 ^ 2) * (C (3 * x i0) * shearU x ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fiberJacobian_apply, shearFormalExpMap_series_i0, pderiv_i0_shearU]
  · simp [fiberJacobian_apply, shearFormalExpMap_series_i0, pderiv_i1_shearU]
  · rw [fiberJacobian_apply, shearFormalExpMap_series_i1, map_add, map_add, pderiv_C, pderiv_X,
      Derivation.leibniz, pderiv_C, pderiv_pow_three, pderiv_i0_shearU]
    simp only [Pi.single_apply, i0, i1, reduceCtorEq, ↓reduceIte, add_zero, zero_add,
      smul_eq_mul, mul_one, map_mul, map_ofNat]
    ring
  · rw [fiberJacobian_apply, shearFormalExpMap_series_i1, map_add, map_add, pderiv_C, pderiv_X,
      Derivation.leibniz, pderiv_C, pderiv_pow_three, pderiv_i1_shearU]
    simp only [Pi.single_apply, ↓reduceIte, zero_add, smul_eq_mul, map_mul, map_ofNat]
    ring

private lemma fiberJacobianInv_shearFormalExpMap (x : I2 → ℝ) :
    fiberJacobianInv shearFormalExpMap x i0 i0 =
      1 + (C (3 * x i1) * X i1 ^ 2) * (C (3 * x i0) * shearU x ^ 2) ∧
    fiberJacobianInv shearFormalExpMap x i0 i1 = -(C (3 * x i1) * X i1 ^ 2) ∧
    fiberJacobianInv shearFormalExpMap x i1 i0 = -(C (3 * x i0) * shearU x ^ 2) ∧
    fiberJacobianInv shearFormalExpMap x i1 i1 = 1 := by
  set A : MvPowerSeries I2 ℝ := C (3 * x i1) * X i1 ^ 2
  set B : MvPowerSeries I2 ℝ := C (3 * x i0) * shearU x ^ 2
  let M : Matrix I2 I2 (MvPowerSeries I2 ℝ) := fun r s ↦
    match r, s with
    | Sum.inl _, Sum.inl _ => 1 + A * B
    | Sum.inl _, Sum.inr _ => -A
    | Sum.inr _, Sum.inl _ => -B
    | Sum.inr _, Sum.inr _ => 1
  have hJ := fiberJacobian_shearFormalExpMap x
  have hMJ : M * fiberJacobian shearFormalExpMap x = 1 := by
    apply Matrix.ext; intro r s
    rw [Matrix.mul_apply, sum_I2]
    rcases I2_eq_i0_or_i1 r with rfl | rfl <;> rcases I2_eq_i0_or_i1 s with rfl | rfl <;>
      simp only [M, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, Matrix.one_apply, i0, i1, reduceCtorEq,
        ↓reduceIte] <;> ring
  have hEq : fiberJacobianInv shearFormalExpMap x = M := by
    calc fiberJacobianInv shearFormalExpMap x
        = 1 * fiberJacobianInv shearFormalExpMap x := (Matrix.one_mul _).symm
      _ = (M * fiberJacobian shearFormalExpMap x) * fiberJacobianInv shearFormalExpMap x := by
          rw [hMJ]
      _ = M * (fiberJacobian shearFormalExpMap x * fiberJacobianInv shearFormalExpMap x) :=
          Matrix.mul_assoc _ _ _
      _ = M := by rw [mul_fiberJacobianInv, Matrix.mul_one]
  simp [hEq, M, A, B, i0, i1]

/-- `shearFormalExpMap` is a formal symplectomorphism preserving `darbouxPoisson 1`. -/
theorem pullbackBivector_shearFormalExpMap (x : Fin 1 ⊕ Fin 1 → ℝ) (r s : Fin 1 ⊕ Fin 1) :
    pullbackBivector shearFormalExpMap (fun _ ↦ darbouxPoisson 1) x r s =
      C (darbouxPoisson 1 r s) := by
  rw [pullbackBivector_def]
  simp_rw [smoothPullback_const, sum_I2]
  have hinv := fiberJacobianInv_shearFormalExpMap x
  have h00 : darbouxPoisson 1 i0 i0 = 0 := rfl
  have h11 : darbouxPoisson 1 i1 i1 = 0 := rfl
  have h01 : darbouxPoisson 1 i0 i1 = 1 := rfl
  have h10 : darbouxPoisson 1 i1 i0 = -1 := rfl
  rcases I2_eq_i0_or_i1 r with rfl | rfl <;> rcases I2_eq_i0_or_i1 s with rfl | rfl <;>
    simp only [h00, h11, h01, h10, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, map_zero, map_one,
      map_neg] <;> ring

private lemma baseDeriv_shearFormalExpMap_zero :
    baseDeriv i0 (fun x ↦ shearFormalExpMap.series x i0) 0 = 1 ∧
    baseDeriv i1 (fun x ↦ shearFormalExpMap.series x i0) 0 = X i1 ^ 3 ∧
    baseDeriv i0 (fun x ↦ shearFormalExpMap.series x i1) 0 = X i0 ^ 3 ∧
    baseDeriv i1 (fun x ↦ shearFormalExpMap.series x i1) 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext α
    rw [coeff_baseDeriv]
    have hfn : (fun x : I2 → ℝ ↦ coeff α (shearFormalExpMap.series x i0)) =
        fun x ↦ (if α = 0 then x i0 else 0) + coeff α (X i0) + x i1 * coeff α (X i1 ^ 3) := by
      ext x; simp [shearFormalExpMap_series_i0, shearU, coeff_C, coeff_C_mul, add_assoc]
    rw [hfn]
    have h1 : HasFDerivAt (fun x : I2 → ℝ ↦ if α = 0 then x i0 else 0)
        (if α = 0 then ContinuousLinearMap.proj (R := ℝ) i0 else 0) 0 := by
      split_ifs
      · exact hasFDerivAt_apply i0 0
      · exact hasFDerivAt_const _ 0
    have h2 : HasFDerivAt (fun x : I2 → ℝ ↦ x i1 * coeff α (X i1 ^ 3 : MvPowerSeries I2 ℝ))
        ((coeff α (X i1 ^ 3 : MvPowerSeries I2 ℝ)) • ContinuousLinearMap.proj (R := ℝ) i1) 0 := by
      simpa [mul_comm] using
        (hasFDerivAt_apply i1 0).const_mul (coeff α (X i1 ^ 3 : MvPowerSeries I2 ℝ))
    have htot :=
      (h1.fun_add (hasFDerivAt_const (coeff α (X i0 : MvPowerSeries I2 ℝ)) 0)).fun_add h2
    rw [htot.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      i0, i1, reduceCtorEq, ↓reduceIte, add_zero, smul_zero, coeff_one]
    split_ifs <;> simp
  · ext α
    rw [coeff_baseDeriv]
    have hfn : (fun x : I2 → ℝ ↦ coeff α (shearFormalExpMap.series x i0)) =
        fun x ↦ (if α = 0 then x i0 else 0) + coeff α (X i0) + x i1 * coeff α (X i1 ^ 3) := by
      ext x; simp [shearFormalExpMap_series_i0, shearU, coeff_C, coeff_C_mul, add_assoc]
    rw [hfn]
    have h1 : HasFDerivAt (fun x : I2 → ℝ ↦ if α = 0 then x i0 else 0)
        (if α = 0 then ContinuousLinearMap.proj (R := ℝ) i0 else 0) 0 := by
      split_ifs
      · exact hasFDerivAt_apply i0 0
      · exact hasFDerivAt_const _ 0
    have h2 : HasFDerivAt (fun x : I2 → ℝ ↦ x i1 * coeff α (X i1 ^ 3 : MvPowerSeries I2 ℝ))
        ((coeff α (X i1 ^ 3 : MvPowerSeries I2 ℝ)) • ContinuousLinearMap.proj (R := ℝ) i1) 0 := by
      simpa [mul_comm] using
        (hasFDerivAt_apply i1 0).const_mul (coeff α (X i1 ^ 3 : MvPowerSeries I2 ℝ))
    have htot :=
      (h1.fun_add (hasFDerivAt_const (coeff α (X i0 : MvPowerSeries I2 ℝ)) 0)).fun_add h2
    rw [htot.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      i0, i1, ↓reduceIte, add_zero, smul_eq_mul, mul_one]
    split_ifs <;> simp
  · ext α
    rw [coeff_baseDeriv]
    have hu2 : ∀ β, ContDiff ℝ ⊤ (fun x ↦ coeff β (shearU x * shearU x)) :=
      contDiff_coeff_mul_I2 shearU_smooth shearU_smooth
    have hu3_diff : DifferentiableAt ℝ (fun x ↦ coeff α (shearU x ^ 3)) 0 := by
      have hpow : ∀ x, shearU x ^ 3 = shearU x * shearU x * shearU x := fun x ↦ by ring
      simp_rw [hpow]
      exact (contDiff_coeff_mul_I2 hu2 shearU_smooth α).differentiable (by simp) 0
    have hfn : (fun x : I2 → ℝ ↦ coeff α (shearFormalExpMap.series x i1)) =
        fun x ↦ (if α = 0 then x i1 else 0) + coeff α (X i1) +
          x i0 * coeff α (shearU x ^ 3) := by
      ext x; simp [shearFormalExpMap_series_i1, coeff_C, coeff_C_mul]
    rw [hfn]
    have h1 : HasFDerivAt (fun x : I2 → ℝ ↦ if α = 0 then x i1 else 0)
        (if α = 0 then ContinuousLinearMap.proj (R := ℝ) i1 else 0) 0 := by
      split_ifs
      · exact hasFDerivAt_apply i1 0
      · exact hasFDerivAt_const _ 0
    have h2 : HasFDerivAt (fun x : I2 → ℝ ↦ x i0 * coeff α (shearU x ^ 3))
        ((0 : I2 → ℝ) i0 • fderiv ℝ (fun x ↦ coeff α (shearU x ^ 3)) 0 +
          coeff α (shearU 0 ^ 3) • ContinuousLinearMap.proj (R := ℝ) i0) 0 :=
      (hasFDerivAt_apply i0 0).mul hu3_diff.hasFDerivAt
    have htot :=
      (h1.fun_add (hasFDerivAt_const (coeff α (X i1 : MvPowerSeries I2 ℝ)) 0)).fun_add h2
    rw [htot.fderiv]
    have hu0 : shearU 0 = X i0 := by simp [shearU]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply, zero_smul,
      zero_add, add_zero, Pi.single_apply, i0, i1, ↓reduceIte, smul_eq_mul, mul_one, hu0]
    split_ifs <;> simp
  · ext α
    rw [coeff_baseDeriv]
    have hu2 : ∀ β, ContDiff ℝ ⊤ (fun x ↦ coeff β (shearU x * shearU x)) :=
      contDiff_coeff_mul_I2 shearU_smooth shearU_smooth
    have hu3_diff : DifferentiableAt ℝ (fun x ↦ coeff α (shearU x ^ 3)) 0 := by
      have hpow : ∀ x, shearU x ^ 3 = shearU x * shearU x * shearU x := fun x ↦ by ring
      simp_rw [hpow]
      exact (contDiff_coeff_mul_I2 hu2 shearU_smooth α).differentiable (by simp) 0
    have hfn : (fun x : I2 → ℝ ↦ coeff α (shearFormalExpMap.series x i1)) =
        fun x ↦ (if α = 0 then x i1 else 0) + coeff α (X i1) +
          x i0 * coeff α (shearU x ^ 3) := by
      ext x; simp [shearFormalExpMap_series_i1, coeff_C, coeff_C_mul]
    rw [hfn]
    have h1 : HasFDerivAt (fun x : I2 → ℝ ↦ if α = 0 then x i1 else 0)
        (if α = 0 then ContinuousLinearMap.proj (R := ℝ) i1 else 0) 0 := by
      split_ifs
      · exact hasFDerivAt_apply i1 0
      · exact hasFDerivAt_const _ 0
    have h2 : HasFDerivAt (fun x : I2 → ℝ ↦ x i0 * coeff α (shearU x ^ 3))
        ((0 : I2 → ℝ) i0 • fderiv ℝ (fun x ↦ coeff α (shearU x ^ 3)) 0 +
          coeff α (shearU 0 ^ 3) • ContinuousLinearMap.proj (R := ℝ) i0) 0 :=
      (hasFDerivAt_apply i0 0).mul hu3_diff.hasFDerivAt
    have htot :=
      (h1.fun_add (hasFDerivAt_const (coeff α (X i1 : MvPowerSeries I2 ℝ)) 0)).fun_add h2
    rw [htot.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply, zero_smul,
      zero_add, add_zero, Pi.single_apply, i0, i1, reduceCtorEq, ↓reduceIte, smul_zero, coeff_one]
    split_ifs <;> simp

private lemma grothendieckR_shearFormalExpMap_zero :
    grothendieckR shearFormalExpMap 0 i0 i0 = -1 ∧
    grothendieckR shearFormalExpMap 0 i0 i1 = -(X i0 ^ 3) ∧
    grothendieckR shearFormalExpMap 0 i1 i0 = -(X i1 ^ 3) ∧
    grothendieckR shearFormalExpMap 0 i1 i1 = -1 := by
  have hinv := fiberJacobianInv_shearFormalExpMap 0
  have hbd := baseDeriv_shearFormalExpMap_zero
  simp only [Pi.zero_apply, mul_zero, map_zero, zero_mul, add_zero, neg_zero] at hinv
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [grothendieckR_apply, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2,
      hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2]

private lemma pderiv_pderiv_X_cube (a r l : I2) :
    pderiv (R := ℝ) r (pderiv (R := ℝ) l (X a ^ 3 : MvPowerSeries I2 ℝ)) =
      if r = a ∧ l = a then C (6 : ℝ) * X a else 0 := by
  rw [pderiv_pow_three, pderiv_X]
  by_cases hla : l = a
  · subst hla
    simp only [Pi.single_eq_same, mul_one, mul_assoc, Derivation.leibniz, pderiv_C,
      smul_eq_mul, sq, pderiv_X, Pi.single_apply]
    by_cases hra : r = l
    · subst hra; simp only [↓reduceIte, mul_one, and_self, map_ofNat]; ring
    · simp [hra, Ne.symm hra]
  · simp [hla, Ne.symm hla]

/-- Explicit nonvanishing order-`ħ^1` Weyl curvature of `shearFormalExpMap` at the origin:
`F₁(0)_{0, 1} = (3 / 4) y₀ y₁ ≠ 0`. -/
theorem weylCurvTerm_one_shearFormalExpMap :
    weylCurvTerm 1 (grothendieckR shearFormalExpMap 0) (fun i j ↦ C (darbouxPoisson 1 i j))
      (Sum.inl 0) (Sum.inr 0) = (3 / 4 : ℝ) • (X (Sum.inl 0) * X (Sum.inr 0)) := by
  have hR := grothendieckR_shearFormalExpMap_zero
  rw [weylCurvTerm_one]
  simp only [sum_I2, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, map_neg, Derivation.map_one_eq_zero,
    map_zero, pderiv_pderiv_X_cube, darbouxPoisson_inl_inl, darbouxPoisson_inr_inr]
  have h01 : darbouxPoisson 1 i0 i1 = 1 := rfl
  have h10 : darbouxPoisson 1 i1 i0 = -1 := rfl
  have hne : i0 ≠ i1 := by decide
  simp only [h01, h10, hne, hne.symm, and_self, and_false, false_and, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add, neg_zero, map_one, one_mul, neg_mul, mul_neg, neg_neg,
    ← smul_eq_C_mul, smul_mul_assoc, mul_smul_comm, smul_neg, smul_zero, smul_smul]
  norm_num

private lemma darbouxPoisson_one_skew (i j : I2) : darbouxPoisson 1 j i = -darbouxPoisson 1 i j :=
  darbouxPoisson_skew 1 j i

private lemma darbouxPoisson_one_inv (i j : I2) :
    ∑ k : I2, darbouxPoisson 1 i k * (-darbouxPoisson 1 k j) = if i = j then 1 else 0 := by
  rw [sum_I2]
  have h00 : darbouxPoisson 1 i0 i0 = 0 := rfl
  have h11 : darbouxPoisson 1 i1 i1 = 0 := rfl
  have h01 : darbouxPoisson 1 i0 i1 = 1 := rfl
  have h10 : darbouxPoisson 1 i1 i0 = -1 := rfl
  rcases I2_eq_i0_or_i1 i with rfl | rfl <;> rcases I2_eq_i0_or_i1 j with rfl | rfl <;>
    simp [h00, h11, h01, h10, i0, i1]

/-- **Discrepancy note 1 disproof** (Section 3.4, Eqs. `(95)` and `(101)`):
Equations `(95)` and `(101)` print `+F^M` / `+F_1` instead of `-F^M` / `-F_1`. On the genuine
2D symplectic formal exponential map `shearFormalExpMap` preserving `π₀ = darbouxPoisson 1`:
1. There exists a smooth `1`-form `γ'` with `γ'₀ = 0` solving the printed positive-sign equations
   at orders `ħ^0` and `ħ^1` everywhere.
2. For **every** smooth `1`-form `γ'` with `γ'₀ = 0` solving the printed positive-sign order-`ħ^1`
   equation `F_1 + D_G γ'₁ = 0` at `(0, i0, i1)`, the true `fedosovCurvature` is nonzero AND
   `modifiedDeformedConn` fails to be flat on the smooth constant section `σ = C (X i0)`. -/
theorem fedosov_curvature_sign_disproof :
    (∃ γ' : (Fin 1 ⊕ Fin 1 → ℝ) → (Fin 1 ⊕ Fin 1) →
        PowerSeries (MvPowerSeries (Fin 1 ⊕ Fin 1) ℝ),
      (∀ a m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (γ' x a)))) ∧
      (∀ x a, PowerSeries.coeff 0 (γ' x a) = 0) ∧
      (∀ x a b, PowerSeries.coeff 0 (weylCurv shearFormalExpMap
          (fun _ i j ↦ C (darbouxPoisson 1 i j)) x a b +
        deformedConnOneForm shearFormalExpMap (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ' x a b +
        starWedge (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ' x a b) = 0) ∧
      (∀ x a b, PowerSeries.coeff 1 (weylCurv shearFormalExpMap
          (fun _ i j ↦ C (darbouxPoisson 1 i j)) x a b +
        deformedConnOneForm shearFormalExpMap (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ' x a b +
        starWedge (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ' x a b) = 0)) ∧
    (∀ γ' : (Fin 1 ⊕ Fin 1 → ℝ) → (Fin 1 ⊕ Fin 1) →
        PowerSeries (MvPowerSeries (Fin 1 ⊕ Fin 1) ℝ),
      (∀ a m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (γ' x a)))) →
      (∀ x a, PowerSeries.coeff 0 (γ' x a) = 0) →
      PowerSeries.coeff 1 (weylCurv shearFormalExpMap
          (fun _ i j ↦ C (darbouxPoisson 1 i j)) 0 (Sum.inl 0) (Sum.inr 0) +
        deformedConnOneForm shearFormalExpMap (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ'
          0 (Sum.inl 0) (Sum.inr 0) +
        starWedge (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ' 0 (Sum.inl 0) (Sum.inr 0)) = 0 →
      fedosovCurvature shearFormalExpMap (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ'
          0 (Sum.inl 0) (Sum.inr 0) ≠ 0 ∧
      ∃ σ : (Fin 1 ⊕ Fin 1 → ℝ) → PowerSeries (MvPowerSeries (Fin 1 ⊕ Fin 1) ℝ),
        (∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y)))) ∧
        modifiedDeformedConn shearFormalExpMap (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ'
            (fun y ↦ modifiedDeformedConn shearFormalExpMap
              (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ' σ y (Sum.inr 0)) 0 (Sum.inl 0) ≠
          modifiedDeformedConn shearFormalExpMap (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ'
            (fun y ↦ modifiedDeformedConn shearFormalExpMap
              (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ' σ y (Sum.inl 0)) 0 (Sum.inr 0)) := by
  let P₀ : I2 → I2 → MvPowerSeries I2 ℝ := fun i j ↦ C (darbouxPoisson 1 i j)
  have hω_skew : ∀ i j : I2, (-darbouxPoisson 1 j i) = -(-darbouxPoisson 1 i j) := fun i j ↦ by
    rw [darbouxPoisson_one_skew]
  have hcoeff1_pos : ∀ (θ : (I2 → ℝ) → I2 → PowerSeries (MvPowerSeries I2 ℝ)) (x : I2 → ℝ)
      (a b : I2), (∀ y c, PowerSeries.coeff 0 (θ y c) = 0) →
      PowerSeries.coeff 1 (weylCurv shearFormalExpMap (fun _ ↦ P₀) x a b +
        deformedConnOneForm shearFormalExpMap (fun _ ↦ P₀) θ x a b +
        starWedge (fun _ ↦ P₀) θ x a b) =
      weylCurvTerm 1 (grothendieckR shearFormalExpMap x) P₀ a b +
        grothendieckConnOneForm shearFormalExpMap (fun y l ↦ PowerSeries.coeff 1 (θ y l)) x a b :=
    fun θ x a b hθ0 ↦ by
      have hfc := coeff_one_fedosovCurvature shearFormalExpMap (fun _ ↦ P₀) θ x a b
      rw [fedosovCurvature_def, map_add, map_add, map_neg, coeff_weylCurv] at hfc
      rw [map_add, map_add, coeff_weylCurv]
      simp only [hθ0, symplecticStarTerm_def, bivectorContract_def, iterPDerivFin_zero_arg,
        mul_zero, Finset.sum_const_zero, smul_zero, sub_self, add_zero] at hfc
      linear_combination hfc
  constructor
  · obtain ⟨γ, hγ_sm, hγ_0, _, hγ_curv, _⟩ :=
      exists_flat_modifiedDeformedConn shearFormalExpMap darbouxPoisson_one_skew hω_skew
        darbouxPoisson_one_inv pullbackBivector_shearFormalExpMap
    refine ⟨fun x a ↦ -γ x a, ?_, ?_, ?_, ?_⟩
    · intro a m α
      simpa only [map_neg] using (hγ_sm a m α).neg
    · intro x a
      rw [map_neg, hγ_0 x a, neg_zero]
    · intro x a b
      rw [map_add, map_add, coeff_weylCurv, weylCurvTerm_even (by decide : Even 0), zero_add,
        deformedConnOneForm_def, starWedge_def, map_sub, map_sub, coeff_zero_deformedConn,
        coeff_zero_deformedConn, coeff_zero_symplecticStar, coeff_zero_symplecticStar]
      have hneg0 : ∀ y c, PowerSeries.coeff 0 (-γ y c) = 0 := fun y c ↦ by
        rw [map_neg, hγ_0 y c, neg_zero]
      simp only [hneg0, show (fun _ : I2 → ℝ ↦ (0 : MvPowerSeries I2 ℝ)) = fun _ ↦ C 0 by
          ext _ _; simp,
        grothendieckConn_C, mul_zero, sub_self, add_zero]
    · intro x a b
      rw [hcoeff1_pos (fun y l ↦ -γ y l) x a b (fun y c ↦ by rw [map_neg, hγ_0 y c, neg_zero])]
      have hfc1 := congrArg (PowerSeries.coeff 1) (hγ_curv x a b)
      rw [coeff_one_fedosovCurvature, map_zero] at hfc1
      simp only [hγ_0, symplecticStarTerm_def, bivectorContract_def, iterPDerivFin_zero_arg,
        mul_zero, Finset.sum_const_zero, smul_zero, sub_self, add_zero] at hfc1
      have hneg_dg : grothendieckConnOneForm shearFormalExpMap
          (fun y l ↦ PowerSeries.coeff 1 (-γ y l)) x a b =
          -grothendieckConnOneForm shearFormalExpMap
            (fun y l ↦ PowerSeries.coeff 1 (γ y l)) x a b := by
        have hconn_neg : ∀ (u v : I2), grothendieckConn shearFormalExpMap
            (fun y ↦ PowerSeries.coeff 1 (-γ y v)) x u =
            -grothendieckConn shearFormalExpMap (fun y ↦ PowerSeries.coeff 1 (γ y v)) x u := by
          intro u v
          have hadd := grothendieckConn_add shearFormalExpMap
            (σ := fun y ↦ PowerSeries.coeff 1 (γ y v))
            (τ := fun y ↦ PowerSeries.coeff 1 (-γ y v)) (x := x) (l := u)
            (fun α ↦ (hγ_sm v 1 α).differentiable (by simp) x)
            (fun α ↦ by
              simpa only [map_neg] using ((hγ_sm v 1 α).differentiable (by simp) x).fun_neg)
          have hzero : (fun y ↦ PowerSeries.coeff 1 (γ y v)) +
              (fun y ↦ PowerSeries.coeff 1 (-γ y v)) = fun _ ↦ C (0 : ℝ) := by
            ext y α; simp
          rw [hzero, grothendieckConn_C] at hadd
          exact eq_neg_of_add_eq_zero_right hadd.symm
        rw [grothendieckConnOneForm_def, grothendieckConnOneForm_def, hconn_neg a b, hconn_neg b a]
        abel
      rw [hneg_dg]; linear_combination -hfc1
  · intro γ' hγ'_sm hγ'_0 hpos1
    rw [hcoeff1_pos γ' 0 i0 i1 hγ'_0] at hpos1
    have hF0 : PowerSeries.coeff 0 (fedosovCurvature shearFormalExpMap (fun _ ↦ P₀) γ' 0 i0 i1) =
        0 := by
      rw [coeff_zero_fedosovCurvature]
      simp [grothendieckConnOneForm_def, hγ'_0,
        show (fun _ : I2 → ℝ ↦ (0 : MvPowerSeries I2 ℝ)) = fun _ ↦ C 0 by
          ext _ _; simp, grothendieckConn_C]
    have hF1 : PowerSeries.coeff 1 (fedosovCurvature shearFormalExpMap (fun _ ↦ P₀) γ' 0 i0 i1) =
        (-3 / 2 : ℝ) • (X i0 * X i1) := by
      rw [coeff_one_fedosovCurvature]
      simp only [hγ'_0, symplecticStarTerm_def, bivectorContract_def, iterPDerivFin_zero_arg,
        mul_zero, Finset.sum_const_zero, smul_zero, sub_self, add_zero]
      have hdg : grothendieckConnOneForm shearFormalExpMap
          (fun y l ↦ PowerSeries.coeff 1 (γ' y l)) 0 i0 i1 =
          -weylCurvTerm 1 (grothendieckR shearFormalExpMap 0) P₀ i0 i1 :=
        eq_neg_of_add_eq_zero_right hpos1
      rw [hdg, weylCurvTerm_one_shearFormalExpMap]
      rw [← sub_eq_add_neg, ← neg_add', ← add_smul]
      norm_num
    have hF_ne : fedosovCurvature shearFormalExpMap (fun _ ↦ P₀) γ' 0 i0 i1 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p ↦ coeff (Finsupp.single i0 1 + Finsupp.single i1 1)
        (PowerSeries.coeff 1 p)) h0
      rw [hF1, map_zero, map_zero, coeff_smul] at h1
      have hX : coeff (Finsupp.single i0 1 + Finsupp.single i1 1)
          (X i0 * X i1 : MvPowerSeries I2 ℝ) = 1 := by
        rw [X_def, X_def, monomial_mul_monomial, mul_one, coeff_monomial_same]
      rw [hX, mul_one] at h1
      norm_num at h1
    refine ⟨hF_ne, fun _ ↦ PowerSeries.C (X i0), fun m α ↦ contDiff_const, ?_⟩
    intro hflat
    have hcomm := modifiedDeformedConn_comm_const shearFormalExpMap darbouxPoisson_one_skew hω_skew
      darbouxPoisson_one_inv pullbackBivector_shearFormalExpMap hγ'_sm
      (σ := fun _ ↦ PowerSeries.C (X i0)) (fun m α ↦ contDiff_const) 0 i0 i1
    rw [hflat, sub_self] at hcomm
    have h2 := congrArg (fun p ↦ coeff (Finsupp.single i0 1) (PowerSeries.coeff 2 p)) hcomm.symm
    rw [map_zero, map_zero] at h2
    set F := fedosovCurvature shearFormalExpMap (fun _ ↦ P₀) γ' 0 i0 i1
    have hstar_diff : PowerSeries.coeff 2
        (symplecticStar P₀ F (PowerSeries.C (X i0)) -
          symplecticStar P₀ (PowerSeries.C (X i0)) F) =
        symplecticStarTerm 1 P₀ (PowerSeries.coeff 1 F) (X i0) -
          symplecticStarTerm 1 P₀ (X i0) (PowerSeries.coeff 1 F) := by
      have hz0 : ∀ (n : ℕ) (a : MvPowerSeries I2 ℝ),
          symplecticStarTerm n P₀ a 0 = 0 ∧ symplecticStarTerm n P₀ 0 a = 0 := fun n a ↦ by
        simp [symplecticStarTerm_def, bivectorContract_def]
      have ha2 : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
      have ha1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
      have hC1 : PowerSeries.coeff 1 (PowerSeries.C (X i0 : MvPowerSeries I2 ℝ)) = 0 :=
        PowerSeries.coeff_C_of_ne_zero (by decide)
      have hC2 : PowerSeries.coeff 2 (PowerSeries.C (X i0 : MvPowerSeries I2 ℝ)) = 0 :=
        PowerSeries.coeff_C_of_ne_zero (by decide)
      rw [map_sub, coeff_symplecticStar, coeff_symplecticStar, ha2]
      simp only [Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
        Finset.sum_insert (by decide : (1, 1) ∉ ({(2, 0)} : Finset (ℕ × ℕ))),
        Finset.sum_singleton, ha2, ha1, Finset.Nat.antidiagonal_zero,
        Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
        PowerSeries.coeff_zero_C, hC1, hC2, hF0, symplecticStarTerm_zero,
        (hz0 1 _).1, (hz0 2 _).1, (hz0 2 _).2,
        mul_zero, zero_mul, add_zero, zero_add]
      ring
    have hst1 : symplecticStarTerm 1 P₀ (PowerSeries.coeff 1 F) (X i0) -
        symplecticStarTerm 1 P₀ (X i0) (PowerSeries.coeff 1 F) = (3 / 4 : ℝ) • X i0 := by
      rw [hF1, symplecticStarTerm_def, symplecticStarTerm_def, bivectorContract_one,
        bivectorContract_one]
      have h01 : darbouxPoisson 1 i0 i1 = 1 := rfl
      have h10 : darbouxPoisson 1 i1 i0 = -1 := rfl
      have hne : i0 ≠ i1 := by decide
      have hp0 : pderiv (R := ℝ) i0 (X i0 * X i1 : MvPowerSeries I2 ℝ) = X i1 := by
        rw [Derivation.leibniz]; simp
      have hp1 : pderiv (R := ℝ) i1 (X i0 * X i1 : MvPowerSeries I2 ℝ) = X i0 := by
        rw [Derivation.leibniz]; simp
      simp only [P₀, sum_I2, darbouxPoisson_inl_inl, darbouxPoisson_inr_inr, h01, h10,
        map_zero, map_one, map_neg, zero_mul, add_zero, zero_add, one_mul, neg_mul,
        Derivation.map_smul, hp0, hp1, pderiv_X, Pi.single_apply, hne, ↓reduceIte,
        mul_zero, mul_one, smul_zero, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [smul_neg, ← neg_smul, ← sub_smul]
      norm_num
    rw [hstar_diff, hst1, coeff_smul, coeff_X] at h2
    simp only [↓reduceIte, mul_one] at h2
    norm_num at h2

/-- **Discrepancy note 2 disproof** (Section 2.2, prose after Table 2, line `1400`):
Line `1400` prose writes that `w_{\Upsilon_0}` is zero, whereas Eq. `(69)` (line `1378`), Table 2
(`w_{\Upsilon_0} = 1`), and Section 3.4 Eq. `(97)` (lines `1609–1612`) evaluate
`w_{\Upsilon_0} = 1`. -/
theorem upsilonWeight_zero_ne_zero : upsilonWeight 0 = 1 ∧ upsilonWeight 0 ≠ 0 :=
  ⟨upsilonWeight_zero, by rw [upsilonWeight_zero]; norm_num⟩

private lemma fiberJacobian_std (ι : Type*) [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    fiberJacobian (stdFormalExpMap ι) x = 1 := by
  apply Matrix.ext; intro a b
  rw [fiberJacobian_apply, stdFormalExpMap_series, map_add, pderiv_C, zero_add, pderiv_X,
    Pi.single_apply, Matrix.one_apply, eq_comm]

private lemma fiberJacobianInv_std (ι : Type*) [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    fiberJacobianInv (stdFormalExpMap ι) x = 1 := by
  calc fiberJacobianInv (stdFormalExpMap ι) x
      = fiberJacobianInv (stdFormalExpMap ι) x * fiberJacobian (stdFormalExpMap ι) x := by
        rw [fiberJacobian_std, Matrix.mul_one]
    _ = 1 := fiberJacobianInv_mul (stdFormalExpMap ι) x

private lemma grothendieckR_std (ι : Type*) [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (l j : ι) :
    grothendieckR (stdFormalExpMap ι) x l j = if j = l then -1 else 0 := by
  rw [grothendieckR_apply, fiberJacobianInv_std]
  have hbd : ∀ k : ι, baseDeriv l (fun x' ↦ (stdFormalExpMap ι).series x' k) x =
      if k = l then 1 else 0 := fun k ↦ by
    ext α
    rw [coeff_baseDeriv]
    have hfn : (fun x' : ι → ℝ ↦ coeff α ((stdFormalExpMap ι).series x' k)) =
        fun x' ↦ (if α = 0 then x' k else 0) + coeff α (X k) := by
      ext x'; simp [stdFormalExpMap_series, coeff_C]
    rw [hfn]
    have h1 : HasFDerivAt (fun x' : ι → ℝ ↦ if α = 0 then x' k else 0)
        (if α = 0 then ContinuousLinearMap.proj (R := ℝ) k else 0) x := by
      split_ifs
      · exact hasFDerivAt_apply k x
      · exact hasFDerivAt_const _ x
    have htot := h1.fun_add (hasFDerivAt_const (coeff α (X k : MvPowerSeries ι ℝ)) x)
    rw [htot.fderiv]
    simp only [add_zero]
    by_cases hα : α = 0 <;> by_cases hkl : k = l <;>
      simp [hα, hkl, coeff_one]
  simp only [Matrix.one_apply, hbd]
  by_cases hjl : j = l
  · subst hjl; simp
  · simp only [hjl, ↓reduceIte]
    have hz : (∑ k : ι, (if j = k then (1 : MvPowerSeries ι ℝ) else 0) *
        if k = l then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with h1 h2
        · exact absurd (h1.trans h2) hjl
        · simp
        · simp
        · simp
    rw [hz, neg_zero]

/-- `stdFormalExpMap (Fin 1 ⊕ Fin 1)` preserves `darbouxPoisson 1`. -/
theorem pullbackBivector_stdFormalExpMap_darboux (x : Fin 1 ⊕ Fin 1 → ℝ) (r s : Fin 1 ⊕ Fin 1) :
    pullbackBivector (stdFormalExpMap (Fin 1 ⊕ Fin 1)) (fun _ ↦ darbouxPoisson 1) x r s =
      C (darbouxPoisson 1 r s) := by
  rw [pullbackBivector_def]
  simp [fiberJacobianInv_std, Matrix.one_apply, smoothPullback_const]

/-- **Discrepancy note 3 disproof** (Section 3.4, prose after Eq. `(99)`, lines `1620–1626`):
Line `1623` writes that `D_G γ₀ = 0` for a `1`-form `γ₀` is solved by `γ₀ = Tφ* f` via `H^0_{D_G}`
instead of a `D_G`-exact `1`-form `γ₀ = D_G σ₀` via `H^1_{D_G} = 0`. On `stdFormalExpMap`
(which preserves `darbouxPoisson 1`), there exists a smooth `D_G`-closed `1`-form `γ₀` whose
components are not even component-wise pullbacks `Tφ* (f a)` of smooth functions `f a`. -/
theorem grothendieckConnOneForm_closed_not_pullback :
    ∃ γ₀ : (Fin 1 ⊕ Fin 1 → ℝ) → (Fin 1 ⊕ Fin 1) → MvPowerSeries (Fin 1 ⊕ Fin 1) ℝ,
      (∀ a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (γ₀ x a))) ∧
      (∀ x a b, grothendieckConnOneForm (stdFormalExpMap (Fin 1 ⊕ Fin 1)) γ₀ x a b = 0) ∧
      ¬ ∃ f : (Fin 1 ⊕ Fin 1) → ((Fin 1 ⊕ Fin 1 → ℝ) → ℝ),
          ∀ a, ContDiff ℝ ⊤ (f a) ∧
            ∀ x, γ₀ x a = smoothPullback (stdFormalExpMap (Fin 1 ⊕ Fin 1)) (f a) x := by
  let σ : (I2 → ℝ) → MvPowerSeries I2 ℝ := fun _ ↦ X i0 ^ 2
  have hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x)) := fun _ ↦ contDiff_const
  let γ₀ : (I2 → ℝ) → I2 → MvPowerSeries I2 ℝ :=
    fun x a ↦ grothendieckConn (stdFormalExpMap I2) σ x a
  refine ⟨γ₀, fun a α ↦ smooth_coeff_grothendieckConn (stdFormalExpMap I2) hσ a α,
    fun x a b ↦ grothendieckConnOneForm_exact (stdFormalExpMap I2) hσ x a b, ?_⟩
  rintro ⟨f, hf⟩
  have hγ₀_val : ∀ x : I2 → ℝ, γ₀ x i0 = -(C (2 : ℝ) * X i0) := fun x ↦ by
    have hbd0 : baseDeriv i0 σ x = 0 := by
      ext α; rw [coeff_baseDeriv, coeff_zero]; simp [σ]
    have hp : pderiv (R := ℝ) i0 (X i0 ^ 2 : MvPowerSeries I2 ℝ) = C (2 : ℝ) * X i0 := by
      rw [sq, Derivation.leibniz]; simp [smul_eq_mul, map_ofNat]; ring
    rw [show γ₀ x i0 = grothendieckConn (stdFormalExpMap I2) σ x i0 from rfl,
      grothendieckConn_apply, hbd0, zero_add]
    simp only [grothendieckR_std, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, σ, hp]
  have hflat : grothendieckConn (stdFormalExpMap I2) (fun x ↦ γ₀ x i0) 0 i0 = 0 := by
    have hfun : (fun x ↦ γ₀ x i0) =
        fun x ↦ smoothPullback (stdFormalExpMap I2) (f i0) x := funext (hf i0).2
    rw [hfun]
    exact grothendieckConn_smoothPullback (stdFormalExpMap I2) (hf i0).1 0 i0
  have hcalc : grothendieckConn (stdFormalExpMap I2) (fun x ↦ γ₀ x i0) 0 i0 = C (2 : ℝ) := by
    have hfun : (fun x : I2 → ℝ ↦ γ₀ x i0) = fun _ ↦ -(C (2 : ℝ) * X i0) := funext hγ₀_val
    have hbd0 : baseDeriv i0 (fun _ : I2 → ℝ ↦ -(C (2 : ℝ) * X i0)) 0 = 0 := by
      ext α; rw [coeff_baseDeriv, coeff_zero]; simp
    rw [hfun, grothendieckConn_apply, hbd0, zero_add]
    simp only [grothendieckR_std, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_neg, Derivation.leibniz, pderiv_C,
      pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one, mul_zero, add_zero, neg_neg]
  rw [hcalc] at hflat
  have h20 := congrArg constantCoeff hflat
  simp at h20

/-- **Discrepancy note 4 disproof** (Appendix A.3, Eq. `(125)`, line `1757`):
Line `1757` prints the intermediate equality
`((-1)^{n+1}/(n+1)) ∑_{k=0}^n C(n+1, k) (-3/2)^{n-k+1} = (-1)^n / (n+1)`, omitting the term
`1 / (2^{n+1} (n+1))` that reappears on line `1758`. The true value equals
`1 / (2^{n+1} (n+1)) + (-1)^n / (n+1)` and is strictly unequal to `(-1)^n / (n+1)` for every
`n : ℕ`. -/
theorem appendixA3_intermediate_eq_false (n : ℕ) :
    (((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℝ) * (-3 / 2 : ℝ) ^ (n - k + 1) =
      1 / ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ)) + (-1 : ℝ) ^ n / (n + 1 : ℝ)) ∧
    (((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℝ) * (-3 / 2 : ℝ) ^ (n - k + 1) ≠
      (-1 : ℝ) ^ n / (n + 1 : ℝ)) := by
  have hbin : ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℝ) * (-3 / 2 : ℝ) ^ (n - k + 1) =
      (-1 / 2 : ℝ) ^ (n + 1) - 1 := by
    have hpow := add_pow (1 : ℝ) (-3 / 2 : ℝ) (n + 1)
    rw [Finset.sum_range_succ] at hpow
    simp only [one_pow, one_mul, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
      mul_one] at hpow
    have hcongr : ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose k : ℝ) * (-3 / 2 : ℝ) ^ (n - k + 1) =
        ∑ k ∈ Finset.range (n + 1),
          (-3 / 2 : ℝ) ^ (n + 1 - k) * ((n + 1).choose k : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n - k + 1 = n + 1 - k by omega, mul_comm]
    rw [hcongr]
    have hsum1 : (1 + (-3 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
    rw [hsum1] at hpow
    linarith
  have hval : ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) *
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℝ) * (-3 / 2 : ℝ) ^ (n - k + 1) =
      1 / ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ)) + (-1 : ℝ) ^ n / (n + 1 : ℝ) := by
    rw [hbin]
    have hprod : (-1 : ℝ) ^ (n + 1) * (-1 / 2 : ℝ) ^ (n + 1) = 1 / (2 : ℝ) ^ (n + 1) := by
      rw [← mul_pow]
      have h1 : (-1 : ℝ) * (-1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h1, one_div, inv_pow, one_div]
    have hsign : -((-1 : ℝ) ^ (n + 1)) = (-1 : ℝ) ^ n := by rw [pow_succ]; ring
    have hne : ((n + 1 : ℝ)) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    calc ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * ((-1 / 2 : ℝ) ^ (n + 1) - 1)
        = ((-1 : ℝ) ^ (n + 1) * (-1 / 2 : ℝ) ^ (n + 1)) / (n + 1 : ℝ) +
            (-((-1 : ℝ) ^ (n + 1))) / (n + 1 : ℝ) := by ring
      _ = (1 / (2 : ℝ) ^ (n + 1)) / (n + 1 : ℝ) + (-1 : ℝ) ^ n / (n + 1 : ℝ) := by
          rw [hprod, hsign]
      _ = 1 / ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ)) + (-1 : ℝ) ^ n / (n + 1 : ℝ) := by
          field_simp [hne, h2]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpos : (0 : ℝ) < 1 / ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ)) := by positivity
  linarith

end SourceDiscrepancyNotes

end Papers.arxiv_1912_08742
