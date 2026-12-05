module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven S Poon, "Partition function of the cyclic group", arXiv:1906.00366,
https://arxiv.org/abs/1906.00366. Original paper copyright (c) 2019 The author. Released under
the CC BY license (International 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Papers.arxiv_1906_00366.GeneratingPoly
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Ramanujan-Sum Formula for $Q_{m,t}(n)$ via Discrete Fourier Transform

This module formalizes Sections 2.2, 2.4, 2.5, 2.6, and Theorem 1 of `stevenspoon2019partition.tex`
(`arXiv:1906.00366`), establishing the Ramanujan-sum closed form for the cyclic group distinct-part
partition function $Q_{m,t}(n)$.

## Main declarations

- **Fourier pair $J_{m,t,s}(u)$ and $F_m(1, \lambda_m^u, \lambda_s^v)$**:
  `Papers.arxiv_1906_00366.jTransform`,
  `Papers.arxiv_1906_00366.fPoly_one_rootOfUnity_rootOfUnity_eq_sum_jTransform`,
  `Papers.arxiv_1906_00366.jTransform_eq_dft_fPoly`,
  `Papers.arxiv_1906_00366.skipPartixStarCount_eq_dft_jTransform`.
- **Arithmetic kernel $\Upsilon_{s,t}(\alpha, \beta)$ and evaluation of $J_{m,t,s}(u)$**:
  `Papers.arxiv_1906_00366.upsilonSum`,
  `Papers.arxiv_1906_00366.jTransform_natCast_eq_upsilonSum`,
  `Papers.arxiv_1906_00366.jTransform_eq_upsilonSum`.
- **Modular skip-count Ramanujan formulas**:
  `Papers.arxiv_1906_00366.skipPartixStarCount_eq_ramanujanSum`,
  `Papers.arxiv_1906_00366.skipPartixStarCount_eq_ramanujanSum_complex`,
  `Papers.arxiv_1906_00366.skipPartixCount_eq_ramanujanSum`.
- **Theorem 1 ($Q_{m,t}(n)$ Ramanujan-sum formula) and divisibility matrix $M_m$**:
  `Papers.arxiv_1906_00366.intRamanujanSum_zmod_val_eq_of_dvd`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_ramanujanSum_field`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_ramanujanSum`,
  `Papers.arxiv_1906_00366.cycPartixCount_int_eq_ramanujanSum`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_ramanujanSum_complex`,
  `Papers.arxiv_1906_00366.divisibilityMatrix`,
  `Papers.arxiv_1906_00366.divisibilityMatrix_det`,
  `Papers.arxiv_1906_00366.divisibilityMatrix_mulVec_add`,
  `Papers.arxiv_1906_00366.divisibilityMatrix_two_mulVec_ne`,
  `Papers.arxiv_1906_00366.skipPartixCount_zero_eq_ramanujanSum_lcm`.

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- :
  `Papers.arxiv_1906_00366.fPoly_one_rootOfUnity_rootOfUnity_eq_sum_jTransform`,
  `Papers.arxiv_1906_00366.jTransform_eq_dft_fPoly`, and
  `Papers.arxiv_1906_00366.skipPartixStarCount_eq_dft_jTransform`.
- : `Papers.arxiv_1906_00366.upsilonSum` and
  `Papers.arxiv_1906_00366.jTransform_natCast_eq_upsilonSum`.
- :
  `Papers.arxiv_1906_00366.skipPartixStarCount_eq_ramanujanSum`.
- :
  `Papers.arxiv_1906_00366.skipPartixCount_eq_ramanujanSum`.
-  and :
  `Papers.arxiv_1906_00366.cycPartixCount_eq_ramanujanSum`,
  `Papers.arxiv_1906_00366.cycPartixCount_int_eq_ramanujanSum`,
  `Papers.arxiv_1906_00366.divisibilityMatrix`,
  `Papers.arxiv_1906_00366.divisibilityMatrix_det`,
  `Papers.arxiv_1906_00366.divisibilityMatrix_mulVec_add`, and
  `Papers.arxiv_1906_00366.skipPartixCount_zero_eq_ramanujanSum_lcm`.

## Formalization Notes

- Section 2.6: for $\mathbf{q} = (Q_{m,0}(n), \dots, Q_{m,m-1}(n))$
  ($0 \le v \le m - 1$) and $\mathbf{q'} = (\ddot{Q}_{m,0,1}(n), \dots, \ddot{Q}_{m,0,m}(n))$
  ($1 \le s \le m$), the divisibility matrix $(M_m)_{s,v} = [s \mid v]$ indeed has
  $\det(M_m) = (-1)^{m-1}$ (`divisibilityMatrix_det`), while the relation $\mathbf{M_m q} =
  \mathbf{q'}$ omits the $u = m$ boundary term $[s \mid m]\, Q_{m,m}(n)$ in $\ddot{Q}_{m,0,s}(n)$
  (`divisibilityMatrix_mulVec_add`, `divisibilityMatrix_two_mulVec_ne`).
- Section 2.5 ( proof): the displayed intermediate line
  $(1/m)\sum_{d\mid m}\Upsilon_{s,t}(m/d, m)\sum_{j\in(\mathbb{Z}/d\mathbb{Z})^\times}
  \lambda_{m/d}^{-jn}$ misstates the second parameter of $\Upsilon_{s,t}$ and the modulus of $j$
  (`skipPartixStarCount_proof_display_ne`).
-/

public section

namespace Papers.arxiv_1906_00366

/-! ### Private Fourier, additive-character, and integer-division helpers -/

private lemma stdAddChar_pow_nat {m : ℕ} [NeZero m] (a : ZMod m) (k : ℕ) :
    ZMod.stdAddChar a ^ k = ZMod.stdAddChar ((k : ZMod m) * a) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

private lemma rootOfUnity_pow_eq_stdAddChar {m : ℕ} [NeZero m] (u : ℕ) :
    rootOfUnity m ^ u = ZMod.stdAddChar (u : ZMod m) := by
  rw [rootOfUnity_def, stdAddChar_pow_nat, mul_one]

private lemma sum_stdAddChar_mul_eq_ite {s : ℕ} [NeZero s] (a : ZMod s) :
    ∑ v : ZMod s, ZMod.stdAddChar (v * a) = if a = 0 then (s : ℂ) else 0 := by
  let δ : ZMod s → ℂ := fun x ↦ if x = 0 then 1 else 0
  have hdft : ZMod.dft δ = fun _ ↦ (1 : ℂ) := by
    ext k
    rw [ZMod.dft_apply]
    simp [δ]
  have hinv := congrArg (fun f ↦ f a) (ZMod.dft.symm_apply_eq.mpr hdft.symm)
  rw [ZMod.invDFT_apply] at hinv
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  calc ∑ v : ZMod s, ZMod.stdAddChar (v * a)
      = (s : ℂ) * ((s : ℂ)⁻¹ * ∑ v : ZMod s, ZMod.stdAddChar (v * a)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
    _ = (s : ℂ) * δ a := by
        congr 1
        simpa [smul_eq_mul] using hinv
    _ = if a = 0 then (s : ℂ) else 0 := by
        simp [δ]

private lemma sum_zmod_eq_sum_range {E : Type*} [AddCommMonoid E] (m : ℕ) [NeZero m]
    (f : ZMod m → E) :
    ∑ x : ZMod m, f x = ∑ j ∈ Finset.range m, f (j : ZMod m) := by
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun _ _ _ _ h ↦ ZMod.val_injective m h)
    (fun j hj ↦ ⟨(j : ZMod m), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
    (fun x _ ↦ by rw [ZMod.natCast_zmod_val])

private lemma neg_one_pow_nat_eq_zpow (n : ℕ) : (-1 : ℂ) ^ n = ((-1 : ℚ) ^ n : ℂ) := by
  push_cast
  rfl

/-! ### Section 2.2: The DFT pair $J_{m,t,s}(u)$ and $F_m(1, \lambda_m^u, \lambda_s^v)$ -/

/-- Discrete Fourier transform quantity $J_{m,t,s}(u) = \sum_{n \in \mathbb{Z}/m\mathbb{Z}}
\ddot{Q}^*_{m,t,s}(n)\, \lambda_m^{un}$ for $m > 0$ (and `0` when $m = 0$). -/
@[expose] noncomputable def jTransform (m : ℕ) (t : ℤ) (s : ℕ) (u : ℤ) : ℂ :=
  if h : m = 0 then 0
  else
    have : NeZero m := ⟨h⟩
    ∑ n : ZMod m, (skipPartixStarCount m t s n : ℂ) * ZMod.stdAddChar ((u : ZMod m) * n)

/-- Definitional unfolding of `jTransform`. -/
theorem jTransform_def (m : ℕ) (t : ℤ) (s : ℕ) (u : ℤ) :
    jTransform m t s u =
      if h : m = 0 then 0
      else
        have : NeZero m := ⟨h⟩
        ∑ n : ZMod m, (skipPartixStarCount m t s n : ℂ) * ZMod.stdAddChar ((u : ZMod m) * n) :=
  rfl

@[simp]
theorem jTransform_zero_left (t : ℤ) (s : ℕ) (u : ℤ) : jTransform 0 t s u = 0 := rfl

/-- Sum expression for `jTransform` when $m > 0$ (`[NeZero m]`). -/
theorem jTransform_of_pos (m : ℕ) [NeZero m] (t : ℤ) (s : ℕ) (u : ℤ) :
    jTransform m t s u =
      ∑ n : ZMod m, (skipPartixStarCount m t s n : ℂ) * ZMod.stdAddChar ((u : ZMod m) * n) := by
  rw [jTransform_def, dite_eq_right (NeZero.ne m)]

/-- Inverse-DFT formulation of `jTransform`: $J_{m,t,s}(u) = m \cdot \mathcal{F}^{-1}
(\ddot{Q}^*_{m,t,s})(u)$. -/
theorem jTransform_eq_invDFT (m : ℕ) [NeZero m] (t : ℤ) (s : ℕ) (u : ℤ) :
    jTransform m t s u =
      (m : ℂ) * ZMod.dft.symm (fun n : ZMod m ↦ (skipPartixStarCount m t s n : ℂ))
        (u : ZMod m) := by
  rw [jTransform_of_pos, ZMod.invDFT_apply]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_comm n (u : ZMod m), mul_comm]

/-- Dependence of `jTransform m t s u` only on `u` modulo `m`. -/
theorem jTransform_of_modEq_u (m : ℕ) [NeZero m] (t : ℤ) (s : ℕ) {u₁ u₂ : ℤ}
    (hu : (u₁ : ZMod m) = (u₂ : ZMod m)) :
    jTransform m t s u₁ = jTransform m t s u₂ := by
  simp only [jTransform_of_pos, hu]

/-- Dependence of `jTransform m t s u` only on `t` modulo `s`. -/
theorem jTransform_of_modEq_t (m : ℕ) {t₁ t₂ : ℤ} {s : ℕ} (ht : t₁ ≡ t₂ [ZMOD s]) (u : ℤ) :
    jTransform m t₁ s u = jTransform m t₂ s u := by
  by_cases hm : m = 0
  · subst hm; simp
  · have : NeZero m := ⟨hm⟩
    simp only [jTransform_of_pos, skipPartixStarCount_of_modEq m ht]

private lemma sum_Icc_intPartixCount_mul_stdAddChar {m : ℕ} [NeZero m] (t : ℕ) (u : ℤ) :
    ∑ n ∈ Finset.Icc 0 ((m - 1) * m / 2),
        (intPartixCount ((m : ℤ) - 1) t n : ℂ) * ZMod.stdAddChar ((u : ZMod m) * (n : ZMod m)) =
      ∑ r : ZMod m,
        (modPartixStarCount m t r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm1 : (m - 1) * m / 2 < m * m := by
    have hlt : m - 1 < m := Nat.sub_lt hm_pos zero_lt_one
    have hmul : (m - 1) * m < 2 * (m * m) := by nlinarith
    omega
  have hsub : Finset.Icc 0 ((m - 1) * m / 2) ⊆ Finset.range (m * m) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    omega
  have hzero : ∀ n ∈ Finset.range (m * m), n ∉ Finset.Icc 0 ((m - 1) * m / 2) →
      (intPartixCount ((m : ℤ) - 1) t n : ℂ) * ZMod.stdAddChar ((u : ZMod m) * (n : ZMod m)) =
        0 := by
    intro n _ hn
    rw [Finset.mem_Icc] at hn
    have hgt : ((m : ℤ) - 1) * (((m : ℤ) - 1) + 1) / 2 < (n : ℤ) := by
      have hcast : (((m - 1) * m / 2 : ℕ) : ℤ) =
          ((m : ℤ) - 1) * (((m : ℤ) - 1) + 1) / 2 := by
        have hm1_nat : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm_pos
        have hm1_int : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [← hm1_int]
        conv_lhs => rw [← hm1_nat]
        push_cast
        rfl
      omega
    rw [intPartixCount_eq_zero_of_n_gt (by omega) hgt, Nat.cast_zero, zero_mul]
  rw [Finset.sum_subset hsub hzero]
  have hbij :
      ∑ n ∈ Finset.range (m * m),
          (intPartixCount ((m : ℤ) - 1) t n : ℂ) * ZMod.stdAddChar ((u : ZMod m) * (n : ZMod m)) =
        ∑ p ∈ (Finset.univ : Finset (ZMod m)) ×ˢ Finset.range m,
          (intPartixCount ((m : ℤ) - 1) t ((m : ℤ) * (p.2 : ℤ) + p.1.val) : ℂ) *
            ZMod.stdAddChar ((u : ZMod m) * p.1) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ m * p.2 + p.1.val)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨_, hj⟩
        rw [Finset.mem_range] at hj ⊢
        have hlt : p.1.val < m := p.1.val_lt
        nlinarith)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hq : p₁.2 = p₂.2 := by
          have h1 := congrArg (· / m) heq
          rw [Nat.mul_add_div hm_pos, Nat.mul_add_div hm_pos,
            Nat.div_eq_of_lt p₁.1.val_lt, Nat.div_eq_of_lt p₂.1.val_lt] at h1
          omega
        have hr : p₁.1 = p₂.1 := by
          have h2 := congrArg (· % m) heq
          rw [Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt p₁.1.val_lt, Nat.mod_eq_of_lt p₂.1.val_lt] at h2
          exact ZMod.val_injective m h2
        exact Prod.ext hr hq)
      (fun n hn ↦ by
        rw [Finset.mem_range] at hn
        refine ⟨((n : ZMod m), n / m), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith))⟩, ?_⟩
        dsimp only
        rw [ZMod.val_natCast, Nat.div_add_mod])
      (fun p _ ↦ by
        have harg : ((m * p.2 + p.1.val : ℕ) : ℤ) = (m : ℤ) * (p.2 : ℤ) + p.1.val := by
          push_cast; ring
        have hzmod : ((m * p.2 + p.1.val : ℕ) : ZMod m) = p.1 := by
          simp
        rw [harg, hzmod])
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul, modPartixStarCount_def, ite_eq_right (NeZero.ne m), Nat.cast_sum]

/-- Forward Fourier expansion for positive $m, s$ (`[NeZero m]`, `[NeZero s]`) and integers
$u, v$:
$$F_m(1, \lambda_m^u, \lambda_s^v) = \sum_{t = 0}^{s - 1} J_{m,t,s}(u)\, \lambda_s^{vt}.$$ -/
theorem fPoly_one_rootOfUnity_rootOfUnity_eq_sum_jTransform {m s : ℕ} [NeZero m] [NeZero s]
    (u v : ℤ) :
    fPoly m 1 (ZMod.stdAddChar (u : ZMod m)) (ZMod.stdAddChar (v : ZMod s)) =
      ∑ t ∈ Finset.range s, jTransform m t s u * ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s)) := by
  have hm_pos : 0 < m := NeZero.pos m
  rw [fPoly_one_eq_sum hm_pos]
  have hswap :
      (∑ n ∈ Finset.Icc 0 ((m - 1) * m / 2),
        ∑ t ∈ Finset.Icc 0 (m - 1),
          (intPartixCount ((m : ℤ) - 1) t n : ℂ) *
            ZMod.stdAddChar (u : ZMod m) ^ n * ZMod.stdAddChar (v : ZMod s) ^ t) =
      ∑ t ∈ Finset.Icc 0 (m - 1),
        (∑ r : ZMod m, (modPartixStarCount m t r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
          ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hz : ZMod.stdAddChar (v : ZMod s) ^ t =
        ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s)) := by
      rw [stdAddChar_pow_nat, mul_comm]
    rw [hz, ← Finset.sum_mul, ← sum_Icc_intPartixCount_mul_stdAddChar t u]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [stdAddChar_pow_nat, mul_comm (n : ZMod m) (u : ZMod m)]
  rw [hswap]
  have hIcc_ext :
      (∑ t ∈ Finset.Icc 0 (m - 1),
        (∑ r : ZMod m, (modPartixStarCount m t r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
          ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s))) =
      ∑ t ∈ Finset.Icc (0 : ℤ) m,
        (∑ r : ZMod m, (modPartixStarCount m t r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
          ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s)) := by
    have hbij :
        (∑ t ∈ Finset.Icc 0 (m - 1),
          (∑ r : ZMod m, (modPartixStarCount m t r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
            ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s))) =
        ∑ t ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - 1),
          (∑ r : ZMod m, (modPartixStarCount m t r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
            ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s)) :=
      Finset.sum_bij (fun t _ ↦ (t : ℤ))
        (fun t ht ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg t,
          by have := (Finset.mem_Icc.mp ht).2; omega⟩)
        (fun _ _ _ _ h ↦ Int.ofNat.inj h)
        (fun t ht ↦ ⟨t.toNat, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          by have := Finset.mem_Icc.mp ht; omega⟩, by have := Finset.mem_Icc.mp ht; omega⟩)
        (fun _ _ ↦ by simp)
    rw [hbij]
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun t ht hnot ↦ ?_
    rw [Finset.mem_Icc] at ht hnot
    have htm : t = m := by omega
    subst htm
    simp [modPartixStarCount_eq_zero_of_le le_rfl]
  rw [hIcc_ext]
  have hfiber := Finset.sum_fiberwise (Finset.Icc (0 : ℤ) m) (fun t : ℤ ↦ (t : ZMod s))
    (fun t ↦ (∑ r : ZMod m, (modPartixStarCount m t r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
      ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s)))
  rw [← hfiber, sum_zmod_eq_sum_range s]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_lt : t < s := Finset.mem_range.mp ht
  have hterm :
      (∑ x ∈ (Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod s) = (t : ZMod s)),
        (∑ r : ZMod m, (modPartixStarCount m x r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
          ZMod.stdAddChar ((v : ZMod s) * (x : ZMod s))) =
      jTransform m t s u * ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s)) := by
    have hcongr :
        (Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod s) = (t : ZMod s)) =
          (Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ x ≡ (t : ℤ) [ZMOD s]) := by
      ext x
      simp only [Finset.mem_filter]
      rw [← ZMod.intCast_eq_intCast_iff x (t : ℤ) s, Int.cast_natCast]
    have hinner :
        (∑ x ∈ (Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod s) = (t : ZMod s)),
          (∑ r : ZMod m, (modPartixStarCount m x r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
            ZMod.stdAddChar ((v : ZMod s) * (x : ZMod s))) =
        (∑ x ∈ (Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ x ≡ (t : ℤ) [ZMOD s]),
          ∑ r : ZMod m, (modPartixStarCount m x r : ℂ) * ZMod.stdAddChar ((u : ZMod m) * r)) *
          ZMod.stdAddChar ((v : ZMod s) * (t : ZMod s)) := by
      rw [hcongr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxmod : (x : ZMod s) = (t : ZMod s) := by
        simpa using (ZMod.intCast_eq_intCast_iff x (t : ℤ) s).mpr (Finset.mem_filter.mp hx).2
      rw [hxmod]
    rw [hinner, Finset.sum_comm]
    congr 1
    rw [jTransform_of_pos]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_mul, skipPartixStarCount_def, Nat.cast_sum]
  exact hterm

/-- Inverse-DFT expression for $F_m(1, \lambda_m^u, \lambda_s^v)$:
$F_m(1, \lambda_m^u, \lambda_s^v) = s \cdot \mathcal{F}^{-1}(t \mapsto J_{m,t,s}(u))(v)$. -/
theorem fPoly_one_rootOfUnity_eq_invDFT_jTransform {m s : ℕ} [NeZero m] [NeZero s] (u v : ℤ) :
    fPoly m 1 (ZMod.stdAddChar (u : ZMod m)) (ZMod.stdAddChar (v : ZMod s)) =
      (s : ℂ) * ZMod.dft.symm (fun t : ZMod s ↦ jTransform m t.val s u) (v : ZMod s) := by
  rw [fPoly_one_rootOfUnity_rootOfUnity_eq_sum_jTransform, ZMod.invDFT_apply,
    sum_zmod_eq_sum_range s]
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_lt : t < s := Finset.mem_range.mp ht
  rw [ZMod.val_natCast_of_lt ht_lt, mul_comm (t : ZMod s) (v : ZMod s),
    mul_comm (ZMod.stdAddChar _) _]

/-- Discrete Fourier transform formula for $J_{m,t,s}(u)$:
$J_{m,t,s}(u) = \mathcal{F}(v \mapsto s^{-1} F_m(1, \lambda_m^u, \lambda_s^v))(t)$. -/
theorem jTransform_eq_dft_fPoly {m s : ℕ} [NeZero m] [NeZero s] (t : ℤ) (u : ℤ) :
    jTransform m t s u =
      ZMod.dft (fun v : ZMod s ↦
        (s : ℂ)⁻¹ * fPoly m 1 (ZMod.stdAddChar (u : ZMod m)) (ZMod.stdAddChar v))
        (t : ZMod s) := by
  let g : ZMod s → ℂ := fun k ↦ jTransform m k.val s u
  have hg_inv :
      (fun v : ZMod s ↦ (s : ℂ)⁻¹ * fPoly m 1 (ZMod.stdAddChar (u : ZMod m)) (ZMod.stdAddChar v)) =
        ZMod.dft.symm g := by
    ext v
    obtain ⟨v0, rfl⟩ : ∃ v0 : ℤ, v = (v0 : ZMod s) := ⟨(v.val : ℤ), by simp⟩
    rw [fPoly_one_rootOfUnity_eq_invDFT_jTransform u v0]
    have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  rw [hg_inv, ZMod.dft.apply_symm_apply]
  have hmod : ((t : ZMod s).val : ℤ) ≡ t [ZMOD s] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  exact jTransform_of_modEq_t m hmod.symm u

/-- Expanded sum form of `jTransform_eq_dft_fPoly`. -/
theorem jTransform_eq_sum_fPoly {m s : ℕ} [NeZero m] [NeZero s] (t : ℤ) (u : ℤ) :
    jTransform m t s u =
      (s : ℂ)⁻¹ * ∑ v ∈ Finset.range s,
        fPoly m 1 (ZMod.stdAddChar (u : ZMod m)) (ZMod.stdAddChar (v : ZMod s)) *
          ZMod.stdAddChar (-((v : ZMod s) * (t : ZMod s))) := by
  rw [jTransform_eq_dft_fPoly, ZMod.dft_apply, sum_zmod_eq_sum_range s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- Fourier inversion expressing $\ddot{Q}^*_{m,t,s}(n)$ in terms of $J_{m,t,s}(u)$:
$\ddot{Q}^*_{m,t,s}(n) = \mathcal{F}(u \mapsto m^{-1} J_{m,t,s}(u))(n)$. -/
theorem skipPartixStarCount_eq_dft_jTransform (m : ℕ) [NeZero m] (t : ℤ) (s : ℕ) (n : ZMod m) :
    (skipPartixStarCount m t s n : ℂ) =
      ZMod.dft (fun u : ZMod m ↦ (m : ℂ)⁻¹ * jTransform m t s u.val) n := by
  let q : ZMod m → ℂ := fun k ↦ (skipPartixStarCount m t s k : ℂ)
  have hq_inv : (fun u : ZMod m ↦ (m : ℂ)⁻¹ * jTransform m t s u.val) = ZMod.dft.symm q := by
    ext u
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [jTransform_eq_invDFT m t s u.val, Int.cast_natCast, ZMod.natCast_zmod_val,
      ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
  rw [hq_inv, ZMod.dft.apply_symm_apply]

/-- Expanded sum form of `skipPartixStarCount_eq_dft_jTransform`. -/
theorem skipPartixStarCount_eq_sum_jTransform (m : ℕ) [NeZero m] (t : ℤ) (s : ℕ) (n : ZMod m) :
    (skipPartixStarCount m t s n : ℂ) =
      (m : ℂ)⁻¹ * ∑ u ∈ Finset.range m,
        jTransform m t s u * ZMod.stdAddChar (-((u : ZMod m) * n)) := by
  rw [skipPartixStarCount_eq_dft_jTransform, ZMod.dft_apply, sum_zmod_eq_sum_range m,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)]
  simp only [smul_eq_mul]
  ring

/-! ### Section 2.4: The arithmetic kernel $\Upsilon_{s,t}(\alpha, \beta)$ and $J_{m,t,s}(u)$ -/

/-- Arithmetic sum
$\Upsilon_{s,t}(\alpha, \beta) = \sum_{0 \le j < \alpha\beta,\, j \equiv t \bmod s}
(-1)^{\lfloor j / \alpha \rfloor + j} \binom{\beta - 1}{\lfloor j / \alpha \rfloor}$. -/
@[expose] def upsilonSum (s : ℕ) (t : ℤ) (α β : ℕ) : ℤ :=
  ∑ j ∈ (Finset.range (α * β)).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
    (-1 : ℤ) ^ (j / α + j) * ((β - 1).choose (j / α) : ℤ)

/-- Definitional unfolding of `upsilonSum`. -/
theorem upsilonSum_def (s : ℕ) (t : ℤ) (α β : ℕ) :
    upsilonSum s t α β =
      ∑ j ∈ (Finset.range (α * β)).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
        (-1 : ℤ) ^ (j / α + j) * ((β - 1).choose (j / α) : ℤ) :=
  rfl

/-- Dependence of `upsilonSum s t α β` only on `t` modulo `s`. -/
theorem upsilonSum_of_modEq {s : ℕ} {t₁ t₂ : ℤ} (ht : t₁ ≡ t₂ [ZMOD s]) (α β : ℕ) :
    upsilonSum s t₁ α β = upsilonSum s t₂ α β := by
  simp only [upsilonSum_def]
  have hfilt :
      (Finset.range (α * β)).filter (fun j : ℕ ↦ (j : ℤ) ≡ t₁ [ZMOD s]) =
        (Finset.range (α * β)).filter (fun j : ℕ ↦ (j : ℤ) ≡ t₂ [ZMOD s]) := by
    ext j
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.trans ht, fun h ↦ h.trans ht.symm⟩
  rw [hfilt]

/-- Closed form for $J_{m,t,s}(u)$ at $m, s > 0$ (`[NeZero m]`, `[NeZero s]`), $t \in \mathbb{Z}$,
and $u \in \mathbb{N}$:
$$J_{m,t,s}(u) = \Upsilon_{s,t}\!\left(\frac{m}{\gcd(m, u)}, \gcd(m, u)\right).$$ -/
theorem jTransform_natCast_eq_upsilonSum {m s : ℕ} [NeZero m] [NeZero s] (t : ℤ) (u : ℕ) :
    jTransform m t s u = (upsilonSum s t (m / Nat.gcd m u) (Nat.gcd m u) : ℂ) := by
  rw [jTransform_eq_sum_fPoly]
  have hm_eq : m / Nat.gcd m u * Nat.gcd m u = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m u)
  have hroot : ZMod.stdAddChar ((u : ℤ) : ZMod m) = rootOfUnity m ^ u := by
    rw [Int.cast_natCast, rootOfUnity_pow_eq_stdAddChar]
  have hsum :
      ∑ v ∈ Finset.range s,
        fPoly m 1 (ZMod.stdAddChar ((u : ℤ) : ZMod m)) (ZMod.stdAddChar (v : ZMod s)) *
          ZMod.stdAddChar (-((v : ZMod s) * (t : ZMod s))) =
      ∑ j ∈ Finset.range m,
        ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℂ) *
          (-1 : ℂ) ^ (j / (m / Nat.gcd m u) + j) *
          ∑ v : ZMod s, ZMod.stdAddChar (v * ((j : ZMod s) - (t : ZMod s))) := by
    have hpoly : ∀ v ∈ Finset.range s,
        fPoly m 1 (ZMod.stdAddChar ((u : ℤ) : ZMod m)) (ZMod.stdAddChar (v : ZMod s)) *
          ZMod.stdAddChar (-((v : ZMod s) * (t : ZMod s))) =
        ∑ j ∈ Finset.range m,
          ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℂ) *
            (-1 : ℂ) ^ (j / (m / Nat.gcd m u) + j) *
            ZMod.stdAddChar ((v : ZMod s) * ((j : ZMod s) - (t : ZMod s))) := by
      intro v _
      rw [hroot, fPoly_one_rootOfUnity_eq_sum u (ZMod.stdAddChar (v : ZMod s)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stdAddChar_pow_nat, mul_comm (j : ZMod s) (v : ZMod s), mul_assoc,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring
    rw [Finset.sum_congr rfl hpoly, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, ← sum_zmod_eq_sum_range s
      (fun v ↦ ZMod.stdAddChar (v * ((j : ZMod s) - (t : ZMod s))))]
  rw [hsum]
  have hcoeff : ∀ j ∈ Finset.range m,
      ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℂ) *
        (-1 : ℂ) ^ (j / (m / Nat.gcd m u) + j) *
        (∑ v : ZMod s, ZMod.stdAddChar (v * ((j : ZMod s) - (t : ZMod s)))) =
      if (j : ℤ) ≡ t [ZMOD s] then
        (s : ℂ) * (((-1 : ℤ) ^ (j / (m / Nat.gcd m u) + j) *
          ((Nat.gcd m u - 1).choose (j / (m / Nat.gcd m u)) : ℤ) : ℤ) : ℂ)
      else 0 := by
    intro j _
    rw [sum_stdAddChar_mul_eq_ite]
    have heq_iff : (j : ZMod s) - (t : ZMod s) = 0 ↔ (j : ℤ) ≡ t [ZMOD s] := by
      rw [sub_eq_zero, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
    by_cases hmod : (j : ℤ) ≡ t [ZMOD s]
    · have hz : (j : ZMod s) - (t : ZMod s) = 0 := heq_iff.mpr hmod
      simp only [hz, ↓reduceIte, hmod]
      push_cast
      ring
    · have hnz : (j : ZMod s) - (t : ZMod s) ≠ 0 := mt heq_iff.mp hmod
      simp only [hnz, ↓reduceIte, hmod, mul_zero]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter, ← Finset.mul_sum]
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul, upsilonSum_def, hm_eq, Int.cast_sum]

/-- Integer-argument evaluation of $J_{m,t,s}(u)$ for $u \in \mathbb{Z}$ via its residue in
`ZMod m`. -/
theorem jTransform_eq_upsilonSum {m s : ℕ} [NeZero m] [NeZero s] (t u : ℤ) :
    jTransform m t s u =
      (upsilonSum s t (m / Nat.gcd m (u : ZMod m).val) (Nat.gcd m (u : ZMod m).val) : ℂ) := by
  have hu : (u : ZMod m) = (((u : ZMod m).val : ℤ) : ZMod m) := by simp
  rw [jTransform_of_modEq_u m t s hu, jTransform_natCast_eq_upsilonSum]

/-! ### Section 2.5: Formulas for $\ddot{Q}^*_{m,t,s}(n)$ and $\ddot{Q}_{m,t,s}(n)$ -/

private lemma sum_range_gcd_fiber {E : Type*} [AddCommMonoid E] (m : ℕ) (hm : 0 < m)
    (F : ℕ → E) :
    ∑ u ∈ Finset.range m, F u =
      ∑ d ∈ m.divisors, ∑ k ∈ (Finset.range d).filter (fun k ↦ Nat.Coprime k d),
        F ((m / d) * k) := by
  rw [← Finset.sum_sigma (s := m.divisors)
      (t := fun d ↦ (Finset.range d).filter (fun k ↦ Nat.Coprime k d))
      (f := fun p ↦ F ((m / p.1) * p.2))]
  symm
  refine Finset.sum_nbij'
    (fun p ↦ (m / p.1) * p.2)
    (fun u ↦ ⟨m / Nat.gcd m u, u / Nat.gcd m u⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨d, k⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨hd_dvd, _⟩, hk_lt, _⟩
    have hmul : (m / d) * k < (m / d) * d :=
      Nat.mul_lt_mul_of_pos_left hk_lt (Nat.div_pos (Nat.le_of_dvd hm hd_dvd)
        (Nat.pos_of_dvd_of_pos hd_dvd hm))
    rwa [Nat.div_mul_cancel hd_dvd] at hmul
  · intro u hu
    rw [Finset.mem_range] at hu
    have hg_pos : 0 < Nat.gcd m u := Nat.gcd_pos_of_pos_left u hm
    have hg_dvd_m : Nat.gcd m u ∣ m := Nat.gcd_dvd_left m u
    have hquot_dvd : m / Nat.gcd m u ∣ m := Nat.div_dvd_of_dvd hg_dvd_m
    have hquot_lt : u / Nat.gcd m u < m / Nat.gcd m u := by
      have hmul : Nat.gcd m u * (u / Nat.gcd m u) < Nat.gcd m u * (m / Nat.gcd m u) := by
        calc Nat.gcd m u * (u / Nat.gcd m u) ≤ u := Nat.mul_div_le u (Nat.gcd m u)
          _ < m := hu
          _ = Nat.gcd m u * (m / Nat.gcd m u) := (Nat.mul_div_cancel' hg_dvd_m).symm
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hcop : Nat.Coprime (u / Nat.gcd m u) (m / Nat.gcd m u) :=
      (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hquot_dvd, hm.ne'⟩, hquot_lt, hcop⟩
  · rintro ⟨d, k⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hd_dvd, _⟩, _, hcop⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
    have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos
    have hgcd_eq : Nat.gcd m ((m / d) * k) = m / d := by
      calc Nat.gcd m ((m / d) * k)
          = Nat.gcd ((m / d) * d) ((m / d) * k) := by rw [Nat.div_mul_cancel hd_dvd]
        _ = (m / d) * Nat.gcd d k := Nat.gcd_mul_left (m / d) d k
        _ = m / d := by rw [hcop.symm.gcd_eq_one, mul_one]
    have hd_back : m / Nat.gcd m ((m / d) * k) = d := by
      rw [hgcd_eq, Nat.div_div_self hd_dvd hm.ne']
    have hk_back : ((m / d) * k) / Nat.gcd m ((m / d) * k) = k := by
      rw [hgcd_eq, Nat.mul_div_cancel_left k hmd_pos]
    ext
    · exact hd_back
    · simp only [hk_back, heq_eq_eq]
  · intro u _
    dsimp only
    rw [Nat.div_div_self (Nat.gcd_dvd_left m u) hm.ne']
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right m u)

private lemma ramanujanSum_eq_sum_neg_stdAddChar {d : ℕ} [NeZero d] (n : ZMod d) :
    ZMod.ramanujanSum d n =
      ∑ k ∈ (Finset.range d).filter (fun k ↦ Nat.Coprime k d),
        ZMod.stdAddChar (-((k : ZMod d) * n)) := by
  rw [← ZMod.ramanujanSum_neg, ZMod.ramanujanSum_eq_sum_coprime]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (-n) (k : ZMod d), mul_neg]

private lemma stdAddChar_mul_div_natCast {m d : ℕ} [NeZero m] [NeZero d] (hd : d ∣ m) (k : ℕ)
    (n : ZMod m) :
    ZMod.stdAddChar (-((((m / d) * k : ℕ) : ZMod m) * n)) =
      ZMod.stdAddChar (-((k : ZMod d) * (n.val : ZMod d))) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hd_pos : 0 < d := NeZero.pos d
  have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hd) hd_pos
  have hlhs :
      (-((((m / d) * k : ℕ) : ZMod m) * n)) =
        (((m / d : ℕ) * (-(k : ℤ) * n.val) : ℤ) : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val n]
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    ring
  have hrhs :
      (-((k : ZMod d) * (n.val : ZMod d))) = (((-(k : ℤ) * n.val) : ℤ) : ZMod d) := by
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    ring
  rw [hlhs, hrhs, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hm_cast : (m : ℂ) = (d : ℂ) * ((m / d : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hmd_ne : ((m / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmd_pos.ne'
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, hm_cast]
  field_simp [hd_ne, hmd_ne]

/-- Complex Ramanujan-sum expansion for zero-avoiding modular skip counts:
$$\ddot{Q}^*_{m,t,s}(n) = \frac{1}{m} \sum_{d \mid m} \Upsilon_{s,t}\!\left(d, \frac{m}{d}\right)
c_d(n).$$ -/
theorem skipPartixStarCount_eq_ramanujanSum_complex {m s : ℕ} [NeZero m] [NeZero s] (t : ℤ)
    (n : ZMod m) :
    (skipPartixStarCount m t s n : ℂ) =
      (m : ℂ)⁻¹ * ∑ d : m.divisors,
        (upsilonSum s t d.1 (m / d.1) : ℂ) * ZMod.ramanujanSum d.1 (n.val : ZMod d.1) := by
  have hm_pos : 0 < m := NeZero.pos m
  rw [skipPartixStarCount_eq_sum_jTransform]
  congr 1
  have hrepl :
      ∑ u ∈ Finset.range m, jTransform m t s u * ZMod.stdAddChar (-((u : ZMod m) * n)) =
        ∑ u ∈ Finset.range m,
          (upsilonSum s t (m / Nat.gcd m u) (Nat.gcd m u) : ℂ) *
            ZMod.stdAddChar (-((u : ZMod m) * n)) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [jTransform_natCast_eq_upsilonSum]
  rw [hrepl, sum_range_gcd_fiber m hm_pos, ← Finset.sum_attach m.divisors, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd_dvd : d.1 ∣ m := Nat.dvd_of_mem_divisors d.2
  have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd_dvd hm_pos
  have hinner :
      ∑ k ∈ (Finset.range d.1).filter (fun k ↦ Nat.Coprime k d.1),
        (upsilonSum s t (m / Nat.gcd m ((m / d.1) * k)) (Nat.gcd m ((m / d.1) * k)) : ℂ) *
          ZMod.stdAddChar (-((((m / d.1) * k : ℕ) : ZMod m) * n)) =
      (upsilonSum s t d.1 (m / d.1) : ℂ) * ZMod.ramanujanSum d.1 (n.val : ZMod d.1) := by
    have hterm : ∀ k ∈ (Finset.range d.1).filter (fun k ↦ Nat.Coprime k d.1),
        (upsilonSum s t (m / Nat.gcd m ((m / d.1) * k)) (Nat.gcd m ((m / d.1) * k)) : ℂ) *
          ZMod.stdAddChar (-((((m / d.1) * k : ℕ) : ZMod m) * n)) =
        (upsilonSum s t d.1 (m / d.1) : ℂ) *
          ZMod.stdAddChar (-((k : ZMod d.1) * (n.val : ZMod d.1))) := by
      intro k hk
      have hcop : Nat.Coprime k d.1 := (Finset.mem_filter.mp hk).2
      have hgcd_eq : Nat.gcd m ((m / d.1) * k) = m / d.1 := by
        calc Nat.gcd m ((m / d.1) * k)
            = Nat.gcd ((m / d.1) * d.1) ((m / d.1) * k) := by rw [Nat.div_mul_cancel hd_dvd]
          _ = (m / d.1) * Nat.gcd d.1 k := Nat.gcd_mul_left (m / d.1) d.1 k
          _ = m / d.1 := by rw [hcop.symm.gcd_eq_one, mul_one]
      have hd_back : m / Nat.gcd m ((m / d.1) * k) = d.1 := by
        rw [hgcd_eq, Nat.div_div_self hd_dvd hm_pos.ne']
      rw [hd_back, hgcd_eq, stdAddChar_mul_div_natCast hd_dvd k n]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ramanujanSum_eq_sum_neg_stdAddChar]
  exact hinner

/-- Characteristic-zero field Ramanujan-sum expansion for zero-avoiding modular skip counts:
$$\ddot{Q}^*_{m,t,s}(n) = \frac{1}{m} \sum_{d \mid m} \Upsilon_{s,t}\!\left(d, \frac{m}{d}\right)
c_d(n).$$ -/
theorem skipPartixStarCount_eq_ramanujanSum {K : Type*} [Field K] [CharZero K]
    {m s : ℕ} [NeZero m] [NeZero s] (t : ℤ) (n : ZMod m) :
    (skipPartixStarCount m t s n : K) =
      (1 / (m : K)) * ∑ d ∈ m.divisors,
        (upsilonSum s t d (m / d) : K) * (ZMod.intRamanujanSum d n.val : K) := by
  have hC := skipPartixStarCount_eq_ramanujanSum_complex (m := m) (s := s) t n
  have hC_rat :
      ((skipPartixStarCount m t s n : ℚ) : ℂ) =
        (((1 / (m : ℚ)) * ∑ d ∈ m.divisors,
          (upsilonSum s t d (m / d) : ℚ) * (ZMod.intRamanujanSum d n.val : ℚ) : ℚ) : ℂ) := by
    push_cast
    rw [hC, one_div]
    congr 1
    rw [← Finset.sum_attach m.divisors, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [ZMod.ramanujanSum_natCast_eq_intRamanujanSum]
  have hQ :
      (skipPartixStarCount m t s n : ℚ) =
        (1 / (m : ℚ)) * ∑ d ∈ m.divisors,
          (upsilonSum s t d (m / d) : ℚ) * (ZMod.intRamanujanSum d n.val : ℚ) :=
    Rat.cast_injective hC_rat
  have hK := congrArg (Rat.cast (K := K)) hQ
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_sum, Rat.cast_intCast] using hK

private lemma choose_pred_add_choose_pred_sub {b q : ℕ} (hb : 0 < b) (hq : 0 < q) :
    ((b - 1).choose q : ℚ) + ((b - 1).choose (q - 1) : ℚ) = (b.choose q : ℚ) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hchoose := Nat.choose_succ_succ b' q'
  rw [Nat.succ_sub_one, Nat.succ_sub_one, hchoose]
  push_cast
  ring

private lemma upsilon_combine_term {m d j : ℕ} (hm : 0 < m) (hd_dvd : d ∣ m) (hj : j ≤ m) :
    (if j < m then (-1 : ℚ) ^ (j / d + j) * ((m / d - 1).choose (j / d) : ℚ) else 0) -
      (if 0 < j then (-1 : ℚ) ^ ((j - 1) / d + j) * ((m / d - 1).choose ((j - 1) / d) : ℚ)
        else 0) =
      if d ∣ j then (-1 : ℚ) ^ (j * (d + 1) / d) * ((m / d).choose (j / d) : ℚ) else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
  have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
  · simp [hm]
  · rcases eq_or_lt_of_le hj with hjm | hj_lt
    · rw [hjm]
      have hj_not_lt : ¬ (m < m) := lt_irrefl m
      have hdiv_pred : (m - 1) / d = m / d - 1 := by
        obtain ⟨b, hb⟩ := hd_dvd
        have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hm)
        have hmul_div : m / d = b := by rw [hb, Nat.mul_div_cancel_left b hd_pos]
        have h1 : m - 1 = d * (b - 1) + (d - 1) := by
          rw [hb]
          have : d * b = d * (b - 1) + d := calc
            d * b = d * (b - 1 + 1) := by rw [Nat.sub_add_cancel hb_pos]
            _ = d * (b - 1) + d := by ring
          omega
        rw [hmul_div, h1, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (Nat.sub_lt hd_pos zero_lt_one),
          add_zero]
      have hsign : -((-1 : ℚ) ^ (m / d - 1 + m)) = (-1 : ℚ) ^ (m * (d + 1) / d) := by
        have hm1 : m / d = (m / d - 1) + 1 := (Nat.sub_add_cancel hmd_pos).symm
        have hexp : m * (d + 1) / d = m + m / d := by
          obtain ⟨b, hb⟩ := hd_dvd
          rw [hb]
          have h1 : d * b * (d + 1) = d * (d * b + b) := by ring
          rw [h1, Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos]
        rw [hexp]
        conv_rhs => rw [hm1]
        have heq1 : m + (m / d - 1 + 1) = (m / d - 1 + m) + 1 := by ring
        rw [heq1, pow_succ]
        ring
      simp only [hj_not_lt, ↓reduceIte, hm, hd_dvd, hdiv_pred, Nat.choose_self, Nat.cast_one,
        mul_one, zero_sub]
      rw [← hsign]
    · by_cases hdj : d ∣ j
      · have hdiv_pred : (j - 1) / d = j / d - 1 := by
          obtain ⟨q, hq⟩ := hdj
          have hq_pos : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hj_pos)
          have hj_div : j / d = q := by rw [hq, Nat.mul_div_cancel_left q hd_pos]
          have h1 : j - 1 = d * (q - 1) + (d - 1) := by
            rw [hq]
            have : d * q = d * (q - 1) + d := calc
              d * q = d * (q - 1 + 1) := by rw [Nat.sub_add_cancel hq_pos]
              _ = d * (q - 1) + d := by ring
            omega
          rw [hj_div, h1, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (Nat.sub_lt hd_pos zero_lt_one),
            add_zero]
        have hq_pos : 0 < j / d := Nat.div_pos (Nat.le_of_dvd hj_pos hdj) hd_pos
        have hexp : j * (d + 1) / d = j / d + j := by
          obtain ⟨q, hq⟩ := hdj
          rw [hq]
          have h1 : d * q * (d + 1) = d * (q + d * q) := by ring
          rw [h1, Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos]
        have hsign_pred : -((-1 : ℚ) ^ (j / d - 1 + j)) = (-1 : ℚ) ^ (j / d + j) := by
          have heq : j / d + j = (j / d - 1 + j) + 1 := by omega
          rw [heq, pow_succ]
          ring
        simp only [hj_lt, hj_pos, ↓reduceIte, hdj, hdiv_pred, hexp]
        calc (-1 : ℚ) ^ (j / d + j) * ((m / d - 1).choose (j / d) : ℚ) -
              (-1 : ℚ) ^ (j / d - 1 + j) * ((m / d - 1).choose (j / d - 1) : ℚ)
            = (-1 : ℚ) ^ (j / d + j) * ((m / d - 1).choose (j / d) : ℚ) +
                (-((-1 : ℚ) ^ (j / d - 1 + j))) * ((m / d - 1).choose (j / d - 1) : ℚ) := by ring
          _ = (-1 : ℚ) ^ (j / d + j) *
                (((m / d - 1).choose (j / d) : ℚ) + ((m / d - 1).choose (j / d - 1) : ℚ)) := by
              rw [hsign_pred]; ring
          _ = (-1 : ℚ) ^ (j / d + j) * ((m / d).choose (j / d) : ℚ) := by
              rw [choose_pred_add_choose_pred_sub hmd_pos hq_pos]
      · have hdiv_pred : (j - 1) / d = j / d := by
          have hmod_pos : 0 < j % d := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hdj)
          have hj_eq : j - 1 = d * (j / d) + (j % d - 1) := by
            have := Nat.div_add_mod j d
            omega
          rw [hj_eq, Nat.mul_add_div hd_pos,
            Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.sub_lt hmod_pos zero_lt_one)
              (Nat.mod_lt j hd_pos).le), add_zero]
        simp only [hj_lt, hj_pos, ↓reduceIte, hdj, hdiv_pred, sub_self]

private lemma upsilonSum_add_pred {m s : ℕ} (hm : 0 < m) (t : ℤ) {d : ℕ}
    (hd_dvd : d ∣ m) :
    (upsilonSum s (t - 1) d (m / d) : ℚ) + (upsilonSum s t d (m / d) : ℚ) =
      ∑ j ∈ (Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
        if d ∣ j then (-1 : ℚ) ^ (j * (d + 1) / d) * ((m / d).choose (j / d) : ℚ) else 0 := by
  have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
  have hshift :
      (upsilonSum s (t - 1) d (m / d) : ℚ) =
        ∑ j ∈ (Finset.Icc (1 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
          -((-1 : ℚ) ^ ((j - 1) / d + j) * ((m / d - 1).choose ((j - 1) / d) : ℚ)) := by
    rw [upsilonSum_def, hm_eq, Int.cast_sum]
    refine Finset.sum_bij (fun j' _ ↦ j' + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
    · intro j' hj'
      rw [Finset.mem_filter, Finset.mem_range] at hj'
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hmod := hj'.2.add_right 1
      simpa [Nat.cast_add, Nat.cast_one] using hmod
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [Nat.cast_sub hj.1.1, Nat.cast_one]
      exact Int.ModEq.sub_right 1 hj.2
    · intro j' _
      push_cast
      have hpow : (-1 : ℚ) ^ (j' / d + (j' + 1)) = -((-1 : ℚ) ^ (j' / d + j')) := by
        have heq : j' / d + (j' + 1) = (j' / d + j') + 1 := by ring
        rw [heq, pow_succ]
        ring
      rw [hpow]
      ring
  have hcur :
      (upsilonSum s t d (m / d) : ℚ) =
        ∑ j ∈ (Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
          if j < m then (-1 : ℚ) ^ (j / d + j) * ((m / d - 1).choose (j / d) : ℚ) else 0 := by
    rw [upsilonSum_def, hm_eq, Int.cast_sum]
    have hsub : (Finset.range m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]) =
        ((Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s])).filter
          (fun j ↦ j < m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨⟨Nat.zero_le _, h1.le⟩, h2⟩, h1⟩,
        fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hpred_ext :
      ∑ j ∈ (Finset.Icc (1 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
        -((-1 : ℚ) ^ ((j - 1) / d + j) * ((m / d - 1).choose ((j - 1) / d) : ℚ)) =
      ∑ j ∈ (Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
        -(if 0 < j then (-1 : ℚ) ^ ((j - 1) / d + j) * ((m / d - 1).choose ((j - 1) / d) : ℚ)
          else 0) := by
    have hsub : (Finset.Icc (1 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]) =
        ((Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s])).filter
          (fun j ↦ 0 < j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ ⟨⟨⟨Nat.zero_le _, h1⟩, h2⟩, h0⟩,
        fun ⟨⟨⟨_, h1⟩, h2⟩, h0⟩ ↦ ⟨⟨h0, h1⟩, h2⟩⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hshift, hpred_ext, hcur, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
  rw [← sub_eq_add_neg]
  exact upsilon_combine_term hm hd_dvd hj_le

/-- Ramanujan-sum expansion for modular skip counts with $m > 0$ (`[NeZero m]`), $s \ge 1$,
$t \in \mathbb{Z}$, and $n \in \mathbb{Z}/m\mathbb{Z}$:
$$\ddot{Q}_{m,t,s}(n) = \frac{1}{m} \sum_{d \mid m} c_d(n)
\sum_{\substack{0 \le j \le m \\ j \equiv t \bmod s}}
[d \mid j]\, (-1)^{j(d + 1)/d} \binom{m / d}{j / d}.$$ -/
theorem skipPartixCount_eq_ramanujanSum {K : Type*} [Field K] [CharZero K]
    {m s : ℕ} [NeZero m] (hs : 1 ≤ s) (t : ℤ) (n : ZMod m) :
    (skipPartixCount m t s n : K) =
      (1 / (m : K)) * ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d n.val : K) *
        ∑ j ∈ (Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
          if d ∣ j then (-1 : K) ^ (j * (d + 1) / d) * ((m / d).choose (j / d) : K) else 0 := by
  have hm_pos : 0 < m := NeZero.pos m
  have : NeZero s := ⟨by omega⟩
  have hQ :
      (skipPartixCount m t s n : ℚ) =
        (1 / (m : ℚ)) * ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d n.val : ℚ) *
          ∑ j ∈ (Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
            if d ∣ j then (-1 : ℚ) ^ (j * (d + 1) / d) * ((m / d).choose (j / d) : ℚ)
            else 0 := by
    rw [skipPartixCount_eq_add_skipPartixStarCount hm_pos t s n, Nat.cast_add,
      skipPartixStarCount_eq_ramanujanSum (K := ℚ) (t - 1) n,
      skipPartixStarCount_eq_ramanujanSum (K := ℚ) t n, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    calc (upsilonSum s (t - 1) d (m / d) : ℚ) * (ZMod.intRamanujanSum d n.val : ℚ) +
          (upsilonSum s t d (m / d) : ℚ) * (ZMod.intRamanujanSum d n.val : ℚ)
        = (ZMod.intRamanujanSum d n.val : ℚ) *
            ((upsilonSum s (t - 1) d (m / d) : ℚ) + (upsilonSum s t d (m / d) : ℚ)) := by ring
      _ = (ZMod.intRamanujanSum d n.val : ℚ) *
            ∑ j ∈ (Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ t [ZMOD s]),
              if d ∣ j then (-1 : ℚ) ^ (j * (d + 1) / d) * ((m / d).choose (j / d) : ℚ)
              else 0 := by
          rw [upsilonSum_add_pred hm_pos t hd_dvd]
  have hK := congrArg (Rat.cast (K := K)) hQ
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_sum, Rat.cast_intCast, apply_ite (Rat.cast (K := K)), Rat.cast_zero, Rat.cast_pow,
    Rat.cast_neg] using hK

/-! ### Theorem 1: Ramanujan-sum closed form for $Q_{m,t}(n)$ and divisibility matrix $M_m$ -/

/-- Whenever $d \mid m$, the Ramanujan sum $c_d(n)$ depends only on $n \bmod m$, matching the
integer representative `n.val` of `(n : ZMod m)`. -/
theorem intRamanujanSum_zmod_val_eq_of_dvd {m d : ℕ} [NeZero m] (hd : d ∣ m) (n : ℤ) :
    ZMod.intRamanujanSum d (n : ZMod m).val = ZMod.intRamanujanSum d n := by
  rw [← ZMod.intRamanujanSum_emod d n, ZMod.val_intCast,
    ← ZMod.intRamanujanSum_emod d (n % (m : ℤ)),
    Int.emod_emod_of_dvd n (Int.natCast_dvd_natCast.mpr hd)]

private lemma cycPartixCount_eq_ramanujanSum_rat {m : ℕ} (hm : 0 < m) (t : ℤ) (n : ZMod m) :
    (cycPartixCount m t n : ℚ) =
      (1 / (m : ℚ)) * ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * (intChoose (m / d) (t / d) : ℚ) *
          (ZMod.intRamanujanSum d n.val : ℚ) := by
  have : NeZero m := ⟨hm.ne'⟩
  by_cases hrange : 0 ≤ t ∧ t ≤ m
  · obtain ⟨t₀, rfl⟩ : ∃ t₀ : ℕ, t = t₀ := ⟨t.toNat, by omega⟩
    have htm : t₀ ≤ m := by omega
    have hms : m < m + 1 := Nat.lt_succ_self m
    have hskip := skipPartixCount_eq_cycPartixCount_of_lt (m := m) (t := t₀) (s := m + 1)
      hms (Int.natCast_nonneg t₀) (by omega) n
    have hform := skipPartixCount_eq_ramanujanSum (K := ℚ) (m := m) (s := m + 1)
      (by omega) (t₀ : ℤ) n
    rw [hskip] at hform
    have hIcc_sing :
        (Finset.Icc (0 : ℕ) m).filter (fun j : ℕ ↦ (j : ℤ) ≡ (t₀ : ℤ) [ZMOD (m + 1 : ℕ)]) =
          ({t₀} : Finset ℕ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      refine ⟨fun ⟨hj, hmod⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
        have hdiff : -((m + 1 : ℕ) : ℤ) < (t₀ : ℤ) - (j : ℤ) ∧
            (t₀ : ℤ) - (j : ℤ) < (m + 1 : ℕ) := by omega
        have hk0 : k = 0 := by nlinarith
        subst hk0
        omega
      · subst h
        exact ⟨⟨Nat.zero_le _, htm⟩, Int.ModEq.refl _⟩
    rw [hform, hIcc_sing]
    simp only [Finset.sum_singleton]
    have hdiv_filt :
        (Int.gcd m (t₀ : ℤ)).divisors = m.divisors.filter (fun d ↦ d ∣ t₀) := by
      have hg_pos : 0 < Nat.gcd m t₀ := Nat.gcd_pos_of_pos_left t₀ hm
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd_natCast_natCast, Nat.dvd_gcd_iff,
        hg_pos.ne', hm.ne', ne_eq, not_false_eq_true, and_true]
    rw [hdiv_filt, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    by_cases hdt : d ∣ t₀
    · simp only [hdt, ↓reduceIte]
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hexp : (t₀ : ℤ) * ((d : ℤ) + 1) / d = ((t₀ * (d + 1) / d : ℕ) : ℤ) := by
        rw [Int.natCast_ediv]
        push_cast
        rfl
      have hdiv : (t₀ : ℤ) / (d : ℤ) = ((t₀ / d : ℕ) : ℤ) := (Int.natCast_ediv t₀ d).symm
      rw [hexp, zpow_natCast, hdiv, intChoose_ofNat]
      ring
    · simp only [hdt, ↓reduceIte, mul_zero]
  · have hzeroL : cycPartixCount m t n = 0 := by
      rcases lt_or_ge t 0 with ht_neg | ht_nonneg
      · exact cycPartixCount_of_neg m ht_neg n
      · have hgt : (m : ℤ) < t := by omega
        exact cycPartixCount_eq_zero_of_lt hgt n
    rw [hzeroL, Nat.cast_zero, eq_comm, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_zpos : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
    have hdm : d ∣ m :=
      Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd)).trans
        (Int.gcd_dvd_left m t))
    have hdt : (d : ℤ) ∣ t :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd)).trans (Int.gcd_dvd_right m t)
    rcases lt_or_ge t 0 with ht_neg | ht_nonneg
    · obtain ⟨q, hq⟩ := hdt
      have hq_neg : q < 0 := by nlinarith
      have hdiv_neg : t / (d : ℤ) < 0 := by rwa [hq, Int.mul_ediv_cancel_left _ hd_zpos.ne']
      rw [intChoose_neg _ hdiv_neg, Nat.cast_zero, mul_zero, zero_mul]
    · have hgt : (m : ℤ) < t := by omega
      obtain ⟨q, hq⟩ := hdt
      have hm_eq : (m : ℤ) = (d : ℤ) * ((m / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdm).symm
      have hlt_q : ((m / d : ℕ) : ℤ) < q := by nlinarith
      have hdiv_lt : ((m / d : ℕ) : ℤ) < t / (d : ℤ) := by
        rwa [hq, Int.mul_ediv_cancel_left _ hd_zpos.ne']
      rw [intChoose_eq_zero_of_lt hdiv_lt, Nat.cast_zero, mul_zero, zero_mul]

/-- Ramanujan-sum closed form for $Q_{m,t}(n)$ over any characteristic-zero field $K$, for
$m > 0$, $t \in \mathbb{Z}$, and $n \in \mathbb{Z}/m\mathbb{Z}$:
$$Q_{m,t}(n) = \frac{1}{m} \sum_{d \mid \gcd(m, t)}
(-1)^{t(d + 1)/d} \binom{m / d}{t / d} c_d(n).$$ -/
theorem cycPartixCount_eq_ramanujanSum_field {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : 0 < m) (t : ℤ) (n : ZMod m) :
    (cycPartixCount m t n : K) =
      (m : K)⁻¹ * ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : K) ^ (t * ((d : ℤ) + 1) / d) * (intChoose (m / d) (t / d) : K) *
          (ZMod.intRamanujanSum d n.val : K) := by
  have hQ := congrArg (Rat.cast (K := K)) (cycPartixCount_eq_ramanujanSum_rat hm t n)
  simpa only [one_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_inv, Rat.cast_sum,
    Rat.cast_zpow, Rat.cast_neg, Rat.cast_one, Rat.cast_intCast] using hQ

/-- Rational Ramanujan-sum closed form for $Q_{m,t}(n)$:
$$(Q_{m,t}(n) : \mathbb{Q}) = \frac{1}{m} \sum_{d \mid \gcd(m, t)}
(-1)^{t(d + 1)/d} \binom{m / d}{t / d} c_d(n).$$ -/
theorem cycPartixCount_eq_ramanujanSum {m : ℕ} (hm : 0 < m) (t : ℤ) (n : ZMod m) :
    (cycPartixCount m t n : ℚ) =
      (1 / (m : ℚ)) * ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * (intChoose (m / d) (t / d) : ℚ) *
          (ZMod.intRamanujanSum d n.val : ℚ) :=
  cycPartixCount_eq_ramanujanSum_rat hm t n

/-- Rational Ramanujan-sum closed form for $Q_{m,t}(n \bmod m)$ with $n \in \mathbb{Z}$:
$$(Q_{m,t}(n \bmod m) : \mathbb{Q}) = \frac{1}{m} \sum_{d \mid \gcd(m, t)}
(-1)^{t(d + 1)/d} \binom{m / d}{t / d} c_d(n).$$ -/
theorem cycPartixCount_int_eq_ramanujanSum {m : ℕ} (hm : 0 < m) (t n : ℤ) :
    (cycPartixCount m t (n : ZMod m) : ℚ) =
      (1 / (m : ℚ)) * ∑ d ∈ (Int.gcd m t).divisors,
        (-1 : ℚ) ^ (t * ((d : ℤ) + 1) / d) * (intChoose (m / d) (t / d) : ℚ) *
          (ZMod.intRamanujanSum d n : ℚ) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [cycPartixCount_eq_ramanujanSum hm t (n : ZMod m)]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdm : d ∣ m :=
    Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd)).trans
      (Int.gcd_dvd_left m t))
  rw [intRamanujanSum_zmod_val_eq_of_dvd hdm n]

/-- Complex Ramanujan-sum closed form for $Q_{m,t}(n)$ using `ZMod.ramanujanSum`. -/
theorem cycPartixCount_eq_ramanujanSum_complex {m : ℕ} (hm : 0 < m) (t : ℤ) (n : ZMod m) :
    (cycPartixCount m t n : ℂ) =
      (1 / (m : ℂ)) * ∑ d : (Int.gcd m t).divisors,
        (-1 : ℂ) ^ (t * ((d.1 : ℤ) + 1) / d.1) * (intChoose (m / d.1) (t / d.1) : ℂ) *
          ZMod.ramanujanSum d.1 (n.val : ZMod d.1) := by
  rw [cycPartixCount_eq_ramanujanSum_field (K := ℂ) hm t n, one_div]
  congr 1
  rw [← Finset.sum_attach (Int.gcd m t).divisors, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ZMod.ramanujanSum_natCast_eq_intRamanujanSum]

/-! ### Section 2.6: The divisibility matrix $M_m$ and its determinant -/

/-- The $m \times m$ divisibility matrix $M_m$ relating
$\mathbf{q} = (Q_{m,0}(n), \dots, Q_{m,m-1}(n))$ ($v \in \{0, \dots, m-1\}$) to
$\mathbf{q'} = (\ddot{Q}_{m,0,1}(n), \dots, \ddot{Q}_{m,0,m}(n))$ ($s \in \{1, \dots, m\}$),
with $(M_m)_{s, v} = 1$ if $(s + 1) \mid v$ and `0` otherwise. -/
@[expose] def divisibilityMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun s v ↦ if (s.1 + 1) ∣ v.1 then 1 else 0

/-- Entry formula for `divisibilityMatrix`. -/
@[simp]
theorem divisibilityMatrix_apply (m : ℕ) (s v : Fin m) :
    divisibilityMatrix m s v = if (s.1 + 1) ∣ v.1 then 1 else 0 := rfl

private lemma divisibilityMatrix_submatrix_isUpperUnitriangular (k : ℕ) :
    ((divisibilityMatrix (k + 1)).submatrix Fin.castSucc Fin.succ).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun s v hsv ↦ ?_, fun s ↦ by simp⟩
  have hnot : ¬ ((s.1 + 1) ∣ (v.1 + 1)) :=
    Nat.not_dvd_of_pos_of_lt (Nat.succ_pos v.1) (Nat.succ_lt_succ hsv)
  simp [hnot]

/-- Determinant of the divisibility matrix $M_m$: $\det(M_m) = (-1)^{m-1}$ for every $m$. -/
theorem divisibilityMatrix_det (m : ℕ) : (divisibilityMatrix m).det = (-1 : ℤ) ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ k =>
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    rw [Matrix.det_succ_row (divisibilityMatrix (k + 1)) last]
    have hsum :
        (∑ j : Fin (k + 1),
          (-1 : ℤ) ^ ((last : ℕ) + (j : ℕ)) * divisibilityMatrix (k + 1) last j *
            ((divisibilityMatrix (k + 1)).submatrix last.succAbove j.succAbove).det) =
          (-1 : ℤ) ^ (k + 0) * divisibilityMatrix (k + 1) last 0 *
            ((divisibilityMatrix (k + 1)).submatrix last.succAbove Fin.succ).det := by
      refine Finset.sum_eq_single (0 : Fin (k + 1)) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro j _ hj0
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      have hj_lt : j.1 < k + 1 := j.2
      have hnot : ¬ ((k + 1) ∣ j.1) := Nat.not_dvd_of_pos_of_lt hj_pos hj_lt
      have hzero : divisibilityMatrix (k + 1) last j = 0 := by
        simp [last, hnot]
      rw [hzero]
      simp
    rw [hsum]
    have hlast0 : divisibilityMatrix (k + 1) last 0 = 1 := by simp [last]
    have hsuccAbove : last.succAbove = (Fin.castSucc : Fin k → Fin (k + 1)) :=
      Fin.succAbove_last
    rw [hlast0, hsuccAbove, (divisibilityMatrix_submatrix_isUpperUnitriangular k).det_eq_one]
    simp

/-- Exact matrix-vector identity relating $\mathbf{q} = (Q_{m,0}(n), \dots, Q_{m,m-1}(n))$ and
$\mathbf{q'} = (\ddot{Q}_{m,0,1}(n), \dots, \ddot{Q}_{m,0,m}(n))$:
$$(M_m \mathbf{q})_s + [s \mid m]\, Q_{m,m}(n) = \ddot{Q}_{m,0,s}(n).$$ -/
theorem divisibilityMatrix_mulVec_add (m : ℕ) (n : ZMod m) (s : Fin m) :
    (divisibilityMatrix m).mulVec (fun v : Fin m ↦ (cycPartixCount m v.1 n : ℤ)) s +
        (if (s.1 + 1) ∣ m then (cycPartixCount m m n : ℤ) else 0) =
      (skipPartixCount m 0 (s.1 + 1) n : ℤ) := by
  rw [Matrix.mulVec, dotProduct]
  have hlhs :
      (∑ v : Fin m, divisibilityMatrix m s v * (cycPartixCount m v.1 n : ℤ)) =
        ∑ u ∈ (Finset.range m).filter (fun u ↦ (s.1 + 1) ∣ u),
          (cycPartixCount m u n : ℤ) := by
    have h1 :
        (∑ v : Fin m, divisibilityMatrix m s v * (cycPartixCount m v.1 n : ℤ)) =
          ∑ u ∈ Finset.range m,
            if (s.1 + 1) ∣ u then (cycPartixCount m u n : ℤ) else 0 := by
      refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ Finset.mem_range.mpr v.2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun u hu ↦ ⟨⟨u, Finset.mem_range.mp hu⟩, Finset.mem_univ _, rfl⟩)
        (fun v _ ↦ by
          rw [divisibilityMatrix_apply]
          split_ifs <;> simp)
    rw [h1, Finset.sum_filter]
  have hrhs :
      (skipPartixCount m 0 (s.1 + 1) n : ℤ) =
        ∑ u ∈ (Finset.range (m + 1)).filter (fun u ↦ (s.1 + 1) ∣ u),
          (cycPartixCount m u n : ℤ) := by
    rw [skipPartixCount_def, Nat.cast_sum]
    refine Finset.sum_bij (fun (u : ℤ) _ ↦ u.toNat) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_Icc] at hu
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hcast : (((s.1 + 1 : ℕ) : ℤ)) ∣ (u.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hu.1.1]
        exact Int.modEq_zero_iff_dvd.mp hu.2
      exact Int.natCast_dvd_natCast.mp hcast
    · intro u₁ hu₁ u₂ hu₂ h
      rw [Finset.mem_filter, Finset.mem_Icc] at hu₁ hu₂
      omega
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu
      refine ⟨(u : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _,
        by omega⟩, ?_⟩, Int.toNat_natCast u⟩
      rw [Int.modEq_zero_iff_dvd]
      exact Int.natCast_dvd_natCast.mpr hu.2
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_Icc] at hu
      have hu_eq : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu.1.1
      rw [hu_eq]
  rw [hlhs, hrhs]
  have hsplit :
      (Finset.range (m + 1)).filter (fun u ↦ (s.1 + 1) ∣ u) =
        if (s.1 + 1) ∣ m then
          insert m ((Finset.range m).filter (fun u ↦ (s.1 + 1) ∣ u))
        else (Finset.range m).filter (fun u ↦ (s.1 + 1) ∣ u) := by
    ext u
    split_ifs with hdvd
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hu, hsu⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | hu_eq
        · exact Or.inr ⟨hlt, hsu⟩
        · exact Or.inl hu_eq
      · rintro (hu_eq | ⟨hlt, hsu⟩)
        · exact ⟨hu_eq ▸ Nat.lt_succ_self m, hu_eq ▸ hdvd⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hsu⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hu, hsu⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | hu_eq
        · exact ⟨hlt, hsu⟩
        · exact absurd (hu_eq ▸ hsu) hdvd
      · rintro ⟨hlt, hsu⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hsu⟩
  rw [hsplit]
  split_ifs with hdvd
  · have hm_not : m ∉ (Finset.range m).filter (fun u ↦ (s.1 + 1) ∣ u) := by simp
    rw [Finset.sum_insert hm_not, add_comm]
  · rw [add_zero]

/-- Counterexample showing that $\mathbf{M_m q}$ omits the $u = m$ boundary term $Q_{m,m}(n)$ in
$\ddot{Q}_{m,0,s}(n)$: at $m = 2, n = 1, s = 1$,
$(\mathbf{M_2 q})_1 = 1 \ne 2 = \ddot{Q}_{2,0,1}(1)$ because $Q_{2,2}(1) = 1$. -/
theorem divisibilityMatrix_two_mulVec_ne :
    (divisibilityMatrix 2).mulVec (fun v : Fin 2 ↦ (cycPartixCount 2 v.1 (1 : ZMod 2) : ℤ)) 0 ≠
      (skipPartixCount 2 0 1 (1 : ZMod 2) : ℤ) := by
  have h := divisibilityMatrix_mulVec_add 2 (1 : ZMod 2) 0
  have h22 : cycPartixCount 2 ((2 : ℕ) : ℤ) (1 : ZMod 2) = 1 := by decide
  simp only [Fin.val_zero, zero_add, one_dvd, ↓reduceIte] at h
  rw [h22] at h
  omega

/-- Counterexample at $m = 2, t = 1, s = 3, n = 1$ showing that $\ddot{Q}^*_{2,1,3}(1) = 1$
disagrees with $(1/m)\sum_{d\mid m}\Upsilon_{s,t}(m/d, m)
\sum_{j\in(\mathbb{Z}/d\mathbb{Z})^\times} \lambda_{m/d}^{-jn} = 0$. -/
theorem skipPartixStarCount_proof_display_ne :
    (skipPartixStarCount 2 1 3 (1 : ZMod 2) : ℂ) ≠
      (2 : ℂ)⁻¹ * ∑ d : (2 : ℕ).divisors,
        have : NeZero (2 / d.1) :=
          ⟨(Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2)).ne'⟩
        (upsilonSum 3 1 (2 / d.1) 2 : ℂ) *
          ∑ j ∈ (Finset.range d.1).filter (fun j ↦ Nat.Coprime j d.1),
            ZMod.stdAddChar (-((j : ZMod (2 / d.1)) * (1 : ZMod (2 / d.1)))) := by
  have hIcc :
      (Finset.Icc (0 : ℤ) ((2 : ℕ) : ℤ)).filter (fun u ↦ u ≡ 1 [ZMOD ((3 : ℕ) : ℤ)]) =
        {1} := by decide
  have hlhs : skipPartixStarCount 2 1 3 (1 : ZMod 2) = 1 := by
    rw [skipPartixStarCount_def, hIcc, Finset.sum_singleton,
      modPartixStarCount_eq_card_erase_zero (by norm_num)]
    decide
  have hchar : ∀ d : (2 : ℕ).divisors,
      (have : NeZero (2 / d.1) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors d.2))
          (Nat.pos_of_mem_divisors d.2)).ne'⟩
      (upsilonSum 3 1 (2 / d.1) 2 : ℂ) *
        ∑ j ∈ (Finset.range d.1).filter (fun j ↦ Nat.Coprime j d.1),
          ZMod.stdAddChar (-((j : ZMod (2 / d.1)) * (1 : ZMod (2 / d.1))))) =
      (upsilonSum 3 1 (2 / d.1) 2 : ℂ) *
        ∑ j ∈ (Finset.range d.1).filter (fun j ↦ Nat.Coprime j d.1),
          Complex.exp (2 * Real.pi * Complex.I * (-(j : ℤ) : ℂ) / ((2 / d.1 : ℕ) : ℂ)) := by
    intro d
    have : NeZero (2 / d.1) :=
      ⟨(Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors d.2))
        (Nat.pos_of_mem_divisors d.2)).ne'⟩
    refine congrArg ((upsilonSum 3 1 (2 / d.1) 2 : ℂ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hneg : -((j : ZMod (2 / d.1)) * (1 : ZMod (2 / d.1))) =
        (((-(j : ℤ)) : ℤ) : ZMod (2 / d.1)) := by
      simp
    rw [hneg, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [hchar]
  let d1 : (2 : ℕ).divisors := ⟨1, by decide⟩
  let d2 : (2 : ℕ).divisors := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset (2 : ℕ).divisors) = {d1, d2} := by decide
  have hd12 : d1 ≠ d2 := by decide
  have hu1 : upsilonSum 3 1 (2 / 1) 2 = -1 := by decide
  have hu2 : upsilonSum 3 1 (2 / 2) 2 = 1 := by decide
  have h1 : (Finset.range 1).filter (fun j ↦ Nat.Coprime j 1) = {0} := by decide
  have h2 : (Finset.range 2).filter (fun j ↦ Nat.Coprime j 2) = {1} := by decide
  rw [hlhs, huniv, Finset.sum_pair hd12]
  dsimp only [d1, d2]
  rw [hu1, hu2, h1, h2, Finset.sum_singleton, Finset.sum_singleton]
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (-(1 : ℤ) : ℂ) / ((2 / 2 : ℕ) : ℂ)) = 1 := by
    have harg : 2 * Real.pi * Complex.I * (-(1 : ℤ) : ℂ) / ((2 / 2 : ℕ) : ℂ) =
        (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      norm_num
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  simp only [Nat.cast_zero, Int.cast_zero, neg_zero, mul_zero, zero_div, Complex.exp_zero,
    Nat.cast_one]
  rw [hexp1]
  norm_num

/-- Consistency identity at $t = 0$ for $m > 0$ (`[NeZero m]`), $s \ge 1$, and
$n \in \mathbb{Z}/m\mathbb{Z}$:
$$\ddot{Q}_{m, 0, s}(n) = \frac{1}{m} \sum_{d \mid m} c_d(n)
\sum_{u = 0}^{m} (-1)^{s u (d + 1) / (d, s)} \binom{m / d}{s u / (d, s)}.$$ -/
theorem skipPartixCount_zero_eq_ramanujanSum_lcm {K : Type*} [Field K] [CharZero K]
    {m s : ℕ} [NeZero m] (hs : 1 ≤ s) (n : ZMod m) :
    (skipPartixCount m 0 s n : K) =
      (1 / (m : K)) * ∑ d ∈ m.divisors, (ZMod.intRamanujanSum d n.val : K) *
        ∑ u ∈ Finset.range (m + 1),
          (-1 : K) ^ (s * u * (d + 1) / Nat.gcd d s) *
            ((m / d).choose (s * u / Nat.gcd d s) : K) := by
  have hm_pos : 0 < m := NeZero.pos m
  rw [skipPartixCount_eq_ramanujanSum (K := K) hs 0 n]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  set g := Nat.gcd d s
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d s
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_right d s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hd_pos
  set s' := s / g
  set d' := d / g
  have hgs' : g * s' = s := Nat.mul_div_cancel' hg_dvd_s
  have hgd' : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hL_eq : d * s' = d' * s := by
    have hmul : g * (d * s') = g * (d' * s) := by
      calc g * (d * s') = d * (g * s') := by ring
        _ = d * s := by rw [hgs']
        _ = (g * d') * s := by rw [hgd']
        _ = g * (d' * s) := by ring
    exact Nat.mul_left_cancel hg_pos hmul
  have hs'_pos : 0 < s' := Nat.div_pos (Nat.le_of_dvd hs hg_dvd_s) hg_pos
  have hL_pos : 0 < d * s' := Nat.mul_pos hd_pos hs'_pos
  have hcop : Nat.Coprime s' d' := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hsu_div : ∀ u : ℕ, s * u / g = s' * u := fun u ↦ by
    calc s * u / g = g * (s' * u) / g := by rw [← mul_assoc, hgs']
      _ = s' * u := Nat.mul_div_cancel_left _ hg_pos
  have hsud_div : ∀ u : ℕ, s * u * (d + 1) / g = s' * u * (d + 1) := fun u ↦ by
    have h1 : s * u * (d + 1) = g * (s' * u * (d + 1)) := by
      calc s * u * (d + 1) = (g * s') * u * (d + 1) := by rw [hgs']
        _ = g * (s' * u * (d + 1)) := by ring
    rw [h1, Nat.mul_div_cancel_left _ hg_pos]
  have hrhs_split :
      (∑ u ∈ Finset.range (m + 1),
          (-1 : K) ^ (s * u * (d + 1) / g) * ((m / d).choose (s * u / g) : K)) =
        ∑ u ∈ (Finset.range (m + 1)).filter (fun u ↦ u * (d * s') ≤ m),
          (-1 : K) ^ (s * u * (d + 1) / g) * ((m / d).choose (s * u / g) : K) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun u ↦ u * (d * s') ≤ m)]
    have hzero :
        ∑ u ∈ (Finset.range (m + 1)).filter (fun u ↦ ¬ u * (d * s') ≤ m),
          (-1 : K) ^ (s * u * (d + 1) / g) * ((m / d).choose (s * u / g) : K) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hgt : m < u * (d * s') := lt_of_not_ge (Finset.mem_filter.mp hu).2
      have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
      have hlt_md : m / d < u * s' := by
        rw [hm_eq, show u * (d * s') = d * (u * s') from by ring] at hgt
        exact Nat.lt_of_mul_lt_mul_left hgt
      have hlt_su : m / d < s * u / g := by
        rw [hsu_div, mul_comm s' u]
        exact hlt_md
      rw [Nat.choose_eq_zero_of_lt hlt_su, Nat.cast_zero, mul_zero]
    rw [hzero, add_zero]
  rw [hrhs_split, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun u _ ↦ u * (d * s')) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_range] at hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hu.2⟩,
      ?_⟩, ?_⟩
    · rw [Int.modEq_zero_iff_dvd]
      refine Int.natCast_dvd_natCast.mpr ?_
      rw [hL_eq, ← mul_assoc]
      exact dvd_mul_left s (u * d')
    · rw [mul_left_comm]
      exact dvd_mul_right d (u * s')
  · intro u₁ _ u₂ _ heq
    exact Nat.mul_right_cancel hL_pos heq
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hj
    have hsj : s ∣ j := Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hj.1.2)
    have hdj : d ∣ j := hj.2
    obtain ⟨q, rfl⟩ := hdj
    have hsq : s' ∣ d' * q := by
      have h1 : g * s' ∣ g * (d' * q) := by
        rw [hgs', ← mul_assoc, hgd']
        exact hsj
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    obtain ⟨u, hu⟩ := hcop.dvd_of_dvd_mul_left hsq
    have hju : d * q = u * (d * s') := by
      calc d * q = d * (s' * u) := by rw [hu]
        _ = u * (d * s') := by ring
    have hu_le : u * (d * s') ≤ m := hju ▸ hj.1.1.2
    have hu_lt : u < m + 1 := by
      have h1 : u ≤ u * (d * s') := Nat.le_mul_of_pos_right u hL_pos
      omega
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu_le⟩, hju.symm⟩
  · intro u _
    have hj_d : u * (d * s') / d = s * u / g := by
      rw [show u * (d * s') = d * (s' * u) from by ring, Nat.mul_div_cancel_left _ hd_pos,
        hsu_div]
    have hj_d1 : u * (d * s') * (d + 1) / d = s * u * (d + 1) / g := by
      rw [show u * (d * s') * (d + 1) = d * (s' * u * (d + 1)) from by ring,
        Nat.mul_div_cancel_left _ hd_pos, hsud_div]
    rw [hj_d, hj_d1]

/-! ### Non-vacuity sanity checks -/

example : cycPartixCount 6 3 (0 : ZMod 6) = 4 := by decide

example : (cycPartixCount 6 3 (0 : ZMod 6) : ℚ) =
    (1 / (6 : ℚ)) * ∑ d ∈ (Int.gcd 6 3).divisors,
      (-1 : ℚ) ^ ((3 : ℤ) * ((d : ℤ) + 1) / d) * (intChoose (6 / d) (3 / d) : ℚ) *
        (ZMod.intRamanujanSum d (0 : ZMod 6).val : ℚ) :=
  cycPartixCount_eq_ramanujanSum (by decide) 3 0

example : (cycPartixCount 8 4 (0 : ZMod 8) : ℚ) =
    (1 / (8 : ℚ)) * ∑ d ∈ (Int.gcd 8 4).divisors,
      (-1 : ℚ) ^ ((4 : ℤ) * ((d : ℤ) + 1) / d) * (intChoose (8 / d) (4 / d) : ℚ) *
        (ZMod.intRamanujanSum d (0 : ZMod 8).val : ℚ) :=
  cycPartixCount_eq_ramanujanSum (by decide) 4 0

end Papers.arxiv_1906_00366
