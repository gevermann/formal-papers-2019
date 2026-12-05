module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.CountingLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Support-Stratified Counting Bounds (`ySet` and `xSet`)

Support-stratified cardinality bounds for vectors in `(ZMod p × ZMod p)^n` derived from
`card_badVectors_le`:

- `supportZMod`, `mem_supportZMod`: support of a vector in
  `Fin n → ZMod p × ZMod p`.
- `ySet`, `mem_ySet`, `card_ySet_le_choose`,
  `card_ySet_le`: vectors of fixed support size `m` with large `rkCount` on
  every `s`-or-larger subset of their support.
- `xSet`, `mem_xSet`, `card_xSet_le`:
  vectors of support size strictly less than `s`.

## Source correspondence

- `main.tex` (`arXiv:1908.11255v3`):
  - Equation (11): `xSet`, `card_xSet_le`.
  - Corollary 5.5: `ySet`, `card_ySet_le_choose`, `card_ySet_le`.

## Formalization notes

In Corollary 5.5 (`main.tex:1460, 1468`), `card_ySet_le` retains the factor `α` in the denominator
`(16 * C / (α * ρ * √M)) ^ n` arising from `(p / (α * t)) ^ m` in Theorem 5.4; this factor is
absorbed into the constant of Theorem 1.3 for fixed `α ∈ (0, 1/8]`. See `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1908_11255

/-! ### Support-Stratified Bounds (`ySet` and `xSet`) -/

section SupportBounds

/-- The support of a vector `a : Fin n → ZMod p × ZMod p`, consisting of all coordinates where
`a i ≠ 0`. -/
def supportZMod {n p : ℕ} (a : Fin n → ZMod p × ZMod p) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i ≠ 0

lemma mem_supportZMod {n p : ℕ} {a : Fin n → ZMod p × ZMod p} {i : Fin n} :
    i ∈ supportZMod a ↔ a i ≠ 0 := by
  simp [supportZMod]

/-- The set `Y_{k, s, ρ}^α(m)` of vectors `a : Fin n → ZMod p × ZMod p` with support size `m`
such that every `I ⊆ supportZMod a` of size at least `s` satisfies
`2 ^ (2 * k) * |I| ^ (2 * k) * ρ * √M / C ≤ rkCount (a|_I) k α`. -/
noncomputable def ySet (p : ℕ) [NeZero p] (k s n : ℕ) (ρ M C α : ℝ) (m : ℕ) :
    Finset (Fin n → ZMod p × ZMod p) := by
  classical
  exact Finset.univ.filter fun a ↦
    (supportZMod a).card = m ∧
    ∀ I ⊆ supportZMod a, s ≤ I.card →
      (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt M / C ≤
        (rkCount (fun i : I ↦ a i) k α : ℝ)

lemma mem_ySet {p : ℕ} [NeZero p] {k s n m : ℕ} {ρ M C α : ℝ}
    {a : Fin n → ZMod p × ZMod p} :
    a ∈ ySet p k s n ρ M C α m ↔
      (supportZMod a).card = m ∧
      ∀ I ⊆ supportZMod a, s ≤ I.card →
        (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt M / C ≤
          (rkCount (fun i : I ↦ a i) k α : ℝ) := by
  classical
  simp [ySet]

/-- Intermediate bound for `ySet` paying the `n.choose m` support-choice factor and applying
`card_badVectors_le` on the support coordinates. -/
theorem card_ySet_le_choose {p k s n m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsm : s ≤ m) {ρ M C α : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hM : 0 < M) (hC : 0 < C) :
    ((ySet p k s n ρ M C α m).card : ℝ) ≤
      (n.choose m : ℝ) * (α * ((p : ℝ) * ρ * Real.sqrt M / C) * (p : ℝ)) ^ s *
        (C / (α * ρ * Real.sqrt M)) ^ m := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have := (Fact.out : p.Prime).pos
    positivity
  set t : ℝ := (p : ℝ) * ρ * Real.sqrt M / C
  have ht : 0 < t := by positivity
  have hsub : ySet p k s n ρ M C α m ⊆
      (Finset.univ.powersetCard m).biUnion fun S ↦
        (ySet p k s n ρ M C α m).filter fun a ↦ supportZMod a = S := by
    intro a ha
    rw [Finset.mem_biUnion]
    exact ⟨supportZMod a,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_ySet.mp ha).1⟩,
      Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hfiber_le : ∀ S ∈ Finset.univ.powersetCard m,
      (((ySet p k s n ρ M C α m).filter fun a ↦ supportZMod a = S).card : ℝ) ≤
        ((badVectors p k s m t α).card : ℝ) := by
    intro S hS
    have hS_card : S.card = m := (Finset.mem_powersetCard.mp hS).2
    let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
    have hnat_le :
        ((ySet p k s n ρ M C α m).filter fun a ↦ supportZMod a = S).card ≤
          (badVectors p k s m t α).card := by
      refine Finset.card_le_card_of_injOn (fun a j ↦ a (e j).1) ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haY, hsupp⟩
        rw [Finset.mem_coe, mem_badVectors]
        intro J hJ
        let I : Finset (Fin n) := J.image (fun j ↦ (e j).1)
        have hI_sub : I ⊆ supportZMod a := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          rw [hsupp]
          exact (e j).2
        have hinj_e : Function.Injective (fun j : Fin m ↦ (e j).1) :=
          Subtype.val_injective.comp e.injective
        have hI_card : I.card = J.card := Finset.card_image_of_injective J hinj_e
        have hcond := (mem_ySet.mp haY).2 I hI_sub (by omega)
        let eJI : J ≃ I :=
          Equiv.ofBijective (fun j ↦ ⟨(e j.1).1, Finset.mem_image_of_mem _ j.2⟩)
            ⟨fun x y h ↦ Subtype.ext (hinj_e (congrArg (fun z : I ↦ z.1) h)),
             fun ⟨x, hx⟩ ↦ by
              rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
              exact ⟨⟨j, hj⟩, rfl⟩⟩
        have hrk_eq :
            rkCount (fun j : J ↦ a (e j.1).1) k α = rkCount (fun i : I ↦ a i.1) k α :=
          rkCount_comp_equiv (fun i : I ↦ a i.1) eJI k α
        rw [hrk_eq, ← hI_card]
        have hlhs_eq :
            t * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) / (p : ℝ) =
              (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) * ρ * Real.sqrt M / C := by
          dsimp [t]
          field_simp [hp_pos.ne', hC.ne']
        rw [hlhs_eq]
        exact hcond
      · intro a₁ ha₁ a₂ ha₂ heq
        have hsupp₁ : supportZMod a₁ = S := (Finset.mem_filter.mp ha₁).2
        have hsupp₂ : supportZMod a₂ = S := (Finset.mem_filter.mp ha₂).2
        funext i
        by_cases hi : i ∈ S
        · simpa using congrFun heq (e.symm ⟨i, hi⟩)
        · have h1 : a₁ i = 0 := by
            by_contra hne
            exact hi (hsupp₁ ▸ mem_supportZMod.mpr hne)
          have h2 : a₂ i = 0 := by
            by_contra hne
            exact hi (hsupp₂ ▸ mem_supportZMod.mpr hne)
          rw [h1, h2]
    exact_mod_cast hnat_le
  have hsum_le :
      ((ySet p k s n ρ M C α m).card : ℝ) ≤
        (n.choose m : ℝ) * ((badVectors p k s m t α).card : ℝ) := by
    have h1 : (ySet p k s n ρ M C α m).card ≤
        ∑ S ∈ Finset.univ.powersetCard m,
          ((ySet p k s n ρ M C α m).filter fun a ↦ supportZMod a = S).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h1R : ((ySet p k s n ρ M C α m).card : ℝ) ≤
        ∑ S ∈ Finset.univ.powersetCard m,
          (((ySet p k s n ρ M C α m).filter fun a ↦ supportZMod a = S).card : ℝ) := by
      exact_mod_cast h1
    calc ((ySet p k s n ρ M C α m).card : ℝ)
        ≤ ∑ S ∈ Finset.univ.powersetCard m,
            (((ySet p k s n ρ M C α m).filter fun a ↦ supportZMod a = S).card : ℝ) := h1R
      _ ≤ ∑ _S ∈ Finset.univ.powersetCard m, ((badVectors p k s m t α).card : ℝ) :=
          Finset.sum_le_sum hfiber_le
      _ = (n.choose m : ℝ) * ((badVectors p k s m t α).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hbad := card_badVectors_le (p := p) (k := k) (s := s) (n := m) hk hs hsm ht hα
  have hrewrite :
      (α * t) ^ ((s : ℤ) - (m : ℤ)) * (p : ℝ) ^ (m + s) =
        (α * t * (p : ℝ)) ^ s * (C / (α * ρ * Real.sqrt M)) ^ m := by
    have hαt_ne : α * t ≠ 0 := (mul_pos hα ht).ne'
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
    rw [zpow_sub₀ hαt_ne, zpow_natCast, zpow_natCast, pow_add, mul_pow]
    have hpt : (p : ℝ) / (α * t) = C / (α * ρ * Real.sqrt M) := by
      dsimp [t]
      field_simp [hp_pos.ne', hC.ne', hα.ne', hρ.ne', hsqrt_pos.ne']
    rw [← hpt, div_pow]
    ring
  calc ((ySet p k s n ρ M C α m).card : ℝ)
      ≤ (n.choose m : ℝ) * ((badVectors p k s m t α).card : ℝ) := hsum_le
    _ ≤ (n.choose m : ℝ) * ((α * t) ^ ((s : ℤ) - (m : ℤ)) * (p : ℝ) ^ (m + s)) :=
        mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg _)
    _ = (n.choose m : ℝ) * (α * ((p : ℝ) * ρ * Real.sqrt M / C) * (p : ℝ)) ^ s *
          (C / (α * ρ * Real.sqrt M)) ^ m := by
        rw [hrewrite]
        ring

/-- Support-stratified cardinality bound for `ySet`: under `p ≤ 2 ^ (n / s)` and `(√M) ^ s ≤ 2 ^ n`,
`|ySet p k s n ρ M C α m| ≤ (16 * C / (α * ρ * √M)) ^ n`. -/
theorem card_ySet_le {p k s n m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s) (hsm : s ≤ m)
    (hmn : m ≤ n) {ρ M C α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hM : 0 < M) (hC : 1 ≤ C)
    (hp_bound : (p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
    (hM_bound : (Real.sqrt M) ^ s ≤ (2 : ℝ) ^ n) :
    ((ySet p k s n ρ M C α m).card : ℝ) ≤ (16 * C / (α * ρ * Real.sqrt M)) ^ n := by
  have hC_pos : 0 < C := by linarith
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  by_cases hempty : ySet p k s n ρ M C α m = ∅
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hsupp_card : (supportZMod a).card = m := (mem_ySet.mp ha).1
  have hcond := (mem_ySet.mp ha).2 (supportZMod a) Finset.Subset.rfl (by omega)
  have htotal : (rkCount (fun i : supportZMod a ↦ a i) k α : ℝ) ≤
      (2 : ℝ) ^ (2 * k) * ((supportZMod a).card : ℝ) ^ (2 * k) := by
    have hnat := rkCount_le_total (fun i : supportZMod a ↦ a i) k α
    rw [Fintype.card_coe, mul_pow] at hnat
    exact_mod_cast hnat
  have hfactor_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) * ((supportZMod a).card : ℝ) ^ (2 * k) := by
    have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hsm
    rw [hsupp_card]
    positivity
  have hratio_le_one : ρ * Real.sqrt M / C ≤ 1 := by
    have hle : (2 : ℝ) ^ (2 * k) * ((supportZMod a).card : ℝ) ^ (2 * k) * (ρ * Real.sqrt M / C) ≤
        (2 : ℝ) ^ (2 * k) * ((supportZMod a).card : ℝ) ^ (2 * k) * 1 := by
      have h1 : (2 : ℝ) ^ (2 * k) * ((supportZMod a).card : ℝ) ^ (2 * k) * ρ * Real.sqrt M / C =
          (2 : ℝ) ^ (2 * k) * ((supportZMod a).card : ℝ) ^ (2 * k) * (ρ * Real.sqrt M / C) := by
        ring
      linarith
    exact le_of_mul_le_mul_left hle hfactor_pos
  have hbase_ge_one : 1 ≤ C / (α * ρ * Real.sqrt M) := by
    rw [one_le_div (by positivity)]
    have h1 : ρ * Real.sqrt M ≤ C := (div_le_one hC_pos).mp hratio_le_one
    nlinarith
  have hchoose_le : (n.choose m : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n m
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hps_le : (p : ℝ) ^ s ≤ (2 : ℝ) ^ n := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    calc (p : ℝ) ^ s
        ≤ ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) ^ s := pow_le_pow_left₀ hp_pos.le hp_bound s
      _ = (2 : ℝ) ^ (((n : ℝ) / (s : ℝ)) * (s : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (n : ℝ) := by rw [div_mul_cancel₀ _ hs_pos.ne']
      _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  have hmid_le : (α * ((p : ℝ) * ρ * Real.sqrt M / C) * (p : ℝ)) ^ s ≤ (2 : ℝ) ^ (3 * n) := by
    have hinner : α * ((p : ℝ) * ρ * Real.sqrt M / C) * (p : ℝ) ≤
        (p : ℝ) ^ 2 * Real.sqrt M := by
      have hαρ_le : α * ρ ≤ 1 := by nlinarith
      have hdiv_le : α * ρ / C ≤ 1 := (div_le_one hC_pos).mpr (le_trans hαρ_le hC)
      have hrew : α * ((p : ℝ) * ρ * Real.sqrt M / C) * (p : ℝ) =
          (α * ρ / C) * ((p : ℝ) ^ 2 * Real.sqrt M) := by ring
      rw [hrew]
      exact mul_le_of_le_one_left (by positivity) hdiv_le
    calc (α * ((p : ℝ) * ρ * Real.sqrt M / C) * (p : ℝ)) ^ s
        ≤ ((p : ℝ) ^ 2 * Real.sqrt M) ^ s := pow_le_pow_left₀ (by positivity) hinner s
      _ = ((p : ℝ) ^ s) ^ 2 * (Real.sqrt M) ^ s := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 s]
      _ ≤ ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ n := by
          gcongr
      _ = (2 : ℝ) ^ (3 * n) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
  have hpow_m_le : (C / (α * ρ * Real.sqrt M)) ^ m ≤ (C / (α * ρ * Real.sqrt M)) ^ n :=
    pow_le_pow_right₀ hbase_ge_one hmn
  have hchoose := card_ySet_le_choose (p := p) (k := k) (s := s) (n := n) (m := m) hk hs hsm
    hα0 hρ0 hM hC_pos
  calc ((ySet p k s n ρ M C α m).card : ℝ)
      ≤ (n.choose m : ℝ) * (α * ((p : ℝ) * ρ * Real.sqrt M / C) * (p : ℝ)) ^ s *
          (C / (α * ρ * Real.sqrt M)) ^ m := hchoose
    _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n) * (C / (α * ρ * Real.sqrt M)) ^ n := by
        gcongr
    _ = (16 * C / (α * ρ * Real.sqrt M)) ^ n := by
        have h16 : (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n) = (16 : ℝ) ^ n := by
          rw [← pow_add]
          have : n + 3 * n = 4 * n := by omega
          rw [this, pow_mul]
          norm_num
        rw [h16, ← mul_pow, mul_div_assoc]

/-- The set `X_s` of vectors `a : Fin n → ZMod p × ZMod p` with support size strictly less than
`s`. -/
def xSet (p : ℕ) [NeZero p] (s n : ℕ) : Finset (Fin n → ZMod p × ZMod p) :=
  Finset.univ.filter fun a ↦ (supportZMod a).card < s

lemma mem_xSet {p : ℕ} [NeZero p] {s n : ℕ} {a : Fin n → ZMod p × ZMod p} :
    a ∈ xSet p s n ↔ (supportZMod a).card < s := by
  simp [xSet]

private lemma choose_le_exp_div_pow' (n m : ℕ) (hm : 1 ≤ m) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : (n.choose m : ℝ) * (m.factorial : ℝ) ≤ (n : ℝ) ^ m := by
    have hnat : n.choose m * m.factorial ≤ n ^ m := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n m
    exact_mod_cast hnat
  have h2 : ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hpow_le : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp h2
  have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hpow_le
  have hmul : (n.choose m : ℝ) * (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (n : ℝ) ^ m := by
    calc (n.choose m : ℝ) * (m : ℝ) ^ m
        ≤ (n.choose m : ℝ) * ((Real.exp 1) ^ m * (m.factorial : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = (Real.exp 1) ^ m * ((n.choose m : ℝ) * (m.factorial : ℝ)) := by ring
      _ ≤ (Real.exp 1) ^ m * (n : ℝ) ^ m := by
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hm_pos m)]
  exact hmul

/-- Upper bound on the number of small-support vectors: for `1 ≤ s`, `2 * s ≤ n`, and `2 ≤ p`,
`|xSet p s n| ≤ (5 * n * p ^ 2 / s) ^ s`. -/
theorem card_xSet_le {p s n : ℕ} [NeZero p] (hs : 1 ≤ s) (hsn : 2 * s ≤ n) (hp : 2 ≤ p) :
    ((xSet p s n).card : ℝ) ≤ (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s := by
  classical
  have hsub : xSet p s n ⊆
      (Finset.range s).biUnion fun l ↦
        (Finset.univ.powersetCard l).biUnion fun S ↦
          Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ supportZMod a = S := by
    intro a ha
    rw [Finset.mem_biUnion]
    refine ⟨(supportZMod a).card, Finset.mem_range.mpr (mem_xSet.mp ha), ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨supportZMod a, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
  have hfiber_le : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ supportZMod a = S).card ≤
        (p ^ 2) ^ S.card := by
    intro S
    have hinj : Set.InjOn (fun (a : Fin n → ZMod p × ZMod p) (i : S) ↦ a i.1)
        (Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ supportZMod a = S) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      funext i
      by_cases hi : i ∈ S
      · exact congrFun heq ⟨i, hi⟩
      · have hz₁ : a₁ i = 0 := by
          by_contra hne; exact hi (h1 ▸ mem_supportZMod.mpr hne)
        have hz₂ : a₂ i = 0 := by
          by_contra hne; exact hi (h2 ▸ mem_supportZMod.mpr hne)
        rw [hz₁, hz₂]
    calc (Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ supportZMod a = S).card
        = ((Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ supportZMod a = S).image
            (fun (a : Fin n → ZMod p × ZMod p) (i : S) ↦ a i.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (S → ZMod p × ZMod p) := Finset.card_le_univ _
      _ = (p ^ 2) ^ S.card := by
          rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_coe, ← sq]
  have hcard_le_sum :
      (xSet p s n).card ≤ ∑ l ∈ Finset.range s, n.choose l * (p ^ 2) ^ l := by
    calc (xSet p s n).card
        ≤ ∑ l ∈ Finset.range s,
            ((Finset.univ.powersetCard l).biUnion fun S ↦
              Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ supportZMod a = S).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ l ∈ Finset.range s, ∑ S ∈ Finset.univ.powersetCard l,
            (Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ supportZMod a = S).card :=
          Finset.sum_le_sum (fun _ _ ↦ Finset.card_biUnion_le)
      _ ≤ ∑ l ∈ Finset.range s, ∑ S ∈ Finset.univ.powersetCard l, (p ^ 2) ^ l := by
          apply Finset.sum_le_sum
          intro l _
          apply Finset.sum_le_sum
          intro S hS
          rw [← (Finset.mem_powersetCard.mp hS).2]
          exact hfiber_le S
      _ = ∑ l ∈ Finset.range s, n.choose l * (p ^ 2) ^ l := by
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hchoose_mono : ∀ l ∈ Finset.range s, n.choose l ≤ n.choose s := by
    intro l hl
    have hle : l ≤ s := (Finset.mem_range.mp hl).le
    clear hl
    induction hle using Nat.decreasingInduction with
    | self => rfl
    | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih
  have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
  have hcard_le_s : (xSet p s n).card ≤ s * (n.choose s * (p ^ 2) ^ s) := by
    calc (xSet p s n).card
        ≤ ∑ l ∈ Finset.range s, n.choose l * (p ^ 2) ^ l := hcard_le_sum
      _ ≤ ∑ _l ∈ Finset.range s, n.choose s * (p ^ 2) ^ s := by
          apply Finset.sum_le_sum
          intro l hl
          have hlt : l < s := Finset.mem_range.mp hl
          exact Nat.mul_le_mul (hchoose_mono l hl) (Nat.pow_le_pow_right hp2_ge hlt.le)
      _ = s * (n.choose s * (p ^ 2) ^ s) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hR : ((xSet p s n).card : ℝ) ≤ (s : ℝ) * (n.choose s : ℝ) * ((p : ℝ) ^ 2) ^ s := by
    have h1 : ((xSet p s n).card : ℝ) ≤ ((s * (n.choose s * (p ^ 2) ^ s) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le_s
    push_cast at h1
    linarith
  have hchoose := choose_le_exp_div_pow' n s hs
  have hs_le_pow : (s : ℝ) ≤ (5 / Real.exp 1) ^ s := by
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hbase : (1.8 : ℝ) ≤ 5 / Real.exp 1 := by
      rw [le_div_iff₀ he_pos]
      linarith
    have haux : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (1.8 : ℝ) ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · norm_num
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hih := ih hm1
          have h18 : (1.8 : ℝ) ≤ (1.8 : ℝ) ^ m := le_self_pow₀ (by norm_num) hm0
          rw [pow_succ]
          push_cast
          linarith
    exact le_trans (haux s hs) (pow_le_pow_left₀ (by norm_num) hbase s)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  calc ((xSet p s n).card : ℝ)
      ≤ (s : ℝ) * (n.choose s : ℝ) * ((p : ℝ) ^ 2) ^ s := hR
    _ ≤ (5 / Real.exp 1) ^ s * (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * ((p : ℝ) ^ 2) ^ s := by
        gcongr
    _ = (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        field_simp [he_pos.ne']

end SupportBounds

end Papers.arxiv_1908_11255
