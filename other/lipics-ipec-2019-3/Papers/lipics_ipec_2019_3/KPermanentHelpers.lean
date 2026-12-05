module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Section 8.1 Definitions and Combinatorial Helpers

Defines the `k`-permanent family `(per_{n, k})` and its single-cycle variant
`singleCyclePermFamily`, together with the combinatorial and algebraic helpers used in the
proof of Corollary 8.1 (`KPermanentHardness.lean`): falling-factorial clone polynomials,
Lagrange interpolation of the linear coefficient, and existence of Eulerian directed circuits in
complete directed graphs `K_k` (`k ≥ 2`).
-/

public section

namespace Papers.lipics_ipec_2019_3

open MvPolynomial

universe u

/-! ### Definitions of the `k`-permanent and single-cycle `k`-permanent families (Section 8.1) -/

section Defs

/-- Linear index `(i, j) ↦ i * n + j` for entries of an `n × n` matrix. -/
@[expose] def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hi⟩

@[simp]
theorem matIdx_val {n : ℕ} (i j : Fin n) : (matIdx i j).val = i.val * n + j.val := rfl

/-- `S_n'(k)`: permutations on `Fin n` that move exactly `k` elements (equivalently fix `n - k`
elements when `k ≤ n`). -/
@[expose] def kFixedPermSet (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => σ.support.card = k

theorem kFixedPermSet_eq_filter (n k : ℕ) :
    kFixedPermSet n k = Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ.support.card = k := rfl

@[simp]
theorem mem_kFixedPermSet_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ kFixedPermSet n k ↔ σ.support.card = k := by
  simp [kFixedPermSet]

/-- Equivalence between `σ ∈ kFixedPermSet n k` and having `n - k` fixed points (for `k ≤ n`). -/
theorem mem_kFixedPermSet_iff_fixed_card {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ kFixedPermSet n k ↔ (Finset.univ.filter fun i : Fin n => σ i = i).card = n - k := by
  simp only [kFixedPermSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcompl : σ.support = Finset.univ.filter (fun i : Fin n => ¬(σ i = i)) := by
    ext i; simp [Equiv.Perm.mem_support]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n => σ i = i)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  rw [hcompl]
  omega

/-- The `k`-permanent polynomial `per_{n, k}` (Section 8.1). -/
@[expose] noncomputable def kPermPoly (K : Type u) [CommSemiring K] (n k : ℕ) :
    MvPolynomial (Fin (n * n)) K :=
  ∑ σ ∈ kFixedPermSet n k, ∏ i : Fin n, X (matIdx i (σ i))

theorem kPermPoly_eq_sum (K : Type u) [CommSemiring K] (n k : ℕ) :
    kPermPoly K n k = ∑ σ ∈ kFixedPermSet n k, ∏ i : Fin n, X (matIdx i (σ i)) := rfl

/-- The parameterized `k`-permanent family `(per_{n, k})` (Section 8.1). -/
@[expose] noncomputable def kPermFamily (K : Type u) [CommSemiring K] :
    ParamPolynomialFamily K where
  vars n := n * n
  poly n k := kPermPoly K n k

/-- Permutations on `Fin n` consisting of a single cycle of length `k` and `n - k` fixed points
(with `σ = 1` for `k = 0`). -/
@[expose] noncomputable def singleCyclePermSet (n k : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ =>
    if k = 0 then σ = 1
    else if k = 1 then σ = 1 ∧ 0 < n
    else σ.IsCycle ∧ σ.support.card = k

@[simp]
theorem mem_singleCyclePermSet_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ singleCyclePermSet n k ↔
      if k = 0 then σ = 1
      else if k = 1 then σ = 1 ∧ 0 < n
      else σ.IsCycle ∧ σ.support.card = k := by
  classical
  simp [singleCyclePermSet]

/-- The single-cycle `k`-permanent polynomial (Section 8.1 intro). -/
@[expose] noncomputable def singleCyclePermPoly (K : Type u) [CommSemiring K] (n k : ℕ) :
    MvPolynomial (Fin (n * n)) K :=
  ∑ σ ∈ singleCyclePermSet n k, ∏ i : Fin n, X (matIdx i (σ i))

theorem singleCyclePermPoly_eq_sum (K : Type u) [CommSemiring K] (n k : ℕ) :
    singleCyclePermPoly K n k =
      ∑ σ ∈ singleCyclePermSet n k, ∏ i : Fin n, X (matIdx i (σ i)) := rfl

/-- The parameterized single-cycle `k`-permanent family. -/
@[expose] noncomputable def singleCyclePermFamily (K : Type u) [CommSemiring K] :
    ParamPolynomialFamily K where
  vars n := n * n
  poly n k := singleCyclePermPoly K n k

end Defs

/-! ### Combinatorial & algebraic helpers -/

section Helpers

/-- Conjugating a permutation preserves support cardinality. -/
theorem support_permCongr_card {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    (Equiv.permCongr e σ).support.card = σ.support.card := by
  have heq : (Equiv.permCongr e σ).support = σ.support.map e.toEmbedding := by
    ext b
    simp only [Equiv.Perm.mem_support, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hne
      refine ⟨e.symm b, fun hfix => hne ?_, e.apply_symm_apply b⟩
      simp [Equiv.permCongr_apply, hfix]
    · rintro ⟨a, ha, rfl⟩
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      intro h; exact ha (e.injective h)
  rw [heq, Finset.card_map]

/-- Conjugating a cycle along an equivalence preserves `IsCycle`. -/
theorem isCycle_permCongr {α β : Type*} (e : α ≃ β) {σ : Equiv.Perm α}
    (h : σ.IsCycle) : (Equiv.permCongr e σ).IsCycle := by
  obtain ⟨a, ha, hcyc⟩ := h
  refine ⟨e a, fun hfix => ha (e.injective (by simpa [Equiv.permCongr_apply] using hfix)), ?_⟩
  intro b hb
  have hne : σ (e.symm b) ≠ e.symm b := fun hfix =>
    hb (by simp [Equiv.permCongr_apply, hfix])
  obtain ⟨m, hm⟩ := hcyc hne
  refine ⟨m, ?_⟩
  have hpow : ∀ z : ℤ, ((Equiv.permCongr e σ) ^ z) (e a) = e ((σ ^ z) a) := fun z => by
    induction z using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [show (j : ℤ) + 1 = 1 + (j : ℤ) by ring, zpow_add, zpow_one, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp [Equiv.permCongr_apply]
    | pred j ih =>
      rw [show (-(j : ℤ)) - 1 = (-1 : ℤ) + (-(j : ℤ)) by ring, zpow_add, zpow_neg_one,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      have hinv : (Equiv.permCongr e σ)⁻¹ = Equiv.permCongr e σ⁻¹ := by
        ext x
        change (Equiv.permCongr e σ).symm x = e (σ.symm (e.symm x))
        rw [Equiv.symm_apply_eq]
        simp [Equiv.permCongr_apply]
      rw [hinv]
      simp [Equiv.permCongr_apply]
  rw [hpow, hm, e.apply_symm_apply]

/-- Falling factorial polynomial `∏_{i < d} (X - i)` in `K[X]`. -/
@[expose] noncomputable def fallingPoly (K : Type u) [Field K] (d : ℕ) : Polynomial K :=
  ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (i : K))

/-- Lagrange interpolation weights extracting `[X^1] P` from `P(1), …, P(m)` when `deg P ≤ m` and
`P(0) = 0`. -/
@[expose] noncomputable def lagrangeCoeff (K : Type u) [Field K] (m : ℕ) (s : Fin m) : K :=
  ((s.val + 1 : ℕ) : K)⁻¹ *
    ∏ j ∈ Finset.univ.erase s,
      (-((j.val + 1 : ℕ) : K)) / (((s.val + 1 : ℕ) : K) - ((j.val + 1 : ℕ) : K))

section FieldHelpers

variable {K : Type u} [Field K]

theorem natDegree_fallingPoly (d : ℕ) : (fallingPoly K d).natDegree = d := by
  induction d with
  | zero => simp [fallingPoly]
  | succ d ih =>
    unfold fallingPoly
    rw [Finset.prod_range_succ]
    have h1 : (∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (i : K))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have h2 : (Polynomial.X - Polynomial.C (d : K)).Monic := Polynomial.monic_X_sub_C _
    rw [Polynomial.Monic.natDegree_mul h1 h2]
    change (fallingPoly K d).natDegree + (Polynomial.X - Polynomial.C (d : K)).natDegree = _
    rw [ih, Polynomial.natDegree_X_sub_C]

theorem eval_fallingPoly_nat (d t : ℕ) :
    (fallingPoly K d).eval (t : K) = (Nat.descFactorial t d : K) := by
  induction d with
  | zero => simp [fallingPoly]
  | succ d ih =>
    unfold fallingPoly
    rw [Finset.prod_range_succ, Polynomial.eval_mul]
    change (fallingPoly K d).eval (t : K) * _ = _
    rw [ih, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases h : d ≤ t
    · push_cast [Nat.cast_sub h]
      ring
    · have hgt : t < d := Nat.lt_of_not_ge h
      have h0 : Nat.descFactorial t d = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      rw [h0]
      simp

theorem eval_zero_fallingPoly {d : ℕ} (hd : 1 ≤ d) :
    (fallingPoly K d).eval 0 = 0 := by
  rw [show (0 : K) = ((0 : ℕ) : K) by simp, eval_fallingPoly_nat]
  have h0 : Nat.descFactorial 0 d = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  simp [h0]

theorem coeff_one_fallingPoly {d : ℕ} (hd : 1 ≤ d) :
    (fallingPoly K d).coeff 1 = (-1 : K) ^ (d - 1) * ((d - 1).factorial : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one]
  induction m with
  | zero =>
    rw [fallingPoly, Finset.prod_range_one]
    simp
  | succ m ih =>
    unfold fallingPoly
    rw [Finset.prod_range_succ]
    change (fallingPoly K (m + 1) * (Polynomial.X - Polynomial.C ((m + 1 : ℕ) : K))).coeff 1 = _
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    have h0 : (fallingPoly K (m + 1)).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact eval_zero_fallingPoly (by omega)
    rw [h0, zero_sub, ih (by omega), pow_succ, Nat.factorial_succ]
    push_cast
    ring

theorem X_dvd_fallingPoly {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.X ∣ fallingPoly K d :=
  Polynomial.X_dvd_iff.mpr
    (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact eval_zero_fallingPoly hd)

theorem sum_lagrangeCoeff_eval [CharZero K] {m : ℕ} (hm : 1 ≤ m) (P : Polynomial K)
    (hdeg : P.natDegree ≤ m) (h0 : P.eval 0 = 0) :
    ∑ s : Fin m, lagrangeCoeff K m s * P.eval ((s.val + 1 : ℕ) : K) = P.coeff 1 := by
  classical
  have hXdvd : Polynomial.X ∣ P :=
    Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
  obtain ⟨Q, hPQ⟩ := hXdvd
  have hQdeg : Q.natDegree < m := by
    by_cases hQ0 : Q = 0
    · subst hQ0; simp; omega
    · have hnd : P.natDegree = 1 + Q.natDegree := by
        rw [hPQ, Polynomial.natDegree_mul Polynomial.X_ne_zero hQ0, Polynomial.natDegree_X]
      omega
  have hQ0 : Q.eval 0 = P.coeff 1 := by
    rw [hPQ, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  let ν : Fin m → K := fun s => ((s.val + 1 : ℕ) : K)
  have hν_inj : Function.Injective ν := fun a b hab => by
    have : a.val + 1 = b.val + 1 := Nat.cast_injective hab
    exact Fin.ext (by omega)
  have hν_ne : ∀ s : Fin m, ν s ≠ 0 := fun s => by
    simp only [ν, ne_eq, Nat.cast_eq_zero]; omega
  let termR : Fin m → Polynomial K := fun s =>
    Polynomial.C (Q.eval (ν s)) *
      ∏ j ∈ Finset.univ.erase s,
        Polynomial.C ((ν s - ν j)⁻¹) * (Polynomial.X - Polynomial.C (ν j))
  let R : Polynomial K := ∑ s : Fin m, termR s
  have hRdeg : R.natDegree < m := by
    have hterm_deg : ∀ s : Fin m, (termR s).natDegree ≤ m - 1 := fun s => by
      dsimp only [termR]
      have h1 : (Polynomial.C (Q.eval (ν s)) *
          ∏ j ∈ Finset.univ.erase s,
            Polynomial.C ((ν s - ν j)⁻¹) * (Polynomial.X - Polynomial.C (ν j))).natDegree ≤
          (∏ j ∈ Finset.univ.erase s,
            Polynomial.C ((ν s - ν j)⁻¹) * (Polynomial.X - Polynomial.C (ν j))).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      have h2 : (∏ j ∈ Finset.univ.erase s,
          Polynomial.C ((ν s - ν j)⁻¹) * (Polynomial.X - Polynomial.C (ν j))).natDegree ≤
          ∑ j ∈ Finset.univ.erase s,
            (Polynomial.C ((ν s - ν j)⁻¹) * (Polynomial.X - Polynomial.C (ν j))).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have h3 : ∑ j ∈ Finset.univ.erase s,
          (Polynomial.C ((ν s - ν j)⁻¹) * (Polynomial.X - Polynomial.C (ν j))).natDegree ≤
          ∑ _j ∈ Finset.univ.erase s, 1 := Finset.sum_le_sum fun j _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
      have hcard : (Finset.univ.erase s).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
      calc (Polynomial.C (Q.eval (ν s)) *
            ∏ j ∈ Finset.univ.erase s,
              Polynomial.C ((ν s - ν j)⁻¹) * (Polynomial.X - Polynomial.C (ν j))).natDegree
          ≤ ∑ _j ∈ Finset.univ.erase s, 1 := h1.trans (h2.trans h3)
        _ = (Finset.univ.erase s).card := by simp
        _ = m - 1 := hcard
    have hle : R.natDegree ≤ m - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le Finset.univ termR fun s _ => hterm_deg s
    omega
  have hReval : ∀ t : Fin m, R.eval (ν t) = Q.eval (ν t) := fun t => by
    have hsum_eval : R.eval (ν t) = ∑ s : Fin m, Q.eval (ν s) *
        ∏ j ∈ Finset.univ.erase s, (ν s - ν j)⁻¹ * (ν t - ν j) := by
      change (Polynomial.evalRingHom (ν t)) R = _
      simp only [R, termR, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hsum_eval, Finset.sum_eq_single t]
    · have hprod : ∏ j ∈ Finset.univ.erase t, (ν t - ν j)⁻¹ * (ν t - ν j) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hne : ν t - ν j ≠ 0 := sub_ne_zero.mpr fun h =>
            (Finset.mem_erase.mp hj).1 (hν_inj h).symm
          exact inv_mul_cancel₀ hne
      rw [hprod, mul_one]
    · intro s _ hst
      have htmem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
      rw [Finset.prod_eq_zero htmem (by simp), mul_zero]
    · intro h; exact absurd (Finset.mem_univ t) h
  have hRQ : R = Q := by
    have hsub0 : R - Q = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (R - Q)
        (Finset.univ.image ν) (fun x hx => ?_) ?_
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        simp [hReval t]
      · rw [Finset.card_image_of_injective _ hν_inj, Finset.card_univ, Fintype.card_fin]
        exact (Polynomial.natDegree_sub_le R Q).trans_lt (max_lt hRdeg hQdeg)
    exact sub_eq_zero.mp hsub0
  rw [← hQ0, ← hRQ]
  have hR0 : R.eval 0 = ∑ s : Fin m, Q.eval (ν s) *
      ∏ j ∈ Finset.univ.erase s, (ν s - ν j)⁻¹ * (0 - ν j) := by
    change (Polynomial.evalRingHom (0 : K)) R = _
    simp only [R, termR, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [hR0]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hPs : P.eval (ν s) = ν s * Q.eval (ν s) := by
    rw [hPQ, Polynomial.eval_mul, Polynomial.eval_X]
  have hprod : (∏ j ∈ Finset.univ.erase s, (-ν j) / (ν s - ν j)) =
      ∏ j ∈ Finset.univ.erase s, (ν s - ν j)⁻¹ * (0 - ν j) :=
    Finset.prod_congr rfl fun j _ => by rw [zero_sub, div_eq_inv_mul]
  change (ν s)⁻¹ * (∏ j ∈ Finset.univ.erase s, (-ν j) / (ν s - ν j)) * P.eval (ν s) = _
  rw [hPs, hprod]
  have hns := hν_ne s
  field_simp [hns]

/-- Number of clone assignments `r : α → Fin t` making `a ↦ (x a, r a)` injective equals the
product of falling factorials over fibers of `x`. -/
theorem card_injective_clones {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (x : α → β) (t : ℕ) :
    ((Finset.univ.filter fun r : α → Fin t =>
        Function.Injective (fun a => (x a, r a))).card : K) =
      ∏ b ∈ Finset.univ.image x,
        (fallingPoly K (Finset.univ.filter fun a => x a = b).card).eval (t : K) := by
  classical
  have hprod : ∀ (S : Finset β) (A : Finset α),
      (∀ a ∈ A, x a ∈ S) →
      (Finset.univ.filter fun r : {a // a ∈ A} → Fin t =>
          Function.Injective (fun a => (x a.val, r a))).card =
        ∏ b ∈ S, Nat.descFactorial t (A.filter fun a => x a = b).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro A hA
      have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
        simpa using hA a ha
      subst hA0
      simp only [Finset.prod_empty]
      have huniq : Finset.univ.filter (fun r : {a // a ∈ (∅ : Finset α)} → Fin t =>
          Function.Injective (fun a => (x a.val, r a))) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro a; exact absurd a.property (Finset.notMem_empty _)
      rw [huniq, Finset.card_univ, Fintype.card_fun]
      simp
    | @insert b₀ S hb₀ ih =>
      intro A hA
      let A₀ := A.filter fun a => x a = b₀
      let A₁ := A.filter fun a => x a ≠ b₀
      have hA₁ : ∀ a ∈ A₁, x a ∈ S := fun a ha => by
        obtain ⟨haA, hne⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_insert.mp (hA a haA) with h | h
        · exact absurd h hne
        · exact h
      let E₀ := Finset.univ.filter fun r : {a // a ∈ A₀} → Fin t => Function.Injective r
      let E₁ := Finset.univ.filter fun r : {a // a ∈ A₁} → Fin t =>
        Function.Injective (fun a => (x a.val, r a))
      let E := Finset.univ.filter fun r : {a // a ∈ A} → Fin t =>
        Function.Injective (fun a => (x a.val, r a))
      have hcard_eq : E.card = E₀.card * E₁.card := by
        rw [← Finset.card_product]
        refine Finset.card_bij
          (fun r _ => (fun a : {a // a ∈ A₀} => r ⟨a.val, (Finset.mem_filter.mp a.property).1⟩,
                       fun a : {a // a ∈ A₁} => r ⟨a.val, (Finset.mem_filter.mp a.property).1⟩))
          ?_ ?_ ?_
        · intro r hr
          have hinj := (Finset.mem_filter.mp hr).2
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · intro a₁ a₂ heq
            have h1 := (Finset.mem_filter.mp a₁.property).2
            have h2 := (Finset.mem_filter.mp a₂.property).2
            have hEq : (⟨a₁.val, (Finset.mem_filter.mp a₁.property).1⟩ : {a // a ∈ A}) =
                ⟨a₂.val, (Finset.mem_filter.mp a₂.property).1⟩ :=
              hinj (Prod.ext (h1.trans h2.symm) heq)
            exact Subtype.ext (congrArg (fun z : {a // a ∈ A} => z.val) hEq)
          · intro a₁ a₂ heq
            have hEq : (⟨a₁.val, (Finset.mem_filter.mp a₁.property).1⟩ : {a // a ∈ A}) =
                ⟨a₂.val, (Finset.mem_filter.mp a₂.property).1⟩ := hinj heq
            exact Subtype.ext (congrArg (fun z : {a // a ∈ A} => z.val) hEq)
        · intro r₁ _ r₂ _ heq
          obtain ⟨h0, h1⟩ := Prod.mk.inj heq
          funext ⟨a, ha⟩
          by_cases hx : x a = b₀
          · exact congrFun h0 ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩⟩
          · exact congrFun h1 ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩⟩
        · intro ⟨r₀, r₁⟩ hmem
          obtain ⟨hr₀, hr₁⟩ := Finset.mem_product.mp hmem
          have hi₀ := (Finset.mem_filter.mp hr₀).2
          have hi₁ := (Finset.mem_filter.mp hr₁).2
          let r : {a // a ∈ A} → Fin t := fun a =>
            if hx : x a.val = b₀ then r₀ ⟨a.val, Finset.mem_filter.mpr ⟨a.property, hx⟩⟩
            else r₁ ⟨a.val, Finset.mem_filter.mpr ⟨a.property, hx⟩⟩
          refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro a₁ a₂ heq
            obtain ⟨hx_eq, hr_eq⟩ := Prod.mk.inj heq
            dsimp only [r] at hr_eq
            split_ifs at hr_eq with h1 h2 h2
            · have hEq := hi₀ hr_eq
              exact Subtype.ext (congrArg (fun z : {a // a ∈ A₀} => z.val) hEq)
            · exact absurd (hx_eq.symm.trans h1) h2
            · exact absurd (hx_eq.trans h2) h1
            · have hEq := hi₁ (Prod.ext hx_eq hr_eq)
              exact Subtype.ext (congrArg (fun z : {a // a ∈ A₁} => z.val) hEq)
          · ext ⟨a, ha⟩
            · simp [r, (Finset.mem_filter.mp ha).2]
            · simp [r, (Finset.mem_filter.mp ha).2]
      have hE₀ : E₀.card = Nat.descFactorial t A₀.card := by
        have h1 : E₀.card = Fintype.card ({a // a ∈ A₀} ↪ Fin t) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg DFunLike.coe h)
            (fun f _ => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩, rfl⟩)
        rw [h1, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
      rw [hcard_eq, hE₀, ih A₁ hA₁, Finset.prod_insert hb₀]
      congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      have hne : b ≠ b₀ := fun h => hb₀ (h ▸ hb)
      congr 2
      ext a
      simp only [A₁, Finset.mem_filter]
      exact ⟨fun ⟨⟨ha, _⟩, hxb⟩ => ⟨ha, hxb⟩, fun ⟨ha, hxb⟩ => ⟨⟨ha, hxb ▸ hne⟩, hxb⟩⟩
  have hmain := hprod (Finset.univ.image x) Finset.univ
    (fun a _ => Finset.mem_image_of_mem x (Finset.mem_univ a))
  have hcard_univ : (Finset.univ.filter fun r : α → Fin t =>
        Function.Injective (fun a => (x a, r a))).card =
      (Finset.univ.filter fun r : {a // a ∈ (Finset.univ : Finset α)} → Fin t =>
        Function.Injective (fun a => (x a.val, r a))).card := by
    refine Finset.card_bij (fun r _ a => r a.val)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a₁ a₂ h =>
        Subtype.ext ((Finset.mem_filter.mp hr).2 h)⟩)
      (fun r₁ _ r₂ _ h => funext fun a => congrFun h ⟨a, Finset.mem_univ a⟩)
      (fun r hr => ⟨fun a => r ⟨a, Finset.mem_univ a⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a₁ a₂ h => by
          have hEq : (⟨a₁, Finset.mem_univ a₁⟩ : {a // a ∈ (Finset.univ : Finset α)}) =
              ⟨a₂, Finset.mem_univ a₂⟩ := (Finset.mem_filter.mp hr).2 h
          exact congrArg Subtype.val hEq⟩, rfl⟩)
  rw [hcard_univ, hmain]
  push_cast
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [eval_fallingPoly_nat]

/-- The linear coefficient `[X^1]` of `∏_{b ∈ im(x)} fallingPoly(|x⁻¹(b)|)` vanishes unless `x` is
constant, in which case it equals `(-1)^{|α|-1} (|α|-1)!`. -/
theorem coeff_one_prod_fallingPoly {α β : Type*} [Fintype α] [DecidableEq β]
    (hα : 1 ≤ Fintype.card α) (x : α → β) :
    let P : Polynomial K := ∏ b ∈ Finset.univ.image x,
      fallingPoly K (Finset.univ.filter fun a => x a = b).card
    P.natDegree ≤ Fintype.card α ∧ P.eval 0 = 0 ∧
    P.coeff 1 = if (Finset.univ.image x).card = 1
      then (-1 : K) ^ (Fintype.card α - 1) * ((Fintype.card α - 1).factorial : K)
      else 0 := by
  classical
  intro P
  have hpos : ∀ b ∈ Finset.univ.image x, 1 ≤ (Finset.univ.filter fun a => x a = b).card := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
  have hsum_fib : ∑ b ∈ Finset.univ.image x, (Finset.univ.filter fun a => x a = b).card =
      Fintype.card α := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
      (t := Finset.univ.image x) (f := x) (fun a ha => Finset.mem_image_of_mem x ha)
    simpa only [Finset.card_univ] using this.symm
  have hdeg : P.natDegree ≤ Fintype.card α := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have heq : ∑ b ∈ Finset.univ.image x,
          (fallingPoly K (Finset.univ.filter fun a => x a = b).card).natDegree =
        Fintype.card α := by
      rw [← hsum_fib]
      exact Finset.sum_congr rfl fun b _ => natDegree_fallingPoly _
    exact heq.le
  have hne_im : (Finset.univ.image x).Nonempty := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    exact ⟨x a, Finset.mem_image_of_mem x (Finset.mem_univ a)⟩
  have h0 : P.eval 0 = 0 := by
    obtain ⟨b₀, hb₀⟩ := hne_im
    simp only [P, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hb₀ (eval_zero_fallingPoly (hpos b₀ hb₀))
  refine ⟨hdeg, h0, ?_⟩
  split_ifs with h1
  · obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp h1
    have hfib : (Finset.univ.filter fun a => x a = b₀).card = Fintype.card α := by
      rw [← hsum_fib, hb₀, Finset.sum_singleton]
    have hPeq : P = fallingPoly K (Fintype.card α) := by
      simp only [P, hb₀, Finset.prod_singleton, hfib]
    rw [hPeq]
    exact coeff_one_fallingPoly hα
  · have hge2 : 2 ≤ (Finset.univ.image x).card := by
      have := Finset.card_pos.mpr hne_im; omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.image x).card)
    have hX2 : (Polynomial.X : Polynomial K) ^ 2 ∣ P := by
      have hsub : {b₁, b₂} ⊆ Finset.univ.image x := by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> assumption
      have hprod_dvd : (∏ b ∈ ({b₁, b₂} : Finset β),
          fallingPoly K (Finset.univ.filter fun a => x a = b).card) ∣ P :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rw [Finset.prod_pair hne] at hprod_dvd
      exact (pow_two (Polynomial.X : Polynomial K) ▸ mul_dvd_mul (X_dvd_fallingPoly (hpos b₁ hb₁))
        (X_dvd_fallingPoly (hpos b₂ hb₂))).trans hprod_dvd
    obtain ⟨R, hPR⟩ := hX2
    rw [hPR, pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]

end FieldHelpers

/-- Directed edges `(a, b)` of the complete directed graph on `Fin k` (`a ≠ b`). -/
abbrev DirEdge (k : ℕ) := {p : Fin k × Fin k // p.1 ≠ p.2}

/-- Given local transition bijections `τ b : {a // a ≠ b} ≃ {c // c ≠ b}`, the induced permutation
`(a, b) ↦ (b, τ b a)` on `DirEdge k`. -/
@[expose] def colorEdgePerm {k : ℕ}
    (τ : (b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b}) : Equiv.Perm (DirEdge k) where
  toFun e := ⟨(e.1.2, (τ e.1.2 ⟨e.1.1, e.2⟩).1), (τ e.1.2 ⟨e.1.1, e.2⟩).2.symm⟩
  invFun e := ⟨(((τ e.1.1).symm ⟨e.1.2, e.2.symm⟩).1, e.1.1),
    ((τ e.1.1).symm ⟨e.1.2, e.2.symm⟩).2⟩
  left_inv e := by
    apply Subtype.ext; apply Prod.ext
    · change ((τ e.1.2).symm (τ e.1.2 ⟨e.1.1, e.2⟩)).1 = e.1.1
      rw [Equiv.symm_apply_apply]
    · rfl
  right_inv e := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · change (τ e.1.1 ((τ e.1.1).symm ⟨e.1.2, e.2.symm⟩)).1 = e.1.2
      rw [Equiv.apply_symm_apply]

/-- For every `k ≥ 2`, the complete directed graph on `Fin k` admits an Eulerian circuit, i.e., a
local transition family `τ` whose induced permutation `colorEdgePerm τ` is a single cycle of length
`k * (k - 1)`. -/
theorem exists_eulerian_colorEdgePerm :
    ∀ k : ℕ, 2 ≤ k →
      ∃ τ : (b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b}, (colorEdgePerm τ).IsCycle := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero =>
    refine ⟨fun _ => 1, ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by decide⟩, by decide, ?_⟩⟩
    intro ⟨⟨a, b⟩, hab⟩ _
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      apply Subtype.ext; rfl
    · exact absurd rfl hab
  | succ r ih =>
    obtain ⟨τ, hτ_cyc⟩ := ih
    let m := 2 + r
    let top : Fin (m + 1) := Fin.last m
    let b₀ : (a : Fin m) → {x : Fin m // x ≠ a} := fun a =>
      if h : a.val = 0 then ⟨⟨1, by omega⟩, fun h1 => by
        have := congrArg Fin.val h1; dsimp at this; omega⟩
      else ⟨⟨0, by omega⟩, fun h0 => h (congrArg Fin.val h0).symm⟩
    let liftEdge (e : DirEdge m) : DirEdge (m + 1) :=
      ⟨(e.1.1.castSucc, e.1.2.castSucc), fun h => e.2 (Fin.castSucc_inj.mp h)⟩
    let eOld (a : Fin m) : {x : Fin (m + 1) // x ≠ a.castSucc} ≃ Option {x : Fin m // x ≠ a} := {
      toFun := fun x =>
        Fin.lastCases (fun _ => none)
          (fun y h => some ⟨y, fun hy => h (congrArg Fin.castSucc hy)⟩) x.1 x.2
      invFun := fun o => match o with
        | none => ⟨top, (Fin.castSucc_ne_last a).symm⟩
        | some y => ⟨y.1.castSucc, fun h => y.2 (Fin.castSucc_inj.mp h)⟩
      left_inv := fun ⟨x, hx⟩ => by
        induction x using Fin.lastCases with
        | last => simp [top]
        | cast y => simp
      right_inv := fun o => by
        cases o with
        | none => simp [top]
        | some y => simp
    }
    let stepOpt (a : Fin m) : Equiv.Perm (Option {x : Fin m // x ≠ a}) :=
      Equiv.swap none (some (τ a (b₀ a))) *
        { toFun := Option.map (τ a)
          invFun := Option.map (τ a).symm
          left_inv := fun o => by cases o <;> simp
          right_inv := fun o => by cases o <;> simp }
    let τ' : (b : Fin (m + 1)) → Equiv.Perm {a : Fin (m + 1) // a ≠ b} := fun b =>
      Fin.lastCases 1 (fun a => Equiv.permCongr (eOld a).symm (stepOpt a)) b
    let π := colorEdgePerm τ
    let π' := colorEdgePerm τ'
    have hπ'_top : ∀ a : Fin m,
        π' ⟨(a.castSucc, top), Fin.castSucc_ne_last a⟩ =
          ⟨(top, a.castSucc), (Fin.castSucc_ne_last a).symm⟩ := fun a => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · change (τ' top ⟨a.castSucc, Fin.castSucc_ne_last a⟩).1 = a.castSucc
        simp [τ', top]
    have hπ'_fromTop : ∀ a : Fin m,
        π' ⟨(top, a.castSucc), (Fin.castSucc_ne_last a).symm⟩ =
          liftEdge ⟨(a, (τ a (b₀ a)).1), (τ a (b₀ a)).2.symm⟩ := fun a => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · change (τ' a.castSucc ⟨top, (Fin.castSucc_ne_last a).symm⟩).1 = (τ a (b₀ a)).1.castSucc
        simp [τ', top, eOld, stepOpt, Equiv.permCongr_apply]
    have hπ'_old_eq : ∀ a : Fin m,
        π' (liftEdge ⟨((b₀ a).1, a), (b₀ a).2⟩) =
          ⟨(a.castSucc, top), Fin.castSucc_ne_last a⟩ := fun a => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · change (τ' a.castSucc ⟨(b₀ a).1.castSucc, _⟩).1 = top
        simp [τ', top, eOld, stepOpt, Equiv.permCongr_apply]
    have hπ'_old_ne : ∀ (e : DirEdge m), e.1.1 ≠ (b₀ e.1.2).1 →
        π' (liftEdge e) = liftEdge (π e) := fun e hne => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · change (τ' e.1.2.castSucc ⟨e.1.1.castSucc, _⟩).1 = (τ e.1.2 ⟨e.1.1, e.2⟩).1.castSucc
        have hne' : τ e.1.2 ⟨e.1.1, e.2⟩ ≠ τ e.1.2 (b₀ e.1.2) := fun h =>
          hne (congrArg Subtype.val ((τ e.1.2).injective h))
        have hsw : Equiv.swap (none : Option {x : Fin m // x ≠ e.1.2})
            (some (τ e.1.2 (b₀ e.1.2))) (some (τ e.1.2 ⟨e.1.1, e.2⟩)) =
            some (τ e.1.2 ⟨e.1.1, e.2⟩) :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne'])
        simp [τ', eOld, stepOpt, Equiv.permCongr_apply, hsw]
    have hreach_step : ∀ e : DirEdge m, ∃ d : ℕ, (π' ^ d) (liftEdge e) = liftEdge (π e) := by
      intro e
      by_cases h : e.1.1 = (b₀ e.1.2).1
      · refine ⟨3, ?_⟩
        have he : e = ⟨((b₀ e.1.2).1, e.1.2), (b₀ e.1.2).2⟩ := Subtype.ext (Prod.ext h rfl)
        rw [he, show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        rw [hπ'_old_eq, hπ'_top, hπ'_fromTop]
        rfl
      · exact ⟨1, by rw [pow_one]; exact hπ'_old_ne e h⟩
    have hreach_pow : ∀ (n : ℕ) (e : DirEdge m),
        ∃ d : ℕ, (π' ^ d) (liftEdge e) = liftEdge ((π ^ n) e) := by
      intro n
      induction n with
      | zero => intro e; exact ⟨0, by simp⟩
      | succ n ihn =>
        intro e
        obtain ⟨d₁, hd₁⟩ := ihn e
        obtain ⟨d₂, hd₂⟩ := hreach_step ((π ^ n) e)
        refine ⟨d₂ + d₁, ?_⟩
        rw [pow_add, Equiv.Perm.mul_apply, hd₁, hd₂, pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨e₀, _, hcyc₀⟩ := hτ_cyc
    have hπ_derang : ∀ e : DirEdge m, π e ≠ e := fun e h =>
      e.2 (congrArg (fun d : DirEdge m => d.1.1) h).symm
    have hπ'_derang : ∀ e : DirEdge (m + 1), π' e ≠ e := fun e h =>
      e.2 (congrArg (fun d : DirEdge (m + 1) => d.1.1) h).symm
    have hreach_old : ∀ e : DirEdge m, ∃ z : ℤ, (π' ^ z) (liftEdge e₀) = liftEdge e := by
      intro e
      obtain ⟨z, hz⟩ := hcyc₀ (hπ_derang e)
      have hpos : 0 < orderOf π := orderOf_pos π
      let n : ℕ := (z % (orderOf π : ℤ)).toNat
      have hn_eq : (π ^ n) e₀ = e := by
        have h1 : (π ^ (n : ℤ)) = π ^ z := by
          have hmod_nonneg : 0 ≤ z % (orderOf π : ℤ) :=
            Int.emod_nonneg z (Int.natCast_ne_zero.mpr (by omega))
          have hcast : (n : ℤ) = z % (orderOf π : ℤ) := Int.toNat_of_nonneg hmod_nonneg
          rw [hcast, zpow_mod_orderOf]
        rw [← zpow_natCast, h1, hz]
      obtain ⟨d, hd⟩ := hreach_pow n e₀
      rw [hn_eq] at hd
      exact ⟨(d : ℤ), by rwa [zpow_natCast]⟩
    refine ⟨τ', ⟨liftEdge e₀, hπ'_derang _, fun e _ => ?_⟩⟩
    cases e with | mk p hp => cases p with | mk u v =>
    refine Fin.lastCases ?_ (fun a => Fin.lastCases ?_ (fun b => ?_) v) u hp
    · intro hp'
      refine Fin.lastCases (fun h => absurd rfl h) (fun b _ => ?_) v hp'
      obtain ⟨z, hz⟩ := hreach_old ⟨((b₀ b).1, b), (b₀ b).2⟩
      refine ⟨z + 2, ?_⟩
      rw [show z + 2 = 1 + (1 + z) by ring, zpow_add, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hz, hπ'_old_eq, hπ'_top]
      rfl
    · intro _
      obtain ⟨z, hz⟩ := hreach_old ⟨((b₀ a).1, a), (b₀ a).2⟩
      refine ⟨z + 1, ?_⟩
      rw [show z + 1 = 1 + z by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hz, hπ'_old_eq]
      rfl
    · intro hp'
      exact hreach_old ⟨(a, b), fun h => hp' (congrArg Fin.castSucc h)⟩

/-- Inclusion-exclusion on subsets of `E`: `∑_{U ⊆ S ⊆ E} (-1)^{|E| - |S|} = [U = E]`. -/
theorem ryser_subset_indicator {K : Type u} [CommRing K] {α : Type*} [DecidableEq α]
    (E U : Finset α) (hUE : U ⊆ E) :
    (∑ S ∈ E.powerset, if U ⊆ S then (-1 : K) ^ (E.card - S.card) else 0) =
      if U = E then 1 else 0 := by
  have hfilt : (∑ S ∈ E.powerset, if U ⊆ S then (-1 : K) ^ (E.card - S.card) else 0) =
      ∑ T ∈ (E \ U).powerset, (-1 : K) ^ ((E \ U).card - T.card) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S \ U) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSE, _⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSE) le_rfl)
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro T hT
      have hTsub : T ⊆ E \ U := Finset.mem_powerset.mp hT
      have hdisj : Disjoint T U := Disjoint.mono_left hTsub Finset.sdiff_disjoint
      refine ⟨T ∪ U, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset (hTsub.trans Finset.sdiff_subset) hUE),
         Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right hdisj⟩
    · intro S hS
      obtain ⟨hSE, hUS⟩ := Finset.mem_filter.mp hS
      have hSE' := Finset.mem_powerset.mp hSE
      have hc1 : (E \ U).card = E.card - U.card := Finset.card_sdiff_of_subset hUE
      have hc2 : (S \ U).card = S.card - U.card := Finset.card_sdiff_of_subset hUS
      have hle1 : U.card ≤ S.card := Finset.card_le_card hUS
      have hle2 : S.card ≤ E.card := Finset.card_le_card hSE'
      rw [hc1, hc2]; congr 1; omega
  rw [hfilt]
  by_cases hEU : E \ U = ∅
  · have hEq : U = E := Finset.Subset.antisymm hUE (Finset.sdiff_eq_empty_iff_subset.mp hEU)
    simp [hEq]
  · have hne : U ≠ E := fun h => hEU (by simp [h])
    simp only [hne, ↓reduceIte]
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEU
    let A := (E \ U).powerset.filter fun T => x ∉ T
    let B := (E \ U).powerset.filter fun T => x ∈ T
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : A ∪ B = (E \ U).powerset := by
      ext T; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hxT : x ∈ T <;> tauto⟩
    have hAeq : A = ((E \ U).erase x).powerset := by
      ext T; simp only [A, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    have hBeq : (∑ T ∈ B, (-1 : K) ^ ((E \ U).card - T.card)) =
        ∑ T ∈ ((E \ U).erase x).powerset,
          (-1 : K) ^ ((E \ U).card - (insert x T).card) := by
      refine Finset.sum_bij (fun T _ => T.erase x) ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨hTp, _⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_powerset.mpr
          (Finset.erase_subset_erase x (Finset.mem_powerset.mp hTp))
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
      · intro T hT
        have hTsub := Finset.mem_powerset.mp hT
        have hxT : x ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
        refine ⟨insert x T, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hx (hTsub.trans (Finset.erase_subset _ _))),
           Finset.mem_insert_self x T⟩,
          Finset.erase_insert hxT⟩
      · intro T hT
        rw [Finset.insert_erase (Finset.mem_filter.mp hT).2]
    rw [← hunion, Finset.sum_union hdisj, hAeq, hBeq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTsub := Finset.mem_powerset.mp hT
    have hxT : x ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
    have hle : T.card + 1 ≤ (E \ U).card := by
      have := Finset.card_le_card
        (Finset.insert_subset hx (hTsub.trans (Finset.erase_subset _ _)))
      rwa [Finset.card_insert_of_notMem hxT] at this
    rw [Finset.card_insert_of_notMem hxT]
    have hpow : (E \ U).card - T.card = ((E \ U).card - (T.card + 1)) + 1 := by omega
    rw [hpow, pow_succ]
    ring

/-- Extending a cycle by identity outside a subtype preserves `IsCycle`. -/
theorem isCycle_extendDomain {α β : Type*} {p : β → Prop} [DecidablePred p]
    (e : α ≃ Subtype p) {σ : Equiv.Perm α} (h : σ.IsCycle) :
    (σ.extendDomain e).IsCycle := by
  obtain ⟨a, ha, hcyc⟩ := h
  refine ⟨(e a).1, ?_, ?_⟩
  · rw [Equiv.Perm.extendDomain_apply_image]
    intro hEq
    exact ha (e.injective (Subtype.ext hEq))
  · intro b hb
    have hpb : p b := by
      by_contra hnot
      exact hb (Equiv.Perm.extendDomain_apply_not_subtype σ e hnot)
    set c := e.symm ⟨b, hpb⟩
    have hbc : b = (e c).1 := by simp [c]
    have hc_ne : σ c ≠ c := fun hfix => by
      apply hb
      rw [hbc, Equiv.Perm.extendDomain_apply_image, hfix]
    obtain ⟨z, hz⟩ := hcyc hc_ne
    refine ⟨z, ?_⟩
    have hpow : ∀ q : ℤ, ((σ.extendDomain e) ^ q) (e a).1 = (e ((σ ^ q) a)).1 := fun q => by
      induction q using Int.induction_on with
      | zero => simp
      | succ j ih =>
        rw [show (j : ℤ) + 1 = 1 + (j : ℤ) by ring, zpow_add, zpow_one, zpow_add, zpow_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Equiv.Perm.extendDomain_apply_image]
      | pred j ih =>
        rw [show (-(j : ℤ)) - 1 = (-1 : ℤ) + (-(j : ℤ)) by ring, zpow_add, zpow_neg_one,
          zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        have hinv : (σ.extendDomain e)⁻¹ = σ⁻¹.extendDomain e := by
          ext x
          change (σ.extendDomain e).symm x = _
          rw [Equiv.symm_apply_eq]
          by_cases hx : p x
          · set d := e.symm ⟨x, hx⟩
            have hxd : x = (e d).1 := by simp [d]
            rw [hxd, Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image]
            simp
          · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx,
              Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]
        rw [hinv, Equiv.Perm.extendDomain_apply_image]
    rw [hpow, hz, ← hbc]

end Helpers

end Papers.lipics_ipec_2019_3
