module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.NumberTheory.LegendreSymbol.Stepanov
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stepanov–Weil Character Sum Bound, Quadratic-Residue Patterns, and Sárközy Size Window

This module derives an unconditional standard Lean axioms Stepanov–Weil character sum bound from
`Polynomial.stepanov_card_mul_le_of_forall_quadraticChar_eq`, deduces an explicit counting bound
for prescribed quadratic-character patterns on shifts of a finite subset of a finite field of odd
characteristic, and proves the Sárközy–Stepanov size window for additive decompositions of the
nonzero quadratic residues modulo a large prime $p$.

## Main declarations

All declarations below reside inside `namespace Papers.arxiv_1905_09134`:

* `Polynomial.abs_sum_quadraticChar_eval_le_of_not_isSquare`: for any finite field $F$ with
  $\mathrm{char}(F) \neq 2$ and any monic non-square $f \in F[X]$ with $64 (\deg f)^2 \le |F|$,
  $\left|\sum_{x \in F} \chi_F(f(x))\right| \le 8 (\deg f) \sqrt{|F|}$.
* `FiniteField.abs_card_quadraticChar_pattern_sub_le`: for any finite field $F$ with
  $\mathrm{char}(F) \neq 2$, any $T \subseteq F$ with $64 |T|^2 \le |F|$, and any sign pattern
  $\varepsilon : F \to \mathbb{Z}$ taking values in $\{1, -1\}$ on $T$,
  $\left| |\{x \in F : \forall t \in T,\ \chi_F(x + t) = \varepsilon(t)\}| - |F| / 2^{|T|} \right|
  \le 9 |T| \sqrt{|F|}$.
* `ZMod.exists_sarkozy_decomp_card_bounds`: there exists $P_0 \in \mathbb{N}$ such that for every
  prime $p \ge P_0$ and all subsets $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|A| \ge 2$,
  $|B| \ge 2$, and $A + B = \{x \in \mathbb{Z}/p\mathbb{Z} : x \neq 0 \text{ and } x \text{ is a
  square}\}$, both $|A|$ and $|B|$ lie in $[\sqrt{p} / (\log p)^3,\, \sqrt{p} (\log p)^3]$.

## Source correspondence

Corresponds to Brandon Hanson and Giorgis Petridis,
*Refined Estimates Concerning Sumsets Contained in the Roots of Unity* (arXiv:1905.09134v3),
`main.tex`:
* Corollary 1.4 (Shakan), lines 206–221 — size window on additive decompositions
  $A + B = Z_{(p-1)/2}$ (line 210, established unconditionally here with logarithmic factors via
  Stepanov's method): `Polynomial.abs_sum_quadraticChar_eval_le_of_not_isSquare`,
  `FiniteField.abs_card_quadraticChar_pattern_sub_le`,
  `ZMod.exists_sarkozy_decomp_card_bounds`.
-/

public section

namespace Papers.arxiv_1905_09134

section QuadraticCharPartition

private lemma quadraticChar_fiber_partition {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F → F) :
    let S_pos := Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = 1)
    let S_neg := Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = -1)
    let S_zero := Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = 0)
    Disjoint S_pos S_neg ∧ Disjoint (S_pos ∪ S_neg) S_zero ∧
      S_pos ∪ S_neg ∪ S_zero = Finset.univ := by
  refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩, ?_⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases quadraticChar_isQuadratic F (g x) with h | h | h <;> simp [h]

private lemma add_card_filter_quadraticChar_eq_card {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (g : F → F) :
    (Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = 1)).card +
        (Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = -1)).card +
        (Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = 0)).card =
      Fintype.card F := by
  obtain ⟨hdisj1, hdisj2, hall⟩ := quadraticChar_fiber_partition g
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
    hall, Finset.card_univ]

private lemma sum_quadraticChar_eq_sub_card {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (g : F → F) :
    ∑ x : F, quadraticChar F (g x) =
      ((Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = 1)).card : ℤ) -
        ((Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = -1)).card : ℤ) := by
  obtain ⟨hdisj1, hdisj2, hall⟩ := quadraticChar_fiber_partition g
  set S_pos := Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = 1)
  set S_neg := Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = -1)
  set S_zero := Finset.univ.filter (fun x : F ↦ quadraticChar F (g x) = 0)
  rw [← hall, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have h1 : ∑ x ∈ S_pos, quadraticChar F (g x) = (S_pos.card : ℤ) := by
    calc ∑ x ∈ S_pos, quadraticChar F (g x)
        = ∑ _x ∈ S_pos, (1 : ℤ) := Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ = (S_pos.card : ℤ) := by simp
  have h2 : ∑ x ∈ S_neg, quadraticChar F (g x) = -(S_neg.card : ℤ) := by
    calc ∑ x ∈ S_neg, quadraticChar F (g x)
        = ∑ _x ∈ S_neg, (-1 : ℤ) := Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ = -(S_neg.card : ℤ) := by simp
  have h0 : ∑ x ∈ S_zero, quadraticChar F (g x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ (Finset.mem_filter.mp hx).2
  rw [h1, h2, h0, add_zero, sub_eq_add_neg]

end QuadraticCharPartition

namespace Polynomial

open _root_.Polynomial

/-! ### Stepanov–Weil character sum bound -/

section StepanovWeil

private lemma card_filter_quadraticChar_eval_eq_zero_le_natDegree {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : F[X]} (hf0 : f ≠ 0) :
    (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 0)).card ≤ f.natDegree := by
  have hsub : Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 0) ⊆
      f.roots.toFinset := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot.def]
    exact quadraticChar_eq_zero_iff.mp hx.2
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' f))

private lemma two_mul_card_filter_quadraticChar_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    (hlarge : 64 * f.natDegree ^ 2 ≤ Fintype.card F) {ε : ℤ} (hε : ε ≠ 0) :
    2 * (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = ε)).card ≤
      Fintype.card F + 7 * f.natDegree * Nat.sqrt (Fintype.card F) := by
  have hd : 1 ≤ f.natDegree := by
    by_contra hlt
    exact hf_sq (eq_one_of_monic_natDegree_zero hf_monic (by omega) ▸ .one)
  have hodd : Odd (Fintype.card F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
  obtain ⟨E, hQE⟩ := hodd
  set Q := Fintype.card F with hQ_def
  set d := f.natDegree with hd_def
  set M := Nat.sqrt Q
  have hE_eq : (Q - 1) / 2 = E := by omega
  have hM_sq : M * M ≤ Q := Nat.sqrt_le Q
  have hQ_lt : Q < (M + 1) * (M + 1) := Nat.lt_succ_sqrt Q
  have h8d_le_M : 8 * d ≤ M := Nat.le_sqrt.mpr (by nlinarith only [hlarge])
  have hM_ge8 : 8 ≤ M := by omega
  have hME : M ≤ E := by nlinarith only [hM_sq, hM_ge8, hQE]
  have hd_lt_E : d < E := by nlinarith only [h8d_le_M, hME, hd]
  set K := E - d
  have hK_add : K + d = E := Nat.sub_add_cancel hd_lt_E.le
  have hK_pos : 1 ≤ K := by omega
  have hKdeg : 2 * (K - 1) + d < Q := by omega
  have hM_le_2K : M ≤ 2 * K := by nlinarith only [hM_sq, h8d_le_M, hM_ge8, hQE, hK_add]
  set D := 2 * K - M
  have hD_add : D + M = 2 * K := Nat.sub_add_cancel hM_le_2K
  have h3Q_le_4D : 3 * Q ≤ 4 * D := by
    nlinarith only [hQE, hK_add, hD_add, hM_sq, h8d_le_M, hM_ge8]
  have hD_pos : 0 < D := by nlinarith only [h3Q_le_4D, hlarge, hd]
  have h2Q_le_3M2 : 2 * Q ≤ 3 * (M * M) := by nlinarith only [hQ_lt, hM_ge8]
  set L := M * (M * d + K) / D + 1
  have hL_pos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hL_sub : L - 1 = M * (M * d + K) / D := Nat.add_sub_cancel _ 1
  have hLD_lt : M * (M * d + K) < L * D := by
    have hmod := Nat.mod_lt (M * (M * d + K)) hD_pos
    have hdiv := Nat.div_add_mod (M * (M * d + K)) D
    calc M * (M * d + K) = D * (M * (M * d + K) / D) + M * (M * d + K) % D := hdiv.symm
      _ < D * (M * (M * d + K) / D) + D := Nat.add_lt_add_left hmod _
      _ = L * D := by ring
  have hdim : M * (M * d + K + L) < 2 * L * K := by nlinarith only [hLD_lt, hD_add]
  have hstep := stepanov_card_mul_le_of_forall_quadraticChar_eq hchar hf_monic hf_sq
    hL_pos hK_pos (by rw [← hQ_def, hE_eq]; exact hME) hdim hKdeg hε
  rw [← hQ_def, ← hd_def, hE_eq, hL_sub] at hstep
  set S := (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = ε)).card
  have hLD_le : (M * (M * d + K) / D) * D ≤ M * (M * d + K) := Nat.div_mul_le_self _ D
  have hmul : 6 * (D * M) * (2 * S) ≤ 6 * (D * M) * (Q + 7 * d * M) := by
    have hstep' : 2 * D * (M * S) ≤
        2 * ((M * (M * d + K) / D) * D) * Q + 2 * D * E * d + 2 * D * K := by
      have hmulD := Nat.mul_le_mul_left (2 * D) hstep
      linarith
    have hLD_Q : 2 * ((M * (M * d + K) / D) * D) * Q ≤ 2 * (M * (M * d + K)) * Q :=
      Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 hLD_le)
    have h1 : 2 * D * (M * S) ≤ 2 * (M * (M * d + K)) * Q + 2 * D * E * d + 2 * D * K := by
      linarith
    have h2 : 2 * D * (M * S) ≤ D * M * Q + 2 * M * M * d * Q + M * M * Q +
        2 * D * E * d + 2 * D * K := by
      have heq : 2 * (M * (M * d + K)) * Q = D * M * Q + 2 * M * M * d * Q + M * M * Q := by
        calc 2 * (M * (M * d + K)) * Q
            = 2 * M * M * d * Q + M * (2 * K) * Q := by ring
          _ = 2 * M * M * d * Q + M * (D + M) * Q := by rw [← hD_add]
          _ = D * M * Q + 2 * M * M * d * Q + M * M * Q := by ring
      linarith
    have ht1 : 12 * M * M * d * Q ≤ 16 * D * M * M * d := by
      calc 12 * M * M * d * Q = 4 * M * M * d * (3 * Q) := by ring
        _ ≤ 4 * M * M * d * (4 * D) := Nat.mul_le_mul_left _ h3Q_le_4D
        _ = 16 * D * M * M * d := by ring
    have ht2 : 6 * M * M * Q ≤ 8 * D * M * M * d := by
      calc 6 * M * M * Q = 2 * M * M * (3 * Q) := by ring
        _ ≤ 2 * M * M * (4 * D) := Nat.mul_le_mul_left _ h3Q_le_4D
        _ = 8 * D * M * M * 1 := by ring
        _ ≤ 8 * D * M * M * d := Nat.mul_le_mul_left _ hd
    have ht3 : 12 * D * E * d ≤ 9 * D * M * M * d := by
      calc 12 * D * E * d = 3 * D * d * (2 * (2 * E)) := by ring
        _ ≤ 3 * D * d * (2 * Q) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 3 * D * d * (3 * (M * M)) := Nat.mul_le_mul_left _ h2Q_le_3M2
        _ = 9 * D * M * M * d := by ring
    have ht4 : 12 * D * K ≤ 9 * D * M * M * d := by
      calc 12 * D * K = 3 * D * (2 * (2 * K)) * 1 := by ring
        _ ≤ 3 * D * (2 * Q) * d := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hd
        _ ≤ 3 * D * (3 * (M * M)) * d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2Q_le_3M2)
        _ = 9 * D * M * M * d := by ring
    calc 6 * (D * M) * (2 * S) = 6 * (2 * D * (M * S)) := by ring
      _ ≤ 6 * (D * M * Q + 2 * M * M * d * Q + M * M * Q + 2 * D * E * d + 2 * D * K) :=
        Nat.mul_le_mul_left 6 h2
      _ = 6 * D * M * Q + 12 * M * M * d * Q + 6 * M * M * Q + 12 * D * E * d + 12 * D * K := by
        ring
      _ ≤ 6 * D * M * Q + 16 * D * M * M * d + 8 * D * M * M * d +
            9 * D * M * M * d + 9 * D * M * M * d := by linarith
      _ = 6 * (D * M) * (Q + 7 * d * M) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Over a finite field $F$ with $\mathrm{char}(F) \neq 2$, for any monic non-square polynomial
$f \in F[X]$ satisfying $64 (\deg f)^2 \le |F|$, the quadratic character sum obeys the
Stepanov--Weil bound
$\left|\sum_{x \in F} \chi_F(f(x))\right| \le 8 (\deg f) \sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    (hlarge : 64 * f.natDegree ^ 2 ≤ Fintype.card F) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      8 * (f.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
  have hd : 1 ≤ f.natDegree := by
    by_contra hlt
    exact hf_sq (eq_one_of_monic_natDegree_zero hf_monic (by omega) ▸ .one)
  have hpos := two_mul_card_filter_quadraticChar_le hchar hf_monic hf_sq hlarge (ε := 1) (by decide)
  have hneg := two_mul_card_filter_quadraticChar_le hchar hf_monic hf_sq hlarge (ε := -1)
    (by decide)
  have hpart := add_card_filter_quadraticChar_eq_card (fun x : F ↦ f.eval x)
  have hzero := card_filter_quadraticChar_eval_eq_zero_le_natDegree hf_monic.ne_zero
  set M := Nat.sqrt (Fintype.card F)
  have hM_ge1 : 1 ≤ M := Nat.le_sqrt.mpr (by nlinarith only [hlarge, hd])
  have hsum_int : |∑ x : F, quadraticChar F (f.eval x)| ≤ ((8 * f.natDegree * M : ℕ) : ℤ) := by
    rw [sum_quadraticChar_eq_sub_card (fun x : F ↦ f.eval x), abs_le]
    have hdM : f.natDegree ≤ f.natDegree * M := Nat.le_mul_of_pos_right _ (by omega)
    have h7 : 7 * f.natDegree * M = 7 * (f.natDegree * M) := by ring
    have h8 : 8 * f.natDegree * M = 8 * (f.natDegree * M) := by ring
    rw [h7] at hpos hneg
    rw [h8]
    constructor <;> omega
  have hcast : ∑ x : F, (quadraticChar F (f.eval x) : ℝ) =
      ((∑ x : F, quadraticChar F (f.eval x) : ℤ) : ℝ) := by
    simp
  rw [hcast, ← Int.cast_abs]
  have hreal_int : ((|∑ x : F, quadraticChar F (f.eval x)| : ℤ) : ℝ) ≤
      ((8 * f.natDegree * M : ℕ) : ℝ) := by exact_mod_cast hsum_int
  have hsqrt : (M : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast show M ^ 2 ≤ Fintype.card F by
      simpa [sq] using Nat.sqrt_le (Fintype.card F)
  calc ((|∑ x : F, quadraticChar F (f.eval x)| : ℤ) : ℝ)
      ≤ ((8 * f.natDegree * M : ℕ) : ℝ) := hreal_int
    _ = 8 * (f.natDegree : ℝ) * (M : ℝ) := by push_cast; ring
    _ ≤ 8 * (f.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by gcongr

end StepanovWeil

end Polynomial

namespace FiniteField

/-! ### Quadratic-residue pattern counting -/

section PatternCounting

open _root_.Polynomial

private lemma isCoprime_X_add_C_of_ne {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    IsCoprime (X + C a) (X + C b) := by
  refine ⟨C (a - b)⁻¹, -C (a - b)⁻¹, ?_⟩
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  calc C (a - b)⁻¹ * (X + C a) + -C (a - b)⁻¹ * (X + C b)
      = C (a - b)⁻¹ * C (a - b) := by rw [map_sub]; ring
    _ = C ((a - b)⁻¹ * (a - b)) := (map_mul C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private noncomputable def shiftProd {F : Type*} [Field F] (U : Finset F) : F[X] :=
  ∏ t ∈ U, (X + C t)

private lemma shiftProd_empty {F : Type*} [Field F] : shiftProd (∅ : Finset F) = 1 := by
  simp [shiftProd]

private lemma shiftProd_eval {F : Type*} [Field F] (U : Finset F) (x : F) :
    (shiftProd U).eval x = ∏ t ∈ U, (x + t) := by
  rw [shiftProd, eval_prod]
  exact Finset.prod_congr rfl fun t _ ↦ by simp

private lemma shiftProd_monic {F : Type*} [Field F] (U : Finset F) : (shiftProd U).Monic :=
  monic_prod_of_monic U _ fun t _ ↦ monic_X_add_C t

private lemma shiftProd_natDegree {F : Type*} [Field F] (U : Finset F) :
    (shiftProd U).natDegree = U.card := by
  rw [shiftProd, natDegree_prod_of_monic _ _ fun t _ ↦ monic_X_add_C t]
  simp

private lemma shiftProd_separable {F : Type*} [Field F] (U : Finset F) :
    (shiftProd U).Separable := by
  classical
  rw [shiftProd]
  induction U using Finset.induction_on with
  | empty => simp [separable_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (separable_X_add_C a).mul ih (IsCoprime.prod_right fun t ht ↦ ?_)
    exact isCoprime_X_add_C_of_ne fun heq ↦ ha (heq ▸ ht)

private lemma prod_one_add_mul_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {T : Finset F} {ε : F → ℤ} (hε : ∀ t ∈ T, ε t = 1 ∨ ε t = -1) {x : F}
    (hx : ∀ t ∈ T, x + t ≠ 0) :
    ∏ t ∈ T, (ε t * quadraticChar F (x + t) + 1) =
      if ∀ t ∈ T, quadraticChar F (x + t) = ε t then (2 : ℤ) ^ T.card else 0 := by
  split_ifs with hpat
  · calc ∏ t ∈ T, (ε t * quadraticChar F (x + t) + 1)
        = ∏ _t ∈ T, (2 : ℤ) := by
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          rw [hpat t ht]
          rcases hε t ht with h | h <;> simp [h]
      _ = (2 : ℤ) ^ T.card := by simp
  · push Not at hpat
    obtain ⟨t₀, ht₀, hne⟩ := hpat
    refine Finset.prod_eq_zero ht₀ ?_
    have hval : quadraticChar F (x + t₀) = 1 ∨ quadraticChar F (x + t₀) = -1 := by
      rcases quadraticChar_isQuadratic F (x + t₀) with h | h | h
      · exact (hx t₀ ht₀ (quadraticChar_eq_zero_iff.mp h)).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hε t₀ ht₀ with h1 | h1 <;> rcases hval with h2 | h2 <;> simp_all

private lemma card_sdiff_filter_add_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (T : Finset F) :
    (Finset.univ \ Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, x + t ≠ 0)).card = T.card := by
  have heq : Finset.univ \ Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, x + t ≠ 0) =
      T.image (fun t ↦ -t) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_forall,
      not_not, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, hxt⟩
      exact ⟨t, ht, (eq_neg_of_add_eq_zero_left hxt).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, neg_add_cancel t⟩
  rw [heq, Finset.card_image_of_injective _ neg_injective]

private lemma sum_prod_quadraticChar_pattern_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (T : Finset F) {ε : F → ℤ} (hε : ∀ t ∈ T, ε t = 1 ∨ ε t = -1) :
    (2 : ℤ) ^ T.card *
        ((Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, quadraticChar F (x + t) = ε t)).card : ℤ) =
      ((Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, x + t ≠ 0)).card : ℤ) +
        ∑ U ∈ T.powerset.erase ∅,
          (∏ t ∈ U, ε t) *
            ∑ x ∈ Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, x + t ≠ 0),
              quadraticChar F ((shiftProd U).eval x) := by
  set G := Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, x + t ≠ 0)
  set P := Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, quadraticChar F (x + t) = ε t)
  have hPG : P ⊆ G := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun t ht h0 ↦ ?_⟩
    have h1 := hx.2 t ht
    rw [h0, quadraticChar_zero] at h1
    rcases hε t ht with h | h <;> omega
  have hlhs : ∑ x ∈ G, ∏ t ∈ T, (ε t * quadraticChar F (x + t) + 1) =
      (2 : ℤ) ^ T.card * (P.card : ℤ) := by
    calc ∑ x ∈ G, ∏ t ∈ T, (ε t * quadraticChar F (x + t) + 1)
        = ∑ x ∈ G, if ∀ t ∈ T, quadraticChar F (x + t) = ε t then (2 : ℤ) ^ T.card else 0 :=
          Finset.sum_congr rfl fun x hx ↦
            prod_one_add_mul_quadraticChar hε (Finset.mem_filter.mp hx).2
      _ = ∑ _x ∈ G.filter (fun x : F ↦ ∀ t ∈ T, quadraticChar F (x + t) = ε t),
            (2 : ℤ) ^ T.card :=
          (Finset.sum_filter (s := G) _ _).symm
      _ = ∑ _x ∈ P, (2 : ℤ) ^ T.card := by
          congr 1
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨_, hx⟩ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
            fun hx ↦ ⟨hPG hx, (Finset.mem_filter.mp hx).2⟩⟩
      _ = (2 : ℤ) ^ T.card * (P.card : ℤ) := by simp [mul_comm]
  have hexpand : ∑ x ∈ G, ∏ t ∈ T, (ε t * quadraticChar F (x + t) + 1) =
      ∑ U ∈ T.powerset, (∏ t ∈ U, ε t) *
        ∑ x ∈ G, quadraticChar F ((shiftProd U).eval x) := by
    calc ∑ x ∈ G, ∏ t ∈ T, (ε t * quadraticChar F (x + t) + 1)
        = ∑ x ∈ G, ∑ U ∈ T.powerset,
            (∏ t ∈ U, (ε t * quadraticChar F (x + t))) * ∏ _t ∈ T \ U, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_add _ _ T
      _ = ∑ U ∈ T.powerset, ∑ x ∈ G,
            (∏ t ∈ U, ε t) * quadraticChar F ((shiftProd U).eval x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, shiftProd_eval, map_prod]
      _ = ∑ U ∈ T.powerset, (∏ t ∈ U, ε t) *
            ∑ x ∈ G, quadraticChar F ((shiftProd U).eval x) := by
          refine Finset.sum_congr rfl fun U _ ↦ (Finset.mul_sum _ _ _).symm
  rw [← hlhs, hexpand, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T)]
  simp [shiftProd_empty]

/-- Over a finite field $F$ with $\mathrm{char}(F) \neq 2$, for any finite subset $T \subseteq F$
with $64 |T|^2 \le |F|$ and any sign pattern $\varepsilon : F \to \mathbb{Z}$ taking values in
$\{1, -1\}$ on $T$, the number of $x \in F$ with $\chi_F(x + t) = \varepsilon(t)$ for all
$t \in T$ satisfies
$\left| |\{x \in F : \forall t \in T,\ \chi_F(x + t) = \varepsilon(t)\}| - |F| / 2^{|T|} \right|
\le 9 |T| \sqrt{|F|}$. -/
theorem abs_card_quadraticChar_pattern_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (T : Finset F) (hlarge : 64 * T.card ^ 2 ≤ Fintype.card F)
    (ε : F → ℤ) (hε : ∀ t ∈ T, ε t = 1 ∨ ε t = -1) :
    |((Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, quadraticChar F (x + t) = ε t)).card : ℝ) -
        (Fintype.card F : ℝ) / (2 : ℝ) ^ T.card| ≤
      9 * (T.card : ℝ) * Real.sqrt (Fintype.card F) := by
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · simp
  set G := Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, x + t ≠ 0)
  set P := Finset.univ.filter (fun x : F ↦ ∀ t ∈ T, quadraticChar F (x + t) = ε t)
  set q := Fintype.card F
  have hG_sdiff : (Finset.univ \ G).card = T.card := card_sdiff_filter_add_ne_zero T
  have hG_card : G.card + T.card = q := by
    rw [← hG_sdiff, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G),
      Finset.card_univ]
  let term : Finset F → ℝ := fun U ↦
    ((∏ t ∈ U, ε t : ℤ) : ℝ) * ∑ x ∈ G, (quadraticChar F ((shiftProd U).eval x) : ℝ)
  have hid := sum_prod_quadraticChar_pattern_eq T hε
  have hid_real : (2 : ℝ) ^ T.card * (P.card : ℝ) - (q : ℝ) =
      -((T.card : ℝ)) + ∑ U ∈ T.powerset.erase ∅, term U := by
    have h1 : ((2 : ℝ) ^ T.card * (P.card : ℝ)) =
        (G.card : ℝ) + ∑ U ∈ T.powerset.erase ∅, term U := by
      simpa only [term] using (by exact_mod_cast hid :
        ((2 : ℝ) ^ T.card * (P.card : ℝ)) =
          (G.card : ℝ) + ∑ U ∈ T.powerset.erase ∅,
            ((∏ t ∈ U, ε t : ℤ) : ℝ) * ∑ x ∈ G, (quadraticChar F ((shiftProd U).eval x) : ℝ))
    have hGq : (G.card : ℝ) - (q : ℝ) = -(T.card : ℝ) := by
      have hGq_nat : (G.card : ℝ) + (T.card : ℝ) = (q : ℝ) := by exact_mod_cast hG_card
      linarith
    linarith
  have hterm_le : ∀ U ∈ T.powerset.erase ∅,
      |term U| ≤ 8 * (T.card : ℝ) * Real.sqrt (q : ℝ) + (T.card : ℝ) := by
    intro U hU
    rw [Finset.mem_erase, Finset.mem_powerset] at hU
    obtain ⟨hU_ne, hUT⟩ := hU
    have hfU_monic : (shiftProd U).Monic := shiftProd_monic U
    have hfU_deg : (shiftProd U).natDegree = U.card := shiftProd_natDegree U
    have hU_pos : 1 ≤ U.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hU_ne)
    have hfU_sq : ¬ IsSquare (shiftProd U) :=
      (shiftProd_separable U).not_isSquare_of_one_le_natDegree (hfU_deg ▸ hU_pos)
    have hU_le_T : U.card ≤ T.card := Finset.card_le_card hUT
    have hfU_large : 64 * (shiftProd U).natDegree ^ 2 ≤ Fintype.card F := by
      rw [hfU_deg]
      exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hU_le_T 2)).trans hlarge
    have hweil :=
      Papers.arxiv_1905_09134.Polynomial.abs_sum_quadraticChar_eval_le_of_not_isSquare
        hchar hfU_monic hfU_sq hfU_large
    rw [hfU_deg] at hweil
    have hprod_abs : |((∏ t ∈ U, ε t : ℤ) : ℝ)| = 1 := by
      have h1 : |∏ t ∈ U, ε t| = 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_eq_one fun t ht ↦ ?_
        rcases hε t (hUT ht) with h | h <;> simp [h]
      rw [← Int.cast_abs, h1, Int.cast_one]
    have hsplit : ∑ x ∈ G, (quadraticChar F ((shiftProd U).eval x) : ℝ) =
        (∑ x : F, (quadraticChar F ((shiftProd U).eval x) : ℝ)) -
          ∑ x ∈ Finset.univ \ G, (quadraticChar F ((shiftProd U).eval x) : ℝ) := by
      have hadd := Finset.sum_sdiff (f := fun x : F ↦ (quadraticChar F ((shiftProd U).eval x) : ℝ))
        (Finset.subset_univ G)
      linarith
    have hsdiff_le :
        |∑ x ∈ Finset.univ \ G, (quadraticChar F ((shiftProd U).eval x) : ℝ)| ≤ (T.card : ℝ) := by
      calc |∑ x ∈ Finset.univ \ G, (quadraticChar F ((shiftProd U).eval x) : ℝ)|
          ≤ ∑ x ∈ Finset.univ \ G, |(quadraticChar F ((shiftProd U).eval x) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ Finset.univ \ G, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rcases quadraticChar_isQuadratic F ((shiftProd U).eval x) with h | h | h <;> simp [h]
        _ = (T.card : ℝ) := by simp [hG_sdiff]
    change |((∏ t ∈ U, ε t : ℤ) : ℝ) * ∑ x ∈ G, (quadraticChar F ((shiftProd U).eval x) : ℝ)| ≤ _
    rw [abs_mul, hprod_abs, one_mul, hsplit]
    have hU_real : (U.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hU_le_T
    have htr := abs_sub (∑ x : F, (quadraticChar F ((shiftProd U).eval x) : ℝ))
      (∑ x ∈ Finset.univ \ G, (quadraticChar F ((shiftProd U).eval x) : ℝ))
    have hsqrt_nonneg : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
    nlinarith only [htr, hweil, hsdiff_le, hU_real, hsqrt_nonneg]
  have hsum_abs : |(2 : ℝ) ^ T.card * (P.card : ℝ) - (q : ℝ)| ≤
      (2 : ℝ) ^ T.card * (9 * (T.card : ℝ) * Real.sqrt (q : ℝ)) := by
    rw [hid_real]
    set S_err : ℝ := ∑ U ∈ T.powerset.erase ∅, term U
    have hcard_erase : (T.powerset.erase ∅).card = 2 ^ T.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset T), Finset.card_powerset]
    have h1 : |-(T.card : ℝ) + S_err| ≤ |-(T.card : ℝ)| + |S_err| := abs_add_le _ _
    have h2 : |S_err| ≤
        ((T.powerset.erase ∅).card : ℝ) * (8 * (T.card : ℝ) * Real.sqrt (q : ℝ) + (T.card : ℝ)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
        calc ∑ U ∈ T.powerset.erase ∅, |term U|
            ≤ ∑ _U ∈ T.powerset.erase ∅,
                (8 * (T.card : ℝ) * Real.sqrt (q : ℝ) + (T.card : ℝ)) :=
              Finset.sum_le_sum hterm_le
          _ = ((T.powerset.erase ∅).card : ℝ) *
                (8 * (T.card : ℝ) * Real.sqrt (q : ℝ) + (T.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_ge1 : 1 ≤ 2 ^ T.card := Nat.one_le_pow _ _ (by decide)
    have hcard_real : ((T.powerset.erase ∅).card : ℝ) = (2 : ℝ) ^ T.card - 1 := by
      rw [hcard_erase, Nat.cast_sub hpow_ge1]
      simp
    have hT_pos : 1 ≤ T.card := Finset.one_le_card.mpr hT_ne
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast show 1 ≤ q by nlinarith only [hlarge, hT_pos]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hq_ge1
    have hT_nonneg : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
    have hT_le : (T.card : ℝ) ≤ (T.card : ℝ) * Real.sqrt (q : ℝ) :=
      le_mul_of_one_le_right hT_nonneg hsqrt_ge1
    rw [abs_neg, abs_of_nonneg hT_nonneg] at h1
    rw [hcard_real] at h2
    calc |-(T.card : ℝ) + S_err|
        ≤ (T.card : ℝ) + |S_err| := h1
      _ ≤ (T.card : ℝ) + ((2 : ℝ) ^ T.card - 1) *
            (8 * (T.card : ℝ) * Real.sqrt (q : ℝ) + (T.card : ℝ)) := by linarith
      _ = (2 : ℝ) ^ T.card * (8 * (T.card : ℝ) * Real.sqrt (q : ℝ) + (T.card : ℝ)) -
            8 * (T.card : ℝ) * Real.sqrt (q : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ T.card * (8 * (T.card : ℝ) * Real.sqrt (q : ℝ) + (T.card : ℝ)) := by
            have : 0 ≤ 8 * (T.card : ℝ) * Real.sqrt (q : ℝ) := by positivity
            linarith
      _ ≤ (2 : ℝ) ^ T.card * (9 * (T.card : ℝ) * Real.sqrt (q : ℝ)) := by
            gcongr
            linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ T.card := by positivity
  have hdiv : |(P.card : ℝ) - (q : ℝ) / (2 : ℝ) ^ T.card| =
      |(2 : ℝ) ^ T.card * (P.card : ℝ) - (q : ℝ)| / (2 : ℝ) ^ T.card := by
    calc |(P.card : ℝ) - (q : ℝ) / (2 : ℝ) ^ T.card|
        = |((2 : ℝ) ^ T.card * (P.card : ℝ) - (q : ℝ)) / (2 : ℝ) ^ T.card| := by
            congr 1
            field_simp [hpow_pos.ne']
      _ = |(2 : ℝ) ^ T.card * (P.card : ℝ) - (q : ℝ)| / |(2 : ℝ) ^ T.card| := abs_div _ _
      _ = |(2 : ℝ) ^ T.card * (P.card : ℝ) - (q : ℝ)| / (2 : ℝ) ^ T.card := by
            rw [abs_of_pos hpow_pos]
  rw [hdiv, div_le_iff₀ hpow_pos]
  linarith

end PatternCounting

end FiniteField

namespace ZMod

/-! ### Sárközy–Stepanov size window for additive decompositions of quadratic residues -/

section SarkozyWindow

private lemma log_two_bounds : (1 : ℝ) / 2 < Real.log 2 ∧ Real.log 2 < 1 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma card_filter_ne_zero_and_isSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x)).card = (p - 1) / 2 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hsum0 : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := quadraticChar_sum_zero hchar
  have hpart := add_card_filter_quadraticChar_eq_card (id : ZMod p → ZMod p)
  have hsum_eq := sum_quadraticChar_eq_sub_card (id : ZMod p → ZMod p)
  rw [ZMod.card] at hpart
  have hzero_eq : Finset.univ.filter (fun x : ZMod p ↦ quadraticChar (ZMod p) x = 0) = {0} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton, quadraticChar_eq_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩
  have hzero_card :
      (Finset.univ.filter (fun x : ZMod p ↦ quadraticChar (ZMod p) x = 0)).card = 1 := by
    rw [hzero_eq, Finset.card_singleton]
  have hS_eq : Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x) =
      Finset.univ.filter (fun x : ZMod p ↦ quadraticChar (ZMod p) x = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact ⟨fun ⟨_, hsq⟩ ↦ (quadraticChar_one_iff_isSquare hx).mpr hsq,
        fun h ↦ ⟨hx, (quadraticChar_one_iff_isSquare hx).mp h⟩⟩
  rw [hS_eq]
  simp only [id_eq] at hpart hsum_eq
  omega

private lemma sarkozy_param_bounds {p : ℕ} (hp_log : 1000 ≤ Real.log (p : ℝ)) :
    let r : ℝ := Real.log (p : ℝ) / (2 * Real.log 2) -
      2 * Real.log (Real.log (p : ℝ)) / Real.log 2
    let k₀ : ℕ := ⌊r⌋₊
    3 ≤ p ∧
      64 * k₀ ^ 2 ≤ p ∧
      9 * (k₀ : ℝ) * Real.sqrt (p : ℝ) < (p : ℝ) / (2 : ℝ) ^ k₀ ∧
      (p : ℝ) / (2 : ℝ) ^ k₀ + 9 * (k₀ : ℝ) * Real.sqrt (p : ℝ) ≤
        Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 / 3 := by
  intro r k₀
  set L : ℝ := Real.log (p : ℝ)
  have hL_pos : 0 < L := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    by_contra hle
    push Not at hle
    have hp0 : (p : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg p)
    have hL0 : L = 0 := by simp [L, hp0]
    linarith
  have hp_exp : Real.exp L = (p : ℝ) := Real.exp_log hp_pos
  have hexp_cub : 1 + L + L ^ 2 / 2 + L ^ 3 / 6 ≤ (p : ℝ) := by
    have h4 := Real.sum_le_exp_of_nonneg hL_pos.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h4
    rw [hp_exp] at h4
    linarith
  have hp_ge3 : 3 ≤ p := by
    have : (3 : ℝ) ≤ (p : ℝ) := by nlinarith only [hexp_cub, hp_log]
    exact_mod_cast this
  obtain ⟨hlog2_gt, hlog2_lt⟩ := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogL_le : Real.log L ≤ L / 16 + 3 := by
    have hdiv : Real.log (L / 16) ≤ L / 16 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [Real.log_div hL_pos.ne' (by norm_num), h16] at hdiv
    linarith
  have hr_ge2 : 2 ≤ r := by
    have h1 : 2 * Real.log 2 * 2 ≤ L - 4 * Real.log L := by linarith
    have h2 : r = (L - 4 * Real.log L) / (2 * Real.log 2) := by
      simp only [r, L]
      field_simp [hlog2_pos.ne']
      ring
    rw [h2, le_div_iff₀ (by positivity)]
    linarith
  have hk0_le_r : (k₀ : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hr_lt_k0 : r - 1 < (k₀ : ℝ) := by
    have := Nat.lt_floor_add_one r
    linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hk0_le_L : (k₀ : ℝ) ≤ L := by
    have hr_le : r ≤ L / (2 * Real.log 2) := by
      have hpos : 0 < 2 * Real.log L / Real.log 2 := by positivity
      linarith
    have hdiv_le : L / (2 * Real.log 2) ≤ L := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hL_pos, hlog2_gt]
    linarith
  have h64 : 64 * k₀ ^ 2 ≤ p := by
    have hk0_nonneg : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg _
    have hreal : (64 * (k₀ : ℝ) ^ 2) ≤ (p : ℝ) := by
      nlinarith only [hexp_cub, hp_log, hk0_le_L, hk0_nonneg]
    exact_mod_cast hreal
  have hpow_eq : (2 : ℝ) ^ k₀ = Real.exp ((k₀ : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp_half : Real.exp (L / 2) = Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (Real.exp_nonneg (L / 2)), ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (L / 2) = L := by ring
    rw [this, hp_exp]
  have hexp_r : Real.exp (r * Real.log 2) = Real.sqrt (p : ℝ) / L ^ 2 := by
    have hmul : r * Real.log 2 = L / 2 - 2 * Real.log L := by
      simp only [r, L]
      field_simp [hlog2_pos.ne']
    rw [hmul, Real.exp_sub, hexp_half]
    have hsq : Real.exp (2 * Real.log L) = L ^ 2 := by
      have : (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L := by norm_num
      rw [this, Real.exp_nat_mul, Real.exp_log hL_pos]
    rw [hsq]
  have hpow_le : (2 : ℝ) ^ k₀ ≤ Real.sqrt (p : ℝ) / L ^ 2 := by
    rw [hpow_eq, ← hexp_r]
    exact Real.exp_le_exp.mpr (by nlinarith only [hk0_le_r, hlog2_pos])
  have hpow_gt : Real.sqrt (p : ℝ) / (2 * L ^ 2) < (2 : ℝ) ^ k₀ := by
    have h1 : (r - 1) * Real.log 2 < (k₀ : ℝ) * Real.log 2 := by
      nlinarith only [hr_lt_k0, hlog2_pos]
    have h2 : Real.exp ((r - 1) * Real.log 2) = Real.sqrt (p : ℝ) / (2 * L ^ 2) := by
      rw [sub_mul, one_mul, Real.exp_sub, hexp_r, Real.exp_log (by norm_num), div_div, mul_comm 2]
    rw [hpow_eq, ← h2]
    exact Real.exp_lt_exp.mpr h1
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
  have hdiv_ge : Real.sqrt (p : ℝ) * L ^ 2 ≤ (p : ℝ) / (2 : ℝ) ^ k₀ := by
    rw [le_div_iff₀ hpow_pos]
    calc Real.sqrt (p : ℝ) * L ^ 2 * (2 : ℝ) ^ k₀
        ≤ Real.sqrt (p : ℝ) * L ^ 2 * (Real.sqrt (p : ℝ) / L ^ 2) := by gcongr
      _ = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) := by field_simp [hL_pos.ne']
      _ = (p : ℝ) := hsqrt_sq
  have hdiv_lt : (p : ℝ) / (2 : ℝ) ^ k₀ < 2 * Real.sqrt (p : ℝ) * L ^ 2 := by
    rw [div_lt_iff₀ hpow_pos]
    calc (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) := hsqrt_sq.symm
      _ = 2 * Real.sqrt (p : ℝ) * L ^ 2 * (Real.sqrt (p : ℝ) / (2 * L ^ 2)) := by
          field_simp [hL_pos.ne']
      _ < 2 * Real.sqrt (p : ℝ) * L ^ 2 * (2 : ℝ) ^ k₀ :=
          mul_lt_mul_of_pos_left hpow_gt (by positivity)
  have hstrict : 9 * (k₀ : ℝ) * Real.sqrt (p : ℝ) < (p : ℝ) / (2 : ℝ) ^ k₀ := by
    have hcoeff : 9 * (k₀ : ℝ) < L ^ 2 := by nlinarith only [hk0_le_L, hp_log]
    calc 9 * (k₀ : ℝ) * Real.sqrt (p : ℝ)
        < L ^ 2 * Real.sqrt (p : ℝ) := mul_lt_mul_of_pos_right hcoeff hsqrt_pos
      _ = Real.sqrt (p : ℝ) * L ^ 2 := mul_comm _ _
      _ ≤ (p : ℝ) / (2 : ℝ) ^ k₀ := hdiv_ge
  have hupper : (p : ℝ) / (2 : ℝ) ^ k₀ + 9 * (k₀ : ℝ) * Real.sqrt (p : ℝ) ≤
      Real.sqrt (p : ℝ) * L ^ 3 / 3 := by
    have hcoeff : 2 * L ^ 2 + 9 * (k₀ : ℝ) ≤ L ^ 3 / 3 := by nlinarith only [hk0_le_L, hp_log]
    have hmul := mul_le_mul_of_nonneg_left hcoeff hsqrt_pos.le
    linarith
  exact ⟨hp_ge3, h64, hstrict, hupper⟩

private lemma card_second_le_of_sarkozy_decomp {p : ℕ} [Fact p.Prime]
    (hp_log : 1000 ≤ Real.log (p : ℝ)) {A B : Finset (ZMod p)} (hA2 : 2 ≤ A.card)
    (hAB : ∀ x : ZMod p, (∃ a ∈ A, ∃ b ∈ B, a + b = x) ↔ x ≠ 0 ∧ IsSquare x) :
    (B.card : ℝ) ≤ Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 / 3 := by
  set r : ℝ := Real.log (p : ℝ) / (2 * Real.log 2) -
    2 * Real.log (Real.log (p : ℝ)) / Real.log 2
  set k₀ : ℕ := ⌊r⌋₊
  obtain ⟨hp_ge3, h64, hstrict, hupper⟩ := sarkozy_param_bounds hp_log
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hcard_p : Fintype.card (ZMod p) = p := ZMod.card p
  have hchi_iff : ∀ x : ZMod p, quadraticChar (ZMod p) x = 1 ↔ x ≠ 0 ∧ IsSquare x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact ⟨fun h ↦ ⟨hx, (quadraticChar_one_iff_isSquare hx).mp h⟩,
        fun ⟨_, hsq⟩ ↦ (quadraticChar_one_iff_isSquare hx).mpr hsq⟩
  have hk0_le_A : k₀ ≤ A.card := by
    by_contra hlt
    push Not at hlt
    have hex_diff : ∀ a : ZMod p, a ∈ A → ∃ d : ZMod p, d ≠ 0 ∧ a + d ∈ A := fun a ha ↦ by
      have herase : 1 ≤ (A.erase a).card := by
        rw [Finset.card_erase_of_mem ha]
        omega
      obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a).card)
      rw [Finset.mem_erase] at ha'
      exact ⟨a' - a, sub_ne_zero.mpr ha'.1, by simpa using ha'.2⟩
    let d_fn : ZMod p → ZMod p := fun a ↦
      if ha : a ∈ A then (hex_diff a ha).choose else 0
    have hd_spec : ∀ a ∈ A, d_fn a ≠ 0 ∧ a + d_fn a ∈ A := fun a ha ↦ by
      simp only [d_fn, ha, ↓reduceDIte]
      exact (hex_diff a ha).choose_spec
    set D₀ : Finset (ZMod p) := A.image d_fn
    set T : Finset (ZMod p) := insert 0 D₀
    have hT_card : T.card ≤ k₀ := by
      have h1 : T.card ≤ D₀.card + 1 := Finset.card_insert_le 0 D₀
      have h2 : D₀.card ≤ A.card := Finset.card_image_le
      omega
    have hT_large : 64 * T.card ^ 2 ≤ Fintype.card (ZMod p) := by
      rw [hcard_p]
      exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hT_card 2)).trans h64
    let ε : ZMod p → ℤ := fun t ↦ if t = 0 then 1 else -1
    have hε : ∀ t ∈ T, ε t = 1 ∨ ε t = -1 := fun t _ ↦ by
      by_cases ht : t = 0 <;> simp [ε, ht]
    have hpat := FiniteField.abs_card_quadraticChar_pattern_sub_le hchar T hT_large ε hε
    rw [hcard_p] at hpat
    set P := Finset.univ.filter (fun x : ZMod p ↦ ∀ t ∈ T, quadraticChar (ZMod p) (x + t) = ε t)
    have hpow_le : (2 : ℝ) ^ T.card ≤ (2 : ℝ) ^ k₀ :=
      pow_le_pow_right₀ (by norm_num) hT_card
    have hdiv_le : (p : ℝ) / (2 : ℝ) ^ k₀ ≤ (p : ℝ) / (2 : ℝ) ^ T.card :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by positivity) hpow_le
    have hT_real : (T.card : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hT_card
    have hsqrt_nonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
      have hlow := (abs_le.mp hpat).1
      nlinarith only [hlow, hdiv_le, hstrict, hT_real, hsqrt_nonneg]
    have hP_ne : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hP_pos)
    obtain ⟨x, hxP⟩ := hP_ne
    have hx_pat := (Finset.mem_filter.mp hxP).2
    have hx0 : quadraticChar (ZMod p) x = 1 := by
      have h := hx_pat 0 (Finset.mem_insert_self 0 D₀)
      simpa [ε] using h
    obtain ⟨a, haA, b, hbB, hab⟩ := (hAB x).mpr ((hchi_iff x).mp hx0)
    obtain ⟨hd_ne, had_mem⟩ := hd_spec a haA
    have hd_mem_T : d_fn a ∈ T :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem d_fn haA)
    have hx_neg : quadraticChar (ZMod p) (x + d_fn a) = -1 := by
      have h := hx_pat (d_fn a) hd_mem_T
      simpa [ε, hd_ne] using h
    have hx_pos : quadraticChar (ZMod p) (x + d_fn a) = 1 := by
      refine (hchi_iff (x + d_fn a)).mpr ((hAB (x + d_fn a)).mp ⟨a + d_fn a, had_mem, b, hbB, ?_⟩)
      rw [← hab]
      ring
    omega
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hk0_le_A
  have hA'_large : 64 * A'.card ^ 2 ≤ Fintype.card (ZMod p) := by
    rw [hcard_p, hA'card]
    exact h64
  have hpat := FiniteField.abs_card_quadraticChar_pattern_sub_le hchar A' hA'_large
    (fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl)
  rw [hcard_p, hA'card] at hpat
  set P := Finset.univ.filter (fun x : ZMod p ↦ ∀ t ∈ A', quadraticChar (ZMod p) (x + t) = 1)
  have hBP : B ⊆ P := fun b hb ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a ha ↦ (hchi_iff (b + a)).mpr ?_⟩
    exact (hAB (b + a)).mp ⟨a, hA'sub ha, b, hb, add_comm a b⟩
  have hB_le_P : (B.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_le_card hBP
  have hP_le := (abs_le.mp hpat).2
  linarith

/-- There exists an explicit threshold $P_0 \in \mathbb{N}$ such that for every prime
$p \ge P_0$ and all subsets $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|A| \ge 2$, $|B| \ge 2$,
and $A + B = \{x \in \mathbb{Z}/p\mathbb{Z} : x \neq 0 \text{ and } x \text{ is a square}\}$,
both $|A|$ and $|B|$ lie in the window $[\sqrt{p} / (\log p)^3,\, \sqrt{p} (\log p)^3]$. -/
theorem exists_sarkozy_decomp_card_bounds :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      ∀ (A B : Finset (ZMod p)), 2 ≤ A.card → 2 ≤ B.card →
        (∀ x : ZMod p, (∃ a ∈ A, ∃ b ∈ B, a + b = x) ↔ x ≠ 0 ∧ IsSquare x) →
        Real.sqrt p / (Real.log p) ^ 3 ≤ (A.card : ℝ) ∧
          (A.card : ℝ) ≤ Real.sqrt p * (Real.log p) ^ 3 ∧
        Real.sqrt p / (Real.log p) ^ 3 ≤ (B.card : ℝ) ∧
          (B.card : ℝ) ≤ Real.sqrt p * (Real.log p) ^ 3 := by
  refine ⟨Nat.ceil (Real.exp 1000), fun p _ hp_ge A B hA2 hB2 hAB ↦ ?_⟩
  have hexp_le : Real.exp 1000 ≤ (p : ℝ) :=
    (Nat.le_ceil (Real.exp 1000)).trans (by exact_mod_cast hp_ge)
  have hp_pos : (0 : ℝ) < (p : ℝ) := (Real.exp_pos 1000).trans_le hexp_le
  have hp_log : 1000 ≤ Real.log (p : ℝ) := (Real.le_log_iff_exp_le hp_pos).mpr hexp_le
  have hB_le : (B.card : ℝ) ≤ Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 / 3 :=
    card_second_le_of_sarkozy_decomp hp_log hA2 hAB
  have hBA : ∀ x : ZMod p, (∃ b ∈ B, ∃ a ∈ A, b + a = x) ↔ x ≠ 0 ∧ IsSquare x := fun x ↦ by
    rw [← hAB x]
    exact ⟨fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, by rw [add_comm, h]⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [add_comm, h]⟩⟩
  have hA_le : (A.card : ℝ) ≤ Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 / 3 :=
    card_second_le_of_sarkozy_decomp hp_log hB2 hBA
  have hp_ge3 : 3 ≤ p := (sarkozy_param_bounds hp_log).1
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  set Q_set := Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x)
  have hQ_sub : Q_set ⊆ (A ×ˢ B).image (fun ab ↦ ab.1 + ab.2) := fun x hx ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := (hAB x).mpr (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
  have hQ_le_mul : (p - 1) / 2 ≤ A.card * B.card := by
    rw [← card_filter_ne_zero_and_isSquare (p := p) (by omega)]
    calc Q_set.card
        ≤ ((A ×ˢ B).image (fun ab ↦ ab.1 + ab.2)).card := Finset.card_le_card hQ_sub
      _ ≤ (A ×ˢ B).card := Finset.card_image_le
      _ = A.card * B.card := Finset.card_product A B
  have hp_div3 : (p : ℝ) / 3 ≤ (((p - 1) / 2 : ℕ) : ℝ) := by
    obtain ⟨m, hm⟩ := hodd
    have hdiv : (p - 1) / 2 = m := by omega
    have hm1 : 1 ≤ m := by omega
    rw [hdiv]
    have : (p : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast show p ≤ 3 * m by omega
    linarith
  have hprod_ge : (p : ℝ) / 3 ≤ (A.card : ℝ) * (B.card : ℝ) :=
    hp_div3.trans (by exact_mod_cast hQ_le_mul)
  have hL_pos : 0 < Real.log (p : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  have hA_nonneg : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hB_nonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have hA_ge : Real.sqrt (p : ℝ) / (Real.log (p : ℝ)) ^ 3 ≤ (A.card : ℝ) := by
    rw [div_le_iff₀ (pow_pos hL_pos 3)]
    have hmul : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) ≤
        Real.sqrt (p : ℝ) * ((A.card : ℝ) * (Real.log (p : ℝ)) ^ 3) := by
      have h1 : (p : ℝ) / 3 ≤ (A.card : ℝ) * (Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 / 3) :=
        hprod_ge.trans (mul_le_mul_of_nonneg_left hB_le hA_nonneg)
      linarith [hsqrt_sq]
    exact le_of_mul_le_mul_left hmul hsqrt_pos
  have hB_ge : Real.sqrt (p : ℝ) / (Real.log (p : ℝ)) ^ 3 ≤ (B.card : ℝ) := by
    rw [div_le_iff₀ (pow_pos hL_pos 3)]
    have hmul : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) ≤
        Real.sqrt (p : ℝ) * ((B.card : ℝ) * (Real.log (p : ℝ)) ^ 3) := by
      have h1 : (p : ℝ) / 3 ≤ (Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 3 / 3) * (B.card : ℝ) :=
        hprod_ge.trans (mul_le_mul_of_nonneg_right hA_le hB_nonneg)
      linarith [hsqrt_sq]
    exact le_of_mul_le_mul_left hmul hsqrt_pos
  refine ⟨hA_ge, ?_, hB_ge, ?_⟩ <;> nlinarith [hA_le, hB_le, hsqrt_pos, pow_pos hL_pos 3]

end SarkozyWindow

end ZMod

/-! ### Concrete non-vacuity witnesses -/

open scoped _root_.Polynomial in
/-- Concrete non-vacuity witnesses on `ZMod 67`: `f = X` satisfies all hypotheses of
`Polynomial.abs_sum_quadraticChar_eval_le_of_not_isSquare` (`64 * 1 ^ 2 = 64 ≤ 67`), and
`T = {0}`, `ε = fun _ ↦ 1` satisfy all hypotheses of
`FiniteField.abs_card_quadraticChar_pattern_sub_le`. -/
example :
    have : Fact (Nat.Prime 67) := ⟨by decide⟩
    (|∑ x : ZMod 67, (quadraticChar (ZMod 67) ((_root_.Polynomial.X : (ZMod 67)[X]).eval x) : ℝ)| ≤
      8 * ((_root_.Polynomial.X : (ZMod 67)[X]).natDegree : ℝ) *
        Real.sqrt (Fintype.card (ZMod 67))) ∧
    (|((Finset.univ.filter (fun x : ZMod 67 ↦
        ∀ t ∈ ({0} : Finset (ZMod 67)), quadraticChar (ZMod 67) (x + t) = 1)).card : ℝ) -
      (Fintype.card (ZMod 67) : ℝ) / (2 : ℝ) ^ ({0} : Finset (ZMod 67)).card| ≤
      9 * (({0} : Finset (ZMod 67)).card : ℝ) * Real.sqrt (Fintype.card (ZMod 67))) := by
  have : Fact (Nat.Prime 67) := ⟨by decide⟩
  have hchar : ringChar (ZMod 67) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  refine ⟨?_, ?_⟩
  · exact Polynomial.abs_sum_quadraticChar_eval_le_of_not_isSquare hchar _root_.Polynomial.monic_X
      (_root_.Polynomial.not_isSquare_of_odd_natDegree
        (by rw [_root_.Polynomial.natDegree_X]; exact odd_one))
      (by rw [_root_.Polynomial.natDegree_X, ZMod.card]; decide)
  · exact FiniteField.abs_card_quadraticChar_pattern_sub_le hchar {0}
      (by rw [Finset.card_singleton, ZMod.card]; decide) (fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl)

end Papers.arxiv_1905_09134
