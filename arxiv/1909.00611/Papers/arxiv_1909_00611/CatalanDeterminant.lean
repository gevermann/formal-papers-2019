module

public import Papers.arxiv_1909_00611.DyckPaths
public import Papers.arxiv_1909_00611.Hessenberg

import Mathlib.Data.Int.Interval

/-!
# Catalan Determinant Identity, Ming Antu's Recurrence, and Bounded Lattice Paths

This module formalizes the combinatorial determinant proof of the Catalan determinant identity and
Ming Antu's recurrence formula from Jishe Feng, Cunqin Shi, and Huani Zhao, *Two deformed Pascal's
triangles and its new properties* (`arXiv:1909.00611`, submitted 2019-09-02, revised 2020-09-26;
`main.tex`, Sections 1–3).

## Main declarations

- `Papers.arxiv_1909_00611.krattenthalerMatrix`,
  `Papers.arxiv_1909_00611.krattenthalerMatrix_add_const`: the $n \times n$ Krattenthaler
  path-counting matrix $\bigl(\binom{a_i - b_j + 1}{j - i + 1}\bigr)_{0 \le i, j < n}$ and its
  invariance under uniform vertical translation $(a, b) \mapsto (a + c, b + c)$.
- `Papers.arxiv_1909_00611.card_boundedLatticePath_eq_det`: Krattenthaler's bounded lattice path
  determinant theorem for monotone integer bounds $b \le a$, proved by an elementary inductive
  reduction on the upper profile via elementary row operations and last-column Laplace expansion.
- `Papers.arxiv_1909_00611.krattenthalerMatrix_dyck`,
  `Papers.arxiv_1909_00611.catalan_eq_deformedPascalMinor_of_pos`,
  `Papers.arxiv_1909_00611.catalan_eq_deformedPascalMinor`,
  `Papers.arxiv_1909_00611.catalan_eq_det_deformedPascalMatrix`: specialization to $a_i = i$ and
  $b_j = 0$, yielding the Catalan determinant identity $C_n = A_n = \det A_n$.
- `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence`,
  `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_of_pos`,
  `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_Icc_pred`,
  `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_half`: Ming Antu's recurrence formula for
  Catalan numbers derived from the normalized upper Hessenberg expansion of $A_n$.
- Concrete intended-domain evaluations and non-Dyck lattice path checks
  (`Papers.arxiv_1909_00611.card_boundedLatticePath_two_step_example`,
  `Papers.arxiv_1909_00611.ming_antu_recurrence_four`,
  `Papers.arxiv_1909_00611.ming_antu_recurrence_five`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1909.00611`, revised 2020-09-26):
- Section 2, Theorem 3, lines 208–219 (Krattenthaler's bounded lattice path determinant formula):
  `Papers.arxiv_1909_00611.krattenthalerMatrix`,
  `Papers.arxiv_1909_00611.card_boundedLatticePath_eq_det`.
- Section 1, Theorem 1, Eq. (2) (lines 123–138) and Section 3 (lines 223–229):
  `Papers.arxiv_1909_00611.krattenthalerMatrix_dyck`,
  `Papers.arxiv_1909_00611.catalan_eq_deformedPascalMinor_of_pos`,
  `Papers.arxiv_1909_00611.catalan_eq_deformedPascalMinor`,
  `Papers.arxiv_1909_00611.catalan_eq_det_deformedPascalMatrix`.
- Section 1, Theorem 2, Eq. (3) (lines 140–150) and Section 3 (lines 230–240):
  `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence`,
  `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_of_pos`,
  `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_Icc_pred`,
  `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_half`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for full convention and source notes:
- Section 2, Theorem 3 (lines 208–218) uses `1`-based indices $1 \le i, j \le n$, whereas our
  formalization uses `0`-based `Fin n` (`a, b : Fin n → ℤ`), preserving
  $(j + 1) - (i + 1) + 1 = j - i + 1$ in the lower binomial entry and assigning `0` via `intBinom`
  whenever $a_i - b_j + 1 < 0$, $j - i + 1 < 0$, or $a_i - b_j + 1 < j - i + 1$.
- Section 3 (lines 224–227) specializes $n$-step Dyck paths with length-$n$ upper profile
  $(0, 1, \dots, n - 1)$ (`Papers.arxiv_1909_00611.dyckLatticePathEquivBounded`).
- Section 3 (lines 233–237) derives Theorem 2, Eq. (3) with summand
  $(-1)^{j - 1} A_{n - j} \binom{n - j + 1}{j}$ and $|A_0| = 1$ (which enters via $j = n$ at
  $n = 1$ and vanishes for $n > 1$ because $\binom{1}{n} = 0$).
-/

@[expose] public section

namespace Papers.arxiv_1909_00611

/-! ### 1. Krattenthaler's Bounded Lattice Path Matrix and Determinant Theorem -/

section Krattenthaler

/-- The $n \times n$ Krattenthaler path-counting matrix associated to upper and lower step-height
bounds `a b : Fin n → ℤ`, with $(i, j)$-entry $\binom{a_i - b_j + 1}{j - i + 1}$. -/
def krattenthalerMatrix {n : ℕ} (a b : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j : Fin n ↦ intBinom (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1)

/-- Definitional unfolding of `krattenthalerMatrix`. -/
theorem krattenthalerMatrix_def {n : ℕ} (a b : Fin n → ℤ) :
    krattenthalerMatrix a b =
      Matrix.of fun i j : Fin n ↦ intBinom (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1) :=
  rfl

@[simp, grind =]
theorem krattenthalerMatrix_apply {n : ℕ} (a b : Fin n → ℤ) (i j : Fin n) :
    krattenthalerMatrix a b i j = intBinom (a i - b j + 1) ((j : ℤ) - (i : ℤ) + 1) :=
  rfl

/-- Uniform vertical translation of both bounding profiles `(a, b)` leaves `krattenthalerMatrix`
unchanged. -/
@[simp]
theorem krattenthalerMatrix_add_const {n : ℕ} (a b : Fin n → ℤ) (c : ℤ) :
    krattenthalerMatrix (fun i ↦ a i + c) (fun i ↦ b i + c) = krattenthalerMatrix a b := by
  ext i j
  simp only [krattenthalerMatrix_apply]
  congr 1
  omega

private theorem intBinom_one_right_of_nonneg {m : ℤ} (hm : 0 ≤ m) : intBinom m 1 = m := by
  lift m to ℕ using hm
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  rw [h1, intBinom_natCast_natCast, Nat.choose_one_right]

private lemma finite_monotone_bounded {n : ℕ} (a b : Fin n → ℤ) :
    Finite {y : Fin n → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} := by
  have hfin : ∀ i : Fin n, Finite (Set.Icc (b i) (a i)) :=
    fun i ↦ (Set.finite_Icc (b i) (a i)).to_subtype
  let f : {y : Fin n → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} →
      ∀ i : Fin n, Set.Icc (b i) (a i) :=
    fun y i ↦ ⟨y.1 i, Set.mem_Icc.mpr (y.2.2 i)⟩
  refine Finite.of_injective f fun x y hxy ↦ ?_
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun hxy i)

private lemma krattenthalerMatrix_submatrix_castSucc {m : ℕ} (a b : Fin (m + 1) → ℤ) :
    (krattenthalerMatrix a b).submatrix Fin.castSucc Fin.castSucc =
      krattenthalerMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
  ext i j
  simp only [Matrix.submatrix_apply, krattenthalerMatrix_apply, Function.comp_apply,
    Fin.val_castSucc]

private lemma det_krattenthalerMatrix_eq_of_last_eq {m : ℕ} {a b : Fin (m + 1) → ℤ}
    (ha : Monotone a) (heq : a (Fin.last m) = b (Fin.last m)) :
    (krattenthalerMatrix a b).det =
      (krattenthalerMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := by
  rw [Matrix.det_succ_column _ (Fin.last m), Fin.sum_univ_castSucc]
  have hzero :
      (∑ i : Fin m,
        (-1 : ℤ) ^ ((i.castSucc : ℕ) + (Fin.last m : ℕ)) *
          krattenthalerMatrix a b i.castSucc (Fin.last m) *
          ((krattenthalerMatrix a b).submatrix i.castSucc.succAbove
            (Fin.last m).succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hai : a i.castSucc ≤ b (Fin.last m) := heq ▸ ha (Fin.le_last i.castSucc)
    have hent : krattenthalerMatrix a b i.castSucc (Fin.last m) = 0 := by
      rw [krattenthalerMatrix_apply]
      set top := a i.castSucc - b (Fin.last m) + 1
      set bot := ((Fin.last m : Fin (m + 1)) : ℤ) - ((i.castSucc : Fin (m + 1)) : ℤ) + 1
      have htop : top ≤ 1 := by simp only [top]; omega
      have hbot : 2 ≤ bot := by
        simp only [bot, Fin.val_last, Fin.val_castSucc]
        have hi := i.isLt
        omega
      rcases lt_or_ge top 0 with hneg | hnonneg
      · exact intBinom_of_neg_left hneg
      · exact intBinom_eq_zero_of_lt hnonneg (by omega)
    rw [hent, mul_zero, zero_mul]
  have hsign : (-1 : ℤ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul]
    exact (even_two_mul m).neg_one_pow
  have hdiag : krattenthalerMatrix a b (Fin.last m) (Fin.last m) = 1 := by
    rw [krattenthalerMatrix_apply, heq, sub_self, zero_add, sub_self, zero_add]
    exact intBinom_self_of_nonneg zero_le_one
  have hsub :
      (krattenthalerMatrix a b).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        krattenthalerMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
    rw [Fin.succAbove_last]
    exact krattenthalerMatrix_submatrix_castSucc a b
  rw [hzero, zero_add, hsign, hdiag, one_mul, one_mul, hsub]

private lemma natCard_monotone_bounded_eq_of_last_eq {m : ℕ} {a b : Fin (m + 1) → ℤ}
    (ha : Monotone a) (heq : a (Fin.last m) = b (Fin.last m)) :
    Nat.card {y : Fin (m + 1) → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} =
      Nat.card {y' : Fin m → ℤ //
        Monotone y' ∧ ∀ i, b i.castSucc ≤ y' i ∧ y' i ≤ a i.castSucc} := by
  refine Nat.card_congr ?_
  refine
    { toFun := fun y ↦ ⟨fun i ↦ y.1 i.castSucc,
        fun i j hij ↦ y.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
        fun i ↦ y.2.2 i.castSucc⟩
      invFun := fun y' ↦ ⟨Fin.snoc y'.1 (a (Fin.last m)), ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact le_rfl
      | cast j' =>
        exfalso
        have : (Fin.last m : ℕ) ≤ (j'.castSucc : ℕ) := hij
        simp only [Fin.val_last, Fin.val_castSucc] at this
        omega
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (y'.2.2 i').2.trans (ha (Fin.le_last i'.castSucc))
      | cast j' =>
        simp only [Fin.snoc_castSucc]
        exact y'.2.1 (Fin.castSucc_le_castSucc_iff.mp hij)
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, heq]
      exact ⟨le_rfl, le_rfl⟩
    | cast i' =>
      simp only [Fin.snoc_castSucc]
      exact y'.2.2 i'
  · intro y
    apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      have hy := y.2.2 (Fin.last m)
      omega
    | cast i' =>
      simp only [Fin.snoc_castSucc]
  · intro y'
    apply Subtype.ext
    funext i
    simp only [Fin.snoc_castSucc]

private lemma det_krattenthalerMatrix_last_row_succ {m : ℕ} {a b : Fin (m + 1) → ℤ}
    (hb : Monotone b) (hlt : b (Fin.last m) < a (Fin.last m)) :
    (krattenthalerMatrix a b).det =
      (krattenthalerMatrix (Function.update a (Fin.last m) (a (Fin.last m) - 1)) b).det +
        (krattenthalerMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := by
  let aUpd : Fin (m + 1) → ℤ := Function.update a (Fin.last m) (a (Fin.last m) - 1)
  let AUpd := krattenthalerMatrix aUpd b
  have hrow :
      krattenthalerMatrix a b =
        AUpd.updateRow (Fin.last m) (AUpd (Fin.last m) + Pi.single (Fin.last m) (1 : ℤ)) := by
    ext i j
    by_cases hi : i = Fin.last m
    · subst hi
      rw [Matrix.updateRow_self]
      simp only [AUpd, aUpd, krattenthalerMatrix_apply, Pi.add_apply, Function.update_self]
      have hbj : b j ≤ b (Fin.last m) := hb (Fin.le_last j)
      have hpos : 0 ≤ a (Fin.last m) - 1 - b j + 1 := by omega
      rcases lt_trichotomy (j : ℕ) m with hjlt | hjeq | hjgt
      · have hjne : j ≠ Fin.last m := fun h ↦ by subst h; simp at hjlt
        simp only [Pi.single_apply, hjne, ↓reduceIte, add_zero]
        by_cases hj1 : (j : ℕ) + 1 = m
        · have hbot : ((j : ℤ) - ((Fin.last m : Fin (m + 1)) : ℤ) + 1) = 0 := by
            simp only [Fin.val_last]; omega
          rw [hbot, intBinom_zero_right_of_nonneg (by omega), intBinom_zero_right_of_nonneg hpos]
        · have hbot : ((j : ℤ) - ((Fin.last m : Fin (m + 1)) : ℤ) + 1) < 0 := by
            simp only [Fin.val_last]; omega
          rw [intBinom_of_neg_right hbot, intBinom_of_neg_right hbot]
      · have hjeq' : j = Fin.last m := Fin.ext (by simp [hjeq])
        subst hjeq'
        rw [Pi.single_eq_same]
        have hbot : (((Fin.last m : Fin (m + 1)) : ℤ) -
            ((Fin.last m : Fin (m + 1)) : ℤ) + 1) = 1 := by ring
        rw [hbot, intBinom_one_right_of_nonneg (by omega), intBinom_one_right_of_nonneg hpos]
        omega
      · exfalso
        have := j.isLt
        omega
    · rw [Matrix.updateRow_ne hi]
      simp only [AUpd, aUpd, krattenthalerMatrix_apply, Function.update_of_ne hi]
  have hsingle :
      (AUpd.updateRow (Fin.last m) (Pi.single (Fin.last m) (1 : ℤ))).det =
        (krattenthalerMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := by
    rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
    have hzero :
        (∑ j : Fin m,
          (-1 : ℤ) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
            (AUpd.updateRow (Fin.last m) (Pi.single (Fin.last m) (1 : ℤ)))
              (Fin.last m) j.castSucc *
            ((AUpd.updateRow (Fin.last m) (Pi.single (Fin.last m) (1 : ℤ))).submatrix
              (Fin.last m).succAbove j.castSucc.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne 1,
        mul_zero, zero_mul]
    have hsign : (-1 : ℤ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul]
      exact (even_two_mul m).neg_one_pow
    have hdiag :
        (AUpd.updateRow (Fin.last m) (Pi.single (Fin.last m) (1 : ℤ)))
          (Fin.last m) (Fin.last m) = 1 := by
      rw [Matrix.updateRow_self, Pi.single_eq_same]
    have hsub :
        (AUpd.updateRow (Fin.last m) (Pi.single (Fin.last m) (1 : ℤ))).submatrix
          (Fin.last m).succAbove (Fin.last m).succAbove =
          krattenthalerMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
      ext i j
      rw [Fin.succAbove_last]
      simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.castSucc_lt_last _).ne,
        AUpd, aUpd, krattenthalerMatrix_apply, Function.update_of_ne (Fin.castSucc_lt_last _).ne,
        Function.comp_apply, Fin.val_castSucc]
    rw [hzero, zero_add, hsign, hdiag, one_mul, one_mul, hsub]
  calc
    (krattenthalerMatrix a b).det
      = (AUpd.updateRow (Fin.last m) (AUpd (Fin.last m) + Pi.single (Fin.last m) (1 : ℤ))).det :=
        congrArg Matrix.det hrow
    _ = (AUpd.updateRow (Fin.last m) (AUpd (Fin.last m))).det +
          (AUpd.updateRow (Fin.last m) (Pi.single (Fin.last m) (1 : ℤ))).det :=
        Matrix.det_updateRow_add AUpd (Fin.last m) (AUpd (Fin.last m)) (Pi.single (Fin.last m) 1)
    _ = AUpd.det + (krattenthalerMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := by
        rw [Matrix.updateRow_eq_self, hsingle]

private lemma det_krattenthalerMatrix_update_sub_row_succ {m : ℕ} (a b : Fin (m + 1) → ℤ)
    (hb : Monotone b) (k : Fin m) (ha_step : a k.castSucc = a k.succ + 1)
    (hb_le : b k.succ ≤ a k.succ) :
    (krattenthalerMatrix a b).det =
      (krattenthalerMatrix (Function.update a k.castSucc (a k.succ)) b).det := by
  let A := krattenthalerMatrix a b
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  have hdet := Matrix.det_updateRow_add_smul_self A hne (-1 : ℤ)
  rw [← hdet]
  congr 1
  ext i j
  by_cases hi : i = k.castSucc
  · subst hi
    rw [Matrix.updateRow_self]
    simp only [A, krattenthalerMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.update_self]
    set L : ℤ := a k.succ - b j + 1
    set d : ℤ := (j : ℤ) - (k.castSucc : ℤ)
    have htop1 : a k.castSucc - b j + 1 = L + 1 := by simp only [L]; omega
    have hbot2 : (j : ℤ) - (k.succ : ℤ) + 1 = d := by
      simp only [d, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    rw [htop1, hbot2]
    change intBinom (L + 1) (d + 1) + -1 * intBinom L d = intBinom L (d + 1)
    rcases le_or_gt (j : ℕ) ((k : ℕ) + 1) with hjle | hjgt
    · have hbj : b j ≤ b k.succ := hb (Fin.le_def.mpr (by simpa [Fin.val_succ] using hjle))
      have hL_nonneg : 0 ≤ L := by simp only [L]; omega
      rcases lt_trichotomy d 0 with hdneg | hdzero | hdpos
      · by_cases hd1 : d = -1
        · rw [hd1]
          have hd0 : (-1 : ℤ) + 1 = 0 := by ring
          rw [hd0, intBinom_zero_right_of_nonneg (by omega),
            intBinom_of_neg_right (by omega : (-1 : ℤ) < 0),
            intBinom_zero_right_of_nonneg hL_nonneg]
          ring
        · have hd1_neg : d + 1 < 0 := by omega
          rw [intBinom_of_neg_right hd1_neg, intBinom_of_neg_right hdneg,
            intBinom_of_neg_right hd1_neg]
          ring
      · rw [hdzero, zero_add]
        rw [intBinom_one_right_of_nonneg (by omega), intBinom_zero_right_of_nonneg hL_nonneg,
          intBinom_one_right_of_nonneg hL_nonneg]
        ring
      · rw [intBinom_add_one_add_one hL_nonneg (le_of_lt hdpos)]
        ring
    · have hdpos : 0 ≤ d := by
        simp only [d, Fin.val_castSucc]
        omega
      rcases le_or_gt 0 L with hL_nonneg | hL_neg
      · rw [intBinom_add_one_add_one hL_nonneg hdpos]
        ring
      · have hd3 : 2 ≤ d := by
          simp only [d, Fin.val_castSucc]
          omega
        have hbin1 : intBinom (L + 1) (d + 1) = 0 := by
          rcases lt_or_eq_of_le (show L + 1 ≤ 0 by omega) with hlt0 | heq0
          · exact intBinom_of_neg_left hlt0
          · rw [heq0]
            exact intBinom_eq_zero_of_lt le_rfl (by omega)
        rw [hbin1, intBinom_of_neg_left hL_neg, intBinom_of_neg_left hL_neg]
        ring
  · rw [Matrix.updateRow_ne hi]
    simp only [A, krattenthalerMatrix_apply, Function.update_of_ne hi]

private lemma det_krattenthalerMatrix_plateau_descend {m : ℕ} {a b : Fin (m + 1) → ℤ}
    (hb : Monotone b) (hlt : b (Fin.last m) < a (Fin.last m))
    (r : Fin (m + 1)) (hr_eq : ∀ i : Fin (m + 1), r ≤ i → a i = a (Fin.last m)) :
    (krattenthalerMatrix a b).det =
      (krattenthalerMatrix
        (fun i ↦ if r ≤ i then a (Fin.last m) - 1 else a i) b).det +
        (krattenthalerMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := by
  let M := a (Fin.last m)
  let stepVec : ℕ → Fin (m + 1) → ℤ := fun t i ↦ if t ≤ (i : ℕ) then M - 1 else a i
  have hstep : ∀ s : ℕ, s ≤ m - (r : ℕ) →
      (krattenthalerMatrix (stepVec m) b).det = (krattenthalerMatrix (stepVec (m - s)) b).det := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have hs_le : s ≤ m - (r : ℕ) := Nat.le_of_succ_le hs
      rw [ih hs_le]
      have hk_lt : m - (s + 1) < m := by omega
      let k : Fin m := ⟨m - (s + 1), hk_lt⟩
      have hk_eq : (k : ℕ) + 1 = m - s := by dsimp [k]; omega
      have hsucc : (k.succ : ℕ) = m - s := by simp [Fin.val_succ, hk_eq]
      have hcast : (k.castSucc : ℕ) = m - (s + 1) := by simp [k]
      have hstep_k : stepVec (m - s) k.castSucc = stepVec (m - s) k.succ + 1 := by
        simp only [stepVec, hcast, hsucc, le_refl, ↓reduceIte]
        have hnot : ¬ (m - s ≤ m - (s + 1)) := by omega
        simp only [hnot, ↓reduceIte]
        have hrk : r ≤ k.castSucc := by
          change (r : ℕ) ≤ (k.castSucc : ℕ)
          rw [hcast]
          omega
        rw [hr_eq k.castSucc hrk]
        change M = M - 1 + 1
        omega
      have hbk : b k.succ ≤ stepVec (m - s) k.succ := by
        simp only [stepVec, hsucc, le_refl, ↓reduceIte]
        have hb_last : b k.succ ≤ b (Fin.last m) := hb (Fin.le_last k.succ)
        change b k.succ ≤ M - 1
        omega
      have hupd :
          Function.update (stepVec (m - s)) k.castSucc (stepVec (m - s) k.succ) =
            stepVec (m - (s + 1)) := by
        funext i
        by_cases hi : i = k.castSucc
        · subst hi
          simp only [Function.update_self, stepVec, hsucc, hcast, le_refl, ↓reduceIte]
        · rw [Function.update_of_ne hi]
          simp only [stepVec]
          have hiff : m - (s + 1) ≤ (i : ℕ) ↔ m - s ≤ (i : ℕ) := by
            have hne' : (i : ℕ) ≠ m - (s + 1) := fun heq ↦ hi (Fin.ext (by simp [k, heq]))
            omega
          simp only [hiff]
      rw [det_krattenthalerMatrix_update_sub_row_succ (stepVec (m - s)) b hb k hstep_k hbk, hupd]
  have hstep_m : stepVec m = Function.update a (Fin.last m) (M - 1) := by
    funext i
    by_cases hi : i = Fin.last m
    · subst hi
      simp [stepVec]
    · rw [Function.update_of_ne hi]
      have hlt' : (i : ℕ) < m :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun h ↦ hi (Fin.ext (by simp [h]))
      simp [stepVec, Nat.not_le.mpr hlt']
  have hstep_r : stepVec (m - (m - (r : ℕ))) = fun i ↦ if r ≤ i then M - 1 else a i := by
    have hr_le : (r : ℕ) ≤ m := Nat.le_of_lt_succ r.isLt
    rw [show m - (m - (r : ℕ)) = (r : ℕ) by omega]
    rfl
  rw [det_krattenthalerMatrix_last_row_succ hb hlt, ← hstep_m, hstep (m - (r : ℕ)) le_rfl, hstep_r]

private lemma natCard_monotone_bounded_plateau_descend {m : ℕ} {a b : Fin (m + 1) → ℤ}
    (ha : Monotone a) (hlt : b (Fin.last m) < a (Fin.last m)) (r : Fin (m + 1))
    (hr_eq : ∀ i : Fin (m + 1), r ≤ i → a i = a (Fin.last m)) :
    Nat.card {y : Fin (m + 1) → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} =
      Nat.card {y : Fin (m + 1) → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧
          y i ≤ (if r ≤ i then a (Fin.last m) - 1 else a i)} +
        Nat.card {y' : Fin m → ℤ // Monotone y' ∧
          ∀ i, b i.castSucc ≤ y' i ∧ y' i ≤ a i.castSucc} := by
  let M := a (Fin.last m)
  let a' : Fin (m + 1) → ℤ := fun i ↦ if r ≤ i then M - 1 else a i
  have hfin1 : Finite {y : Fin (m + 1) → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a' i} :=
    finite_monotone_bounded a' b
  have hfin2 : Finite {y' : Fin m → ℤ //
      Monotone y' ∧ ∀ i, b i.castSucc ≤ y' i ∧ y' i ≤ a i.castSucc} :=
    finite_monotone_bounded (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
  rw [← Nat.card_sum]
  refine Nat.card_congr ?_
  refine
    { toFun := fun y ↦
        if hlast : y.1 (Fin.last m) = M then
          Sum.inr ⟨fun i ↦ y.1 i.castSucc,
            fun i j hij ↦ y.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
            fun i ↦ y.2.2 i.castSucc⟩
        else
          Sum.inl ⟨y.1, y.2.1, fun i ↦ by
            refine ⟨(y.2.2 i).1, ?_⟩
            by_cases hri : r ≤ i
            · simp only [hri, ↓reduceIte]
              have hylast : y.1 (Fin.last m) ≤ M := (y.2.2 (Fin.last m)).2
              have hyi : y.1 i ≤ y.1 (Fin.last m) := y.2.1 (Fin.le_last i)
              omega
            · simp only [hri, ↓reduceIte]
              exact (y.2.2 i).2⟩
      invFun := fun s ↦ match s with
        | Sum.inl y => ⟨y.1, y.2.1, fun i ↦ by
            refine ⟨(y.2.2 i).1, ?_⟩
            have hyi := (y.2.2 i).2
            by_cases hri : r ≤ i
            · simp only [hri, ↓reduceIte] at hyi
              rw [hr_eq i hri]
              omega
            · simp only [hri, ↓reduceIte] at hyi
              exact hyi⟩
        | Sum.inr y' => ⟨Fin.snoc y'.1 M, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact le_rfl
      | cast j' =>
        exfalso
        have : (Fin.last m : ℕ) ≤ (j'.castSucc : ℕ) := hij
        simp only [Fin.val_last, Fin.val_castSucc] at this
        omega
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (y'.2.2 i').2.trans (ha (Fin.le_last i'.castSucc))
      | cast j' =>
        simp only [Fin.snoc_castSucc]
        exact y'.2.1 (Fin.castSucc_le_castSucc_iff.mp hij)
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact ⟨hlt.le, le_rfl⟩
    | cast i' =>
      simp only [Fin.snoc_castSucc]
      exact y'.2.2 i'
  · intro y
    by_cases hlast : y.1 (Fin.last m) = M
    · simp only [hlast, ↓reduceDIte]
      apply Subtype.ext
      funext i
      induction i using Fin.lastCases with
      | last => simp [hlast]
      | cast i' => simp
    · simp only [hlast, ↓reduceDIte]
  · rintro (y | y')
    · have hne : y.1 (Fin.last m) ≠ M := by
        have hy := (y.2.2 (Fin.last m)).2
        simp only [Fin.le_last r, ↓reduceIte] at hy
        omega
      simp only [hne, ↓reduceDIte]
    · simp only [Fin.snoc_last, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      funext i
      simp

private theorem natCard_monotone_bounded_eq_det :
    ∀ (n : ℕ) (a b : Fin n → ℤ), Monotone a → Monotone b → (∀ i, b i ≤ a i) →
      (Nat.card {y : Fin n → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} : ℤ) =
        (krattenthalerMatrix a b).det := by
  intro n
  induction n with
  | zero =>
    intro a b _ _ _
    have huniq : Unique {y : Fin 0 → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
        uniq := fun y ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    rw [Nat.card_unique, Nat.cast_one, Matrix.det_isEmpty]
  | succ m ih =>
    intro a b ha hb hba
    have hgap : ∀ d : ℕ, ∀ (a b : Fin (m + 1) → ℤ),
        Monotone a → Monotone b → (∀ i, b i ≤ a i) →
        (a (Fin.last m) - b (Fin.last m)).toNat = d →
        (Nat.card {y : Fin (m + 1) → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} : ℤ) =
          (krattenthalerMatrix a b).det := by
      intro d
      induction d with
      | zero =>
        intro a b ha hb hba hd
        have heq : a (Fin.last m) = b (Fin.last m) := by
          have hle := hba (Fin.last m)
          omega
        rw [natCard_monotone_bounded_eq_of_last_eq ha heq,
          det_krattenthalerMatrix_eq_of_last_eq ha heq]
        exact ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
          (fun _ _ hij ↦ ha (Fin.castSucc_le_castSucc_iff.mpr hij))
          (fun _ _ hij ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hij))
          (fun i ↦ hba i.castSucc)
      | succ d ihd =>
        intro a b ha hb hba hd
        have hlt : b (Fin.last m) < a (Fin.last m) := by omega
        let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ a i = a (Fin.last m)
        have hS : S.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let r : Fin (m + 1) := S.min' hS
        have hr_mem : r ∈ S := Finset.min'_mem S hS
        have hr_eq : ∀ i : Fin (m + 1), r ≤ i → a i = a (Fin.last m) := fun i hri ↦ by
          have har : a r = a (Fin.last m) := (Finset.mem_filter.mp hr_mem).2
          exact le_antisymm (ha (Fin.le_last i)) (har ▸ ha hri)
        let a' : Fin (m + 1) → ℤ := fun i ↦ if r ≤ i then a (Fin.last m) - 1 else a i
        have ha' : Monotone a' := fun i j hij ↦ by
          by_cases hri : r ≤ i
          · have hrj : r ≤ j := hri.trans hij
            simp only [a', hri, hrj, ↓reduceIte, le_rfl]
          · by_cases hrj : r ≤ j
            · simp only [a', hri, hrj, ↓reduceIte]
              have hnotmem : i ∉ S := fun himem ↦ hri (Finset.min'_le S i himem)
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnotmem
              have hai_le : a i ≤ a (Fin.last m) := ha (Fin.le_last i)
              omega
            · simp only [a', hri, hrj, ↓reduceIte]
              exact ha hij
        have hba' : ∀ i, b i ≤ a' i := fun i ↦ by
          by_cases hri : r ≤ i
          · simp only [a', hri, ↓reduceIte]
            have hbi : b i ≤ b (Fin.last m) := hb (Fin.le_last i)
            omega
          · simp only [a', hri, ↓reduceIte]
            exact hba i
        have hd' : (a' (Fin.last m) - b (Fin.last m)).toNat = d := by
          simp only [a', Fin.le_last r, ↓reduceIte]
          omega
        rw [natCard_monotone_bounded_plateau_descend ha hlt r hr_eq,
          det_krattenthalerMatrix_plateau_descend hb hlt r hr_eq, Nat.cast_add]
        congr 1
        · exact ihd a' b ha' hb hba' hd'
        · exact ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
            (fun _ _ hij ↦ ha (Fin.castSucc_le_castSucc_iff.mpr hij))
            (fun _ _ hij ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hij))
            (fun i ↦ hba i.castSucc)
    exact hgap (a (Fin.last m) - b (Fin.last m)).toNat a b ha hb hba rfl

/-- Krattenthaler's bounded lattice path determinant formula: for `1 ≤ n` and monotone sequences
`a, b : Fin n → ℤ` with `b i ≤ a i` for all `i`, the number of East--North lattice paths from
`(0, b 0)` to `(n, a (n - 1))` whose `i`-th horizontal step height lies in `[b i, a i]` equals
the determinant $\det \bigl(\binom{a_i - b_j + 1}{j - i + 1}\bigr)_{0 \le i, j < n}$. -/
theorem card_boundedLatticePath_eq_det {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hba : ∀ i, b i ≤ a i) :
    (Fintype.card (BoundedLatticePath hn a b) : ℤ) = (krattenthalerMatrix a b).det := by
  have hcard :
      Fintype.card (BoundedLatticePath hn a b) =
        Nat.card {y : Fin n → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (boundedLatticePathEquivMonotone hn ha hb hba)
  rw [hcard]
  exact natCard_monotone_bounded_eq_det n a b ha hb hba

end Krattenthaler

/-! ### 2. Catalan Determinant Identity -/

section CatalanDet

/-- Specializing the Krattenthaler matrix to `a i = i` and `b j = 0` recovers the `n × n`
deformed Pascal Hessenberg matrix `deformedPascalMatrix n`. -/
@[simp, grind =]
theorem krattenthalerMatrix_dyck (n : ℕ) :
    krattenthalerMatrix (fun i : Fin n ↦ (i : ℤ)) (fun _ : Fin n ↦ 0) =
      deformedPascalMatrix n := by
  ext i j
  rw [krattenthalerMatrix_apply, deformedPascalMatrix_apply, deformedPascalEntry_def]
  simp

/-- For every positive integer `n ≥ 1`, the `n`-th Catalan number equals the `n × n` sequential
principal minor `deformedPascalMinor n` of the deformed Pascal Hessenberg matrix. -/
theorem catalan_eq_deformedPascalMinor_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (catalan n : ℤ) = deformedPascalMinor n := by
  have hcard :
      Fintype.card (DyckLatticePath n) =
        Fintype.card (BoundedLatticePath hn (fun i : Fin n ↦ (i : ℤ)) (fun _ : Fin n ↦ 0)) :=
    Fintype.card_congr (dyckLatticePathEquivBounded hn)
  rw [← card_dyckLatticePath n, hcard,
    card_boundedLatticePath_eq_det hn
      (fun _ _ hij ↦ Nat.cast_le.mpr hij)
      (fun _ _ _ ↦ le_rfl)
      (fun i ↦ Nat.cast_nonneg i.val),
    krattenthalerMatrix_dyck, deformedPascalMinor_def]

/-- For every natural number `n`, the `n`-th Catalan number equals the `n × n` sequential
principal minor `deformedPascalMinor n` of the deformed Pascal Hessenberg matrix. -/
theorem catalan_eq_deformedPascalMinor (n : ℕ) :
    (catalan n : ℤ) = deformedPascalMinor n := by
  cases n with
  | zero => rw [catalan_zero, deformedPascalMinor_zero, Nat.cast_one]
  | succ k => exact catalan_eq_deformedPascalMinor_of_pos (Nat.succ_pos k)

/-- Determinant representation of the `n`-th Catalan number as `(deformedPascalMatrix n).det`. -/
theorem catalan_eq_det_deformedPascalMatrix (n : ℕ) :
    (catalan n : ℤ) = (deformedPascalMatrix n).det := by
  rw [catalan_eq_deformedPascalMinor, deformedPascalMinor_def]

end CatalanDet

/-! ### 3. Ming Antu's Catalan Recurrence Formula -/

section MingAntu

/-- Ming Antu's Catalan recurrence for `1 ≤ n`, summing over `j ∈ Finset.Icc 1 n`:
$$C_n = \sum_{j = 1}^n (-1)^{j - 1} C_{n - j} \binom{n - j + 1}{j}.$$ -/
theorem catalan_ming_antu_recurrence_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (catalan n : ℤ) =
      ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (j - 1) * (catalan (n - j) : ℤ) * (Nat.choose (n - j + 1) j : ℤ) := by
  rw [catalan_eq_deformedPascalMinor, deformedPascalMinor_def,
    det_eq_sum_Icc_of_isNormalizedUpperHessenberg hn
      (isNormalizedUpperHessenberg_deformedPascalMatrix n),
    ← Finset.sum_attach (Finset.Icc 1 n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := Finset.mem_Icc.mp j.2
  rw [deformedPascalMatrix_apply,
    deformedPascalEntry_of_le (by dsimp only; omega),
    submatrix_castLE_deformedPascalMatrix, ← deformedPascalMinor_def,
    ← catalan_eq_deformedPascalMinor]
  have hidx : n - 1 + 1 - (n - j.1) = j.1 := by omega
  rw [hidx]
  ring

/-- Ming Antu's Catalan recurrence for `1 < n`, summing over `j ∈ Finset.Icc 1 n`. -/
theorem catalan_ming_antu_recurrence {n : ℕ} (hn : 1 < n) :
    (catalan n : ℤ) =
      ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (j - 1) * (catalan (n - j) : ℤ) * (Nat.choose (n - j + 1) j : ℤ) :=
  catalan_ming_antu_recurrence_of_pos hn.le

/-- Truncated form of Ming Antu's Catalan recurrence for `1 < n`, summing over
`j ∈ Finset.Icc 1 (n - 1)` directly via `deformedPascalMinor_eq_sum_Icc_pred`. -/
theorem catalan_ming_antu_recurrence_Icc_pred {n : ℕ} (hn : 1 < n) :
    (catalan n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j - 1) * (catalan (n - j) : ℤ) * (Nat.choose (n - j + 1) j : ℤ) := by
  rw [catalan_eq_deformedPascalMinor, deformedPascalMinor_eq_sum_Icc_pred hn,
    ← Finset.sum_attach (Finset.Icc 1 (n - 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := Finset.mem_Icc.mp j.2
  rw [deformedPascalEntry_of_le (by omega), ← catalan_eq_deformedPascalMinor]
  have hidx : n - 1 + 1 - (n - j.1) = j.1 := by omega
  rw [hidx]
  ring

/-- Half-range form of Ming Antu's Catalan recurrence for `1 ≤ n`, truncating the sum to
`j ∈ Finset.Icc 1 ((n + 1) / 2)` since $\binom{n - j + 1}{j} = 0$ for $j > (n + 1) / 2$. -/
theorem catalan_ming_antu_recurrence_half {n : ℕ} (hn : 1 ≤ n) :
    (catalan n : ℤ) =
      ∑ j ∈ Finset.Icc 1 ((n + 1) / 2),
        (-1 : ℤ) ^ (j - 1) * (catalan (n - j) : ℤ) * (Nat.choose (n - j + 1) j : ℤ) := by
  rw [catalan_ming_antu_recurrence_of_pos hn]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, by omega⟩
  · simp only [Finset.mem_Icc] at hj hnot
    have hlt : n - j + 1 < j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

end MingAntu

/-! ### 4. Concrete Non-Vacuity and Intended-Domain Benchmarks -/

section Examples

/-- Concrete non-Dyck verification of Krattenthaler's determinant formula for `n = 2` with
`b = ![0, 1]` and `a = ![2, 3]`, where `8` bounded lattice paths exist. -/
theorem card_boundedLatticePath_two_step_example :
    (Fintype.card (BoundedLatticePath (by decide : 1 ≤ 2) ![2, 3] ![0, 1]) : ℤ) = 8 ∧
      (krattenthalerMatrix ![2, 3] ![0, 1]).det = 8 := by
  have ha : Monotone (![2, 3] : Fin 2 → ℤ) := by decide
  have hb : Monotone (![0, 1] : Fin 2 → ℤ) := by decide
  have hba : ∀ i, (![0, 1] : Fin 2 → ℤ) i ≤ ![2, 3] i := by decide
  have hdet : (krattenthalerMatrix ![2, 3] ![0, 1]).det = 8 := by
    rw [Matrix.det_fin_two]
    decide
  exact ⟨(card_boundedLatticePath_eq_det (by decide : 1 ≤ 2) ha hb hba).trans hdet, hdet⟩

/-- Concrete evaluation of Ming Antu's Catalan recurrence at `n = 4`:
`C_4 = 14 = 5 * 4 - 2 * 3`. -/
theorem ming_antu_recurrence_four :
    (catalan 4 : ℤ) = 14 ∧
      (∑ j ∈ Finset.Icc 1 4,
        (-1 : ℤ) ^ (j - 1) * (catalan (4 - j) : ℤ) * (Nat.choose (4 - j + 1) j : ℤ)) =
        (catalan 3 : ℤ) * 4 - (catalan 2 : ℤ) * 3 := by
  have hrec := catalan_ming_antu_recurrence (by decide : 1 < 4)
  have hsum :
      (∑ j ∈ Finset.Icc 1 4,
        (-1 : ℤ) ^ (j - 1) * (catalan (4 - j) : ℤ) * (Nat.choose (4 - j + 1) j : ℤ)) =
        (catalan 3 : ℤ) * 4 - (catalan 2 : ℤ) * 3 := by
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp [Nat.choose]
    ring
  have hfour : (catalan 4 : ℤ) = 14 := by
    rw [hrec, hsum, catalan_eq_deformedPascalMinor 3, deformedPascalMinor_three,
      catalan_eq_deformedPascalMinor 2, deformedPascalMinor_two]
    norm_num
  exact ⟨hfour, hsum⟩

/-- Concrete evaluation of the half-range Ming Antu recurrence at `n = 5`:
`C_5 = 42 = 14 * 5 - 5 * 6 + 2 * 1`. -/
theorem ming_antu_recurrence_five :
    (catalan 5 : ℤ) = 42 ∧
      (∑ j ∈ Finset.Icc 1 ((5 + 1) / 2),
        (-1 : ℤ) ^ (j - 1) * (catalan (5 - j) : ℤ) * (Nat.choose (5 - j + 1) j : ℤ)) =
        (catalan 4 : ℤ) * 5 - (catalan 3 : ℤ) * 6 + (catalan 2 : ℤ) * 1 := by
  have hrec := catalan_ming_antu_recurrence_half (by decide : 1 ≤ 5)
  have hsum :
      (∑ j ∈ Finset.Icc 1 ((5 + 1) / 2),
        (-1 : ℤ) ^ (j - 1) * (catalan (5 - j) : ℤ) * (Nat.choose (5 - j + 1) j : ℤ)) =
        (catalan 4 : ℤ) * 5 - (catalan 3 : ℤ) * 6 + (catalan 2 : ℤ) * 1 := by
    have hIcc : Finset.Icc 1 ((5 + 1) / 2) = {1, 2, 3} := by decide
    rw [hIcc]
    simp [Nat.choose]
    ring
  have hcat5 : (catalan 5 : ℤ) = 42 := by
    rw [hrec, hsum, catalan_eq_deformedPascalMinor 4, deformedPascalMinor_four,
      catalan_eq_deformedPascalMinor 3, deformedPascalMinor_three,
      catalan_eq_deformedPascalMinor 2, deformedPascalMinor_two]
    norm_num
  exact ⟨hcat5, hsum⟩

end Examples

end Papers.arxiv_1909_00611

end
