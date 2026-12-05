module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_1904_02626.ZigzagDiamond

/-!
# Monotone Pyramid Staircase Paths, Step Tags, and Valley Flips

This module formalizes monotone staircase paths through an upper-triangular open-interval grid
pyramid, canonical bottom and top staircases, step-tag bijections, valley flips, strict area
growth, and the valley-free characterization of `topStaircase` (`arXiv:1904.02626v2`).

## Main declarations

* `StaircasePath`, `botStaircase`, `topStaircase`: monotone upper-triangular pyramid staircase
  paths and canonical bottom and top staircases.
* `StaircasePath.stepTag`, `StaircasePath.stepTag_injective`, `StaircasePath.stepTag_bijective`,
  `StaircasePath.area`, `StaircasePath.flipValley`, `StaircasePath.area_flipValley`: step tags,
  valley flips, and strict area increase.
* `botStaircase_stepTag`, `topStaircase_stepTag`, `exists_valley_or_eq_topStaircase`: explicit
  step-tag formulas and valley-free characterization of `topStaircase`.

## Source correspondence

* `arXiv:1904.02626v2`, Subsections 2.1–2.2 (`main.tex`,
  lines 182–348): staircase paths interpolating between the bottom levelset zigzag and the top
  sublevel/superlevel pyramid apex.
-/

public noncomputable section

namespace Papers.arxiv_1904_02626

open scoped BigOperators

/-! ### 1. Staircase paths, step tags, valley flips, and area induction -/

/-- A monotone staircase path from `(0, 0)` to `(m + 1, m + 1)` inside the upper-triangular pyramid
`{(i, j) : Fin (m + 2) × Fin (m + 2) | i ≤ j}`: `dir e = true` advances `col` by `1` (East step)
and `dir e = false` advances `row` by `1` (North step). -/
@[ext]
structure StaircasePath (m : ℕ) where
  /-- Row coordinate in `Fin (m + 2)` at each of the `2 * m + 3` staircase vertices. -/
  row : Fin (2 * m + 3) → Fin (m + 2)
  /-- Column coordinate in `Fin (m + 2)` at each of the `2 * m + 3` staircase vertices. -/
  col : Fin (2 * m + 3) → Fin (m + 2)
  /-- Step direction (`true` for East / column increment, `false` for North / row increment). -/
  dir : Fin (2 * m + 2) → Bool
  /-- Initial vertex starts at row `0`. -/
  row_zero : row 0 = 0
  /-- Initial vertex starts at column `0`. -/
  col_zero : col 0 = 0
  /-- Terminal vertex ends at row `Fin.last (m + 1)`. -/
  row_last : row (Fin.last (2 * m + 2)) = Fin.last (m + 1)
  /-- Terminal vertex ends at column `Fin.last (m + 1)`. -/
  col_last : col (Fin.last (2 * m + 2)) = Fin.last (m + 1)
  /-- Every vertex of the path lies in the upper-triangular pyramid `row v ≤ col v`. -/
  row_le_col : ∀ v : Fin (2 * m + 3), row v ≤ col v
  /-- Step law incrementing `col` when `dir e = true` and `row` when `dir e = false`. -/
  step_spec : ∀ e : Fin (2 * m + 2),
    if dir e = true then
      (row e.succ).val = (row e.castSucc).val ∧ (col e.succ).val = (col e.castSucc).val + 1
    else
      (row e.succ).val = (row e.castSucc).val + 1 ∧ (col e.succ).val = (col e.castSucc).val

/-- The canonical bottom alternating staircase path (`e % 2 = 0` East, `e % 2 = 1` North). -/
@[expose]
def botStaircase (m : ℕ) : StaircasePath m where
  row v := ⟨v.val / 2, by omega⟩
  col v := ⟨(v.val + 1) / 2, by omega⟩
  dir e := decide (e.val % 2 = 0)
  row_zero := Fin.ext (by change 0 / 2 = 0; omega)
  col_zero := Fin.ext (by change (0 + 1) / 2 = 0; omega)
  row_last := Fin.ext (by change (2 * m + 2) / 2 = m + 1; omega)
  col_last := Fin.ext (by change (2 * m + 2 + 1) / 2 = m + 1; omega)
  row_le_col v := by rw [Fin.le_def]; dsimp; omega
  step_spec e := by
    dsimp [Fin.val_castSucc, Fin.val_succ]; split_ifs with h
    · have := of_decide_eq_true h; omega
    · have := of_decide_eq_false (Bool.eq_false_iff.mpr h); omega

@[simp] theorem botStaircase_row (m : ℕ) (v : Fin (2 * m + 3)) :
    (botStaircase m).row v = ⟨v.val / 2, by omega⟩ := rfl
@[simp] theorem botStaircase_col (m : ℕ) (v : Fin (2 * m + 3)) :
    (botStaircase m).col v = ⟨(v.val + 1) / 2, by omega⟩ := rfl
@[simp] theorem botStaircase_dir (m : ℕ) (e : Fin (2 * m + 2)) :
    (botStaircase m).dir e = decide (e.val % 2 = 0) := rfl

/-- The canonical top boundary staircase path (`m + 1` East steps then `m + 1` North steps). -/
@[expose]
def topStaircase (m : ℕ) : StaircasePath m where
  row v := ⟨v.val - (m + 1), by omega⟩
  col v := ⟨min v.val (m + 1), by omega⟩
  dir e := decide (e.val < m + 1)
  row_zero := Fin.ext (by change 0 - (m + 1) = 0; omega)
  col_zero := Fin.ext (by change min 0 (m + 1) = 0; omega)
  row_last := Fin.ext (by change 2 * m + 2 - (m + 1) = m + 1; omega)
  col_last := Fin.ext (by change min (2 * m + 2) (m + 1) = m + 1; omega)
  row_le_col v := by rw [Fin.le_def]; dsimp; omega
  step_spec e := by
    dsimp [Fin.val_castSucc, Fin.val_succ]; split_ifs with h
    · have := of_decide_eq_true h; omega
    · have := of_decide_eq_false (Bool.eq_false_iff.mpr h); omega

@[simp] theorem topStaircase_row (m : ℕ) (v : Fin (2 * m + 3)) :
    (topStaircase m).row v = ⟨v.val - (m + 1), by omega⟩ := rfl
@[simp] theorem topStaircase_col (m : ℕ) (v : Fin (2 * m + 3)) :
    (topStaircase m).col v = ⟨min v.val (m + 1), by omega⟩ := rfl
@[simp] theorem topStaircase_dir (m : ℕ) (e : Fin (2 * m + 2)) :
    (topStaircase m).dir e = decide (e.val < m + 1) := rfl

namespace StaircasePath

variable {m : ℕ} (γ : StaircasePath m)

/-- Along an East step (`dir e = true`), the row coordinate stays unchanged. -/
theorem row_succ_of_dir_eq_true {e : Fin (2 * m + 2)} (he : γ.dir e = true) :
    γ.row e.succ = γ.row e.castSucc := by
  have h := γ.step_spec e; rw [ite_eq_left he] at h; exact Fin.ext h.1

/-- Along an East step (`dir e = true`), the column coordinate increases by `1`. -/
theorem col_succ_val_of_dir_eq_true {e : Fin (2 * m + 2)} (he : γ.dir e = true) :
    (γ.col e.succ).val = (γ.col e.castSucc).val + 1 := by
  have h := γ.step_spec e; rw [ite_eq_left he] at h; exact h.2

/-- Along an East step (`dir e = true`), the starting column is strictly below `m + 1`. -/
theorem col_castSucc_lt_of_dir_eq_true {e : Fin (2 * m + 2)} (he : γ.dir e = true) :
    (γ.col e.castSucc).val < m + 1 := by
  have h := γ.col_succ_val_of_dir_eq_true he; have := (γ.col e.succ).isLt; omega

/-- Along a North step (`dir e = false`), the row coordinate increases by `1`. -/
theorem row_succ_val_of_dir_eq_false {e : Fin (2 * m + 2)} (he : γ.dir e = false) :
    (γ.row e.succ).val = (γ.row e.castSucc).val + 1 := by
  have h := γ.step_spec e; rw [he] at h; exact h.1

/-- Along a North step (`dir e = false`), the column coordinate stays unchanged. -/
theorem col_succ_of_dir_eq_false {e : Fin (2 * m + 2)} (he : γ.dir e = false) :
    γ.col e.succ = γ.col e.castSucc := by
  have h := γ.step_spec e; rw [he] at h; exact Fin.ext h.2

/-- Along a North step (`dir e = false`), the starting row is strictly below `m + 1`. -/
theorem row_castSucc_lt_of_dir_eq_false {e : Fin (2 * m + 2)} (he : γ.dir e = false) :
    (γ.row e.castSucc).val < m + 1 := by
  have h := γ.row_succ_val_of_dir_eq_false he; have := (γ.row e.succ).isLt; omega

/-- At every vertex `v`, `(γ.row v).val + (γ.col v).val = v.val`. -/
theorem row_add_col_eq (v : Fin (2 * m + 3)) : (γ.row v).val + (γ.col v).val = v.val := by
  induction v using Fin.induction with
  | zero => simp [γ.row_zero, γ.col_zero]
  | succ e ih =>
    have h := γ.step_spec e
    split_ifs at h <;> simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢ <;> omega

/-- Two staircase paths with the same step-direction function are equal. -/
theorem ext_dir {γ₁ γ₂ : StaircasePath m} (h : γ₁.dir = γ₂.dir) : γ₁ = γ₂ := by
  have hrc : ∀ v : Fin (2 * m + 3), γ₁.row v = γ₂.row v ∧ γ₁.col v = γ₂.col v := fun v ↦ by
    induction v using Fin.induction with
    | zero => exact ⟨γ₁.row_zero.trans γ₂.row_zero.symm, γ₁.col_zero.trans γ₂.col_zero.symm⟩
    | succ e ih =>
      have h1 := γ₁.step_spec e; have h2 := γ₂.step_spec e; rw [h] at h1
      have hr := congrArg Fin.val ih.1; have hc := congrArg Fin.val ih.2
      split_ifs at h1 h2 <;> exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  exact StaircasePath.ext (funext fun v ↦ (hrc v).1) (funext fun v ↦ (hrc v).2) h

/-- Each step of a staircase path is nondecreasing in `row`. -/
theorem row_castSucc_le_succ (e : Fin (2 * m + 2)) : γ.row e.castSucc ≤ γ.row e.succ := by
  have h := γ.step_spec e; rw [Fin.le_def]; split_ifs at h <;> omega

/-- Each step of a staircase path is nondecreasing in `col`. -/
theorem col_castSucc_le_succ (e : Fin (2 * m + 2)) : γ.col e.castSucc ≤ γ.col e.succ := by
  have h := γ.step_spec e; rw [Fin.le_def]; split_ifs at h <;> omega

/-- The row coordinate function of a staircase path is monotone. -/
theorem row_mono : Monotone γ.row := fun u v huv ↦ by
  induction v using Fin.induction with
  | zero => cases le_antisymm huv (Fin.zero_le u); exact le_rfl
  | succ e ih =>
    rcases eq_or_ne u e.succ with rfl | hne
    · exact le_rfl
    · have hue : u ≤ e.castSucc := by
        have : u.val ≠ e.val + 1 := fun hv ↦ hne (Fin.ext hv)
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
      exact (ih hue).trans (γ.row_castSucc_le_succ e)

/-- The column coordinate function of a staircase path is monotone. -/
theorem col_mono : Monotone γ.col := fun u v huv ↦ by
  induction v using Fin.induction with
  | zero => cases le_antisymm huv (Fin.zero_le u); exact le_rfl
  | succ e ih =>
    rcases eq_or_ne u e.succ with rfl | hne
    · exact le_rfl
    · have hue : u ≤ e.castSucc := by
        have : u.val ≠ e.val + 1 := fun hv ↦ hne (Fin.ext hv)
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
      exact (ih hue).trans (γ.col_castSucc_le_succ e)

/-- Along an all-East (`dir = true`) segment `[u, v]`, the row coordinate is constant. -/
theorem row_eq_of_fwd_segment {u v : Fin (2 * m + 3)} (huv : u ≤ v)
    (hdir : ∀ e : Fin (2 * m + 2), u ≤ e.castSucc → e.succ ≤ v → γ.dir e = true) :
    γ.row u = γ.row v := by
  induction v using Fin.induction with
  | zero => cases le_antisymm huv (Fin.zero_le u); rfl
  | succ e ih =>
    rcases eq_or_ne u e.succ with rfl | hne
    · rfl
    · have hue : u ≤ e.castSucc := by
        have : u.val ≠ e.val + 1 := fun hv ↦ hne (Fin.ext hv)
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at huv ⊢; omega
      exact (ih hue fun j hju hje ↦ hdir j hju (hje.trans (le_of_lt Fin.castSucc_lt_succ))).trans
        (γ.row_succ_of_dir_eq_true (hdir e hue le_rfl)).symm

/-- Along an all-North (`dir = false`) segment `[v, w]`, the column coordinate is constant. -/
theorem col_eq_of_bwd_segment {v w : Fin (2 * m + 3)} (hvw : v ≤ w)
    (hdir : ∀ e : Fin (2 * m + 2), v ≤ e.castSucc → e.succ ≤ w → γ.dir e = false) :
    γ.col v = γ.col w := by
  induction w using Fin.induction with
  | zero => cases le_antisymm hvw (Fin.zero_le v); rfl
  | succ e ih =>
    rcases eq_or_ne v e.succ with rfl | hne
    · rfl
    · have hve : v ≤ e.castSucc := by
        have : v.val ≠ e.val + 1 := fun hv ↦ hne (Fin.ext hv)
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hvw ⊢; omega
      exact (ih hve fun j hjv hje ↦ hdir j hjv (hje.trans (le_of_lt Fin.castSucc_lt_succ))).trans
        (γ.col_succ_of_dir_eq_false (hdir e hve le_rfl)).symm

/-- Tags each step `e : Fin (2 * m + 2)` of `γ` with `Sum.inl j` on East step `j → j + 1` and
`Sum.inr i` on North step `i → i + 1`. -/
@[expose]
def stepTag (e : Fin (2 * m + 2)) : Fin (m + 1) ⊕ Fin (m + 1) :=
  if h : γ.dir e = true then
    Sum.inl ⟨(γ.col e.castSucc).val, γ.col_castSucc_lt_of_dir_eq_true h⟩
  else
    Sum.inr ⟨(γ.row e.castSucc).val, γ.row_castSucc_lt_of_dir_eq_false (Bool.eq_false_iff.mpr h)⟩

/-- Unfolding identity for `StaircasePath.stepTag`. -/
theorem stepTag_def (e : Fin (2 * m + 2)) :
    γ.stepTag e =
      if h : γ.dir e = true then
        Sum.inl ⟨(γ.col e.castSucc).val, γ.col_castSucc_lt_of_dir_eq_true h⟩
      else
        Sum.inr ⟨(γ.row e.castSucc).val,
          γ.row_castSucc_lt_of_dir_eq_false (Bool.eq_false_iff.mpr h)⟩ := rfl

/-- Evaluates `stepTag` on an East step (`γ.dir e = true`). -/
theorem stepTag_of_dir_eq_true {e : Fin (2 * m + 2)} (he : γ.dir e = true) :
    γ.stepTag e = Sum.inl ⟨(γ.col e.castSucc).val, γ.col_castSucc_lt_of_dir_eq_true he⟩ := by
  simp [stepTag_def, he]

/-- Evaluates `stepTag` on a North step (`γ.dir e = false`). -/
theorem stepTag_of_dir_eq_false {e : Fin (2 * m + 2)} (he : γ.dir e = false) :
    γ.stepTag e = Sum.inr ⟨(γ.row e.castSucc).val, γ.row_castSucc_lt_of_dir_eq_false he⟩ := by
  simp [stepTag_def, he]

private lemma stepTag_ne_of_lt {e₁ e₂ : Fin (2 * m + 2)} (hlt : e₁ < e₂) :
    γ.stepTag e₁ ≠ γ.stepTag e₂ := by
  have hle : e₁.succ ≤ e₂.castSucc := by
    simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hlt ⊢; omega
  intro heq
  by_cases h1 : γ.dir e₁ = true <;> by_cases h2 : γ.dir e₂ = true
  · rw [γ.stepTag_of_dir_eq_true h1, γ.stepTag_of_dir_eq_true h2] at heq
    injection heq with hfin; have hval := congrArg Fin.val hfin; dsimp only at hval
    have hmono : (γ.col e₁.succ).val ≤ (γ.col e₂.castSucc).val := γ.col_mono hle
    have := γ.col_succ_val_of_dir_eq_true h1; omega
  · rw [γ.stepTag_of_dir_eq_true h1, γ.stepTag_of_dir_eq_false (Bool.eq_false_iff.mpr h2)] at heq
    cases heq
  · rw [γ.stepTag_of_dir_eq_false (Bool.eq_false_iff.mpr h1), γ.stepTag_of_dir_eq_true h2] at heq
    cases heq
  · have h1' := Bool.eq_false_iff.mpr h1; have h2' := Bool.eq_false_iff.mpr h2
    rw [γ.stepTag_of_dir_eq_false h1', γ.stepTag_of_dir_eq_false h2'] at heq
    injection heq with hfin; have hval := congrArg Fin.val hfin; dsimp only at hval
    have hmono : (γ.row e₁.succ).val ≤ (γ.row e₂.castSucc).val := γ.row_mono hle
    have := γ.row_succ_val_of_dir_eq_false h1'; omega

/-- The step-tag map `γ.stepTag` of any staircase path `γ` is injective. -/
theorem stepTag_injective : Function.Injective γ.stepTag := fun e₁ e₂ heq ↦ by
  rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
  · exact absurd heq (γ.stepTag_ne_of_lt hlt)
  · rfl
  · exact absurd heq.symm (γ.stepTag_ne_of_lt hgt)

/-- The step-tag map `γ.stepTag` of any staircase path `γ` is bijective. -/
theorem stepTag_bijective : Function.Bijective γ.stepTag :=
  (Fintype.bijective_iff_injective_and_card γ.stepTag).mpr ⟨γ.stepTag_injective, by simp; omega⟩

/-- Area functional of a staircase path `γ`, equal to `∑ v, ((γ.col v).val - (γ.row v).val)`. -/
@[expose] def area : ℕ := ∑ v : Fin (2 * m + 3), ((γ.col v).val - (γ.row v).val)

/-- Unfolding identity for `StaircasePath.area`. -/
theorem area_def : γ.area = ∑ v : Fin (2 * m + 3), ((γ.col v).val - (γ.row v).val) := rfl

/-- Uniform upper bound `(2 * m + 3) * (m + 1)` on the area of any staircase path `γ`. -/
theorem area_le : γ.area ≤ (2 * m + 3) * (m + 1) :=
  (Finset.sum_le_sum fun v _ ↦
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (γ.col v).isLt)).trans_eq (by simp)

/-- Row index `i : Fin (m + 1)` of a valley `idx` (`γ.dir idx.castSucc = false`). -/
@[expose] def valleyRow (idx : Fin (2 * m + 1)) (hL : γ.dir idx.castSucc = false) : Fin (m + 1) :=
  ⟨(γ.row (ZigzagPeakDiamond.leftNb idx)).val, γ.row_castSucc_lt_of_dir_eq_false hL⟩

/-- Column index `j : Fin (m + 1)` of a valley `idx` (`γ.dir idx.succ = true`). -/
@[expose] def valleyCol (idx : Fin (2 * m + 1)) (hR : γ.dir idx.succ = true) : Fin (m + 1) :=
  ⟨(γ.col (ZigzagPeakDiamond.leftNb idx)).val,
    lt_of_le_of_lt (γ.col_mono (le_of_lt ZigzagPeakDiamond.leftNb_lt_apex))
      (γ.col_castSucc_lt_of_dir_eq_true hR)⟩

/-- At the left neighbor of any valley `idx`, `(γ.row _).val < (γ.col _).val`. -/
theorem row_leftNb_lt_col_leftNb (idx : Fin (2 * m + 1)) (hL : γ.dir idx.castSucc = false) :
    (γ.row (ZigzagPeakDiamond.leftNb idx)).val < (γ.col (ZigzagPeakDiamond.leftNb idx)).val := by
  have hr := γ.row_succ_val_of_dir_eq_false hL
  have hc := congrArg Fin.val (γ.col_succ_of_dir_eq_false hL)
  have hle : (γ.row idx.castSucc.succ).val ≤ (γ.col idx.castSucc.succ).val :=
    γ.row_le_col idx.castSucc.succ
  change (γ.row idx.castSucc.castSucc).val < (γ.col idx.castSucc.castSucc).val; omega

/-- Strict inequality `γ.valleyRow idx hL < γ.valleyCol idx hR` at any valley `idx`. -/
theorem valleyRow_lt_valleyCol (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    γ.valleyRow idx hL < γ.valleyCol idx hR := γ.row_leftNb_lt_col_leftNb idx hL

/-- At a valley `idx`, the left edge `idx.castSucc` carries tag `Sum.inr (γ.valleyRow idx hL)`. -/
theorem stepTag_valley_castSucc (idx : Fin (2 * m + 1)) (hL : γ.dir idx.castSucc = false) :
    γ.stepTag idx.castSucc = Sum.inr (γ.valleyRow idx hL) := γ.stepTag_of_dir_eq_false hL

/-- At a valley `idx`, the right edge `idx.succ` carries tag `Sum.inl (γ.valleyCol idx hR)`. -/
theorem stepTag_valley_succ (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    γ.stepTag idx.succ = Sum.inl (γ.valleyCol idx hR) := by
  rw [γ.stepTag_of_dir_eq_true hR]; apply congrArg Sum.inl; apply Fin.ext; dsimp only
  exact congrArg Fin.val (γ.col_succ_of_dir_eq_false hL)

/-- Flips a valley `(i + 1, j)` at `ZigzagPeakDiamond.apex idx` to the corresponding peak
`(i, j + 1)`, swapping `idx.castSucc` to `true` and `idx.succ` to `false`. -/
@[expose]
def flipValley (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) : StaircasePath m where
  row v := if v = ZigzagPeakDiamond.apex idx then γ.row (ZigzagPeakDiamond.leftNb idx) else γ.row v
  col v := if v = ZigzagPeakDiamond.apex idx then γ.col (ZigzagPeakDiamond.rightNb idx) else γ.col v
  dir := zigzagFlipDir γ.dir idx
  row_zero := by
    rw [ite_eq_right (fun h ↦ by
      have h' := congrArg Fin.val h; change 0 = idx.val + 1 at h'; omega), γ.row_zero]
  col_zero := by
    rw [ite_eq_right (fun h ↦ by
      have h' := congrArg Fin.val h; change 0 = idx.val + 1 at h'; omega), γ.col_zero]
  row_last := by
    rw [ite_eq_right (fun h ↦ by
      have h' := congrArg Fin.val h; change 2 * m + 2 = idx.val + 1 at h'; omega), γ.row_last]
  col_last := by
    rw [ite_eq_right (fun h ↦ by
      have h' := congrArg Fin.val h; change 2 * m + 2 = idx.val + 1 at h'; omega), γ.col_last]
  row_le_col v := by
    split_ifs
    · exact (γ.row_le_col _).trans (γ.col_mono (le_of_lt
        (ZigzagPeakDiamond.leftNb_lt_apex.trans ZigzagPeakDiamond.apex_lt_rightNb)))
    · exact γ.row_le_col v
  step_spec e := by
    have hrL := γ.row_succ_val_of_dir_eq_false hL
    have hrR := congrArg Fin.val (γ.row_succ_of_dir_eq_true hR)
    have hcL := congrArg Fin.val (γ.col_succ_of_dir_eq_false hL)
    have hcR := γ.col_succ_val_of_dir_eq_true hR
    have hapex_eq : idx.succ.castSucc = ZigzagPeakDiamond.apex idx := rfl
    by_cases he1 : e = idx.castSucc
    · subst he1; rw [zigzagFlipDir_self_castSucc, hL]
      simp only [Bool.not_false, ↓reduceIte, ite_eq_right ZigzagPeakDiamond.leftNb_ne_apex]
      refine ⟨trivial, ?_⟩
      change (γ.col idx.succ.succ).val = (γ.col idx.castSucc.castSucc).val + 1
      change (γ.col idx.succ.succ).val = (γ.col idx.castSucc.succ).val + 1 at hcR; omega
    · by_cases he2 : e = idx.succ
      · subst he2; rw [zigzagFlipDir_self_succ, hR]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hapex_eq,
          ite_eq_right ZigzagPeakDiamond.rightNb_ne_apex]
        refine ⟨?_, trivial⟩
        change (γ.row idx.succ.succ).val = (γ.row idx.castSucc.castSucc).val + 1
        change (γ.row idx.succ.succ).val = (γ.row idx.castSucc.succ).val at hrR; omega
      · rw [zigzagFlipDir_of_ne γ.dir idx he1 he2]
        have hne_cs : e.castSucc ≠ ZigzagPeakDiamond.apex idx := fun h ↦ he2 <| Fin.ext <| by
          have h' := congrArg Fin.val h; change e.val = idx.val + 1 at h'; exact h'
        have hne_s : e.succ ≠ ZigzagPeakDiamond.apex idx := fun h ↦ he1 <| Fin.ext <| by
          have h' : e.val + 1 = idx.val + 1 := congrArg Fin.val h
          exact Nat.add_right_cancel h'
        rw [ite_eq_right hne_cs, ite_eq_right hne_s, ite_eq_right hne_cs, ite_eq_right hne_s]
        exact γ.step_spec e

@[simp] theorem flipValley_dir (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    (γ.flipValley idx hL hR).dir = zigzagFlipDir γ.dir idx := rfl
@[simp] theorem flipValley_row_apex (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    (γ.flipValley idx hL hR).row (ZigzagPeakDiamond.apex idx) =
      γ.row (ZigzagPeakDiamond.leftNb idx) := by simp [flipValley]
@[simp] theorem flipValley_col_apex (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    (γ.flipValley idx hL hR).col (ZigzagPeakDiamond.apex idx) =
      γ.col (ZigzagPeakDiamond.rightNb idx) := by simp [flipValley]
@[simp] theorem flipValley_row_of_ne (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true)
    {v : Fin (2 * m + 3)} (hv : v ≠ ZigzagPeakDiamond.apex idx) :
    (γ.flipValley idx hL hR).row v = γ.row v := ite_eq_right hv
@[simp] theorem flipValley_col_of_ne (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true)
    {v : Fin (2 * m + 3)} (hv : v ≠ ZigzagPeakDiamond.apex idx) :
    (γ.flipValley idx hL hR).col v = γ.col v := ite_eq_right hv
/-- Flipping `(γ.flipValley idx hL hR).dir` at `idx` recovers `γ.dir`. -/
theorem zigzagFlipDir_flipValley_dir (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    zigzagFlipDir (γ.flipValley idx hL hR).dir idx = γ.dir := zigzagFlipDir_involutive γ.dir idx

/-- Flipping a valley increases `StaircasePath.area` by `2`. -/
theorem area_flipValley (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    (γ.flipValley idx hL hR).area = γ.area + 2 := by
  rw [area_def, area_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (ZigzagPeakDiamond.apex idx)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (ZigzagPeakDiamond.apex idx))]
  have hsum : (∑ v ∈ Finset.univ.erase (ZigzagPeakDiamond.apex idx),
      (((γ.flipValley idx hL hR).col v).val - ((γ.flipValley idx hL hR).row v).val)) =
      ∑ v ∈ Finset.univ.erase (ZigzagPeakDiamond.apex idx),
        ((γ.col v).val - (γ.row v).val) :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hne := (Finset.mem_erase.mp hv).1
      rw [γ.flipValley_col_of_ne idx hL hR hne, γ.flipValley_row_of_ne idx hL hR hne]
  rw [hsum, flipValley_col_apex, flipValley_row_apex]
  have hrL : (γ.row (ZigzagPeakDiamond.apex idx)).val =
      (γ.row (ZigzagPeakDiamond.leftNb idx)).val + 1 := γ.row_succ_val_of_dir_eq_false hL
  have hcL : (γ.col (ZigzagPeakDiamond.apex idx)).val =
      (γ.col (ZigzagPeakDiamond.leftNb idx)).val :=
    congrArg Fin.val (γ.col_succ_of_dir_eq_false hL)
  have hcR : (γ.col (ZigzagPeakDiamond.rightNb idx)).val =
      (γ.col (ZigzagPeakDiamond.apex idx)).val + 1 := γ.col_succ_val_of_dir_eq_true hR
  have := γ.row_leftNb_lt_col_leftNb idx hL; omega

/-- Flipping a valley strictly increases `StaircasePath.area`. -/
theorem area_lt_flipValley (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    γ.area < (γ.flipValley idx hL hR).area := by rw [γ.area_flipValley idx hL hR]; omega

/-- Flipping a valley at `idx` composes `stepTag` with `Equiv.swap idx.castSucc idx.succ`. -/
theorem flipValley_stepTag (idx : Fin (2 * m + 1))
    (hL : γ.dir idx.castSucc = false) (hR : γ.dir idx.succ = true) :
    (γ.flipValley idx hL hR).stepTag = γ.stepTag ∘ Equiv.swap idx.castSucc idx.succ := by
  ext e; simp only [Function.comp_apply]
  by_cases he1 : e = idx.castSucc
  · subst he1; rw [Equiv.swap_apply_left, γ.stepTag_valley_succ idx hL hR]
    have hd : (γ.flipValley idx hL hR).dir idx.castSucc = true := by simp [hL]
    rw [(γ.flipValley idx hL hR).stepTag_of_dir_eq_true hd]
    apply congrArg Sum.inl; apply Fin.ext; dsimp only
    rw [γ.flipValley_col_of_ne idx hL hR ZigzagPeakDiamond.leftNb_ne_apex]; rfl
  · by_cases he2 : e = idx.succ
    · subst he2; rw [Equiv.swap_apply_right, γ.stepTag_valley_castSucc idx hL]
      have hd : (γ.flipValley idx hL hR).dir idx.succ = false := by simp [hR]
      rw [(γ.flipValley idx hL hR).stepTag_of_dir_eq_false hd]
      apply congrArg Sum.inr; apply Fin.ext; dsimp only
      change ((γ.flipValley idx hL hR).row (ZigzagPeakDiamond.apex idx)).val = _
      rw [γ.flipValley_row_apex idx hL hR]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne he1 he2]
      have hne_cs : e.castSucc ≠ ZigzagPeakDiamond.apex idx := fun h ↦ he2 <| Fin.ext <| by
        have h' := congrArg Fin.val h; change e.val = idx.val + 1 at h'; exact h'
      have hd : (γ.flipValley idx hL hR).dir e = γ.dir e := by
        rw [flipValley_dir, zigzagFlipDir_of_ne γ.dir idx he1 he2]
      by_cases hde : γ.dir e = true
      · rw [(γ.flipValley idx hL hR).stepTag_of_dir_eq_true (hd.trans hde),
          γ.stepTag_of_dir_eq_true hde]
        apply congrArg Sum.inl; apply Fin.ext; dsimp only
        rw [γ.flipValley_col_of_ne idx hL hR hne_cs]
      · have hde' := Bool.eq_false_iff.mpr hde
        rw [(γ.flipValley idx hL hR).stepTag_of_dir_eq_false (hd.trans hde'),
          γ.stepTag_of_dir_eq_false hde']
        apply congrArg Sum.inr; apply Fin.ext; dsimp only
        rw [γ.flipValley_row_of_ne idx hL hR hne_cs]

private lemma card_filter_dir_eq_true :
    (Finset.univ.filter (fun e : Fin (2 * m + 2) ↦ γ.dir e = true)).card = m + 1 := by
  rw [← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _)]
  have hbij : Function.Bijective
      (fun e : {e : Fin (2 * m + 2) // γ.dir e = true} ↦
        (⟨(γ.col e.1.castSucc).val, γ.col_castSucc_lt_of_dir_eq_true e.2⟩ : Fin (m + 1))) := by
    refine ⟨fun e₁ e₂ h ↦ Subtype.ext (γ.stepTag_injective ?_), fun j ↦ ?_⟩
    · rw [γ.stepTag_of_dir_eq_true e₁.2, γ.stepTag_of_dir_eq_true e₂.2]; exact congrArg Sum.inl h
    · obtain ⟨e, he⟩ := γ.stepTag_bijective.2 (Sum.inl j)
      by_cases hd : γ.dir e = true
      · rw [γ.stepTag_of_dir_eq_true hd] at he; injection he with hj; exact ⟨⟨e, hd⟩, hj⟩
      · rw [γ.stepTag_of_dir_eq_false (Bool.eq_false_iff.mpr hd)] at he; cases he
  exact (Fintype.card_of_bijective hbij).trans (Fintype.card_fin (m + 1))

end StaircasePath

/-- Explicit formula for `(botStaircase m).stepTag` at `e : Fin (2 * m + 2)`. -/
theorem botStaircase_stepTag (m : ℕ) (e : Fin (2 * m + 2)) :
    (botStaircase m).stepTag e =
      if e.val % 2 = 0 then Sum.inl ⟨e.val / 2, by omega⟩ else Sum.inr ⟨e.val / 2, by omega⟩ := by
  by_cases h : e.val % 2 = 0
  · have hd : (botStaircase m).dir e = true := by rw [botStaircase_dir, decide_eq_true_iff]; exact h
    rw [(botStaircase m).stepTag_of_dir_eq_true hd, ite_eq_left h]
    apply congrArg Sum.inl; apply Fin.ext; dsimp [Fin.val_castSucc]; omega
  · have hd : (botStaircase m).dir e = false := by
      rw [botStaircase_dir, decide_eq_false_iff_not]; exact h
    rw [(botStaircase m).stepTag_of_dir_eq_false hd, ite_eq_right h]
    apply congrArg Sum.inr; apply Fin.ext; dsimp [Fin.val_castSucc]

@[simp] theorem botStaircase_stepTag_even {m : ℕ} (i : Fin (m + 1)) :
    (botStaircase m).stepTag ⟨2 * i.val, by omega⟩ = Sum.inl i := by
  rw [botStaircase_stepTag, ite_eq_left (by dsimp; omega)]
  apply congrArg Sum.inl; apply Fin.ext; dsimp; omega

@[simp] theorem botStaircase_stepTag_odd {m : ℕ} (i : Fin (m + 1)) :
    (botStaircase m).stepTag ⟨2 * i.val + 1, by omega⟩ = Sum.inr i := by
  rw [botStaircase_stepTag, ite_eq_right (by dsimp; omega)]
  apply congrArg Sum.inr; apply Fin.ext; dsimp; omega

/-- Explicit formula for `(topStaircase m).stepTag` at `e : Fin (2 * m + 2)`. -/
theorem topStaircase_stepTag (m : ℕ) (e : Fin (2 * m + 2)) :
    (topStaircase m).stepTag e =
      if h : e.val < m + 1 then Sum.inl ⟨e.val, h⟩
      else Sum.inr ⟨e.val - (m + 1), by omega⟩ := by
  by_cases h : e.val < m + 1
  · have hd : (topStaircase m).dir e = true := by rw [topStaircase_dir, decide_eq_true_iff]; exact h
    rw [(topStaircase m).stepTag_of_dir_eq_true hd, dite_eq_left h]
    apply congrArg Sum.inl; apply Fin.ext; dsimp [Fin.val_castSucc]; omega
  · have hd : (topStaircase m).dir e = false := by
      rw [topStaircase_dir, decide_eq_false_iff_not]; exact h
    rw [(topStaircase m).stepTag_of_dir_eq_false hd, dite_eq_right h]
    apply congrArg Sum.inr; apply Fin.ext; dsimp [Fin.val_castSucc]

@[simp] theorem topStaircase_stepTag_left {m : ℕ} (j : Fin (m + 1)) :
    (topStaircase m).stepTag ⟨j.val, by omega⟩ = Sum.inl j := by
  rw [topStaircase_stepTag, dite_eq_left j.isLt]

@[simp] theorem topStaircase_stepTag_right {m : ℕ} (i : Fin (m + 1)) :
    (topStaircase m).stepTag ⟨m + 1 + i.val, by omega⟩ = Sum.inr i := by
  rw [topStaircase_stepTag, dite_eq_right (by dsimp; omega)]
  apply congrArg Sum.inr; apply Fin.ext; dsimp; omega

/-- Every staircase path `γ : StaircasePath m` either contains a valley
(`γ.dir idx.castSucc = false` and `γ.dir idx.succ = true`) or equals `topStaircase m`. -/
theorem exists_valley_or_eq_topStaircase {m : ℕ} (γ : StaircasePath m) :
    (∃ idx : Fin (2 * m + 1), γ.dir idx.castSucc = false ∧ γ.dir idx.succ = true) ∨
      γ = topStaircase m := by
  by_cases hval : ∃ idx : Fin (2 * m + 1), γ.dir idx.castSucc = false ∧ γ.dir idx.succ = true
  · exact Or.inl hval
  · refine Or.inr (StaircasePath.ext_dir (funext fun e ↦ ?_))
    have hanti : ∀ {e₁ e₂ : Fin (2 * m + 2)}, e₁ ≤ e₂ → γ.dir e₁ = false → γ.dir e₂ = false := by
      intro e₁ e₂; induction e₂ using Fin.induction with
      | zero => intro hle h0; cases le_antisymm hle (Fin.zero_le e₁); exact h0
      | succ idx ih =>
        intro hle h1
        rcases eq_or_ne e₁ idx.succ with rfl | hne
        · exact h1
        · have he₁ : e₁ ≤ idx.castSucc := by
            have : e₁.val ≠ idx.val + 1 := fun hv ↦ hne (Fin.ext hv)
            simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hle ⊢; omega
          by_contra hs; exact hval ⟨idx, ih he₁ h1, Bool.eq_true_of_not_eq_false hs⟩
    have hcard := γ.card_filter_dir_eq_true; rw [topStaircase_dir]
    by_cases hlt : e.val < m + 1
    · rw [decide_eq_true hlt]; by_contra hf
      have hsub : Finset.univ.filter (fun e' : Fin (2 * m + 2) ↦ γ.dir e' = true) ⊆
          Finset.Iio e := fun e' he' ↦ Finset.mem_Iio.mpr <| lt_of_not_ge fun hge ↦ by
        have ht := (Finset.mem_filter.mp he').2
        rw [hanti hge (Bool.eq_false_iff.mpr hf)] at ht; exact Bool.false_ne_true ht
      have hc := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio e); omega
    · rw [decide_eq_false hlt]; by_contra ht
      have htrue := Bool.eq_true_of_not_eq_false ht
      have hsub : Finset.Iic e ⊆
          Finset.univ.filter (fun e' : Fin (2 * m + 2) ↦ γ.dir e' = true) := fun e' he' ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ e', by
          by_contra hf'
          rw [hanti (Finset.mem_Iic.mp he') (Bool.eq_false_iff.mpr hf')] at htrue
          exact Bool.false_ne_true htrue⟩
      have hc := (Fin.card_Iic e).symm.trans_le (Finset.card_le_card hsub); omega

end Papers.arxiv_1904_02626
