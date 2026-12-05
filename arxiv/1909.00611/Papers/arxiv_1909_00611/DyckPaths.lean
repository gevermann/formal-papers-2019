module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Dyck Paths and Bounded East--North Lattice Paths

Combinatorics of unweighted East--North lattice paths on $\mathbb{Z}^2$, lattice paths bounded
between monotone integer lower and upper step-height profiles, and Dyck lattice paths from $(0, 0)$
to $(n, n)$ staying in the region $0 \le y \le x$.

## Main declarations

- `Papers.arxiv_1909_00611.card_latticePath_of_le`,
  `Papers.arxiv_1909_00611.card_latticePath_of_not_le`: binomial cardinality
  $\binom{(x_1 - x_0) + (y_1 - y_0)}{x_1 - x_0}$ of unweighted East--North lattice paths on
  $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.arxiv_1909_00611.IsBoundedLatticePath`,
  `Papers.arxiv_1909_00611.BoundedLatticePath`,
  `Papers.arxiv_1909_00611.boundedLatticePathEquivMonotone`: East--North lattice paths from
  $(0, b_1)$ to $(n, a_n)$ whose horizontal step heights satisfy $b_i \le y_i \le a_i$, and their
  canonical bijection with monotone integer sequences bounded between $b$ and $a$.
- `Papers.arxiv_1909_00611.IsDyckLatticePath`, `Papers.arxiv_1909_00611.DyckLatticePath`,
  `Papers.arxiv_1909_00611.isDyckLatticePath_iff_eastHeight`: East--North lattice paths from
  $(0, 0)$ to $(n, n)$ satisfying $0 \le y \le x$ at every vertex, and their horizontal step-height
  characterization $0 \le y_i \le i$.
- `Papers.arxiv_1909_00611.dyckLatticePathEquivDyckWord`,
  `Papers.arxiv_1909_00611.card_dyckLatticePath`: explicit bijection between `DyckLatticePath`
  and `DyckWord` of semilength $n$, yielding `Fintype.card (DyckLatticePath n) = catalan n`.
- `Papers.arxiv_1909_00611.dyckLatticePathEquivMonotone`,
  `Papers.arxiv_1909_00611.dyckLatticePathEquivBounded`: canonical bijections identifying
  `DyckLatticePath` with monotone integer step profiles $0 \le y_i \le i$ and with bounded lattice
  paths for $b = (0, \dots, 0)$ and $a = (0, 1, \dots, n - 1)$.
- `Papers.arxiv_1909_00611.card_dyckLatticePath_three`,
  `Papers.arxiv_1909_00611.exists_latticePath_not_isDyckLatticePath_three`: concrete benchmark
  evaluation $C_3 = 5$ and separation witness for $(0, 0) \to (3, 3)$.

## Source correspondence

Formalizes the lattice path, bounded horizontal-step profile, and Dyck path foundations of
Jishe Feng, Cunqin Shi, and Huani Zhao, *Two deformed Pascal's triangles and its new properties*,
`arXiv:1909.00611` (submitted 2019-09-02, revised 2020-09-26; `main.tex`, Sections 2--3,
lines 191--229):
- Unweighted East--North lattice path enumeration on $\mathbb{Z}^2$:
  `Papers.arxiv_1909_00611.card_latticePath_of_le`,
  `Papers.arxiv_1909_00611.card_latticePath_of_not_le`.
- Bounded East--North lattice paths $L((0, b_1) \to (n, a_n) : \mathbf{b} \le y \le \mathbf{a})$
  (`main.tex`, lines 198--218): `Papers.arxiv_1909_00611.IsBoundedLatticePath`,
  `Papers.arxiv_1909_00611.BoundedLatticePath`,
  `Papers.arxiv_1909_00611.boundedLatticePathEquivMonotone`.
- Dyck paths from $(0, 0)$ to $(n, n)$ never exceeding $y = x$, Catalan enumeration, and reduction
  to horizontal step heights in $[0, i]$ (`main.tex`, lines 191--197 and 224--229):
  `Papers.arxiv_1909_00611.IsDyckLatticePath`, `Papers.arxiv_1909_00611.DyckLatticePath`,
  `Papers.arxiv_1909_00611.dyckLatticePathEquivDyckWord`,
  `Papers.arxiv_1909_00611.card_dyckLatticePath`,
  `Papers.arxiv_1909_00611.dyckLatticePathEquivMonotone`,
  `Papers.arxiv_1909_00611.dyckLatticePathEquivBounded`.

## Implementation notes

See `README.md` (`## Formalization Notes` §3) for indexing conventions in Section 3 (`main.tex`,
lines 224--227): an East--North path from $(0, 0)$ to $(n, n)$ has $n$ horizontal steps indexed
$0 \le i \le n - 1$, so the length-$n$ upper profile is $(0, 1, \dots, n - 1)$. In
`Papers.arxiv_1909_00611.dyckLatticePathEquivBounded`, removing the terminal vertical run of North
steps along column $x = n$ gives the exact bijection onto bounded paths from $(0, 0)$ to
$(n, n - 1)$ with upper bound $a_i = i$ for $i \in \{0, \dots, n - 1\}$.
-/

@[expose] public section

namespace Papers.arxiv_1909_00611

open PaperLib

/-! ### Unweighted Lattice Path Cardinality on `ℤ × ℤ` -/

/-- The number of East--North lattice paths from `A` to `E` in `ℤ × ℤ` with `A.1 ≤ E.1` and
`A.2 ≤ E.2` equals the binomial coefficient
`Nat.choose ((E.1 - A.1 + (E.2 - A.2)).toNat) (E.1 - A.1).toNat`. -/
theorem card_latticePath_of_le {A E : ℤ × ℤ} (hx : A.1 ≤ E.1) (hy : A.2 ≤ E.2) :
    Fintype.card (CylindricPartition.LatticePath A E) =
      Nat.choose ((E.1 - A.1 + (E.2 - A.2)).toNat) (E.1 - A.1).toNat := by
  have hsum :=
    CylindricPartition.LatticePath.sum_zpow_eastHeightSum_eq_qBinom (q := (1 : ℚ)) one_ne_zero hx hy
  simp only [one_zpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul,
    QAnalogue.qBinom_one_left] at hsum
  exact Nat.cast_injective hsum

/-- When `¬ (A.1 ≤ E.1 ∧ A.2 ≤ E.2)`, there are zero East--North lattice paths from `A` to `E`. -/
theorem card_latticePath_of_not_le {A E : ℤ × ℤ} (h : ¬ (A.1 ≤ E.1 ∧ A.2 ≤ E.2)) :
    Fintype.card (CylindricPartition.LatticePath A E) = 0 := by
  have : IsEmpty (CylindricPartition.LatticePath A E) :=
    CylindricPartition.LatticePath.isEmpty_of_not_le h
  exact Fintype.card_eq_zero

/-! ### Bounded Lattice Paths Between Lower and Upper Step-Height Profiles -/

/-- An East--North lattice path `P` from `(0, b 0)` to `(n, a (n - 1))` (for `1 ≤ n`) is bounded
between `b` and `a` if for every `i : Fin n`, the `i`-th horizontal (East) step height lies in the
closed interval `[b i, a i]`. -/
def IsBoundedLatticePath {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℤ)
    (P : CylindricPartition.LatticePath (0, b ⟨0, by omega⟩) ((n : ℤ), a ⟨n - 1, by omega⟩)) :
    Prop :=
  ∀ i : Fin n, b i ≤ P.eastHeight ⟨i.val, by omega⟩ ∧ P.eastHeight ⟨i.val, by omega⟩ ≤ a i

/-- Explicit unfolding of `IsBoundedLatticePath`. -/
theorem isBoundedLatticePath_def {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℤ)
    (P : CylindricPartition.LatticePath (0, b ⟨0, by omega⟩) ((n : ℤ), a ⟨n - 1, by omega⟩)) :
    IsBoundedLatticePath hn a b P =
      (∀ i : Fin n, b i ≤ P.eastHeight ⟨i.val, by omega⟩ ∧ P.eastHeight ⟨i.val, by omega⟩ ≤ a i) :=
  rfl

@[simp, grind =]
theorem isBoundedLatticePath_iff {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℤ)
    (P : CylindricPartition.LatticePath (0, b ⟨0, by omega⟩) ((n : ℤ), a ⟨n - 1, by omega⟩)) :
    IsBoundedLatticePath hn a b P ↔
      ∀ i : Fin n, b i ≤ P.eastHeight ⟨i.val, by omega⟩ ∧ P.eastHeight ⟨i.val, by omega⟩ ≤ a i :=
  Iff.rfl

/-- Decidable predicate instance for `IsBoundedLatticePath`. -/
instance instDecidablePredIsBoundedLatticePath {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℤ) :
    DecidablePred (IsBoundedLatticePath hn a b) :=
  fun P ↦ by rw [isBoundedLatticePath_iff]; infer_instance

/-- Subtype of East--North lattice paths from `(0, b 0)` to `(n, a (n - 1))` whose horizontal step
heights are bounded pointwise between `b` and `a`. -/
abbrev BoundedLatticePath {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℤ) : Type :=
  {P : CylindricPartition.LatticePath (0, b ⟨0, by omega⟩) ((n : ℤ), a ⟨n - 1, by omega⟩) //
    IsBoundedLatticePath hn a b P}

/-- Explicit bijection between `BoundedLatticePath hn a b` (for monotone profiles `a`, `b` with
`b ≤ a`) and monotone sequences `y : Fin n → ℤ` satisfying `b i ≤ y i ≤ a i` for all `i : Fin n`. -/
def boundedLatticePathEquivMonotone {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hba : ∀ i, b i ≤ a i) :
    BoundedLatticePath hn a b ≃ {y : Fin n → ℤ // Monotone y ∧ ∀ i, b i ≤ y i ∧ y i ≤ a i} where
  toFun P :=
    ⟨fun i ↦ P.1.eastHeight ⟨i.val, by omega⟩,
      fun i j hij ↦ P.1.eastHeight_mono (by simp only [Fin.mk_le_mk]; exact hij),
      P.2⟩
  invFun y :=
    let hx : ((0, b ⟨0, by omega⟩) : ℤ × ℤ).1 ≤ ((n : ℤ), a ⟨n - 1, by omega⟩).1 :=
      Nat.cast_nonneg n
    let hy : ((0, b ⟨0, by omega⟩) : ℤ × ℤ).2 ≤ ((n : ℤ), a ⟨n - 1, by omega⟩).2 :=
      le_trans (hb (Nat.zero_le _)) (hba ⟨n - 1, by omega⟩)
    let f : {h : Fin ((((n : ℤ), a ⟨n - 1, by omega⟩).1 - (0, b ⟨0, by omega⟩).1).toNat) → ℤ //
        Monotone h ∧ ∀ t, b ⟨0, by omega⟩ ≤ h t ∧ h t ≤ a ⟨n - 1, by omega⟩} :=
      ⟨fun t ↦ y.1 ⟨t.val, by have ht := t.isLt; dsimp only at ht; omega⟩,
        fun t₁ t₂ h12 ↦ y.2.1 (by simp only [Fin.mk_le_mk]; exact h12),
        fun t ↦ by
          let idx : Fin n := ⟨t.val, by have ht := t.isLt; dsimp only at ht; omega⟩
          refine ⟨le_trans (hb (Nat.zero_le idx.val)) (y.2.2 idx).1,
            le_trans (y.2.2 idx).2 (ha ?_)⟩
          simp only [Fin.le_iff_val_le_val]
          have ht := idx.isLt
          omega⟩
    ⟨(CylindricPartition.LatticePath.equivMonotone hx hy).symm f, fun i ↦ by
      have happ :=
        CylindricPartition.LatticePath.equivMonotone_apply hx hy
          ((CylindricPartition.LatticePath.equivMonotone hx hy).symm f)
          ⟨i.val, by dsimp only; omega⟩
      rw [Equiv.apply_symm_apply] at happ
      exact happ ▸ y.2.2 i⟩
  left_inv P := by
    apply Subtype.ext
    have hx : ((0, b ⟨0, by omega⟩) : ℤ × ℤ).1 ≤ ((n : ℤ), a ⟨n - 1, by omega⟩).1 :=
      Nat.cast_nonneg n
    have hy : ((0, b ⟨0, by omega⟩) : ℤ × ℤ).2 ≤ ((n : ℤ), a ⟨n - 1, by omega⟩).2 :=
      le_trans (hb (Nat.zero_le _)) (hba ⟨n - 1, by omega⟩)
    apply (CylindricPartition.LatticePath.equivMonotone hx hy).injective
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    dsimp only
    have hx : ((0, b ⟨0, by omega⟩) : ℤ × ℤ).1 ≤ ((n : ℤ), a ⟨n - 1, by omega⟩).1 :=
      Nat.cast_nonneg n
    have hy : ((0, b ⟨0, by omega⟩) : ℤ × ℤ).2 ≤ ((n : ℤ), a ⟨n - 1, by omega⟩).2 :=
      le_trans (hb (Nat.zero_le _)) (hba ⟨n - 1, by omega⟩)
    rw [← CylindricPartition.LatticePath.equivMonotone_apply hx hy, Equiv.apply_symm_apply]

@[simp, grind =]
theorem boundedLatticePathEquivMonotone_apply {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hba : ∀ i, b i ≤ a i)
    (P : BoundedLatticePath hn a b) (i : Fin n) :
    (boundedLatticePathEquivMonotone hn ha hb hba P).1 i = P.1.eastHeight ⟨i.val, by omega⟩ :=
  rfl

/-! ### Dyck Lattice Paths on `ℤ × ℤ` and Bijection with `DyckWord` -/

/-- An East--North lattice path `P` from `(0, 0)` to `(n, n)` is a Dyck lattice path if every
visited vertex `(x, y)` satisfies `0 ≤ y` and `y ≤ x` (never going below the `x`-axis or above the
diagonal `y = x`). -/
def IsDyckLatticePath (n : ℕ)
    (P : CylindricPartition.LatticePath (0, 0) ((n : ℤ), (n : ℤ))) : Prop :=
  ∀ k ≤ P.steps.length, 0 ≤ (P.vertex k).2 ∧ (P.vertex k).2 ≤ (P.vertex k).1

/-- Explicit unfolding of `IsDyckLatticePath`. -/
theorem isDyckLatticePath_def (n : ℕ)
    (P : CylindricPartition.LatticePath (0, 0) ((n : ℤ), (n : ℤ))) :
    IsDyckLatticePath n P =
      (∀ k ≤ P.steps.length, 0 ≤ (P.vertex k).2 ∧ (P.vertex k).2 ≤ (P.vertex k).1) :=
  rfl

@[simp, grind =]
theorem isDyckLatticePath_iff (n : ℕ)
    (P : CylindricPartition.LatticePath (0, 0) ((n : ℤ), (n : ℤ))) :
    IsDyckLatticePath n P ↔
      ∀ k ≤ P.steps.length, 0 ≤ (P.vertex k).2 ∧ (P.vertex k).2 ≤ (P.vertex k).1 :=
  Iff.rfl

/-- Decidable predicate instance for `IsDyckLatticePath`. -/
instance instDecidablePredIsDyckLatticePath (n : ℕ) :
    DecidablePred (IsDyckLatticePath n) :=
  fun P ↦ by
    rw [isDyckLatticePath_iff]
    exact Nat.decidableBallLE P.steps.length fun k _ ↦
      0 ≤ (P.vertex k).2 ∧ (P.vertex k).2 ≤ (P.vertex k).1

/-- Subtype of Dyck East--North lattice paths from `(0, 0)` to `(n, n)` in `ℤ × ℤ`. -/
abbrev DyckLatticePath (n : ℕ) : Type :=
  {P : CylindricPartition.LatticePath (0, 0) ((n : ℤ), (n : ℤ)) // IsDyckLatticePath n P}

/-- Step conversion sending East (`false`) to `DyckStep.U` and North (`true`) to `DyckStep.D`. -/
def boolToDyckStep (b : Bool) : DyckStep :=
  if b then DyckStep.D else DyckStep.U

/-- Unfolding of `boolToDyckStep`. -/
theorem boolToDyckStep_def (b : Bool) :
    boolToDyckStep b = if b then DyckStep.D else DyckStep.U := rfl

@[simp, grind =]
theorem boolToDyckStep_false : boolToDyckStep false = DyckStep.U := rfl

@[simp, grind =]
theorem boolToDyckStep_true : boolToDyckStep true = DyckStep.D := rfl

/-- Inverse step conversion sending `DyckStep.U` to East (`false`) and `DyckStep.D` to North
(`true`). -/
def dyckStepToBool : DyckStep → Bool
  | DyckStep.U => false
  | DyckStep.D => true

/-- Unfolding of `dyckStepToBool`. -/
theorem dyckStepToBool_def (s : DyckStep) :
    dyckStepToBool s = match s with | DyckStep.U => false | DyckStep.D => true := by
  cases s <;> rfl

@[simp, grind =]
theorem dyckStepToBool_U : dyckStepToBool DyckStep.U = false := rfl

@[simp, grind =]
theorem dyckStepToBool_D : dyckStepToBool DyckStep.D = true := rfl

@[simp]
private theorem dyckStepToBool_boolToDyckStep (b : Bool) :
    dyckStepToBool (boolToDyckStep b) = b := by
  cases b <;> rfl

@[simp]
private theorem boolToDyckStep_dyckStepToBool (s : DyckStep) :
    boolToDyckStep (dyckStepToBool s) = s := by
  cases s <;> rfl

private theorem count_U_map_boolToDyckStep (l : List Bool) :
    (l.map boolToDyckStep).count DyckStep.U = l.count false := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

private theorem count_D_map_boolToDyckStep (l : List Bool) :
    (l.map boolToDyckStep).count DyckStep.D = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

private theorem count_false_map_dyckStepToBool (l : List DyckStep) :
    (l.map dyckStepToBool).count false = l.count DyckStep.U := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih]

private theorem count_true_map_dyckStepToBool (l : List DyckStep) :
    (l.map dyckStepToBool).count true = l.count DyckStep.D := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih]

/-- Explicit bijection between `DyckLatticePath n` and `DyckWord`s of semilength `n`, mapping
`false` (East `(1, 0)`) to `DyckStep.U` and `true` (North `(0, 1)`) to `DyckStep.D`. -/
def dyckLatticePathEquivDyckWord (n : ℕ) :
    DyckLatticePath n ≃ {w : DyckWord // w.semilength = n} where
  toFun P :=
    ⟨{ toList := P.1.steps.map boolToDyckStep
       count_U_eq_count_D := by
         rw [count_U_map_boolToDyckStep, count_D_map_boolToDyckStep]
         have hf := P.1.count_false
         have ht := P.1.count_true
         omega
       count_D_le_count_U := fun i ↦ by
         rw [← List.map_take, count_U_map_boolToDyckStep, count_D_map_boolToDyckStep]
         have htake : P.1.steps.take i = P.1.steps.take (min i P.1.steps.length) := by
           rcases le_total i P.1.steps.length with hi | hi
           · rw [Nat.min_eq_left hi]
           · rw [Nat.min_eq_right hi, List.take_of_length_le hi, List.take_of_length_le le_rfl]
         rw [htake]
         have hdyck := (P.2 (min i P.1.steps.length) (Nat.min_le_right _ _)).2
         simp only [CylindricPartition.LatticePath.vertex_def,
           CylindricPartition.endPoint_def, zero_add] at hdyck
         omega },
      by
        change (P.1.steps.map boolToDyckStep).count DyckStep.U = n
        rw [count_U_map_boolToDyckStep]
        have hf := P.1.count_false
        omega⟩
  invFun w :=
    ⟨{ steps := w.1.toList.map dyckStepToBool
       endPoint_eq := by
         have hU : w.1.toList.count DyckStep.U = n := w.2
         have hD : w.1.toList.count DyckStep.D = n := w.1.count_U_eq_count_D.symm.trans hU
         ext <;> simp [CylindricPartition.endPoint_def, count_false_map_dyckStepToBool,
           count_true_map_dyckStepToBool, hU, hD] },
      fun k _ ↦ by
        simp only [CylindricPartition.LatticePath.vertex_def,
          CylindricPartition.endPoint_def, zero_add, ← List.map_take,
          count_false_map_dyckStepToBool, count_true_map_dyckStepToBool]
        have hle := w.1.count_D_le_count_U k
        exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hle⟩⟩
  left_inv P := by
    apply Subtype.ext
    apply CylindricPartition.LatticePath.ext
    simp [List.map_map, Function.comp_def]
  right_inv w := by
    apply Subtype.ext
    apply DyckWord.ext
    simp [List.map_map, Function.comp_def]

@[simp, grind =]
theorem dyckLatticePathEquivDyckWord_apply (n : ℕ) (P : DyckLatticePath n) :
    ((dyckLatticePathEquivDyckWord n P).1 : List DyckStep) = P.1.steps.map boolToDyckStep :=
  rfl

@[simp, grind =]
theorem dyckLatticePathEquivDyckWord_symm_apply (n : ℕ) (w : {w : DyckWord // w.semilength = n}) :
    ((dyckLatticePathEquivDyckWord n).symm w).1.steps = w.1.toList.map dyckStepToBool :=
  rfl

/-- The number of Dyck lattice paths from `(0, 0)` to `(n, n)` equals the `n`-th Catalan number
`catalan n`. -/
@[simp]
theorem card_dyckLatticePath (n : ℕ) : Fintype.card (DyckLatticePath n) = catalan n := by
  rw [Fintype.card_congr (dyckLatticePathEquivDyckWord n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-! ### Step-Height Characterization and Reduction to Bounded Lattice Paths -/

/-- Horizontal step-height characterization of Dyck lattice paths: a lattice path `P` from `(0, 0)`
to `(n, n)` satisfies `IsDyckLatticePath n P` if and only if for every `t`, its `t`-th horizontal
step height lies in `[0, t]`. -/
theorem isDyckLatticePath_iff_eastHeight (n : ℕ)
    (P : CylindricPartition.LatticePath (0, 0) ((n : ℤ), (n : ℤ))) :
    IsDyckLatticePath n P ↔
      ∀ t : Fin (((n : ℤ) - 0).toNat), 0 ≤ P.eastHeight t ∧ P.eastHeight t ≤ (t.val : ℤ) := by
  constructor
  · intro hP t
    have hpt : ((t.val : ℤ), P.eastHeight t) ∈ P.vertices := by
      rw [P.mem_vertices_iff]
      have hyMax : P.yMax (t.val : ℤ) = P.eastHeight t := by
        rw [P.yMax_def, dite_eq_left_of_eq_true (eq_true ⟨Nat.cast_nonneg _, by
          dsimp only; exact Nat.cast_lt.mpr (by have := t.isLt; omega)⟩)]
        congr 1
      refine ⟨Nat.cast_nonneg _, by dsimp only; omega, ?_, by rw [hyMax]⟩
      rw [← hyMax]
      exact P.yMin_le_yMax _
    rcases P.mem_vertices.mp hpt with ⟨k, hk, hvk⟩
    have hdyck := hP k hk
    rw [hvk] at hdyck
    exact hdyck
  · intro hEH k hk
    have hmem : P.vertex k ∈ P.vertices := P.mem_vertices.mpr ⟨k, hk, rfl⟩
    have hbd := P.mem_vertices_bounds hmem
    refine ⟨P.vertex_le_snd k, ?_⟩
    set x := (P.vertex k).1
    set y := (P.vertex k).2
    rcases eq_or_lt_of_le hbd.2.1 with hxE | hxlt
    · have hy_le : y ≤ (n : ℤ) := P.vertex_snd_le_end k
      dsimp only at hxE
      omega
    · have hyMax : P.yMax x = P.eastHeight ⟨(x - 0).toNat, by omega⟩ := by
        rw [P.yMax_def, dite_eq_left_of_eq_true (eq_true ⟨hbd.1, hxlt⟩)]
      have hEH_x := (hEH ⟨(x - 0).toNat, by omega⟩).2
      dsimp only at hbd hyMax hEH_x
      omega

/-- Explicit bijection between `DyckLatticePath n` and monotone sequences `y : Fin n → ℤ`
satisfying `0 ≤ y i ∧ y i ≤ (i : ℤ)` for all `i : Fin n` (valid for all `n : ℕ`, including
`n = 0`). -/
def dyckLatticePathEquivMonotone (n : ℕ) :
    DyckLatticePath n ≃ {y : Fin n → ℤ // Monotone y ∧ ∀ i : Fin n, 0 ≤ y i ∧ y i ≤ (i : ℤ)} where
  toFun P :=
    ⟨fun i ↦ P.1.eastHeight ⟨i.val, by omega⟩,
      fun i j hij ↦ P.1.eastHeight_mono (by simp only [Fin.mk_le_mk]; exact hij),
      fun i ↦ (isDyckLatticePath_iff_eastHeight n P.1).mp P.2 ⟨i.val, by omega⟩⟩
  invFun y :=
    let hx : ((0, 0) : ℤ × ℤ).1 ≤ ((n : ℤ), (n : ℤ)).1 := Nat.cast_nonneg n
    let f : {h : Fin ((((n : ℤ), (n : ℤ)).1 - (0, 0).1).toNat) → ℤ //
        Monotone h ∧ ∀ t, (0 : ℤ) ≤ h t ∧ h t ≤ (n : ℤ)} :=
      ⟨fun t ↦ y.1 ⟨t.val, by have ht := t.isLt; dsimp only at ht; omega⟩,
        fun t₁ t₂ h12 ↦ y.2.1 (by simp only [Fin.mk_le_mk]; exact h12),
        fun t ↦ by
          have htlt := t.isLt
          dsimp only at htlt
          have ht := y.2.2 ⟨t.val, by omega⟩
          exact ⟨ht.1, le_trans ht.2 (by dsimp only; omega)⟩⟩
    ⟨(CylindricPartition.LatticePath.equivMonotone hx hx).symm f, by
      rw [isDyckLatticePath_iff_eastHeight]
      intro t
      have happ :=
        CylindricPartition.LatticePath.equivMonotone_apply hx hx
          ((CylindricPartition.LatticePath.equivMonotone hx hx).symm f) t
      rw [Equiv.apply_symm_apply] at happ
      exact happ ▸ y.2.2 ⟨t.val, by omega⟩⟩
  left_inv P := by
    apply Subtype.ext
    have hx : ((0, 0) : ℤ × ℤ).1 ≤ ((n : ℤ), (n : ℤ)).1 := Nat.cast_nonneg n
    apply (CylindricPartition.LatticePath.equivMonotone hx hx).injective
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    dsimp only
    have hx : ((0, 0) : ℤ × ℤ).1 ≤ ((n : ℤ), (n : ℤ)).1 := Nat.cast_nonneg n
    rw [← CylindricPartition.LatticePath.equivMonotone_apply hx hx, Equiv.apply_symm_apply]

@[simp, grind =]
theorem dyckLatticePathEquivMonotone_apply (n : ℕ) (P : DyckLatticePath n) (i : Fin n) :
    (dyckLatticePathEquivMonotone n P).1 i = P.1.eastHeight ⟨i.val, by omega⟩ :=
  rfl

/-- For `1 ≤ n`, Dyck lattice paths from `(0, 0)` to `(n, n)` are in canonical bijection with
bounded lattice paths from `(0, 0)` to `(n, n - 1)` having horizontal step-height bounds
`0 ≤ y_i ≤ i` for `i : Fin n`. -/
def dyckLatticePathEquivBounded {n : ℕ} (hn : 1 ≤ n) :
    DyckLatticePath n ≃
      BoundedLatticePath hn (fun i : Fin n ↦ (i : ℤ)) (fun _ : Fin n ↦ 0) :=
  (dyckLatticePathEquivMonotone n).trans
    (boundedLatticePathEquivMonotone hn
      (fun _ _ hij ↦ Nat.cast_le.mpr hij)
      (fun _ _ _ ↦ le_rfl)
      (fun i ↦ Nat.cast_nonneg i.val)).symm

/-- Step-height compatibility of `dyckLatticePathEquivBounded`: both paths have identical `i`-th
horizontal step heights for every `i : Fin n`. -/
@[simp, grind =]
theorem dyckLatticePathEquivBounded_eastHeight {n : ℕ} (hn : 1 ≤ n)
    (P : DyckLatticePath n) (i : Fin n) :
    (dyckLatticePathEquivBounded hn P).1.eastHeight i =
      P.1.eastHeight i := by
  have ha : Monotone (fun j : Fin n ↦ (j : ℤ)) := fun _ _ hij ↦ Nat.cast_le.mpr hij
  have hb : Monotone (fun _ : Fin n ↦ (0 : ℤ)) := fun _ _ _ ↦ le_rfl
  have hba : ∀ j : Fin n, (0 : ℤ) ≤ (j : ℤ) := fun j ↦ Nat.cast_nonneg j.val
  have h := boundedLatticePathEquivMonotone_apply hn ha hb hba (dyckLatticePathEquivBounded hn P) i
  simp only [Fin.eta] at h
  rw [← h]
  change (boundedLatticePathEquivMonotone hn ha hb hba
    ((boundedLatticePathEquivMonotone hn ha hb hba).symm (dyckLatticePathEquivMonotone n P))).1 i =
    P.1.eastHeight i
  rw [Equiv.apply_symm_apply, dyckLatticePathEquivMonotone_apply]
  rfl

/-- Inverse step-height compatibility of `dyckLatticePathEquivBounded`: the corresponding Dyck
lattice path preserves the `i`-th horizontal step height for every `i : Fin n`. -/
@[simp, grind =]
theorem dyckLatticePathEquivBounded_symm_eastHeight {n : ℕ} (hn : 1 ≤ n)
    (Q : BoundedLatticePath hn (fun i : Fin n ↦ (i : ℤ)) (fun _ : Fin n ↦ 0)) (i : Fin n) :
    ((dyckLatticePathEquivBounded hn).symm Q).1.eastHeight i =
      Q.1.eastHeight i := by
  have h := dyckLatticePathEquivBounded_eastHeight hn ((dyckLatticePathEquivBounded hn).symm Q) i
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-! ### Non-Vacuity and Separation Benchmarks -/

/-- Concrete enumeration benchmark: there are `5` Dyck lattice paths from `(0, 0)` to `(3, 3)`. -/
theorem card_dyckLatticePath_three : Fintype.card (DyckLatticePath 3) = 5 := by
  rw [card_dyckLatticePath, catalan_three]

/-- Separation benchmark: there exists an East--North lattice path from `(0, 0)` to `(3, 3)` that
is not a Dyck lattice path (crossing above the diagonal `y = x` on its first step). -/
theorem exists_latticePath_not_isDyckLatticePath_three :
    ∃ P : CylindricPartition.LatticePath (0, 0) (3, 3), ¬ IsDyckLatticePath 3 P :=
  ⟨⟨[true, true, true, false, false, false], by decide⟩, by decide⟩

end Papers.arxiv_1909_00611

end
