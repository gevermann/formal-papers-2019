module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Gadgil, "Homogeneous length
   functions on Groups: Intertwined computer & human proofs", arXiv:1904.05214 (v1),
   https://arxiv.org/abs/1904.05214. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Papers.arxiv_1904_05214.Basic
public import Papers.arxiv_1904_05214.MaximalLengths
public import Papers.arxiv_1904_05214.RecursiveAlgorithm

import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Generator Symmetries, Orbit Counts, and Asymptotic Usefulness Ratios

Formalization of Section 3.8 of Siddhartha Gadgil, *"Homogeneous length functions on Groups:
Intertwined computer & human proofs"* (`arXiv:1904.05214v1`).

## Main declarations

- `Papers.arxiv_1904_05214.usefulnessRatio`, `Papers.arxiv_1904_05214.one_le_usefulnessRatio`,
  `Papers.arxiv_1904_05214.maxConjLength_le_usefulnessRatio_mul`,
  `Papers.arxiv_1904_05214.usefulnessRatio_eq_one_iff`: the usefulness ratio $\rho(g, n)$ of a
  homogeneity pair $(g, n)$ and its sharp upper-bound property on $l_c(h) / l_b(h; \{(g, n)\})$.
- `Papers.arxiv_1904_05214.not_isConj_genB_pow_mul_genA`,
  `Papers.arxiv_1904_05214.isConj_mul_zpow_swap`,
  `Papers.arxiv_1904_05214.inv_mul_zpow`: refutation of the claim that $b^k a$ is conjugate to
  $a^{-1} b^k$, together with the true conjugacy $b^k a \sim a b^k$ and inverse identity.
- `Papers.arxiv_1904_05214.GenSym`, `Papers.arxiv_1904_05214.genSymEquiv`,
  `Papers.arxiv_1904_05214.CycWord`, `Papers.arxiv_1904_05214.cycSymSetoid`,
  `Papers.arxiv_1904_05214.card_cycSymQuot_one`,
  `Papers.arxiv_1904_05214.card_cycSymQuot_two`,
  `Papers.arxiv_1904_05214.card_cycSymQuot_three`,
  `Papers.arxiv_1904_05214.card_cycSymQuot_four`: generator-inversion/swap symmetries,
  cyclic shifts, and exact orbit counts `1`, `2`, `2`, `6` for cyclically reduced words of
  lengths `1`, `2`, `3`, `4`.
- `Papers.arxiv_1904_05214.abelianL1Seminorm`, `Papers.arxiv_1904_05214.isCommABClass`,
  `Papers.arxiv_1904_05214.maxHomogLength_eq_maxConjLength_of_length_le_four`,
  `Papers.arxiv_1904_05214.usefulnessRatio_mul_pow_le`,
  `Papers.arxiv_1904_05214.tendsto_usefulnessRatio_mul_pow`: equality $l_h(b) = l_c(b)$ for all
  words $b$ of length at most $4$ outside the symmetry class of
  $\alpha\beta\alpha^{-1}\beta^{-1}$, and asymptotic convergence $\rho(ab^k, n) \to 1$ as
  $k \to \infty$ uniformly in $n \ge 1$.

## Source correspondence

- `main.tex:458`: `usefulnessRatio`, `one_le_usefulnessRatio`,
  `maxConjLength_le_usefulnessRatio_mul`, `div_maxElemBoundLength_le_usefulnessRatio`,
  `usefulnessRatio_eq_one_iff`, `maxElemBoundLength_eq_maxConjLength_of_usefulnessRatio_eq_one`.
- `main.tex:460`: `not_isConj_genB_pow_mul_genA`, `isConj_mul_zpow_swap`, `inv_mul_zpow`.
- `main.tex:464`: `GenSym`, `genSymEquiv`, `maxHomogLength_genSymEquiv`,
  `maxConjLength_genSymEquiv`, `maxHomogLength_inv`, `maxConjLength_inv`,
  `maxHomogLength_mk_rotate`, `maxConjLength_mk_rotate`, `CycWord`, `cycSymEquiv`,
  `cycSymSetoid`, `card_cycSymQuot_one`, `card_cycSymQuot_two`, `card_cycSymQuot_three`,
  `card_cycSymQuot_four`, `length_reduceCyclically_lt_of_not_isCyclicallyReduced`.
- `main.tex:466`: `abelianL1Hom`, `abelianL1Seminorm`, `isCommABClass`,
  `maxHomogLength_eq_maxConjLength_of_length_le_four`,
  `one_le_maxHomogLength_of_length_le_four`, `usefulnessRatio_mul_pow_le`,
  `tendsto_usefulnessRatio_mul_pow`.

## Formalization notes

- Section 3.8 (`main.tex:460`): The text claims $b^k a$ is conjugate to $a^{-1} b^k$. This is false
  in `FreeGroup (Fin 2)` (`not_isConj_genB_pow_mul_genA`), as the abelianization exponent sum in
  $\alpha$ distinguishes $\beta^k \alpha$ from $\alpha^{-1} \beta^k$. The valid identities are
  conjugacy to $a b^k$ (`isConj_mul_zpow_swap`) and inversion $(b^k a)^{-1} = a^{-1} (b^{-1})^k$
  (`inv_mul_zpow`).
-/

public section

namespace Papers.arxiv_1904_05214

section UsefulnessRatio

private theorem groupSeminorm_pow_le {G : Type*} [Group G] (ℓ : GroupSeminorm G) (g : G) :
    ∀ n : ℕ, ℓ (g ^ n) ≤ (n : ℝ) * ℓ g
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (map_mul_le_add ℓ _ _).trans (add_le_add (groupSeminorm_pow_le ℓ g n) le_rfl)

/-- Usefulness ratio $\rho(g, n) = l_c(g) / (l_c(g^n) / n)$ of a homogeneity pair `(g, n)`. -/
noncomputable def usefulnessRatio (g : FreeGroup (Fin 2)) (n : ℕ) : ℝ :=
  maxConjLength g / (maxConjLength (g ^ n) / (n : ℝ))

/-- Definitional unfolding of `usefulnessRatio`. -/
theorem usefulnessRatio_def (g : FreeGroup (Fin 2)) (n : ℕ) :
    usefulnessRatio g n = maxConjLength g / (maxConjLength (g ^ n) / (n : ℝ)) := by
  rfl

private theorem div_maxConjLength_pow_pos {g : FreeGroup (Fin 2)} {n : ℕ}
    (hn : 0 < n) (hg : 0 < maxConjLength (g ^ n)) :
    0 < maxConjLength (g ^ n) / (n : ℝ) :=
  div_pos hg (Nat.cast_pos.mpr hn)

private theorem div_maxConjLength_pow_le {g : FreeGroup (Fin 2)} {n : ℕ} (hn : 0 < n) :
    maxConjLength (g ^ n) / (n : ℝ) ≤ maxConjLength g := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm, maxConjLength_def, maxConjLength_def]
  exact groupSeminorm_pow_le maxConjSeminorm g n

private theorem maxConjLength_pos_of_pow_pos {g : FreeGroup (Fin 2)} {n : ℕ}
    (hn : 0 < n) (hg : 0 < maxConjLength (g ^ n)) : 0 < maxConjLength g :=
  lt_of_lt_of_le (div_maxConjLength_pow_pos hn hg) (div_maxConjLength_pow_le hn)

/-- Whenever `0 < n` and `0 < maxConjLength (g ^ n)`, the usefulness ratio satisfies
`1 ≤ usefulnessRatio g n`. -/
theorem one_le_usefulnessRatio {g : FreeGroup (Fin 2)} {n : ℕ}
    (hn : 0 < n) (hg : 0 < maxConjLength (g ^ n)) : 1 ≤ usefulnessRatio g n := by
  rw [usefulnessRatio_def, one_le_div (div_maxConjLength_pow_pos hn hg)]
  exact div_maxConjLength_pow_le hn

/-- Fundamental upper bound: using the elementary bound `(g, maxConjLength (g ^ n) / n)` can
shrink `maxConjLength h` by at most a factor of `usefulnessRatio g n`. -/
theorem maxConjLength_le_usefulnessRatio_mul {g : FreeGroup (Fin 2)} {n : ℕ}
    (hn : 0 < n) (hg : 0 < maxConjLength (g ^ n)) (h : FreeGroup (Fin 2)) :
    maxConjLength h ≤
      usefulnessRatio g n * maxElemBoundLength [(g, maxConjLength (g ^ n) / (n : ℝ))] h := by
  let c : ℝ := maxConjLength (g ^ n) / (n : ℝ)
  have hc_pos : 0 < c := div_maxConjLength_pow_pos hn hg
  have hg_pos : 0 < maxConjLength g := maxConjLength_pos_of_pow_pos hn hg
  have hcle : c ≤ maxConjLength g := div_maxConjLength_pow_le hn
  let r : ℝ := c / maxConjLength g
  have hr_pos : 0 < r := div_pos hc_pos hg_pos
  have hr_le : r ≤ 1 := (div_le_one hg_pos).mpr hcle
  let rNN : NNReal := ⟨r, hr_pos.le⟩
  let ℓ : GroupSeminorm (FreeGroup (Fin 2)) := rNN • maxConjSeminorm
  have hℓ_apply (x : FreeGroup (Fin 2)) : ℓ x = r * maxConjLength x := by
    simp only [ℓ, smul_apply, NNReal.smul_def, smul_eq_mul, maxConjLength_def]
    rfl
  have hnorm : IsNormalized ℓ := by
    rw [isNormalized_iff]
    refine ⟨?_, ?_⟩
    · rw [hℓ_apply genA]
      have hA : maxConjLength genA ≤ 1 := by
        rw [maxConjLength_def]
        exact isNormalized_maxConjSeminorm.apply_genA_le
      nlinarith [maxConjLength_nonneg genA]
    · rw [hℓ_apply genB]
      have hB : maxConjLength genB ≤ 1 := by
        rw [maxConjLength_def]
        exact isNormalized_maxConjSeminorm.apply_genB_le
      nlinarith [maxConjLength_nonneg genB]
  have hconj : ℓ.IsConjInvariant := isConjInvariant_maxConjSeminorm.smul rNN
  have hB : ∀ p ∈ [(g, c)], ℓ p.1 ≤ p.2 := by
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    rw [hℓ_apply g]
    simp only [r, div_mul_cancel₀ _ hg_pos.ne']
    exact le_rfl
  have hle : r * maxConjLength h ≤ maxElemBoundLength [(g, c)] h := by
    simpa only [hℓ_apply h] using le_maxElemBoundLength hnorm hconj hB h
  have hinv : r⁻¹ = usefulnessRatio g n := by
    simp only [r, usefulnessRatio_def, c, inv_div]
  calc
    maxConjLength h = r⁻¹ * (r * maxConjLength h) := by
      rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    _ ≤ r⁻¹ * maxElemBoundLength [(g, c)] h :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr_pos.le)
    _ = usefulnessRatio g n * maxElemBoundLength [(g, c)] h := by rw [hinv]

/-- Ratio form of the usefulness bound: `l_c(h) / l_b(h; {(g, l_c(g^n) / n)}) ≤ ρ(g, n)`. -/
theorem div_maxElemBoundLength_le_usefulnessRatio {g : FreeGroup (Fin 2)} {n : ℕ}
    (hn : 0 < n) (hg : 0 < maxConjLength (g ^ n)) {h : FreeGroup (Fin 2)}
    (hh : 0 < maxElemBoundLength [(g, maxConjLength (g ^ n) / (n : ℝ))] h) :
    maxConjLength h / maxElemBoundLength [(g, maxConjLength (g ^ n) / (n : ℝ))] h ≤
      usefulnessRatio g n :=
  (div_le_iff₀ hh).mpr (maxConjLength_le_usefulnessRatio_mul hn hg h)

/-- `usefulnessRatio g n = 1` iff `maxConjLength` is already homogeneous on `(g, n)`. -/
theorem usefulnessRatio_eq_one_iff {g : FreeGroup (Fin 2)} {n : ℕ}
    (hn : 0 < n) (hg : 0 < maxConjLength (g ^ n)) :
    usefulnessRatio g n = 1 ↔ maxConjLength (g ^ n) = (n : ℝ) * maxConjLength g := by
  have hc_pos : 0 < maxConjLength (g ^ n) / (n : ℝ) := div_maxConjLength_pow_pos hn hg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [usefulnessRatio_def, div_eq_one_iff_eq hc_pos.ne', eq_comm, div_eq_iff hn_pos.ne',
    mul_comm (maxConjLength g) (n : ℝ), eq_comm]

/-- When `usefulnessRatio g n = 1`, adding the elementary bound `(g, maxConjLength (g ^ n) / n)`
produces no improvement over `maxConjLength`. -/
theorem maxElemBoundLength_eq_maxConjLength_of_usefulnessRatio_eq_one
    {g : FreeGroup (Fin 2)} {n : ℕ} (hρ : usefulnessRatio g n = 1) (h : FreeGroup (Fin 2)) :
    maxElemBoundLength [(g, maxConjLength (g ^ n) / (n : ℝ))] h = maxConjLength h := by
  have hc_ne : maxConjLength (g ^ n) / (n : ℝ) ≠ 0 := by
    intro hc0
    rw [usefulnessRatio_def, hc0, div_zero] at hρ
    norm_num at hρ
  have hge : maxConjLength g ≤ maxConjLength (g ^ n) / (n : ℝ) := by
    rw [usefulnessRatio_def, div_eq_one_iff_eq hc_ne] at hρ
    exact hρ.le
  refine le_antisymm (maxElemBoundLength_le_maxConjLength _ h) ?_
  rw [maxConjLength_def]
  refine le_maxElemBoundLength isNormalized_maxConjSeminorm isConjInvariant_maxConjSeminorm
    (fun p hp ↦ ?_) h
  rw [List.mem_singleton] at hp
  subst hp
  rw [← maxConjLength_def]
  exact hge

end UsefulnessRatio

section ZPowConjSymmetry

/-- Disproof of the claim that $b^k a$ is conjugate to $a^{-1} b^k$: in `FreeGroup (Fin 2)`,
`genB ^ k * genA` is never conjugate to `genA⁻¹ * genB ^ k`, because abelianization counting
`genA` exponents maps the former to `1` and the latter to `-1`. -/
theorem not_isConj_genB_pow_mul_genA (k : ℤ) :
    ¬ IsConj (genB ^ k * genA) (genA⁻¹ * genB ^ k) := by
  intro hconj
  let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i ↦ if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1
  have hmap := φ.map_isConj hconj
  rw [isConj_iff_eq] at hmap
  have hleft : φ (genB ^ k * genA) = Multiplicative.ofAdd (1 : ℤ) := by
    simp [φ, genA_def, genB_def]
  have hright : φ (genA⁻¹ * genB ^ k) = Multiplicative.ofAdd (-1 : ℤ) := by
    simp [φ, genA_def, genB_def, ← ofAdd_neg]
  rw [hleft, hright] at hmap
  have heq : (1 : ℤ) = -1 := Multiplicative.ofAdd.injective hmap
  omega

/-- Sharp repair for the conjugacy identity: in any group, `b ^ k * a` is conjugate to `a * b ^ k`
via conjugation by `a`. -/
theorem isConj_mul_zpow_swap {G : Type*} [Group G] (a b : G) (k : ℤ) :
    IsConj (b ^ k * a) (a * b ^ k) :=
  isConj_iff.mpr ⟨a, by group⟩

/-- Sharp repair for the inverse relation: `(b ^ k * a)⁻¹ = a⁻¹ * (b⁻¹) ^ k`. -/
theorem inv_mul_zpow {G : Type*} [Group G] (a b : G) (k : ℤ) :
    (b ^ k * a)⁻¹ = a⁻¹ * (b⁻¹) ^ k := by
  rw [mul_inv_rev, inv_zpow]

end ZPowConjSymmetry

section SymmetryAndOrbitCounts

/-- Elementary symmetries of the two-generator free group: optionally flipping the signs of
$\alpha$ (`flipA`) and $\beta$ (`flipB`), then optionally swapping $\alpha \leftrightarrow \beta$
(`swapAB`). -/
@[ext]
structure GenSym where
  /-- Whether to transpose $\alpha$ and $\beta$ after sign flips. -/
  swapAB : Bool
  /-- Whether to invert $\alpha$ prior to swapping. -/
  flipA : Bool
  /-- Whether to invert $\beta$ prior to swapping. -/
  flipB : Bool
  deriving DecidableEq, Repr

private def allGenSyms : List GenSym :=
  [false, true].flatMap fun s ↦
    [false, true].flatMap fun a ↦
      [false, true].map fun b ↦ ⟨s, a, b⟩

private theorem mem_allGenSyms (σ : GenSym) : σ ∈ allGenSyms := by
  rcases σ with ⟨_ | _, _ | _, _ | _⟩ <;> decide

instance : Fintype GenSym :=
  Fintype.ofEquiv (Bool × Bool × Bool)
    { toFun := fun ⟨s, a, b⟩ ↦ ⟨s, a, b⟩
      invFun := fun σ ↦ ⟨σ.swapAB, σ.flipA, σ.flipB⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

instance : Group GenSym where
  one := ⟨false, false, false⟩
  mul σ₁ σ₂ :=
    { swapAB := xor σ₁.swapAB σ₂.swapAB
      flipA := xor σ₂.flipA (if σ₂.swapAB then σ₁.flipB else σ₁.flipA)
      flipB := xor σ₂.flipB (if σ₂.swapAB then σ₁.flipA else σ₁.flipB) }
  inv σ :=
    { swapAB := σ.swapAB
      flipA := if σ.swapAB then σ.flipB else σ.flipA
      flipB := if σ.swapAB then σ.flipA else σ.flipB }
  mul_assoc a b c := by
    rcases a with ⟨_ | _, _ | _, _ | _⟩ <;>
      rcases b with ⟨_ | _, _ | _, _ | _⟩ <;>
      rcases c with ⟨_ | _, _ | _, _ | _⟩ <;> rfl
  one_mul a := by rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rfl
  mul_one a := by rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rfl
  inv_mul_cancel a := by rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

/-- Action of a generator symmetry `σ : GenSym` on a signed letter `(i, b) : Fin 2 × Bool`. -/
@[expose] def applyGenSymLetter (σ : GenSym) (p : Fin 2 × Bool) : Fin 2 × Bool :=
  let b' := if p.1 = 0 then xor p.2 σ.flipA else xor p.2 σ.flipB
  let i' : Fin 2 := if σ.swapAB then (if p.1 = 0 then 1 else 0) else p.1
  (i', b')

/-- Definitional unfolding of `applyGenSymLetter`. -/
theorem applyGenSymLetter_def (σ : GenSym) (p : Fin 2 × Bool) :
    applyGenSymLetter σ p =
      (if σ.swapAB then (if p.1 = 0 then (1 : Fin 2) else 0) else p.1,
        if p.1 = 0 then xor p.2 σ.flipA else xor p.2 σ.flipB) := by
  rfl

/-- `applyGenSymLetter` preserves the identity symmetry. -/
@[simp]
theorem applyGenSymLetter_one (p : Fin 2 × Bool) :
    applyGenSymLetter (1 : GenSym) p = p := by
  have h1 : (1 : GenSym) = ⟨false, false, false⟩ := rfl
  rw [h1]
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;> rfl

/-- `applyGenSymLetter` is compatible with multiplication in `GenSym`. -/
@[simp]
theorem applyGenSymLetter_mul (σ₁ σ₂ : GenSym) (p : Fin 2 × Bool) :
    applyGenSymLetter (σ₁ * σ₂) p = applyGenSymLetter σ₁ (applyGenSymLetter σ₂ p) := by
  rcases σ₁ with ⟨_ | _, _ | _, _ | _⟩ <;>
    rcases σ₂ with ⟨_ | _, _ | _, _ | _⟩ <;>
    rcases p with ⟨i, b⟩ <;>
    fin_cases i <;> cases b <;> rfl

private theorem applyGenSymLetter_inv_flip (σ : GenSym) (i : Fin 2) (b : Bool) :
    applyGenSymLetter σ (i, !b) =
      ((applyGenSymLetter σ (i, b)).1, !(applyGenSymLetter σ (i, b)).2) := by
  rcases σ with ⟨_ | _, _ | _, _ | _⟩ <;> fin_cases i <;> cases b <;> rfl

/-- Action of a generator symmetry `σ : GenSym` on a word `w : List (Fin 2 × Bool)`. -/
@[expose] def applyGenSymWord (σ : GenSym) (w : List (Fin 2 × Bool)) : List (Fin 2 × Bool) :=
  w.map (applyGenSymLetter σ)

/-- Definitional unfolding of `applyGenSymWord`. -/
theorem applyGenSymWord_def (σ : GenSym) (w : List (Fin 2 × Bool)) :
    applyGenSymWord σ w = w.map (applyGenSymLetter σ) := by
  rfl

/-- `applyGenSymWord` preserves the empty word. -/
@[simp]
theorem applyGenSymWord_nil (σ : GenSym) : applyGenSymWord σ [] = [] := by
  rfl

/-- `applyGenSymWord` maps cons cells letterwise. -/
@[simp]
theorem applyGenSymWord_cons (σ : GenSym) (p : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    applyGenSymWord σ (p :: w) = applyGenSymLetter σ p :: applyGenSymWord σ w := by
  rfl

/-- `applyGenSymWord` preserves concatenation. -/
@[simp]
theorem applyGenSymWord_append (σ : GenSym) (u v : List (Fin 2 × Bool)) :
    applyGenSymWord σ (u ++ v) = applyGenSymWord σ u ++ applyGenSymWord σ v := by
  simp [applyGenSymWord_def]

/-- `applyGenSymWord` preserves word length. -/
@[simp]
theorem length_applyGenSymWord (σ : GenSym) (w : List (Fin 2 × Bool)) :
    (applyGenSymWord σ w).length = w.length := by
  simp [applyGenSymWord_def]

/-- `applyGenSymWord` acts identically for `σ = 1`. -/
@[simp]
theorem applyGenSymWord_one (w : List (Fin 2 × Bool)) :
    applyGenSymWord (1 : GenSym) w = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [applyGenSymWord_cons, applyGenSymLetter_one, ih]

/-- `applyGenSymWord` respects composition in `GenSym`. -/
@[simp]
theorem applyGenSymWord_mul (σ₁ σ₂ : GenSym) (w : List (Fin 2 × Bool)) :
    applyGenSymWord (σ₁ * σ₂) w = applyGenSymWord σ₁ (applyGenSymWord σ₂ w) := by
  simp [applyGenSymWord_def, List.map_map, Function.comp_def]

/-- `applyGenSymWord` commutes with cyclic rotation. -/
@[simp]
theorem applyGenSymWord_rotate (σ : GenSym) (w : List (Fin 2 × Bool)) (r : ℕ) :
    applyGenSymWord σ (w.rotate r) = (applyGenSymWord σ w).rotate r := by
  simp only [applyGenSymWord_def]
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod,
    List.length_map, List.map_append, List.map_drop, List.map_take]

private def genSymHom (σ : GenSym) : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i ↦ FreeGroup.mk [applyGenSymLetter σ (i, true)]

private theorem genSymHom_mk (σ : GenSym) (w : List (Fin 2 × Bool)) :
    genSymHom σ (FreeGroup.mk w) = FreeGroup.mk (applyGenSymWord σ w) := by
  induction w with
  | nil => simp [genSymHom, ← FreeGroup.one_eq_mk]
  | cons p w ih =>
    rw [show p :: w = [p] ++ w from rfl, ← FreeGroup.mul_mk, map_mul, ih]
    rcases p with ⟨i, b⟩
    cases b
    · have hp : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
      have hs : (FreeGroup.mk [applyGenSymLetter σ (i, true)])⁻¹ =
          FreeGroup.mk [applyGenSymLetter σ (i, false)] := by
        rw [FreeGroup.inv_mk, FreeGroup.invRev]
        simpa using congrArg (fun q ↦ FreeGroup.mk [q]) (applyGenSymLetter_inv_flip σ i true).symm
      simp only [genSymHom, hp, map_inv, FreeGroup.lift_apply_of, hs, applyGenSymWord_def,
        FreeGroup.mul_mk, List.singleton_append]
      rfl
    · rw [← FreeGroup.of]
      simp only [genSymHom, FreeGroup.lift_apply_of, applyGenSymWord_def, FreeGroup.mul_mk,
        List.singleton_append]
      rfl

/-- Group automorphism of `FreeGroup (Fin 2)` induced by a generator symmetry `σ : GenSym`. -/
def genSymEquiv (σ : GenSym) : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) where
  toFun := genSymHom σ
  invFun := genSymHom σ⁻¹
  left_inv g := by
    rcases g with ⟨w⟩
    simp [genSymHom_mk, ← applyGenSymWord_mul]
  right_inv g := by
    rcases g with ⟨w⟩
    simp [genSymHom_mk, ← applyGenSymWord_mul]
  map_mul' := (genSymHom σ).map_mul

/-- Evaluating `genSymEquiv σ` on `FreeGroup.mk w` applies `applyGenSymWord σ`. -/
@[simp]
theorem genSymEquiv_mk (σ : GenSym) (w : List (Fin 2 × Bool)) :
    genSymEquiv σ (FreeGroup.mk w) = FreeGroup.mk (applyGenSymWord σ w) :=
  genSymHom_mk σ w

/-- Evaluating `genSymEquiv σ` on `FreeGroup.of i` gives the image letter. -/
@[simp]
theorem genSymEquiv_of (σ : GenSym) (i : Fin 2) :
    genSymEquiv σ (FreeGroup.of i) = FreeGroup.mk [applyGenSymLetter σ (i, true)] := by
  rw [FreeGroup.of, genSymEquiv_mk]
  rfl

/-- Evaluating `(genSymEquiv σ).symm` equals `genSymEquiv σ⁻¹`. -/
@[simp]
theorem genSymEquiv_symm (σ : GenSym) :
    (genSymEquiv σ).symm = genSymEquiv σ⁻¹ :=
  MulEquiv.ext fun _ ↦ rfl

private theorem maxHomogLength_genSymEquiv_le (σ : GenSym) (g : FreeGroup (Fin 2)) :
    maxHomogLength (genSymEquiv σ g) ≤ maxHomogLength g := by
  let ℓ : GroupSeminorm (FreeGroup (Fin 2)) :=
    maxHomogSeminorm.comp (genSymEquiv σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
  have hnorm : IsNormalized ℓ := by
    rw [isNormalized_iff]
    refine ⟨?_, ?_⟩
    · simp only [ℓ, GroupSeminorm.comp_apply, MonoidHom.coe_ofClass, genA_def, genSymEquiv_of]
      exact isNormalized_maxHomogSeminorm.apply_mk_singleton_le _ _
    · simp only [ℓ, GroupSeminorm.comp_apply, MonoidHom.coe_ofClass, genB_def, genSymEquiv_of]
      exact isNormalized_maxHomogSeminorm.apply_mk_singleton_le _ _
  have hconj : ℓ.IsConjInvariant := isConjInvariant_maxHomogSeminorm.comp _
  have hhom : IsHomogeneous ℓ := isHomogeneous_maxHomogSeminorm.comp _
  simpa only [maxHomogLength_def, ℓ, GroupSeminorm.comp_apply, MonoidHom.coe_ofClass] using
    le_maxHomogLength hnorm hconj hhom g

/-- `maxHomogLength` is invariant under generator symmetries. -/
@[simp]
theorem maxHomogLength_genSymEquiv (σ : GenSym) (g : FreeGroup (Fin 2)) :
    maxHomogLength (genSymEquiv σ g) = maxHomogLength g := by
  refine le_antisymm (maxHomogLength_genSymEquiv_le σ g) ?_
  have h := maxHomogLength_genSymEquiv_le σ⁻¹ (genSymEquiv σ g)
  simpa only [← genSymEquiv_symm, MulEquiv.symm_apply_apply] using h

private theorem maxConjLength_genSymEquiv_le (σ : GenSym) (g : FreeGroup (Fin 2)) :
    maxConjLength (genSymEquiv σ g) ≤ maxConjLength g := by
  let ℓ : GroupSeminorm (FreeGroup (Fin 2)) :=
    maxConjSeminorm.comp (genSymEquiv σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
  have hnorm : IsNormalized ℓ := by
    rw [isNormalized_iff]
    refine ⟨?_, ?_⟩
    · simp only [ℓ, GroupSeminorm.comp_apply, MonoidHom.coe_ofClass, genA_def, genSymEquiv_of]
      exact isNormalized_maxConjSeminorm.apply_mk_singleton_le _ _
    · simp only [ℓ, GroupSeminorm.comp_apply, MonoidHom.coe_ofClass, genB_def, genSymEquiv_of]
      exact isNormalized_maxConjSeminorm.apply_mk_singleton_le _ _
  have hconj : ℓ.IsConjInvariant := isConjInvariant_maxConjSeminorm.comp _
  simpa only [maxConjLength_def, ℓ, GroupSeminorm.comp_apply, MonoidHom.coe_ofClass] using
    le_maxConjLength hnorm hconj g

/-- `maxConjLength` is invariant under generator symmetries. -/
@[simp]
theorem maxConjLength_genSymEquiv (σ : GenSym) (g : FreeGroup (Fin 2)) :
    maxConjLength (genSymEquiv σ g) = maxConjLength g := by
  refine le_antisymm (maxConjLength_genSymEquiv_le σ g) ?_
  have h := maxConjLength_genSymEquiv_le σ⁻¹ (genSymEquiv σ g)
  simpa only [← genSymEquiv_symm, MulEquiv.symm_apply_apply] using h

/-- `maxHomogLength` is invariant under inversion. -/
@[simp]
theorem maxHomogLength_inv (g : FreeGroup (Fin 2)) :
    maxHomogLength g⁻¹ = maxHomogLength g := by
  rw [maxHomogLength_def, maxHomogLength_def, map_inv_eq_map]

/-- `maxConjLength` is invariant under inversion. -/
@[simp]
theorem maxConjLength_inv (g : FreeGroup (Fin 2)) :
    maxConjLength g⁻¹ = maxConjLength g := by
  rw [maxConjLength_def, maxConjLength_def, map_inv_eq_map]

/-- `maxHomogLength` is invariant under cyclic rotation of a word. -/
@[simp]
theorem maxHomogLength_mk_rotate (w : List (Fin 2 × Bool)) (r : ℕ) :
    maxHomogLength (FreeGroup.mk (w.rotate r)) = maxHomogLength (FreeGroup.mk w) := by
  rw [← FreeGroup.conj_mk_rotate w r, maxHomogLength_def, maxHomogLength_def]
  exact isConjInvariant_maxHomogSeminorm.map_inv_mul_mul _ _

/-- `maxConjLength` is invariant under cyclic rotation of a word. -/
@[simp]
theorem maxConjLength_mk_rotate (w : List (Fin 2 × Bool)) (r : ℕ) :
    maxConjLength (FreeGroup.mk (w.rotate r)) = maxConjLength (FreeGroup.mk w) := by
  rw [← FreeGroup.conj_mk_rotate w r, maxConjLength_def, maxConjLength_def]
  exact isConjInvariant_maxConjSeminorm.map_inv_mul_mul _ _

/-- Any reduced word that is not cyclically reduced has length at least `2` and strictly decreases
in length under `FreeGroup.reduceCyclically`. -/
theorem length_reduceCyclically_lt_of_not_isCyclicallyReduced
    {w : List (Fin 2 × Bool)} (hw : FreeGroup.IsReduced w)
    (hnc : ¬ FreeGroup.IsCyclicallyReduced w) :
    (FreeGroup.reduceCyclically w).length < w.length := by
  induction w using List.bidirectionalRec with
  | nil => exact absurd FreeGroup.IsCyclicallyReduced.nil hnc
  | singleton a => exact absurd FreeGroup.IsCyclicallyReduced.singleton hnc
  | cons_append a l b _ =>
    have hneq : ¬ (b.1 = a.1 → b.2 = a.2) := by
      intro hab
      exact hnc (FreeGroup.isCyclicallyReduced_cons_append_iff.mpr ⟨hw, hab⟩)
    have hconj : b.1 = a.1 ∧ (!b.2) = a.2 := by
      rcases a with ⟨i1, b1⟩
      rcases b with ⟨i2, b2⟩
      fin_cases i1 <;> fin_cases i2 <;> cases b1 <;> cases b2 <;> simp at hneq ⊢
    have hc : FreeGroup.reduceCyclically.conjugator (a :: (l ++ [b])) =
        a :: FreeGroup.reduceCyclically.conjugator l := by
      rw [FreeGroup.reduceCyclically.conjugator.cons_append,
        ite_eq_left_iff.mpr fun h' ↦ absurd hconj h']
    have hlen := congrArg List.length
      (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically (a :: (l ++ [b])))
    rw [List.length_append, List.length_append, FreeGroup.invRev_length, hc,
      List.length_cons] at hlen
    omega

private def allLetters : List (Fin 2 × Bool) :=
  [(0, true), (0, false), (1, true), (1, false)]

private theorem mem_allLetters (p : Fin 2 × Bool) : p ∈ allLetters := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

private def allWords : ℕ → List (List (Fin 2 × Bool))
  | 0 => [[]]
  | L + 1 => (allWords L).flatMap fun w ↦ allLetters.map (· :: w)

private theorem mem_allWords_iff {L : ℕ} {w : List (Fin 2 × Bool)} :
    w ∈ allWords L ↔ w.length = L := by
  induction L generalizing w with
  | zero => simp [allWords]
  | succ L ih =>
    simp only [allWords, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, p, _, rfl⟩
      simp [(ih.mp hu)]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons p u =>
        exact ⟨u, ih.mpr (by simpa using hw), p, mem_allLetters p, rfl⟩

private def isReducedB : List (Fin 2 × Bool) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (decide (a.1 = b.1 → a.2 = b.2)) && isReducedB (b :: rest)

private theorem isReducedB_eq_true_iff (w : List (Fin 2 × Bool)) :
    isReducedB w = true ↔ FreeGroup.IsReduced w := by
  match w with
  | [] => simp [isReducedB]
  | [a] => simp [isReducedB]
  | a :: b :: rest =>
    rw [isReducedB, Bool.and_eq_true, decide_eq_true_eq, FreeGroup.isReduced_cons_cons,
      isReducedB_eq_true_iff (b :: rest)]

private def isCyclicallyReducedB (w : List (Fin 2 × Bool)) : Bool :=
  isReducedB w &&
    match w.getLast?, w.head? with
    | some a, some b => decide (a.1 = b.1 → a.2 = b.2)
    | _, _ => true

private theorem isCyclicallyReducedB_eq_true_iff (w : List (Fin 2 × Bool)) :
    isCyclicallyReducedB w = true ↔ FreeGroup.IsCyclicallyReduced w := by
  rw [isCyclicallyReducedB, Bool.and_eq_true, isReducedB_eq_true_iff,
    FreeGroup.isCyclicallyReduced_iff]
  refine and_congr_right fun _ ↦ ?_
  cases hlast : w.getLast? with
  | none =>
    cases hhead : w.head? <;> simp
  | some a =>
    cases hhead : w.head? with
    | none => simp
    | some b =>
      simp only [Option.mem_def, Option.some.injEq, forall_eq', decide_eq_true_eq]

private def cycWordList (L : ℕ) : List (List (Fin 2 × Bool)) :=
  (allWords L).filter isCyclicallyReducedB

private theorem mem_cycWordList_iff {L : ℕ} {w : List (Fin 2 × Bool)} :
    w ∈ cycWordList L ↔ w.length = L ∧ FreeGroup.IsCyclicallyReduced w := by
  simp [cycWordList, mem_allWords_iff, isCyclicallyReducedB_eq_true_iff]

/-- Cyclically reduced words of fixed length `L` in `FreeGroup (Fin 2)`. -/
@[expose] def CycWord (L : ℕ) : Type :=
  {w : List (Fin 2 × Bool) // w.length = L ∧ FreeGroup.IsCyclicallyReduced w}

/-- Equality of `CycWord L` is extensional on the underlying letter list. -/
theorem CycWord.ext_val {L : ℕ} {u v : CycWord L} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

instance (L : ℕ) : DecidableEq (CycWord L) :=
  fun u v ↦ decidable_of_iff (u.1 = v.1) ⟨Subtype.ext, congrArg Subtype.val⟩

noncomputable instance (L : ℕ) : Fintype (CycWord L) :=
  have : Finite (CycWord L) :=
    Finite.of_injective (fun (u : CycWord L) (i : Fin L) ↦ u.1[i]'(by rw [u.2.1]; exact i.2))
      fun u v h ↦ Subtype.ext (List.ext_get (u.2.1.trans v.2.1.symm) fun n h1 _ ↦
        congrFun h ⟨n, u.2.1 ▸ h1⟩)
  Fintype.ofFinite _

/-- Equivalence on `CycWord L` generated by generator symmetries `GenSym` and cyclic shifts. -/
def cycSymEquiv (L : ℕ) (u v : CycWord L) : Prop :=
  ∃ (σ : GenSym) (r : ℕ), v.1 = (applyGenSymWord σ u.1).rotate r

/-- Definitional unfolding of `cycSymEquiv`. -/
theorem cycSymEquiv_def (L : ℕ) (u v : CycWord L) :
    cycSymEquiv L u v = ∃ (σ : GenSym) (r : ℕ), v.1 = (applyGenSymWord σ u.1).rotate r := by
  rfl

/-- Characterization of `cycSymEquiv`. -/
@[simp]
theorem cycSymEquiv_iff {L : ℕ} {u v : CycWord L} :
    cycSymEquiv L u v ↔ ∃ (σ : GenSym) (r : ℕ), v.1 = (applyGenSymWord σ u.1).rotate r :=
  Iff.rfl

private theorem cycSymEquiv_equivalence (L : ℕ) : Equivalence (cycSymEquiv L) where
  refl u := ⟨1, 0, by simp⟩
  symm := by
    intro u v ⟨σ, r, h⟩
    let uw : List (Fin 2 × Bool) := u.1
    let vw : List (Fin 2 × Bool) := v.1
    have huw : uw.length = L := u.2.1
    have h' : vw = (applyGenSymWord σ uw).rotate r := h
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · refine ⟨1, 0, ?_⟩
      have hu : uw = [] := List.length_eq_zero_iff.mp huw
      have hv : vw = [] := by simp [h', hu]
      change uw = (applyGenSymWord (1 : GenSym) vw).rotate 0
      simp [hu, hv]
    · refine ⟨σ⁻¹, L - r % L, ?_⟩
      change uw = (applyGenSymWord σ⁻¹ vw).rotate (L - r % L)
      rw [h', applyGenSymWord_rotate, ← applyGenSymWord_mul, inv_mul_cancel,
        applyGenSymWord_one, List.rotate_rotate]
      have hmod : (r + (L - r % L)) % uw.length = 0 := by
        rw [huw, ← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt r hL).le, Nat.mod_self]
      rw [← List.rotate_mod uw (r + (L - r % L)), hmod, List.rotate_zero]
  trans := by
    intro u v w ⟨σ₁, r₁, h₁⟩ ⟨σ₂, r₂, h₂⟩
    let uw : List (Fin 2 × Bool) := u.1
    let vw : List (Fin 2 × Bool) := v.1
    let ww : List (Fin 2 × Bool) := w.1
    have h₁' : vw = (applyGenSymWord σ₁ uw).rotate r₁ := h₁
    have h₂' : ww = (applyGenSymWord σ₂ vw).rotate r₂ := h₂
    refine ⟨σ₂ * σ₁, r₁ + r₂, ?_⟩
    change ww = (applyGenSymWord (σ₂ * σ₁) uw).rotate (r₁ + r₂)
    rw [h₂', h₁', applyGenSymWord_rotate, ← applyGenSymWord_mul, List.rotate_rotate]

/-- Setoid of cyclically reduced words of length `L` modulo generator symmetries and cyclic
shifts. -/
def cycSymSetoid (L : ℕ) : Setoid (CycWord L) :=
  ⟨cycSymEquiv L, cycSymEquiv_equivalence L⟩

/-- Definitional unfolding of the relation on `cycSymSetoid L`. -/
@[simp]
theorem cycSymSetoid_rel {L : ℕ} (u v : CycWord L) :
    (cycSymSetoid L).r u v ↔ cycSymEquiv L u v :=
  Iff.rfl

noncomputable instance (L : ℕ) : Fintype (Quotient (cycSymSetoid L)) :=
  have : Finite (Quotient (cycSymSetoid L)) :=
    Finite.of_surjective (Quotient.mk (cycSymSetoid L)) Quotient.mk_surjective
  Fintype.ofFinite _

private theorem cycSymEquiv_iff_fin (L : ℕ) (u v : CycWord L) :
    cycSymEquiv L u v ↔
      ∃ (σ : GenSym) (r : Fin (max L 1)), v.1 = (applyGenSymWord σ u.1).rotate r.1 := by
  let uw : List (Fin 2 × Bool) := u.1
  let vw : List (Fin 2 × Bool) := v.1
  have huw : uw.length = L := u.2.1
  have hvw : vw.length = L := v.2.1
  constructor
  · rintro ⟨σ, r, h⟩
    have h' : vw = (applyGenSymWord σ uw).rotate r := h
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · refine ⟨σ, ⟨0, by decide⟩, ?_⟩
      have hu : uw = [] := List.length_eq_zero_iff.mp huw
      have hv : vw = [] := List.length_eq_zero_iff.mp hvw
      change vw = (applyGenSymWord σ uw).rotate 0
      simp [hu, hv]
    · have hlen : (applyGenSymWord σ uw).length = L := by
        rw [length_applyGenSymWord, huw]
      refine ⟨σ, ⟨r % L, lt_of_lt_of_le (Nat.mod_lt r hL) (le_max_left _ _)⟩, ?_⟩
      change vw = (applyGenSymWord σ uw).rotate (r % L)
      rw [h', ← hlen, List.rotate_mod]
  · rintro ⟨σ, r, h⟩
    exact ⟨σ, r.1, h⟩

private theorem card_cycSymQuot_eq_of_reps {L k : ℕ} (reps : Fin k → CycWord L)
    (hsurj : ∀ w ∈ cycWordList L, ∃ i : Fin k, ∃ σ ∈ allGenSyms,
      ∃ r ∈ List.range (max L 1), w = (applyGenSymWord σ (reps i).1).rotate r)
    (hinj : ∀ i j : Fin k, i ≠ j → ∀ σ ∈ allGenSyms, ∀ r ∈ List.range (max L 1),
      (reps j).1 ≠ (applyGenSymWord σ (reps i).1).rotate r) :
    Fintype.card (Quotient (cycSymSetoid L)) = k := by
  let f : Fin k → Quotient (cycSymSetoid L) := fun i ↦ ⟦reps i⟧
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_contra hne
      have heq : cycSymEquiv L (reps i) (reps j) := Quotient.exact hij
      rw [cycSymEquiv_iff_fin] at heq
      obtain ⟨σ, r, hr⟩ := heq
      exact hinj i j hne σ (mem_allGenSyms σ) r.1 (List.mem_range.mpr r.2) hr
    · intro q
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      have hu : u.1 ∈ cycWordList L := mem_cycWordList_iff.mpr u.2
      obtain ⟨i, σ, _, r, _, hr⟩ := hsurj u.1 hu
      exact ⟨i, Quotient.sound ⟨σ, r, hr⟩⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]

private def mkCycWord (L : ℕ) (w : List (Fin 2 × Bool))
    (hw : w.length = L ∧ isCyclicallyReducedB w = true := by decide) : CycWord L :=
  ⟨w, hw.1, (isCyclicallyReducedB_eq_true_iff w).mp hw.2⟩

private def reps1 : Fin 1 → CycWord 1
  | 0 => mkCycWord 1 [(0, true)]

private def reps2 : Fin 2 → CycWord 2
  | 0 => mkCycWord 2 [(0, true), (0, true)]
  | 1 => mkCycWord 2 [(0, true), (1, true)]

private def reps3 : Fin 2 → CycWord 3
  | 0 => mkCycWord 3 [(0, true), (0, true), (0, true)]
  | 1 => mkCycWord 3 [(0, true), (0, true), (1, true)]

private def reps4 : Fin 6 → CycWord 4
  | 0 => mkCycWord 4 [(0, true), (0, true), (0, true), (0, true)]
  | 1 => mkCycWord 4 [(0, true), (0, true), (0, true), (1, true)]
  | 2 => mkCycWord 4 [(0, true), (0, true), (1, true), (1, true)]
  | 3 => mkCycWord 4 [(0, true), (1, true), (0, true), (1, true)]
  | 4 => mkCycWord 4 [(0, true), (1, true), (0, true), (1, false)]
  | 5 => mkCycWord 4 [(0, true), (1, true), (0, false), (1, false)]

private theorem surj_from_bool {L k : ℕ} (reps : Fin k → CycWord L)
    (h : (cycWordList L).all (fun w ↦ (List.finRange k).any fun i ↦
      allGenSyms.any fun σ ↦ (List.range (max L 1)).any fun r ↦
        decide (w = (applyGenSymWord σ (reps i).1).rotate r)) = true) :
    ∀ w ∈ cycWordList L, ∃ i : Fin k, ∃ σ ∈ allGenSyms,
      ∃ r ∈ List.range (max L 1), w = (applyGenSymWord σ (reps i).1).rotate r := by
  intro w hw
  have h1 := List.all_eq_true.mp h w hw
  simp only [List.any_eq_true, decide_eq_true_eq] at h1
  obtain ⟨i, _, σ, hσ, r, hr, heq⟩ := h1
  exact ⟨i, σ, hσ, r, hr, heq⟩

private theorem inj_from_bool {L k : ℕ} (reps : Fin k → CycWord L)
    (h : (List.finRange k).all (fun i ↦ (List.finRange k).all fun j ↦
      decide (i = j) || allGenSyms.all fun σ ↦ (List.range (max L 1)).all fun r ↦
        decide ((reps j).1 ≠ (applyGenSymWord σ (reps i).1).rotate r)) = true) :
    ∀ i j : Fin k, i ≠ j → ∀ σ ∈ allGenSyms, ∀ r ∈ List.range (max L 1),
      (reps j).1 ≠ (applyGenSymWord σ (reps i).1).rotate r := by
  intro i j hne σ hσ r hr
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
  rcases h2 with hij | hall
  · exact absurd hij hne
  · exact hall σ hσ r hr

/-- Up to generator symmetries and cyclic shifts, there is exactly `1` cyclically reduced word of
length `1`. -/
theorem card_cycSymQuot_one : Fintype.card (Quotient (cycSymSetoid 1)) = 1 :=
  card_cycSymQuot_eq_of_reps reps1
    (surj_from_bool reps1 (by decide))
    (inj_from_bool reps1 (by decide))

/-- Up to generator symmetries and cyclic shifts, there are exactly `2` cyclically reduced words
of length `2`. -/
theorem card_cycSymQuot_two : Fintype.card (Quotient (cycSymSetoid 2)) = 2 :=
  card_cycSymQuot_eq_of_reps reps2
    (surj_from_bool reps2 (by decide))
    (inj_from_bool reps2 (by decide))

/-- Up to generator symmetries and cyclic shifts, there are exactly `2` cyclically reduced words
of length `3`. -/
theorem card_cycSymQuot_three : Fintype.card (Quotient (cycSymSetoid 3)) = 2 :=
  card_cycSymQuot_eq_of_reps reps3
    (surj_from_bool reps3 (by decide))
    (inj_from_bool reps3 (by decide))

/-- Up to generator symmetries and cyclic shifts, there are exactly `6` cyclically reduced words
of length `4`. -/
theorem card_cycSymQuot_four : Fintype.card (Quotient (cycSymSetoid 4)) = 6 :=
  card_cycSymQuot_eq_of_reps reps4
    (surj_from_bool reps4 (by decide))
    (inj_from_bool reps4 (by decide))

end SymmetryAndOrbitCounts

section LengthLeFourAndAsymptotics

/-- Abelianization homomorphism from `FreeGroup (Fin 2)` into $\ell^1(\mathbb{R}^2)$ sending
`genA ↦ (1, 0)` and `genB ↦ (0, 1)`. -/
noncomputable def abelianL1Hom :
    FreeGroup (Fin 2) →* Multiplicative (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  FreeGroup.lift fun i ↦
    Multiplicative.ofAdd (WithLp.toLp 1 (if i = 0 then ![1, 0] else ![0, 1]))

/-- Definitional unfolding of `abelianL1Hom`. -/
theorem abelianL1Hom_def :
    abelianL1Hom =
      FreeGroup.lift fun i : Fin 2 ↦
        Multiplicative.ofAdd (WithLp.toLp 1 (if i = 0 then ![1, 0] else ![0, 1])) := by
  rfl

/-- Pullback of the $\ell^1$ norm on $\mathbb{R}^2$ along `abelianL1Hom`. -/
noncomputable def abelianL1Seminorm : GroupSeminorm (FreeGroup (Fin 2)) :=
  l1R2.toGroupSeminorm.comp abelianL1Hom

/-- Definitional unfolding of `abelianL1Seminorm`. -/
theorem abelianL1Seminorm_def :
    abelianL1Seminorm = l1R2.toGroupSeminorm.comp abelianL1Hom := by
  rfl

/-- Evaluation formula for `abelianL1Seminorm`. -/
@[simp]
theorem abelianL1Seminorm_apply (g : FreeGroup (Fin 2)) :
    abelianL1Seminorm g = l1R2 (abelianL1Hom g) := by
  rfl

/-- `abelianL1Seminorm` is normalized. -/
theorem isNormalized_abelianL1Seminorm : IsNormalized abelianL1Seminorm := by
  rw [isNormalized_iff]
  refine ⟨?_, ?_⟩
  · simp [abelianL1Hom_def, genA_def]
  · simp [abelianL1Hom_def, genB_def]

/-- `abelianL1Seminorm` is conjugation invariant. -/
theorem isConjInvariant_abelianL1Seminorm : abelianL1Seminorm.IsConjInvariant :=
  isConjInvariant_l1R2.comp abelianL1Hom

/-- `abelianL1Seminorm` is homogeneous. -/
theorem isHomogeneous_abelianL1Seminorm : IsHomogeneous abelianL1Seminorm :=
  isHomogeneous_l1R2.comp abelianL1Hom

/-- `abelianL1Seminorm` is a pointwise lower bound on `maxHomogLength`. -/
theorem abelianL1Seminorm_le_maxHomogLength (g : FreeGroup (Fin 2)) :
    abelianL1Seminorm g ≤ maxHomogLength g :=
  le_maxHomogLength isNormalized_abelianL1Seminorm isConjInvariant_abelianL1Seminorm
    isHomogeneous_abelianL1Seminorm g

private def sumCoord (i : Fin 2) (w : List (Fin 2 × Bool)) : ℤ :=
  (w.map fun p ↦ if p.1 = i then (if p.2 then 1 else -1) else 0).sum

private theorem toAdd_abelianL1Hom_mk (w : List (Fin 2 × Bool)) (i : Fin 2) :
    Multiplicative.toAdd (abelianL1Hom (FreeGroup.mk w)) i = ((sumCoord i w : ℤ) : ℝ) := by
  induction w with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, toAdd_one]
    simp [sumCoord]
  | cons p w ih =>
    rw [show p :: w = [p] ++ w from rfl, ← FreeGroup.mul_mk, map_mul, toAdd_mul, PiLp.add_apply,
      ih]
    rcases p with ⟨a, b⟩
    have hstep : Multiplicative.toAdd (abelianL1Hom (FreeGroup.mk [(a, b)])) i =
        ((if a = i then (if b then (1 : ℤ) else -1) else 0 : ℤ) : ℝ) := by
      have hp : FreeGroup.mk [(a, b)] = cond b (FreeGroup.of a) (FreeGroup.of a)⁻¹ := by
        cases b
        · rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
        · rw [FreeGroup.of]; rfl
      rw [hp]
      fin_cases a <;> cases b <;> fin_cases i <;> simp [abelianL1Hom_def]
    rw [hstep]
    simp [sumCoord]

private def abelianL1Nat (w : List (Fin 2 × Bool)) : ℕ :=
  (sumCoord 0 w).natAbs + (sumCoord 1 w).natAbs

private theorem abs_int_cast_eq_natAbs (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  cases k with
  | ofNat n => simp
  | negSucc n => simp [Int.negSucc_eq]

private theorem abelianL1Seminorm_mk (w : List (Fin 2 × Bool)) :
    abelianL1Seminorm (FreeGroup.mk w) = (abelianL1Nat w : ℝ) := by
  rw [abelianL1Seminorm_apply, l1R2_apply, toAdd_abelianL1Hom_mk w 0, toAdd_abelianL1Hom_mk w 1,
    abs_int_cast_eq_natAbs, abs_int_cast_eq_natAbs, abelianL1Nat, Nat.cast_add]

private theorem foldl_rel {α β γ : Type*} {R : α → β → Prop} {f : α → γ → α} {g : β → γ → β}
    {l : List γ} {a : α} {b : β} (hab : R a b)
    (h : ∀ c ∈ l, ∀ x y, R x y → R (f x c) (g y c)) : R (l.foldl f a) (l.foldl g b) := by
  induction l generalizing a b with
  | nil => exact hab
  | cons c _ ih =>
    exact ih (h c List.mem_cons_self a b hab) fun d hd ↦ h d (List.mem_cons_of_mem c hd)

private def algoConjNatFuel : ℕ → List (Fin 2 × Bool) → ℕ
  | 0, _ | _ + 1, [] => 0
  | _ + 1, [_] => 1
  | fuel + 1, a :: b :: rest =>
    let t := b :: rest
    let init := 1 + algoConjNatFuel fuel t
    (List.range t.length).foldl (fun acc j ↦
      match t[j]? with
      | some c =>
        if c == (a.1, !a.2) then
          min acc (algoConjNatFuel fuel (t.take j) + algoConjNatFuel fuel (t.drop (j + 1)))
        else acc
      | none => acc) init

private theorem algoConjNatFuel_eq_of_le {fuel : ℕ} {w : List (Fin 2 × Bool)}
    (hw : w.length ≤ fuel) : algoConjNatFuel (fuel + 1) w = algoConjNatFuel fuel w := by
  induction fuel generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons => simp at hw
  | succ f ih =>
    match w with
    | [] | [_] => rfl
    | a :: b :: rest =>
      have ht : (b :: rest).length ≤ f := Nat.le_of_succ_le_succ hw
      simp only [algoConjNatFuel]
      refine foldl_rel (congrArg (1 + ·) (ih ht)) fun j hj acc₁ acc₂ hacc ↦ ?_
      subst hacc
      rw [List.mem_range] at hj
      cases (b :: rest)[j]? with
      | none => rfl
      | some c =>
        dsimp only
        split_ifs
        · have htake : ((b :: rest).take j).length ≤ f :=
            (List.length_take_le j (b :: rest)).trans (hj.le.trans ht)
          have hdrop : ((b :: rest).drop (j + 1)).length ≤ f := by
            rw [List.length_drop]; omega
          rw [ih htake, ih hdrop]
        · rfl

private theorem algoConjNatFuel_eq_length {fuel : ℕ} {w : List (Fin 2 × Bool)}
    (hw : w.length ≤ fuel) : algoConjNatFuel fuel w = algoConjNatFuel w.length w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, algoConjNatFuel_eq_of_le (by omega), ih (by omega)]

private def algoConjNat (w : List (Fin 2 × Bool)) : ℕ :=
  algoConjNatFuel w.length w

private theorem maxConjLength_mk_le_algoConjNat (w : List (Fin 2 × Bool)) :
    maxConjLength (FreeGroup.mk w) ≤ (algoConjNat w : ℝ) := by
  suffices h : ∀ (n : ℕ) (u : List (Fin 2 × Bool)), u.length = n →
      maxConjLength (FreeGroup.mk u) ≤ (algoConjNat u : ℝ) from h w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro u hu
    match u with
    | [] =>
      rw [← FreeGroup.one_eq_mk, maxConjLength_def, map_one_eq_zero]
      simp
    | [a] =>
      rw [maxConjLength_def]
      simpa [algoConjNat, algoConjNatFuel] using
        isNormalized_maxConjSeminorm.apply_mk_singleton_le a.1 a.2
    | a :: b :: rest =>
      have ht_len : (b :: rest).length < n := by simp [← hu]
      have h0 : maxConjLength (FreeGroup.mk (a :: b :: rest)) ≤
          ((1 + algoConjNat (b :: rest) : ℕ) : ℝ) := by
        have hrec := recbound_plus1 isNormalized_maxConjSeminorm (a :: b :: rest) (by simp)
        simp only [List.tail_cons] at hrec
        have iht := ih (b :: rest).length ht_len (b :: rest) rfl
        rw [← maxConjLength_def, ← maxConjLength_def] at hrec
        push_cast
        linarith
      have hfold : ∀ (js : List ℕ) (acc : ℕ),
          (∀ j ∈ js, j < (b :: rest).length) →
          maxConjLength (FreeGroup.mk (a :: b :: rest)) ≤ (acc : ℝ) →
          maxConjLength (FreeGroup.mk (a :: b :: rest)) ≤
            ((js.foldl (fun acc j ↦
              match (b :: rest)[j]? with
              | some c =>
                if c == (a.1, !a.2) then
                  min acc (algoConjNatFuel (b :: rest).length ((b :: rest).take j) +
                    algoConjNatFuel (b :: rest).length ((b :: rest).drop (j + 1)))
                else acc
              | none => acc) acc : ℕ) : ℝ) := by
        intro js
        induction js with
        | nil => intro acc _ hacc; exact hacc
        | cons j js ihjs =>
          intro acc hjs hacc
          refine ihjs _ (fun x hx ↦ hjs x (List.mem_cons_of_mem _ hx)) ?_
          have hj : j < (b :: rest).length := hjs j List.mem_cons_self
          simp only [List.getElem?_eq_getElem hj]
          split_ifs with hceq
          · rw [Nat.cast_min, le_min_iff]
            refine ⟨hacc, ?_⟩
            have hj1 : j + 1 < (a :: b :: rest).length := by simp at hj ⊢; omega
            have hinv : (a :: b :: rest)[j + 1]'hj1 =
                ((a :: b :: rest)[0].1, !(a :: b :: rest)[0].2) := by
              simpa using (beq_iff_eq.mp hceq)
            have hpair := recbound_pair isConjInvariant_maxConjSeminorm (a :: b :: rest) (by simp)
              (j + 1) (by omega) hj1 hinv
            have htake_eq : ((a :: b :: rest).drop 1).take (j + 1 - 1) = (b :: rest).take j := by
              simp
            have hdrop_eq : (a :: b :: rest).drop (j + 1 + 1) = (b :: rest).drop (j + 1) :=
              List.drop_succ_cons
            rw [htake_eq, hdrop_eq] at hpair
            have htl_le : ((b :: rest).take j).length ≤ (b :: rest).length :=
              (List.length_take_le j (b :: rest)).trans hj.le
            have htl : ((b :: rest).take j).length < n := lt_of_le_of_lt htl_le ht_len
            have hdl_le : ((b :: rest).drop (j + 1)).length ≤ (b :: rest).length := by
              rw [List.length_drop]; omega
            have hdl : ((b :: rest).drop (j + 1)).length < n := lt_of_le_of_lt hdl_le ht_len
            have ih1 := ih _ htl ((b :: rest).take j) rfl
            have ih2 := ih _ hdl ((b :: rest).drop (j + 1)) rfl
            dsimp only [algoConjNat] at ih1 ih2
            rw [algoConjNatFuel_eq_length htl_le, algoConjNatFuel_eq_length hdl_le]
            rw [← maxConjLength_def, ← maxConjLength_def, ← maxConjLength_def] at hpair
            push_cast
            linarith
          · exact hacc
      have hres := hfold (List.range (b :: rest).length) (1 + algoConjNat (b :: rest))
        (fun j hj ↦ List.mem_range.mp hj) h0
      simpa [algoConjNat, algoConjNatFuel] using hres

/-- Boolean classifier for the 8-element generator-symmetry and cyclic-shift orbit of
`commAB = αβα⁻¹β⁻¹`. -/
@[expose] def isCommABClass (w : List (Fin 2 × Bool)) : Bool :=
  [false, true].any fun s ↦ [false, true].any fun a ↦ [false, true].any fun b ↦
    decide (w = applyGenSymWord ⟨s, a, b⟩ [(0, true), (1, true), (0, false), (1, false)])

/-- `isCommABClass w` holds iff `w` lies in the `GenSym`-orbit of `commAB.toWord`. -/
theorem isCommABClass_eq_true_iff (w : List (Fin 2 × Bool)) :
    isCommABClass w = true ↔ ∃ σ : GenSym, w = applyGenSymWord σ commAB.toWord := by
  rw [toWord_commAB]
  simp only [isCommABClass, List.any_eq_true, decide_eq_true_eq, List.mem_cons]
  constructor
  · rintro ⟨s, _, a, _, b, _, rfl⟩
    exact ⟨⟨s, a, b⟩, rfl⟩
  · rintro ⟨⟨s, a, b⟩, rfl⟩
    refine ⟨s, ?_, a, ?_, b, ?_, rfl⟩ <;> cases ‹Bool› <;> simp

/-- `isCommABClass w` holds iff `w` lies in the full `GenSym` + cyclic-shift orbit of
`commAB.toWord`. -/
theorem isCommABClass_eq_true_iff_cycSym (w : List (Fin 2 × Bool)) :
    isCommABClass w = true ↔
      ∃ (σ : GenSym) (r : ℕ), w = (applyGenSymWord σ commAB.toWord).rotate r := by
  constructor
  · intro hw
    obtain ⟨σ, hσ⟩ := (isCommABClass_eq_true_iff w).mp hw
    exact ⟨σ, 0, by simpa using hσ⟩
  · rintro ⟨σ, r, hr⟩
    have hall : allGenSyms.all (fun τ ↦ (List.range 4).all fun k ↦
        isCommABClass ((applyGenSymWord τ [(0, true), (1, true), (0, false), (1, false)]).rotate
          k)) = true := by
      decide
    rw [toWord_commAB] at hr
    have hlen : ∀ τ : GenSym,
        (applyGenSymWord τ [(0, true), (1, true), (0, false), (1, false)]).length = 4 :=
      fun τ ↦ by rw [length_applyGenSymWord]; rfl
    rw [hr, ← List.rotate_mod _ r, hlen σ]
    have hmem := List.all_eq_true.mp hall σ (mem_allGenSyms σ)
    exact List.all_eq_true.mp hmem (r % 4) (List.mem_range.mpr (Nat.mod_lt r (by decide)))

private def checkWordLeFour (w : List (Fin 2 × Bool)) : Bool :=
  !isReducedB w || isCommABClass w ||
    (decide (algoConjNat w ≤ abelianL1Nat w) && (w.isEmpty || decide (1 ≤ abelianL1Nat w)))

private theorem check_len0 : checkWordLeFour [] = true := by decide

private theorem check_len1 : allLetters.all (fun a ↦ checkWordLeFour [a]) = true := by decide

private theorem check_len2 :
    allLetters.all (fun a ↦ allLetters.all fun b ↦ checkWordLeFour [a, b]) = true := by
  decide

private theorem check_len3 :
    allLetters.all (fun a ↦ allLetters.all fun b ↦
      allLetters.all fun c ↦ checkWordLeFour [a, b, c]) = true := by
  decide

private theorem check_len4_branch (a : Fin 2 × Bool)
    (h : allLetters.all (fun b ↦ allLetters.all fun c ↦
      allLetters.all fun d ↦ checkWordLeFour [a, b, c, d]) = true) :
    ∀ b c d : Fin 2 × Bool, checkWordLeFour [a, b, c, d] = true := by
  intro b c d
  have h1 := List.all_eq_true.mp h b (mem_allLetters b)
  have h2 := List.all_eq_true.mp h1 c (mem_allLetters c)
  exact List.all_eq_true.mp h2 d (mem_allLetters d)

private theorem check_len4 (a b c d : Fin 2 × Bool) : checkWordLeFour [a, b, c, d] = true := by
  rcases a with ⟨i, bt⟩
  fin_cases i <;> cases bt
  · exact check_len4_branch (0, false) (by decide) b c d
  · exact check_len4_branch (0, true) (by decide) b c d
  · exact check_len4_branch (1, false) (by decide) b c d
  · exact check_len4_branch (1, true) (by decide) b c d

private theorem checkWordLeFour_eq_true {w : List (Fin 2 × Bool)} (hw : w.length ≤ 4) :
    checkWordLeFour w = true := by
  match w with
  | [] => exact check_len0
  | [a] => exact List.all_eq_true.mp check_len1 a (mem_allLetters a)
  | [a, b] =>
    have h1 := List.all_eq_true.mp check_len2 a (mem_allLetters a)
    exact List.all_eq_true.mp h1 b (mem_allLetters b)
  | [a, b, c] =>
    have h1 := List.all_eq_true.mp check_len3 a (mem_allLetters a)
    have h2 := List.all_eq_true.mp h1 b (mem_allLetters b)
    exact List.all_eq_true.mp h2 c (mem_allLetters c)
  | [a, b, c, d] => exact check_len4 a b c d
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hw; omega

private theorem algoConjNat_le_abelianL1Nat_of_length_le_four {w : List (Fin 2 × Bool)}
    (hred : FreeGroup.IsReduced w) (hlen : w.length ≤ 4) (hcomm : ¬ isCommABClass w) :
    algoConjNat w ≤ abelianL1Nat w := by
  have h1 := checkWordLeFour_eq_true hlen
  have hr : isReducedB w = true := (isReducedB_eq_true_iff w).mpr hred
  have hc : isCommABClass w = false := Bool.eq_false_iff.mpr hcomm
  rw [checkWordLeFour, hr, hc] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1

private theorem one_le_abelianL1Nat_of_length_le_four {w : List (Fin 2 × Bool)}
    (hne : w ≠ []) (hred : FreeGroup.IsReduced w) (hlen : w.length ≤ 4)
    (hcomm : ¬ isCommABClass w) : 1 ≤ abelianL1Nat w := by
  have h1 := checkWordLeFour_eq_true hlen
  have hr : isReducedB w = true := (isReducedB_eq_true_iff w).mpr hred
  have hc : isCommABClass w = false := Bool.eq_false_iff.mpr hcomm
  have he : w.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  rw [checkWordLeFour, hr, hc, he] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.2

/-- For every `b : FreeGroup (Fin 2)` whose reduced word has length at most `4` and does not lie
in the symmetry class of `commAB`, we have `maxHomogLength b = maxConjLength b`. -/
theorem maxHomogLength_eq_maxConjLength_of_length_le_four {b : FreeGroup (Fin 2)}
    (hlen : b.toWord.length ≤ 4) (hcomm : ¬ isCommABClass b.toWord) :
    maxHomogLength b = maxConjLength b := by
  have h1 : abelianL1Seminorm b ≤ maxHomogLength b := abelianL1Seminorm_le_maxHomogLength b
  have h2 : maxHomogLength b ≤ maxConjLength b := maxHomogLength_le_maxConjLength b
  have h3 : maxConjLength b ≤ (algoConjNat b.toWord : ℝ) := by
    simpa [FreeGroup.mk_toWord] using maxConjLength_mk_le_algoConjNat b.toWord
  have h4 : (algoConjNat b.toWord : ℝ) ≤ (abelianL1Nat b.toWord : ℝ) := by
    exact_mod_cast algoConjNat_le_abelianL1Nat_of_length_le_four
      FreeGroup.isReduced_toWord hlen hcomm
  have h5 : abelianL1Seminorm b = (abelianL1Nat b.toWord : ℝ) := by
    simpa [FreeGroup.mk_toWord] using abelianL1Seminorm_mk b.toWord
  linarith

/-- For every nontrivial `b : FreeGroup (Fin 2)` with `b.toWord.length ≤ 4` and
`¬ isCommABClass b.toWord`, `1 ≤ maxHomogLength b`. -/
theorem one_le_maxHomogLength_of_length_le_four {b : FreeGroup (Fin 2)} (hb : b ≠ 1)
    (hlen : b.toWord.length ≤ 4) (hcomm : ¬ isCommABClass b.toWord) :
    1 ≤ maxHomogLength b := by
  have hne : b.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hb
  have hnat : 1 ≤ abelianL1Nat b.toWord :=
    one_le_abelianL1Nat_of_length_le_four hne FreeGroup.isReduced_toWord hlen hcomm
  have h1 : (1 : ℝ) ≤ (abelianL1Nat b.toWord : ℝ) := by exact_mod_cast hnat
  have h2 : abelianL1Seminorm b = (abelianL1Nat b.toWord : ℝ) := by
    simpa [FreeGroup.mk_toWord] using abelianL1Seminorm_mk b.toWord
  exact h1.trans (h2.symm.le.trans (abelianL1Seminorm_le_maxHomogLength b))

/-- Positivity corollary: any nontrivial `b : FreeGroup (Fin 2)` with `b.toWord.length ≤ 4`
outside `isCommABClass` has `0 < maxHomogLength b`. -/
theorem pos_maxHomogLength_of_length_le_four {b : FreeGroup (Fin 2)} (hb : b ≠ 1)
    (hlen : b.toWord.length ≤ 4) (hcomm : ¬ isCommABClass b.toWord) :
    0 < maxHomogLength b :=
  lt_of_lt_of_le zero_lt_one (one_le_maxHomogLength_of_length_le_four hb hlen hcomm)

/-- Quantitative usefulness bound for families `a * b ^ k` when
`maxHomogLength b = maxConjLength b` and `0 < maxHomogLength b`. -/
theorem usefulnessRatio_mul_pow_le {a b : FreeGroup (Fin 2)}
    (hb_eq : maxHomogLength b = maxConjLength b) (hb_pos : 0 < maxHomogLength b)
    {k n : ℕ} (hn : 1 ≤ n) (hk : maxConjLength a < (k : ℝ) * maxHomogLength b) :
    0 < maxConjLength ((a * b ^ k) ^ n) ∧
      1 ≤ usefulnessRatio (a * b ^ k) n ∧
      usefulnessRatio (a * b ^ k) n ≤
        ((k : ℝ) * maxHomogLength b + maxConjLength a) /
          ((k : ℝ) * maxHomogLength b - maxConjLength a) := by
  let g : FreeGroup (Fin 2) := a * b ^ k
  have hden_pos : 0 < (k : ℝ) * maxHomogLength b - maxConjLength a := sub_pos.mpr hk
  have hhom_lb : (k : ℝ) * maxHomogLength b - maxConjLength a ≤ maxHomogLength g := by
    have htri : maxHomogLength (b ^ k) ≤ maxHomogLength a⁻¹ + maxHomogLength g := by
      have hbpow : b ^ k = a⁻¹ * g := by simp [g]
      rw [hbpow, maxHomogLength_def, maxHomogLength_def, maxHomogLength_def]
      exact map_mul_le_add maxHomogSeminorm a⁻¹ g
    rw [maxHomogLength_pow, maxHomogLength_inv] at htri
    have ha : maxHomogLength a ≤ maxConjLength a := maxHomogLength_le_maxConjLength a
    linarith
  have hpow_lb : (k : ℝ) * maxHomogLength b - maxConjLength a ≤
      maxConjLength (g ^ n) / (n : ℝ) := by
    have h1 : maxHomogLength g = maxHomogLength (g ^ n) / (n : ℝ) :=
      maxHomogLength_eq_div_pow hn
    have h2 : maxHomogLength (g ^ n) / (n : ℝ) ≤ maxConjLength (g ^ n) / (n : ℝ) :=
      div_le_div_of_nonneg_right (maxHomogLength_le_maxConjLength (g ^ n)) (Nat.cast_nonneg n)
    linarith
  have hdiv_pos : 0 < maxConjLength (g ^ n) / (n : ℝ) := lt_of_lt_of_le hden_pos hpow_lb
  have hpow_pos : 0 < maxConjLength (g ^ n) := by
    rwa [lt_div_iff₀ (Nat.cast_pos.mpr hn), zero_mul] at hdiv_pos
  have hnum_ub : maxConjLength g ≤ (k : ℝ) * maxHomogLength b + maxConjLength a := by
    have htri : maxConjLength g ≤ maxConjLength a + maxConjLength (b ^ k) := by
      rw [maxConjLength_def, maxConjLength_def, maxConjLength_def]
      exact map_mul_le_add maxConjSeminorm a (b ^ k)
    have hpowk : maxConjLength (b ^ k) ≤ (k : ℝ) * maxConjLength b := by
      rw [maxConjLength_def, maxConjLength_def]
      exact groupSeminorm_pow_le maxConjSeminorm b k
    rw [← hb_eq] at hpowk
    linarith
  refine ⟨hpow_pos, one_le_usefulnessRatio hn hpow_pos, ?_⟩
  rw [usefulnessRatio_def]
  exact div_le_div₀
    (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hb_pos.le) (maxConjLength_nonneg a))
    hnum_ub hden_pos hpow_lb

/-- Asymptotic theorem: whenever `maxHomogLength b = maxConjLength b` and
`0 < maxHomogLength b`, the usefulness ratio `usefulnessRatio (a * b ^ k) n` converges to `1`
as `k → ∞`, uniformly in `n ≥ 1`. -/
theorem tendsto_usefulnessRatio_mul_pow {a b : FreeGroup (Fin 2)}
    (hb_eq : maxHomogLength b = maxConjLength b) (hb_pos : 0 < maxHomogLength b) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n ≥ 1, |usefulnessRatio (a * b ^ k) n - 1| < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ :=
    exists_nat_gt ((maxConjLength a + 2 * maxConjLength a / ε) / maxHomogLength b)
  refine ⟨K, fun k hk n hn ↦ ?_⟩
  have hk_real : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_gt : (maxConjLength a + 2 * maxConjLength a / ε) / maxHomogLength b < (k : ℝ) :=
    lt_of_lt_of_le hK hk_real
  have hk_mul : maxConjLength a + 2 * maxConjLength a / ε < (k : ℝ) * maxHomogLength b :=
    (div_lt_iff₀ hb_pos).mp hk_gt
  have h2a_nonneg : 0 ≤ 2 * maxConjLength a / ε :=
    div_nonneg (mul_nonneg (by norm_num) (maxConjLength_nonneg a)) hε.le
  have hk_cond : maxConjLength a < (k : ℝ) * maxHomogLength b := by linarith
  obtain ⟨_, h1, hle⟩ := usefulnessRatio_mul_pow_le hb_eq hb_pos hn hk_cond
  have hden_pos : 0 < (k : ℝ) * maxHomogLength b - maxConjLength a := sub_pos.mpr hk_cond
  have hgap : 2 * maxConjLength a / ε < (k : ℝ) * maxHomogLength b - maxConjLength a := by
    linarith
  have hdiff_lt : 2 * maxConjLength a / ((k : ℝ) * maxHomogLength b - maxConjLength a) < ε := by
    rw [div_lt_iff₀ hden_pos]
    rw [div_lt_iff₀ hε] at hgap
    linarith
  have hbound : usefulnessRatio (a * b ^ k) n - 1 < ε := by
    have hsplit :
        ((k : ℝ) * maxHomogLength b + maxConjLength a) /
            ((k : ℝ) * maxHomogLength b - maxConjLength a) - 1 =
          2 * maxConjLength a / ((k : ℝ) * maxHomogLength b - maxConjLength a) := by
      field_simp [hden_pos.ne']
      ring
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  exact hbound

/-- Concrete usefulness bound for any nontrivial `b` of length at most `4` outside
`isCommABClass`. -/
theorem usefulnessRatio_mul_pow_le_of_length_le_four {a b : FreeGroup (Fin 2)} (hb : b ≠ 1)
    (hlen : b.toWord.length ≤ 4) (hcomm : ¬ isCommABClass b.toWord) {k n : ℕ} (hn : 1 ≤ n)
    (hk : maxConjLength a < (k : ℝ) * maxHomogLength b) :
    0 < maxConjLength ((a * b ^ k) ^ n) ∧
      1 ≤ usefulnessRatio (a * b ^ k) n ∧
      usefulnessRatio (a * b ^ k) n ≤
        ((k : ℝ) * maxHomogLength b + maxConjLength a) /
          ((k : ℝ) * maxHomogLength b - maxConjLength a) :=
  usefulnessRatio_mul_pow_le
    (maxHomogLength_eq_maxConjLength_of_length_le_four hlen hcomm)
    (pos_maxHomogLength_of_length_le_four hb hlen hcomm) hn hk

/-- Concrete asymptotic theorem: for any nontrivial `b` of length at most `4` outside
`isCommABClass`, `usefulnessRatio (a * b ^ k) n → 1` as `k → ∞` uniformly in `n ≥ 1`. -/
theorem tendsto_usefulnessRatio_mul_pow_of_length_le_four {a b : FreeGroup (Fin 2)}
    (hb : b ≠ 1) (hlen : b.toWord.length ≤ 4) (hcomm : ¬ isCommABClass b.toWord) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n ≥ 1, |usefulnessRatio (a * b ^ k) n - 1| < ε :=
  tendsto_usefulnessRatio_mul_pow
    (maxHomogLength_eq_maxConjLength_of_length_le_four hlen hcomm)
    (pos_maxHomogLength_of_length_le_four hb hlen hcomm)

end LengthLeFourAndAsymptotics

end Papers.arxiv_1904_05214
