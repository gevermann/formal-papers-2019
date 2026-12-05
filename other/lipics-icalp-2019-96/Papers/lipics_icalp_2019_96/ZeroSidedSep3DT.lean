module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.ZeroSidedSep2DT

/-!
# Zero-Sided Separation `k = 3` Promise Problem and Leaf Witness Lemma (Theorem 2(iii))

Three-tag block promise problem `zpp3Fn`, its `ZPP_{1/3}^{NP[1]dt}` upper bound (cost `≤ 2`),
and its deterministic leaf witness lemma used in `ZeroSidedSep3` to establish the `k = 3` case
of Theorem 2(iii) in Watson (ICALP 2019).

## Main definitions

* `Papers.«lipics-icalp-2019-96».zpp3Fn`: three-tag block promise problem separating
  `ZPP_{1/3}^{NP[1]}` from `ZPP_{>1/3}^{NP[1]}`.
* `Papers.«lipics-icalp-2019-96».z3Default`: canonical valid `0`-input for `zpp3Fn N`.

## Main results

* `Papers.«lipics-icalp-2019-96».zpp3_ub`: `ZPP_{1/3}^{NP[1]dt}(zpp3Fn N) ≤ 2`.
* `Papers.«lipics-icalp-2019-96».z3_same_leaf_score_le_one`: deterministic leaf witness bound.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Logic.PL
open scoped BigOperators

public section

/-! ### Parameters and Coordinate Layout for `zpp3Fn` (`k = 3`) -/

/-- Block-index bit-length `b = ℓ / 2` for `zpp3Fn`. -/
@[expose] def z3B (ℓ : ℕ) : ℕ := ℓ / 2

/-- Characterization of `z3B`. -/
theorem z3B_eq (ℓ : ℕ) : z3B ℓ = ℓ / 2 := rfl

/-- Payload bit-length `a = ℓ - 2 - ℓ / 2` for `zpp3Fn`. -/
@[expose] def z3A (ℓ : ℕ) : ℕ := ℓ - 2 - ℓ / 2

/-- Number of blocks `m = 2 ^ (ℓ / 2)` for `zpp3Fn`. -/
@[expose] def z3M (ℓ : ℕ) : ℕ := 2 ^ z3B ℓ

/-- Characterization of `z3M`. -/
theorem z3M_eq_pow (ℓ : ℕ) : z3M ℓ = 2 ^ z3B ℓ := rfl

/-- Payload size `s = 2 ^ (ℓ - 2 - ℓ / 2)` per block for `zpp3Fn`. -/
@[expose] def z3S (ℓ : ℕ) : ℕ := 2 ^ z3A ℓ

/-- Exception count `r = 2 ^ (ℓ / 4 - 2)` for `zpp3Fn`. -/
@[expose] def z3R (ℓ : ℕ) : ℕ := 2 ^ (ℓ / 4 - 2)

/-- Characterization of `z3R`. -/
theorem z3R_eq_pow (ℓ : ℕ) : z3R ℓ = 2 ^ (ℓ / 4 - 2) := rfl

/-- Ceiling third `c = (m + 2) / 3` so `m ≤ 3 * c ≤ m + 2`. -/
@[expose] def z3C (ℓ : ℕ) : ℕ := (z3M ℓ + 2) / 3

theorem z3_param_facts {ℓ : ℕ} (hℓ : 12 ≤ ℓ) :
    2 + z3B ℓ + z3A ℓ = ℓ ∧
    4 * z3M ℓ * z3S ℓ = 2 ^ ℓ ∧
    2 ≤ z3R ℓ ∧
    16 * z3R ℓ * z3R ℓ ≤ z3M ℓ ∧
    z3R ℓ ≤ z3S ℓ ∧
    z3M ℓ ≤ 3 * z3C ℓ ∧
    3 * z3C ℓ ≤ z3M ℓ + 2 ∧
    10 * z3R ℓ < z3C ℓ := by
  have hsum : 2 + z3B ℓ + z3A ℓ = ℓ := by unfold z3B z3A; omega
  have hprod : 4 * z3M ℓ * z3S ℓ = 2 ^ ℓ := by
    unfold z3M z3S
    calc 4 * 2 ^ z3B ℓ * 2 ^ z3A ℓ = 2 ^ (2 + z3B ℓ + z3A ℓ) := by
          rw [pow_add, pow_add]; norm_num
      _ = 2 ^ ℓ := by rw [hsum]
  have hr2 : 2 ≤ z3R ℓ := by
    unfold z3R
    have : 1 ≤ ℓ / 4 - 2 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (ℓ / 4 - 2) := Nat.pow_le_pow_right (by decide) this
  have h16rr : 16 * z3R ℓ * z3R ℓ ≤ z3M ℓ := by
    unfold z3R z3M z3B
    calc 16 * 2 ^ (ℓ / 4 - 2) * 2 ^ (ℓ / 4 - 2)
        = 2 ^ (4 + (ℓ / 4 - 2) + (ℓ / 4 - 2)) := by
          rw [pow_add, pow_add]; norm_num
      _ ≤ 2 ^ (ℓ / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hrs : z3R ℓ ≤ z3S ℓ := by
    unfold z3R z3S z3A
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3c_ge : z3M ℓ ≤ 3 * z3C ℓ := by unfold z3C; omega
  have h3c_le : 3 * z3C ℓ ≤ z3M ℓ + 2 := by unfold z3C; omega
  have h10r : 10 * z3R ℓ < z3C ℓ := by
    have h32 : 32 * z3R ℓ ≤ z3M ℓ := by nlinarith
    omega
  exact ⟨hsum, hprod, hr2, h16rr, hrs, h3c_ge, h3c_le, h10r⟩

private theorem z3_pow_log_le {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) : 2 ^ Nat.log 2 N ≤ N := by
  have hN0 : N ≠ 0 := by intro h; subst h; simp at hℓ
  exact Nat.pow_log_le_self 2 hN0

/-- First tag bit coordinate `4 * i` in `Fin N` for block `i`. -/
@[expose] def z3Tag0Idx (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N))) : Fin N :=
  ⟨4 * i.val, by
    have ⟨_, hprod, _, _, _, _, _, _⟩ := z3_param_facts hℓ
    have hpow := z3_pow_log_le hℓ
    have hs1 : 1 ≤ z3S (Nat.log 2 N) := Nat.one_le_two_pow
    have hi := i.isLt
    nlinarith⟩

/-- Coordinate value of `z3Tag0Idx`. -/
theorem z3Tag0Idx_val {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N))) :
    (z3Tag0Idx N hℓ i).val = 4 * i.val := rfl

/-- Second tag bit coordinate `1 + 4 * i` in `Fin N` for block `i`. -/
@[expose] def z3Tag1Idx (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N))) : Fin N :=
  ⟨1 + 4 * i.val, by
    have ⟨_, hprod, _, _, _, _, _, _⟩ := z3_param_facts hℓ
    have hpow := z3_pow_log_le hℓ
    have hs1 : 1 ≤ z3S (Nat.log 2 N) := Nat.one_le_two_pow
    have hi := i.isLt
    nlinarith⟩

/-- Coordinate value of `z3Tag1Idx`. -/
theorem z3Tag1Idx_val {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N))) :
    (z3Tag1Idx N hℓ i).val = 1 + 4 * i.val := rfl

/-- Payload bit coordinate `2 + 4 * (i + m * j)` in `Fin N` for block `i` and offset `j`. -/
@[expose] def z3PayIdx (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N)))
    (j : Fin (z3S (Nat.log 2 N))) : Fin N :=
  ⟨2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val), by
    have ⟨_, hprod, _, _, _, _, _, _⟩ := z3_param_facts hℓ
    have hpow := z3_pow_log_le hℓ
    have hi := i.isLt; have hj := j.isLt
    have h1 : i.val + z3M (Nat.log 2 N) * j.val < z3M (Nat.log 2 N) * z3S (Nat.log 2 N) := by
      have : z3M (Nat.log 2 N) * (j.val + 1) ≤ z3M (Nat.log 2 N) * z3S (Nat.log 2 N) :=
        Nat.mul_le_mul_left _ hj
      nlinarith
    nlinarith⟩

/-- Coordinate value of `z3PayIdx`. -/
theorem z3PayIdx_val {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N)))
    (j : Fin (z3S (Nat.log 2 N))) :
    (z3PayIdx N hℓ i j).val = 2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val) := rfl

theorem z3Tag0Idx_injective {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) :
    Function.Injective (z3Tag0Idx N hℓ) := by
  intro i₁ i₂ h; have hv := congrArg Fin.val h; dsimp only [z3Tag0Idx] at hv
  exact Fin.ext (by omega)

theorem z3Tag1Idx_injective {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) :
    Function.Injective (z3Tag1Idx N hℓ) := by
  intro i₁ i₂ h; have hv := congrArg Fin.val h; dsimp only [z3Tag1Idx] at hv
  exact Fin.ext (by omega)

theorem z3PayIdx_injective {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) :
    Function.Injective fun p : Fin (z3M (Nat.log 2 N)) × Fin (z3S (Nat.log 2 N)) =>
      z3PayIdx N hℓ p.1 p.2 := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv := congrArg Fin.val h; dsimp only [z3PayIdx] at hv
  have hm : 0 < z3M (Nat.log 2 N) := Nat.two_pow_pos _
  have heq : i₁.val + z3M (Nat.log 2 N) * j₁.val = i₂.val + z3M (Nat.log 2 N) * j₂.val := by omega
  have hi : i₁.val = i₂.val := by
    have hmod := congrArg (· % z3M (Nat.log 2 N)) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
    exact hmod
  have hj : j₁.val = j₂.val := by nlinarith
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Decoded ternary block tag in `{0, 1, 2}` from `(t0, t1)`:
`(false, false) ↦ 0`, `(true, false) ↦ 1`, `(_, true) ↦ 2`. -/
@[expose] def z3Tag (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool)
    (i : Fin (z3M (Nat.log 2 N))) : Fin 3 :=
  if α (z3Tag1Idx N hℓ i) then 2
  else if α (z3Tag0Idx N hℓ i) then 1
  else 0

/-- Evaluation equation for `z3Tag`. -/
theorem z3Tag_eq {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool)
    (i : Fin (z3M (Nat.log 2 N))) :
    z3Tag N hℓ α i =
      if α (z3Tag1Idx N hℓ i) then 2 else if α (z3Tag0Idx N hℓ i) then 1 else 0 := rfl

/-- Hamming weight of the payload block `w^{(i)}` of `α`. -/
@[expose] def z3PayWt (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool)
    (i : Fin (z3M (Nat.log 2 N))) : ℕ :=
  (Finset.univ.filter fun j : Fin (z3S (Nat.log 2 N)) => α (z3PayIdx N hℓ i j) = true).card

/-- Cardinality characterization of `z3PayWt`. -/
theorem z3PayWt_eq_card {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool)
    (i : Fin (z3M (Nat.log 2 N))) :
    z3PayWt N hℓ α i =
      (Finset.univ.filter fun j : Fin (z3S (Nat.log 2 N)) => α (z3PayIdx N hℓ i j) = true).card :=
  rfl

/-- Common well-formedness condition for `zpp3Fn N`: every block has payload weight `≤ 1` and
never uses the forbidden tag encoding `(true, true)`. -/
@[expose] def z3WellFormed (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool) : Prop :=
  (∀ i : Fin (z3M (Nat.log 2 N)), z3PayWt N hℓ α i ≤ 1) ∧
  (∀ i : Fin (z3M (Nat.log 2 N)), ¬ (α (z3Tag0Idx N hℓ i) = true ∧ α (z3Tag1Idx N hℓ i) = true))

/-- Type-0 (`val = false`) promise condition for `zpp3Fn N`. -/
@[expose] def z3IsType0 (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool) : Prop :=
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  let c := z3C ℓ
  let r := z3R ℓ
  z3WellFormed N hℓ α ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 0).card = c + r ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 0 ∧ z3PayWt N hℓ α i = 0).card = c ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 1).card = m - 2 * c ∧
  (∀ i : Fin m, z3Tag N hℓ α i = 1 → z3PayWt N hℓ α i = 1) ∧
  (∀ i : Fin m, z3Tag N hℓ α i = 2 → z3PayWt N hℓ α i = 0)

/-- Type-1 (`val = true`) promise condition for `zpp3Fn N`. -/
@[expose] def z3IsType1 (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool) : Prop :=
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  let c := z3C ℓ
  let r := z3R ℓ
  z3WellFormed N hℓ α ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 0).card = m - 2 * c ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 1).card = c + r ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 1 ∧ z3PayWt N hℓ α i = 0).card = c ∧
  (∀ i : Fin m, z3Tag N hℓ α i = 0 → z3PayWt N hℓ α i = 1) ∧
  (∀ i : Fin m, z3Tag N hℓ α i = 2 → z3PayWt N hℓ α i = 0)

/-- Type-2 (`val = false`) promise condition for `zpp3Fn N`. -/
@[expose] def z3IsType2 (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool) : Prop :=
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  let c := z3C ℓ
  let r := z3R ℓ
  z3WellFormed N hℓ α ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 0).card = c - r ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 1).card = c - r ∧
  (Finset.univ.filter fun i : Fin m => z3Tag N hℓ α i = 2 ∧ z3PayWt N hℓ α i = 1).card = c ∧
  (∀ i : Fin m, z3Tag N hℓ α i = 0 → z3PayWt N hℓ α i = 1) ∧
  (∀ i : Fin m, z3Tag N hℓ α i = 1 → z3PayWt N hℓ α i = 1)

private theorem z3_types_disjoint {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) {α : Fin N → Bool} :
    (z3IsType0 N hℓ α → ¬ z3IsType1 N hℓ α) ∧
    (z3IsType2 N hℓ α → ¬ z3IsType1 N hℓ α) := by
  have ⟨_, _, hr2, _, _, h3c_ge, h3c_le, h10r⟩ := z3_param_facts hℓ
  refine ⟨fun h0 h1 => ?_, fun h2 h1 => ?_⟩
  · have := h0.2.1; have := h1.2.1; omega
  · have := h2.2.2.1; have := h1.2.2.1; omega

/-- Three-tag block partial Boolean function `zpp3Fn N` separating `ZPP_{1/3}^{NP[1]}` from
`ZPP_{>1/3}^{NP[1]}`. For `Nat.log 2 N < 12`, it defaults to `{all-false} ↦ false`. -/
noncomputable def zpp3Fn (N : ℕ) : PartialBoolFn (Fin N) :=
  if hℓ : 12 ≤ Nat.log 2 N then
    { dom := { α | z3IsType0 N hℓ α ∨ z3IsType1 N hℓ α ∨ z3IsType2 N hℓ α }
      val := fun α => @decide (z3IsType1 N hℓ α) (Classical.propDecidable _) }
  else
    { dom := { fun _ => false }
      val := fun _ => false }

theorem mem_zpp3Fn_dom_iff {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (α : Fin N → Bool) :
    α ∈ (zpp3Fn N).dom ↔ z3IsType0 N hℓ α ∨ z3IsType1 N hℓ α ∨ z3IsType2 N hℓ α := by
  simp [zpp3Fn, hℓ]

theorem zpp3Fn_val_of_type0 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) {α : Fin N → Bool}
    (h0 : z3IsType0 N hℓ α) : (zpp3Fn N).val α = false := by
  classical
  simp only [zpp3Fn, hℓ, ↓reduceDIte]
  exact decide_eq_false ((z3_types_disjoint hℓ).1 h0)

theorem zpp3Fn_val_of_type1 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) {α : Fin N → Bool}
    (h1 : z3IsType1 N hℓ α) : (zpp3Fn N).val α = true := by
  classical
  simp only [zpp3Fn, hℓ, ↓reduceDIte]
  exact decide_eq_true h1

theorem zpp3Fn_val_of_type2 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) {α : Fin N → Bool}
    (h2 : z3IsType2 N hℓ α) : (zpp3Fn N).val α = false := by
  classical
  simp only [zpp3Fn, hℓ, ↓reduceDIte]
  exact decide_eq_false ((z3_types_disjoint hℓ).2 h2)

theorem zpp3Fn_val_eq_false_of_lt {N : ℕ} (hℓ : ¬ (12 ≤ Nat.log 2 N)) (α : Fin N → Bool) :
    (zpp3Fn N).val α = false := by
  simp [zpp3Fn, hℓ]

/-- Canonical valid Type-0 input for `zpp3Fn N`. -/
def z3Default (N : ℕ) : Fin N → Bool :=
  if 12 ≤ Nat.log 2 N then
    let ℓ := Nat.log 2 N
    let m := z3M ℓ
    let c := z3C ℓ
    let r := z3R ℓ
    fun idx =>
      if idx.val % 4 = 0 then
        let i := idx.val / 4
        decide (c + r ≤ i ∧ i < m - c + r)
      else if idx.val % 4 = 1 then
        let i := idx.val / 4
        decide (m - c + r ≤ i ∧ i < m)
      else if idx.val % 4 = 2 then
        let q := idx.val / 4
        decide (idx.val < 2 ^ ℓ ∧ q / m = 0 ∧ c ≤ q % m ∧ q % m < m - c + r)
      else false
  else
    fun _ => false

theorem z3Default_mem_dom (N : ℕ) : z3Default N ∈ (zpp3Fn N).dom := by
  by_cases hℓ : 12 ≤ Nat.log 2 N
  · rw [mem_zpp3Fn_dom_iff hℓ]; left
    let ℓ := Nat.log 2 N
    let m := z3M ℓ
    let s := z3S ℓ
    let c := z3C ℓ
    let r := z3R ℓ
    have ⟨_, hprod, hr2, _, hrs, h3c_ge, h3c_le, h10r⟩ :
        2 + z3B ℓ + z3A ℓ = ℓ ∧ 4 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
        16 * r * r ≤ m ∧ r ≤ s ∧ m ≤ 3 * c ∧ 3 * c ≤ m + 2 ∧ 10 * r < c := z3_param_facts hℓ
    have hm : 0 < m := Nat.two_pow_pos _
    have hs : 0 < s := Nat.two_pow_pos _
    have ht0 : ∀ i : Fin m, z3Default N (z3Tag0Idx N hℓ i) =
        decide (c + r ≤ i.val ∧ i.val < m - c + r) := by
      intro i
      dsimp only [z3Default, z3Tag0Idx, m, c, r, ℓ]
      simp only [hℓ, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 4)]
    have ht1 : ∀ i : Fin m, z3Default N (z3Tag1Idx N hℓ i) =
        decide (m - c + r ≤ i.val ∧ i.val < m) := by
      intro i
      dsimp only [z3Default, z3Tag1Idx, m, c, r, ℓ]
      have hm1 : (1 + 4 * i.val) % 4 = 1 := by omega
      have hd4 : (1 + 4 * i.val) / 4 = i.val := by omega
      simp only [hℓ, ↓reduceIte, hm1, hd4, show (1 : ℕ) ≠ 0 by decide]
    have htag : ∀ i : Fin m, z3Tag N hℓ (z3Default N) i =
        if m - c + r ≤ i.val then 2 else if c + r ≤ i.val then 1 else 0 := by
      intro i
      simp only [z3Tag, ht0 i, ht1 i, decide_eq_true_eq, i.isLt, and_true]
      split_ifs <;> omega
    have hpay : ∀ (i : Fin m) (j : Fin s),
        z3Default N (z3PayIdx N hℓ i j) =
          decide (j.val = 0 ∧ c ≤ i.val ∧ i.val < m - c + r) := by
      intro i j
      dsimp only [z3Default, z3PayIdx, m, s, c, r, ℓ]
      have hm2 : (2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val)) % 4 = 2 := by omega
      have hdiv4 : (2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val)) / 4 =
          i.val + z3M (Nat.log 2 N) * j.val := by omega
      have hlt : 2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val) < 2 ^ Nat.log 2 N := by
        have hi := i.isLt; have hj := j.isLt
        have : z3M (Nat.log 2 N) * (j.val + 1) ≤ z3M (Nat.log 2 N) * z3S (Nat.log 2 N) :=
          Nat.mul_le_mul_left _ hj
        dsimp only [m, s, ℓ] at hprod hi hj ⊢; nlinarith
      have hq : (i.val + z3M (Nat.log 2 N) * j.val) / z3M (Nat.log 2 N) = j.val := by
        rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt i.isLt, zero_add]
      have hrem : (i.val + z3M (Nat.log 2 N) * j.val) % z3M (Nat.log 2 N) = i.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      simp only [hℓ, ↓reduceIte, hm2, hdiv4, hlt, hq, hrem, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, true_and]
    have hwt : ∀ i : Fin m,
        z3PayWt N hℓ (z3Default N) i = if c ≤ i.val ∧ i.val < m - c + r then 1 else 0 := by
      intro i
      simp only [z3PayWt, hpay]
      by_cases hi : c ≤ i.val ∧ i.val < m - c + r
      · have hfilt : (Finset.univ.filter fun j : Fin s =>
            decide (j.val = 0 ∧ c ≤ i.val ∧ i.val < m - c + r) = true) = {⟨0, hs⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_singleton, hi, and_true]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        rw [hfilt, Finset.card_singleton, ite_eq_left_iff.mpr fun h => absurd hi h]
      · have hfilt : (Finset.univ.filter fun j : Fin s =>
            decide (j.val = 0 ∧ c ≤ i.val ∧ i.val < m - c + r) = true) = ∅ := by
          ext j; simp [hi]
        rw [hfilt, Finset.card_empty, ite_eq_right_iff.mpr fun h => absurd h hi]
    have hcard_iv : ∀ a b : ℕ, a ≤ b → b ≤ m →
        (Finset.univ.filter fun i : Fin m => a ≤ i.val ∧ i.val < b).card = b - a := by
      intro a b hab hbm
      have hbij : (Finset.univ.filter fun i : Fin m => a ≤ i.val ∧ i.val < b).card =
          (Finset.univ : Finset (Fin (b - a))).card :=
        Finset.card_bij (fun i hi => ⟨i.val - a, by
            have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp only at hv
            exact Fin.ext (by omega))
          (fun k _ => ⟨⟨a + k.val, by omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by simp)⟩)
      simpa using hbij
    refine ⟨⟨fun i => by rw [hwt]; split_ifs <;> omega, fun i ⟨h0, h1⟩ => by
      rw [ht0, decide_eq_true_eq] at h0; rw [ht1, decide_eq_true_eq] at h1; omega⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (z3Default N) i = 0) =
          Finset.univ.filter fun i : Fin m => 0 ≤ i.val ∧ i.val < c + r := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, htag i, Nat.zero_le,
          true_and]
        split_ifs <;> simp_all; omega
      rw [hfilt, hcard_iv 0 (c + r) (Nat.zero_le _) (by omega)]; change c + r - 0 = c + r; omega
    · have hfilt : (Finset.univ.filter fun i : Fin m =>
          z3Tag N hℓ (z3Default N) i = 0 ∧ z3PayWt N hℓ (z3Default N) i = 0) =
          Finset.univ.filter fun i : Fin m => 0 ≤ i.val ∧ i.val < c := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, htag i, hwt i,
          Nat.zero_le, true_and]
        split_ifs <;> simp_all <;> omega
      rw [hfilt, hcard_iv 0 c (Nat.zero_le _) (by omega)]; change c - 0 = c; omega
    · have hfilt : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (z3Default N) i = 1) =
          Finset.univ.filter fun i : Fin m => c + r ≤ i.val ∧ i.val < m - c + r := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, htag i]
        split_ifs <;> simp_all
      rw [hfilt, hcard_iv (c + r) (m - c + r) (by omega) (by omega)]
      change m - c + r - (c + r) = m - 2 * c; omega
    · intro i hi
      rw [htag i] at hi; rw [hwt i]
      split_ifs at hi <;> simp_all; omega
    · intro i hi
      rw [htag i] at hi; rw [hwt i]
      split_ifs at hi <;> simp_all
  · simp [zpp3Fn, z3Default, hℓ]

/-! ### Decision-Tree Upper Bound: `ZPP_{1/3}^{NP[1]dt}(zpp3Fn N) ≤ 2` -/

/-- Upper bound: `zpp3Fn N` is computed by a `ZPP_{1/3}^{NP[1]dt}` randomized decision tree of
cost at most `3` (depth `2`, DNF width `1`). -/
theorem zpp3_ub (N : ℕ) :
    ∃ T : RandNPOracleDTree (Fin N) 1 (Option Bool),
      T.cost ≤ 3 ∧ T.ComputesZPP (1 / 3) (zpp3Fn N) := by
  by_cases hℓ : 12 ≤ Nat.log 2 N
  · let ℓ := Nat.log 2 N
    let m := z3M ℓ
    let s := z3S ℓ
    let c := z3C ℓ
    have ⟨_, _, _, _, _, h3c_ge, _, _⟩ :
        2 + z3B ℓ + z3A ℓ = ℓ ∧ 4 * m * s = 2 ^ ℓ ∧ 2 ≤ z3R ℓ ∧
        16 * z3R ℓ * z3R ℓ ≤ m ∧ z3R ℓ ≤ s ∧ m ≤ 3 * c ∧
        3 * c ≤ m + 2 ∧ 10 * z3R ℓ < c := z3_param_facts hℓ
    have hm_pos : 0 < m := Nat.two_pow_pos _
    let payDNF (i : Fin m) : DNF (Fin N) :=
      (List.finRange s).map fun j => [(z3PayIdx N hℓ i j, true)]
    have hpayDNF_eval : ∀ (i : Fin m) (α : Fin N → Bool),
        (payDNF i).eval α = true ↔ 1 ≤ z3PayWt N hℓ α i := by
      intro i α
      rw [DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨term, hmem, hev⟩
        simp only [payDNF, List.mem_map, List.mem_finRange, true_and] at hmem
        obtain ⟨j, rfl⟩ := hmem
        rw [Term.eval_eq_true_iff] at hev
        have hj : α (z3PayIdx N hℓ i j) = true := by
          have := hev (z3PayIdx N hℓ i j, true) (by simp); simpa using this
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      · intro hpos
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨[(z3PayIdx N hℓ i j, true)], ?_, ?_⟩
        · simp only [payDNF, List.mem_map, List.mem_finRange, true_and]; exact ⟨j, rfl⟩
        · rw [Term.eval_eq_true_iff]; intro lit hlit
          simp only [List.mem_singleton] at hlit; subst hlit; simpa using hj
    have hpayDNF_w : ∀ i : Fin m, dnfWidth (payDNF i) ≤ 1 := by
      intro i; rw [dnfWidth_le_iff]; intro term hmem
      simp only [payDNF, List.mem_map, List.mem_finRange, true_and] at hmem
      obtain ⟨_, rfl⟩ := hmem; simp
    let leafTag (i : Fin m) (tg : Fin 3) : NPOracleLeaf (Fin N) 1 (Option Bool) :=
      ⟨fun _ => payDNF i, fun ans =>
        if tg = 0 then (if ans 0 then none else some false)
        else if tg = 1 then (if ans 0 then none else some true)
        else (if ans 0 then some false else none)⟩
    let mkTree (i : Fin m) : NPOracleDTree (Fin N) 1 (Option Bool) :=
      .node (z3Tag1Idx N hℓ i)
        (.node (z3Tag0Idx N hℓ i) (.leaf (leafTag i 0)) (.leaf (leafTag i 1)))
        (.leaf (leafTag i 2))
    let T : RandNPOracleDTree (Fin N) 1 (Option Bool) :=
      { size := m, size_pos := hm_pos, tree := mkTree }
    refine ⟨T, ?_, ?_⟩
    · have hh : T.height ≤ 2 := RandNPOracleDTree.height_le_iff.mpr fun _ => by simp [T, mkTree]
      have hw : T.maxWidth ≤ 1 := RandNPOracleDTree.maxWidth_le_iff.mpr fun i => by
        simp only [T, mkTree, npOracleDTreeMaxWidth_node, npOracleDTreeMaxWidth_leaf]
        exact max_le
          (max_le (NPOracleLeaf.maxWidth_le_iff.mpr fun _ => hpayDNF_w i)
            (NPOracleLeaf.maxWidth_le_iff.mpr fun _ => hpayDNF_w i))
          (NPOracleLeaf.maxWidth_le_iff.mpr fun _ => hpayDNF_w i)
      exact Nat.add_le_add hh hw
    · intro α hα
      rw [mem_zpp3Fn_dom_iff hℓ] at hα
      have hev_i : ∀ i : Fin m,
          npOracleDTreeEval (mkTree i) α =
            let tg := z3Tag N hℓ α i
            let pw := (payDNF i).eval α
            if tg = 0 then (if pw then none else some false)
            else if tg = 1 then (if pw then none else some true)
            else (if pw then some false else none) := by
        intro i
        simp only [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, mkTree, DecisionTree.eval_node,
          z3Tag]
        by_cases h1 : α (z3Tag1Idx N hℓ i) = true
        · simp [h1, leafTag]
        · have h1f : α (z3Tag1Idx N hℓ i) = false := Bool.eq_false_iff.mpr h1
          by_cases h0 : α (z3Tag0Idx N hℓ i) = true
          · simp [h1f, h0, leafTag]
          · have h0f : α (z3Tag0Idx N hℓ i) = false := Bool.eq_false_iff.mpr h0
            simp [h1f, h0f, leafTag]
      have hpw_iff : ∀ i : Fin m, (payDNF i).eval α = true ↔ 1 ≤ z3PayWt N hℓ α i :=
        fun i => hpayDNF_eval i α
      have h3cR : (m : ℝ) ≤ 3 * (c : ℝ) := by exact_mod_cast h3c_ge
      rcases hα with h0 | h1 | h2
      · have hval : (zpp3Fn N).val α = false := zpp3Fn_val_of_type0 hℓ h0
        constructor
        · intro i out hout
          rw [hev_i i] at hout; rw [hval]
          have htgi : z3Tag N hℓ α i = 0 ∨ z3Tag N hℓ α i = 1 ∨ z3Tag N hℓ α i = 2 := by
            generalize z3Tag N hℓ α i = tg; fin_cases tg <;> simp
          rcases htgi with htg | htg | htg <;>
            simp only [htg, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hout
          · cases hp : (payDNF i).eval α
            · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hout
              exact hout.symm
            · simp only [hp, ↓reduceIte] at hout; cases hout
          · exfalso
            have hw1 : 1 ≤ z3PayWt N hℓ α i := by have := h0.2.2.2.2.1 i htg; omega
            have hp : (payDNF i).eval α = true := (hpw_iff i).mpr hw1
            simp [hp] at hout
          · exfalso
            have hw0 : z3PayWt N hℓ α i = 0 := h0.2.2.2.2.2 i htg
            have hp : (payDNF i).eval α = false := by
              rw [Bool.eq_false_iff]; intro h; have := (hpw_iff i).mp h; omega
            simp [hp] at hout
        · have hsub : (Finset.univ.filter fun i : Fin m =>
              z3Tag N hℓ α i = 0 ∧ z3PayWt N hℓ α i = 0) ⊆
              Finset.univ.filter fun i : Fin m =>
                (npOracleDTreeEval (mkTree i) α).isSome = true := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [hev_i i, hi.1]
            have hp : (payDNF i).eval α = false := by
              rw [Bool.eq_false_iff]; intro h; have := (hpw_iff i).mp h; omega
            simp [hp]
          have hge : c ≤ (Finset.univ.filter fun i : Fin m =>
              (npOracleDTreeEval (mkTree i) α).isSome = true).card := by
            change z3C (Nat.log 2 N) ≤ _; rw [← h0.2.2.1]; exact Finset.card_le_card hsub
          have hgeR : (c : ℝ) ≤ ((Finset.univ.filter fun i : Fin m =>
              (npOracleDTreeEval (mkTree i) α).isSome = true).card : ℝ) := by exact_mod_cast hge
          change (1 / 3 : ℝ) * (m : ℝ) ≤ _; linarith
      · have hval : (zpp3Fn N).val α = true := zpp3Fn_val_of_type1 hℓ h1
        constructor
        · intro i out hout
          rw [hev_i i] at hout; rw [hval]
          have htgi : z3Tag N hℓ α i = 0 ∨ z3Tag N hℓ α i = 1 ∨ z3Tag N hℓ α i = 2 := by
            generalize z3Tag N hℓ α i = tg; fin_cases tg <;> simp
          rcases htgi with htg | htg | htg <;>
            simp only [htg, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hout
          · exfalso
            have hw1 : 1 ≤ z3PayWt N hℓ α i := by have := h1.2.2.2.2.1 i htg; omega
            have hp : (payDNF i).eval α = true := (hpw_iff i).mpr hw1
            simp [hp] at hout
          · cases hp : (payDNF i).eval α
            · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hout
              exact hout.symm
            · simp only [hp, ↓reduceIte] at hout; cases hout
          · exfalso
            have hw0 : z3PayWt N hℓ α i = 0 := h1.2.2.2.2.2 i htg
            have hp : (payDNF i).eval α = false := by
              rw [Bool.eq_false_iff]; intro h; have := (hpw_iff i).mp h; omega
            simp [hp] at hout
        · have hsub : (Finset.univ.filter fun i : Fin m =>
              z3Tag N hℓ α i = 1 ∧ z3PayWt N hℓ α i = 0) ⊆
              Finset.univ.filter fun i : Fin m =>
                (npOracleDTreeEval (mkTree i) α).isSome = true := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [hev_i i, hi.1]
            have hp : (payDNF i).eval α = false := by
              rw [Bool.eq_false_iff]; intro h; have := (hpw_iff i).mp h; omega
            simp [hp]
          have hge : c ≤ (Finset.univ.filter fun i : Fin m =>
              (npOracleDTreeEval (mkTree i) α).isSome = true).card := by
            change z3C (Nat.log 2 N) ≤ _; rw [← h1.2.2.2.1]; exact Finset.card_le_card hsub
          have hgeR : (c : ℝ) ≤ ((Finset.univ.filter fun i : Fin m =>
              (npOracleDTreeEval (mkTree i) α).isSome = true).card : ℝ) := by exact_mod_cast hge
          change (1 / 3 : ℝ) * (m : ℝ) ≤ _; linarith
      · have hval : (zpp3Fn N).val α = false := zpp3Fn_val_of_type2 hℓ h2
        constructor
        · intro i out hout
          rw [hev_i i] at hout; rw [hval]
          have htgi : z3Tag N hℓ α i = 0 ∨ z3Tag N hℓ α i = 1 ∨ z3Tag N hℓ α i = 2 := by
            generalize z3Tag N hℓ α i = tg; fin_cases tg <;> simp
          rcases htgi with htg | htg | htg <;>
            simp only [htg, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hout
          · exfalso
            have hw1 : 1 ≤ z3PayWt N hℓ α i := by have := h2.2.2.2.2.1 i htg; omega
            have hp : (payDNF i).eval α = true := (hpw_iff i).mpr hw1
            simp [hp] at hout
          · exfalso
            have hw1 : 1 ≤ z3PayWt N hℓ α i := by have := h2.2.2.2.2.2 i htg; omega
            have hp : (payDNF i).eval α = true := (hpw_iff i).mpr hw1
            simp [hp] at hout
          · cases hp : (payDNF i).eval α
            · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hout; cases hout
            · simp only [hp, ↓reduceIte, Option.some.injEq] at hout; exact hout.symm
        · have hsub : (Finset.univ.filter fun i : Fin m =>
              z3Tag N hℓ α i = 2 ∧ z3PayWt N hℓ α i = 1) ⊆
              Finset.univ.filter fun i : Fin m =>
                (npOracleDTreeEval (mkTree i) α).isSome = true := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [hev_i i, hi.1]
            have hp : (payDNF i).eval α = true := (hpw_iff i).mpr (by omega)
            simp [hp]
          have hge : c ≤ (Finset.univ.filter fun i : Fin m =>
              (npOracleDTreeEval (mkTree i) α).isSome = true).card := by
            change z3C (Nat.log 2 N) ≤ _; rw [← h2.2.2.2.1]; exact Finset.card_le_card hsub
          have hgeR : (c : ℝ) ≤ ((Finset.univ.filter fun i : Fin m =>
              (npOracleDTreeEval (mkTree i) α).isSome = true).card : ℝ) := by exact_mod_cast hge
          change (1 / 3 : ℝ) * (m : ℝ) ≤ _; linarith
  · let leaf0 : NPOracleLeaf (Fin N) 1 (Option Bool) := ⟨fun _ => [], fun _ => some false⟩
    let T : RandNPOracleDTree (Fin N) 1 (Option Bool) :=
      { size := 1, size_pos := Nat.one_pos, tree := fun _ => .leaf leaf0 }
    refine ⟨T, ?_, ?_⟩
    · have hh : T.height ≤ 0 := RandNPOracleDTree.height_le_iff.mpr fun _ => by simp [T]
      have hw : T.maxWidth ≤ 0 := RandNPOracleDTree.maxWidth_le_iff.mpr fun _ => by
        simp only [T, npOracleDTreeMaxWidth_leaf]
        exact NPOracleLeaf.maxWidth_le_iff.mpr fun _ =>
          dnfWidth_le_iff.mpr fun _ ht => by cases ht
      exact (Nat.add_le_add hh hw).trans (by decide)
    · intro α hα
      simp only [zpp3Fn, hℓ, ↓reduceDIte, Set.mem_singleton_iff] at hα ⊢
      refine ⟨fun _ b hb => ?_, ?_⟩
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq, leaf0,
          Option.some.injEq] at hb
        exact hb.symm
      · simp [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq, leaf0]; norm_num

/-! ### Deterministic Leaf Witness Lemma for `zpp3Fn` -/

/-- Block index touched by coordinate `idx : Fin N` in `zpp3Fn N`, if any. -/
@[expose] def z3BlockOf (N : ℕ) (_hℓ : 12 ≤ Nat.log 2 N) (idx : Fin N) :
    Option (Fin (z3M (Nat.log 2 N))) :=
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  if h0 : (idx.val % 4 = 0 ∨ idx.val % 4 = 1) ∧ idx.val / 4 < m then
    some ⟨idx.val / 4, h0.2⟩
  else if idx.val % 4 = 2 ∧ idx.val < 2 ^ ℓ then
    some ⟨(idx.val / 4) % m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  else none

theorem z3BlockOf_tag0 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N))) :
    z3BlockOf N hℓ (z3Tag0Idx N hℓ i) = some i := by
  have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
  dsimp only [z3BlockOf, z3Tag0Idx]
  simp only [Nat.mul_mod_right, true_or, Nat.mul_div_cancel_left _ (by decide : 0 < 4), hilt,
    and_self, ↓reduceDIte, Fin.eta]

theorem z3BlockOf_tag1 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N))) :
    z3BlockOf N hℓ (z3Tag1Idx N hℓ i) = some i := by
  have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
  have hm1 : (1 + 4 * i.val) % 4 = 1 := by omega
  have hd4 : (1 + 4 * i.val) / 4 = i.val := by omega
  dsimp only [z3BlockOf, z3Tag1Idx]
  simp only [hm1, or_true, hd4, hilt, and_self, ↓reduceDIte, Fin.eta]

/-- `z3BlockOf` maps a valid payload coordinate `z3PayIdx i j` to `some i`. -/
theorem z3BlockOf_pay {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) (i : Fin (z3M (Nat.log 2 N)))
    (j : Fin (z3S (Nat.log 2 N))) :
    z3BlockOf N hℓ (z3PayIdx N hℓ i j) = some i := by
  have ⟨_, hprod, _, _, _, _, _, _⟩ := z3_param_facts hℓ
  have hm2 : (2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val)) % 4 = 2 := by omega
  have hd4 : (2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val)) / 4 =
      i.val + z3M (Nat.log 2 N) * j.val := by omega
  have hlt : 2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val) < 2 ^ Nat.log 2 N := by
    have hi := i.isLt; have hj := j.isLt
    have h1 : i.val + z3M (Nat.log 2 N) * j.val < z3M (Nat.log 2 N) * z3S (Nat.log 2 N) := by
      have : z3M (Nat.log 2 N) * (j.val + 1) ≤ z3M (Nat.log 2 N) * z3S (Nat.log 2 N) :=
        Nat.mul_le_mul_left _ hj
      nlinarith
    nlinarith
  have hmod : (i.val + z3M (Nat.log 2 N) * j.val) % z3M (Nat.log 2 N) = i.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  dsimp only [z3BlockOf, z3PayIdx]
  simp only [hm2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, or_self, false_and,
    ↓reduceDIte, hlt, and_self, ↓reduceIte, hd4, hmod, Fin.eta]

/-- `z3BlockOf` on any coordinate with `coord.val % 4 = 0` and `coord.val / 4 < z3M ℓ`. -/
theorem z3BlockOf_of_mod0 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) {coord : Fin N}
    (hmod : coord.val % 4 = 0) (hlt : coord.val / 4 < z3M (Nat.log 2 N)) :
    z3BlockOf N hℓ coord = some ⟨coord.val / 4, hlt⟩ := by
  dsimp only [z3BlockOf]; simp [hmod, hlt]

/-- `z3BlockOf` on any coordinate with `coord.val % 4 = 1` and `coord.val / 4 < z3M ℓ`. -/
theorem z3BlockOf_of_mod1 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) {coord : Fin N}
    (hmod : coord.val % 4 = 1) (hlt : coord.val / 4 < z3M (Nat.log 2 N)) :
    z3BlockOf N hℓ coord = some ⟨coord.val / 4, hlt⟩ := by
  dsimp only [z3BlockOf]; simp [hmod, hlt]

/-- `z3BlockOf` on any coordinate with `coord.val % 4 = 2` and `coord.val < 2 ^ ℓ`. -/
theorem z3BlockOf_of_mod2 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) {coord : Fin N}
    (hmod : coord.val % 4 = 2) (hlt : coord.val < 2 ^ Nat.log 2 N) :
    z3BlockOf N hℓ coord = some ⟨(coord.val / 4) % z3M (Nat.log 2 N),
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  dsimp only [z3BlockOf]; simp [hmod, hlt]

/-- Modify a Type-1 input `x` into a Type-0 input `y` agreeing with `x` on every coordinate in
`V` (`V.card < z3R ℓ`) and on `z3Tag1Idx i` whenever `z3Tag0Idx i ∈ V`. -/
private theorem z3_modify_1_to_0 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    {x : Fin N → Bool} (hx : z3IsType1 N hℓ x)
    (V : Finset (Fin N)) (hV : V.card < z3R (Nat.log 2 N)) :
    ∃ y : Fin N → Bool, z3IsType0 N hℓ y ∧
      (∀ idx ∈ V, y idx = x idx) ∧
      (∀ i : Fin (z3M (Nat.log 2 N)), z3Tag0Idx N hℓ i ∈ V →
        y (z3Tag1Idx N hℓ i) = x (z3Tag1Idx N hℓ i)) := by
  classical
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  let s := z3S ℓ
  let c := z3C ℓ
  let r := z3R ℓ
  have ⟨_, hprod, hr2, _, hrs, h3c_ge, h3c_le, h10r⟩ :
      2 + z3B ℓ + z3A ℓ = ℓ ∧ 4 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
      16 * r * r ≤ m ∧ r ≤ s ∧ m ≤ 3 * c ∧ 3 * c ≤ m + 2 ∧ 10 * r < c := z3_param_facts hℓ
  have hm_pos : 0 < m := Nat.two_pow_pos _
  have hs_pos : 0 < s := Nat.two_pow_pos _
  let S : Finset (Fin m) := V.biUnion fun idx => (z3BlockOf N hℓ idx).toFinset
  have hS_card : S.card ≤ V.card := by
    calc S.card ≤ ∑ idx ∈ V, ((z3BlockOf N hℓ idx).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _idx ∈ V, 1 := Finset.sum_le_sum fun idx _ => by
            cases z3BlockOf N hℓ idx <;> simp
      _ = V.card := by simp
  have hS_lt : S.card < r := lt_of_le_of_lt hS_card hV
  let S0 : Finset (Fin m) := S.filter fun i => z3Tag N hℓ x i = 0
  let S1 : Finset (Fin m) := S.filter fun i => z3Tag N hℓ x i = 1
  let S2 : Finset (Fin m) := S.filter fun i => z3Tag N hℓ x i = 2
  have hS_split : S0.card + S1.card + S2.card = S.card := by
    have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [S0, S1, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at h2; cases h2.2)
    have hunion : S0 ∪ S1 ∪ S2 = S := by
      ext i; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      · intro hi; generalize z3Tag N hℓ x i = tg; fin_cases tg <;> simp [hi]
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hunion]
  have hFree_card : (Finset.univ \ S).card = m - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  obtain ⟨F00, hF00_sub, hF00_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ S)
    (n := c) (by omega)
  have hRem1 : ((Finset.univ \ S) \ F00).card = m - S.card - c := by
    rw [Finset.card_sdiff_of_subset hF00_sub, hFree_card, hF00_card]
  obtain ⟨F01, hF01_sub, hF01_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ \ S) \ F00)
    (n := r - S0.card) (by omega)
  have hRem2 : (((Finset.univ \ S) \ F00) \ F01).card = m - S.card - c - (r - S0.card) := by
    rw [Finset.card_sdiff_of_subset hF01_sub, hRem1, hF01_card]
  obtain ⟨F11, hF11_sub, hF11_card⟩ := Finset.exists_subset_card_eq
    (s := ((Finset.univ \ S) \ F00) \ F01) (n := m - 2 * c - S1.card) (by omega)
  -- Pick untouched payload coordinate per block `i`.
  have hex_j : ∀ i : Fin m, ∃ j : Fin s, z3PayIdx N hℓ i j ∉ V := by
    intro i; by_contra hall; push Not at hall
    have hsub : (Finset.univ.image fun j : Fin s => z3PayIdx N hℓ i j) ⊆ V := by
      intro idx hidx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hidx; exact hall j
    have hinj : Function.Injective (fun j : Fin s => z3PayIdx N hℓ i j) := fun j₁ j₂ h =>
      congrArg Prod.snd (z3PayIdx_injective hℓ (a₁ := (i, j₁)) (a₂ := (i, j₂)) h)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
    have hVr : V.card < r := hV
    omega
  choose pick hpick using hex_j
  let y : Fin N → Bool := fun idx =>
    if h0 : idx.val % 4 = 0 ∧ idx.val / 4 < m then
      let i : Fin m := ⟨idx.val / 4, h0.2⟩
      if i ∈ S then x idx else decide (i ∈ F11)
    else if h1 : idx.val % 4 = 1 ∧ idx.val / 4 < m then
      let i : Fin m := ⟨idx.val / 4, h1.2⟩
      if i ∈ S then x idx else decide (i ∉ F00 ∧ i ∉ F01 ∧ i ∉ F11)
    else if h2 : idx.val % 4 = 2 ∧ idx.val < 2 ^ ℓ then
      let i : Fin m := ⟨(idx.val / 4) % m, Nat.mod_lt _ hm_pos⟩
      let j : Fin s := ⟨(idx.val / 4) / m, by
        have hlt : idx.val / 4 < m * s := by
          have := h2.2; have h4ms : 4 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
          omega
        exact Nat.div_lt_of_lt_mul hlt⟩
      if i ∈ S then
        if z3Tag N hℓ x i = 1 ∧ z3PayWt N hℓ x i = 0 then decide (j = pick i) else x idx
      else if i ∈ F01 ∨ i ∈ F11 then decide (j.val = 0)
      else false
    else x idx
  have hF00_notS : Disjoint F00 S :=
    Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hF00_sub hi)).2
  have hF01_notS : Disjoint F01 S :=
    Finset.disjoint_left.mpr fun i hi =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hF01_sub hi)).1).2
  have hF01_not00 : Disjoint F01 F00 :=
    Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hF01_sub hi)).2
  have hF11_notS : Disjoint F11 S :=
    Finset.disjoint_left.mpr fun i hi =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hF11_sub hi)).1).1).2
  have hF11_not00 : Disjoint F11 F00 :=
    Finset.disjoint_left.mpr fun i hi =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hF11_sub hi)).1).2
  have hF11_not01 : Disjoint F11 F01 :=
    Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hF11_sub hi)).2
  have hy_t0 : ∀ i : Fin m, y (z3Tag0Idx N hℓ i) = if i ∈ S then x (z3Tag0Idx N hℓ i)
      else decide (i ∈ F11) := by
    intro i; simp only [y, z3Tag0Idx, Nat.mul_mod_right,
      Nat.mul_div_right _ (by decide : 0 < 4), i.isLt, and_self, ↓reduceDIte]
  have hy_t1 : ∀ i : Fin m, y (z3Tag1Idx N hℓ i) = if i ∈ S then x (z3Tag1Idx N hℓ i)
      else decide (i ∉ F00 ∧ i ∉ F01 ∧ i ∉ F11) := by
    intro i
    have hm1 : (1 + 4 * i.val) % 4 = 1 := by omega
    have hd4 : (1 + 4 * i.val) / 4 = i.val := by omega
    simp only [y, z3Tag1Idx, hm1, hd4, i.isLt, show (1 : ℕ) ≠ 0 by decide, false_and,
      and_self, ↓reduceDIte]
  have hy_tag : ∀ i : Fin m, z3Tag N hℓ y i =
      if i ∈ S then z3Tag N hℓ x i
      else if i ∈ F00 ∨ i ∈ F01 then 0
      else if i ∈ F11 then 1
      else 2 := by
    intro i
    simp only [z3Tag, hy_t0 i, hy_t1 i]
    by_cases hiS : i ∈ S
    · simp [hiS]
    · simp only [hiS, ↓reduceIte]
      by_cases h00 : i ∈ F00
      · have h11 : i ∉ F11 := Finset.disjoint_right.mp hF11_not00 h00
        simp [h00, h11]
      · by_cases h01 : i ∈ F01
        · have h11 : i ∉ F11 := Finset.disjoint_right.mp hF11_not01 h01
          simp [h00, h01, h11]
        · by_cases h11 : i ∈ F11
          · simp [h00, h01, h11]
          · simp [h00, h01, h11]
  have hy_pay : ∀ (i : Fin m) (j : Fin s), y (z3PayIdx N hℓ i j) =
      if i ∈ S then
        if z3Tag N hℓ x i = 1 ∧ z3PayWt N hℓ x i = 0 then decide (j = pick i)
        else x (z3PayIdx N hℓ i j)
      else if i ∈ F01 ∨ i ∈ F11 then decide (j.val = 0)
      else false := by
    intro i j
    dsimp only [y, z3PayIdx, m, s, ℓ]
    have hm2 : (2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val)) % 4 = 2 := by omega
    have hlt : 2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val) < 2 ^ Nat.log 2 N := by
      have hi := i.isLt; have hj := j.isLt
      have : z3M (Nat.log 2 N) * (j.val + 1) ≤ z3M (Nat.log 2 N) * z3S (Nat.log 2 N) :=
        Nat.mul_le_mul_left _ hj
      dsimp only [m, s, ℓ] at hprod hi hj ⊢; nlinarith
    have hd4 : (2 + 4 * (i.val + z3M (Nat.log 2 N) * j.val)) / 4 =
        i.val + z3M (Nat.log 2 N) * j.val := by omega
    have hmodm : (i.val + z3M (Nat.log 2 N) * j.val) % z3M (Nat.log 2 N) = i.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hdivm : (i.val + z3M (Nat.log 2 N) * j.val) / z3M (Nat.log 2 N) = j.val := by
      rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
    simp only [hm2, hlt, hd4, hmodm, hdivm, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      false_and, and_self, ↓reduceDIte]
    rfl
  have hy_wt : ∀ i : Fin m, z3PayWt N hℓ y i =
      if i ∈ S then
        if z3Tag N hℓ x i = 2 then 0 else 1
      else if i ∈ F01 ∨ i ∈ F11 then 1 else 0 := by
    intro i
    rw [z3PayWt]; simp only [hy_pay]
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      have htg_cases : z3Tag N hℓ x i = 0 ∨ z3Tag N hℓ x i = 1 ∨ z3Tag N hℓ x i = 2 := by
        generalize z3Tag N hℓ x i = tg; fin_cases tg <;> simp
      rcases htg_cases with htg | htg | htg
      · simp only [htg, zero_ne_one, false_and, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide]
        exact hx.2.2.2.2.1 i htg
      · by_cases hw0 : z3PayWt N hℓ x i = 0
        · simp only [htg, hw0, and_self, ↓reduceIte, show (1 : Fin 3) ≠ 2 by decide,
            decide_eq_true_eq]
          have : (Finset.univ.filter fun j : Fin s => j = pick i) = {pick i} := by ext j; simp
          rw [this, Finset.card_singleton]
        · simp only [htg, hw0, and_false, ↓reduceIte, show (1 : Fin 3) ≠ 2 by decide]
          have := hx.1.1 i; change z3PayWt N hℓ x i = 1; omega
      · simp only [htg, show (2 : Fin 3) ≠ 1 by decide, false_and, ↓reduceIte]
        exact hx.2.2.2.2.2 i htg
    · simp only [hiS, ↓reduceIte]
      by_cases h1 : i ∈ F01 ∨ i ∈ F11
      · simp only [h1, ↓reduceIte, decide_eq_true_eq]
        have : (Finset.univ.filter fun j : Fin s => j.val = 0) = {⟨0, hs_pos⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        rw [this, Finset.card_singleton]
      · simp [h1]
  refine ⟨y, ?_, ?_, ?_⟩
  · refine ⟨⟨fun i => by rw [hy_wt]; split_ifs <;> omega, fun i ⟨h0, h1⟩ => ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy_t0 i] at h0; rw [hy_t1 i] at h1
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte] at h0 h1; exact hx.1.2 i ⟨h0, h1⟩
      · simp only [hiS, ↓reduceIte, decide_eq_true_eq] at h0 h1; exact h1.2.2 h0
    · have hset : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ y i = 0) = S0 ∪ F00 ∪ F01 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_tag i,
          Finset.mem_union, S0]
        by_cases hiS : i ∈ S
        · have h00 : i ∉ F00 := Finset.disjoint_right.mp hF00_notS hiS
          have h01 : i ∉ F01 := Finset.disjoint_right.mp hF01_notS hiS
          simp [hiS, h00, h01]
        · simp only [hiS, ↓reduceIte, false_and, false_or]
          by_cases h00 : i ∈ F00
          · simp [h00]
          · by_cases h01 : i ∈ F01
            · simp [h00, h01]
            · by_cases h11 : i ∈ F11 <;> simp [h00, h01, h11]
      rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        hF00_card, hF01_card]
      · change S0.card + c + (r - S0.card) = c + r; omega
      · exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
          Finset.disjoint_right.mp hF00_notS (Finset.mem_filter.mp hi1).1 hi2
      · rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_left.mpr fun i hi1 hi2 =>
          Finset.disjoint_right.mp hF01_notS (Finset.mem_filter.mp hi1).1 hi2,
          hF01_not00.symm⟩
    · have hset : (Finset.univ.filter fun i : Fin m =>
          z3Tag N hℓ y i = 0 ∧ z3PayWt N hℓ y i = 0) = F00 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_tag i, hy_wt i]
        by_cases hi00 : i ∈ F00
        · have hiS : i ∉ S := Finset.disjoint_left.mp hF00_notS hi00
          have hi01 : i ∉ F01 := Finset.disjoint_right.mp hF01_not00 hi00
          have hi11 : i ∉ F11 := Finset.disjoint_right.mp hF11_not00 hi00
          simp [hi00, hiS, hi01, hi11]
        · simp only [hi00, iff_false]
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte]; rintro ⟨htg, hwt⟩
            simp [htg] at hwt
          · simp only [hiS, ↓reduceIte, false_or]
            by_cases h01 : i ∈ F01
            · simp [h01]
            · by_cases h11 : i ∈ F11 <;> simp [h01, h11]
      rw [hset, hF00_card]
    · have hset : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ y i = 1) = S1 ∪ F11 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_tag i,
          Finset.mem_union, S1]
        by_cases hiS : i ∈ S
        · have h11 : i ∉ F11 := Finset.disjoint_right.mp hF11_notS hiS
          simp [hiS, h11]
        · simp only [hiS, ↓reduceIte, false_and, false_or]
          by_cases h00 : i ∈ F00
          · have h11 : i ∉ F11 := Finset.disjoint_right.mp hF11_not00 h00
            simp [h00, h11]
          · by_cases h01 : i ∈ F01
            · have h11 : i ∉ F11 := Finset.disjoint_right.mp hF11_not01 h01
              simp [h00, h01, h11]
            · by_cases h11 : i ∈ F11 <;> simp [h00, h01, h11]
      rw [hset, Finset.card_union_of_disjoint, hF11_card]
      · change S1.card + (m - 2 * c - S1.card) = m - 2 * c; omega
      · exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
          Finset.disjoint_right.mp hF11_notS (Finset.mem_filter.mp hi1).1 hi2
    · intro i hti
      rw [hy_tag i] at hti; rw [hy_wt i]
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte] at hti ⊢; simp [hti]
      · simp only [hiS, ↓reduceIte] at hti ⊢
        by_cases h0 : i ∈ F00 ∨ i ∈ F01
        · simp [h0] at hti
        · simp only [h0, ↓reduceIte] at hti
          by_cases h11 : i ∈ F11
          · simp [h11]
          · simp [h11] at hti
    · intro i hti
      rw [hy_tag i] at hti; rw [hy_wt i]
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte] at hti ⊢; simp [hti]
      · simp only [hiS, ↓reduceIte] at hti ⊢
        by_cases h0 : i ∈ F00 ∨ i ∈ F01
        · simp [h0] at hti
        · simp only [h0, ↓reduceIte] at hti
          by_cases h11 : i ∈ F11
          · simp [h11] at hti
          · push Not at h0; simp [h0.2, h11]
  · intro idx hidx
    by_cases h0 : idx.val % 4 = 0 ∧ idx.val / 4 < m
    · dsimp only [y]; simp only [h0]
      have hiS : (⟨idx.val / 4, h0.2⟩ : Fin m) ∈ S := by
        simp only [S, Finset.mem_biUnion]
        exact ⟨idx, hidx, by simp [z3BlockOf, h0, m, ℓ]⟩
      simp [hiS]
    · by_cases h1 : idx.val % 4 = 1 ∧ idx.val / 4 < m
      · dsimp only [y]
        rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
        have hiS : (⟨idx.val / 4, h1.2⟩ : Fin m) ∈ S := by
          simp only [S, Finset.mem_biUnion]
          exact ⟨idx, hidx, by simp [z3BlockOf, h1, m, ℓ]⟩
        simp [hiS]
      · by_cases h2 : idx.val % 4 = 2 ∧ idx.val < 2 ^ ℓ
        · let i : Fin m := ⟨(idx.val / 4) % m, Nat.mod_lt _ hm_pos⟩
          let j : Fin s := ⟨(idx.val / 4) / m, by
            have hlt : idx.val / 4 < m * s := by
              have := h2.2; have h4ms : 4 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
              omega
            exact Nat.div_lt_of_lt_mul hlt⟩
          have hidx_eq : idx = z3PayIdx N hℓ i j := by
            apply Fin.ext; dsimp only [z3PayIdx, i, j, m, ℓ]
            have := Nat.mod_add_div (idx.val / 4) (z3M (Nat.log 2 N)); omega
          have hiS : i ∈ S := by
            simp only [S, Finset.mem_biUnion]
            exact ⟨idx, hidx, by
              dsimp only [z3BlockOf, i, m, ℓ] at h2 ⊢
              simp [h2.1, h2.2]⟩
          rw [hidx_eq, hy_pay i j]
          simp only [hiS, ↓reduceIte]
          by_cases hcond : z3Tag N hℓ x i = 1 ∧ z3PayWt N hℓ x i = 0
          · simp only [hcond, and_self, ↓reduceIte]
            have hne : j ≠ pick i := fun heq => hpick i (heq ▸ hidx_eq ▸ hidx)
            have hxf : x (z3PayIdx N hℓ i j) = false := by
              by_contra htrue
              have ht : x (z3PayIdx N hℓ i j) = true := Bool.eq_true_of_not_eq_false htrue
              have hpos : 0 < z3PayWt N hℓ x i :=
                Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
              omega
            rw [decide_eq_false hne, hxf]
          · simp [hcond]
        · dsimp only [y]; simp [h0, h1, h2]
  · intro i hiV
    have hiS : i ∈ S := by
      simp only [S, Finset.mem_biUnion]
      refine ⟨z3Tag0Idx N hℓ i, hiV, ?_⟩
      dsimp only [z3BlockOf, z3Tag0Idx, m, ℓ]
      simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 4), i.isLt]
    rw [hy_t1 i, ite_eq_left_iff.mpr fun h => absurd hiS h]

/-- Modify a Type-0 input `x` into a Type-1 input `y` agreeing with `x` on every coordinate in
`V` (`V.card < z3R ℓ`), by symmetry swapping tag `0 ↔ 1` via flipping `z3Tag0Idx`. -/
private theorem z3_modify_0_to_1 {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    {x : Fin N → Bool} (hx : z3IsType0 N hℓ x)
    (V : Finset (Fin N)) (hV : V.card < z3R (Nat.log 2 N)) :
    ∃ y : Fin N → Bool, z3IsType1 N hℓ y ∧ ∀ idx ∈ V, y idx = x idx := by
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  let swap01 (α : Fin N → Bool) : Fin N → Bool := fun idx =>
    if h0 : idx.val % 4 = 0 ∧ idx.val / 4 < m then
      let i : Fin m := ⟨idx.val / 4, h0.2⟩
      if α (z3Tag1Idx N hℓ i) then α idx else !(α idx)
    else α idx
  have hswap_t1 : ∀ α (i : Fin m), swap01 α (z3Tag1Idx N hℓ i) = α (z3Tag1Idx N hℓ i) := by
    intro α i; dsimp only [swap01, z3Tag1Idx]; simp
  have hswap_t0 : ∀ α (i : Fin m), swap01 α (z3Tag0Idx N hℓ i) =
      if α (z3Tag1Idx N hℓ i) then α (z3Tag0Idx N hℓ i) else !(α (z3Tag0Idx N hℓ i)) := by
    intro α i; simp only [swap01, z3Tag0Idx, Nat.mul_mod_right,
      Nat.mul_div_right _ (by decide : 0 < 4), i.isLt, and_self, ↓reduceDIte]
  have hswap_pay : ∀ α (i : Fin m) (j : Fin (z3S ℓ)),
      swap01 α (z3PayIdx N hℓ i j) = α (z3PayIdx N hℓ i j) := by
    intro α i j; dsimp only [swap01, z3PayIdx]; simp
  have hswap_wt : ∀ α (i : Fin m), z3PayWt N hℓ (swap01 α) i = z3PayWt N hℓ α i := by
    intro α i; simp only [z3PayWt, hswap_pay]
  have hswap_tag : ∀ α (i : Fin m), z3Tag N hℓ (swap01 α) i =
      if z3Tag N hℓ α i = 0 then 1 else if z3Tag N hℓ α i = 1 then 0 else 2 := by
    intro α i; simp only [z3Tag, hswap_t1, hswap_t0]
    by_cases h1 : α (z3Tag1Idx N hℓ i) = true
    · simp [h1]
    · have h1f : α (z3Tag1Idx N hℓ i) = false := Bool.eq_false_iff.mpr h1
      by_cases h0 : α (z3Tag0Idx N hℓ i) = true
      · simp [h1f, h0]
      · have h0f : α (z3Tag0Idx N hℓ i) = false := Bool.eq_false_iff.mpr h0
        simp [h1f, h0f]
  have hswap_wf : ∀ α, z3WellFormed N hℓ α → z3WellFormed N hℓ (swap01 α) := by
    intro α ⟨hw, hf⟩
    refine ⟨fun i => by rw [hswap_wt]; exact hw i, fun i ⟨h0, h1⟩ => ?_⟩
    rw [hswap_t1] at h1; rw [hswap_t0, h1] at h0; simp only [↓reduceIte] at h0
    exact hf i ⟨h0, h1⟩
  have hx1 : z3IsType1 N hℓ (swap01 x) := by
    refine ⟨hswap_wf x hx.1, ?_, ?_, ?_, ?_, ?_⟩
    · have : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (swap01 x) i = 0) =
          Finset.univ.filter fun i : Fin m => z3Tag N hℓ x i = 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswap_tag]
        generalize z3Tag N hℓ x i = tg; fin_cases tg <;> decide
      rw [this]; exact hx.2.2.2.1
    · have : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (swap01 x) i = 1) =
          Finset.univ.filter fun i : Fin m => z3Tag N hℓ x i = 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswap_tag]
        generalize z3Tag N hℓ x i = tg; fin_cases tg <;> decide
      rw [this]; exact hx.2.1
    · have : (Finset.univ.filter fun i : Fin m =>
          z3Tag N hℓ (swap01 x) i = 1 ∧ z3PayWt N hℓ (swap01 x) i = 0) =
          Finset.univ.filter fun i : Fin m => z3Tag N hℓ x i = 0 ∧ z3PayWt N hℓ x i = 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswap_tag, hswap_wt]
        generalize z3Tag N hℓ x i = tg; fin_cases tg <;> simp
      rw [this]; exact hx.2.2.1
    · intro i hi; rw [hswap_tag] at hi; rw [hswap_wt]
      have htg : z3Tag N hℓ x i = 1 := by
        generalize h : z3Tag N hℓ x i = tg at hi ⊢; fin_cases tg <;> simp_all
      exact hx.2.2.2.2.1 i htg
    · intro i hi; rw [hswap_tag] at hi; rw [hswap_wt]
      have htg : z3Tag N hℓ x i = 2 := by
        generalize h : z3Tag N hℓ x i = tg at hi ⊢; fin_cases tg <;> simp_all
      exact hx.2.2.2.2.2 i htg
  obtain ⟨y₀, hy₀, hagree₀, ht1_agree⟩ := z3_modify_1_to_0 hℓ hx1 V hV
  refine ⟨swap01 y₀, ?_, ?_⟩
  · refine ⟨hswap_wf y₀ hy₀.1, ?_, ?_, ?_, ?_, ?_⟩
    · have : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (swap01 y₀) i = 0) =
          Finset.univ.filter fun i : Fin m => z3Tag N hℓ y₀ i = 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswap_tag]
        generalize z3Tag N hℓ y₀ i = tg; fin_cases tg <;> decide
      rw [this]; exact hy₀.2.2.2.1
    · have : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (swap01 y₀) i = 1) =
          Finset.univ.filter fun i : Fin m => z3Tag N hℓ y₀ i = 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswap_tag]
        generalize z3Tag N hℓ y₀ i = tg; fin_cases tg <;> decide
      rw [this]; exact hy₀.2.1
    · have : (Finset.univ.filter fun i : Fin m =>
          z3Tag N hℓ (swap01 y₀) i = 1 ∧ z3PayWt N hℓ (swap01 y₀) i = 0) =
          Finset.univ.filter fun i : Fin m => z3Tag N hℓ y₀ i = 0 ∧ z3PayWt N hℓ y₀ i = 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswap_tag, hswap_wt]
        generalize z3Tag N hℓ y₀ i = tg; fin_cases tg <;> simp
      rw [this]; exact hy₀.2.2.1
    · intro i hi; rw [hswap_tag] at hi; rw [hswap_wt]
      have htg : z3Tag N hℓ y₀ i = 1 := by
        generalize h : z3Tag N hℓ y₀ i = tg at hi ⊢; fin_cases tg <;> simp_all
      exact hy₀.2.2.2.2.1 i htg
    · intro i hi; rw [hswap_tag] at hi; rw [hswap_wt]
      have htg : z3Tag N hℓ y₀ i = 2 := by
        generalize h : z3Tag N hℓ y₀ i = tg at hi ⊢; fin_cases tg <;> simp_all
      exact hy₀.2.2.2.2.2 i htg
  · intro idx hidx
    dsimp only [swap01]
    by_cases h0 : idx.val % 4 = 0 ∧ idx.val / 4 < m
    · rw [dite_eq_left_of_eq_true (eq_true h0)]
      let i : Fin m := ⟨idx.val / 4, h0.2⟩
      have hidx_eq : idx = z3Tag0Idx N hℓ i := by
        apply Fin.ext; dsimp only [z3Tag0Idx, i]; omega
      have ht1 := ht1_agree i (hidx_eq ▸ hidx)
      rw [hswap_t1] at ht1
      have hidx_y : y₀ idx = swap01 x idx := hagree₀ idx hidx
      rw [hidx_y, ht1]
      dsimp only [swap01]; rw [dite_eq_left_of_eq_true (eq_true h0)]
      cases x (z3Tag1Idx N hℓ i) <;> simp
    · simp only [h0, ↓reduceDIte]
      have hidx_y := hagree₀ idx hidx
      dsimp only [swap01] at hidx_y
      simp only [h0, ↓reduceDIte] at hidx_y
      exact hidx_y

/-- **Deterministic Leaf Lemma for `zpp3Fn`**: on any zero-error tree `t` with
`t.depth + npOracleDTreeMaxWidth t < z3R ℓ`, for any triple `(x₀, x₁, x₂)` of Types 0, 1, 2
reaching the same leaf `u` such that `(u.dnfs 0).eval x₁ = true → (u.dnfs 0).eval x₂ = true`,
`t` succeeds on at most one of `{x₀, x₁, x₂}`. -/
theorem z3_same_leaf_score_le_one {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (t : NPOracleDTree (Fin N) 1 (Option Bool))
    (hzero : ∀ α ∈ (zpp3Fn N).dom, ∀ b : Bool,
      npOracleDTreeEval t α = some b → b = (zpp3Fn N).val α)
    (hsmall : t.depth + npOracleDTreeMaxWidth t < z3R (Nat.log 2 N))
    {x₀ x₁ x₂ : Fin N → Bool}
    (hx₀ : z3IsType0 N hℓ x₀) (hx₁ : z3IsType1 N hℓ x₁) (hx₂ : z3IsType2 N hℓ x₂)
    (hsame01 : t.eval x₀ = t.eval x₁) (hsame12 : t.eval x₁ = t.eval x₂)
    (h12 : ((t.eval x₁).dnfs 0).eval x₁ = true → ((t.eval x₁).dnfs 0).eval x₂ = true) :
    (if (npOracleDTreeEval t x₀).isSome then (1 : ℕ) else 0) +
      (if (npOracleDTreeEval t x₁).isSome then 1 else 0) +
      (if (npOracleDTreeEval t x₂).isSome then 1 else 0) ≤ 1 := by
  let u := t.eval x₁
  have hu0 : t.eval x₀ = u := hsame01
  have hu2 : t.eval x₂ = u := hsame12.symm
  have hfn_eq : ∀ (x : Fin N → Bool),
      (fun i : Fin 1 => (u.dnfs i).eval x) = fun _ => (u.dnfs 0).eval x := fun x => by
    funext i; fin_cases i; rfl
  have hev0 : npOracleDTreeEval t x₀ = u.out (fun _ => (u.dnfs 0).eval x₀) := by
    simp [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, hu0, hfn_eq]
  have hev1 : npOracleDTreeEval t x₁ = u.out (fun _ => (u.dnfs 0).eval x₁) := by
    simp [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, u, hfn_eq]
  have hev2 : npOracleDTreeEval t x₂ = u.out (fun _ => (u.dnfs 0).eval x₂) := by
    simp [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, hu2, hfn_eq]
  have h0_nt : u.out (fun _ => (u.dnfs 0).eval x₀) ≠ some true := by
    intro h
    have hbad := hzero x₀ ((mem_zpp3Fn_dom_iff hℓ _).mpr (Or.inl hx₀)) true (by rw [hev0]; exact h)
    rw [zpp3Fn_val_of_type0 hℓ hx₀] at hbad; cases hbad
  have h1_nf : u.out (fun _ => (u.dnfs 0).eval x₁) ≠ some false := by
    intro h
    have hbad := hzero x₁ ((mem_zpp3Fn_dom_iff hℓ _).mpr (Or.inr (Or.inl hx₁))) false
      (by rw [hev1]; exact h)
    rw [zpp3Fn_val_of_type1 hℓ hx₁] at hbad; cases hbad
  have h2_nt : u.out (fun _ => (u.dnfs 0).eval x₂) ≠ some true := by
    intro h
    have hbad := hzero x₂ ((mem_zpp3Fn_dom_iff hℓ _).mpr (Or.inr (Or.inr hx₂))) true
      (by rw [hev2]; exact h)
    rw [zpp3Fn_val_of_type2 hℓ hx₂] at hbad; cases hbad
  have h1_true_nt : (u.dnfs 0).eval x₁ = true → u.out (fun _ => true) ≠ some true := by
    intro hdnf hout
    rw [DNF.eval_eq_true_iff] at hdnf
    obtain ⟨term, hterm, hterm_ev⟩ := hdnf
    let V : Finset (Fin N) := treePath t x₁ ∪ termVars term
    have hV_card : V.card < z3R (Nat.log 2 N) := by
      have hw : term.length ≤ u.maxWidth :=
        (length_le_dnfWidth hterm).trans (u.dnfWidth_le_maxWidth 0)
      have huw : u.maxWidth ≤ npOracleDTreeMaxWidth t := eval_maxWidth_le t x₁
      calc V.card ≤ (treePath t x₁).card + (termVars term).card := Finset.card_union_le _ _
        _ ≤ t.depth + term.length := Nat.add_le_add (card_treePath_le t x₁) (card_termVars_le term)
        _ ≤ t.depth + npOracleDTreeMaxWidth t := Nat.add_le_add_left (hw.trans huw) _
        _ < z3R (Nat.log 2 N) := hsmall
    obtain ⟨y, hy, hagree, _⟩ := z3_modify_1_to_0 hℓ hx₁ V hV_card
    have hty : t.eval y = u := eval_eq_of_eq_on_treePath t
      (fun i hi => hagree i (Finset.mem_union_left _ hi))
    have hdnfy : (u.dnfs 0).eval y = true :=
      dnf_eval_eq_true_of_mem_term hterm hterm_ev
        (fun i hi => (hagree i (Finset.mem_union_right _ hi)).symm)
    have hevy : npOracleDTreeEval t y = some true := by
      simp only [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, hty, hfn_eq, hdnfy]; exact hout
    have hbad := hzero y ((mem_zpp3Fn_dom_iff hℓ _).mpr (Or.inl hy)) true hevy
    rw [zpp3Fn_val_of_type0 hℓ hy] at hbad; cases hbad
  have h0_true_nf : (u.dnfs 0).eval x₀ = true → u.out (fun _ => true) ≠ some false := by
    intro hdnf hout
    rw [DNF.eval_eq_true_iff] at hdnf
    obtain ⟨term, hterm, hterm_ev⟩ := hdnf
    let V : Finset (Fin N) := treePath t x₀ ∪ termVars term
    have hV_card : V.card < z3R (Nat.log 2 N) := by
      have hw : term.length ≤ u.maxWidth :=
        (length_le_dnfWidth hterm).trans (u.dnfWidth_le_maxWidth 0)
      have huw : u.maxWidth ≤ npOracleDTreeMaxWidth t := hu0 ▸ eval_maxWidth_le t x₀
      calc V.card ≤ (treePath t x₀).card + (termVars term).card := Finset.card_union_le _ _
        _ ≤ t.depth + term.length := Nat.add_le_add (card_treePath_le t x₀) (card_termVars_le term)
        _ ≤ t.depth + npOracleDTreeMaxWidth t := Nat.add_le_add_left (hw.trans huw) _
        _ < z3R (Nat.log 2 N) := hsmall
    obtain ⟨y, hy, hagree⟩ := z3_modify_0_to_1 hℓ hx₀ V hV_card
    have hty : t.eval y = u := by
      rw [eval_eq_of_eq_on_treePath t (fun i hi => hagree i (Finset.mem_union_left _ hi)), hu0]
    have hdnfy : (u.dnfs 0).eval y = true :=
      dnf_eval_eq_true_of_mem_term hterm hterm_ev
        (fun i hi => (hagree i (Finset.mem_union_right _ hi)).symm)
    have hevy : npOracleDTreeEval t y = some false := by
      simp only [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, hty, hfn_eq, hdnfy]; exact hout
    have hbad := hzero y ((mem_zpp3Fn_dom_iff hℓ _).mpr (Or.inr (Or.inl hy))) false hevy
    rw [zpp3Fn_val_of_type1 hℓ hy] at hbad; cases hbad
  rw [hev0, hev1, hev2]
  cases hd0 : (u.dnfs 0).eval x₀ <;> cases hd1 : (u.dnfs 0).eval x₁ <;>
    cases hd2 : (u.dnfs 0).eval x₂
  all_goals
    try (exfalso; have h := h12 hd1; rw [hd2] at h; exact Bool.noConfusion h)
  · rcases ho : u.out (fun _ => false) with _ | (_ | _)
    · simp
    · rw [hd1] at h1_nf; exact absurd ho h1_nf
    · rw [hd0] at h0_nt; exact absurd ho h0_nt
  · rcases ho : u.out (fun _ => false) with _ | (_ | _)
    · cases u.out (fun _ => true) <;> simp
    · rw [hd1] at h1_nf; exact absurd ho h1_nf
    · rw [hd0] at h0_nt; exact absurd ho h0_nt
  · have hnt := h1_true_nt hd1
    rcases ho : u.out (fun _ => true) with _ | (_ | _)
    · cases u.out (fun _ => false) <;> simp
    · rw [hd1] at h1_nf; exact absurd ho h1_nf
    · exact absurd ho hnt
  · have hnf := h0_true_nf hd0
    rcases ho1 : u.out (fun _ => true) with _ | (_ | _)
    · rcases ho0 : u.out (fun _ => false) with _ | (_ | _)
      · simp
      · rw [hd1] at h1_nf; exact absurd ho0 h1_nf
      · rw [hd2] at h2_nt; exact absurd ho0 h2_nt
    · exact absurd ho1 hnf
    · rw [hd0] at h0_nt; exact absurd ho1 h0_nt
  · have hnf := h0_true_nf hd0
    rcases ho1 : u.out (fun _ => true) with _ | (_ | _)
    · cases u.out (fun _ => false) <;> simp
    · exact absurd ho1 hnf
    · rw [hd0] at h0_nt; exact absurd ho1 h0_nt
  · have hnt := h1_true_nt hd1
    rcases ho : u.out (fun _ => true) with _ | (_ | _)
    · simp
    · rw [hd1] at h1_nf; exact absurd ho h1_nf
    · exact absurd ho hnt

end

end Papers.lipics_icalp_2019_96
