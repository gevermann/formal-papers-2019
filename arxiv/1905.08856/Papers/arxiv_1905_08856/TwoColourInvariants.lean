module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Laure Ehresmann, Manuel Lafond, Lata
   Narayanan, Jaroslav Opatrny, "Distributed Pattern Formation in a Ring", arXiv:1905.08856,
   https://arxiv.org/abs/1905.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_08856.TwoColourAlgo
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative Surplus, Prefix/Suffix Invariants, and Suffix Potential (Section 2.1)

Formalizes Definitions 2.1–2.2 (`cumSurplus`, `maxCumSurplus`), Lemma 2.2,
Lemma 2.3, Lemma 2.4, Corollary 2.1, and the exact per-round drop of the suffix-sum potential
for arbitrary
total excess $d \ge 0$ and arbitrary transfer cap $\mathrm{cap} \ge 1$.

## Main definitions

- `cumSurplus`, `maxCumSurplus`: cumulative surplus $y(\mathcal{C}, i, \ell)$ and maximum
  $y(\mathcal{C}, i)$ (Definitions 2.1–2.2).
- `HasNonNegSuffix`: the non-positive prefix / non-negative suffix invariant (with excess $d$).
- `suffixPotential`: the suffix-sum potential $\sum_{j=1}^{k-1} y(\mathcal{C}, j, k - j)$.

## Main results

- `exists_maxCumSurplus_eq_total`, `lemma_excess`: Lemma 2.2.
- `lemma_nonneg_suffix`: Lemma 2.3.
- `hasNonNegSuffix_cappedStep`, `lemma_invariant`: Lemma 2.4.
- `corollary_no_wrap_swap`: Corollary 2.1.
- `suffixPotential_cappedStep_eq`, `suffixPotential_nonneg`, `suffixPotential_le_bound`:
  exact potential dynamics for both Section 2 and Section 3.
-/

public section

namespace Papers.arxiv_1905_08856

/-! ### Definitions 2.1–2.2: Cumulative surplus $y(\mathcal{C}, i, \ell)$ and $y(\mathcal{C}, i)$ -/

/-- Definition 2.1: cumulative surplus of blue agents in `ℓ` consecutive blocks starting from `i`,
$y(\mathcal{C}, i, \ell) = \sum_{j=0}^{\ell-1} y_{i+j}$ (indices modulo `k`). -/
def cumSurplus {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) (i : Fin k) (ℓ : ℕ) : ℤ :=
  ∑ j ∈ Finset.range ℓ, surplus nb C (shiftBlock i j)

/-- Definition 2.2: maximum cumulative surplus starting from block `i`,
$y(\mathcal{C}, i) = \max \{ y(\mathcal{C}, i, 1), \ldots, y(\mathcal{C}, i, k) \}$. -/
def maxCumSurplus {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) (i : Fin k) : ℤ :=
  (Finset.Icc 1 k).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fin.pos i⟩⟩ (fun ℓ ↦ cumSurplus nb C i ℓ)

@[simp]
theorem cumSurplus_zero {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) (i : Fin k) :
    cumSurplus nb C i 0 = 0 := by
  simp [cumSurplus]

theorem cumSurplus_one {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) (i : Fin k) :
    cumSurplus nb C i 1 = surplus nb C i := by
  simp [cumSurplus]

theorem cumSurplus_succ {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour)
    (i : Fin k) (ℓ : ℕ) :
    cumSurplus nb C i (ℓ + 1) = cumSurplus nb C i ℓ + surplus nb C (shiftBlock i ℓ) := by
  unfold cumSurplus
  rw [Finset.sum_range_succ]

theorem cumSurplus_add {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour)
    (i : Fin k) (a b : ℕ) :
    cumSurplus nb C i (a + b) = cumSurplus nb C i a + cumSurplus nb C (shiftBlock i a) b := by
  unfold cumSurplus
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [shiftBlock_add]

theorem cumSurplus_eq_sum_range {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour)
    (i : Fin k) (ℓ : ℕ) :
    cumSurplus nb C i ℓ = ∑ j ∈ Finset.range ℓ, surplus nb C (shiftBlock i j) := by rfl

theorem cumSurplus_full {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) (i : Fin k) :
    cumSurplus nb C i k = ∑ j : Fin k, surplus nb C j := by
  have hk : 0 < k := Fin.pos i
  unfold cumSurplus
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ surplus nb C (shiftBlock i j)) k]
  have hbij : Function.Bijective (fun j : Fin k ↦ shiftBlock i j.val) := by
    refine Finite.injective_iff_bijective.mp ?_
    intro j₁ j₂ h
    have hval := congrArg Fin.val h
    simp only [shiftBlock_val] at hval
    have h1 := j₁.isLt
    have h2 := j₂.isLt
    have hi := i.isLt
    ext
    by_cases ha : i.val + j₁.val < k <;> by_cases hb : i.val + j₂.val < k
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
    · have hb' : (i.val + j₂.val) % k = i.val + j₂.val - k := by
        have hsub : i.val + j₂.val = (i.val + j₂.val - k) + k := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt ha, hb'] at hval; omega
    · have ha' : (i.val + j₁.val) % k = i.val + j₁.val - k := by
        have hsub : i.val + j₁.val = (i.val + j₁.val - k) + k := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha', Nat.mod_eq_of_lt hb] at hval; omega
    · have ha' : (i.val + j₁.val) % k = i.val + j₁.val - k := by
        have hsub : i.val + j₁.val = (i.val + j₁.val - k) + k := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hb' : (i.val + j₂.val) % k = i.val + j₂.val - k := by
        have hsub : i.val + j₂.val = (i.val + j₂.val - k) + k := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha', hb'] at hval; omega
  exact Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl

theorem cumSurplus_rotate {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour)
    (s : ℕ) (i : Fin k) (ℓ : ℕ) :
    cumSurplus (rotateReq s nb) (rotateConfig s C) i ℓ =
      cumSurplus nb C (shiftBlock i s) ℓ := by
  unfold cumSurplus
  apply Finset.sum_congr rfl
  intro j _
  rw [surplus_eq, surplus_eq, rotateConfig_apply, rotateReq_apply,
    shiftBlock_add, shiftBlock_add, Nat.add_comm j s]

theorem maxCumSurplus_rotate {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour)
    (s : ℕ) (i : Fin k) :
    maxCumSurplus (rotateReq s nb) (rotateConfig s C) i =
      maxCumSurplus nb C (shiftBlock i s) := by
  unfold maxCumSurplus
  refine Finset.sup'_congr _ rfl fun ℓ _ ↦ cumSurplus_rotate nb C s i ℓ

theorem cumSurplus_le_maxCumSurplus {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour)
    (i : Fin k) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) :
    cumSurplus nb C i ℓ ≤ maxCumSurplus nb C i := by
  unfold maxCumSurplus
  exact Finset.le_sup' (fun m ↦ cumSurplus nb C i m) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

theorem cumSurplus_zero_start_eq_sum {k p : ℕ} (hk : 0 < k) (nb : Fin k → ℕ)
    (C : Config k p TwoColour) {ℓ : ℕ} (hℓ : ℓ ≤ k) :
    cumSurplus nb C ⟨0, hk⟩ ℓ =
      ∑ j : Fin k with j.val < ℓ, surplus nb C j := by
  unfold cumSurplus
  refine Finset.sum_bij (fun m hm ↦ ⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hℓ⟩) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_range.mp hm
  · intro m₁ _ m₂ _ h
    exact congrArg Fin.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩
  · intro m hm
    have hm_lt : m < k := lt_of_lt_of_le (Finset.mem_range.mp hm) hℓ
    congr 1
    ext
    simp [shiftBlock_val, Nat.mod_eq_of_lt hm_lt]

/-! ### Lemma 2.2: Existence of a zero-excess (or `d`-excess) start -/

/-- Generalized Lemma 2.2 (for Section 2 with `d = 0` and Section 3.1 with `d ≥ 0`):
if the total surplus `d = ∑ j, y_j` is non-negative, then there exists a starting block `i`
with `maxCumSurplus nb C i = d`. -/
theorem exists_maxCumSurplus_eq_total {k p : ℕ} (hk : 0 < k) (nb : Fin k → ℕ)
    (C : Config k p TwoColour) (hd : 0 ≤ ∑ j : Fin k, surplus nb C j) :
    ∃ i : Fin k, maxCumSurplus nb C i = ∑ j : Fin k, surplus nb C j := by
  set d := ∑ j : Fin k, surplus nb C j
  have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  obtain ⟨j, hj_mem, hj_max⟩ :=
    Finset.exists_mem_eq_sup' hne (fun ℓ ↦ cumSurplus nb C ⟨0, hk⟩ ℓ)
  have hj_le_all : ∀ m, 1 ≤ m → m ≤ k →
      cumSurplus nb C ⟨0, hk⟩ m ≤ cumSurplus nb C ⟨0, hk⟩ j := by
    intro m h1 h2
    rw [← hj_max]
    exact Finset.le_sup' (fun ℓ ↦ cumSurplus nb C ⟨0, hk⟩ ℓ) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj_mem
  refine ⟨shiftBlock ⟨0, hk⟩ j, le_antisymm ?_ ?_⟩
  · unfold maxCumSurplus
    apply Finset.sup'_le
    intro ℓ hℓ
    obtain ⟨hℓ1, hℓk⟩ := Finset.mem_Icc.mp hℓ
    by_cases hsum : j + ℓ ≤ k
    · have hadd := cumSurplus_add nb C ⟨0, hk⟩ j ℓ
      have hle := hj_le_all (j + ℓ) (by omega) hsum
      linarith
    · have hsplit : cumSurplus nb C (shiftBlock ⟨0, hk⟩ j) ℓ =
          cumSurplus nb C (shiftBlock ⟨0, hk⟩ j) (k - j) +
            cumSurplus nb C (shiftBlock (shiftBlock ⟨0, hk⟩ j) (k - j)) (j + ℓ - k) := by
        have hlen : ℓ = (k - j) + (j + ℓ - k) := by omega
        conv_lhs => rw [hlen]
        exact cumSurplus_add nb C (shiftBlock ⟨0, hk⟩ j) (k - j) (j + ℓ - k)
      have hwrap : shiftBlock (shiftBlock ⟨0, hk⟩ j) (k - j) = ⟨0, hk⟩ := by
        rw [shiftBlock_add]
        have heq : j + (k - j) = k := by omega
        rw [heq, shiftBlock_self_eq]
      have hfull : cumSurplus nb C ⟨0, hk⟩ j + cumSurplus nb C (shiftBlock ⟨0, hk⟩ j) (k - j) =
          d := by
        rw [← cumSurplus_add]
        have heq : j + (k - j) = k := by omega
        rw [heq, cumSurplus_full]
      have hle := hj_le_all (j + ℓ - k) (by omega) (by omega)
      rw [hsplit, hwrap]
      linarith
  · calc d = cumSurplus nb C (shiftBlock ⟨0, hk⟩ j) k := (cumSurplus_full nb C _).symm
      _ ≤ maxCumSurplus nb C (shiftBlock ⟨0, hk⟩ j) :=
        cumSurplus_le_maxCumSurplus nb C _ hk le_rfl

/-- **Lemma 2.2**:
in any valid two-colour configuration `C` ($k \ge 1$), there exists a block `i` such that
$y(\mathcal{C}, i) = 0$. -/
theorem lemma_excess {k p : ℕ} (hk : 0 < k) {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (hvalid : IsValidTwo nb C) :
    ∃ i : Fin k, maxCumSurplus nb C i = 0 := by
  have hsum := sum_surplus_eq_zero hvalid
  obtain ⟨i, hi⟩ := exists_maxCumSurplus_eq_total hk nb C (by omega)
  exact ⟨i, hi.trans hsum⟩

/-! ### Lemma 2.3: Non-Negative Suffix Property -/

/-- The prefix/suffix invariant with total excess `d ≥ 0`:
total surplus is `d`, every prefix `1 ≤ j < k` has `cumSurplus 0 j ≤ d`, and every suffix
`1 ≤ j < k` has `0 ≤ cumSurplus j (k - j)`. (For Section 2, `d = 0`.) -/
def HasNonNegSuffix {k p : ℕ} (hk : 0 < k) (nb : Fin k → ℕ)
    (C : Config k p TwoColour) (d : ℤ) : Prop :=
  (∑ j : Fin k, surplus nb C j = d) ∧
    (∀ j : ℕ, 1 ≤ j → (hj : j < k) →
      cumSurplus nb C ⟨0, hk⟩ j ≤ d ∧
        0 ≤ cumSurplus nb C ⟨j, hj⟩ (k - j))

theorem hasNonNegSuffix_total {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} {d : ℤ} (hinv : HasNonNegSuffix hk nb C d) :
    ∑ j : Fin k, surplus nb C j = d := hinv.1

theorem hasNonNegSuffix_bounds {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} {d : ℤ} (hinv : HasNonNegSuffix hk nb C d)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    cumSurplus nb C ⟨0, hk⟩ j ≤ d ∧ 0 ≤ cumSurplus nb C ⟨j, hjk⟩ (k - j) :=
  hinv.2 j hj1 hjk

theorem hasNonNegSuffix_mk {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} {d : ℤ} (h1 : ∑ j : Fin k, surplus nb C j = d)
    (h2 : ∀ j : ℕ, 1 ≤ j → (hj : j < k) →
      cumSurplus nb C ⟨0, hk⟩ j ≤ d ∧ 0 ≤ cumSurplus nb C ⟨j, hj⟩ (k - j)) :
    HasNonNegSuffix hk nb C d :=
  ⟨h1, h2⟩

theorem cumSurplus_prefix_add_suffix {k p : ℕ} (hk : 0 < k) (nb : Fin k → ℕ)
    (C : Config k p TwoColour) {j : ℕ} (hj : j < k) :
    cumSurplus nb C ⟨0, hk⟩ j + cumSurplus nb C ⟨j, hj⟩ (k - j) =
      ∑ i : Fin k, surplus nb C i := by
  have hsh : shiftBlock ⟨0, hk⟩ j = ⟨j, hj⟩ := by
    ext; simp [shiftBlock_val, Nat.mod_eq_of_lt hj]
  rw [← hsh, ← cumSurplus_add]
  have heq : j + (k - j) = k := by omega
  rw [heq, cumSurplus_full]

theorem hasNonNegSuffix_of_maxCumSurplus_eq {k p : ℕ} (hk : 0 < k) (nb : Fin k → ℕ)
    (C : Config k p TwoColour) {d : ℤ}
    (hsum : ∑ j : Fin k, surplus nb C j = d)
    (hmax : maxCumSurplus nb C ⟨0, hk⟩ = d) :
    HasNonNegSuffix hk nb C d := by
  refine ⟨hsum, fun j hj1 hjk ↦ ?_⟩
  have hpref : cumSurplus nb C ⟨0, hk⟩ j ≤ d := by
    rw [← hmax]
    exact cumSurplus_le_maxCumSurplus nb C ⟨0, hk⟩ hj1 (le_of_lt hjk)
  have hadd := cumSurplus_prefix_add_suffix hk nb C hjk
  exact ⟨hpref, by linarith⟩

/-- **Lemma 2.3 (, Non-Negative Suffix Property)**:
for any valid configuration `C` normalized so that $y(\mathcal{C}, 0) = 0$, every prefix
`1 ≤ j < k` has non-positive cumulative surplus and every suffix has non-negative cumulative
surplus. -/
theorem lemma_nonneg_suffix {k p : ℕ} (hk : 0 < k) {nb : Fin k → ℕ} {C : Config k p TwoColour}
    (hvalid : IsValidTwo nb C) (hmax : maxCumSurplus nb C ⟨0, hk⟩ = 0) :
    ∀ j : ℕ, 1 ≤ j → (hj : j < k) →
      cumSurplus nb C ⟨0, hk⟩ j ≤ 0 ∧
        0 ≤ cumSurplus nb C ⟨j, hj⟩ (k - j) :=
  (hasNonNegSuffix_of_maxCumSurplus_eq hk nb C (sum_surplus_eq_zero hvalid) hmax).2

theorem hasNonNegSuffix_prefix_le {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} {d : ℤ} (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d)
    {j : ℕ} (hj : j ≤ k) :
    cumSurplus nb C ⟨0, hk⟩ j ≤ d := by
  by_cases h0 : j = 0
  · subst h0; simpa using hd
  · by_cases hk' : j = k
    · subst hk'; rw [cumSurplus_full, hinv.1]
    · exact (hinv.2 j (by omega) (by omega)).1

theorem hasNonNegSuffix_last_nonneg {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} {d : ℤ} (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d) :
    0 ≤ surplus nb C ⟨k - 1, by omega⟩ := by
  by_cases hk1 : k = 1
  · have hsum := hinv.1
    have hcard : ∑ j : Fin k, surplus nb C j = surplus nb C ⟨k - 1, by omega⟩ := by
      have : (Finset.univ : Finset (Fin k)) = {⟨k - 1, by omega⟩} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext; omega
      rw [this, Finset.sum_singleton]
    linarith
  · have h1 := (hinv.2 (k - 1) (by omega) (by omega)).2
    have hsub : k - (k - 1) = 1 := by omega
    rw [hsub, cumSurplus_one] at h1
    exact h1

theorem hasNonNegSuffix_last_ge {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} {d : ℤ} (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d) :
    nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩) := by
  have h := hasNonNegSuffix_last_nonneg hd hinv
  rw [surplus_eq] at h
  omega

/-! ### Lemma 2.4 and Corollary 2.1 -/

private theorem prefix_blueCount_cappedStep {k p : ℕ} (hk : 0 < k) (cap : ℕ)
    (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    cumSurplus nb (cappedStep cap nb hnb r C) ⟨0, hk⟩ j =
      cumSurplus nb C ⟨0, hk⟩ j +
        if IsActiveLeft k r ⟨j - 1, by omega⟩ then
          (transferAmount cap (nb ⟨j - 1, by omega⟩) (C ⟨j - 1, by omega⟩)
            (C ⟨j, hjk⟩) : ℤ)
        else 0 := by
  have hdelta : ∀ i : Fin k,
      surplus nb (cappedStep cap nb hnb r C) i - surplus nb C i =
        (if IsActiveLeft k r i then
          (transferAmount cap (nb i) (C i) (C (nextBlock i)) : ℤ)
        else 0) -
        (if IsActiveLeft k r (prevBlock i) then
          (transferAmount cap (nb (prevBlock i)) (C (prevBlock i)) (C i) : ℤ)
        else 0) := by
    intro i
    have hsub_surp : surplus nb (cappedStep cap nb hnb r C) i - surplus nb C i =
        (blueCount (cappedStep cap nb hnb r C i) : ℤ) - (blueCount (C i) : ℤ) := by
      rw [surplus_eq, surplus_eq]; ring
    rw [hsub_surp]
    by_cases hlt : relOffset r i < 2 * (k / 2)
    · set m : Fin (k / 2) := ⟨relOffset r i / 2, by omega⟩
      by_cases heven : relOffset r i % 2 = 0
      · have hL : windowLeft r m = i := windowLeft_eq_of_relOffset r hlt heven
        have hact : IsActiveLeft k r i := (isActiveLeft_iff i).mpr ⟨hlt, heven⟩
        have hnotprev : ¬ IsActiveLeft k r (prevBlock i) := by
          intro hp
          obtain ⟨hp_lt, hp_even⟩ := (isActiveLeft_iff (prevBlock i)).mp hp
          have hnext := relOffset_nextBlock r (prevBlock i)
          rw [nextBlock_prevBlock] at hnext
          have hltp := relOffset_lt r (prevBlock i)
          by_cases hwrap : relOffset r (prevBlock i) + 1 < k
          · rw [Nat.mod_eq_of_lt hwrap] at hnext; omega
          · have : relOffset r (prevBlock i) = k - 1 := by omega
            omega
        have hcnt := blueCount_cappedStep_windowLeft cap nb hnb r C m
        rw [hL, windowRight_eq_nextBlock, hL] at hcnt
        simp only [hact, hnotprev, ↓reduceIte, sub_zero]
        omega
      · have hodd : relOffset r i % 2 = 1 := by omega
        have hR : windowRight r m = i := windowRight_eq_of_relOffset r hlt hodd
        have hL : windowLeft r m = prevBlock i :=
          windowLeft_prevBlock_eq_of_relOffset r hlt hodd
        have hnotact : ¬ IsActiveLeft k r i := by
          intro ha
          have := ((isActiveLeft_iff i).mp ha).2
          omega
        have hactprev : IsActiveLeft k r (prevBlock i) := by
          rw [← hL]; exact isActiveLeft_windowLeft r m
        have hcnt := blueCount_cappedStep_windowRight cap nb hnb r C m
        rw [hR, hL] at hcnt
        have hle := transferAmount_le_right cap (nb (prevBlock i)) (C (prevBlock i)) (C i)
        simp only [hnotact, hactprev, ↓reduceIte, zero_sub]
        omega
    · have hnotact : ¬ IsActiveLeft k r i := fun ha ↦ hlt ((isActiveLeft_iff i).mp ha).1
      have hnotprev : ¬ IsActiveLeft k r (prevBlock i) := by
        intro hp
        obtain ⟨hp_lt, hp_even⟩ := (isActiveLeft_iff (prevBlock i)).mp hp
        have hnext := relOffset_nextBlock r (prevBlock i)
        rw [nextBlock_prevBlock] at hnext
        have hltp := relOffset_lt r (prevBlock i)
        have hnowrap : relOffset r (prevBlock i) + 1 < k := by omega
        rw [Nat.mod_eq_of_lt hnowrap] at hnext
        omega
      rw [blueCount_cappedStep_outside cap nb hnb r C hlt]
      simp [hnotact, hnotprev]
  let f : ℕ → ℤ := fun m ↦
    if hm : m < k then
      if IsActiveLeft k r ⟨m, hm⟩ then
        (transferAmount cap (nb ⟨m, hm⟩) (C ⟨m, hm⟩) (C (nextBlock ⟨m, hm⟩)) : ℤ)
      else 0
    else 0
  have hsum_diff :
      cumSurplus nb (cappedStep cap nb hnb r C) ⟨0, hk⟩ j - cumSurplus nb C ⟨0, hk⟩ j =
        ∑ m ∈ Finset.range j, (f m - if m = 0 then 0 else f (m - 1)) := by
    unfold cumSurplus
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < k := lt_trans (Finset.mem_range.mp hm) hjk
    have hsh : shiftBlock ⟨0, hk⟩ m = ⟨m, hm_lt⟩ := by
      ext; simp [shiftBlock_val, Nat.mod_eq_of_lt hm_lt]
    rw [hsh, hdelta ⟨m, hm_lt⟩]
    have h1 : f m = if IsActiveLeft k r ⟨m, hm_lt⟩ then
        (transferAmount cap (nb ⟨m, hm_lt⟩) (C ⟨m, hm_lt⟩) (C (nextBlock ⟨m, hm_lt⟩)) : ℤ)
      else 0 := by simp [f, hm_lt]
    rw [h1]
    congr 1
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte]
      have hprev0 : prevBlock (⟨0, hm_lt⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
        ext
        rw [prevBlock_val]
        dsimp only
        have : 0 + k - 1 < k := by omega
        rw [Nat.mod_eq_of_lt this]
        omega
      rw [hprev0]
      split_ifs
      · rw [transferAmount_eq_zero_of_ge cap _ _ _ hlast]; rfl
      · rfl
    · simp only [hm0, ↓reduceIte]
      have hm1_lt : m - 1 < k := by omega
      have hprev : prevBlock (⟨m, hm_lt⟩ : Fin k) = ⟨m - 1, hm1_lt⟩ := by
        ext
        rw [prevBlock_val]
        have : m + k - 1 = (m - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm1_lt]
      have hnext : nextBlock (⟨m - 1, hm1_lt⟩ : Fin k) = ⟨m, hm_lt⟩ := by
        rw [← hprev, nextBlock_prevBlock]
      simp only [f, hm1_lt, ↓reduceDIte, hprev, hnext]
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Finset.range n, (f m - if m = 0 then 0 else f (m - 1)) = f (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [Finset.sum_range_succ, ih (by omega)]
        simp only [hn0, ↓reduceIte, Nat.add_sub_cancel]
        ring
  have hnext_j : nextBlock (⟨j - 1, by omega⟩ : Fin k) = ⟨j, hjk⟩ := by
    ext
    rw [nextBlock_val]
    have : j - 1 + 1 = j := by omega
    rw [this, Nat.mod_eq_of_lt hjk]
  have hfj : f (j - 1) =
      if IsActiveLeft k r ⟨j - 1, by omega⟩ then
        (transferAmount cap (nb ⟨j - 1, by omega⟩) (C ⟨j - 1, by omega⟩) (C ⟨j, hjk⟩) : ℤ)
      else 0 := by
    have hlt : j - 1 < k := by omega
    simp only [f, hlt, ↓reduceDIte, hnext_j]
  linarith [hsum_diff, htele j hj1, hfj]

/-- Generalized Lemma 2.4: one round of `cappedStep` (for any cap
and any round index `r`) preserves the prefix/suffix invariant `HasNonNegSuffix` for any
total excess `d ≥ 0`. -/
theorem hasNonNegSuffix_cappedStep {k p : ℕ} {hk : 0 < k} (cap : ℕ) {nb : Fin k → ℕ}
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d) :
    HasNonNegSuffix hk nb (cappedStep cap nb hnb r C) d := by
  have hlast := hasNonNegSuffix_last_ge hd hinv
  have hsum : ∑ j : Fin k, surplus nb (cappedStep cap nb hnb r C) j = d := by
    have h1 : ∑ j : Fin k, surplus nb (cappedStep cap nb hnb r C) j =
        ∑ j : Fin k, surplus nb C j := by
      simp_rw [surplus_eq]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      congr 1
      have ha : (∑ j : Fin k, (blueCount (cappedStep cap nb hnb r C j) : ℤ)) =
          (totalBlue (cappedStep cap nb hnb r C) : ℤ) := by
        rw [totalBlue_eq_sum, Nat.cast_sum]
      have hb : (∑ j : Fin k, (blueCount (C j) : ℤ)) = (totalBlue C : ℤ) := by
        rw [totalBlue_eq_sum, Nat.cast_sum]
      rw [ha, hb, totalBlue_cappedStep]
    exact h1.trans hinv.1
  refine ⟨hsum, fun j hj1 hjk ↦ ?_⟩
  have hpref_step := prefix_blueCount_cappedStep hk cap nb hnb r C hlast hj1 hjk
  have hpref : cumSurplus nb (cappedStep cap nb hnb r C) ⟨0, hk⟩ j ≤ d := by
    rw [hpref_step]
    split_ifs
    · have hprev_le : cumSurplus nb C ⟨0, hk⟩ (j - 1) ≤ d :=
        hasNonNegSuffix_prefix_le hd hinv (by omega)
      have hsucc : cumSurplus nb C ⟨0, hk⟩ j =
          cumSurplus nb C ⟨0, hk⟩ (j - 1) + surplus nb C ⟨j - 1, by omega⟩ := by
        have hj_eq : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hj_eq, cumSurplus_succ]
        congr 2
        ext
        simp [shiftBlock_val, Nat.mod_eq_of_lt (show j - 1 < k by omega)]
      have htle : transferAmount cap (nb ⟨j - 1, by omega⟩) (C ⟨j - 1, by omega⟩)
          (C ⟨j, hjk⟩) ≤ nb ⟨j - 1, by omega⟩ - blueCount (C ⟨j - 1, by omega⟩) :=
        transferAmount_le_deficit cap _ _ _
      by_cases hlt : blueCount (C ⟨j - 1, by omega⟩) < nb ⟨j - 1, by omega⟩
      · have hsurp : surplus nb C ⟨j - 1, by omega⟩ =
            -((nb ⟨j - 1, by omega⟩ - blueCount (C ⟨j - 1, by omega⟩) : ℕ) : ℤ) := by
          rw [surplus_eq]; omega
        have htle' : (transferAmount cap (nb ⟨j - 1, by omega⟩) (C ⟨j - 1, by omega⟩)
            (C ⟨j, hjk⟩) : ℤ) ≤
            ((nb ⟨j - 1, by omega⟩ - blueCount (C ⟨j - 1, by omega⟩) : ℕ) : ℤ) := by
          exact_mod_cast htle
        linarith
      · have ht0 : transferAmount cap (nb ⟨j - 1, by omega⟩) (C ⟨j - 1, by omega⟩)
            (C ⟨j, hjk⟩) = 0 := transferAmount_eq_zero_of_ge cap _ _ _ (by omega)
        have hle := (hinv.2 j hj1 hjk).1
        rw [ht0, Nat.cast_zero]; linarith
    · have hle := (hinv.2 j hj1 hjk).1
      linarith
  have hadd := cumSurplus_prefix_add_suffix hk nb (cappedStep cap nb hnb r C) hjk
  exact ⟨hpref, by linarith⟩

theorem hasNonNegSuffix_cappedRunFrom {k p : ℕ} {hk : 0 < k} (cap : ℕ) {nb : Fin k → ℕ}
    (hnb : ∀ j, nb j ≤ p) (r₀ : ℕ) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d) (t : ℕ) :
    HasNonNegSuffix hk nb (cappedRunFrom cap nb hnb r₀ C t) d := by
  induction t with
  | zero => rw [cappedRunFrom_zero]; exact hinv
  | succ t ih => rw [cappedRunFrom_succ]; exact hasNonNegSuffix_cappedStep cap hnb (r₀ + t) hd ih

/-- **Lemma 2.4**:
if a valid configuration `C` satisfies the non-positive prefix / non-negative suffix property,
then executing one round of Algorithm 2 preserves it. -/
theorem lemma_invariant {k p : ℕ} (hk : 0 < k) {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p)
    (r : ℕ) {C : Config k p TwoColour} (hvalid : IsValidTwo nb C)
    (hinv : ∀ j : ℕ, 1 ≤ j → (hj : j < k) →
      cumSurplus nb C ⟨0, hk⟩ j ≤ 0 ∧
        0 ≤ cumSurplus nb C ⟨j, hj⟩ (k - j)) :
    ∀ j : ℕ, 1 ≤ j → (hj : j < k) →
      cumSurplus nb (algo2Step nb hnb r C) ⟨0, hk⟩ j ≤ 0 ∧
        0 ≤ cumSurplus nb (algo2Step nb hnb r C) ⟨j, hj⟩ (k - j) := by
  rw [algo2Step_eq]
  exact (hasNonNegSuffix_cappedStep (minBlueReq nb) hnb r le_rfl
    ⟨sum_surplus_eq_zero hvalid, hinv⟩).2

/-- **Corollary 2.1**:
under the standing normalization $y(\mathcal{C}_0, 0) = 0$, Algorithm 2
never performs any swap of agents between blocks $S_{k-1}$ and $S_0$ in any round `t`:
whenever $[S_{k-1} \mid S_0]$ is active, its window permutation is the identity `1`. -/
theorem corollary_no_wrap_swap {k p : ℕ} (hk : 0 < k) {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) {C₀ : Config k p TwoColour} (hvalid : IsValidTwo nb C₀)
    (hmax : maxCumSurplus nb C₀ ⟨0, hk⟩ = 0) (t : ℕ) :
    algo1WindowPerm nb hnb ⟨k - 1, by omega⟩
      (algo2RunFrom nb hnb r₀ C₀ t ⟨k - 1, by omega⟩)
      (algo2RunFrom nb hnb r₀ C₀ t ⟨0, hk⟩) = 1 := by
  have hinv := hasNonNegSuffix_cappedRunFrom (minBlueReq nb) hnb r₀ le_rfl
    (hasNonNegSuffix_of_maxCumSurplus_eq hk nb C₀ (sum_surplus_eq_zero hvalid) hmax) t
  have hlast := hasNonNegSuffix_last_ge le_rfl hinv
  rw [algo1WindowPerm_eq, algo2RunFrom_eq]
  exact cappedWindowPerm_eq_one_of_ge (minBlueReq nb) (nb ⟨k - 1, by omega⟩)
    (hnb ⟨k - 1, by omega⟩) _ _ hlast

/-! ### Suffix-sum potential and exact per-round drop -/

/-- Suffix-sum potential $\sum_{j=1}^{k-1} y(\mathcal{C}, j, k - j)$ (non-negative under
`HasNonNegSuffix` for any excess `d ≥ 0`, and equal to `configDist nb C` when `d = 0`). -/
def suffixPotential {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) : ℤ :=
  ∑ j : Fin k, if 0 < j.val then cumSurplus nb C j (k - j.val) else 0

theorem suffixPotential_eq_sum {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) :
    suffixPotential nb C =
      ∑ j : Fin k, if 0 < j.val then cumSurplus nb C j (k - j.val) else 0 := by rfl

theorem suffixPotential_nonneg {k p : ℕ} {hk : 0 < k} {nb : Fin k → ℕ}
    {C : Config k p TwoColour} {d : ℤ} (hinv : HasNonNegSuffix hk nb C d) :
    0 ≤ suffixPotential nb C := by
  unfold suffixPotential
  apply Finset.sum_nonneg
  intro j _
  split_ifs with hj
  · exact (hinv.2 j.val hj j.isLt).2
  · exact le_rfl

theorem suffixPotential_le_bound {k p : ℕ} (hk : 0 < k) (nb : Fin k → ℕ)
    (C : Config k p TwoColour) :
    suffixPotential nb C ≤ (totalBlue C * (k - 1) : ℕ) := by
  unfold suffixPotential
  have hterm : ∀ j : Fin k,
      (if 0 < j.val then cumSurplus nb C j (k - j.val) else 0) ≤
        if 0 < j.val then (totalBlue C : ℤ) else 0 := by
    intro j
    split_ifs with hj
    · unfold cumSurplus
      have hle_sum : ∑ s ∈ Finset.range (k - j.val), surplus nb C (shiftBlock j s) ≤
          ∑ s ∈ Finset.range (k - j.val), (blueCount (C (shiftBlock j s)) : ℤ) := by
        apply Finset.sum_le_sum
        intro s _
        rw [surplus_eq]; omega
      have hsum_le_tot : ∑ s ∈ Finset.range (k - j.val), (blueCount (C (shiftBlock j s)) : ℤ) ≤
          (totalBlue C : ℤ) := by
        rw [totalBlue_eq_sum, Nat.cast_sum]
        have hinj : ∀ s₁ ∈ Finset.range (k - j.val), ∀ s₂ ∈ Finset.range (k - j.val),
            shiftBlock j s₁ = shiftBlock j s₂ → s₁ = s₂ := by
          intro s₁ hs₁ s₂ hs₂ heq
          have h1 := Finset.mem_range.mp hs₁
          have h2 := Finset.mem_range.mp hs₂
          have hv := congrArg Fin.val heq
          simp only [shiftBlock_val, Nat.mod_eq_of_lt (show j.val + s₁ < k by omega),
            Nat.mod_eq_of_lt (show j.val + s₂ < k by omega)] at hv
          omega
        calc ∑ s ∈ Finset.range (k - j.val), (blueCount (C (shiftBlock j s)) : ℤ)
            = ∑ m ∈ (Finset.range (k - j.val)).image (shiftBlock j), (blueCount (C m) : ℤ) :=
              (Finset.sum_image (f := fun m : Fin k ↦ (blueCount (C m) : ℤ))
                (g := shiftBlock j) hinj).symm
          _ ≤ ∑ m : Fin k, (blueCount (C m) : ℤ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
      exact le_trans hle_sum hsum_le_tot
    · exact le_rfl
  calc ∑ j : Fin k, (if 0 < j.val then cumSurplus nb C j (k - j.val) else 0)
      ≤ ∑ j : Fin k, (if 0 < j.val then (totalBlue C : ℤ) else 0) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((Finset.univ.filter fun j : Fin k ↦ 0 < j.val).card : ℤ) * (totalBlue C : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (totalBlue C * (k - 1) : ℕ) := by
        have hcard : (Finset.univ.filter fun j : Fin k ↦ 0 < j.val).card = k - 1 := by
          have hbij : (Finset.univ.filter fun j : Fin k ↦ 0 < j.val).card =
              (Finset.range (k - 1)).card := by
            refine Finset.card_bij (fun j _ ↦ j.val - 1) ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have := j.isLt; exact Finset.mem_range.mpr (by omega)
            · intro j₁ hj₁ j₂ hj₂ h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
              exact Fin.ext (by omega)
            · intro s hs
              have := Finset.mem_range.mp hs
              exact ⟨⟨s + 1, by omega⟩, by simp, rfl⟩
          rw [hbij, Finset.card_range]
        rw [hcard, Nat.cast_mul, mul_comm]

/-- Exact drop of `suffixPotential` in one round of `cappedStep` (when `HasNonNegSuffix` holds):
it decreases by the sum of `transferAmount` over all active interior windows `[S_j | S_{j+1}]`. -/
theorem suffixPotential_cappedStep_eq {k p : ℕ} {hk : 0 < k} (cap : ℕ) {nb : Fin k → ℕ}
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d) :
    suffixPotential nb (cappedStep cap nb hnb r C) +
        ∑ j : Fin k, (if h : 0 < j.val ∧ IsActiveLeft k r ⟨j.val - 1, by omega⟩ then
          (transferAmount cap (nb ⟨j.val - 1, by omega⟩) (C ⟨j.val - 1, by omega⟩) (C j) : ℤ)
        else 0) =
      suffixPotential nb C := by
  have hlast := hasNonNegSuffix_last_ge hd hinv
  have hinv' := hasNonNegSuffix_cappedStep cap hnb r hd hinv
  unfold suffixPotential
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < j.val
  · have hadd₁ := cumSurplus_prefix_add_suffix hk nb C j.isLt
    have hadd₂ := cumSurplus_prefix_add_suffix hk nb (cappedStep cap nb hnb r C) j.isLt
    have hpref := prefix_blueCount_cappedStep hk cap nb hnb r C hlast hj j.isLt
    rw [hinv.1] at hadd₁
    rw [hinv'.1] at hadd₂
    simp only [hj, true_and, ↓reduceIte]
    split_ifs at hpref ⊢ <;> linarith
  · simp [hj]

theorem suffixPotential_cappedStep_le {k p : ℕ} {hk : 0 < k} (cap : ℕ) {nb : Fin k → ℕ}
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d) :
    suffixPotential nb (cappedStep cap nb hnb r C) ≤ suffixPotential nb C := by
  have heq := suffixPotential_cappedStep_eq cap hnb r hd hinv
  have hnonneg : 0 ≤ ∑ j : Fin k,
      (if h : 0 < j.val ∧ IsActiveLeft k r ⟨j.val - 1, by omega⟩ then
        (transferAmount cap (nb ⟨j.val - 1, by omega⟩) (C ⟨j.val - 1, by omega⟩) (C j) : ℤ)
      else 0) :=
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
  linarith

theorem suffixPotential_cappedRunFrom_antitone {k p : ℕ} {hk : 0 < k} (cap : ℕ)
    {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (r₀ : ℕ) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    suffixPotential nb (cappedRunFrom cap nb hnb r₀ C t₂) ≤
      suffixPotential nb (cappedRunFrom cap nb hnb r₀ C t₁) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, cappedRunFrom_succ]
    calc suffixPotential nb (cappedStep cap nb hnb (r₀ + (t₁ + m))
            (cappedRunFrom cap nb hnb r₀ C (t₁ + m)))
        ≤ suffixPotential nb (cappedRunFrom cap nb hnb r₀ C (t₁ + m)) :=
          suffixPotential_cappedStep_le cap hnb (r₀ + (t₁ + m)) hd
            (hasNonNegSuffix_cappedRunFrom cap hnb r₀ hd hinv (t₁ + m))
      _ ≤ suffixPotential nb (cappedRunFrom cap nb hnb r₀ C t₁) := ih

end Papers.arxiv_1905_08856
