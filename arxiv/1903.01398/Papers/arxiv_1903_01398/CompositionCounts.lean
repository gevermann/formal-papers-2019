module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Restricted and Unrestricted Composition Counts

Combinatorial infrastructure for counting ordered 2-part and 3-part nonnegative integer
compositions, both unrestricted ($\mathfrak{p}_2, \mathfrak{p}_3$) and with one part divisible
by $4$ ($\mathfrak{p}_2', \mathfrak{p}_3'$), from
`wagner-glass-2-20-19.tex`, `arXiv:1903.01398v1`, Section 5.

## Main declarations

- **Composition sets and counting functions $\mathfrak{p}_3, \mathfrak{p}_2,
  \mathfrak{p}_3', \mathfrak{p}_2'$**:
  - `Papers.arxiv_1903_01398.compThreeSet`, `Papers.arxiv_1903_01398.compTwoSet`,
    `Papers.arxiv_1903_01398.compThreeModFourSet`,
    `Papers.arxiv_1903_01398.compTwoModFourSet`.
  - `Papers.arxiv_1903_01398.compThree`, `Papers.arxiv_1903_01398.compTwo`,
    `Papers.arxiv_1903_01398.compThreeModFour`, `Papers.arxiv_1903_01398.compTwoModFour`.
- **Closed formulas, recurrences, and coordinate-permutation invariance**:
  - `Papers.arxiv_1903_01398.compTwo_natCast`, `Papers.arxiv_1903_01398.compThree_natCast`,
    `Papers.arxiv_1903_01398.compTwoModFour_natCast`,
    `Papers.arxiv_1903_01398.compThreeModFour_succ`,
    `Papers.arxiv_1903_01398.compThreeModFour_add_four_natCast`,
    `Papers.arxiv_1903_01398.compThreeModFour_add_four`,
    `Papers.arxiv_1903_01398.compThreeModFour_natCast_div`.
  - `Papers.arxiv_1903_01398.ncard_compTwoModFour_snd`,
    `Papers.arxiv_1903_01398.ncard_compThreeModFour_snd`,
    `Papers.arxiv_1903_01398.ncard_compThreeModFour_thd`.

## Source correspondence

- Section 5 (`wagner-glass-2-20-19.tex`, `lines 633–647`):
  - Definition 5.1 (`lines 633–635`): `Papers.arxiv_1903_01398.compThree`,
    `Papers.arxiv_1903_01398.compTwo`, `Papers.arxiv_1903_01398.compThreeModFour`,
    `Papers.arxiv_1903_01398.compTwoModFour`.
  - Literature/inline formulas (`lines 637–638`): `Papers.arxiv_1903_01398.compTwo_natCast`,
    `Papers.arxiv_1903_01398.compThree_natCast`,
    `Papers.arxiv_1903_01398.compTwoModFour_natCast`.
  - Lemma 5.2 (`lines 639–646`):
    `Papers.arxiv_1903_01398.compThreeModFour_add_four`,
    `Papers.arxiv_1903_01398.compThreeModFour_add_four_natCast`.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Composition counting functions `𝔭₃`, `𝔭₂`, `𝔭₃'`, and `𝔭₂'` -/

/-- Set of ordered triples `(x, y, z)` of nonnegative integers summing to `n : ℤ`. -/
def compThreeSet (n : ℤ) : Set (ℕ × ℕ × ℕ) := {t | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n}

/-- Set of ordered pairs `(x, y)` of nonnegative integers summing to `n : ℤ`. -/
def compTwoSet (n : ℤ) : Set (ℕ × ℕ) := {p | ((p.1 + p.2 : ℕ) : ℤ) = n}

/-- Set of ordered triples `(x, y, z)` of nonnegative integers summing to `n : ℤ` with `4 ∣ x`. -/
def compThreeModFourSet (n : ℤ) : Set (ℕ × ℕ × ℕ) :=
  {t | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n ∧ 4 ∣ t.1}

/-- Set of ordered pairs `(x, y)` of nonnegative integers summing to `n : ℤ` with `4 ∣ x`. -/
def compTwoModFourSet (n : ℤ) : Set (ℕ × ℕ) := {p | ((p.1 + p.2 : ℕ) : ℤ) = n ∧ 4 ∣ p.1}

theorem compThreeSet_def (n : ℤ) :
    compThreeSet n = {t | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n} := by rfl
theorem compTwoSet_def (n : ℤ) : compTwoSet n = {p | ((p.1 + p.2 : ℕ) : ℤ) = n} := by rfl
theorem compThreeModFourSet_def (n : ℤ) :
    compThreeModFourSet n = {t | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n ∧ 4 ∣ t.1} := by rfl
theorem compTwoModFourSet_def (n : ℤ) :
    compTwoModFourSet n = {p | ((p.1 + p.2 : ℕ) : ℤ) = n ∧ 4 ∣ p.1} := by rfl

@[simp, grind =] theorem mem_compThreeSet {n : ℤ} {t : ℕ × ℕ × ℕ} :
    t ∈ compThreeSet n ↔ ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n := by rfl

@[simp, grind =] theorem mem_compTwoSet {n : ℤ} {p : ℕ × ℕ} :
    p ∈ compTwoSet n ↔ ((p.1 + p.2 : ℕ) : ℤ) = n := by rfl

@[simp, grind =] theorem mem_compThreeModFourSet {n : ℤ} {t : ℕ × ℕ × ℕ} :
    t ∈ compThreeModFourSet n ↔ ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n ∧ 4 ∣ t.1 := by rfl

@[simp, grind =] theorem mem_compTwoModFourSet {n : ℤ} {p : ℕ × ℕ} :
    p ∈ compTwoModFourSet n ↔ ((p.1 + p.2 : ℕ) : ℤ) = n ∧ 4 ∣ p.1 := by rfl

/-- Number `𝔭₃(n)` of ordered triples of nonnegative integers summing to `n : ℤ`. -/
noncomputable def compThree (n : ℤ) : ℕ := (compThreeSet n).ncard

/-- Number `𝔭₂(n)` of ordered pairs of nonnegative integers summing to `n : ℤ`. -/
noncomputable def compTwo (n : ℤ) : ℕ := (compTwoSet n).ncard

/-- Number `𝔭₃'(n)` of ordered triples `(x, y, z)` of nonnegative integers summing to `n : ℤ`
with `4 ∣ x`. -/
noncomputable def compThreeModFour (n : ℤ) : ℕ := (compThreeModFourSet n).ncard

/-- Number `𝔭₂'(n)` of ordered pairs `(x, y)` of nonnegative integers summing to `n : ℤ`
with `4 ∣ x`. -/
noncomputable def compTwoModFour (n : ℤ) : ℕ := (compTwoModFourSet n).ncard

theorem compThree_def (n : ℤ) : compThree n = (compThreeSet n).ncard := by rfl
theorem compTwo_def (n : ℤ) : compTwo n = (compTwoSet n).ncard := by rfl
theorem compThreeModFour_def (n : ℤ) : compThreeModFour n = (compThreeModFourSet n).ncard := by rfl
theorem compTwoModFour_def (n : ℤ) : compTwoModFour n = (compTwoModFourSet n).ncard := by rfl

/-- `compTwoSet n` is finite for every `n : ℤ`. -/
theorem finite_compTwoSet (n : ℤ) : (compTwoSet n).Finite := by
  refine ((Finset.range (n.toNat + 1) ×ˢ Finset.range (n.toNat + 1)).finite_toSet).subset
    fun p hp ↦ ?_
  simp only [mem_compTwoSet] at hp
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]; omega

/-- `compThreeSet n` is finite for every `n : ℤ`. -/
theorem finite_compThreeSet (n : ℤ) : (compThreeSet n).Finite := by
  let B := Finset.range (n.toNat + 1)
  refine ((B ×ˢ B ×ˢ B).finite_toSet).subset fun t ht ↦ ?_
  simp only [mem_compThreeSet] at ht
  simp only [B, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]; omega

/-- `compTwoModFourSet n` is finite for every `n : ℤ`. -/
theorem finite_compTwoModFourSet (n : ℤ) : (compTwoModFourSet n).Finite :=
  (finite_compTwoSet n).subset fun _ hp ↦ hp.1

/-- `compThreeModFourSet n` is finite for every `n : ℤ`. -/
theorem finite_compThreeModFourSet (n : ℤ) : (compThreeModFourSet n).Finite :=
  (finite_compThreeSet n).subset fun _ ht ↦ ht.1

theorem compThreeSet_eq_empty_of_neg {n : ℤ} (hn : n < 0) : compThreeSet n = ∅ := by
  ext t; simp only [mem_compThreeSet, Set.mem_empty_iff_false, iff_false]; omega

theorem compTwoSet_eq_empty_of_neg {n : ℤ} (hn : n < 0) : compTwoSet n = ∅ := by
  ext p; simp only [mem_compTwoSet, Set.mem_empty_iff_false, iff_false]; omega

theorem compThreeModFourSet_eq_empty_of_neg {n : ℤ} (hn : n < 0) : compThreeModFourSet n = ∅ := by
  ext t; simp only [mem_compThreeModFourSet, Set.mem_empty_iff_false, iff_false]; omega

theorem compTwoModFourSet_eq_empty_of_neg {n : ℤ} (hn : n < 0) : compTwoModFourSet n = ∅ := by
  ext p; simp only [mem_compTwoModFourSet, Set.mem_empty_iff_false, iff_false]; omega

theorem compThree_of_neg {n : ℤ} (hn : n < 0) : compThree n = 0 := by
  simp [compThree_def, compThreeSet_eq_empty_of_neg hn]

theorem compTwo_of_neg {n : ℤ} (hn : n < 0) : compTwo n = 0 := by
  simp [compTwo_def, compTwoSet_eq_empty_of_neg hn]

theorem compThreeModFour_of_neg {n : ℤ} (hn : n < 0) : compThreeModFour n = 0 := by
  simp [compThreeModFour_def, compThreeModFourSet_eq_empty_of_neg hn]

theorem compTwoModFour_of_neg {n : ℤ} (hn : n < 0) : compTwoModFour n = 0 := by
  simp [compTwoModFour_def, compTwoModFourSet_eq_empty_of_neg hn]

/-- Exact formula `𝔭₂(n) = n + 1` for `n : ℕ`. -/
theorem compTwo_natCast_eq (n : ℕ) : compTwo n = n + 1 := by
  have hset : compTwoSet (n : ℤ) = (fun x : ℕ ↦ (x, n - x)) '' ↑(Finset.range (n + 1)) := by
    ext ⟨x, y⟩
    simp only [mem_compTwoSet, Set.mem_image, Finset.mem_coe, Finset.mem_range, Prod.mk.injEq]
    refine ⟨fun h ↦ ⟨x, by omega, rfl, by omega⟩, ?_⟩
    rintro ⟨a, ha, rfl, rfl⟩; omega
  have hinj : Function.Injective (fun x : ℕ ↦ (x, n - x)) := fun a b h ↦ by
    simpa using congrArg Prod.fst h
  rw [compTwo_def, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
    Finset.card_range]

/-- Binomial formula `𝔭₂(n) = (n + 1).choose 1` for `n : ℕ`. -/
theorem compTwo_natCast (n : ℕ) : compTwo n = (n + 1).choose 1 := by
  rw [compTwo_natCast_eq, Nat.choose_one_right]

theorem compTwo_of_nonneg {n : ℤ} (hn : 0 ≤ n) : (compTwo n : ℤ) = n + 1 := by
  lift n to ℕ using hn; exact_mod_cast compTwo_natCast_eq n

/-- Exact formula `𝔭₂'(n) = (n + 4) / 4` for `n : ℕ`. -/
theorem compTwoModFour_natCast (n : ℕ) : compTwoModFour n = (n + 4) / 4 := by
  have hset : compTwoModFourSet (n : ℤ) =
      (fun q : ℕ ↦ (4 * q, n - 4 * q)) '' ↑(Finset.range (n / 4 + 1)) := by
    ext ⟨x, y⟩
    simp only [mem_compTwoModFourSet, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, q, rfl⟩; exact ⟨q, by omega, rfl, by omega⟩
    · rintro ⟨q, _, rfl, rfl⟩; exact ⟨by omega, ⟨q, rfl⟩⟩
  have hinj : Function.Injective (fun q : ℕ ↦ (4 * q, n - 4 * q)) := fun a b h ↦ by
    have h1 : 4 * a = 4 * b := congrArg Prod.fst h; omega
  rw [compTwoModFour_def, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
    Finset.card_range]; omega

theorem compTwoModFour_add_four_of_ge_neg_four {n : ℤ} (hn : -4 ≤ n) :
    compTwoModFour (n + 4) = compTwoModFour n + 1 := by
  by_cases h0 : n < 0
  · rw [compTwoModFour_of_neg h0]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n + 4)
    rw [hk, compTwoModFour_natCast]; omega
  · push Not at h0
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [show ((k : ℤ) + 4) = ((k + 4 : ℕ) : ℤ) by push_cast; ring, compTwoModFour_natCast,
      compTwoModFour_natCast]; omega

theorem compTwoModFour_add_four {n : ℤ} (hn : 0 ≤ n) :
    compTwoModFour (n + 4) = compTwoModFour n + 1 :=
  compTwoModFour_add_four_of_ge_neg_four (by omega)

@[simp, grind =]
theorem compThree_zero : compThree 0 = 1 := by
  have hset : compThreeSet 0 = {(0, 0, 0)} := by
    ext ⟨x, y, z⟩; simp only [mem_compThreeSet, Set.mem_singleton_iff, Prod.mk.injEq]; omega
  rw [compThree_def, hset, Set.ncard_singleton]

private lemma ncard_triple_succ (P : ℕ → Prop) (n : ℕ) :
    {t : ℕ × ℕ × ℕ | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) ∧ P t.1}.ncard =
      {t : ℕ × ℕ × ℕ | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = (n : ℤ) ∧ P t.1}.ncard +
        {p : ℕ × ℕ | ((p.1 + p.2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) ∧ P p.1}.ncard := by
  let A₂ := {p : ℕ × ℕ | ((p.1 + p.2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) ∧ P p.1}
  let A₃ := {t : ℕ × ℕ × ℕ | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = (n : ℤ) ∧ P t.1}
  let S₀ : Set (ℕ × ℕ × ℕ) := (fun p : ℕ × ℕ ↦ (p.1, p.2, 0)) '' A₂
  let S₁ : Set (ℕ × ℕ × ℕ) := (fun t : ℕ × ℕ × ℕ ↦ (t.1, t.2.1, t.2.2 + 1)) '' A₃
  have hunion :
      {t : ℕ × ℕ × ℕ | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) ∧ P t.1} =
        S₁ ∪ S₀ := by
    ext ⟨x, y, z⟩
    simp only [S₀, S₁, A₂, A₃, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.exists,
      Prod.mk.injEq]
    rcases z with _ | z
    · refine ⟨fun ⟨_, hp⟩ ↦ Or.inr ⟨x, y, ⟨by omega, hp⟩, rfl, rfl, rfl⟩, ?_⟩
      rintro (⟨a, b, c, _, _, _, h0⟩ | ⟨a, b, ⟨hab, hp⟩, rfl, rfl, _⟩)
      · omega
      · exact ⟨by omega, hp⟩
    · refine ⟨fun ⟨_, hp⟩ ↦ Or.inl ⟨x, y, z, ⟨by omega, hp⟩, rfl, rfl, rfl⟩, ?_⟩
      rintro (⟨a, b, c, ⟨habc, hp⟩, rfl, rfl, _⟩ | ⟨a, b, _, _, _, h0⟩)
      · exact ⟨by omega, hp⟩
      · omega
  have hdisj : Disjoint S₁ S₀ := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, _, rfl⟩ ⟨p, _, hp⟩
    have h0 : t.2.2 + 1 = 0 := congrArg (fun q ↦ q.2.2) hp.symm
    omega
  have hf₁ : S₁.Finite := ((finite_compThreeSet n).subset fun _ (h : _ ∈ A₃) ↦ h.1).image _
  have hf₀ : S₀.Finite :=
    ((finite_compTwoSet ((n + 1 : ℕ) : ℤ)).subset fun _ (h : _ ∈ A₂) ↦ h.1).image _
  have hinj₁ : Function.Injective (fun t : ℕ × ℕ × ℕ ↦ (t.1, t.2.1, t.2.2 + 1)) := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega
  have hinj₀ : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2, (0 : ℕ))) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simpa [Prod.mk.injEq] using h
  rw [hunion, Set.ncard_union_eq hdisj hf₁ hf₀, Set.ncard_image_of_injective _ hinj₁,
    Set.ncard_image_of_injective _ hinj₀]

/-- Step recurrence `𝔭₃(n + 1) = 𝔭₃(n) + 𝔭₂(n + 1)` for `n : ℕ`. -/
theorem compThree_succ (n : ℕ) :
    compThree ((n + 1 : ℕ) : ℤ) = compThree n + compTwo ((n + 1 : ℕ) : ℤ) := by
  simpa [compThree_def, compTwo_def, compThreeSet_def, compTwoSet_def] using
    ncard_triple_succ (fun _ ↦ True) n

/-- Binomial formula `𝔭₃(n) = (n + 2).choose 2` for `n : ℕ`. -/
theorem compThree_natCast (n : ℕ) : compThree n = (n + 2).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [compThree_succ, ih, compTwo_natCast, show n + 1 + 1 = n + 2 from rfl,
      Nat.choose_succ_succ (n + 2) 1, add_comm]

theorem two_mul_compThree_natCast (n : ℕ) : 2 * compThree n = (n + 2) * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [compThree_succ, compTwo_natCast_eq, mul_add, ih]; ring

theorem two_mul_compThree_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    2 * (compThree n : ℤ) = (n + 2) * (n + 1) := by
  lift n to ℕ using hn
  exact_mod_cast two_mul_compThree_natCast n

@[simp, grind =]
theorem compThreeModFour_zero : compThreeModFour 0 = 1 := by
  have hset : compThreeModFourSet 0 = {(0, 0, 0)} := by
    ext ⟨x, y, z⟩
    simp only [mem_compThreeModFourSet, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h, _⟩ ↦ by omega, fun ⟨hx, hy, hz⟩ ↦ by subst hx hy hz; simp⟩
  rw [compThreeModFour_def, hset, Set.ncard_singleton]

/-- Step relation `𝔭₃'(n + 1) = 𝔭₃'(n) + 𝔭₂'(n + 1)` for `n : ℕ`. -/
theorem compThreeModFour_succ (n : ℕ) :
    compThreeModFour ((n + 1 : ℕ) : ℤ) =
      compThreeModFour n + compTwoModFour ((n + 1 : ℕ) : ℤ) := by
  simpa [compThreeModFour_def, compTwoModFour_def, compThreeModFourSet_def,
    compTwoModFourSet_def] using ncard_triple_succ (4 ∣ ·) n

/-- Four-step recurrence `𝔭₃'(m + 4) = 𝔭₃'(m) + m + 5` for natural numbers `m : ℕ`. -/
theorem compThreeModFour_add_four_natCast (m : ℕ) :
    compThreeModFour ((m + 4 : ℕ) : ℤ) = compThreeModFour m + m + 5 := by
  have s1 := compThreeModFour_succ m
  have s2 := compThreeModFour_succ (m + 1)
  have s3 := compThreeModFour_succ (m + 2)
  have s4 := compThreeModFour_succ (m + 3)
  rw [compTwoModFour_natCast] at s1 s2 s3 s4
  rw [show m + 1 + 1 = m + 2 from rfl] at s2
  rw [show m + 2 + 1 = m + 3 from rfl] at s3
  rw [show m + 3 + 1 = m + 4 from rfl] at s4
  omega

@[simp, grind =]
theorem compThreeModFour_one : compThreeModFour 1 = 2 := by
  have h1 := compThreeModFour_succ 0
  have h2 := compTwoModFour_natCast 1
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, compThreeModFour_zero] at h1 h2; omega

@[simp, grind =]
theorem compThreeModFour_two : compThreeModFour 2 = 3 := by
  have h1 := compThreeModFour_succ 1; have h2 := compTwoModFour_natCast 2
  have hcast : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [Nat.cast_one, show (1 + 1 : ℕ) = 2 from rfl, hcast, compThreeModFour_one] at h1
  rw [hcast] at h2; omega

@[simp, grind =]
theorem compThreeModFour_three : compThreeModFour 3 = 4 := by
  have h1 := compThreeModFour_succ 2; have h2 := compTwoModFour_natCast 3
  have hcast2 : ((2 : ℕ) : ℤ) = 2 := rfl; have hcast3 : ((3 : ℕ) : ℤ) = 3 := rfl
  rw [hcast2, show (2 + 1 : ℕ) = 3 from rfl, hcast3, compThreeModFour_two] at h1
  rw [hcast3] at h2; omega

@[simp, grind =]
theorem compThreeModFour_four : compThreeModFour 4 = 6 := by
  simpa using compThreeModFour_add_four_natCast 0

/-- Extended four-step recurrence `𝔭₃'(n + 4) = 𝔭₃'(n) + n + 5` valid for all `n ≥ -4`. -/
theorem compThreeModFour_add_four_of_ge_neg_four {n : ℤ} (hn : -4 ≤ n) :
    (compThreeModFour (n + 4) : ℤ) = compThreeModFour n + n + 5 := by
  by_cases h0 : n < 0
  · rw [compThreeModFour_of_neg h0]
    have hcases : n = -4 ∨ n = -3 ∨ n = -2 ∨ n = -1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · rw [show (-3 : ℤ) + 4 = 1 by omega, compThreeModFour_one]; omega
    · rw [show (-2 : ℤ) + 4 = 2 by omega, compThreeModFour_two]; omega
    · rw [show (-1 : ℤ) + 4 = 3 by omega, compThreeModFour_three]; omega
  · push Not at h0
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [show ((m : ℤ) + 4) = ((m + 4 : ℕ) : ℤ) by push_cast; ring]
    exact_mod_cast compThreeModFour_add_four_natCast m

/-- Four-step recurrence `𝔭₃'(n + 4) = 𝔭₃'(n) + n + 5` for every integer `n ≥ 0`. -/
theorem compThreeModFour_add_four {n : ℤ} (hn : 0 ≤ n) :
    (compThreeModFour (n + 4) : ℤ) = compThreeModFour n + n + 5 :=
  compThreeModFour_add_four_of_ge_neg_four (by omega)

/-- Closed floor formula `𝔭₃'(n) = (n + 3)^2 / 8` for `n : ℕ`. -/
theorem compThreeModFour_natCast_div (n : ℕ) :
    compThreeModFour n = (n + 3) ^ 2 / 8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 4 with hlt | hge
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rw [compThreeModFour_add_four_natCast m, ih m (by omega)]
      rw [show (m + 4 + 3) ^ 2 = (m + 3) ^ 2 + (m + 5) * 8 by ring,
        Nat.add_mul_div_right _ _ (by decide)]
      omega

/-- Coordinate-swap invariance for `𝔭₂'(n)`: imposing `4 ∣ y` instead of `4 ∣ x` on pairs `(x, y)`
summing to `n` yields the same count `compTwoModFour n`. -/
theorem ncard_compTwoModFour_snd (n : ℤ) :
    {p : ℕ × ℕ | ((p.1 + p.2 : ℕ) : ℤ) = n ∧ 4 ∣ p.2}.ncard = compTwoModFour n := by
  have himg : {p : ℕ × ℕ | ((p.1 + p.2 : ℕ) : ℤ) = n ∧ 4 ∣ p.2} =
      Prod.swap '' compTwoModFourSet n := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_compTwoModFourSet, Prod.exists, Prod.swap,
      Prod.mk.injEq]
    refine ⟨fun ⟨hs, hd⟩ ↦ ⟨y, x, ⟨by omega, hd⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨a, b, ⟨hs, hd⟩, rfl, rfl⟩; exact ⟨by omega, hd⟩
  rw [himg, Set.ncard_image_of_injective _ Prod.swap_injective, compTwoModFour_def]

/-- Coordinate-permutation invariance for `𝔭₃'(n)`: imposing `4 ∣ y` on triples `(x, y, z)`
summing to `n` yields the same count `compThreeModFour n`. -/
theorem ncard_compThreeModFour_snd (n : ℤ) :
    {t : ℕ × ℕ × ℕ | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n ∧ 4 ∣ t.2.1}.ncard =
      compThreeModFour n := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t ↦ (t.2.1, t.1, t.2.2)
  have hinj : Function.Injective f := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    simp only [f, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have himg : {t : ℕ × ℕ × ℕ | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n ∧ 4 ∣ t.2.1} =
      f '' compThreeModFourSet n := by
    ext ⟨x, y, z⟩
    simp only [f, Set.mem_ofPred_eq, Set.mem_image, mem_compThreeModFourSet, Prod.exists,
      Prod.mk.injEq]
    refine ⟨fun ⟨hs, hd⟩ ↦ ⟨y, x, z, ⟨by omega, hd⟩, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨a, b, c, ⟨hs, hd⟩, rfl, rfl, rfl⟩; exact ⟨by omega, hd⟩
  rw [himg, Set.ncard_image_of_injective _ hinj, compThreeModFour_def]

/-- Coordinate-permutation invariance for `𝔭₃'(n)`: imposing `4 ∣ z` on triples `(x, y, z)`
summing to `n` yields the same count `compThreeModFour n`. -/
theorem ncard_compThreeModFour_thd (n : ℤ) :
    {t : ℕ × ℕ × ℕ | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n ∧ 4 ∣ t.2.2}.ncard =
      compThreeModFour n := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t ↦ (t.2.2, t.2.1, t.1)
  have hinj : Function.Injective f := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    simp only [f, Prod.mk.injEq] at h ⊢; exact ⟨h.2.2, h.2.1, h.1⟩
  have himg : {t : ℕ × ℕ × ℕ | ((t.1 + t.2.1 + t.2.2 : ℕ) : ℤ) = n ∧ 4 ∣ t.2.2} =
      f '' compThreeModFourSet n := by
    ext ⟨x, y, z⟩
    simp only [f, Set.mem_ofPred_eq, Set.mem_image, mem_compThreeModFourSet, Prod.exists,
      Prod.mk.injEq]
    refine ⟨fun ⟨hs, hd⟩ ↦ ⟨z, y, x, ⟨by omega, hd⟩, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨a, b, c, ⟨hs, hd⟩, rfl, rfl, rfl⟩; exact ⟨by omega, hd⟩
  rw [himg, Set.ncard_image_of_injective _ hinj, compThreeModFour_def]

end Papers.arxiv_1903_01398

end
