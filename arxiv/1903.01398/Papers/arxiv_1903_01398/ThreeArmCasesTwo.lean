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

public import Papers.arxiv_1903_01398.CompositionCounts
public import Papers.arxiv_1903_01398.ThreeArmCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residue-Class Decomposition and Smooth Count for $\mathcal{P}_{3,n}$ (Part II)

Modulo-$4$ residue-class bijections for $k \equiv 3, 0 \pmod 4$, combined composition sum, base
evaluations $n = 1, \dots, 5$, and closed quadratic formulas for the smooth parameter set of
$\mathcal{P}_{3,n}$, corresponding to
`wagner-glass-2-20-19.tex`, `arXiv:1903.01398v1`, Section 5.

## Main declarations

- **Residue-class cardinalities ($k \equiv 3, 0 \pmod 4$) and combined count**:
  - `Papers.arxiv_1903_01398.ncard_p3Res_3_1`, ...,
    `Papers.arxiv_1903_01398.ncard_p3Res_0_0`,
    `Papers.arxiv_1903_01398.ncard_p3SmoothParamSet`.
- **Base values and closed polynomial formulas**:
  - `Papers.arxiv_1903_01398.ncard_p3SmoothParamSet_one`,
    `Papers.arxiv_1903_01398.ncard_p3SmoothParamSet_two`,
    `Papers.arxiv_1903_01398.ncard_p3SmoothParamSet_three`,
    `Papers.arxiv_1903_01398.ncard_p3SmoothParamSet_four`,
    `Papers.arxiv_1903_01398.ncard_p3SmoothParamSet_five`,
    `Papers.arxiv_1903_01398.four_mul_ncard_p3SmoothParamSet`.

## Source correspondence

- Section 5 (`wagner-glass-2-20-19.tex`, `lines 582–693`):
  - Table 2 (`lines 582–613`, `k \equiv 3, 0 \pmod 4`):
    `Papers.arxiv_1903_01398.ncard_p3Res_3_*`, `Papers.arxiv_1903_01398.ncard_p3Res_0_*`.
  - Combined composition sum (`lines 663–668`): `Papers.arxiv_1903_01398.ncard_p3SmoothParamSet`.
  - Theorem 5.3 (`lines 648–693`):
    `Papers.arxiv_1903_01398.ncard_p3SmoothParamSet_one`–`five` and
    `Papers.arxiv_1903_01398.four_mul_ncard_p3SmoothParamSet`.

## Formalization notes

In `arXiv:1903.01398v1`, Section 5:
- Table 2 (`lines 605, 607`) lists `(k, t) \equiv (0, 2)` as `\p'(n-6)` and
  `(k, t) \equiv (0, 3)` as `\p'(n-8)` (omitting the `t = 2` boundary `\pp'(n-5)` and `t = 3`
  boundary `\pp'(n-7)`). The exact counts are `\p'(n-7) + \pp'(n-5)` and `\p'(n-9) + \pp'(n-7)`,
  respectively, shifting the `n \equiv 1, 3 \pmod 4` quadratic constant terms in Theorem 5.3
  (`lines 651, 653`) from `205/4` and `209/4` to `209/4` and `213/4`, and shifting `n = 5` in
  Table 3 (`line 706`) from `165` to `166`.
- Minor table typos in `arXiv:1903.01398v1` (`lines 584, 601, 607, 609`): `k=3` for `t=2`, `t=1`
  for `t=0`, `t=1` for `t=3`, and `n-4`/`t=1` for `n-6`/`t=0`.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Modulo-4 counting bridges for `(k, t)` classes -/

private lemma ncard_eq_compTwoModFour {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} {f : ℕ × ℕ → ℕ × ℕ × ℕ}
    (hinjOn : Set.InjOn f (compTwoModFourSet m))
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔
      ∃ x y : ℕ, 4 ∣ x ∧ f (x, y) = (k, l, t) ∧ ((x + y : ℕ) : ℤ) = m) :
    S.ncard = compTwoModFour m := by
  have himg : S = f '' compTwoModFourSet m := by
    ext ⟨k, l, t⟩
    simp only [Set.mem_image, mem_compTwoModFourSet, Prod.exists]
    rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, hd, hf, hs⟩; exact ⟨x, y, ⟨hs, hd⟩, hf⟩
    · rintro ⟨x, y, ⟨hs, hd⟩, hf⟩; exact ⟨x, y, hd, hf, hs⟩
  rw [himg, hinjOn.ncard_image, compTwoModFour_def]

private lemma ncard_eq_compTwoModFour_snd_const {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} (b₁ l₀ b₃ : ℕ)
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔
      l = l₀ ∧ ∃ x z : ℕ, k = 4 * x + b₁ ∧ t = z + b₃ ∧ ((x + 4 * z : ℕ) : ℤ) = m) :
    S.ncard = compTwoModFour m := by
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun u ↦ (4 * u.2 + b₁, l₀, u.1 / 4 + b₃)
  refine ncard_eq_compTwoModFour (f := f) ?_ ?_
  · rintro ⟨w₁, x₁⟩ hw₁ ⟨w₂, x₂⟩ hw₂ h
    simp only [mem_compTwoModFourSet] at hw₁ hw₂
    simp only [f, Prod.mk.injEq] at h ⊢
    have hw : w₁ = w₂ := by obtain ⟨q₁, rfl⟩ := hw₁.2; obtain ⟨q₂, rfl⟩ := hw₂.2; omega
    exact ⟨hw, by omega⟩
  · intro k l t; rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, x, z, rfl, rfl, hs⟩
      refine ⟨4 * z, x, ⟨z, rfl⟩, ?_, by omega⟩
      simp only [f, Prod.mk.injEq, true_and]; omega
    · rintro ⟨w, x, ⟨q, rfl⟩, heq, hs⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, x, q, rfl, by omega, by omega⟩

private lemma ncard_eq_compTwoModFour_thd_const {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} (b₁ b₂ t₀ : ℕ)
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔
      t = t₀ ∧ ∃ x y : ℕ, k = 4 * x + b₁ ∧ l = y + b₂ ∧ ((x + 4 * y : ℕ) : ℤ) = m) :
    S.ncard = compTwoModFour m := by
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun u ↦ (4 * u.2 + b₁, u.1 / 4 + b₂, t₀)
  refine ncard_eq_compTwoModFour (f := f) ?_ ?_
  · rintro ⟨w₁, x₁⟩ hw₁ ⟨w₂, x₂⟩ hw₂ h
    simp only [mem_compTwoModFourSet] at hw₁ hw₂
    simp only [f, Prod.mk.injEq] at h ⊢
    have hw : w₁ = w₂ := by obtain ⟨q₁, rfl⟩ := hw₁.2; obtain ⟨q₂, rfl⟩ := hw₂.2; omega
    exact ⟨hw, by omega⟩
  · intro k l t; rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, x, y, rfl, rfl, hs⟩
      refine ⟨4 * y, x, ⟨y, rfl⟩, ?_, by omega⟩
      simp only [f, Prod.mk.injEq, true_and, and_true]; omega
    · rintro ⟨w, x, ⟨q, rfl⟩, heq, hs⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, x, q, rfl, by omega, by omega⟩

/-! ### Modulo-4 residue classes with `k ≡ 3, 0 (mod 4)` -/

/-- Class `(3, 1, all)`: cardinality `compThree (n - 4)`. -/
theorem ncard_p3Res_3_1 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 1}.ncard =
      compThree ((n : ℤ) - 4) := by
  refine ncard_eq_compThree_step 4 4 1 3 5 2 (by decide) (by decide) (by decide) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 5) / 4, t - 2, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
      show l - 3 = 4 * ((l - 5) / 4) + 2 by omega, mcfLen_four_t_mod2 _ (by omega)] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega),
      show 4 * y + 5 - 3 = 4 * y + 2 by omega, mcfLen_four_t_mod2 _ (by omega)]; omega

/-- Class `(3, 2, 1)`: cardinality `compThree (n - 5) + compTwo (n - 3)`. -/
theorem ncard_p3Res_3_2_1 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 1}.ncard =
      compThree ((n : ℤ) - 5) + compTwo ((n : ℤ) - 3) := by
  let S := {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 1}
  have hS : S.Finite := (finite_p3SmoothParamSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hS (fun p ↦ p.2.1 ≠ 2)]
  have hge : {p ∈ S | p.2.1 ≠ 2}.ncard = compThree ((n : ℤ) - 5) := by
    refine ncard_eq_compThree (b₁ := 3) (b₂ := 6) (b₃ := 5) fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨k / 4, (l - 6) / 4, (t - 5) / 4, by omega, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
        show l - 3 = 4 * ((l - 6) / 4) + 3 by omega, mcfLen_four_t_mod3_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 5) / 4) + 2 by omega, mcfLen_four_mul_add_two] at hm; omega
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega), show 4 * y + 6 - 3 = 4 * y + 3 by omega,
        mcfLen_four_t_mod3_ge3 _ (by omega), show 4 * z + 5 - 3 = 4 * z + 2 by omega,
        mcfLen_four_mul_add_two]; omega
  have heq : {p ∈ S | ¬ p.2.1 ≠ 2}.ncard = compTwo ((n : ℤ) - 3) := by
    refine ncard_eq_compTwo_snd_const 3 2 5 fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, k / 4, (t - 5) / 4, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, show l = 2 by omega,
        mcfLen_p3_mod3_two_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 5) / 4) + 2 by omega, mcfLen_four_mul_add_two] at hm
      omega
    · rintro ⟨rfl, x, z, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod3_two_ge3 _ (by omega), show 4 * z + 5 - 3 = 4 * z + 2 by omega,
        mcfLen_four_mul_add_two]
      omega
  rw [hge, heq]

/-- Class `(3, 2, 2)`: cardinality
`compThree (n - 7) + 2 * compTwo (n - 5) + (if 3 ≤ n then 1 else 0)`. -/
theorem ncard_p3Res_3_2_2 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 2}.ncard =
      compThree ((n : ℤ) - 7) + 2 * compTwo ((n : ℤ) - 5) + (if 3 ≤ n then 1 else 0) := by
  let S := {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 2}
  have hS : S.Finite := (finite_p3SmoothParamSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hS (fun p ↦ p.2.1 ≠ 2)]
  let S₁ := {p ∈ S | p.2.1 ≠ 2}; let S₂ := {p ∈ S | ¬ p.2.1 ≠ 2}
  have hS₁ : S₁.Finite := hS.subset fun _ h ↦ h.1
  have hS₂ : S₂.Finite := hS.subset fun _ h ↦ h.1
  rw [ncard_split_pred hS₁ (fun p ↦ p.2.2 ≠ 2), ncard_split_pred hS₂ (fun p ↦ p.2.2 ≠ 2)]
  have h11 : {p ∈ S₁ | p.2.2 ≠ 2}.ncard = compThree ((n : ℤ) - 7) := by
    refine ncard_eq_compThree (b₁ := 3) (b₂ := 6) (b₃ := 6) fun k l t ↦ ?_
    simp only [S₁, S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hl2⟩, ht2⟩ ↦ ?_, ?_⟩
    · refine ⟨k / 4, (l - 6) / 4, (t - 6) / 4, by omega, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
        show l - 3 = 4 * ((l - 6) / 4) + 3 by omega, mcfLen_four_t_mod3_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 6) / 4) + 3 by omega, mcfLen_four_mul_add_three] at hm
      omega
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      refine ⟨⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩,
        by omega⟩
      rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega), show 4 * y + 6 - 3 = 4 * y + 3 by omega,
        mcfLen_four_t_mod3_ge3 _ (by omega), show 4 * z + 6 - 3 = 4 * z + 3 by omega,
        mcfLen_four_mul_add_three]
      omega
  have h12 : {p ∈ S₁ | ¬ p.2.2 ≠ 2}.ncard = compTwo ((n : ℤ) - 5) := by
    refine ncard_eq_compTwo_thd_const 3 6 2 fun k l t ↦ ?_
    simp only [S₁, S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hl2⟩, ht2⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, k / 4, (l - 6) / 4, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, show t = 2 by omega,
        mcfLen_p3_mod3_ge4 _ (by omega) le_rfl,
        show l - 3 = 4 * ((l - 6) / 4) + 3 by omega, mcfLen_four_t_mod3_two] at hm
      omega
    · rintro ⟨rfl, x, y, rfl, rfl, hs⟩
      refine ⟨⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩,
        by omega⟩
      rw [mcfLen_p3_mod3_ge4 _ (by omega) le_rfl, show 4 * y + 6 - 3 = 4 * y + 3 by omega,
        mcfLen_four_t_mod3_two]
      omega
  have h21 : {p ∈ S₂ | p.2.2 ≠ 2}.ncard = compTwo ((n : ℤ) - 5) := by
    refine ncard_eq_compTwo_snd_const 3 2 6 fun k l t ↦ ?_
    simp only [S₂, S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hl2⟩, ht2⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, k / 4, (t - 6) / 4, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, show l = 2 by omega,
        mcfLen_p3_mod3_two_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 6) / 4) + 3 by omega, mcfLen_four_mul_add_three] at hm
      omega
    · rintro ⟨rfl, x, z, rfl, rfl, hs⟩
      refine ⟨⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩,
        by omega⟩
      rw [mcfLen_p3_mod3_two_ge3 _ (by omega), show 4 * z + 6 - 3 = 4 * z + 3 by omega,
        mcfLen_four_mul_add_three]
      omega
  have h22 : {p ∈ S₂ | ¬ p.2.2 ≠ 2}.ncard = if 3 ≤ n then 1 else 0 := by
    by_cases hn : 3 ≤ n
    · have hset : {p ∈ S₂ | ¬ p.2.2 ≠ 2} = {(4 * (n - 3) + 3, 2, 2)} := by
        ext ⟨k, l, t⟩
        simp only [S₂, S, Set.mem_ofPred_eq, mem_p3SmoothParamSet, Set.mem_singleton_iff,
          Prod.mk.injEq]
        refine ⟨fun ⟨⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hl2⟩, ht2⟩ ↦ ?_, ?_⟩
        · have hl2' : l = 2 := by omega
          have ht2' : t = 2 := by omega
          subst hl2' ht2'
          rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_two_two] at hm
          exact ⟨by omega, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩
          refine ⟨⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩,
            by omega⟩
          rw [mcfLen_p3_mod3_two_two]; omega
      rw [hset, Set.ncard_singleton]; simp only [hn, ↓reduceIte]
    · have hset : {p ∈ S₂ | ¬ p.2.2 ≠ 2} = ∅ := by
        ext ⟨k, l, t⟩
        simp only [S₂, S, Set.mem_ofPred_eq, mem_p3SmoothParamSet, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hl2⟩, ht2⟩
        have hl2' : l = 2 := by omega
        have ht2' : t = 2 := by omega
        subst hl2' ht2'
        rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_two_two] at hm; omega
      rw [hset, Set.ncard_empty]; simp only [hn, ↓reduceIte]
  rw [h11, h12, h21, h22]; ring

/-- Class `(3, 2, 3)`: cardinality `compThree (n - 4) + compTwo (n - 2)`. -/
theorem ncard_p3Res_3_2_3 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 3}.ncard =
      compThree ((n : ℤ) - 4) + compTwo ((n : ℤ) - 2) := by
  let S := {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 3}
  have hS : S.Finite := (finite_p3SmoothParamSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hS (fun p ↦ p.2.1 ≠ 2)]
  have hge : {p ∈ S | p.2.1 ≠ 2}.ncard = compThree ((n : ℤ) - 4) := by
    refine ncard_eq_compThree (b₁ := 3) (b₂ := 6) (b₃ := 3) fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨k / 4, (l - 6) / 4, (t - 3) / 4, by omega, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
        show l - 3 = 4 * ((l - 6) / 4) + 3 by omega, mcfLen_four_t_mod3_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 3) / 4) by omega, mcfLen_four_mul] at hm; omega
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega), show 4 * y + 6 - 3 = 4 * y + 3 by omega,
        mcfLen_four_t_mod3_ge3 _ (by omega), show 4 * z + 3 - 3 = 4 * z by omega, mcfLen_four_mul]
      omega
  have heq : {p ∈ S | ¬ p.2.1 ≠ 2}.ncard = compTwo ((n : ℤ) - 2) := by
    refine ncard_eq_compTwo_snd_const 3 2 3 fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, k / 4, (t - 3) / 4, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, show l = 2 by omega,
        mcfLen_p3_mod3_two_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 3) / 4) by omega, mcfLen_four_mul] at hm; omega
    · rintro ⟨rfl, x, z, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod3_two_ge3 _ (by omega), show 4 * z + 3 - 3 = 4 * z by omega, mcfLen_four_mul]
      omega
  rw [hge, heq]

/-- Class `(3, 2, 0)`: cardinality `compThree (n - 5) + compTwo (n - 3)`. -/
theorem ncard_p3Res_3_2_0 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 0}.ncard =
      compThree ((n : ℤ) - 5) + compTwo ((n : ℤ) - 3) := by
  let S := {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 0}
  have hS : S.Finite := (finite_p3SmoothParamSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hS (fun p ↦ p.2.1 ≠ 2)]
  have hge : {p ∈ S | p.2.1 ≠ 2}.ncard = compThree ((n : ℤ) - 5) := by
    refine ncard_eq_compThree (b₁ := 3) (b₂ := 6) (b₃ := 4) fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨k / 4, (l - 6) / 4, (t - 4) / 4, by omega, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
        show l - 3 = 4 * ((l - 6) / 4) + 3 by omega, mcfLen_four_t_mod3_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 4) / 4) + 1 by omega, mcfLen_four_mul_add_one] at hm; omega
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega), show 4 * y + 6 - 3 = 4 * y + 3 by omega,
        mcfLen_four_t_mod3_ge3 _ (by omega), show 4 * z + 4 - 3 = 4 * z + 1 by omega,
        mcfLen_four_mul_add_one]; omega
  have heq : {p ∈ S | ¬ p.2.1 ≠ 2}.ncard = compTwo ((n : ℤ) - 3) := by
    refine ncard_eq_compTwo_snd_const 3 2 4 fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, k / 4, (t - 4) / 4, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, show l = 2 by omega,
        mcfLen_p3_mod3_two_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 4) / 4) + 1 by omega, mcfLen_four_mul_add_one] at hm; omega
    · rintro ⟨rfl, x, z, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod3_two_ge3 _ (by omega), show 4 * z + 4 - 3 = 4 * z + 1 by omega,
        mcfLen_four_mul_add_one]; omega
  rw [hge, heq]

/-- Class `(3, 3, all)`: cardinality `compThreeModFour (n - 9) + compTwoModFour (n - 7)`. -/
theorem ncard_p3Res_3_3 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 3}.ncard =
      compThreeModFour ((n : ℤ) - 9) + compTwoModFour ((n : ℤ) - 7) := by
  let S := {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 3}
  have hS : S.Finite := (finite_p3SmoothParamSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hS (fun p ↦ p.2.1 ≠ 3)]
  have hge : {p ∈ S | p.2.1 ≠ 3}.ncard = compThreeModFour ((n : ℤ) - 9) := by
    refine ncard_eq_compThreeModFour_thd (b₁ := 3) (b₂ := 7) fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨k / 4, (l - 7) / 4, t - 2, by omega, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
        show l - 3 = 4 * ((l - 7) / 4) + 4 by omega, mcfLen_four_t_mod0 _ (by omega)] at hm; omega
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega),
        show 4 * y + 7 - 3 = 4 * y + 4 by omega, mcfLen_four_t_mod0 _ (by omega)]; omega
  have heq : {p ∈ S | ¬ p.2.1 ≠ 3}.ncard = compTwoModFour ((n : ℤ) - 7) := by
    refine ncard_eq_compTwoModFour_snd_const 3 3 2 fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, k / 4, t - 2, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 3 by omega, show l = 3 by omega,
        mcfLen_p3_mod3_three _ ht] at hm; omega
    · rintro ⟨rfl, x, q, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod3_three _ (by omega)]; omega
  rw [hge, heq]

/-- Class `(3, 0, 1)`: cardinality `compThree (n - 3)`. -/
theorem ncard_p3Res_3_0_1 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 1}.ncard =
      compThree ((n : ℤ) - 3) := by
  refine ncard_eq_compThree (b₁ := 3) (b₂ := 4) (b₃ := 5) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 4) / 4, (t - 5) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
      show l - 3 = 4 * ((l - 4) / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega),
      show t - 1 = 4 * ((t - 5) / 4 + 1) by omega, mcfLen_four_mul] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega), show 4 * y + 4 - 3 = 4 * y + 1 by omega,
      mcfLen_four_t_mod1 _ (by omega), show 4 * z + 5 - 1 = 4 * (z + 1) by omega, mcfLen_four_mul]
    omega

/-- Class `(3, 0, 2)`: cardinality `compThree (n - 3)`. -/
theorem ncard_p3Res_3_0_2 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 2}.ncard =
      compThree ((n : ℤ) - 3) := by
  refine ncard_eq_compThree (b₁ := 3) (b₂ := 4) (b₃ := 2) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 4) / 4, t / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
      show l - 3 = 4 * ((l - 4) / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega),
      show t - 1 = 4 * (t / 4) + 1 by omega, mcfLen_four_mul_add_one] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega), show 4 * y + 4 - 3 = 4 * y + 1 by omega,
      mcfLen_four_t_mod1 _ (by omega), show 4 * z + 2 - 1 = 4 * z + 1 by omega,
      mcfLen_four_mul_add_one]; omega

/-- Class `(3, 0, 3)`: cardinality `compThree (n - 3)`. -/
theorem ncard_p3Res_3_0_3 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 3}.ncard =
      compThree ((n : ℤ) - 3) := by
  refine ncard_eq_compThree (b₁ := 3) (b₂ := 4) (b₃ := 3) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 4) / 4, t / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
      show l - 3 = 4 * ((l - 4) / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega),
      show t - 1 = 4 * (t / 4) + 2 by omega, mcfLen_four_mul_add_two] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega), show 4 * y + 4 - 3 = 4 * y + 1 by omega,
      mcfLen_four_t_mod1 _ (by omega), show 4 * z + 3 - 1 = 4 * z + 2 by omega,
      mcfLen_four_mul_add_two]; omega

/-- Class `(3, 0, 0)`: cardinality `compThree (n - 5)`. -/
theorem ncard_p3Res_3_0_0 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 3 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 0}.ncard =
      compThree ((n : ℤ) - 5) := by
  refine ncard_eq_compThree (b₁ := 3) (b₂ := 4) (b₃ := 4) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 4) / 4, (t - 4) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p3_mod3_ge4 _ (by omega) ht,
      show l - 3 = 4 * ((l - 4) / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega),
      show t - 1 = 4 * ((t - 4) / 4) + 3 by omega, mcfLen_four_mul_add_three] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod3_ge4 _ (by omega) (by omega), show 4 * y + 4 - 3 = 4 * y + 1 by omega,
      mcfLen_four_t_mod1 _ (by omega), show 4 * z + 4 - 1 = 4 * z + 3 by omega,
      mcfLen_four_mul_add_three]; omega

/-- Class `(0, all, 1)`: cardinality `compThreeModFour (n - 7)`. -/
theorem ncard_p3Res_0_1 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 0 ∧ p.2.2 % 4 = 1}.ncard =
      compThreeModFour ((n : ℤ) - 7) := by
  refine ncard_eq_compThreeModFour_snd (b₃ := 5) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨(k - 4) / 4, l - 2, (t - 5) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * ((k - 4) / 4) + 4 by omega, show l = (l - 2) + 2 by omega,
      mcfLen_p3_mod0_ge4 _ _ (by omega), show t - 4 = 4 * ((t - 5) / 4) + 1 by omega,
      mcfLen_four_mul_add_one] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [mcfLen_p3_mod0_ge4 _ _ (by omega), show 4 * z + 5 - 4 = 4 * z + 1 by omega,
      mcfLen_four_mul_add_one]; omega

/-- Class `(0, all, 2)`: cardinality `compThreeModFour (n - 7) + compTwoModFour (n - 5)`. -/
theorem ncard_p3Res_0_2 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 0 ∧ p.2.2 % 4 = 2}.ncard =
      compThreeModFour ((n : ℤ) - 7) + compTwoModFour ((n : ℤ) - 5) := by
  let S := {p ∈ p3SmoothParamSet n | p.1 % 4 = 0 ∧ p.2.2 % 4 = 2}
  have hS : S.Finite := (finite_p3SmoothParamSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hS (fun p ↦ p.2.2 ≠ 2)]
  have hge : {p ∈ S | p.2.2 ≠ 2}.ncard = compThreeModFour ((n : ℤ) - 7) := by
    refine ncard_eq_compThreeModFour_snd (b₃ := 6) fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨(k - 4) / 4, l - 2, (t - 6) / 4, by omega, by omega, by omega, ?_⟩
      rw [show k = 4 * ((k - 4) / 4) + 4 by omega, show l = (l - 2) + 2 by omega,
        mcfLen_p3_mod0_ge4 _ _ (by omega), show t - 4 = 4 * ((t - 6) / 4) + 2 by omega,
        mcfLen_four_mul_add_two] at hm; omega
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod0_ge4 _ _ (by omega), show 4 * z + 6 - 4 = 4 * z + 2 by omega,
        mcfLen_four_mul_add_two]; omega
  have heq : {p ∈ S | ¬ p.2.2 ≠ 2}.ncard = compTwoModFour ((n : ℤ) - 5) := by
    refine ncard_eq_compTwoModFour_thd_const 4 2 2 fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, (k - 4) / 4, l - 2, by omega, by omega, ?_⟩
      rw [show k = 4 * ((k - 4) / 4) + 4 by omega, show l = (l - 2) + 2 by omega,
        show t = 2 by omega, mcfLen_p3_mod0_two] at hm; omega
    · rintro ⟨rfl, x, q, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod0_two]; omega
  rw [hge, heq]

/-- Class `(0, all, 3)`: cardinality `compThreeModFour (n - 9) + compTwoModFour (n - 7)`. -/
theorem ncard_p3Res_0_3 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 0 ∧ p.2.2 % 4 = 3}.ncard =
      compThreeModFour ((n : ℤ) - 9) + compTwoModFour ((n : ℤ) - 7) := by
  let S := {p ∈ p3SmoothParamSet n | p.1 % 4 = 0 ∧ p.2.2 % 4 = 3}
  have hS : S.Finite := (finite_p3SmoothParamSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hS (fun p ↦ p.2.2 ≠ 3)]
  have hge : {p ∈ S | p.2.2 ≠ 3}.ncard = compThreeModFour ((n : ℤ) - 9) := by
    refine ncard_eq_compThreeModFour_snd (b₃ := 7) fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨(k - 4) / 4, l - 2, (t - 7) / 4, by omega, by omega, by omega, ?_⟩
      rw [show k = 4 * ((k - 4) / 4) + 4 by omega, show l = (l - 2) + 2 by omega,
        mcfLen_p3_mod0_ge4 _ _ (by omega), show t - 4 = 4 * ((t - 7) / 4) + 3 by omega,
        mcfLen_four_mul_add_three] at hm; omega
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod0_ge4 _ _ (by omega), show 4 * z + 7 - 4 = 4 * z + 3 by omega,
        mcfLen_four_mul_add_three]; omega
  have heq : {p ∈ S | ¬ p.2.2 ≠ 3}.ncard = compTwoModFour ((n : ℤ) - 7) := by
    refine ncard_eq_compTwoModFour_thd_const 4 2 3 fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, (k - 4) / 4, l - 2, by omega, by omega, ?_⟩
      rw [show k = 4 * ((k - 4) / 4) + 4 by omega, show l = (l - 2) + 2 by omega,
        show t = 3 by omega, mcfLen_p3_mod0_three] at hm; omega
    · rintro ⟨rfl, x, q, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod0_three]; omega
  rw [hge, heq]

/-- Class `(0, all, 0)`: cardinality `compThreeModFour (n - 6)`. -/
theorem ncard_p3Res_0_0 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 0 ∧ p.2.2 % 4 = 0}.ncard =
      compThreeModFour ((n : ℤ) - 6) := by
  refine ncard_eq_compThreeModFour_snd (b₃ := 4) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨(k - 4) / 4, l - 2, (t - 4) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * ((k - 4) / 4) + 4 by omega, show l = (l - 2) + 2 by omega,
      mcfLen_p3_mod0_ge4 _ _ (by omega), show t - 4 = 4 * ((t - 4) / 4) by omega,
      mcfLen_four_mul] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [mcfLen_p3_mod0_ge4 _ _ (by omega), show 4 * z + 4 - 4 = 4 * z by omega,
      mcfLen_four_mul]; omega

/-! ### Combined cardinality, base evaluations, and closed quadratic formulas -/

/-- Exact combined cardinality formula for `p3SmoothParamSet n` across all `n : ℕ`. -/
theorem ncard_p3SmoothParamSet (n : ℕ) :
    (p3SmoothParamSet n).ncard =
      4 * compThree ((n : ℤ) - 1) + 4 * compThree ((n : ℤ) - 2) +
        6 * compThree ((n : ℤ) - 3) + 3 * compThree ((n : ℤ) - 4) +
        4 * compThree ((n : ℤ) - 5) + compThree ((n : ℤ) - 7) +
        compThreeModFour ((n : ℤ) - 6) + 3 * compThreeModFour ((n : ℤ) - 7) +
        2 * compThreeModFour ((n : ℤ) - 9) + compTwo ((n : ℤ) - 2) +
        3 * compTwo ((n : ℤ) - 3) + 2 * compTwo ((n : ℤ) - 5) +
        compTwoModFour ((n : ℤ) - 5) + 2 * compTwoModFour ((n : ℤ) - 7) +
        (if 3 ≤ n then 1 else 0) := by
  have hS := finite_p3SmoothParamSet n
  have hsub1 (P : ℕ × ℕ × ℕ → Prop) : {x ∈ p3SmoothParamSet n | P x}.Finite :=
    hS.subset fun _ h ↦ h.1
  have hsub2 (P Q : ℕ × ℕ × ℕ → Prop) : {x ∈ {y ∈ p3SmoothParamSet n | P y} | Q x}.Finite :=
    (hsub1 P).subset fun _ h ↦ h.1
  have hmod (f : ℕ × ℕ × ℕ → ℕ) (S : Set (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) (_ : x ∈ S) :
      f x % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [ncard_split_mod_four hS (fun p ↦ p.1 % 4) (hmod _ _)]
  have hk1 := ncard_split_mod_four (hsub1 fun p ↦ p.1 % 4 = 1) (fun p ↦ p.2.1 % 4) (hmod _ _)
  have hk12 := ncard_split_mod_four
    (hsub2 (fun p ↦ p.1 % 4 = 1) (fun p ↦ p.2.1 % 4 = 2)) (fun p ↦ p.2.2 % 4) (hmod _ _)
  have hk10 := ncard_split_mod_four
    (hsub2 (fun p ↦ p.1 % 4 = 1) (fun p ↦ p.2.1 % 4 = 0)) (fun p ↦ p.2.2 % 4) (hmod _ _)
  have hk2 := ncard_split_mod_four (hsub1 fun p ↦ p.1 % 4 = 2) (fun p ↦ p.2.2 % 4) (hmod _ _)
  have hk3 := ncard_split_mod_four (hsub1 fun p ↦ p.1 % 4 = 3) (fun p ↦ p.2.1 % 4) (hmod _ _)
  have hk32 := ncard_split_mod_four
    (hsub2 (fun p ↦ p.1 % 4 = 3) (fun p ↦ p.2.1 % 4 = 2)) (fun p ↦ p.2.2 % 4) (hmod _ _)
  have hk30 := ncard_split_mod_four
    (hsub2 (fun p ↦ p.1 % 4 = 3) (fun p ↦ p.2.1 % 4 = 0)) (fun p ↦ p.2.2 % 4) (hmod _ _)
  have hk0 := ncard_split_mod_four (hsub1 fun p ↦ p.1 % 4 = 0) (fun p ↦ p.2.2 % 4) (hmod _ _)
  simp only [Set.mem_ofPred_eq, and_assoc] at hk1 hk12 hk10 hk2 hk3 hk32 hk30 hk0
  rw [hk12] at hk1; rw [hk10] at hk1; rw [hk32] at hk3; rw [hk30] at hk3
  rw [hk1, hk2, hk3, hk0]
  rw [ncard_p3Res_1_1, ncard_p3Res_1_2_1, ncard_p3Res_1_2_2, ncard_p3Res_1_2_3,
    ncard_p3Res_1_2_0, ncard_p3Res_1_3, ncard_p3Res_1_0_1, ncard_p3Res_1_0_2,
    ncard_p3Res_1_0_3, ncard_p3Res_1_0_0, ncard_p3Res_2_1, ncard_p3Res_2_2,
    ncard_p3Res_2_3, ncard_p3Res_2_0, ncard_p3Res_3_1, ncard_p3Res_3_2_1,
    ncard_p3Res_3_2_2, ncard_p3Res_3_2_3, ncard_p3Res_3_2_0, ncard_p3Res_3_3,
    ncard_p3Res_3_0_1, ncard_p3Res_3_0_2, ncard_p3Res_3_0_3, ncard_p3Res_3_0_0,
    ncard_p3Res_0_1, ncard_p3Res_0_2, ncard_p3Res_0_3, ncard_p3Res_0_0]
  ring

private lemma compThree_eval (m : ℕ) : compThree m = (m + 2) * (m + 1) / 2 := by
  have h := two_mul_compThree_natCast m; omega

private lemma compTwo_eval (m : ℕ) : compTwo m = m + 1 := compTwo_natCast_eq m

private lemma compTwoModFour_eval (m : ℕ) : compTwoModFour m = (m + 4) / 4 :=
  compTwoModFour_natCast m

/-- Base value `(p3SmoothParamSet 1).ncard = 4`. -/
theorem ncard_p3SmoothParamSet_one : (p3SmoothParamSet 1).ncard = 4 := by
  rw [ncard_p3SmoothParamSet]
  norm_num
  simp only [compThree_of_neg (by decide : (-1 : ℤ) < 0),
    compThree_of_neg (by decide : (-2 : ℤ) < 0), compThree_of_neg (by decide : (-3 : ℤ) < 0),
    compThree_of_neg (by decide : (-4 : ℤ) < 0), compThree_of_neg (by decide : (-6 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-5 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-6 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-8 : ℤ) < 0),
    compTwo_of_neg (by decide : (-1 : ℤ) < 0), compTwo_of_neg (by decide : (-2 : ℤ) < 0),
    compTwo_of_neg (by decide : (-4 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-4 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-6 : ℤ) < 0)]

/-- Base value `(p3SmoothParamSet 2).ncard = 17`. -/
theorem ncard_p3SmoothParamSet_two : (p3SmoothParamSet 2).ncard = 17 := by
  rw [ncard_p3SmoothParamSet]
  norm_num
  rw [show compThree 1 = 3 from by simpa using compThree_eval 1,
    show compTwo 0 = 1 from by simpa using compTwo_eval 0]
  simp only [compThree_of_neg (by decide : (-1 : ℤ) < 0),
    compThree_of_neg (by decide : (-2 : ℤ) < 0), compThree_of_neg (by decide : (-3 : ℤ) < 0),
    compThree_of_neg (by decide : (-5 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-4 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-5 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-7 : ℤ) < 0),
    compTwo_of_neg (by decide : (-1 : ℤ) < 0), compTwo_of_neg (by decide : (-3 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-3 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-5 : ℤ) < 0)]

/-- Base value `(p3SmoothParamSet 3).ncard = 48`. -/
theorem ncard_p3SmoothParamSet_three : (p3SmoothParamSet 3).ncard = 48 := by
  rw [ncard_p3SmoothParamSet]
  norm_num
  rw [show compThree 2 = 6 from by simpa using compThree_eval 2,
    show compThree 1 = 3 from by simpa using compThree_eval 1,
    show compTwo 1 = 2 from by simpa using compTwo_eval 1,
    show compTwo 0 = 1 from by simpa using compTwo_eval 0]
  simp only [compThree_of_neg (by decide : (-1 : ℤ) < 0),
    compThree_of_neg (by decide : (-2 : ℤ) < 0), compThree_of_neg (by decide : (-4 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-3 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-4 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-6 : ℤ) < 0),
    compTwo_of_neg (by decide : (-2 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-2 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-4 : ℤ) < 0)]

/-- Base value `(p3SmoothParamSet 4).ncard = 95`. -/
theorem ncard_p3SmoothParamSet_four : (p3SmoothParamSet 4).ncard = 95 := by
  rw [ncard_p3SmoothParamSet]
  norm_num
  rw [show compThree 3 = 10 from by simpa using compThree_eval 3,
    show compThree 2 = 6 from by simpa using compThree_eval 2,
    show compThree 1 = 3 from by simpa using compThree_eval 1,
    show compTwo 2 = 3 from by simpa using compTwo_eval 2,
    show compTwo 1 = 2 from by simpa using compTwo_eval 1]
  simp only [compThree_of_neg (by decide : (-1 : ℤ) < 0),
    compThree_of_neg (by decide : (-3 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-2 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-3 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-5 : ℤ) < 0),
    compTwo_of_neg (by decide : (-1 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-1 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-3 : ℤ) < 0)]

private noncomputable def p3ModFourPart (n : ℤ) : ℕ :=
  compThreeModFour (n - 6) + 3 * compThreeModFour (n - 7) + 2 * compThreeModFour (n - 9) +
    compTwoModFour (n - 5) + 2 * compTwoModFour (n - 7)

private lemma p3ModFourPart_step {n : ℤ} (hn : 5 ≤ n) :
    (p3ModFourPart (n + 4) : ℤ) = p3ModFourPart n + 6 * n - 12 := by
  simp only [p3ModFourPart]
  have h1 := compThreeModFour_add_four_of_ge_neg_four (by omega : -4 ≤ n - 6)
  have h2 := compThreeModFour_add_four_of_ge_neg_four (by omega : -4 ≤ n - 7)
  have h3 := compThreeModFour_add_four_of_ge_neg_four (by omega : -4 ≤ n - 9)
  have h4 := compTwoModFour_add_four_of_ge_neg_four (by omega : -4 ≤ n - 5)
  have h5 := compTwoModFour_add_four_of_ge_neg_four (by omega : -4 ≤ n - 7)
  push_cast
  rw [show n + 4 - 6 = (n - 6) + 4 by ring, h1,
    show n + 4 - 7 = (n - 7) + 4 by ring, h2,
    show n + 4 - 9 = (n - 9) + 4 by ring, h3,
    show n + 4 - 5 = (n - 5) + 4 by ring, h4, h5]
  push_cast
  ring

private lemma p3ModFourPart_five : p3ModFourPart 5 = 1 := by
  simp only [p3ModFourPart]
  norm_num
  rw [show compTwoModFour 0 = 1 from by simpa using compTwoModFour_eval 0]
  simp [compThreeModFour_of_neg (by decide : (-1 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-2 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-4 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-2 : ℤ) < 0)]

private lemma p3ModFourPart_six : p3ModFourPart 6 = 2 := by
  simp only [p3ModFourPart]
  norm_num
  rw [show compTwoModFour 1 = 1 from by simpa using compTwoModFour_eval 1]
  simp [compThreeModFour_of_neg (by decide : (-1 : ℤ) < 0),
    compThreeModFour_of_neg (by decide : (-3 : ℤ) < 0),
    compTwoModFour_of_neg (by decide : (-1 : ℤ) < 0)]

private lemma p3ModFourPart_seven : p3ModFourPart 7 = 8 := by
  simp only [p3ModFourPart]
  norm_num
  rw [show compTwoModFour 2 = 1 from by simpa using compTwoModFour_eval 2,
    show compTwoModFour 0 = 1 from by simpa using compTwoModFour_eval 0]
  simp [compThreeModFour_of_neg (by decide : (-2 : ℤ) < 0)]

private lemma p3ModFourPart_eight : p3ModFourPart 8 = 12 := by
  simp only [p3ModFourPart]
  norm_num
  rw [show compTwoModFour 3 = 1 from by simpa using compTwoModFour_eval 3,
    show compTwoModFour 1 = 1 from by simpa using compTwoModFour_eval 1]
  simp [compThreeModFour_of_neg (by decide : (-1 : ℤ) < 0)]

private lemma four_mul_p3ModFourPart {n : ℕ} (hn : 5 ≤ n) :
    4 * (p3ModFourPart n : ℤ) =
      3 * (n : ℤ) ^ 2 - 24 * n +
        (if n % 4 = 1 then 49 else if n % 4 = 2 then 44 else if n % 4 = 3 then 53 else 48) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 9 with hlt | hge
    · have hc : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · norm_num [p3ModFourPart_five]
      · norm_num [p3ModFourPart_six]
      · norm_num [p3ModFourPart_seven]
      · norm_num [p3ModFourPart_eight]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hm5 : 5 ≤ m := by omega
      have hs := p3ModFourPart_step (show (5 : ℤ) ≤ m by exact_mod_cast hm5)
      have ihm := ih m (by omega) hm5
      rw [show ((m + 4 : ℕ) : ℤ) = (m : ℤ) + 4 by push_cast; ring, hs]
      have hmod : (m + 4) % 4 = m % 4 := by omega
      rw [hmod]
      rcases (by omega : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 ∨ m % 4 = 0) with hc | hc | hc | hc
      · simp only [hc, ↓reduceIte] at ihm ⊢; linarith
      · simp only [hc, ↓reduceIte, show ¬ (2 : ℕ) = 1 by decide] at ihm ⊢; linarith
      · simp only [hc, ↓reduceIte, show ¬ (3 : ℕ) = 1 by decide,
          show ¬ (3 : ℕ) = 2 by decide] at ihm ⊢; linarith
      · simp only [hc, ↓reduceIte, show ¬ (0 : ℕ) = 1 by decide,
          show ¬ (0 : ℕ) = 2 by decide, show ¬ (0 : ℕ) = 3 by decide] at ihm ⊢; linarith

private lemma ncard_p3SmoothParamSet_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    (p3SmoothParamSet n : Set (ℕ × ℕ × ℕ)).ncard =
      11 * n ^ 2 - 30 * n + 40 + p3ModFourPart n := by
  have h0 := ncard_p3SmoothParamSet n
  have h1 : (if 3 ≤ n then 1 else 0) = 1 := by simp only [show 3 ≤ n by omega, ↓reduceIte]
  rw [h1] at h0
  have hnat : 30 * n ≤ 11 * n ^ 2 := by nlinarith
  zify [hnat]
  have h3a := two_mul_compThree_of_nonneg (show (0 : ℤ) ≤ n - 1 by omega)
  have h3b := two_mul_compThree_of_nonneg (show (0 : ℤ) ≤ n - 2 by omega)
  have h3c := two_mul_compThree_of_nonneg (show (0 : ℤ) ≤ n - 3 by omega)
  have h3d := two_mul_compThree_of_nonneg (show (0 : ℤ) ≤ n - 4 by omega)
  have h3e := two_mul_compThree_of_nonneg (show (0 : ℤ) ≤ n - 5 by omega)
  have h3f : 2 * (compThree ((n : ℤ) - 7) : ℤ) = ((n : ℤ) - 7 + 2) * ((n : ℤ) - 7 + 1) := by
    by_cases hn7 : 7 ≤ n
    · exact two_mul_compThree_of_nonneg (by omega)
    · have hc : n = 5 ∨ n = 6 := by omega
      rcases hc with rfl | rfl <;>
        simp [compThree_of_neg (by decide : (-2 : ℤ) < 0),
          compThree_of_neg (by decide : (-1 : ℤ) < 0)]
  have h2a := compTwo_of_nonneg (show (0 : ℤ) ≤ n - 2 by omega)
  have h2b := compTwo_of_nonneg (show (0 : ℤ) ≤ n - 3 by omega)
  have h2c := compTwo_of_nonneg (show (0 : ℤ) ≤ n - 5 by omega)
  have h0z : ((p3SmoothParamSet n).ncard : ℤ) = _ := congrArg Nat.cast h0
  push_cast at h0z
  simp only [p3ModFourPart]
  push_cast
  linarith

/-- Repaired evaluation `(p3SmoothParamSet 5).ncard = 166`. -/
theorem ncard_p3SmoothParamSet_five : (p3SmoothParamSet 5).ncard = 166 := by
  simpa [p3ModFourPart_five] using ncard_p3SmoothParamSet_of_ge_five le_rfl

/-- Repaired closed quadratic formulas for `4 * (p3SmoothParamSet n).ncard` for all `n ≥ 5`. -/
theorem four_mul_ncard_p3SmoothParamSet {n : ℕ} (hn : 5 ≤ n) :
    4 * (p3SmoothParamSet n).ncard =
      if n % 4 = 1 then 47 * n ^ 2 - 144 * n + 209
      else if n % 4 = 2 then 47 * n ^ 2 - 144 * n + 204
      else if n % 4 = 3 then 47 * n ^ 2 - 144 * n + 213
      else 47 * n ^ 2 - 144 * n + 208 := by
  have hle : 144 * n ≤ 47 * n ^ 2 := by nlinarith
  have hm := ncard_p3SmoothParamSet_of_ge_five hn
  have h4 := four_mul_p3ModFourPart hn
  have hm' : ((p3SmoothParamSet n).ncard : ℤ) =
      11 * (n : ℤ) ^ 2 - 30 * n + 40 + p3ModFourPart n := by
    have : 30 * n ≤ 11 * n ^ 2 := by nlinarith
    zify [this] at hm; exact hm
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 ∨ n % 4 = 0) with hc | hc | hc | hc
  · simp only [hc, ↓reduceIte] at h4 ⊢
    zify [hle]; linarith
  · simp only [hc, ↓reduceIte, show ¬ (2 : ℕ) = 1 by decide] at h4 ⊢
    zify [hle]; linarith
  · simp only [hc, ↓reduceIte, show ¬ (3 : ℕ) = 1 by decide,
      show ¬ (3 : ℕ) = 2 by decide] at h4 ⊢
    zify [hle]; linarith
  · simp only [hc, ↓reduceIte, show ¬ (0 : ℕ) = 1 by decide,
      show ¬ (0 : ℕ) = 2 by decide, show ¬ (0 : ℕ) = 3 by decide] at h4 ⊢
    zify [hle]; linarith

end Papers.arxiv_1903_01398

end
