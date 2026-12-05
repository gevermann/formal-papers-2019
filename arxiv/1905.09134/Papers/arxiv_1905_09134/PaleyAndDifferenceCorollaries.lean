module

public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import PaperLib.NumberTheory.LegendreSymbol.SarkozyConjecture
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Papers.arxiv_1905_09134.StepanovSumset

/-!
# Paley Graph Clique Bounds and Additive-Difference Corollaries

This module formalizes the immediate corollaries of the Stepanov-method sumset bound
(`ZMod.card_mul_card_le_add_card_inter_neg` and `ZMod.card_mul_card_le_of_add_pow_eq_one`) from
Hanson and Petridis (2020):

1. **Unique sum representations and prime-order indecomposability**:
   if `p` is prime, `d` properly divides `p - 1`, and `A + B = Z_d(ZMod p)`, then
   `A.card * B.card = d` and the addition map `(a, b) ↦ a + b` is injective on `A ×ˢ B`.
   Consequently, `Z_d(ZMod p)` admits no nontrivial sumset decomposition whenever `d` is prime,
   and Sárközy's conjecture holds unconditionally at every safe prime `p` (where `(p - 1) / 2` is
   prime), witnessed concretely at `p = 11` and `p = 23`.
2. **Zero-included sumset uniqueness**:
   if `A + B = insert 0 (Z_d(ZMod p))`, then `A.card * B.card = d + (B ∩ -A).card` and all nonzero
   sums `a + b` have unique representations `(a, b) ∈ A ×ˢ B`.
3. **Difference-set bound and Paley graph clique number**:
   if `A - A ⊆ Z_d(ZMod p) ∪ {0}`, then `A.card * (A.card - 1) ≤ d`. Specializing to
   `d = (p - 1) / 2` for primes `p ≡ 1 (mod 4)` yields the Paley graph clique bounds
   `C.card * (C.card - 1) ≤ (p - 1) / 2`, `ω(G_p) ≤ (√(2p - 1) + 1) / 2`, and
   `ω(G_p) ≤ √(p / 2) + 1`, together with the tight witness `ω(G_5) ≤ 2` attained by `{0, 1}`.
4. **Restricted difference sets `A.offDiagSub = Z_d(ZMod p)`**:
   if `A.offDiagSub = Z_d(ZMod p)` for a proper divisor `d` of `p - 1`, then
   `A.card * (A.card - 1) = d`, `d` is even, and all off-diagonal differences `a - a'` are
   distinct. For `d = (p - 1) / 2` with `2 < p`, this forces `2 * p = n ^ 2 + 1` for an odd
   integer `n`, so the counting function of such primes up to `x` is `≤ √(2⌊x⌋) + 2` and hence
   `o(π(⌊x⌋))` as `x → ∞`, with positive witness `p = 5` and negative witness `p = 7`.

## Main declarations

All declarations below reside inside `namespace Papers.arxiv_1905_09134`:

- `Finset.offDiagSub`, `Finset.offDiagSub_def`, `Finset.mem_offDiagSub`,
  `Finset.offDiagSub_empty`, `Finset.offDiagSub_singleton`, `Finset.offDiagSub_zmod_five_pair`:
  the restricted difference set `{a - a' | a, a' ∈ A, a ≠ a'}` and its basic API.
- `ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity`,
  `ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_nonzeroSquares`,
  `ZMod.not_add_eq_rootsOfUnity_of_prime`,
  `ZMod.not_hasNontrivialSumsetDecomp_rootsOfUnity_of_prime`,
  `ZMod.sarkozyConjectureAt_of_prime_half`, `ZMod.sarkozyConjectureAt_eleven`,
  `ZMod.sarkozyConjectureAt_twentyThree`:
  unique sumset representations for `A + B = Z_d(ZMod p)` (and `nonzeroSquaresFinset (ZMod p)`)
  and unconditional Sárközy's conjecture at safe primes.
- `ZMod.card_mul_card_eq_and_injOn_add_ne_zero_of_add_eq_rootsOfUnity_insert_zero`:
  exact product-cardinality and uniqueness of nonzero sums when `A + B = insert 0 (Z_d(ZMod p))`.
- `ZMod.card_mul_pred_le_of_sub_pow_eq_one_or_zero`,
  `ZMod.card_mul_pred_le_of_sub_subset_rootsOfUnity_union_zero`,
  `ZMod.card_clique_paleyGraph_le`, `ZMod.cliqueNum_paleyGraph_le`,
  `ZMod.cliqueNum_paleyGraph_le_sqrt_div_two_add_one`, `ZMod.cliqueNum_paleyGraph_five_le`:
  difference-set bound and Paley graph clique number estimates.
- `ZMod.card_mul_pred_eq_and_injOn_offDiagSub_of_eq_rootsOfUnity`,
  `ZMod.exists_odd_sq_add_one_eq_two_mul_of_offDiagSub_eq_half`,
  `ZMod.HasRestrictedDiffDecompHalf`, `ZMod.hasRestrictedDiffDecompHalf_def`,
  `ZMod.hasRestrictedDiffDecompHalf_iff`, `ZMod.hasRestrictedDiffDecompHalf_iff_nonzeroSquares`,
  `ZMod.hasRestrictedDiffDecompHalf_five`, `ZMod.not_hasRestrictedDiffDecompHalf_seven`,
  `ZMod.restrictedDiffDecompPrimeCount`, `ZMod.restrictedDiffDecompPrimeCount_def`,
  `ZMod.restrictedDiffDecompPrimeCount_five`,
  `ZMod.restrictedDiffDecompPrimeCount_le_sqrt`,
  `ZMod.offDiagSub_half_badPrimes_isLittleO_primeCounting`:
  restricted difference-set uniqueness, `2 * p = n ^ 2 + 1` characterization, witnesses, and
  zero-density prime asymptotics.

## Source correspondence

Corresponds to Brandon Hanson and Giorgis Petridis,
*Refined Estimates Concerning Sumsets Contained in the Roots of Unity* (arXiv:1905.09134v3),
`main.tex`:
- Abstract (line 130): `ZMod.cliqueNum_paleyGraph_le_sqrt_div_two_add_one`,
  `ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_nonzeroSquares`.
- Corollary 1.3 (lines 198–202):
  `ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity`,
  `ZMod.not_add_eq_rootsOfUnity_of_prime`,
  `ZMod.not_hasNontrivialSumsetDecomp_rootsOfUnity_of_prime`,
  `ZMod.sarkozyConjectureAt_of_prime_half`, `ZMod.sarkozyConjectureAt_eleven`,
  `ZMod.sarkozyConjectureAt_twentyThree`.
- Zero-included sumset remark (line 223):
  `ZMod.card_mul_card_eq_and_injOn_add_ne_zero_of_add_eq_rootsOfUnity_insert_zero`.
- Corollary 1.5 (lines 225–227):
  `ZMod.card_mul_pred_le_of_sub_pow_eq_one_or_zero`,
  `ZMod.card_mul_pred_le_of_sub_subset_rootsOfUnity_union_zero`,
  `ZMod.card_clique_paleyGraph_le`, `ZMod.cliqueNum_paleyGraph_le`,
  `ZMod.cliqueNum_paleyGraph_five_le`.
- Corollary 1.6 (lines 231–235):
  `Finset.offDiagSub`, `ZMod.card_mul_pred_eq_and_injOn_offDiagSub_of_eq_rootsOfUnity`,
  `ZMod.exists_odd_sq_add_one_eq_two_mul_of_offDiagSub_eq_half`,
  `ZMod.HasRestrictedDiffDecompHalf`, `ZMod.restrictedDiffDecompPrimeCount`,
  `ZMod.offDiagSub_half_badPrimes_isLittleO_primeCounting`.
-/

public section

namespace Papers.arxiv_1905_09134

open scoped Asymptotics Pointwise

/-! ### Restricted Difference Sets -/

namespace Finset

section OffDiagSub

/-- The restricted difference set of a finset `A`, consisting of all differences `a - a'` with
`a, a' ∈ A` and `a ≠ a'`. -/
@[expose] def offDiagSub {α : Type*} [Sub α] [DecidableEq α] (A : Finset α) : Finset α :=
  A.offDiag.image (fun x ↦ x.1 - x.2)

/-- Definitional unfolding of `Finset.offDiagSub`. -/
lemma offDiagSub_def {α : Type*} [Sub α] [DecidableEq α] (A : Finset α) :
    offDiagSub A = A.offDiag.image (fun x ↦ x.1 - x.2) :=
  rfl

/-- Membership characterization for `Finset.offDiagSub`. -/
@[simp, grind =]
lemma mem_offDiagSub {α : Type*} [Sub α] [DecidableEq α] {A : Finset α} {x : α} :
    x ∈ offDiagSub A ↔ ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ a - a' = x := by
  simp only [offDiagSub, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, a', ⟨ha, ha', hne⟩, rfl⟩
    exact ⟨a, ha, a', ha', hne, rfl⟩
  · rintro ⟨a, ha, a', ha', hne, rfl⟩
    exact ⟨a, a', ⟨ha, ha', hne⟩, rfl⟩

/-- The restricted difference set of the empty finset is empty. -/
@[simp]
lemma offDiagSub_empty {α : Type*} [Sub α] [DecidableEq α] :
    offDiagSub (∅ : Finset α) = ∅ := by
  ext x
  simp

/-- The restricted difference set of a singleton finset is empty. -/
@[simp]
lemma offDiagSub_singleton {α : Type*} [Sub α] [DecidableEq α] (a : α) :
    offDiagSub ({a} : Finset α) = ∅ := by
  ext x
  simp

/-- Concrete witness in `ZMod 5`: the restricted difference set of `{0, 1}` is `{1, 4}`. -/
theorem offDiagSub_zmod_five_pair :
    offDiagSub ({0, 1} : Finset (ZMod 5)) = ({1, 4} : Finset (ZMod 5)) := by
  decide

end OffDiagSub

end Finset

/-! ### Corollaries of the Stepanov Sumset Bound -/

namespace ZMod

section UniqueSums

private lemma card_rootsOfUnity_zmod_of_dvd {p d : ℕ} [Fact p.Prime] (hd_dvd : d ∣ p - 1) :
    (FiniteField.rootsOfUnityFinset (ZMod p) d).card = d :=
  FiniteField.card_rootsOfUnityFinset_of_dvd (F := ZMod p) (by simpa only [ZMod.card] using hd_dvd)

private lemma pos_of_dvd_prime_sub_one {p d : ℕ} [Fact p.Prime] (hd_dvd : d ∣ p - 1) :
    0 < d := by
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  rcases hd_dvd with ⟨k, hk⟩
  by_contra h0
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
  rw [hd0, zero_mul] at hk
  omega

/-- If `p` is prime, `d` properly divides `p - 1`, and `A + B = Z_d(ZMod p)`, then
`A.card * B.card = d`, the addition map `(a, b) ↦ a + b` is injective on `A ×ˢ B`, and every
element of `Z_d(ZMod p)` has a unique representation as `a + b` with `a ∈ A` and `b ∈ B`. -/
theorem card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1) {A B : Finset (ZMod p)}
    (hAB : A + B = FiniteField.rootsOfUnityFinset (ZMod p) d) :
    A.card * B.card = d ∧
      Set.InjOn (fun x : ZMod p × ZMod p ↦ x.1 + x.2) ((A ×ˢ B : Finset _) : Set _) ∧
      ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : ∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1 := by
    intro a ha b hb
    have hmem : a + b ∈ FiniteField.rootsOfUnityFinset (ZMod p) d := by
      rw [← hAB]
      exact Finset.add_mem_add ha hb
    exact FiniteField.mem_rootsOfUnityFinset_iff.mp hmem
  have hle : A.card * B.card ≤ d := card_mul_card_le_of_add_pow_eq_one hd_dvd hd_lt hsum
  have himg : (A ×ˢ B).image (fun x : ZMod p × ZMod p ↦ x.1 + x.2) = A + B := by
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_add]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩
  have hcard_add : (A + B).card = d := by
    rw [hAB]
    exact card_rootsOfUnity_zmod_of_dvd hd_dvd
  have hcard_img_le : (A + B).card ≤ (A ×ˢ B).card := by
    rw [← himg]
    exact Finset.card_image_le
  have hcard_prod : (A ×ˢ B).card = A.card * B.card := Finset.card_product A B
  have hcard_eq : A.card * B.card = d := le_antisymm hle (by omega)
  have hcard_img_eq :
      ((A ×ˢ B).image (fun x : ZMod p × ZMod p ↦ x.1 + x.2)).card = (A ×ˢ B).card := by
    rw [himg, hcard_add, hcard_prod, hcard_eq]
  have hinj :
      Set.InjOn (fun x : ZMod p × ZMod p ↦ x.1 + x.2) ((A ×ˢ B : Finset _) : Set _) :=
    Finset.injOn_of_card_image_eq hcard_img_eq
  refine ⟨hcard_eq, hinj, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
  have hmem₁ : (a₁, b₁) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨ha₁, hb₁⟩
  have hmem₂ : (a₂, b₂) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨ha₂, hb₂⟩
  exact Prod.mk.inj (hinj (Finset.mem_coe.mpr hmem₁) (Finset.mem_coe.mpr hmem₂) heq)

/-- Co-Sidon property of any additive decomposition of the nonzero quadratic residues in `ZMod p`
for an odd prime `p > 2`: if `A + B = nonzeroSquaresFinset (ZMod p)`, then
`A.card * B.card = (p - 1) / 2` and all sums `a + b` with `(a, b) ∈ A ×ˢ B` are distinct. -/
theorem card_mul_card_eq_and_injOn_add_of_add_eq_nonzeroSquares {p : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) {A B : Finset (ZMod p)}
    (hAB : A + B = FiniteField.nonzeroSquaresFinset (ZMod p)) :
    A.card * B.card = (p - 1) / 2 ∧
      Set.InjOn (fun x : ZMod p × ZMod p ↦ x.1 + x.2) ((A ×ˢ B : Finset _) : Set _) ∧
      ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have heq : FiniteField.nonzeroSquaresFinset (ZMod p) =
      FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2) := by
    simpa only [ZMod.card] using
      FiniteField.nonzeroSquaresFinset_eq_rootsOfUnityFinset_half (F := ZMod p) hchar
  rw [heq] at hAB
  exact card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity ⟨2, by omega⟩ (by omega) hAB

/-- If `p` is prime, `d` is a prime properly dividing `p - 1`, and neither `A` nor `B` is a
singleton (`A.card ≠ 1` and `B.card ≠ 1`), then `A + B ≠ Z_d(ZMod p)`. -/
theorem not_add_eq_rootsOfUnity_of_prime {p d : ℕ} [Fact p.Prime]
    (hd_prime : d.Prime) (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1) {A B : Finset (ZMod p)}
    (hA : A.card ≠ 1) (hB : B.card ≠ 1) :
    A + B ≠ FiniteField.rootsOfUnityFinset (ZMod p) d := by
  intro hAB
  have hprod : A.card * B.card = d :=
    (card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity hd_dvd hd_lt hAB).1
  rcases hd_prime.eq_one_or_self_of_dvd A.card ⟨B.card, hprod.symm⟩ with hA1 | hAd
  · exact hA hA1
  · rw [hAd] at hprod
    have hd_pos : 0 < d := hd_prime.pos
    exact hB (by nlinarith)

/-- If `p` is prime and `d` is a prime properly dividing `p - 1`, then the subgroup
`Z_d(ZMod p)` admits no nontrivial sumset decomposition. -/
theorem not_hasNontrivialSumsetDecomp_rootsOfUnity_of_prime {p d : ℕ} [Fact p.Prime]
    (hd_prime : d.Prime) (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1) :
    ¬ FiniteField.HasNontrivialSumsetDecomp (FiniteField.rootsOfUnityFinset (ZMod p) d) := by
  rw [FiniteField.hasNontrivialSumsetDecomp_iff_finset]
  rintro ⟨A, B, hA, hB, hAB⟩
  exact not_add_eq_rootsOfUnity_of_prime hd_prime hd_dvd hd_lt (by omega) (by omega) hAB

/-- Sárközy's conjecture holds unconditionally at every safe prime `p` (a prime `p` such that
`(p - 1) / 2` is prime). -/
theorem sarkozyConjectureAt_of_prime_half {p : ℕ} [Fact p.Prime]
    (hprime : ((p - 1) / 2).Prime) :
    FiniteField.SarkozyConjectureAt p := by
  have hp : p.Prime := Fact.out
  have hp_ne_two : p ≠ 2 := by
    intro h2
    subst h2
    exact hprime.ne_zero (by norm_num)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp_ne_two)
  have hd_dvd : (p - 1) / 2 ∣ p - 1 := ⟨2, by omega⟩
  have hd_lt : (p - 1) / 2 < p - 1 := by
    have hpos : 0 < (p - 1) / 2 := hprime.pos
    omega
  rw [FiniteField.sarkozyConjectureAt_iff_rootsOfUnity hp_ne_two]
  exact not_hasNontrivialSumsetDecomp_rootsOfUnity_of_prime hprime hd_dvd hd_lt

/-- Unconditional safe-prime witness: Sárközy's conjecture holds at `p = 11` since
`(11 - 1) / 2 = 5` is prime. -/
theorem sarkozyConjectureAt_eleven :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    FiniteField.SarkozyConjectureAt 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact sarkozyConjectureAt_of_prime_half (p := 11) (by decide)

/-- Unconditional safe-prime witness: Sárközy's conjecture holds at `p = 23` since
`(23 - 1) / 2 = 11` is prime. -/
theorem sarkozyConjectureAt_twentyThree :
    have : Fact (Nat.Prime 23) := ⟨by decide⟩
    FiniteField.SarkozyConjectureAt 23 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact sarkozyConjectureAt_of_prime_half (p := 23) (by decide)

end UniqueSums

/-! ### Zero-Included Sumset Uniqueness -/

section ZeroIncludedSumset

/-- If `p` is prime, `d` properly divides `p - 1`, and
`A + B = insert 0 (Z_d(ZMod p))`, then `A.card * B.card = d + (B ∩ -A).card` and all nonzero
sums `a + b` have unique representations `(a, b) ∈ A ×ˢ B`. -/
theorem card_mul_card_eq_and_injOn_add_ne_zero_of_add_eq_rootsOfUnity_insert_zero
    {p d : ℕ} [Fact p.Prime] (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1)
    {A B : Finset (ZMod p)}
    (hAB : A + B = insert 0 (FiniteField.rootsOfUnityFinset (ZMod p) d)) :
    A.card * B.card = d + (B ∩ -A).card ∧
      ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
        a₁ + b₁ ≠ 0 → a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  have hd_pos : 0 < d := pos_of_dvd_prime_sub_one hd_dvd
  have hsum : ∀ a ∈ A, ∀ b ∈ B, (a + b) ^ d = 1 ∨ a + b = 0 := by
    intro a ha b hb
    have hmem : a + b ∈ insert 0 (FiniteField.rootsOfUnityFinset (ZMod p) d) := by
      rw [← hAB]
      exact Finset.add_mem_add ha hb
    rcases Finset.mem_insert.mp hmem with h0 | hz
    · exact Or.inr h0
    · exact Or.inl (FiniteField.mem_rootsOfUnityFinset_iff.mp hz)
  have hle : A.card * B.card ≤ d + (B ∩ -A).card :=
    card_mul_card_le_add_card_inter_neg hd_dvd hd_lt hsum
  set P₀ : Finset (ZMod p × ZMod p) := (A ×ˢ B).filter (fun x ↦ x.1 + x.2 = 0)
  set P₁ : Finset (ZMod p × ZMod p) := (A ×ˢ B).filter (fun x ↦ x.1 + x.2 ≠ 0)
  have hP₀_card : P₀.card = (B ∩ -A).card := by
    refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hx
      simp only [P₀, Finset.mem_filter, Finset.mem_product] at hx
      rw [Finset.mem_inter, Finset.mem_neg']
      refine ⟨hx.1.2, ?_⟩
      have hneg : -b = a := by linear_combination -hx.2
      rw [hneg]
      exact hx.1.1
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hbeq
      simp only [P₀, Finset.mem_filter] at h₁ h₂
      have haeq : a₁ = a₂ := by linear_combination h₁.2 - h₂.2 - hbeq
      exact Prod.ext haeq hbeq
    · intro b hb
      rw [Finset.mem_inter, Finset.mem_neg'] at hb
      refine ⟨(-b, b), ?_, rfl⟩
      simp only [P₀, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hb.2, hb.1⟩, neg_add_cancel b⟩
  have hsplit : P₀.card + P₁.card = A.card * B.card := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := A ×ˢ B) (p := fun x : ZMod p × ZMod p ↦ x.1 + x.2 = 0)
    simpa only [P₀, P₁, Finset.card_product] using hcard
  have hP₁_img : P₁.image (fun x : ZMod p × ZMod p ↦ x.1 + x.2) =
      FiniteField.rootsOfUnityFinset (ZMod p) d := by
    ext z
    simp only [P₁, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hne⟩, rfl⟩
      have hmem : a + b ∈ insert 0 (FiniteField.rootsOfUnityFinset (ZMod p) d) := by
        rw [← hAB]
        exact Finset.add_mem_add ha hb
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    · intro hz
      have hz_ne : z ≠ 0 := FiniteField.ne_zero_of_mem_rootsOfUnityFinset hd_pos.ne' hz
      have hmem : z ∈ A + B := by
        rw [hAB]
        exact Finset.mem_insert_of_mem hz
      rcases Finset.mem_add.mp hmem with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, b, ⟨⟨ha, hb⟩, hz_ne⟩, rfl⟩
  have hd_le_P₁ : d ≤ P₁.card := by
    calc d = (FiniteField.rootsOfUnityFinset (ZMod p) d).card :=
          (card_rootsOfUnity_zmod_of_dvd hd_dvd).symm
      _ = (P₁.image (fun x : ZMod p × ZMod p ↦ x.1 + x.2)).card := by rw [hP₁_img]
      _ ≤ P₁.card := Finset.card_image_le
  have hP₁_eq : P₁.card = d := by omega
  have hcard_eq : A.card * B.card = d + (B ∩ -A).card := by omega
  have hinj : Set.InjOn (fun x : ZMod p × ZMod p ↦ x.1 + x.2) (P₁ : Set _) := by
    refine Finset.injOn_of_card_image_eq ?_
    rw [hP₁_img, card_rootsOfUnity_zmod_of_dvd hd_dvd, hP₁_eq]
  refine ⟨hcard_eq, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne heq ↦ ?_⟩
  have hmem₁ : (a₁, b₁) ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, hb₁⟩, hne⟩
  have hmem₂ : (a₂, b₂) ∈ P₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₂, hb₂⟩, heq ▸ hne⟩
  exact Prod.mk.inj (hinj (Finset.mem_coe.mpr hmem₁) (Finset.mem_coe.mpr hmem₂) heq)

end ZeroIncludedSumset

/-! ### Difference-Set Bound and Paley Graph Clique Number -/

section PaleyCliqueBound

/-- Pointwise difference-set bound: if `p` is prime, `d` properly divides `p - 1`, and
`A ⊆ ZMod p` satisfies `(a₁ - a₂) ^ d = 1 ∨ a₁ - a₂ = 0` for all `a₁, a₂ ∈ A`, then
`A.card * (A.card - 1) ≤ d`. -/
theorem card_mul_pred_le_of_sub_pow_eq_one_or_zero {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1) {A : Finset (ZMod p)}
    (hdiff : ∀ a₁ ∈ A, ∀ a₂ ∈ A, (a₁ - a₂) ^ d = 1 ∨ a₁ - a₂ = 0) :
    A.card * (A.card - 1) ≤ d := by
  have hsum : ∀ a ∈ A, ∀ b ∈ -A, (a + b) ^ d = 1 ∨ a + b = 0 := by
    intro a ha b hb
    rw [Finset.mem_neg'] at hb
    have h := hdiff a ha (-b) hb
    simpa only [sub_neg_eq_add] using h
  have hle := card_mul_card_le_add_card_inter_neg hd_dvd hd_lt hsum
  have hcard_neg : (-A).card = A.card := Finset.card_neg A
  have hinter : (-A ∩ -A).card = A.card := by
    rw [Finset.inter_self, hcard_neg]
  rw [hcard_neg, hinter] at hle
  have hsub : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- Difference-set bound: if `p` is prime, `d` properly divides `p - 1`, and
`A - A ⊆ insert 0 (Z_d(ZMod p))`, then `A.card * (A.card - 1) ≤ d`. -/
theorem card_mul_pred_le_of_sub_subset_rootsOfUnity_union_zero {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1) {A : Finset (ZMod p)}
    (hsub : A - A ⊆ insert 0 (FiniteField.rootsOfUnityFinset (ZMod p) d)) :
    A.card * (A.card - 1) ≤ d := by
  refine card_mul_pred_le_of_sub_pow_eq_one_or_zero hd_dvd hd_lt fun a₁ ha₁ a₂ ha₂ ↦ ?_
  have hmem : a₁ - a₂ ∈ insert 0 (FiniteField.rootsOfUnityFinset (ZMod p) d) :=
    hsub (Finset.sub_mem_sub ha₁ ha₂)
  rcases Finset.mem_insert.mp hmem with h0 | hz
  · exact Or.inr h0
  · exact Or.inl (FiniteField.mem_rootsOfUnityFinset_iff.mp hz)

private lemma real_le_half_sqrt_two_mul_sub_one_add_one {c p : ℕ} (hp : 1 ≤ p)
    (hle : c * (c - 1) ≤ (p - 1) / 2) :
    (c : ℝ) ≤ (Real.sqrt (2 * (p : ℝ) - 1) + 1) / 2 := by
  rcases eq_zero_or_pos c with rfl | hc
  · have hsqrt_nn : 0 ≤ Real.sqrt (2 * (p : ℝ) - 1) := Real.sqrt_nonneg _
    simp only [Nat.cast_zero]
    linarith
  · have h2le : 2 * (c * (c - 1)) ≤ p - 1 := by omega
    have h2c1 : 1 ≤ 2 * c := by omega
    have hsq_eq : (2 * c - 1) ^ 2 = 4 * (c * (c - 1)) + 1 := by
      zify [hc, h2c1]
      ring
    have hsq_le : (2 * c - 1) ^ 2 ≤ 2 * p - 1 := by omega
    have hreal : ((2 * (c : ℝ) - 1) : ℝ) ^ 2 ≤ 2 * (p : ℝ) - 1 := by
      have hcast : (((2 * c - 1) ^ 2 : ℕ) : ℝ) ≤ ((2 * p - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsq_le
      rw [Nat.cast_pow, Nat.cast_sub h2c1, Nat.cast_sub (by omega : 1 ≤ 2 * p)] at hcast
      simpa using hcast
    have hsqrt : 2 * (c : ℝ) - 1 ≤ Real.sqrt (2 * (p : ℝ) - 1) := by
      calc 2 * (c : ℝ) - 1 ≤ |2 * (c : ℝ) - 1| := le_abs_self _
        _ = Real.sqrt ((2 * (c : ℝ) - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (2 * (p : ℝ) - 1) := Real.sqrt_le_sqrt hreal
    linarith

/-- Clique cardinality bound for the Paley graph on `ZMod p` (`p ≡ 1 (mod 4)`): every clique `C`
satisfies `C.card * (C.card - 1) ≤ (p - 1) / 2` and
`(C.card : ℝ) ≤ (Real.sqrt (2 * p - 1) + 1) / 2`. -/
theorem card_clique_paleyGraph_le {p : ℕ} [Fact p.Prime]
    (hp4 : Fintype.card (ZMod p) % 4 = 1) {C : Finset (ZMod p)}
    (hC : (FiniteField.paleyGraph (ZMod p) hp4).IsClique (C : Set (ZMod p))) :
    C.card * (C.card - 1) ≤ (p - 1) / 2 ∧
      (C.card : ℝ) ≤ (Real.sqrt (2 * (p : ℝ) - 1) + 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hp_mod : p % 4 = 1 := by simpa only [ZMod.card] using hp4
  have hchar : ringChar (ZMod p) ≠ 2 := FiniteField.ringChar_ne_two_of_card_mod_four_eq_one hp4
  have hd_dvd : (p - 1) / 2 ∣ p - 1 := ⟨2, by omega⟩
  have hd_lt : (p - 1) / 2 < p - 1 := by
    have : 5 ≤ p := by
      have := hp.two_le
      omega
    omega
  have hdiff : ∀ a₁ ∈ C, ∀ a₂ ∈ C, (a₁ - a₂) ^ ((p - 1) / 2) = 1 ∨ a₁ - a₂ = 0 := by
    intro a₁ ha₁ a₂ ha₂
    by_cases hEq : a₁ = a₂
    · exact Or.inr (sub_eq_zero.mpr hEq)
    · left
      have hadj : (FiniteField.paleyGraph (ZMod p) hp4).Adj a₁ a₂ :=
        hC (Finset.mem_coe.mpr ha₁) (Finset.mem_coe.mpr ha₂) hEq
      have hsq : IsSquare (a₁ - a₂) := ((FiniteField.paleyGraph_adj_iff hp4).mp hadj).2
      have hne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hEq
      have hmem : a₁ - a₂ ∈ FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2) := by
        simpa only [ZMod.card] using
          (FiniteField.mem_rootsOfUnityFinset_half_iff_isSquare (F := ZMod p) hchar).mpr ⟨hne, hsq⟩
      exact FiniteField.mem_rootsOfUnityFinset_iff.mp hmem
  have hnat : C.card * (C.card - 1) ≤ (p - 1) / 2 :=
    card_mul_pred_le_of_sub_pow_eq_one_or_zero hd_dvd hd_lt hdiff
  exact ⟨hnat, real_le_half_sqrt_two_mul_sub_one_add_one hp.one_le hnat⟩

/-- Paley graph clique number bound: for every prime `p ≡ 1 (mod 4)`,
`ω(G_p) ≤ (√(2p - 1) + 1) / 2`. -/
theorem cliqueNum_paleyGraph_le {p : ℕ} [Fact p.Prime]
    (hp4 : Fintype.card (ZMod p) % 4 = 1) :
    ((FiniteField.paleyGraph (ZMod p) hp4).cliqueNum : ℝ) ≤
      (Real.sqrt (2 * (p : ℝ) - 1) + 1) / 2 := by
  obtain ⟨C, hC⟩ := (FiniteField.paleyGraph (ZMod p) hp4).exists_isNClique_cliqueNum
  rw [← hC.card_eq]
  exact (card_clique_paleyGraph_le hp4 hC.isClique).2

/-- Abstract Paley graph clique number bound: for every prime `p ≡ 1 (mod 4)`,
`ω(G_p) ≤ √(p / 2) + 1`. -/
theorem cliqueNum_paleyGraph_le_sqrt_div_two_add_one {p : ℕ} [Fact p.Prime]
    (hp4 : Fintype.card (ZMod p) % 4 = 1) :
    ((FiniteField.paleyGraph (ZMod p) hp4).cliqueNum : ℝ) ≤
      Real.sqrt ((p : ℝ) / 2) + 1 := by
  have hp : p.Prime := Fact.out
  have hsqrt_le : Real.sqrt (2 * (p : ℝ) - 1) / 2 ≤ Real.sqrt ((p : ℝ) / 2) := by
    have hhalf : Real.sqrt (2 * (p : ℝ) - 1) / 2 = Real.sqrt ((2 * (p : ℝ) - 1) / 4) := by
      rw [Real.sqrt_div (by
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
        linarith), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq zero_le_two]
    rw [hhalf]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmain := cliqueNum_paleyGraph_le hp4
  linarith

/-- Concrete tight witness on `ZMod 5`: the Paley graph `G_5` satisfies
`ω(G_5) ≤ (√(2 * 5 - 1) + 1) / 2 = 2`, which is attained by the clique `{0, 1}`. -/
theorem cliqueNum_paleyGraph_five_le :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hp4 : Fintype.card (ZMod 5) % 4 = 1 := by simp
    ((FiniteField.paleyGraph (ZMod 5) hp4).cliqueNum : ℝ) ≤ 2 ∧
      (FiniteField.paleyGraph (ZMod 5) hp4).cliqueNum = 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp4 : Fintype.card (ZMod 5) % 4 = 1 := by simp
  have hle_real : ((FiniteField.paleyGraph (ZMod 5) hp4).cliqueNum : ℝ) ≤ 2 := by
    have h := cliqueNum_paleyGraph_le (p := 5) hp4
    push_cast at h
    have h9 : Real.sqrt (2 * (5 : ℝ) - 1) = 3 := by
      rw [show 2 * (5 : ℝ) - 1 = (3 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    rw [h9] at h
    linarith
  have hle_nat : (FiniteField.paleyGraph (ZMod 5) hp4).cliqueNum ≤ 2 := by
    exact_mod_cast hle_real
  have hge_nat : 2 ≤ (FiniteField.paleyGraph (ZMod 5) hp4).cliqueNum := by
    have hclique := FiniteField.isClique_paleyGraph_zmod_five_pair
    have hcard : ({0, 1} : Finset (ZMod 5)).card = 2 := Finset.card_pair zero_ne_one
    rw [← hcard]
    exact hclique.card_le_cliqueNum
  exact ⟨hle_real, le_antisymm hle_nat hge_nat⟩

end PaleyCliqueBound

/-! ### Restricted Difference Sets and Thin Prime Family -/

section RestrictedDifferenceSet

/-- If `p` is prime, `d` properly divides `p - 1`, and `A.offDiagSub = Z_d(ZMod p)`, then
`A.card * (A.card - 1) = d`, `d` is even, and every off-diagonal difference `a - a'` (`a ≠ a'`)
in `A` is unique. -/
theorem card_mul_pred_eq_and_injOn_offDiagSub_of_eq_rootsOfUnity {p d : ℕ} [Fact p.Prime]
    (hd_dvd : d ∣ p - 1) (hd_lt : d < p - 1) {A : Finset (ZMod p)}
    (hA : Finset.offDiagSub A = FiniteField.rootsOfUnityFinset (ZMod p) d) :
    A.card * (A.card - 1) = d ∧ Even d ∧
      ∀ a₁ ∈ A, ∀ a₁' ∈ A, a₁ ≠ a₁' → ∀ a₂ ∈ A, ∀ a₂' ∈ A, a₂ ≠ a₂' →
        a₁ - a₁' = a₂ - a₂' → a₁ = a₂ ∧ a₁' = a₂' := by
  have hdiff : ∀ a₁ ∈ A, ∀ a₂ ∈ A, (a₁ - a₂) ^ d = 1 ∨ a₁ - a₂ = 0 := by
    intro a₁ ha₁ a₂ ha₂
    by_cases hEq : a₁ = a₂
    · exact Or.inr (sub_eq_zero.mpr hEq)
    · left
      have hmem : a₁ - a₂ ∈ FiniteField.rootsOfUnityFinset (ZMod p) d := by
        rw [← hA, Finset.mem_offDiagSub]
        exact ⟨a₁, ha₁, a₂, ha₂, hEq, rfl⟩
      exact FiniteField.mem_rootsOfUnityFinset_iff.mp hmem
  have hle : A.card * (A.card - 1) ≤ d :=
    card_mul_pred_le_of_sub_pow_eq_one_or_zero hd_dvd hd_lt hdiff
  have hoff_card : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hd_le : d ≤ A.card * (A.card - 1) := by
    calc d = (FiniteField.rootsOfUnityFinset (ZMod p) d).card :=
          (card_rootsOfUnity_zmod_of_dvd hd_dvd).symm
      _ = (Finset.offDiagSub A).card := by rw [hA]
      _ = (A.offDiag.image (fun x : ZMod p × ZMod p ↦ x.1 - x.2)).card := rfl
      _ ≤ A.offDiag.card := Finset.card_image_le
      _ = A.card * (A.card - 1) := hoff_card
  have hcard_eq : A.card * (A.card - 1) = d := le_antisymm hle hd_le
  have heven : Even d := hcard_eq ▸ Nat.even_mul_pred_self A.card
  have hinj :
      Set.InjOn (fun x : ZMod p × ZMod p ↦ x.1 - x.2) (A.offDiag : Set _) := by
    refine Finset.injOn_of_card_image_eq ?_
    calc (A.offDiag.image (fun x : ZMod p × ZMod p ↦ x.1 - x.2)).card
        = (Finset.offDiagSub A).card := rfl
      _ = d := by rw [hA, card_rootsOfUnity_zmod_of_dvd hd_dvd]
      _ = A.offDiag.card := by rw [hoff_card, hcard_eq]
  refine ⟨hcard_eq, heven, fun a₁ ha₁ a₁' ha₁' hne₁ a₂ ha₂ a₂' ha₂' hne₂ heq ↦ ?_⟩
  have hmem₁ : (a₁, a₁') ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha₁, ha₁', hne₁⟩
  have hmem₂ : (a₂, a₂') ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha₂, ha₂', hne₂⟩
  exact Prod.mk.inj (hinj (Finset.mem_coe.mpr hmem₁) (Finset.mem_coe.mpr hmem₂) heq)

/-- If `p > 2` is prime and `A ⊆ ZMod p` satisfies `A.offDiagSub = Z_{(p - 1) / 2}(ZMod p)`,
then `2 * p = n ^ 2 + 1` for an odd natural number `n`. -/
theorem exists_odd_sq_add_one_eq_two_mul_of_offDiagSub_eq_half {p : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) {A : Finset (ZMod p)}
    (hA : Finset.offDiagSub A = FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2)) :
    ∃ n : ℕ, Odd n ∧ 2 * p = n ^ 2 + 1 := by
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hd_dvd : (p - 1) / 2 ∣ p - 1 := ⟨2, by omega⟩
  have hd_lt : (p - 1) / 2 < p - 1 := by omega
  have hcard : A.card * (A.card - 1) = (p - 1) / 2 :=
    (card_mul_pred_eq_and_injOn_offDiagSub_of_eq_rootsOfUnity hd_dvd hd_lt hA).1
  have hA_pos : 1 ≤ A.card := by
    by_contra h0
    have hA0 : A.card = 0 := by omega
    rw [hA0, zero_mul] at hcard
    omega
  refine ⟨2 * A.card - 1, ⟨A.card - 1, by omega⟩, ?_⟩
  have h2p : 2 * p = 4 * (A.card * (A.card - 1)) + 2 := by omega
  have h2A : 1 ≤ 2 * A.card := by omega
  have hsq : (2 * A.card - 1) ^ 2 + 1 = 4 * (A.card * (A.card - 1)) + 2 := by
    zify [hA_pos, h2A]
    ring
  omega

/-- Predicate asserting that `p` is an odd prime (`2 < p`) admitting a subset `A ⊆ ZMod p` whose
restricted difference set `A.offDiagSub` equals the subgroup `Z_{(p - 1) / 2}(ZMod p)`. -/
@[expose] def HasRestrictedDiffDecompHalf (p : ℕ) : Prop :=
  2 < p ∧ ∃ hp : p.Prime,
    have : Fact p.Prime := ⟨hp⟩
    ∃ A : Finset (ZMod p),
      Finset.offDiagSub A = FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2)

/-- Definitional unfolding of `ZMod.HasRestrictedDiffDecompHalf`. -/
lemma hasRestrictedDiffDecompHalf_def (p : ℕ) :
    HasRestrictedDiffDecompHalf p =
      (2 < p ∧ ∃ hp : p.Prime,
        have : Fact p.Prime := ⟨hp⟩
        ∃ A : Finset (ZMod p),
          Finset.offDiagSub A = FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2)) :=
  rfl

/-- Characterization of `ZMod.HasRestrictedDiffDecompHalf` at a prime `p`. -/
@[simp, grind =]
lemma hasRestrictedDiffDecompHalf_iff {p : ℕ} [Fact p.Prime] :
    HasRestrictedDiffDecompHalf p ↔
      2 < p ∧ ∃ A : Finset (ZMod p),
        Finset.offDiagSub A = FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2) := by
  rw [hasRestrictedDiffDecompHalf_def]
  exact ⟨fun ⟨hp2, _, hA⟩ ↦ ⟨hp2, hA⟩, fun ⟨hp2, hA⟩ ↦ ⟨hp2, Fact.out, hA⟩⟩

/-- Equivalence of `ZMod.HasRestrictedDiffDecompHalf` with restricted difference-set decompositions
of `FiniteField.nonzeroSquaresFinset (ZMod p)` for odd primes `p > 2`. -/
theorem hasRestrictedDiffDecompHalf_iff_nonzeroSquares {p : ℕ} [Fact p.Prime] :
    HasRestrictedDiffDecompHalf p ↔
      2 < p ∧ ∃ A : Finset (ZMod p),
        Finset.offDiagSub A = FiniteField.nonzeroSquaresFinset (ZMod p) := by
  rw [hasRestrictedDiffDecompHalf_iff]
  refine and_congr_right fun hp2 ↦ ?_
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have heq : FiniteField.nonzeroSquaresFinset (ZMod p) =
      FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2) := by
    simpa only [ZMod.card] using
      FiniteField.nonzeroSquaresFinset_eq_rootsOfUnityFinset_half (F := ZMod p) hchar
  simp_rw [heq]

private lemma zmod_five_sq_eq_one_iff (z : ZMod 5) :
    z = 1 ∨ z = 4 ↔ z ^ ((5 - 1) / 2) = 1 := by
  revert z
  decide

/-- Positive witness at `p = 5`: taking `A = {0, 1}` gives `A.offDiagSub = {1, 4} = Z_2(ZMod 5)`,
matching `2 * 5 = 3 ^ 2 + 1`. -/
theorem hasRestrictedDiffDecompHalf_five : HasRestrictedDiffDecompHalf 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [hasRestrictedDiffDecompHalf_iff]
  refine ⟨by decide, {0, 1}, ?_⟩
  rw [Finset.offDiagSub_zmod_five_pair]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton, FiniteField.mem_rootsOfUnityFinset_iff]
  exact zmod_five_sq_eq_one_iff z

private lemma not_hasRestrictedDiffDecompHalf_three : ¬ HasRestrictedDiffDecompHalf 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [hasRestrictedDiffDecompHalf_iff]
  rintro ⟨-, A, hA⟩
  obtain ⟨n, -, hn⟩ :=
    exists_odd_sq_add_one_eq_two_mul_of_offDiagSub_eq_half (p := 3) (by decide) hA
  have hn_lt : n < 3 := by nlinarith
  interval_cases n <;> omega

/-- Negative witness at `p = 7`: `2 * 7 = 14` is not of the form `n ^ 2 + 1`, so `p = 7` admits no
restricted difference-set decomposition of `Z_3(ZMod 7)`. -/
theorem not_hasRestrictedDiffDecompHalf_seven : ¬ HasRestrictedDiffDecompHalf 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [hasRestrictedDiffDecompHalf_iff]
  rintro ⟨-, A, hA⟩
  obtain ⟨n, -, hn⟩ :=
    exists_odd_sq_add_one_eq_two_mul_of_offDiagSub_eq_half (p := 7) (by decide) hA
  have hn_lt : n < 4 := by nlinarith
  interval_cases n <;> omega

/-- Number of primes `p ≤ x` satisfying `ZMod.HasRestrictedDiffDecompHalf p`. -/
@[expose] noncomputable def restrictedDiffDecompPrimeCount (x : ℝ) : ℕ := by
  classical
  exact ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ HasRestrictedDiffDecompHalf p).card

/-- Definitional characterization of `ZMod.restrictedDiffDecompPrimeCount`. -/
lemma restrictedDiffDecompPrimeCount_def (x : ℝ) [DecidablePred HasRestrictedDiffDecompHalf] :
    restrictedDiffDecompPrimeCount x =
      ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ HasRestrictedDiffDecompHalf p).card := by
  classical
  simp only [restrictedDiffDecompPrimeCount]
  congr 1
  ext p
  simp

/-- Concrete non-vacuity witness at `x = 5`: among primes `p ≤ 5`, only `p = 5` satisfies
`ZMod.HasRestrictedDiffDecompHalf p`, so `restrictedDiffDecompPrimeCount 5 = 1`. -/
theorem restrictedDiffDecompPrimeCount_five : restrictedDiffDecompPrimeCount 5 = 1 := by
  classical
  rw [restrictedDiffDecompPrimeCount_def, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
  have hset : ((Nat.primesLE 5).filter fun p ↦ HasRestrictedDiffDecompHalf p) = {5} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hp5, hpr⟩, hdecomp⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hp2 : 2 < p := hdecomp.1
      rcases (by omega : p = 3 ∨ p = 4 ∨ p = 5) with rfl | rfl | rfl
      · exact absurd hdecomp not_hasRestrictedDiffDecompHalf_three
      · exact absurd hpr (by decide)
      · rfl
    · subst h
      exact ⟨⟨le_rfl, Nat.prime_five⟩, hasRestrictedDiffDecompHalf_five⟩
  rw [hset, Finset.card_singleton]

/-- Upper bound on the number of primes `p ≤ x` with `ZMod.HasRestrictedDiffDecompHalf p`:
at most `Nat.sqrt (2 * ⌊x⌋₊) + 2`. -/
theorem restrictedDiffDecompPrimeCount_le_sqrt (x : ℝ) :
    restrictedDiffDecompPrimeCount x ≤ Nat.sqrt (2 * ⌊x⌋₊) + 2 := by
  classical
  rw [restrictedDiffDecompPrimeCount_def]
  set S : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter fun p ↦ HasRestrictedDiffDecompHalf p
  have hS : S.card ≤ Nat.sqrt (2 * ⌊x⌋₊) + 1 := by
    have hmaps' : ∀ p ∈ S,
        Nat.sqrt (2 * p - 1) ∈ Finset.range (Nat.sqrt (2 * ⌊x⌋₊) + 1) := by
      intro p hp
      rw [Finset.mem_range]
      have hp_le : p ≤ ⌊x⌋₊ := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
      have hsqrt_le : Nat.sqrt (2 * p - 1) ≤ Nat.sqrt (2 * ⌊x⌋₊) :=
        Nat.sqrt_le_sqrt (by omega)
      omega
    have hinj : Set.InjOn (fun p : ℕ ↦ Nat.sqrt (2 * p - 1)) ((S : Finset ℕ) : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2 with ⟨hp₁_gt, hpr₁, A₁, hA₁⟩
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2 with ⟨hp₂_gt, hpr₂, A₂, hA₂⟩
      have : Fact p₁.Prime := ⟨hpr₁⟩
      have : Fact p₂.Prime := ⟨hpr₂⟩
      obtain ⟨n₁, -, hn₁⟩ := exists_odd_sq_add_one_eq_two_mul_of_offDiagSub_eq_half hp₁_gt hA₁
      obtain ⟨n₂, -, hn₂⟩ := exists_odd_sq_add_one_eq_two_mul_of_offDiagSub_eq_half hp₂_gt hA₂
      have hs₁ : Nat.sqrt (2 * p₁ - 1) = n₁ := by
        rw [show 2 * p₁ - 1 = n₁ * n₁ by rw [← sq]; omega, Nat.sqrt_eq]
      have hs₂ : Nat.sqrt (2 * p₂ - 1) = n₂ := by
        rw [show 2 * p₂ - 1 = n₂ * n₂ by rw [← sq]; omega, Nat.sqrt_eq]
      dsimp only at heq
      have hn_eq : n₁ = n₂ := by rw [← hs₁, ← hs₂, heq]
      rw [hn_eq] at hn₁
      omega
    calc S.card
        ≤ (Finset.range (Nat.sqrt (2 * ⌊x⌋₊) + 1)).card :=
          Finset.card_le_card_of_injOn (fun p ↦ Nat.sqrt (2 * p - 1))
            (fun p hp ↦ Finset.mem_coe.mpr (hmaps' p (Finset.mem_coe.mp hp))) hinj
      _ = Nat.sqrt (2 * ⌊x⌋₊) + 1 := Finset.card_range _
  omega

/-- Almost no prime admits a restricted difference-set decomposition
`A.offDiagSub = Z_{(p - 1) / 2}(ZMod p)`: the counting function of such primes up to `x` is
`o(π(⌊x⌋))` as `x → ∞`. -/
theorem offDiagSub_half_badPrimes_isLittleO_primeCounting :
    (fun x : ℝ ↦ (restrictedDiffDecompPrimeCount x : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
  have hlog : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hsqrt_div : (fun x : ℝ ↦ Real.sqrt (2 * x) + 2) =o[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log x) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hc' : (0 : ℝ) < c / 4 := by linarith
    have hlog_ev := (Asymptotics.isLittleO_iff.mp hlog) hc'
    filter_upwards [hlog_ev, Filter.eventually_ge_atTop (4 : ℝ)] with x hx hx4
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have h2le_sqrt : (2 : ℝ) ≤ Real.sqrt x := by
      rw [show (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ (2 : ℕ)) from (Real.sqrt_sq zero_le_two).symm]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrpow_eq : x ^ ((1 : ℝ) / 2) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogx_pos, hrpow_eq,
      abs_of_pos hsqrt_pos] at hx
    have hlhs_nn : 0 ≤ Real.sqrt (2 * x) + 2 := by positivity
    have hrhs_nn : 0 ≤ x / Real.log x := div_nonneg hx_pos.le hlogx_pos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs_nn, abs_of_nonneg hrhs_nn]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ (2 : ℕ)) from (Real.sqrt_sq zero_le_two).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hbound1 : Real.sqrt (2 * x) + 2 ≤ 4 * Real.sqrt x := by
      rw [Real.sqrt_mul zero_le_two x]
      nlinarith
    have hbound2 : 4 * Real.sqrt x * Real.log x ≤ c * x := by
      have hmul := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ 4 * Real.sqrt x by positivity)
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hlogx_pos]
    exact (mul_le_mul_of_nonneg_right hbound1 hlogx_pos.le).trans hbound2
  have hcount_bigO :
      (fun x : ℝ ↦ (restrictedDiffDecompPrimeCount x : ℝ)) =O[Filter.atTop]
        (fun x : ℝ ↦ Real.sqrt (2 * x) + 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx0
    have hle_nat := restrictedDiffDecompPrimeCount_le_sqrt x
    have hle_real : (restrictedDiffDecompPrimeCount x : ℝ) ≤
        ((Nat.sqrt (2 * ⌊x⌋₊) : ℕ) : ℝ) + 2 := by
      exact_mod_cast hle_nat
    have hsqrt_le : ((Nat.sqrt (2 * ⌊x⌋₊) : ℕ) : ℝ) ≤ Real.sqrt (2 * x) := by
      have hsq_nat : Nat.sqrt (2 * ⌊x⌋₊) ^ 2 ≤ 2 * ⌊x⌋₊ := by
        simpa only [sq] using Nat.sqrt_le (2 * ⌊x⌋₊)
      have hsq_real : ((Nat.sqrt (2 * ⌊x⌋₊) : ℕ) : ℝ) ^ 2 ≤ 2 * x := by
        calc ((Nat.sqrt (2 * ⌊x⌋₊) : ℕ) : ℝ) ^ 2
            ≤ ((2 * ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hsq_nat
          _ = 2 * (⌊x⌋₊ : ℝ) := by push_cast; rfl
          _ ≤ 2 * x := mul_le_mul_of_nonneg_left (Nat.floor_le hx0) zero_le_two
      calc ((Nat.sqrt (2 * ⌊x⌋₊) : ℕ) : ℝ)
          = Real.sqrt (((Nat.sqrt (2 * ⌊x⌋₊) : ℕ) : ℝ) ^ 2) :=
            (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hsq_real
    have hnn_lhs : 0 ≤ (restrictedDiffDecompPrimeCount x : ℝ) := Nat.cast_nonneg _
    have hnn_rhs : 0 ≤ Real.sqrt (2 * x) + 2 := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn_lhs, abs_of_nonneg hnn_rhs, one_mul]
    linarith
  have ho_div_log :
      (fun x : ℝ ↦ (restrictedDiffDecompPrimeCount x : ℝ)) =o[Filter.atTop]
        (fun x : ℝ ↦ x / Real.log x) :=
    hcount_bigO.trans_isLittleO hsqrt_div
  exact ho_div_log.trans_isEquivalent
    ArithmeticFunction.primeCounting_floor_isEquivalent_div_log.symm

end RestrictedDifferenceSet

end ZMod

end Papers.arxiv_1905_09134
