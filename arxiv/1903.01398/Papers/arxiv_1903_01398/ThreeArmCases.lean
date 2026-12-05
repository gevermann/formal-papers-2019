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
public import Papers.arxiv_1903_01398.MinusContinuedFraction
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth Parameter Set and Residue-Class Decomposition for $\mathcal{P}_{3,n}$ (Part I)

Parameter set, coordinate bounds, finiteness, minus-continued-fraction reduction lemmas,
counting bridges, and the $k \equiv 1, 2 \pmod 4$ modulo-$4$ residue-class bijections for
$\mathcal{P}_{3,n}$, corresponding to
`wagner-glass-2-20-19.tex`, `arXiv:1903.01398v1`, Section 5.

## Main declarations

- **Parameter set and finiteness**:
  - `Papers.arxiv_1903_01398.p3SmoothParamSet`,
    `Papers.arxiv_1903_01398.p3SmoothParamSet_def`,
    `Papers.arxiv_1903_01398.mem_p3SmoothParamSet`,
    `Papers.arxiv_1903_01398.p3SmoothParamSet_bounds`,
    `Papers.arxiv_1903_01398.finite_p3SmoothParamSet`.
- **Residue-class cardinalities ($k \equiv 1, 2 \pmod 4$)**:
  - `Papers.arxiv_1903_01398.ncard_p3Res_1_1`, ...,
    `Papers.arxiv_1903_01398.ncard_p3Res_1_0_0`,
    `Papers.arxiv_1903_01398.ncard_p3Res_2_1`, ...,
    `Papers.arxiv_1903_01398.ncard_p3Res_2_0`.

## Source correspondence

- Section 5 (`wagner-glass-2-20-19.tex`, `lines 535–581`, `615–631`):
  - Parameter set `(k, \ell, t)` (`line 535`): `Papers.arxiv_1903_01398.p3SmoothParamSet`.
  - Table 2 (`lines 537–581`, `k \equiv 1, 2 \pmod 4`):
    `Papers.arxiv_1903_01398.ncard_p3Res_1_*`, `Papers.arxiv_1903_01398.ncard_p3Res_2_*`.
  - See `Papers/arxiv_1903_01398/ThreeArmCasesTwo.lean` for `k \equiv 3, 0 \pmod 4`, the combined
    sum `ncard_p3SmoothParamSet`, base values, and `four_mul_ncard_p3SmoothParamSet`.

## Formalization notes

In `arXiv:1903.01398v1`, Section 5, Table 2 (`line 545`) prints `n+9` for `n-7` in class
`(1, 1, all)`; see `Papers/arxiv_1903_01398/ThreeArmCasesTwo.lean` and `README.md`
(`## Formalization Notes`) for the remaining Table 2 and Theorem 5.3 notes.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Smooth parameter set for `P_{3,n}` and auxiliary `mcfLen` lemmas -/

/-- Parameter set of triples `(k, ℓ, t)` indexing smooth arithmetical structures on `P_{3,n}`:
`1 ≤ k`, `2 ≤ ℓ`, `2 ≤ t`, and `mcfLen (4 * (ℓ * t - 1)) (k * (ℓ * t - 1) - t) = n + 1`. -/
def p3SmoothParamSet (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ 2 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧
    mcfLen (4 * (p.2.1 * p.2.2 - 1)) (p.1 * (p.2.1 * p.2.2 - 1) - p.2.2) = n + 1}

theorem p3SmoothParamSet_def (n : ℕ) :
    p3SmoothParamSet n = {p | 1 ≤ p.1 ∧ 2 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧
      mcfLen (4 * (p.2.1 * p.2.2 - 1)) (p.1 * (p.2.1 * p.2.2 - 1) - p.2.2) = n + 1} := by rfl

@[simp, grind =]
theorem mem_p3SmoothParamSet {n : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ p3SmoothParamSet n ↔ 1 ≤ p.1 ∧ 2 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧
      mcfLen (4 * (p.2.1 * p.2.2 - 1)) (p.1 * (p.2.1 * p.2.2 - 1) - p.2.2) = n + 1 := by rfl

theorem mcfLen_four_mul (r : ℕ) : mcfLen 4 (4 * r) = r + 1 := by
  have h := four_mul_mcfLen_four (4 * r)
  have he : mcfEpsFour (4 * r) = 4 := by
    rw [show 4 * r = 4 * r + 0 by ring, mcfEpsFour_four_mul_add, mcfEpsFour_zero]
  omega

theorem mcfLen_four_mul_add_one (r : ℕ) : mcfLen 4 (4 * r + 1) = r + 2 := by
  have h := four_mul_mcfLen_four (4 * r + 1)
  rw [mcfEpsFour_four_mul_add, mcfEpsFour_one] at h; omega

theorem mcfLen_four_mul_add_two (r : ℕ) : mcfLen 4 (4 * r + 2) = r + 2 := by
  have h := four_mul_mcfLen_four (4 * r + 2)
  rw [mcfEpsFour_four_mul_add, mcfEpsFour_two] at h; omega

theorem mcfLen_four_mul_add_three (r : ℕ) : mcfLen 4 (4 * r + 3) = r + 4 := by
  have h := four_mul_mcfLen_four (4 * r + 3)
  rw [mcfEpsFour_four_mul_add, mcfEpsFour_three] at h; omega

theorem mcfLen_four_t_mod1 (y : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    mcfLen (4 * t) ((4 * y + 1) * t - 1) = y + mcfLen 4 (t - 1) := by
  have h0 : (4 * y + 1) * t = y * (4 * t) + t := by ring
  have h1 : (4 * y + 1) * t - 1 = y * (4 * t) + (t - 1) := by omega
  have h2 : 4 * t = 4 + 4 * (t - 1) := by omega
  rw [h1, mcfLen_add_mul_right (by omega : 0 < 4 * t), h2, mcfLen_add_mul_left]

theorem mcfLen_four_t_mod2 (y : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    mcfLen (4 * t) ((4 * y + 2) * t - 1) = y + t + 1 := by
  have h0 : (4 * y + 2) * t = y * (4 * t) + 2 * t := by ring
  have h1 : (4 * y + 2) * t - 1 = y * (4 * t) + (2 * t - 1) := by omega
  have h2 : 4 * t = 2 + 2 * (2 * t - 1) := by omega
  rw [h1, mcfLen_add_mul_right (by omega : 0 < 4 * t), h2, mcfLen_add_mul_left, mcfLen_two]
  omega

theorem mcfLen_four_t_mod3_two (y : ℕ) :
    mcfLen (4 * 2) ((4 * y + 3) * 2 - 1) = y + 4 := by
  have h1 : (4 * y + 3) * 2 - 1 = y * (4 * 2) + 5 := by omega
  rw [h1, mcfLen_add_mul_right (by decide : 0 < 4 * 2), show (4 * 2 : ℕ) = 8 by ring,
    mcfLen_eight_five]

theorem mcfLen_four_t_mod3_ge3 (y : ℕ) {t : ℕ} (ht : 3 ≤ t) :
    mcfLen (4 * t) ((4 * y + 3) * t - 1) = y + 2 + mcfLen 4 (t - 3) := by
  have h0 : (4 * y + 3) * t = y * (4 * t) + 3 * t := by ring
  have h1 : (4 * y + 3) * t - 1 = y * (4 * t) + (3 * t - 1) := by omega
  rw [h1, mcfLen_add_mul_right (by omega : 0 < 4 * t)]
  have hm1 : negMod (4 * t) (3 * t - 1) = 2 * t - 2 :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨2, by omega⟩).symm
  have hm2 : negMod (3 * t - 1) (2 * t - 2) = t - 3 :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨2, by omega⟩).symm
  rw [mcfLen_pos_right (by omega : 0 < 3 * t - 1), hm1,
    mcfLen_pos_right (by omega : 0 < 2 * t - 2), hm2,
    show 2 * t - 2 = 4 + 2 * (t - 3) by omega, mcfLen_add_mul_left]
  omega

theorem mcfLen_four_t_mod0 (y : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    mcfLen (4 * t) ((4 * y + 4) * t - 1) = y + 4 * t := by
  have h0 : (4 * y + 4) * t = y * (4 * t) + 4 * t := by ring
  have h1 : (4 * y + 4) * t - 1 = y * (4 * t) + (4 * t - 1) := by omega
  rw [h1, mcfLen_add_mul_right (by omega : 0 < 4 * t), mcfLen_pred (by omega : 1 ≤ 4 * t)]

private lemma mcfLen_p3_mod1 (q : ℕ) {l t : ℕ} (hl : 2 ≤ l) (ht : 2 ≤ t) :
    mcfLen (4 * (l * t - 1)) ((4 * q + 1) * (l * t - 1) - t) =
      q + mcfLen (4 * t) ((l - 1) * t - 1) := by
  have hlt : 4 ≤ l * t := Nat.mul_le_mul hl ht
  have hl1a : 1 ≤ l - 1 := by omega
  have hl1 : 2 ≤ (l - 1) * t := by nlinarith
  have h2t : 2 * t ≤ l * t := by nlinarith
  have hq1' : t ≤ l * t - 1 := by omega
  have hq1 : t ≤ (4 * q + 1) * (l * t - 1) := by nlinarith
  have ha : 4 * (l * t - 1) = 4 * t + 4 * ((l - 1) * t - 1) := by
    zify [show 1 ≤ l * t by omega, show 1 ≤ (l - 1) * t by omega, show 1 ≤ l by omega]; ring
  have hb : (4 * q + 1) * (l * t - 1) - t = q * (4 * (l * t - 1)) + ((l - 1) * t - 1) := by
    zify [show 1 ≤ l * t by omega, show 1 ≤ l by omega, show 1 ≤ (l - 1) * t by omega, hq1]; ring
  rw [hb, mcfLen_add_mul_right (by omega : 0 < 4 * (l * t - 1)), ha, mcfLen_add_mul_left]

private lemma mcfLen_p3_mod2 (q y : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    mcfLen (4 * ((y + 2) * t - 1)) ((4 * q + 2) * ((y + 2) * t - 1) - t) =
      q + y + 1 + mcfLen 4 (t - 2) := by
  have hlt : 4 ≤ (y + 2) * t := by nlinarith
  have h2t' : 2 * t ≤ (y + 2) * t := by nlinarith
  have h2t : t ≤ 2 * ((y + 2) * t - 1) := by omega
  have hqt : t ≤ (4 * q + 2) * ((y + 2) * t - 1) := by
    have : t ≤ (y + 2) * t - 1 := by omega
    nlinarith
  have ha : 4 * ((y + 2) * t - 1) = 2 * t + 2 * (2 * ((y + 2) * t - 1) - t) := by
    zify [show 1 ≤ (y + 2) * t by omega, h2t]; ring
  have hb : (4 * q + 2) * ((y + 2) * t - 1) - t =
      q * (4 * ((y + 2) * t - 1)) + (2 * ((y + 2) * t - 1) - t) := by
    zify [show 1 ≤ (y + 2) * t by omega, h2t, hqt]; ring
  have hc : 2 * ((y + 2) * t - 1) - t = y * (2 * t) + (3 * t - 2) := by
    zify [show 1 ≤ (y + 2) * t by omega, h2t, show 2 ≤ 3 * t by omega]; ring
  have hm : negMod (2 * t) (3 * t - 2) = t - 2 :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨1, by omega⟩).symm
  rw [hb, mcfLen_add_mul_right (by omega : 0 < 4 * ((y + 2) * t - 1)), ha, mcfLen_add_mul_left,
    hc, mcfLen_add_mul_right (by omega : 0 < 2 * t), mcfLen_pos_right (by omega : 0 < 3 * t - 2),
    hm, show 3 * t - 2 = 4 + 3 * (t - 2) by omega, mcfLen_add_mul_left]
  omega

private lemma mcfLen_p3_mod3_step (q : ℕ) {l t : ℕ} (hl : 2 ≤ l) (ht : 2 ≤ t) :
    mcfLen (4 * (l * t - 1)) ((4 * q + 3) * (l * t - 1) - t) =
      q + 2 + mcfLen (2 * (l * t - 1) - 2 * t)
        (negMod (3 * (l * t - 1) - t) (2 * (l * t - 1) - 2 * t)) := by
  have hlt : 4 ≤ l * t := Nat.mul_le_mul hl ht
  have h2t : 2 * t ≤ l * t := by nlinarith
  have hp1 : 0 < 3 * (l * t - 1) - t := by omega
  have hp2 : 0 < 2 * (l * t - 1) - 2 * t := by omega
  have hqt : t ≤ (4 * q + 3) * (l * t - 1) := by
    have : t ≤ l * t - 1 := by omega
    nlinarith
  have hb : (4 * q + 3) * (l * t - 1) - t =
      q * (4 * (l * t - 1)) + (3 * (l * t - 1) - t) := by
    zify [show 1 ≤ l * t by omega, show t ≤ 3 * (l * t - 1) by omega, hqt]; ring
  have hm : negMod (4 * (l * t - 1)) (3 * (l * t - 1) - t) = 2 * (l * t - 1) - 2 * t := by
    apply Eq.symm; apply eq_negMod_of_lt_of_dvd_add
    · zify [show 1 ≤ l * t by omega, show t ≤ 3 * (l * t - 1) by omega,
        show 2 * t ≤ 2 * (l * t - 1) by omega]; omega
    · refine ⟨2, ?_⟩
      zify [show 1 ≤ l * t by omega, show t ≤ 3 * (l * t - 1) by omega,
        show 2 * t ≤ 2 * (l * t - 1) by omega]; ring
  rw [hb, mcfLen_add_mul_right (by omega : 0 < 4 * (l * t - 1)), mcfLen_pos_right hp1, hm,
    mcfLen_pos_right hp2]
  omega

theorem mcfLen_p3_mod3_two_two (q : ℕ) :
    mcfLen (4 * (2 * 2 - 1)) ((4 * q + 3) * (2 * 2 - 1) - 2) = q + 4 := by
  rw [mcfLen_p3_mod3_step q le_rfl le_rfl]
  have h : mcfLen (2 * (2 * 2 - 1) - 2 * 2)
      (negMod (3 * (2 * 2 - 1) - 2) (2 * (2 * 2 - 1) - 2 * 2)) = 2 := by
    rw [show 2 * (2 * 2 - 1) - 2 * 2 = 2 by rfl, show 3 * (2 * 2 - 1) - 2 = 7 by rfl,
      negMod_eq_sub_mod, show (2 - 7 % 2) % 2 = 1 by decide, mcfLen_succ_left]
  omega

theorem mcfLen_p3_mod3_two_ge3 (q : ℕ) {t : ℕ} (ht : 3 ≤ t) :
    mcfLen (4 * (2 * t - 1)) ((4 * q + 3) * (2 * t - 1) - t) = q + 2 + mcfLen 4 (t - 3) := by
  rw [mcfLen_p3_mod3_step q le_rfl (by omega)]
  have h1 : 3 * (2 * t - 1) - t = 5 * t - 3 := by omega
  have h2 : 2 * (2 * t - 1) - 2 * t = 2 * t - 2 := by omega
  have hm : negMod (5 * t - 3) (2 * t - 2) = t - 3 :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨3, by omega⟩).symm
  rw [h1, h2, hm, show 2 * t - 2 = 4 + 2 * (t - 3) by omega, mcfLen_add_mul_left]

theorem mcfLen_p3_mod3_three (q : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    mcfLen (4 * (3 * t - 1)) ((4 * q + 3) * (3 * t - 1) - t) = q + 4 * t := by
  rw [mcfLen_p3_mod3_step q (by omega) ht]
  have h1 : 3 * (3 * t - 1) - t = 8 * t - 3 := by omega
  have h2 : 2 * (3 * t - 1) - 2 * t = 4 * t - 2 := by omega
  have hm : negMod (8 * t - 3) (4 * t - 2) = 4 * t - 3 :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨3, by omega⟩).symm
  rw [h1, h2, hm, show 4 * t - 3 = (4 * t - 2) - 1 by omega,
    mcfLen_pred (by omega : 1 ≤ 4 * t - 2)]; omega

theorem mcfLen_p3_mod3_ge4 (q : ℕ) {l t : ℕ} (hl : 4 ≤ l) (ht : 2 ≤ t) :
    mcfLen (4 * (l * t - 1)) ((4 * q + 3) * (l * t - 1) - t) =
      q + 2 + mcfLen (4 * t) ((l - 3) * t - 1) := by
  rw [mcfLen_p3_mod3_step q (by omega) ht]
  have hlt : 8 ≤ l * t := Nat.mul_le_mul hl ht
  have hl3a : 1 ≤ l - 3 := by omega
  have hl3 : 2 ≤ (l - 3) * t := by nlinarith
  have h4t : 4 * t ≤ l * t := by nlinarith
  have hm : negMod (3 * (l * t - 1) - t) (2 * (l * t - 1) - 2 * t) = (l - 3) * t - 1 := by
    apply Eq.symm; apply eq_negMod_of_lt_of_dvd_add
    · rw [Nat.sub_mul]; omega
    · refine ⟨2, ?_⟩
      zify [show 1 ≤ l * t by omega, show 3 ≤ l by omega, show 1 ≤ (l - 3) * t by omega,
        show t ≤ 3 * (l * t - 1) by omega, show 2 * t ≤ 2 * (l * t - 1) by omega]
      ring
  have h2 : 2 * (l * t - 1) - 2 * t = 4 * t + 2 * ((l - 3) * t - 1) := by
    zify [show 1 ≤ l * t by omega, show 3 ≤ l by omega, show 1 ≤ (l - 3) * t by omega,
      show 2 * t ≤ 2 * (l * t - 1) by omega]
    ring
  rw [hm, h2, mcfLen_add_mul_left]

private lemma mcfLen_p3_mod0_step (q y : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    mcfLen (4 * ((y + 2) * t - 1)) ((4 * q + 4) * ((y + 2) * t - 1) - t) =
      q + 3 + 4 * y + mcfLen t (4 * t - 4) := by
  have hyt : 4 ≤ (y + 2) * t := by nlinarith
  have h2t : 2 * t ≤ (y + 2) * t := by nlinarith
  set a := (y + 2) * t - 1
  have ha : 3 ≤ a := by omega
  have hta : t + 1 ≤ a := by omega
  have hb : (4 * q + 4) * a - t = q * (4 * a) + (4 * a - t) := by
    have h4q : (4 * q + 4) * a = q * (4 * a) + 4 * a := by ring
    omega
  have ha2 : 2 * t < 4 * a := by omega
  have ha3 : 3 * t < 4 * a := by omega
  have ha4 : 4 * t ≤ 4 * a := by omega
  have hm1 : negMod (4 * a) (4 * a - t) = 4 * a - 2 * t :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨2, by omega⟩).symm
  have hm2 : negMod (4 * a - t) (4 * a - 2 * t) = 4 * a - 3 * t :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨2, by omega⟩).symm
  have hm3 : negMod (4 * a - 2 * t) (4 * a - 3 * t) = 4 * a - 4 * t :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨2, by omega⟩).symm
  have hs1 : 4 * a - 3 * t = t + (4 * a - 4 * t) := by omega
  have hs2 : 4 * a - 4 * t = 4 * y * t + (4 * t - 4) := by
    rw [show a = (y + 2) * t - 1 from rfl]
    zify [show 1 ≤ (y + 2) * t by omega, show 4 * t ≤ 4 * ((y + 2) * t - 1) by omega,
      show 4 ≤ 4 * t by omega]; ring
  rw [hb, mcfLen_add_mul_right (by omega : 0 < 4 * a), mcfLen_pos_right (by omega : 0 < 4 * a - t),
    hm1, mcfLen_pos_right (by omega : 0 < 4 * a - 2 * t), hm2,
    mcfLen_pos_right (by omega : 0 < 4 * a - 3 * t), hm3, hs1, mcfLen_add_left, hs2,
    mcfLen_add_mul_right (by omega : 0 < t)]
  omega

theorem mcfLen_p3_mod0_two (q y : ℕ) :
    mcfLen (4 * ((y + 2) * 2 - 1)) ((4 * q + 4) * ((y + 2) * 2 - 1) - 2) = q + 4 * y + 6 := by
  rw [mcfLen_p3_mod0_step q y le_rfl, show (4 * 2 - 4 : ℕ) = 4 by rfl, mcfLen_two]; omega

theorem mcfLen_p3_mod0_three (q y : ℕ) :
    mcfLen (4 * ((y + 2) * 3 - 1)) ((4 * q + 4) * ((y + 2) * 3 - 1) - 3) = q + 4 * y + 8 := by
  rw [mcfLen_p3_mod0_step q y (by omega), show (4 * 3 - 4 : ℕ) = 8 by rfl, mcfLen_three]
  omega

theorem mcfLen_p3_mod0_ge4 (q y : ℕ) {t : ℕ} (ht : 4 ≤ t) :
    mcfLen (4 * ((y + 2) * t - 1)) ((4 * q + 4) * ((y + 2) * t - 1) - t) =
      q + 4 * y + 6 + mcfLen 4 (t - 4) := by
  rw [mcfLen_p3_mod0_step q y (by omega), show 4 * t - 4 = 3 * t + (t - 4) by omega,
    mcfLen_add_mul_right (by omega : 0 < t)]
  have ht4 : mcfLen t (t - 4) = mcfLen 4 (t - 4) := by
    rw [← mcfLen_add_left 4 (t - 4), show 4 + (t - 4) = t by omega]
  rw [ht4]; omega

private lemma mcfLen_four_t_bounds {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) :
    m ≤ 4 * mcfLen (4 * t) (m * t - 1) ∧ t ≤ 4 * mcfLen (4 * t) (m * t - 1) := by
  have hm4 : (m - 1) % 4 = 0 ∨ (m - 1) % 4 = 1 ∨ (m - 1) % 4 = 2 ∨ (m - 1) % 4 = 3 := by omega
  rcases hm4 with h | h | h | h
  · rw [show m = 4 * ((m - 1) / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega)]
    have h4 := four_mul_mcfLen_four (t - 1)
    have he : 4 ≤ mcfEpsFour (t - 1) := by
      rw [mcfEpsFour_eq_ite]; split_ifs <;> omega
    omega
  · rw [show m = 4 * ((m - 1) / 4) + 2 by omega, mcfLen_four_t_mod2 _ (by omega)]; omega
  · rw [show m = 4 * ((m - 1) / 4) + 3 by omega]
    rcases (by omega : t = 2 ∨ 3 ≤ t) with rfl | ht3
    · rw [mcfLen_four_t_mod3_two]; omega
    · rw [mcfLen_four_t_mod3_ge3 _ ht3]
      have h4 := four_mul_mcfLen_four (t - 3)
      have he : 4 ≤ mcfEpsFour (t - 3) := by rw [mcfEpsFour_eq_ite]; split_ifs <;> omega
      omega
  · rw [show m = 4 * ((m - 1) / 4) + 4 by omega, mcfLen_four_t_mod0 _ (by omega)]; omega

/-- Explicit coordinate bounds on `p3SmoothParamSet n`: every `(k, ℓ, t)` has all three
coordinates bounded by `4 * n + 8`. -/
theorem p3SmoothParamSet_bounds {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ p3SmoothParamSet n) :
    p.1 ≤ 4 * n + 8 ∧ p.2.1 ≤ 4 * n + 8 ∧ p.2.2 ≤ 4 * n + 8 := by
  rcases p with ⟨k, l, t⟩
  rw [mem_p3SmoothParamSet] at hp
  dsimp only at hp ⊢
  rcases hp with ⟨hk, hl, ht, hm⟩
  have h4 : (k - 1) % 4 = 0 ∨ (k - 1) % 4 = 1 ∨ (k - 1) % 4 = 2 ∨ (k - 1) % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · rw [show k = 4 * ((k - 1) / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht] at hm
    have hb := mcfLen_four_t_bounds (show 1 ≤ l - 1 by omega) ht
    omega
  · rw [show k = 4 * ((k - 1) / 4) + 2 by omega, show l = (l - 2) + 2 by omega,
      mcfLen_p3_mod2 _ _ ht] at hm
    have h4 := four_mul_mcfLen_four (t - 2)
    have he : 4 ≤ mcfEpsFour (t - 2) := by rw [mcfEpsFour_eq_ite]; split_ifs <;> omega
    omega
  · rw [show k = 4 * ((k - 1) / 4) + 3 by omega] at hm
    rcases (by omega : l = 2 ∨ l = 3 ∨ 4 ≤ l) with rfl | rfl | hl4
    · rcases (by omega : t = 2 ∨ 3 ≤ t) with rfl | ht3
      · rw [mcfLen_p3_mod3_two_two] at hm; omega
      · rw [mcfLen_p3_mod3_two_ge3 _ ht3] at hm
        have h4 := four_mul_mcfLen_four (t - 3)
        have he : 4 ≤ mcfEpsFour (t - 3) := by rw [mcfEpsFour_eq_ite]; split_ifs <;> omega
        omega
    · rw [mcfLen_p3_mod3_three _ ht] at hm; omega
    · rw [mcfLen_p3_mod3_ge4 _ hl4 ht] at hm
      have hb := mcfLen_four_t_bounds (show 1 ≤ l - 3 by omega) ht
      omega
  · rw [show k = 4 * ((k - 1) / 4) + 4 by omega, show l = (l - 2) + 2 by omega] at hm
    rcases (by omega : t = 2 ∨ t = 3 ∨ 4 ≤ t) with rfl | rfl | ht4
    · rw [mcfLen_p3_mod0_two] at hm; omega
    · rw [mcfLen_p3_mod0_three] at hm; omega
    · rw [mcfLen_p3_mod0_ge4 _ _ ht4] at hm
      have h4 := four_mul_mcfLen_four (t - 4)
      have he : 4 ≤ mcfEpsFour (t - 4) := by rw [mcfEpsFour_eq_ite]; split_ifs <;> omega
      omega

/-- `p3SmoothParamSet n` is finite for every `n : ℕ`. -/
theorem finite_p3SmoothParamSet (n : ℕ) : (p3SmoothParamSet n).Finite := by
  let B := Finset.range (4 * n + 9)
  refine ((B ×ˢ B ×ˢ B).finite_toSet).subset fun p hp ↦ ?_
  have hb := p3SmoothParamSet_bounds hp
  simp only [B, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]; omega

/-! ### Generic partition and affine counting bridges -/

theorem ncard_split_pred {α : Type*} {S : Set α} (hS : S.Finite) (P : α → Prop) :
    S.ncard = {x ∈ S | P x}.ncard + {x ∈ S | ¬ P x}.ncard := by
  have hunion : S = {x ∈ S | P x} ∪ {x ∈ S | ¬ P x} := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint {x ∈ S | P x} {x ∈ S | ¬ P x} := by
    rw [Set.disjoint_left]; rintro x ⟨_, hx⟩ ⟨_, hnx⟩; exact hnx hx
  conv_lhs => rw [hunion]
  exact Set.ncard_union_eq hdisj (hS.subset fun _ h ↦ h.1) (hS.subset fun _ h ↦ h.1)

theorem ncard_split_mod_four {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℕ)
    (hf : ∀ x ∈ S, f x < 4) :
    S.ncard =
      {x ∈ S | f x = 1}.ncard + {x ∈ S | f x = 2}.ncard +
        {x ∈ S | f x = 3}.ncard + {x ∈ S | f x = 0}.ncard := by
  have h1 := ncard_split_pred hS (fun x ↦ f x = 1)
  have hS1 : {x ∈ S | ¬ f x = 1}.Finite := hS.subset fun _ h ↦ h.1
  have h2 := ncard_split_pred hS1 (fun x ↦ f x = 2)
  have hS2 : {x ∈ {x ∈ S | ¬ f x = 1} | ¬ f x = 2}.Finite := hS1.subset fun _ h ↦ h.1
  have h3 := ncard_split_pred hS2 (fun x ↦ f x = 3)
  have e2 : {x ∈ {x ∈ S | ¬ f x = 1} | f x = 2} = {x ∈ S | f x = 2} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨hx, h⟩
    · exact ⟨hx.1, h⟩
    · exact ⟨⟨hx, by omega⟩, h⟩
  have e3 : {x ∈ {x ∈ {x ∈ S | ¬ f x = 1} | ¬ f x = 2} | f x = 3} = {x ∈ S | f x = 3} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨hx, h⟩
    · exact ⟨hx.1.1, h⟩
    · exact ⟨⟨⟨hx, by omega⟩, by omega⟩, h⟩
  have e0 : {x ∈ {x ∈ {x ∈ S | ¬ f x = 1} | ¬ f x = 2} | ¬ f x = 3} = {x ∈ S | f x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨⟨⟨hx, h1⟩, h2⟩, h3⟩; have := hf x hx; exact ⟨hx, by omega⟩
    · rintro ⟨hx, h0⟩; exact ⟨⟨⟨hx, by omega⟩, by omega⟩, by omega⟩
  rw [e2] at h2; rw [e3, e0] at h3; omega

theorem ncard_eq_compThree_step {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔ ∃ x y z : ℕ,
      k = a₁ * x + b₁ ∧ l = a₂ * y + b₂ ∧ t = a₃ * z + b₃ ∧ ((x + y + z : ℕ) : ℤ) = m) :
    S.ncard = compThree m := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun u ↦ (a₁ * u.1 + b₁, a₂ * u.2.1 + b₂, a₃ * u.2.2 + b₃)
  have hinj : Function.Injective f := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [f, Prod.mk.injEq] at h ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left ha₁ (by omega),
      Nat.eq_of_mul_eq_mul_left ha₂ (by omega),
      Nat.eq_of_mul_eq_mul_left ha₃ (by omega)⟩
  have himg : S = f '' compThreeSet m := by
    ext ⟨k, l, t⟩
    simp only [Set.mem_image, mem_compThreeSet, Prod.exists, f, Prod.mk.injEq]
    rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩; exact ⟨x, y, z, hs, rfl, rfl, rfl⟩
    · rintro ⟨x, y, z, hs, rfl, rfl, rfl⟩; exact ⟨x, y, z, rfl, rfl, rfl, hs⟩
  rw [himg, Set.ncard_image_of_injective _ hinj, compThree_def]

theorem ncard_eq_compThree {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} {b₁ b₂ b₃ : ℕ}
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔ ∃ x y z : ℕ,
      k = 4 * x + b₁ ∧ l = 4 * y + b₂ ∧ t = 4 * z + b₃ ∧ ((x + y + z : ℕ) : ℤ) = m) :
    S.ncard = compThree m :=
  ncard_eq_compThree_step 4 4 4 b₁ b₂ b₃ (by decide) (by decide) (by decide) hmem

private lemma ncard_eq_compTwo {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} {f : ℕ × ℕ → ℕ × ℕ × ℕ}
    (hinj : Function.Injective f)
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔ ∃ x y : ℕ, f (x, y) = (k, l, t) ∧ ((x + y : ℕ) : ℤ) = m) :
    S.ncard = compTwo m := by
  have himg : S = f '' compTwoSet m := by
    ext ⟨k, l, t⟩
    simp only [Set.mem_image, mem_compTwoSet, Prod.exists]
    rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, hf, hs⟩; exact ⟨x, y, hs, hf⟩
    · rintro ⟨x, y, hs, hf⟩; exact ⟨x, y, hf, hs⟩
  rw [himg, Set.ncard_image_of_injective _ hinj, compTwo_def]

theorem ncard_eq_compTwo_snd_const {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} (b₁ l₀ b₃ : ℕ)
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔
      l = l₀ ∧ ∃ x z : ℕ, k = 4 * x + b₁ ∧ t = 4 * z + b₃ ∧ ((x + z : ℕ) : ℤ) = m) :
    S.ncard = compTwo m := by
  refine ncard_eq_compTwo (f := fun u ↦ (4 * u.1 + b₁, l₀, 4 * u.2 + b₃)) ?_ ?_
  · rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨by omega, by omega⟩
  · intro k l t
    rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, x, z, rfl, rfl, hs⟩; exact ⟨x, z, rfl, hs⟩
    · rintro ⟨x, z, heq, hs⟩; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, x, z, rfl, rfl, hs⟩

theorem ncard_eq_compTwo_thd_const {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} (b₁ b₂ t₀ : ℕ)
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔
      t = t₀ ∧ ∃ x y : ℕ, k = 4 * x + b₁ ∧ l = 4 * y + b₂ ∧ ((x + y : ℕ) : ℤ) = m) :
    S.ncard = compTwo m := by
  refine ncard_eq_compTwo (f := fun u ↦ (4 * u.1 + b₁, 4 * u.2 + b₂, t₀)) ?_ ?_
  · rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨by omega, by omega⟩
  · intro k l t
    rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, x, y, rfl, rfl, hs⟩; exact ⟨x, y, rfl, hs⟩
    · rintro ⟨x, y, heq, hs⟩; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, x, y, rfl, rfl, hs⟩

theorem ncard_eq_compThreeModFour_thd {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} {b₁ b₂ : ℕ}
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔ ∃ x y z : ℕ,
      k = 4 * x + b₁ ∧ l = 4 * y + b₂ ∧ t = z + 2 ∧ ((x + y + 4 * z : ℕ) : ℤ) = m) :
    S.ncard = compThreeModFour m := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun u ↦ (4 * u.2.1 + b₁, 4 * u.2.2 + b₂, u.1 / 4 + 2)
  have hinjOn : Set.InjOn f (compThreeModFourSet m) := by
    rintro ⟨w₁, x₁, y₁⟩ hw₁ ⟨w₂, x₂, y₂⟩ hw₂ h
    simp only [mem_compThreeModFourSet] at hw₁ hw₂
    simp only [f, Prod.mk.injEq] at h ⊢
    have hw : w₁ = w₂ := by obtain ⟨q₁, rfl⟩ := hw₁.2; obtain ⟨q₂, rfl⟩ := hw₂.2; omega
    exact ⟨hw, by omega, by omega⟩
  have himg : S = f '' compThreeModFourSet m := by
    ext ⟨k, l, t⟩
    simp only [Set.mem_image, mem_compThreeModFourSet, Prod.exists, f, Prod.mk.injEq]
    rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      exact ⟨4 * z, x, y, ⟨by omega, ⟨z, rfl⟩⟩, rfl, rfl, by omega⟩
    · rintro ⟨w, x, y, ⟨hs, q, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨x, y, q, rfl, rfl, by omega, by omega⟩
  rw [himg, hinjOn.ncard_image, compThreeModFour_def]

theorem ncard_eq_compThreeModFour_snd {S : Set (ℕ × ℕ × ℕ)} {m : ℤ} {b₃ : ℕ}
    (hmem : ∀ k l t : ℕ, (k, l, t) ∈ S ↔ ∃ x y z : ℕ,
      k = 4 * x + 4 ∧ l = y + 2 ∧ t = 4 * z + b₃ ∧ ((x + 4 * y + z : ℕ) : ℤ) = m) :
    S.ncard = compThreeModFour m := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun u ↦ (4 * u.2.1 + 4, u.1 / 4 + 2, 4 * u.2.2 + b₃)
  have hinjOn : Set.InjOn f (compThreeModFourSet m) := by
    rintro ⟨w₁, x₁, z₁⟩ hw₁ ⟨w₂, x₂, z₂⟩ hw₂ h
    simp only [mem_compThreeModFourSet] at hw₁ hw₂
    simp only [f, Prod.mk.injEq] at h ⊢
    have hw : w₁ = w₂ := by obtain ⟨q₁, rfl⟩ := hw₁.2; obtain ⟨q₂, rfl⟩ := hw₂.2; omega
    exact ⟨hw, by omega, by omega⟩
  have himg : S = f '' compThreeModFourSet m := by
    ext ⟨k, l, t⟩
    simp only [Set.mem_image, mem_compThreeModFourSet, Prod.exists, f, Prod.mk.injEq]
    rw [hmem]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      exact ⟨4 * y, x, z, ⟨by omega, ⟨y, rfl⟩⟩, rfl, by omega, rfl⟩
    · rintro ⟨w, x, z, ⟨hs, q, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨x, q, z, rfl, by omega, rfl, by omega⟩
  rw [himg, hinjOn.ncard_image, compThreeModFour_def]

/-! ### Modulo-4 residue classes with `k ≡ 1, 2 (mod 4)` -/

/-- Class `(1, 1, all)`: cardinality `compThreeModFour (n - 7)`. -/
theorem ncard_p3Res_1_1 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 1}.ncard =
      compThreeModFour ((n : ℤ) - 7) := by
  refine ncard_eq_compThreeModFour_thd (b₁ := 1) (b₂ := 5) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 5) / 4, t - 2, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * ((l - 5) / 4) + 4 by omega, mcfLen_four_t_mod0 _ (by omega)] at hm
    omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega),
      show 4 * y + 5 - 1 = 4 * y + 4 by omega, mcfLen_four_t_mod0 _ (by omega)]
    omega

/-- Class `(1, 2, 1)`: cardinality `compThree (n - 1)`. -/
theorem ncard_p3Res_1_2_1 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 1}.ncard =
      compThree ((n : ℤ) - 1) := by
  refine ncard_eq_compThree (b₁ := 1) (b₂ := 2) (b₃ := 5) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l / 4, (t - 5) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * (l / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega),
      show t - 1 = 4 * ((t - 5) / 4 + 1) by omega, mcfLen_four_mul] at hm
    omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 2 - 1 = 4 * y + 1 by omega,
      mcfLen_four_t_mod1 _ (by omega), show 4 * z + 5 - 1 = 4 * (z + 1) by omega, mcfLen_four_mul]
    omega

/-- Class `(1, 2, 2)`: cardinality `compThree (n - 1)`. -/
theorem ncard_p3Res_1_2_2 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 2}.ncard =
      compThree ((n : ℤ) - 1) := by
  refine ncard_eq_compThree (b₁ := 1) (b₂ := 2) (b₃ := 2) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l / 4, t / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * (l / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega),
      show t - 1 = 4 * (t / 4) + 1 by omega, mcfLen_four_mul_add_one] at hm
    omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 2 - 1 = 4 * y + 1 by omega,
      mcfLen_four_t_mod1 _ (by omega), show 4 * z + 2 - 1 = 4 * z + 1 by omega,
      mcfLen_four_mul_add_one]
    omega

/-- Class `(1, 2, 3)`: cardinality `compThree (n - 1)`. -/
theorem ncard_p3Res_1_2_3 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 3}.ncard =
      compThree ((n : ℤ) - 1) := by
  refine ncard_eq_compThree (b₁ := 1) (b₂ := 2) (b₃ := 3) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l / 4, t / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * (l / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega),
      show t - 1 = 4 * (t / 4) + 2 by omega, mcfLen_four_mul_add_two] at hm
    omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 2 - 1 = 4 * y + 1 by omega,
      mcfLen_four_t_mod1 _ (by omega), show 4 * z + 3 - 1 = 4 * z + 2 by omega,
      mcfLen_four_mul_add_two]
    omega

/-- Class `(1, 2, 0)`: cardinality `compThree (n - 3)`. -/
theorem ncard_p3Res_1_2_0 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 2 ∧ p.2.2 % 4 = 0}.ncard =
      compThree ((n : ℤ) - 3) := by
  refine ncard_eq_compThree (b₁ := 1) (b₂ := 2) (b₃ := 4) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l / 4, (t - 4) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * (l / 4) + 1 by omega, mcfLen_four_t_mod1 _ (by omega),
      show t - 1 = 4 * ((t - 4) / 4) + 3 by omega, mcfLen_four_mul_add_three] at hm
    omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 2 - 1 = 4 * y + 1 by omega,
      mcfLen_four_t_mod1 _ (by omega), show 4 * z + 4 - 1 = 4 * z + 3 by omega,
      mcfLen_four_mul_add_three]
    omega

/-- Class `(1, 3, all)`: cardinality `compThree (n - 2)`. -/
theorem ncard_p3Res_1_3 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 3}.ncard =
      compThree ((n : ℤ) - 2) := by
  refine ncard_eq_compThree_step 4 4 1 1 3 2 (by decide) (by decide) (by decide) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l / 4, t - 2, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * (l / 4) + 2 by omega, mcfLen_four_t_mod2 _ (by omega)] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 3 - 1 = 4 * y + 2 by omega,
      mcfLen_four_t_mod2 _ (by omega)]; omega

/-- Class `(1, 0, 1)`: cardinality `compThree (n - 3)`. -/
theorem ncard_p3Res_1_0_1 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 1}.ncard =
      compThree ((n : ℤ) - 3) := by
  refine ncard_eq_compThree (b₁ := 1) (b₂ := 4) (b₃ := 5) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 4) / 4, (t - 5) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * ((l - 4) / 4) + 3 by omega, mcfLen_four_t_mod3_ge3 _ (by omega),
      show t - 3 = 4 * ((t - 5) / 4) + 2 by omega, mcfLen_four_mul_add_two] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 4 - 1 = 4 * y + 3 by omega,
      mcfLen_four_t_mod3_ge3 _ (by omega), show 4 * z + 5 - 3 = 4 * z + 2 by omega,
      mcfLen_four_mul_add_two]; omega

/-- Class `(1, 0, 2)`: cardinality `compThree (n - 5) + compTwo (n - 3)`. -/
theorem ncard_p3Res_1_0_2 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 2}.ncard =
      compThree ((n : ℤ) - 5) + compTwo ((n : ℤ) - 3) := by
  let S := {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 2}
  have hS : S.Finite := (finite_p3SmoothParamSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hS (fun p ↦ p.2.2 ≠ 2)]
  have hge : {p ∈ S | p.2.2 ≠ 2}.ncard = compThree ((n : ℤ) - 5) := by
    refine ncard_eq_compThree (b₁ := 1) (b₂ := 4) (b₃ := 6) fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨k / 4, (l - 4) / 4, (t - 6) / 4, by omega, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
        show l - 1 = 4 * ((l - 4) / 4) + 3 by omega, mcfLen_four_t_mod3_ge3 _ (by omega),
        show t - 3 = 4 * ((t - 6) / 4) + 3 by omega, mcfLen_four_mul_add_three] at hm; omega
    · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 4 - 1 = 4 * y + 3 by omega,
        mcfLen_four_t_mod3_ge3 _ (by omega), show 4 * z + 6 - 3 = 4 * z + 3 by omega,
        mcfLen_four_mul_add_three]; omega
  have heq : {p ∈ S | ¬ p.2.2 ≠ 2}.ncard = compTwo ((n : ℤ) - 3) := by
    refine ncard_eq_compTwo_thd_const 1 4 2 fun k l t ↦ ?_
    simp only [S, Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨fun ⟨⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩, hne⟩ ↦ ?_, ?_⟩
    · refine ⟨by omega, k / 4, (l - 4) / 4, by omega, by omega, ?_⟩
      rw [show k = 4 * (k / 4) + 1 by omega, show t = 2 by omega, mcfLen_p3_mod1 _ hl le_rfl,
        show l - 1 = 4 * ((l - 4) / 4) + 3 by omega, mcfLen_four_t_mod3_two] at hm; omega
    · rintro ⟨rfl, x, y, rfl, rfl, hs⟩
      refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩, by omega⟩
      rw [mcfLen_p3_mod1 _ (by omega) le_rfl, show 4 * y + 4 - 1 = 4 * y + 3 by omega,
        mcfLen_four_t_mod3_two]; omega
  rw [hge, heq]

/-- Class `(1, 0, 3)`: cardinality `compThree (n - 2)`. -/
theorem ncard_p3Res_1_0_3 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 3}.ncard =
      compThree ((n : ℤ) - 2) := by
  refine ncard_eq_compThree (b₁ := 1) (b₂ := 4) (b₃ := 3) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 4) / 4, (t - 3) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * ((l - 4) / 4) + 3 by omega, mcfLen_four_t_mod3_ge3 _ (by omega),
      show t - 3 = 4 * ((t - 3) / 4) by omega, mcfLen_four_mul] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 4 - 1 = 4 * y + 3 by omega,
      mcfLen_four_t_mod3_ge3 _ (by omega), show 4 * z + 3 - 3 = 4 * z by omega, mcfLen_four_mul]
    omega

/-- Class `(1, 0, 0)`: cardinality `compThree (n - 3)`. -/
theorem ncard_p3Res_1_0_0 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 1 ∧ p.2.1 % 4 = 0 ∧ p.2.2 % 4 = 0}.ncard =
      compThree ((n : ℤ) - 3) := by
  refine ncard_eq_compThree (b₁ := 1) (b₂ := 4) (b₃ := 4) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, hl4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, (l - 4) / 4, (t - 4) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p3_mod1 _ hl ht,
      show l - 1 = 4 * ((l - 4) / 4) + 3 by omega, mcfLen_four_t_mod3_ge3 _ (by omega),
      show t - 3 = 4 * ((t - 4) / 4) + 1 by omega, mcfLen_four_mul_add_one] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [mcfLen_p3_mod1 _ (by omega) (by omega), show 4 * y + 4 - 1 = 4 * y + 3 by omega,
      mcfLen_four_t_mod3_ge3 _ (by omega), show 4 * z + 4 - 3 = 4 * z + 1 by omega,
      mcfLen_four_mul_add_one]; omega

/-- Class `(2, all, 1)`: cardinality `compThree (n - 4)`. -/
theorem ncard_p3Res_2_1 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 2 ∧ p.2.2 % 4 = 1}.ncard =
      compThree ((n : ℤ) - 4) := by
  refine ncard_eq_compThree_step 4 1 4 2 2 5 (by decide) (by decide) (by decide) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l - 2, (t - 5) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 2 by omega, show l = (l - 2) + 2 by omega,
      mcfLen_p3_mod2 _ _ ht, show t - 2 = 4 * ((t - 5) / 4) + 3 by omega,
      mcfLen_four_mul_add_three] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [show 1 * y + 2 = y + 2 by ring, mcfLen_p3_mod2 _ _ (by omega),
      show 4 * z + 5 - 2 = 4 * z + 3 by omega, mcfLen_four_mul_add_three]; omega

/-- Class `(2, all, 2)`: cardinality `compThree (n - 1)`. -/
theorem ncard_p3Res_2_2 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 2 ∧ p.2.2 % 4 = 2}.ncard =
      compThree ((n : ℤ) - 1) := by
  refine ncard_eq_compThree_step 4 1 4 2 2 2 (by decide) (by decide) (by decide) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l - 2, t / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 2 by omega, show l = (l - 2) + 2 by omega,
      mcfLen_p3_mod2 _ _ ht, show t - 2 = 4 * (t / 4) by omega, mcfLen_four_mul] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [show 1 * y + 2 = y + 2 by ring, mcfLen_p3_mod2 _ _ (by omega),
      show 4 * z + 2 - 2 = 4 * z by omega, mcfLen_four_mul]; omega

/-- Class `(2, all, 3)`: cardinality `compThree (n - 2)`. -/
theorem ncard_p3Res_2_3 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 2 ∧ p.2.2 % 4 = 3}.ncard =
      compThree ((n : ℤ) - 2) := by
  refine ncard_eq_compThree_step 4 1 4 2 2 3 (by decide) (by decide) (by decide) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l - 2, t / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 2 by omega, show l = (l - 2) + 2 by omega,
      mcfLen_p3_mod2 _ _ ht, show t - 2 = 4 * (t / 4) + 1 by omega,
      mcfLen_four_mul_add_one] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [show 1 * y + 2 = y + 2 by ring, mcfLen_p3_mod2 _ _ (by omega),
      show 4 * z + 3 - 2 = 4 * z + 1 by omega, mcfLen_four_mul_add_one]; omega

/-- Class `(2, all, 0)`: cardinality `compThree (n - 2)`. -/
theorem ncard_p3Res_2_0 (n : ℕ) :
    {p ∈ p3SmoothParamSet n | p.1 % 4 = 2 ∧ p.2.2 % 4 = 0}.ncard =
      compThree ((n : ℤ) - 2) := by
  refine ncard_eq_compThree_step 4 1 4 2 2 4 (by decide) (by decide) (by decide) fun k l t ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
  refine ⟨fun ⟨⟨hk, hl, ht, hm⟩, hk4, ht4⟩ ↦ ?_, ?_⟩
  · refine ⟨k / 4, l - 2, (t - 4) / 4, by omega, by omega, by omega, ?_⟩
    rw [show k = 4 * (k / 4) + 2 by omega, show l = (l - 2) + 2 by omega,
      mcfLen_p3_mod2 _ _ ht, show t - 2 = 4 * ((t - 4) / 4) + 2 by omega,
      mcfLen_four_mul_add_two] at hm; omega
  · rintro ⟨x, y, z, rfl, rfl, rfl, hs⟩
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by omega⟩
    rw [show 1 * y + 2 = y + 2 by ring, mcfLen_p3_mod2 _ _ (by omega),
      show 4 * z + 4 - 2 = 4 * z + 2 by omega, mcfLen_four_mul_add_two]; omega

end Papers.arxiv_1903_01398

end
