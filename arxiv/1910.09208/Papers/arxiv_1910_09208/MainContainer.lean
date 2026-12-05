module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Papers.arxiv_1910_09208.KeyLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The Main Technical Container Theorem and Basic Container Lemma

This module formalizes the multi-round container construction, the main degree-measure container
theorem, the maximum-codegree basic container lemma, and their specializations to canonical simple
uniform hypergraphs (`TauCeti.UniformHypergraph`) from Balogh and Samotij,
*An efficient container lemma* (`arXiv:1910.09208v2`):

1. **Weight-vector schedule (Fact 4.3)**: `mainEps`, `mainGamma`, and
   `alphaVec`, with Pascal-identity induction `alphaStar (mainEps s) p α ≤ alphaVec s (r + 1) p`.
2. **Multi-round container procedure (Section 4.3)**: recursive `(s - 1)`-step
   uniformity reduction invoking `lemma_key`, establishing the degree-measure norm invariant
   (`claim_container_propties`, Claim 4.2), mutual subset consistency
   (`claim_f_star_decomposes`, Claim 4.4), and the main technical theorem
   (`thm_main`, Theorem 2.1).
3. **Simplified maximum-degree container theorem (Theorem 1.1)**: derivation of
   `thm_main_simple` from `thm_main` via `fact_codegree_measure_norm_bounds`.
4. **Canonical `TauCeti.UniformHypergraph` bridge**: `UniformMultiHypergraph.ofUniformHypergraph`
   embedding simple `r`-uniform hypergraphs as multiplicity-`{0, 1}` multi-hypergraphs, together
   with `thm_main_uniformHypergraph` and `thm_main_simple_uniformHypergraph`.

## Main declarations

- `Papers.arxiv_1910_09208.mainEps`,
  `Papers.arxiv_1910_09208.mainGamma`,
  `Papers.arxiv_1910_09208.alphaVec`: multi-round parameters and weight vectors.
- `Papers.arxiv_1910_09208.fact_alpha_induction`: coordinatewise dominance of `alphaStar`
  (Fact 4.3).
- `Papers.arxiv_1910_09208.claim_container_propties`,
  `Papers.arxiv_1910_09208.claim_f_star_decomposes`: multi-round invariant and decomposition
  claims (Claim 4.2, Claim 4.4).
- `Papers.arxiv_1910_09208.thm_main`: main technical degree-measure container theorem
  (Theorem 2.1).
- `Papers.arxiv_1910_09208.thm_main_simple`: simplified maximum-degree basic container theorem
  (Theorem 1.1).
- `Papers.arxiv_1910_09208.UniformMultiHypergraph.ofUniformHypergraph`,
  `Papers.arxiv_1910_09208.thm_main_uniformHypergraph`,
  `Papers.arxiv_1910_09208.thm_main_simple_uniformHypergraph`: canonical simple-hypergraph
  embedding and container theorems on `TauCeti.UniformHypergraph`.

## Source correspondence

- Fact 4.3 → `fact_alpha_induction`
- Claim 4.2 → `claim_container_propties`
- Claim 4.4 → `claim_f_star_decomposes`
- Theorem 2.1 / eq. (2) → `thm_main`, `thm_main_uniformHypergraph`
- Theorem 1.1 / eq. (1) → `thm_main_simple`,
  `thm_main_simple_uniformHypergraph`

-/

public section

namespace Papers.arxiv_1910_09208

open Finset

/-! ### 1. Multi-Round Weight Vectors (Fact 4.3) -/

section AlphaSchedule

/-- Step error parameter `ε = 1 / (10s)` used in the proof of Theorem 2.1. -/
noncomputable def mainEps (s : ℕ) : ℝ :=
  1 / (10 * (s : ℝ))

lemma mainEps_def (s : ℕ) : mainEps s = 1 / (10 * (s : ℝ)) := by rfl

lemma mainEps_nonneg (s : ℕ) : 0 ≤ mainEps s := by
  rw [mainEps_def]; positivity

lemma mainEps_pos {s : ℕ} (hs : 1 ≤ s) : 0 < mainEps s := by
  rw [mainEps_def]
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  positivity

/-- Scaling factor `Γ = 50s / ε² = 5000s³` used in Section 4.3. -/
noncomputable def mainGamma (s : ℕ) : ℝ :=
  50 * (s : ℝ) / (mainEps s) ^ 2

lemma mainGamma_def (s : ℕ) : mainGamma s = 50 * (s : ℝ) / (mainEps s) ^ 2 := by rfl

lemma mainGamma_eq (s : ℕ) : mainGamma s = 5000 * (s : ℝ) ^ 3 := by
  by_cases hs : s = 0
  · simp [mainGamma_def, mainEps_def, hs]
  · have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    rw [mainGamma_def, mainEps_def]
    field_simp [hsR]
    ring

lemma mainGamma_nonneg (s : ℕ) : 0 ≤ mainGamma s := by
  rw [mainGamma_eq]; positivity

/-- Weight vector `α^{(r)} : Fin r → ℝ` defined for `t_idx : Fin r` (`t = t_idx.1 + 1`) by
`C(r - 1, t - 1) * (1 + ε)^(10(r - t)) * (Γ / p)^(t - 1)` (Section 4.3). -/
noncomputable def alphaVec (s r : ℕ) (p : ℝ) : Fin r → ℝ :=
  fun t ↦
    ((r - 1).choose t.1 : ℝ) * (1 + mainEps s) ^ (10 * (r - 1 - t.1)) *
      (mainGamma s / p) ^ t.1

lemma alphaVec_def (s r : ℕ) (p : ℝ) (t : Fin r) :
    alphaVec s r p t =
      ((r - 1).choose t.1 : ℝ) * (1 + mainEps s) ^ (10 * (r - 1 - t.1)) *
        (mainGamma s / p) ^ t.1 := by rfl

lemma alphaVec_nonneg {s r : ℕ} {p : ℝ} (hp : 0 ≤ p) (t : Fin r) :
    0 ≤ alphaVec s r p t := by
  rw [alphaVec_def]
  have heps : 0 ≤ 1 + mainEps s := by linarith [mainEps_nonneg s]
  have hgam : 0 ≤ mainGamma s / p := div_nonneg (mainGamma_nonneg s) hp
  positivity

@[simp]
lemma alphaVec_one_zero (s : ℕ) (p : ℝ) : alphaVec s 1 p 0 = 1 := by
  simp [alphaVec_def]

lemma one_le_alphaVec_zero {s r : ℕ} (p : ℝ) :
    1 ≤ alphaVec s (r + 1) p 0 := by
  rw [alphaVec_def]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
    one_mul, pow_zero, mul_one]
  exact one_le_pow₀ (by linarith [mainEps_nonneg s])

/-- Coordinatewise dominance for the lifted weight vector (Fact 4.3): for
`1 ≤ r`, `r + 1 ≤ s`, and `0 < p`, if `α ≤ alphaVec s r p` coordinatewise, then
`alphaStar (mainEps s) p α ≤ alphaVec s (r + 1) p` coordinatewise. -/
theorem fact_alpha_induction {s r : ℕ} (hr : 1 ≤ r) (hrs : r + 1 ≤ s) {p : ℝ} (hp : 0 < p)
    {α : Fin r → ℝ} (hα : ∀ t : Fin r, α t ≤ alphaVec s r p t) (t : Fin (r + 1)) :
    alphaStar (mainEps s) p α t ≤ alphaVec s (r + 1) p t := by
  have hs : 1 ≤ s := by omega
  have heps_pos : 0 < mainEps s := mainEps_pos hs
  have heps_nn : 0 ≤ 1 + mainEps s := by linarith
  have h50_le : 50 * ((r : ℝ) + 1) / ((mainEps s) ^ 2 * p) ≤ mainGamma s / p := by
    rw [mainGamma_def, div_div]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (le_of_lt hp))
    have hrsR : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hrs
    linarith
  have hcoef_nn : 0 ≤ 50 * ((r : ℝ) + 1) / ((mainEps s) ^ 2 * p) := by positivity
  rcases Nat.eq_zero_or_pos t.1 with ht0 | ht_pos
  · have ht_eq : t = 0 := Fin.ext ht0
    subst ht_eq
    have hr0 : 0 < r := hr
    rw [alphaStar_def]
    simp only [Fin.val_zero, hr0, ↓reduceDIte, lt_self_iff_false, add_zero]
    have hle1 : (1 + mainEps s) ^ 10 * α ⟨0, hr⟩ ≤
        (1 + mainEps s) ^ 10 * alphaVec s r p ⟨0, hr⟩ :=
      mul_le_mul_of_nonneg_left (hα ⟨0, hr⟩) (pow_nonneg heps_nn 10)
    have hval : (1 + mainEps s) ^ 10 * alphaVec s r p ⟨0, hr⟩ = alphaVec s (r + 1) p 0 := by
      rw [alphaVec_def, alphaVec_def]
      simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul,
        pow_zero, mul_one, Nat.add_sub_cancel, ← pow_add]
      congr 1
      omega
    exact hle1.trans_eq hval
  · by_cases htr : t.1 < r
    · rw [alphaStar_def]
      simp only [htr, ht_pos, ↓reduceDIte]
      have hle1 : (1 + mainEps s) ^ 10 * α ⟨t.1, htr⟩ ≤
          (1 + mainEps s) ^ 10 * alphaVec s r p ⟨t.1, htr⟩ :=
        mul_le_mul_of_nonneg_left (hα ⟨t.1, htr⟩) (pow_nonneg heps_nn 10)
      have hle2 : (50 * ((r : ℝ) + 1) / ((mainEps s) ^ 2 * p)) * α ⟨t.1 - 1, by omega⟩ ≤
          (mainGamma s / p) * alphaVec s r p ⟨t.1 - 1, by omega⟩ :=
        (mul_le_mul_of_nonneg_left (hα ⟨t.1 - 1, by omega⟩) hcoef_nn).trans
          (mul_le_mul_of_nonneg_right h50_le (alphaVec_nonneg hp.le _))
      have hpascal : (1 + mainEps s) ^ 10 * alphaVec s r p ⟨t.1, htr⟩ +
          (mainGamma s / p) * alphaVec s r p ⟨t.1 - 1, by omega⟩ =
          alphaVec s (r + 1) p t := by
        rw [alphaVec_def, alphaVec_def, alphaVec_def]
        simp only [Nat.add_sub_cancel]
        obtain ⟨k, hk⟩ : ∃ k, t.1 = k + 1 := Nat.exists_eq_add_of_le' ht_pos
        rw [hk]
        simp only [Nat.add_sub_cancel]
        have hexp1 : 10 + 10 * (r - 1 - (k + 1)) = 10 * (r - (k + 1)) := by omega
        have hexp2 : r - 1 - k = r - (k + 1) := by omega
        have hch : (((r - 1).choose (k + 1) : ℝ) + ((r - 1).choose k : ℝ)) =
            (r.choose (k + 1) : ℝ) := by
          have hc : r.choose (k + 1) = (r - 1).choose k + (r - 1).choose (k + 1) := by
            have hr1 : (r - 1) + 1 = r := by omega
            simpa [Nat.succ_eq_add_one, hr1] using Nat.choose_succ_succ (r - 1) k
          have hcR : (r.choose (k + 1) : ℝ) =
              ((r - 1).choose k : ℝ) + ((r - 1).choose (k + 1) : ℝ) := by exact_mod_cast hc
          linarith
        calc (1 + mainEps s) ^ 10 *
                (((r - 1).choose (k + 1) : ℝ) * (1 + mainEps s) ^ (10 * (r - 1 - (k + 1))) *
                  (mainGamma s / p) ^ (k + 1)) +
              mainGamma s / p *
                (((r - 1).choose k : ℝ) * (1 + mainEps s) ^ (10 * (r - 1 - k)) *
                  (mainGamma s / p) ^ k)
            = ((r - 1).choose (k + 1) : ℝ) *
                ((1 + mainEps s) ^ 10 * (1 + mainEps s) ^ (10 * (r - 1 - (k + 1)))) *
                (mainGamma s / p) ^ (k + 1) +
              ((r - 1).choose k : ℝ) * (1 + mainEps s) ^ (10 * (r - 1 - k)) *
                ((mainGamma s / p) ^ k * (mainGamma s / p)) := by ring
          _ = (((r - 1).choose (k + 1) : ℝ) + ((r - 1).choose k : ℝ)) *
                (1 + mainEps s) ^ (10 * (r - (k + 1))) * (mainGamma s / p) ^ (k + 1) := by
              rw [← pow_add, hexp1, hexp2, ← pow_succ]; ring
          _ = (r.choose (k + 1) : ℝ) * (1 + mainEps s) ^ (10 * (r - (k + 1))) *
                (mainGamma s / p) ^ (k + 1) := by rw [hch]
      exact (add_le_add hle1 hle2).trans_eq hpascal
    · have htr_eq : t.1 = r := by omega
      rw [alphaStar_def]
      simp only [htr, ht_pos, ↓reduceDIte, zero_add]
      have hle2 : (50 * ((r : ℝ) + 1) / ((mainEps s) ^ 2 * p)) * α ⟨t.1 - 1, by omega⟩ ≤
          (mainGamma s / p) * alphaVec s r p ⟨t.1 - 1, by omega⟩ :=
        (mul_le_mul_of_nonneg_left (hα ⟨t.1 - 1, by omega⟩) hcoef_nn).trans
          (mul_le_mul_of_nonneg_right h50_le (alphaVec_nonneg hp.le _))
      have hval : (mainGamma s / p) * alphaVec s r p ⟨t.1 - 1, by omega⟩ =
          alphaVec s (r + 1) p t := by
        rw [alphaVec_def, alphaVec_def]
        simp only [htr_eq, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, Nat.sub_self,
          mul_zero, pow_zero, mul_one, one_mul]
        rw [mul_comm, ← pow_succ]
        congr 1
        omega
      exact hle2.trans_eq hval

end AlphaSchedule

/-! ### 2. Multi-Round Container Construction and Theorem 2.1 -/

/-- Target upper bound `min(ε² / (s² δ |V|), ε³ p / (50s))` from Claim 4.2.
-/
noncomputable def containerNormBound (s : ℕ) (V : Type*) [Fintype V] (p δ : ℝ) : ℝ :=
  min ((mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)))
    ((mainEps s) ^ 3 * p / (50 * (s : ℝ)))

lemma containerNormBound_def (s : ℕ) (V : Type*) [Fintype V] (p δ : ℝ) :
    containerNormBound s V p δ =
      min ((mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)))
        ((mainEps s) ^ 3 * p / (50 * (s : ℝ))) := by rfl

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eps_lt_nine_r {s r : ℕ} (hr : 1 ≤ r) (hrs : r + 1 ≤ s) :
    mainEps s < 1 / (9 * (r : ℝ)) := by
  rw [mainEps_def]
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have hrsR : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hrs
  exact (one_div_lt_one_div (by linarith) (by linarith)).mpr (by linarith)

private lemma sigma1_le_of_containerNormBound {s r : ℕ} (hrs : r + 1 ≤ s)
    {G : UniformMultiHypergraph (r + 1) V} {p δ : ℝ} (hp : 0 < p)
    (hbound : G.weightedDegMeasureNormSq (alphaVec s (r + 1) p) ≤ containerNormBound s V p δ) :
    G.degMeasureNormSq 1 ≤ (mainEps s) ^ 3 * p / (50 * ((r : ℝ) + 1)) := by
  have h0 : G.degMeasureNormSq 1 ≤ G.weightedDegMeasureNormSq (alphaVec s (r + 1) p) := by
    rw [UniformMultiHypergraph.weightedDegMeasureNormSq_def]
    let f : Fin (r + 1) → ℝ := fun t ↦ alphaVec s (r + 1) p t * G.degMeasureNormSq (t.1 + 1)
    have hterm : G.degMeasureNormSq 1 ≤ f 0 := by
      dsimp only [f]
      simp only [Fin.val_zero, zero_add]
      exact le_mul_of_one_le_left (G.degMeasureNormSq_nonneg 1) (one_le_alphaVec_zero p)
    refine hterm.trans (Finset.single_le_sum (f := f) (fun t _ ↦ ?_) (Finset.mem_univ 0))
    exact mul_nonneg (alphaVec_nonneg hp.le t) (G.degMeasureNormSq_nonneg _)
  have hmin : containerNormBound s V p δ ≤ (mainEps s) ^ 3 * p / (50 * (s : ℝ)) :=
    min_le_right _ _
  have hrsR : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hrs
  have hdiv : (mainEps s) ^ 3 * p / (50 * (s : ℝ)) ≤
      (mainEps s) ^ 3 * p / (50 * ((r : ℝ) + 1)) := by
    refine div_le_div_of_nonneg_left ?_ (by positivity) (by linarith)
    exact mul_nonneg (pow_nonneg (mainEps_nonneg s) 3) hp.le
  exact h0.trans (hbound.trans (hmin.trans hdiv))

/-- Base-case `(r = s)` degree-measure bound in Claim 4.2: under
eq. (2), `‖σ_{α^{(s)}}(H)‖² ≤ containerNormBound s V p δ`. -/
theorem claim_container_propties_base {s : ℕ} (hs : 1 ≤ s)
    {H : UniformMultiHypergraph s V} (hH : H.IsNonempty)
    {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hassump1 : 300 * (s : ℝ) ^ 4 *
        (∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
          H.degMeasureNormSq (t.1 + 1)) ≤
      1 / (δ * (Fintype.card V : ℝ)))
    (hassump2 : 1 / (δ * (Fintype.card V : ℝ)) ≤ p / 500) :
    H.weightedDegMeasureNormSq (alphaVec s s p) ≤ containerNormBound s V p δ := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have hsum := H.sum_vdeg
    have hpos : 0 < s * H.numEdges := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hs) hH
    have hne : (Finset.univ : Finset V).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0, Finset.sum_empty] at hsum; omega
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hexp3 : (1 + mainEps s) ^ (10 * s) ≤ 3 := by
    have h1 := pow_le_pow_left₀ (by linarith [mainEps_nonneg s])
      (Real.add_one_le_exp (mainEps s)) (10 * s)
    rw [add_comm (mainEps s) 1, ← Real.exp_nat_mul] at h1
    have hprod : ((10 * s : ℕ) : ℝ) * mainEps s = 1 := by
      rw [mainEps_def, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [ne_of_gt hsR]
    rw [hprod] at h1
    have hexp1_le : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact h1.trans hexp1_le
  have hsum_le : H.weightedDegMeasureNormSq (alphaVec s s p) ≤
      (1 + mainEps s) ^ (10 * s) *
        ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
          H.degMeasureNormSq (t.1 + 1) := by
    rw [UniformMultiHypergraph.weightedDegMeasureNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [alphaVec_def, mainGamma_eq]
    have hpow : (1 + mainEps s) ^ (10 * (s - 1 - t.1)) ≤ (1 + mainEps s) ^ (10 * s) :=
      pow_le_pow_right₀ (by linarith [mainEps_nonneg s]) (by omega)
    have hnn : 0 ≤ ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
        H.degMeasureNormSq (t.1 + 1) := by
      have hg : 0 ≤ 5000 * (s : ℝ) ^ 3 / p := div_nonneg (by positivity) hp.le
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg _))
        (H.degMeasureNormSq_nonneg _)
    calc ((s - 1).choose t.1 : ℝ) * (1 + mainEps s) ^ (10 * (s - 1 - t.1)) *
            (5000 * (s : ℝ) ^ 3 / p) ^ t.1 * H.degMeasureNormSq (t.1 + 1)
        = (1 + mainEps s) ^ (10 * (s - 1 - t.1)) *
            (((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
              H.degMeasureNormSq (t.1 + 1)) := by ring
      _ ≤ (1 + mainEps s) ^ (10 * s) *
            (((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
              H.degMeasureNormSq (t.1 + 1)) := mul_le_mul_of_nonneg_right hpow hnn
  have hS_le : ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
        H.degMeasureNormSq (t.1 + 1) ≤
      (1 / (300 * (s : ℝ) ^ 4)) * (1 / (δ * (Fintype.card V : ℝ))) := by
    have hpos300 : (0 : ℝ) < 300 * (s : ℝ) ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hassump1 (inv_nonneg.mpr hpos300.le)
    have hlhs : (300 * (s : ℝ) ^ 4)⁻¹ * (300 * (s : ℝ) ^ 4 *
        ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
          H.degMeasureNormSq (t.1 + 1)) =
        ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
          H.degMeasureNormSq (t.1 + 1) := inv_mul_cancel_left₀ hpos300.ne' _
    rw [hlhs, ← one_div] at hmul
    exact hmul
  have hb1 : H.weightedDegMeasureNormSq (alphaVec s s p) ≤
      (mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)) := by
    have hS_nn : 0 ≤ ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
        H.degMeasureNormSq (t.1 + 1) := by
      refine Finset.sum_nonneg fun t _ ↦ ?_
      have hg : 0 ≤ 5000 * (s : ℝ) ^ 3 / p := div_nonneg (by positivity) hp.le
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg _))
        (H.degMeasureNormSq_nonneg _)
    calc H.weightedDegMeasureNormSq (alphaVec s s p)
        ≤ 3 * ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
            H.degMeasureNormSq (t.1 + 1) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hexp3 hS_nn)
      _ ≤ 3 * ((1 / (300 * (s : ℝ) ^ 4)) * (1 / (δ * (Fintype.card V : ℝ)))) :=
          mul_le_mul_of_nonneg_left hS_le (by norm_num)
      _ = (mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)) := by
          rw [mainEps_def]
          field_simp [ne_of_gt hsR, ne_of_gt hδ, ne_of_gt hV_pos]
          ring
  have hb2 : (mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)) ≤
      (mainEps s) ^ 3 * p / (50 * (s : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hassump2
      (by positivity : 0 ≤ (mainEps s) ^ 2 / (s : ℝ) ^ 2)
    have hlhs : ((mainEps s) ^ 2 / (s : ℝ) ^ 2) * (1 / (δ * (Fintype.card V : ℝ))) =
        (mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)) := by ring
    have hrhs : ((mainEps s) ^ 2 / (s : ℝ) ^ 2) * (p / 500) =
        (mainEps s) ^ 3 * p / (50 * (s : ℝ)) := by
      rw [mainEps_def]
      field_simp [ne_of_gt hsR]
      ring
    rwa [hlhs, hrhs] at hmul
  rw [containerNormBound_def]
  exact le_min hb1 (hb1.trans hb2)

/-- Inductive step of Claim 4.2: if an `r`-uniform hypergraph `F` produced
by `lemma_key` from `G : UniformMultiHypergraph (r + 1) V` satisfies
`‖σ_{α^{(r)}}(F)‖ ≤ ‖σ_{alphaStar (mainEps s) p (alphaVec s r p)}(G)‖`, then `F` inherits the
squared-norm bound `‖σ_{α^{(r)}}(F)‖² ≤ containerNormBound s V p δ`. -/
theorem claim_container_propties {s r : ℕ} (hr : 1 ≤ r) (hrs : r + 1 ≤ s)
    {G : UniformMultiHypergraph (r + 1) V} {F : UniformMultiHypergraph r V}
    {p δ : ℝ} (hp : 0 < p)
    (hG_bound : G.weightedDegMeasureNormSq (alphaVec s (r + 1) p) ≤ containerNormBound s V p δ)
    (hF_norm : F.weightedDegMeasureNorm (alphaVec s r p) ≤
      G.weightedDegMeasureNorm (alphaStar (mainEps s) p (alphaVec s r p))) :
    F.weightedDegMeasureNormSq (alphaVec s r p) ≤ containerNormBound s V p δ := by
  have hα_nn : ∀ t, 0 ≤ alphaVec s r p t := alphaVec_nonneg hp.le
  have hstar_nn : ∀ t, 0 ≤ alphaStar (mainEps s) p (alphaVec s r p) t :=
    alphaStar_nonneg (mainEps_nonneg s) hp.le hα_nn
  have hsq : F.weightedDegMeasureNormSq (alphaVec s r p) ≤
      G.weightedDegMeasureNormSq (alphaStar (mainEps s) p (alphaVec s r p)) := by
    rw [← F.weightedDegMeasureNorm_sq hα_nn, ← G.weightedDegMeasureNorm_sq hstar_nn]
    exact pow_le_pow_left₀ (F.weightedDegMeasureNorm_nonneg _) hF_norm 2
  have hmono : G.weightedDegMeasureNormSq (alphaStar (mainEps s) p (alphaVec s r p)) ≤
      G.weightedDegMeasureNormSq (alphaVec s (r + 1) p) := by
    rw [UniformMultiHypergraph.weightedDegMeasureNormSq_def,
      UniformMultiHypergraph.weightedDegMeasureNormSq_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (fact_alpha_induction hr hrs hp (fun _ ↦ le_rfl) t) (G.degMeasureNormSq_nonneg _)
  exact hsq.trans (hmono.trans hG_bound)

/-- Multi-round recursive container procedure `(C1)`–`(C4)` of Section 4.3,
returning `(g(I), f*(I))` for an input `r`-uniform hypergraph `G` (`1 ≤ r ≤ s`). -/
private noncomputable def multiRound {s : ℕ} {p δ : ℝ} (hp : 0 < p) :
    ∀ (r : ℕ) (G : UniformMultiHypergraph r V),
      G.IsNonempty → r ≤ s →
      G.weightedDegMeasureNormSq (alphaVec s r p) ≤ containerNormBound s V p δ →
      Finset V → Finset V × Finset V
  | 0, _, _, _, _, _ => (∅, ∅)
  | 1, G, _, _, _, _ => (∅, Finset.univ.filter (fun v ↦ G.mult {v} = 0))
  | m + 2, G, hG, hrs, hbound, I =>
    by
      classical
      have hr : 1 ≤ m + 1 := Nat.succ_pos m
      have hε_pos : 0 < mainEps s := mainEps_pos (by omega)
      have hε_lt : mainEps s < 1 / (9 * ((m + 1 : ℕ) : ℝ)) := eps_lt_nine_r hr hrs
      have hsigma : G.degMeasureNormSq 1 ≤
          (mainEps s) ^ 3 * p / (50 * (((m + 1 : ℕ) : ℝ) + 1)) :=
        sigma1_le_of_containerNormBound hrs hp hbound
      let keyEx := lemma_key hG hε_pos hε_lt hp hsigma (alphaVec s (m + 1) p)
        (alphaVec_nonneg hp.le)
      let S' := Classical.choose keyEx
      let S'' := Classical.choose (Classical.choose_spec keyEx)
      let S := Classical.choose (Classical.choose_spec (Classical.choose_spec keyEx))
      let C := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec keyEx)))
      let F := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec keyEx))))
      exact if S I ∈ S' then
        (S I, C (S I))
      else if hF : (F (S I)).IsNonempty ∧
          (F (S I)).weightedDegMeasureNormSq (alphaVec s (m + 1) p) ≤
            containerNormBound s V p δ then
        let sub := multiRound hp (m + 1) (F (S I)) hF.1 (Nat.le_of_succ_le hrs) hF.2 I
        (S I ∪ sub.1, sub.2)
      else
        (S I, C (S I))

/-- Full specification of the multi-round procedure (Section 4.3,
including Claim 4.4). -/
private lemma multiRound_spec {s : ℕ} {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    ∀ (r : ℕ), 1 ≤ r → ∀ (G : UniformMultiHypergraph r V) (hG : G.IsNonempty) (hrs : r ≤ s)
      (hbound : G.weightedDegMeasureNormSq (alphaVec s r p) ≤ containerNormBound s V p δ),
      let b := Nat.ceil (2 * p / mainEps s * (Fintype.card V : ℝ))
      let proc := multiRound hp r G hG hrs hbound
      (∀ I : Finset V, G.IsIndep I →
        (proc I).1.card ≤ (r - 1) * b ∧
        (proc I).1 ⊆ I ∧
        I ⊆ (proc I).1 ∪ (proc I).2 ∧
        (((proc I).2).card : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ)) ∧
      (∀ I I' : Finset V, G.IsIndep I → G.IsIndep I' →
        (proc I).1 ⊆ I' → (proc I').1 ⊆ I → proc I = proc I') := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · -- Base case `r = 1`
      intro G hG hrs hbound b proc
      refine ⟨?_, fun _ _ _ _ _ _ ↦ rfl⟩
      intro I hI
      dsimp only [proc, multiRound]
      refine ⟨by simp, Finset.empty_subset I, ?_, ?_⟩
      · intro v hv
        rw [Finset.empty_union, Finset.mem_filter]
        refine ⟨Finset.mem_univ v, ?_⟩
        by_contra hne
        exact hI {v} (Nat.pos_of_ne_zero hne) (Finset.singleton_subset_iff.mpr hv)
      · let f1 : Finset V := Finset.univ.filter (fun v ↦ G.mult {v} = 0)
        let D : Finset V := Finset.univ \ f1
        have hdel0 : (G.deleteVerts D).numEdges = 0 := by
          rw [UniformMultiHypergraph.numEdges_eq_sum_univ]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          rw [UniformMultiHypergraph.deleteVerts_mult]
          split_ifs with hdisj
          · by_contra hpos
            have hcard : e.card = 1 := G.card_eq_of_pos (Nat.pos_of_ne_zero hpos)
            rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
            have hvD : v ∈ D := by
              simp only [D, f1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
              exact hpos
            exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self v) hvD
          · rfl
        have hdm := lemma_degree_measure hG le_rfl (zero_lt_one : (0 : ℝ) < 1)
          (D := D) (by simp [hdel0])
        simp only [Nat.zero_add, Nat.cast_one, div_one, one_pow, one_mul] at hdm
        have hnorm_pos : 0 < G.degMeasureNormSq 1 := by
          have hlow := (fact_codegree_measure_norm_bounds hG le_rfl).1
          have he_pos : (0 : ℝ) < (G.numEdges : ℝ) := G.numEdges_cast_pos hG
          have hpos2 : (0 : ℝ) < 1 / (((1 : ℕ).choose 1 : ℝ) * (G.numEdges : ℝ)) := by
            simp only [Nat.choose_self, Nat.cast_one, one_mul]
            exact div_pos one_pos he_pos
          exact lt_of_lt_of_le (lt_of_lt_of_le hpos2 (le_max_right _ _)) hlow
        have hnorm_eq : G.degMeasureNormSq 1 = G.weightedDegMeasureNormSq (alphaVec s 1 p) := by
          rw [UniformMultiHypergraph.weightedDegMeasureNormSq_def, Fin.sum_univ_one]
          simp [alphaVec_one_zero]
        have hnorm_le : G.degMeasureNormSq 1 ≤ 1 / (δ * (Fintype.card V : ℝ)) := by
          rw [hnorm_eq]
          have hm1 : containerNormBound s V p δ ≤
              (mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)) := min_le_left _ _
          have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
          have hnum : (mainEps s) ^ 2 / (s : ℝ) ^ 2 ≤ 1 := by
            rw [mainEps_def, div_le_one (by positivity)]
            have h2 : 1 / (10 * (s : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            calc (1 / (10 * (s : ℝ))) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
              _ ≤ (s : ℝ) ^ 2 := by nlinarith
          have hstep : (mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)) ≤
              1 / (δ * (Fintype.card V : ℝ)) := by
            rw [show (mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)) =
              ((mainEps s) ^ 2 / (s : ℝ) ^ 2) * (1 / (δ * (Fintype.card V : ℝ))) by ring]
            exact mul_le_of_le_one_left (by positivity) hnum
          exact hbound.trans (hm1.trans hstep)
        have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
          have hsum := G.sum_vdeg
          have hne : (Finset.univ : Finset V).Nonempty := by
            by_contra h0
            rw [Finset.not_nonempty_iff_eq_empty] at h0
            rw [h0, Finset.sum_empty] at hsum
            have hmul_pos : 0 < (0 + 1) * G.numEdges := Nat.mul_pos (Nat.succ_pos 0) hG
            rw [← hsum] at hmul_pos
            exact Nat.lt_irrefl 0 hmul_pos
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
        have hD_ge : δ * (Fintype.card V : ℝ) ≤ (D.card : ℝ) := by
          have hinv : δ * (Fintype.card V : ℝ) ≤ (G.degMeasureNormSq 1)⁻¹ := by
            rw [le_inv_comm₀ (mul_pos hδ hV_pos) hnorm_pos]
            simpa [one_div] using hnorm_le
          exact hinv.trans hdm
        have hcardD : (D.card : ℝ) = (Fintype.card V : ℝ) - (f1.card : ℝ) := by
          have hd : D.card = Fintype.card V - f1.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ f1), Finset.card_univ]
          rw [hd, Nat.cast_sub (Finset.card_le_univ f1)]
        change (f1.card : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ)
        linarith
    · -- Inductive step `r = m + 1 ≥ 1`, so `r + 1 = m + 2`
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr_pos
      intro G hG hrs hbound b proc
      classical
      have hr1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hε_pos : 0 < mainEps s := mainEps_pos (by omega)
      have hε_lt : mainEps s < 1 / (9 * ((m + 1 : ℕ) : ℝ)) := eps_lt_nine_r hr1 hrs
      have hsigma : G.degMeasureNormSq 1 ≤
          (mainEps s) ^ 3 * p / (50 * (((m + 1 : ℕ) : ℝ) + 1)) :=
        sigma1_le_of_containerNormBound hrs hp hbound
      let keyEx := lemma_key hG hε_pos hε_lt hp hsigma (alphaVec s (m + 1) p)
        (alphaVec_nonneg hp.le)
      set S' := Classical.choose keyEx
      set S'' := Classical.choose (Classical.choose_spec keyEx)
      set S := Classical.choose (Classical.choose_spec (Classical.choose_spec keyEx))
      set C := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec keyEx)))
      set F := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec keyEx))))
      have hkey : Disjoint S' S'' ∧
          (∀ T ∈ S' ∪ S'', T.card ≤ b) ∧
          (∀ I : Finset V, G.IsIndep I →
            (S I ∈ S' ∪ S'' ∧ S I ⊆ I) ∧
            (S I ∈ S' →
              I \ S I ⊆ C (S I) ∧
              (mainEps s) ^ 2 / ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 * G.degMeasureNormSq 1) ≤
                (Fintype.card V : ℝ) - ((C (S I)).card : ℝ)) ∧
            (S I ∈ S'' →
              (F (S I)).IsNonempty ∧
              (F (S I)).IsIndep I ∧
              (F (S I)).weightedDegMeasureNorm (alphaVec s (m + 1) p) ≤
                G.weightedDegMeasureNorm (alphaStar (mainEps s) p (alphaVec s (m + 1) p)))) ∧
          (∀ I I' : Finset V, G.IsIndep I → G.IsIndep I' →
            S I ⊆ I' → S I' ⊆ I → S I = S I') :=
        Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec keyEx))))
      have hproc_eq : ∀ I : Finset V, proc I =
          if S I ∈ S' then (S I, C (S I))
          else if hF : (F (S I)).IsNonempty ∧
              (F (S I)).weightedDegMeasureNormSq (alphaVec s (m + 1) p) ≤
                containerNormBound s V p δ then
            let sub := multiRound hp (m + 1) (F (S I)) hF.1 (Nat.le_of_succ_le hrs) hF.2 I
            (S I ∪ sub.1, sub.2)
          else (S I, C (S I)) := fun _ ↦ rfl
      have hbranch : ∀ (T : Finset V), T ∉ S' →
          ∀ (hFT : (F T).IsNonempty ∧
              (F T).weightedDegMeasureNormSq (alphaVec s (m + 1) p) ≤ containerNormBound s V p δ)
            (J : Finset V), S J = T →
            proc J =
              (T ∪ (multiRound hp (m + 1) (F T) hFT.1 (Nat.le_of_succ_le hrs) hFT.2 J).1,
                (multiRound hp (m + 1) (F T) hFT.1 (Nat.le_of_succ_le hrs) hFT.2 J).2) := by
        intro T hT hFT J hSJ
        subst hSJ
        rw [hproc_eq J]
        split_ifs
        rfl
      have hF_good : ∀ {I : Finset V}, G.IsIndep I → S I ∉ S' →
          S I ∈ S'' ∧ (F (S I)).IsIndep I ∧
          ((F (S I)).IsNonempty ∧
            (F (S I)).weightedDegMeasureNormSq (alphaVec s (m + 1) p) ≤
              containerNormBound s V p δ) := by
        intro I hI hnotS'
        have hmem_u := (hkey.2.2.1 I hI).1.1
        have hSI'' : S I ∈ S'' := by
          rcases Finset.mem_union.mp hmem_u with h1 | h2
          · exact absurd h1 hnotS'
          · exact h2
        rcases (hkey.2.2.1 I hI).2.2 hSI'' with ⟨hF_ne, hF_indep, hF_norm⟩
        exact ⟨hSI'', hF_indep, hF_ne, claim_container_propties hr1 hrs hp hbound hF_norm⟩
      have hSI_sub_proc : ∀ {I : Finset V}, G.IsIndep I → S I ⊆ (proc I).1 := by
        intro I hI
        rw [hproc_eq I]
        split_ifs with h1 h2
        · exact Subset.rfl
        · exact Finset.subset_union_left
        · exact Subset.rfl
      refine ⟨?_, ?_⟩
      · intro I hI
        have hSI_b : (S I).card ≤ b := hkey.2.1 (S I) (hkey.2.2.1 I hI).1.1
        have hSI_sub : S I ⊆ I := (hkey.2.2.1 I hI).1.2
        by_cases hSI' : S I ∈ S'
        · rw [hproc_eq I]
          simp only [hSI', ↓reduceIte]
          rcases (hkey.2.2.1 I hI).2.1 hSI' with ⟨hsdiff, hC_bound⟩
          refine ⟨?_, hSI_sub, ?_, ?_⟩
          · calc (S I).card ≤ 1 * b := by simpa using hSI_b
              _ ≤ (m + 1) * b := Nat.mul_le_mul_right b hr1
          · intro u hu
            by_cases huS : u ∈ S I
            · exact Finset.mem_union_left _ huS
            · exact Finset.mem_union_right _ (hsdiff (Finset.mem_sdiff.mpr ⟨hu, huS⟩))
          · have hnorm_pos : 0 < G.degMeasureNormSq 1 := by
              have hlow := (fact_codegree_measure_norm_bounds hG (by omega : 1 ≤ m + 2)).1
              have he_pos : (0 : ℝ) < (G.numEdges : ℝ) := G.numEdges_cast_pos hG
              have hch : (0 : ℝ) < ((m + 2).choose 1 : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos (by omega : 1 ≤ m + 2))
              exact lt_of_lt_of_le (lt_of_lt_of_le (div_pos one_pos (mul_pos hch he_pos))
                (le_max_right _ _)) hlow
            have hnorm_le : G.degMeasureNormSq 1 ≤
                (mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ)) := by
              have h0 : G.degMeasureNormSq 1 ≤
                  G.weightedDegMeasureNormSq (alphaVec s (m + 2) p) := by
                rw [UniformMultiHypergraph.weightedDegMeasureNormSq_def]
                let f : Fin (m + 2) → ℝ :=
                  fun t ↦ alphaVec s (m + 2) p t * G.degMeasureNormSq (t.1 + 1)
                have hterm : G.degMeasureNormSq 1 ≤ f 0 := by
                  dsimp only [f]
                  simp only [Fin.val_zero, zero_add]
                  exact le_mul_of_one_le_left (G.degMeasureNormSq_nonneg 1)
                    (one_le_alphaVec_zero p)
                refine hterm.trans
                  (Finset.single_le_sum (f := f) (fun t _ ↦ ?_) (Finset.mem_univ 0))
                exact mul_nonneg (alphaVec_nonneg hp.le t) (G.degMeasureNormSq_nonneg _)
              exact h0.trans (hbound.trans (min_le_left _ _))
            have hrsR : ((m + 1 : ℕ) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hrs
            have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
              have hsum := G.sum_vdeg
              have hne : (Finset.univ : Finset V).Nonempty := by
                by_contra h0
                rw [Finset.not_nonempty_iff_eq_empty] at h0
                rw [h0, Finset.sum_empty] at hsum
                have hmul_pos : 0 < (m + Nat.succ 0 + 1) * G.numEdges :=
                  Nat.mul_pos (Nat.succ_pos _) hG
                rw [← hsum] at hmul_pos
                exact Nat.lt_irrefl 0 hmul_pos
              exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
            have hden_le : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * G.degMeasureNormSq 1 ≤
                (mainEps s) ^ 2 / (δ * (Fintype.card V : ℝ)) := by
              have hsq_le : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (s : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hrsR 2
              have hm1 := mul_le_mul hsq_le hnorm_le (G.degMeasureNormSq_nonneg 1) (sq_nonneg _)
              have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hrsR
              have hrhs : (s : ℝ) ^ 2 *
                  ((mainEps s) ^ 2 / ((s : ℝ) ^ 2 * δ * (Fintype.card V : ℝ))) =
                  (mainEps s) ^ 2 / (δ * (Fintype.card V : ℝ)) := by
                field_simp [ne_of_gt hs_pos, ne_of_gt hδ, ne_of_gt hV_pos]
              rwa [hrhs] at hm1
            have hdeltaV : δ * (Fintype.card V : ℝ) ≤
                (mainEps s) ^ 2 / ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 * G.degMeasureNormSq 1) := by
              rw [le_div_iff₀ (mul_pos (by positivity) hnorm_pos)]
              have hm2 := mul_le_mul_of_nonneg_left hden_le (mul_pos hδ hV_pos).le
              have hrhs2 : (δ * (Fintype.card V : ℝ)) *
                  ((mainEps s) ^ 2 / (δ * (Fintype.card V : ℝ))) = (mainEps s) ^ 2 :=
                mul_div_cancel₀ _ (mul_pos hδ hV_pos).ne'
              rwa [hrhs2] at hm2
            linarith [hdeltaV.trans hC_bound]
        · rcases hF_good hI hSI' with ⟨_, hF_indep, hF⟩
          rw [hbranch (S I) hSI' hF I rfl]
          have ih_spec := (ih hr1 (F (S I)) hF.1 (Nat.le_of_succ_le hrs) hF.2).1 I hF_indep
          let sub1 := (multiRound hp (m + 1) (F (S I)) hF.1 (Nat.le_of_succ_le hrs) hF.2 I).1
          refine ⟨?_, Finset.union_subset hSI_sub ih_spec.2.1, ?_, ih_spec.2.2.2⟩
          · calc (S I ∪ sub1).card ≤ (S I).card + sub1.card := Finset.card_union_le _ _
              _ ≤ b + m * b := Nat.add_le_add hSI_b ih_spec.1
              _ = (m + 1) * b := by ring
          · exact ih_spec.2.2.1.trans
              (Finset.union_subset_union_left Finset.subset_union_right)
      · intro I I' hI hI' hsub1 hsub2
        have hS1 : S I ⊆ I' := (hSI_sub_proc hI).trans hsub1
        have hS2 : S I' ⊆ I := (hSI_sub_proc hI').trans hsub2
        have hSeq : S I = S I' := hkey.2.2.2 I I' hI hI' hS1 hS2
        by_cases hSI' : S I ∈ S'
        · have hSI'' : S I' ∈ S' := hSeq ▸ hSI'
          rw [hproc_eq I, hproc_eq I']
          simp only [hSI', hSI'', ↓reduceIte]
          rw [hSeq]
        · have hSI'' : S I' ∉ S' := hSeq ▸ hSI'
          rcases hF_good hI hSI' with ⟨_, hFI, hF1⟩
          have hFI' : (F (S I)).IsIndep I' := hSeq.symm ▸ (hF_good hI' hSI'').2.1
          have hp1 := hbranch (S I) hSI' hF1 I rfl
          have hp2 := hbranch (S I) hSI' hF1 I' hSeq.symm
          have hsub_ih1 :
              (multiRound hp (m + 1) (F (S I)) hF1.1 (Nat.le_of_succ_le hrs) hF1.2 I).1 ⊆ I' := by
            have hfst : (proc I).1 = S I ∪
                (multiRound hp (m + 1) (F (S I)) hF1.1 (Nat.le_of_succ_le hrs) hF1.2 I).1 :=
              congr_arg Prod.fst hp1
            exact Finset.subset_union_right.trans (hfst ▸ hsub1)
          have hsub_ih2 :
              (multiRound hp (m + 1) (F (S I)) hF1.1 (Nat.le_of_succ_le hrs) hF1.2 I').1 ⊆ I := by
            have hfst : (proc I').1 = S I ∪
                (multiRound hp (m + 1) (F (S I)) hF1.1 (Nat.le_of_succ_le hrs) hF1.2 I').1 :=
              congr_arg Prod.fst hp2
            exact Finset.subset_union_right.trans (hfst ▸ hsub2)
          have hsub_eq := (ih hr1 (F (S I)) hF1.1 (Nat.le_of_succ_le hrs) hF1.2).2 I I'
            hFI hFI' hsub_ih1 hsub_ih2
          rw [hp1, hp2, hsub_eq]

end MainTheorem

/-- Decomposition claim (Claim 4.4): for any maps `g, fStar` satisfying
mutual subset consistency `(g I ⊆ I' → g I' ⊆ I → g I = g I' ∧ fStar I = fStar I')` and `g I ⊆ I`
on independent sets, `fStar` factors through `g` as `fStar I = f (g I)`. -/
theorem claim_f_star_decomposes {s : ℕ} {V : Type*} (H : UniformMultiHypergraph s V)
    (g fStar : Finset V → Finset V)
    (hg_sub : ∀ I, H.IsIndep I → g I ⊆ I)
    (hcons : ∀ I I', H.IsIndep I → H.IsIndep I' →
      g I ⊆ I' → g I' ⊆ I → g I = g I' ∧ fStar I = fStar I') :
    ∃ f : Finset V → Finset V, ∀ I, H.IsIndep I → f (g I) = fStar I := by
  classical
  let f : Finset V → Finset V := fun T ↦
    if h : ∃ I : Finset V, H.IsIndep I ∧ g I = T then fStar (Classical.choose h) else ∅
  refine ⟨f, fun I hI ↦ ?_⟩
  have hex : ∃ J : Finset V, H.IsIndep J ∧ g J = g I := ⟨I, hI, rfl⟩
  dsimp only [f]
  simp only [hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨hJ, hgJ⟩
  have h1 : g (Classical.choose hex) ⊆ I := hgJ.trans_subset (hg_sub I hI)
  have h2 : g I ⊆ Classical.choose hex := hgJ.symm.trans_subset (hg_sub _ hJ)
  exact (hcons _ I hJ hI h1 h2).2

/-- The main technical degree-measure container theorem (Theorem 2.1). -/
theorem thm_main {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformMultiHypergraph s V} (hH : H.IsNonempty)
    {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hassump1 : 300 * (s : ℝ) ^ 4 *
        (∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
          H.degMeasureNormSq (t.1 + 1)) ≤
      1 / (δ * (Fintype.card V : ℝ)))
    (hassump2 : 1 / (δ * (Fintype.card V : ℝ)) ≤ p / 500) :
    ∃ (𝒮 : Finset (Finset V)) (f g : Finset V → Finset V),
      (∀ T ∈ 𝒮, (T.card : ℝ) ≤ 30 * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ)) ∧
      (∀ I : Finset V, H.IsIndep I →
        g I ∈ 𝒮 ∧
        g I ⊆ I ∧
        I ⊆ g I ∪ f (g I) ∧
        ((f (g I)).card : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ)) ∧
      (∀ I I' : Finset V, H.IsIndep I → H.IsIndep I' →
        g I ⊆ I' → g I' ⊆ I → g I = g I') := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · -- Vacuous `s = 0` case: `0 < H.mult ∅`, so `H` has no independent sets.
    have hmult0 : 0 < H.mult ∅ := by
      have he : (0 : ℕ) < H.numEdges := hH
      rw [UniformMultiHypergraph.numEdges_def, Finset.powersetCard_zero, Finset.sum_singleton] at he
      exact he
    refine ⟨∅, fun _ ↦ ∅, fun _ ↦ ∅, by simp, fun I hI ↦ ?_, fun I _ hI _ _ _ ↦ ?_⟩
    · exact absurd (Finset.empty_subset I) (hI ∅ hmult0)
    · exact absurd (Finset.empty_subset I) (hI ∅ hmult0)
  · have hs1 : 1 ≤ s := hs_pos
    have hbase := claim_container_propties_base hs1 hH hp hδ hassump1 hassump2
    have hspec := multiRound_spec (V := V) hp hδ s hs1 H hH le_rfl hbase
    let proc := multiRound hp s H hH le_rfl hbase
    let g : Finset V → Finset V := fun I ↦ (proc I).1
    let fStar : Finset V → Finset V := fun I ↦ (proc I).2
    have hcons : ∀ I I', H.IsIndep I → H.IsIndep I' →
        g I ⊆ I' → g I' ⊆ I → g I = g I' ∧ fStar I = fStar I' := by
      intro I I' hI hI' h1 h2
      have heq := hspec.2 I I' hI hI' h1 h2
      exact ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩
    rcases claim_f_star_decomposes H g fStar (fun I hI ↦ (hspec.1 I hI).2.1) hcons with ⟨f, hf_eq⟩
    -- Establish `p * |V| ≥ 1` to bound `(s - 1) * ⌈2p|V|/ε⌉₊ ≤ 30 s² p |V|`
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have hsum := H.sum_vdeg
      have hne : (Finset.univ : Finset V).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        rw [h0, Finset.sum_empty] at hsum
        have : 0 < s * H.numEdges := Nat.mul_pos hs_pos hH
        omega
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hpV_ge_one : 1 ≤ p * (Fintype.card V : ℝ) := by
      have hlow1 : 1 / (Fintype.card V : ℝ) ≤ H.degMeasureNormSq 1 := by
        have hb := (fact_codegree_measure_norm_bounds hH hs1).1
        have hch : ((Fintype.card V).choose 1 : ℝ) = (Fintype.card V : ℝ) := by simp
        simpa [hch] using (le_max_left _ _).trans hb
      have ht0 : H.degMeasureNormSq 1 ≤
          ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
            H.degMeasureNormSq (t.1 + 1) := by
        let f : Fin s → ℝ := fun t ↦
          ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 * H.degMeasureNormSq (t.1 + 1)
        let t0 : Fin s := ⟨0, hs_pos⟩
        have h0 : H.degMeasureNormSq 1 = f t0 := by
          simp [f, t0]
        rw [h0]
        refine Finset.single_le_sum (f := f) (fun t _ ↦ ?_) (Finset.mem_univ t0)
        have hg : 0 ≤ 5000 * (s : ℝ) ^ 3 / p := div_nonneg (by positivity) hp.le
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg _))
          (H.degMeasureNormSq_nonneg _)
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have h300 : 300 / (Fintype.card V : ℝ) ≤ p / 500 := by
        calc 300 / (Fintype.card V : ℝ)
            = 300 * 1 * (1 / (Fintype.card V : ℝ)) := by ring
          _ ≤ 300 * (s : ℝ) ^ 4 * H.degMeasureNormSq 1 := by
              refine mul_le_mul ?_ hlow1 (by positivity) (by positivity)
              have : (1 : ℝ) ≤ (s : ℝ) ^ 4 := one_le_pow₀ hsR
              linarith
          _ ≤ 300 * (s : ℝ) ^ 4 *
                ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
                  H.degMeasureNormSq (t.1 + 1) :=
              mul_le_mul_of_nonneg_left ht0 (by positivity)
          _ ≤ p / 500 := hassump1.trans hassump2
      have hmul := mul_le_mul_of_nonneg_right h300 hV_pos.le
      rw [div_mul_cancel₀ _ hV_pos.ne'] at hmul
      linarith [show (p / 500) * (Fintype.card V : ℝ) = (p * (Fintype.card V : ℝ)) / 500 by ring]
    have hb_card : ∀ I, H.IsIndep I →
        ((g I).card : ℝ) ≤ 30 * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ) := by
      intro I hI
      have hcard_nat := (hspec.1 I hI).1
      have hcardR : ((g I).card : ℝ) ≤
          ((s - 1 : ℕ) : ℝ) * (Nat.ceil (2 * p / mainEps s * (Fintype.card V : ℝ)) : ℝ) := by
        exact_mod_cast hcard_nat
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hs_sub : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
      have harg : 2 * p / mainEps s * (Fintype.card V : ℝ) =
          20 * (s : ℝ) * (p * (Fintype.card V : ℝ)) := by
        rw [mainEps_def]
        have hs_ne : (s : ℝ) ≠ 0 := by linarith
        field_simp [hs_ne]
        ring
      have hceil_le : (Nat.ceil (2 * p / mainEps s * (Fintype.card V : ℝ)) : ℝ) ≤
          30 * (s : ℝ) * p * (Fintype.card V : ℝ) := by
        rw [harg]
        have hlt := Nat.ceil_lt_add_one (by positivity :
          0 ≤ 20 * (s : ℝ) * (p * (Fintype.card V : ℝ)))
        have h1_le : (1 : ℝ) ≤ 10 * (s : ℝ) * (p * (Fintype.card V : ℝ)) := by nlinarith
        linarith
      calc ((g I).card : ℝ)
          ≤ ((s - 1 : ℕ) : ℝ) * (Nat.ceil (2 * p / mainEps s * (Fintype.card V : ℝ)) : ℝ) := hcardR
        _ ≤ (s : ℝ) * (30 * (s : ℝ) * p * (Fintype.card V : ℝ)) :=
            mul_le_mul hs_sub hceil_le (Nat.cast_nonneg _) (by positivity)
        _ = 30 * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ) := by ring
    let 𝒮 : Finset (Finset V) :=
      ((Finset.univ : Finset V).powerset.filter (fun I ↦ H.IsIndep I)).image g
    refine ⟨𝒮, f, g, ?_, ?_, fun I I' hI hI' h1 h2 ↦ (hcons I I' hI hI' h1 h2).1⟩
    · intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨I, hImem, rfl⟩
      exact hb_card I (Finset.mem_filter.mp hImem).2
    · intro I hI
      have hImem : I ∈ (Finset.univ : Finset V).powerset.filter (fun J ↦ H.IsIndep J) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I), hI⟩
      have hsp := hspec.1 I hI
      refine ⟨Finset.mem_image_of_mem g hImem, hsp.2.1, ?_, ?_⟩
      · rw [hf_eq I hI]; exact hsp.2.2.1
      · rw [hf_eq I hI]; exact hsp.2.2.2

/-! ### 3. Simplified Maximum-Degree Container Theorem (Theorem 1.1) -/

section SimpleVersion

private lemma sum_three_twentieths_pow_le (m : ℕ) :
    ∑ k ∈ Finset.range m, ((3 : ℝ) / 20) ^ k ≤ 2 := by
  have h17 : (17 / 20 : ℝ) * ∑ k ∈ Finset.range m, ((3 : ℝ) / 20) ^ k =
      1 - ((3 : ℝ) / 20) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hnn : 0 ≤ ((3 : ℝ) / 20) ^ m := by positivity
  linarith

/-- Simplified maximum-degree basic container theorem (Theorem 1.1). Because
`thm_main` holds for all `p > 0`, this bound holds for all `q > 0` without requiring `q < 1`. -/
theorem thm_main_simple {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hs : 1 ≤ s) {H : UniformMultiHypergraph s V} (hH : H.IsNonempty)
    {q K : ℝ} (hq : 0 < q) (hK : 0 < K)
    (hqV : 10 ^ 8 * (s : ℝ) ^ 6 * K ≤ q * (Fintype.card V : ℝ))
    (hDelta : ∀ t : ℕ, 1 ≤ t → t ≤ s →
      (H.maxDeg t : ℝ) ≤
        K * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H.numEdges : ℝ) / (Fintype.card V : ℝ)) :
    let δ := (10 ^ 3 * (s : ℝ) ^ 4 * K)⁻¹
    ∃ (𝒮 : Finset (Finset V)) (f g : Finset V → Finset V),
      (∀ T ∈ 𝒮, (T.card : ℝ) ≤ q * (Fintype.card V : ℝ)) ∧
      (∀ I : Finset V, H.IsIndep I →
        g I ∈ 𝒮 ∧
        g I ⊆ I ∧
        I ⊆ g I ∪ f (g I) ∧
        ((f (g I)).card : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ)) ∧
      (∀ I I' : Finset V, H.IsIndep I → H.IsIndep I' →
        g I ⊆ I' → g I' ⊆ I → g I = g I') := by
  intro δ
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have hpos : 0 < q * (Fintype.card V : ℝ) := lt_of_lt_of_le (by positivity) hqV
    exact pos_of_mul_pos_right hpos hq.le
  have he_pos : (0 : ℝ) < (H.numEdges : ℝ) := H.numEdges_cast_pos hH
  set p : ℝ := q / (30 * (s : ℝ) ^ 2)
  have hp : 0 < p := by positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hassump1 : 300 * (s : ℝ) ^ 4 *
        (∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
          H.degMeasureNormSq (t.1 + 1)) ≤
      1 / (δ * (Fintype.card V : ℝ)) := by
    have hterm_le : ∀ t : Fin s,
        ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
            H.degMeasureNormSq (t.1 + 1) ≤
          (K / (Fintype.card V : ℝ)) * ((3 : ℝ) / 20) ^ t.1 := by
      intro t
      have ht_le : t.1 + 1 ≤ s := Nat.succ_le_of_lt t.2
      have hnorm := (fact_codegree_measure_norm_bounds hH ht_le).2
      have hdel := hDelta (t.1 + 1) (Nat.succ_pos _) ht_le
      simp only [Nat.add_sub_cancel] at hdel
      have hch_pos : (0 : ℝ) < (s.choose (t.1 + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos ht_le)
      have hbin : ((s - 1).choose t.1 : ℝ) / (s.choose (t.1 + 1) : ℝ) ≤ 1 := by
        rw [div_le_one hch_pos]
        have heq : s * (s - 1).choose t.1 = (t.1 + 1) * s.choose (t.1 + 1) := by
          have hs1 : (s - 1) + 1 = s := by omega
          have hc := Nat.add_one_mul_choose_eq (s - 1) t.1
          rw [hs1, mul_comm (s.choose (t.1 + 1))] at hc
          exact hc
        have hle_nat : s * (s - 1).choose t.1 ≤ s * s.choose (t.1 + 1) := by
          rw [heq]; exact Nat.mul_le_mul_right _ ht_le
        exact_mod_cast Nat.le_of_mul_le_mul_left hle_nat (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
      have hnorm2 : H.degMeasureNormSq (t.1 + 1) ≤
          (K / (Fintype.card V : ℝ)) * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ t.1 /
            (s.choose (t.1 + 1) : ℝ) := by
        have hd1 := div_le_div_of_nonneg_right hdel (mul_pos hch_pos he_pos).le
        have hd2 : (K * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ t.1 * (H.numEdges : ℝ) /
              (Fintype.card V : ℝ)) / ((s.choose (t.1 + 1) : ℝ) * (H.numEdges : ℝ)) =
            (K / (Fintype.card V : ℝ)) * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ t.1 /
              (s.choose (t.1 + 1) : ℝ) := by
          field_simp [ne_of_gt hV_pos, ne_of_gt hch_pos, ne_of_gt he_pos]
        exact hnorm.trans (hd1.trans_eq hd2)
      have hprod_pow : (5000 * (s : ℝ) ^ 3 / p) ^ t.1 * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ t.1 =
          ((3 : ℝ) / 20) ^ t.1 := by
        rw [← mul_pow]
        congr 1
        dsimp only [p]
        field_simp [ne_of_gt hq, ne_of_gt hsR]
        norm_num
      have hcoef_nn : 0 ≤ ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 :=
        mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (div_nonneg (by positivity : 0 ≤ 5000 * (s : ℝ) ^ 3) hp.le) t.1)
      have hmul := mul_le_mul_of_nonneg_left hnorm2 hcoef_nn
      calc ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
              H.degMeasureNormSq (t.1 + 1)
          ≤ ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
              ((K / (Fintype.card V : ℝ)) * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ t.1 /
                (s.choose (t.1 + 1) : ℝ)) := hmul
        _ = (((s - 1).choose t.1 : ℝ) / (s.choose (t.1 + 1) : ℝ)) *
              ((K / (Fintype.card V : ℝ)) *
                ((5000 * (s : ℝ) ^ 3 / p) ^ t.1 * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ t.1)) := by ring
        _ = (((s - 1).choose t.1 : ℝ) / (s.choose (t.1 + 1) : ℝ)) *
              ((K / (Fintype.card V : ℝ)) * ((3 : ℝ) / 20) ^ t.1) := by rw [hprod_pow]
        _ ≤ 1 * ((K / (Fintype.card V : ℝ)) * ((3 : ℝ) / 20) ^ t.1) :=
            mul_le_mul_of_nonneg_right hbin (by positivity)
        _ = (K / (Fintype.card V : ℝ)) * ((3 : ℝ) / 20) ^ t.1 := one_mul _
    have hsum_le : ∑ t : Fin s,
          ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
            H.degMeasureNormSq (t.1 + 1) ≤
        2 * K / (Fintype.card V : ℝ) := by
      calc ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
              H.degMeasureNormSq (t.1 + 1)
          ≤ ∑ t : Fin s, (K / (Fintype.card V : ℝ)) * ((3 : ℝ) / 20) ^ t.1 :=
            Finset.sum_le_sum fun t _ ↦ hterm_le t
        _ = (K / (Fintype.card V : ℝ)) * ∑ k ∈ Finset.range s, ((3 : ℝ) / 20) ^ k := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ ((3 : ℝ) / 20) ^ k)]
        _ ≤ (K / (Fintype.card V : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_three_twentieths_pow_le s) (by positivity)
        _ = 2 * K / (Fintype.card V : ℝ) := by ring
    have hrhs_eq : 1 / (δ * (Fintype.card V : ℝ)) =
        10 ^ 3 * (s : ℝ) ^ 4 * K / (Fintype.card V : ℝ) := by
      dsimp only [δ]
      field_simp [ne_of_gt hsR, ne_of_gt hK, ne_of_gt hV_pos]
    rw [hrhs_eq]
    calc 300 * (s : ℝ) ^ 4 *
            ∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
              H.degMeasureNormSq (t.1 + 1)
        ≤ 300 * (s : ℝ) ^ 4 * (2 * K / (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 600 * ((s : ℝ) ^ 4 * K / (Fintype.card V : ℝ)) := by ring
      _ ≤ 10 ^ 3 * ((s : ℝ) ^ 4 * K / (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ 3 * (s : ℝ) ^ 4 * K / (Fintype.card V : ℝ) := by ring
  have hassump2 : 1 / (δ * (Fintype.card V : ℝ)) ≤ p / 500 := by
    dsimp only [δ, p]
    rw [div_le_div_iff₀ (mul_pos (by positivity) hV_pos) (by norm_num)]
    have h1 : (q / (30 * (s : ℝ) ^ 2)) * ((10 ^ 3 * (s : ℝ) ^ 4 * K)⁻¹ * (Fintype.card V : ℝ)) =
        (q * (Fintype.card V : ℝ)) / (30000 * (s : ℝ) ^ 6 * K) := by
      field_simp [ne_of_gt hsR, ne_of_gt hK]
      ring
    rw [one_mul, h1, le_div_iff₀ (by positivity)]
    have hcoef : 500 * (30000 * (s : ℝ) ^ 6 * K) ≤ 10 ^ 8 * (s : ℝ) ^ 6 * K := by
      rw [show 500 * (30000 * (s : ℝ) ^ 6 * K) = (500 * 30000) * ((s : ℝ) ^ 6 * K) by ring,
        show 10 ^ 8 * (s : ℝ) ^ 6 * K = (10 ^ 8 : ℝ) * ((s : ℝ) ^ 6 * K) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hcoef.trans hqV
  rcases thm_main hH hp hδ hassump1 hassump2 with ⟨𝒮, f, g, hcard, hcov, hcons⟩
  refine ⟨𝒮, f, g, fun T hT ↦ ?_, hcov, hcons⟩
  have h1 := hcard T hT
  have heq : 30 * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ) = q * (Fintype.card V : ℝ) := by
    dsimp only [p]
    field_simp [ne_of_gt hsR]
  rwa [heq] at h1

end SimpleVersion

/-! ### 4. Canonical `TauCeti.UniformHypergraph` Bridge and Container Theorems -/

section UniformHypergraphBridge

namespace UniformMultiHypergraph

/-- Canonical embedding of a simple `r`-uniform hypergraph (`TauCeti.UniformHypergraph r V`) as an
`r`-uniform multi-hypergraph with `{0, 1}` edge multiplicities. -/
def ofUniformHypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) : UniformMultiHypergraph r V :=
  ofSimpleEdges H.edges H.edge_card

lemma ofUniformHypergraph_def {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) :
    ofUniformHypergraph H = ofSimpleEdges H.edges H.edge_card := by rfl

@[simp, grind =]
lemma ofUniformHypergraph_mult {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (e : Finset V) :
    (ofUniformHypergraph H).mult e = if e ∈ H.edges then 1 else 0 := by
  simp [ofUniformHypergraph_def]

@[simp, grind =]
lemma numEdges_ofUniformHypergraph {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) :
    (ofUniformHypergraph H).numEdges = H.edges.card :=
  numEdges_ofSimpleEdges H.edges H.edge_card

@[grind =]
lemma isNonempty_ofUniformHypergraph_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) :
    (ofUniformHypergraph H).IsNonempty ↔ H.edges.Nonempty := by
  rw [isNonempty_iff, numEdges_ofUniformHypergraph, Finset.card_pos]

@[grind =]
lemma isIndep_ofUniformHypergraph_iff {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (I : Finset V) :
    (ofUniformHypergraph H).IsIndep I ↔ H.IsStrongIndep I := by
  rw [isIndep_iff, TauCeti.UniformHypergraph.isStrongIndep_iff]
  refine ⟨fun h e he ↦ h e (by simp [he]), fun h e he ↦ ?_⟩
  simp only [ofUniformHypergraph_mult] at he
  split_ifs at he with hmem
  · exact h e hmem
  · omega

@[simp, grind =]
lemma deg_ofUniformHypergraph {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (T : Finset V) :
    (ofUniformHypergraph H).deg T = H.codegree T := by
  rw [deg_eq_sum_univ, TauCeti.UniformHypergraph.codegree_def, Finset.card_eq_sum_ones,
    Finset.sum_filter,
    ← Finset.sum_subset (Finset.subset_univ H.edges) (fun e _ he ↦ by simp [he])]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  simp [he]

@[simp, grind =]
lemma induce_ofUniformHypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (W : Finset V) :
    (ofUniformHypergraph H).induce W = ofUniformHypergraph (H.induce W) := by
  ext e
  simp only [induce_mult, ofUniformHypergraph_mult, TauCeti.UniformHypergraph.mem_induce_edges_iff]
  by_cases heW : e ⊆ W <;> by_cases heH : e ∈ H.edges <;> simp [heW, heH]

end UniformMultiHypergraph

/-- Specialization of `thm_main` (Theorem 2.1) to canonical simple `s`-uniform hypergraphs
(`TauCeti.UniformHypergraph s V`). -/
theorem thm_main_uniformHypergraph {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph s V} (hH : H.edges.Nonempty)
    {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hassump1 : 300 * (s : ℝ) ^ 4 *
        (∑ t : Fin s, ((s - 1).choose t.1 : ℝ) * (5000 * (s : ℝ) ^ 3 / p) ^ t.1 *
          (UniformMultiHypergraph.ofUniformHypergraph H).degMeasureNormSq (t.1 + 1)) ≤
      1 / (δ * (Fintype.card V : ℝ)))
    (hassump2 : 1 / (δ * (Fintype.card V : ℝ)) ≤ p / 500) :
    ∃ (𝒮 : Finset (Finset V)) (f g : Finset V → Finset V),
      (∀ T ∈ 𝒮, (T.card : ℝ) ≤ 30 * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ)) ∧
      (∀ I : Finset V, H.IsStrongIndep I →
        g I ∈ 𝒮 ∧
        g I ⊆ I ∧
        I ⊆ g I ∪ f (g I) ∧
        ((f (g I)).card : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ)) ∧
      (∀ I I' : Finset V, H.IsStrongIndep I → H.IsStrongIndep I' →
        g I ⊆ I' → g I' ⊆ I → g I = g I') := by
  have hH_ne : (UniformMultiHypergraph.ofUniformHypergraph H).IsNonempty :=
    (UniformMultiHypergraph.isNonempty_ofUniformHypergraph_iff H).mpr hH
  rcases thm_main hH_ne hp hδ hassump1 hassump2 with ⟨𝒮, f, g, hcard, hcov, hcons⟩
  refine ⟨𝒮, f, g, hcard, fun I hI ↦ ?_, fun I I' hI hI' ↦ ?_⟩
  · exact hcov I ((UniformMultiHypergraph.isIndep_ofUniformHypergraph_iff H I).mpr hI)
  · exact hcons I I'
      ((UniformMultiHypergraph.isIndep_ofUniformHypergraph_iff H I).mpr hI)
      ((UniformMultiHypergraph.isIndep_ofUniformHypergraph_iff H I').mpr hI')

/-- Specialization of `thm_main_simple` (Theorem 1.1) to canonical simple `s`-uniform
hypergraphs (`TauCeti.UniformHypergraph s V`), valid for all `q > 0`. -/
theorem thm_main_simple_uniformHypergraph {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hs : 1 ≤ s) {H : TauCeti.UniformHypergraph s V} (hH : H.edges.Nonempty)
    {q K : ℝ} (hq : 0 < q) (hK : 0 < K)
    (hqV : 10 ^ 8 * (s : ℝ) ^ 6 * K ≤ q * (Fintype.card V : ℝ))
    (hDelta : ∀ t : ℕ, 1 ≤ t → t ≤ s → ∀ T : Finset V, T.card = t →
      (H.codegree T : ℝ) ≤
        K * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H.edges.card : ℝ) / (Fintype.card V : ℝ)) :
    let δ := (10 ^ 3 * (s : ℝ) ^ 4 * K)⁻¹
    ∃ (𝒮 : Finset (Finset V)) (f g : Finset V → Finset V),
      (∀ T ∈ 𝒮, (T.card : ℝ) ≤ q * (Fintype.card V : ℝ)) ∧
      (∀ I : Finset V, H.IsStrongIndep I →
        g I ∈ 𝒮 ∧
        g I ⊆ I ∧
        I ⊆ g I ∪ f (g I) ∧
        ((f (g I)).card : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ)) ∧
      (∀ I I' : Finset V, H.IsStrongIndep I → H.IsStrongIndep I' →
        g I ⊆ I' → g I' ⊆ I → g I = g I') := by
  intro δ
  set H' := UniformMultiHypergraph.ofUniformHypergraph H
  have hH'_ne : H'.IsNonempty :=
    (UniformMultiHypergraph.isNonempty_ofUniformHypergraph_iff H).mpr hH
  have hDelta' : ∀ t : ℕ, 1 ≤ t → t ≤ s →
      (H'.maxDeg t : ℝ) ≤
        K * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H'.numEdges : ℝ) / (Fintype.card V : ℝ) := by
    intro t ht1 hts
    have hrhs_nn : 0 ≤ K * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H.edges.card : ℝ) /
        (Fintype.card V : ℝ) := by positivity
    have hle_floor : H'.maxDeg t ≤
        Nat.floor (K * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H.edges.card : ℝ) /
          (Fintype.card V : ℝ)) := by
      rw [H'.maxDeg_le_iff]
      intro T hT
      refine Nat.le_floor ?_
      rw [UniformMultiHypergraph.deg_ofUniformHypergraph]
      exact hDelta t ht1 hts T hT
    have hcast := (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hrhs_nn)
    simpa [H'] using hcast
  rcases thm_main_simple hs hH'_ne hq hK hqV hDelta' with ⟨𝒮, f, g, hcard, hcov, hcons⟩
  refine ⟨𝒮, f, g, hcard, fun I hI ↦ ?_, fun I I' hI hI' ↦ ?_⟩
  · exact hcov I ((UniformMultiHypergraph.isIndep_ofUniformHypergraph_iff H I).mpr hI)
  · exact hcons I I'
      ((UniformMultiHypergraph.isIndep_ofUniformHypergraph_iff H I).mpr hI)
      ((UniformMultiHypergraph.isIndep_ofUniformHypergraph_iff H I').mpr hI')

end UniformHypergraphBridge

end Papers.arxiv_1910_09208

end
