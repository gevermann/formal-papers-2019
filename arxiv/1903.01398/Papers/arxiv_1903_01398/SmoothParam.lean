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

public import PaperLib.Combinatorics.Enumerative.BallotExt
public import Papers.arxiv_1903_01398.AncestorCount
public import Papers.arxiv_1903_01398.MinusContinuedFraction
public import Papers.arxiv_1903_01398.Smoothing

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ballot Identities, Smooth MCF Parameterization, and Endpoint Dichotomy

Formalization of the remainder of Section 2 of Darren Glass and Joshua Wagner, "Arithmetical
Structures on Paths With a Doubled Edge" (`wagner-glass-2-20-19.tex`,
`arXiv:1903.01398v1`, lines 286–368), together with the $\overline{\mathbf{r}}$-vector
parameterizations used in Sections 3–5 (`lines 378`, `406`, `535`).

## Main declarations

- **Lemma 2.4**: `ballotTriangle_diag`, `ballotTriangle_subdiag`,
  `ballotTriangle_col_one`, `ballotTriangle_col_two`, `ballotTriangle_col_one_eq_choose_div`,
  `ballotTriangle_col_three`, `ballotTriangle_col_four`, `ballotTriangle_sum_tail`,
  `ballotTriangle_sum_full`, `ballotTriangle_sum_first_moment`, `ballotTriangle_sum_second_moment`,
  `ballotTriangle_ratio_tendsto`.
- **Lemma 2.6**: `arithCP_coprime_roots`, `sArithCP_apply_left`, `sArithCP_apply_right`,
  `sArithCP_mcfLen_left`, `sArithCP_mcfLen_right`, `sArithCP_root_eq_imp_eq`,
  `sArithCP_mcfLen_sub_one`, `sArithCP_sigma_root_eq_imp_eq`, `sArithCP_equiv_coprimeRootPair`.
- **Theorem 2.9**: `arithCP_endpoint_dvd_left`,
  `arithCP_endpoint_dvd_two_right`, `arithCP_endpoint_dvd_right`, `arithCP_endpoint_dvd_two_left`,
  `arithCP_endpoints_coprime`, `arithCP_endpoint_mem_one_two`,
  `arithCP_endpoint_right_mem_one_two`.
- **$\overline{\mathbf{r}}$-vector parameterizations**: `sArithCP_equiv_rbar`,
  `sArithCP_equiv_rbar_one`, `two_mul_dvd_two_mul_add_two_iff`, `sArithCP_equiv_rbar_two`,
  `sArithCP_equiv_rbar_three`.

## Source correspondence

- Section 2 (`wagner-glass-2-20-19.tex`):
  - Lemma 2.4 (`lines 288–316`).
  - Lemma 2.6 (`lines 326–332`).
  - $\overline{\mathbf{r}}$-vectors (`lines 359–360`, `378`, `406`, `535`).
  - Theorem 2.9 (`lines 361–367`).
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Lemma 2.4 (`L:C`): Catalan-ballot triangle identities and ratio limit -/

section Lemma24

/-- **Lemma 2.4(a)**: `C(n, n) = 1` for `1 ≤ n`. -/
theorem ballotTriangle_diag {n : ℕ} (hn : 1 ≤ n) : Nat.ballotTriangle n n = 1 :=
  Nat.ballotTriangle_self hn

/-- **Lemma 2.4(b)**: `C(n, n - 1) = n - 1` for `1 ≤ n`. -/
theorem ballotTriangle_subdiag {n : ℕ} (hn : 1 ≤ n) : Nat.ballotTriangle n (n - 1) = n - 1 :=
  Nat.ballotTriangle_pred_self hn

/-- **Lemma 2.4(c)**: `C(n, 1) = catalan (n - 1)` for `1 ≤ n`. -/
theorem ballotTriangle_col_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.ballotTriangle n 1 = catalan (n - 1) :=
  Nat.ballotTriangle_one hn

/-- **Lemma 2.4(c)**: `C(n, 2) = catalan (n - 1)` for `2 ≤ n`. -/
theorem ballotTriangle_col_two {n : ℕ} (hn : 2 ≤ n) :
    Nat.ballotTriangle n 2 = catalan (n - 1) :=
  Nat.ballotTriangle_two hn

/-- **Lemma 2.4(c)**: `C(n, 1) = (2 * n - 2).choose (n - 1) / n` for `1 ≤ n`. -/
theorem ballotTriangle_col_one_eq_choose_div {n : ℕ} (hn : 1 ≤ n) :
    Nat.ballotTriangle n 1 = (2 * n - 2).choose (n - 1) / n := by
  simpa [show 2 * n - 1 - 1 = 2 * n - 2 by omega] using Nat.ballotTriangle_eq_of_le le_rfl hn

/-- **Lemma 2.4(d)**: `C(n, 3) = catalan (n - 1) - catalan (n - 2)` for `2 ≤ n`. -/
theorem ballotTriangle_col_three {n : ℕ} (hn : 2 ≤ n) :
    Nat.ballotTriangle n 3 = catalan (n - 1) - catalan (n - 2) :=
  Nat.ballotTriangle_three hn

/-- **Lemma 2.4(d)**: `C(n, 4) = catalan (n - 1) - 2 * catalan (n - 2)` for `3 ≤ n`. -/
theorem ballotTriangle_col_four {n : ℕ} (hn : 3 ≤ n) :
    Nat.ballotTriangle n 4 = catalan (n - 1) - 2 * catalan (n - 2) :=
  Nat.ballotTriangle_four hn

/-- **Lemma 2.4(e)**: `∑ k ∈ Finset.Icc s n, C(n, k) = C(n + 1, s + 1)` for `1 ≤ s`. -/
theorem ballotTriangle_sum_tail (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ k ∈ Finset.Icc s n, Nat.ballotTriangle n k = Nat.ballotTriangle (n + 1) (s + 1) :=
  Nat.sum_Icc_ballotTriangle hs

/-- **Lemma 2.4(e)**: `∑ k ∈ Finset.Icc 1 n, C(n, k) = catalan n` for `1 ≤ n`. -/
theorem ballotTriangle_sum_full {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Nat.ballotTriangle n k = catalan n :=
  Nat.sum_Icc_one_ballotTriangle hn

/-- **Lemma 2.4(f)**: `∑ k ∈ Finset.Icc 1 n, k * C(n, k) = catalan (n + 1) - catalan n`. -/
theorem ballotTriangle_sum_first_moment (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k * Nat.ballotTriangle n k = catalan (n + 1) - catalan n :=
  Nat.sum_Icc_mul_ballotTriangle n

/-- **Lemma 2.4(g)**: `∑ k ∈ Finset.Icc 1 n, k ^ 2 * C(n, k) =
2 * catalan (n + 2) - 5 * catalan (n + 1) + catalan n` for `1 ≤ n`. -/
theorem ballotTriangle_sum_second_moment {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, k ^ 2 * Nat.ballotTriangle n k =
      2 * catalan (n + 2) - 5 * catalan (n + 1) + catalan n :=
  Nat.sum_Icc_sq_mul_ballotTriangle hn

/-- **Lemma 2.4(h)**: `C(n, k) / catalan n → k / 2 ^ (k + 1)` as `n → ∞`. -/
theorem ballotTriangle_ratio_tendsto (k : ℕ) :
    Filter.Tendsto (fun n ↦ (Nat.ballotTriangle n k : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds ((k : ℝ) / 2 ^ (k + 1))) :=
  Nat.tendsto_ballotTriangle_div_catalan k

end Lemma24

/-! ### Divisibility propagation along arms and Lemma 2.6 -/

section Lemma26

private lemma dvd_arm_of_dvd_head {front d k : ℕ} {x : Fin k → ℕ}
    (hdvd : ∀ i : Fin k, x i ∣ armNeighborSum front x i)
    (hdf : d ∣ front) (hd0 : ∀ h : 0 < k, d ∣ x ⟨0, h⟩) : ∀ i : Fin k, d ∣ x i := by
  have aux : ∀ idx : ℕ, ∀ hi : idx < k, d ∣ x ⟨idx, hi⟩ := by
    intro idx; induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hi
      rcases idx with _ | _ | r
      · exact hd0 hi
      · have hstep := dvd_trans (ih 0 (by omega) (by omega)) (hdvd ⟨0, by omega⟩)
        rw [armNeighborSum_zero_of_one_lt front hi] at hstep
        exact (Nat.dvd_add_right hdf).mp hstep
      · have hstep := dvd_trans (ih (r + 1) (by omega) (by omega)) (hdvd ⟨r + 1, by omega⟩)
        rw [armNeighborSum_interior front x (Nat.succ_pos r) hi] at hstep
        simp only [Nat.add_sub_cancel] at hstep
        exact (Nat.dvd_add_right (ih r (by omega) (by omega))).mp hstep
  exact fun i ↦ aux i.1 i.2

/-- For any arithmetical structure on $\mathcal{P}_{m,n}$, the root labels `a_1` and `b_1` are
coprime. -/
theorem arithCP_coprime_roots {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (p : ArithCP m n) :
    Nat.Coprime (p.1.1 ⟨0, hm⟩) (p.1.2 ⟨0, hn⟩) := by
  obtain ⟨_, _, _, _, hgcd, hdvdA, hdvdB⟩ := (isArithCP_def _ _ _ _).mp p.2
  set d := Nat.gcd (p.1.1 ⟨0, hm⟩) (p.1.2 ⟨0, hn⟩)
  have hda : d ∣ p.1.1 ⟨0, hm⟩ := Nat.gcd_dvd_left _ _
  have hdb : d ∣ p.1.2 ⟨0, hn⟩ := Nat.gcd_dvd_right _ _
  have hdA := dvd_arm_of_dvd_head hdvdA (dvd_mul_of_dvd_right hdb 2) (fun _ ↦ hda)
  have hdB := dvd_arm_of_dvd_head hdvdB (dvd_mul_of_dvd_right hda 2) (fun _ ↦ hdb)
  have hd_all : d ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd (Finset.dvd_gcd fun i _ ↦ hdA i) (Finset.dvd_gcd fun j _ ↦ hdB j)
  exact Nat.eq_one_of_dvd_one hd_all

/-- Along a smooth arithmetical structure `q`, the `a`-arm entries are generated by
`mcfSeq (2 * b_1) a_1`. -/
theorem sArithCP_apply_left {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (q : SArithCP m n) (i : Fin m) :
    q.1.1.1 i = mcfSeq (2 * q.1.1.2 ⟨0, hn⟩) (q.1.1.1 ⟨0, hm⟩) (i.1 + 1) := by
  have hsm := ((isSmoothCP_def q.1).mp q.2).1
  obtain ⟨_, _, _, _, _, hdvdA, _⟩ := (isArithCP_def _ _ _ _).mp q.1.2
  have aux : ∀ k : ℕ, ∀ hk : k < m,
      q.1.1.1 ⟨k, hk⟩ = mcfSeq (2 * q.1.1.2 ⟨0, hn⟩) (q.1.1.1 ⟨0, hm⟩) (k + 1) := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases k with _ | _ | r
      · simp
      · have hlt : q.1.1.1 ⟨1, hk⟩ < q.1.1.1 ⟨0, hm⟩ :=
          hsm (show (⟨0, hm⟩ : Fin m) < ⟨1, hk⟩ from Nat.zero_lt_one)
        have hd := hdvdA ⟨0, hm⟩
        rw [armNeighborSum_zero_of_one_lt (2 * q.1.1.2 ⟨0, hn⟩) hk] at hd
        rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, mcfSeq_add_two, mcfSeq_zero, mcfSeq_one]
        exact eq_negMod_of_lt_of_dvd_add hlt hd
      · have hlt : q.1.1.1 ⟨r + 2, hk⟩ < q.1.1.1 ⟨r + 1, by omega⟩ :=
          hsm (Fin.lt_def.mpr (show r + 1 < r + 2 by omega))
        have hd := hdvdA ⟨r + 1, by omega⟩
        rw [armNeighborSum_interior _ _ (Nat.succ_pos r) hk] at hd
        simp only [Nat.add_sub_cancel] at hd
        rw [mcfSeq_add_two, ← ih r (by omega) (by omega), ← ih (r + 1) (by omega) (by omega)]
        exact eq_negMod_of_lt_of_dvd_add hlt hd
  simpa using aux i.1 i.2

/-- Symmetric companion to `sArithCP_apply_left`: the `b`-arm entries of a smooth structure are
generated by `mcfSeq (2 * a_1) b_1`. -/
theorem sArithCP_apply_right {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (q : SArithCP m n) (j : Fin n) :
    q.1.1.2 j = mcfSeq (2 * q.1.1.1 ⟨0, hm⟩) (q.1.1.2 ⟨0, hn⟩) (j.1 + 1) := by
  simpa using sArithCP_apply_left hn hm (sArithCP_symm_equiv m n q) j

/-- For any smooth structure `q : SArithCP m n`, `mcfLen (2 * b_1) a_1 = m + 1`. -/
theorem sArithCP_mcfLen_left {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (q : SArithCP m n) :
    mcfLen (2 * q.1.1.2 ⟨0, hn⟩) (q.1.1.1 ⟨0, hm⟩) = m + 1 := by
  obtain ⟨_, _, ha, hb, _, hdvdA, _⟩ := (isArithCP_def _ _ _ _).mp q.1.2
  have h2b : 0 < 2 * q.1.1.2 ⟨0, hn⟩ := Nat.mul_pos (by decide) (hb ⟨0, hn⟩)
  have hlt : m < mcfLen (2 * q.1.1.2 ⟨0, hn⟩) (q.1.1.1 ⟨0, hm⟩) := by
    have hlast := sArithCP_apply_left hm hn q ⟨m - 1, by omega⟩
    simp only [Nat.sub_add_cancel hm] at hlast
    rw [← mcfSeq_pos_iff_lt_mcfLen h2b, ← hlast]
    exact ha ⟨m - 1, by omega⟩
  have hle : mcfLen (2 * q.1.1.2 ⟨0, hn⟩) (q.1.1.1 ⟨0, hm⟩) ≤ m + 1 := by
    rw [← mcfSeq_eq_zero_iff_mcfLen_le h2b]
    rcases (by omega : m = 1 ∨ 2 ≤ m) with hm1 | hm2
    · subst hm1
      have hd := hdvdA ⟨0, hm⟩
      rw [armNeighborSum_zero] at hd
      simp only [lt_self_iff_false, ↓reduceDIte, add_zero] at hd
      rw [show (1 + 1 : ℕ) = 0 + 2 by rfl, mcfSeq_add_two, mcfSeq_zero, mcfSeq_one]
      exact (negMod_eq_zero_iff_dvd (ha ⟨0, hm⟩)).mpr hd
    · have hd := hdvdA ⟨m - 1, by omega⟩
      rw [armNeighborSum_leaf _ hm2 _ rfl] at hd
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
      simp only at hd
      rw [mcfSeq_add_two, ← sArithCP_apply_left hm hn q ⟨r, by omega⟩,
        ← sArithCP_apply_left hm hn q ⟨r + 1, by omega⟩]
      exact (negMod_eq_zero_iff_dvd (ha ⟨r + 1, by omega⟩)).mpr hd
  omega

/-- Symmetric companion to `sArithCP_mcfLen_left`: `mcfLen (2 * a_1) b_1 = n + 1`. -/
theorem sArithCP_mcfLen_right {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (q : SArithCP m n) :
    mcfLen (2 * q.1.1.1 ⟨0, hm⟩) (q.1.1.2 ⟨0, hn⟩) = n + 1 := by
  simpa using sArithCP_mcfLen_left hn hm (sArithCP_symm_equiv m n q)

/-- **Lemma 2.6 (uniqueness)**: Two smooth structures on $\mathcal{P}_{m,n}$ with the same root
pair `(a_1, b_1)` are equal. -/
theorem sArithCP_root_eq_imp_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {q₁ q₂ : SArithCP m n}
    (h1 : q₁.1.1.1 ⟨0, hm⟩ = q₂.1.1.1 ⟨0, hm⟩) (h2 : q₁.1.1.2 ⟨0, hn⟩ = q₂.1.1.2 ⟨0, hn⟩) :
    q₁ = q₂ := by
  refine SArithCP.ext (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [sArithCP_apply_left hm hn q₁ i, sArithCP_apply_left hm hn q₂ i, h1, h2]
  · rw [sArithCP_apply_right hm hn q₁ j, sArithCP_apply_right hm hn q₂ j, h1, h2]

/-- **Lemma 2.6 (arm lengths)**: For any smooth structure `q` on $\mathcal{P}_{m,n}$ (`1 ≤ m, n`)
with root labels `(a_1, b_1)`, `m = F(2 b_1, a_1) - 1` and `n = F(2 a_1, b_1) - 1`. -/
theorem sArithCP_mcfLen_sub_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (q : SArithCP m n) :
    m = mcfLen (2 * q.1.1.2 ⟨0, hn⟩) (q.1.1.1 ⟨0, hm⟩) - 1 ∧
      n = mcfLen (2 * q.1.1.1 ⟨0, hm⟩) (q.1.1.2 ⟨0, hn⟩) - 1 := by
  rw [sArithCP_mcfLen_left hm hn q, sArithCP_mcfLen_right hm hn q]
  exact ⟨(Nat.add_sub_cancel m 1).symm, (Nat.add_sub_cancel n 1).symm⟩

/-- **Lemma 2.6 (global uniqueness across all $\mathcal{P}_{m,n}$)**: For any root pair
`(a_1, b_1)`, there is at most one smooth arithmetical structure across all graphs of the form
$\mathcal{P}_{m,n}$. -/
theorem sArithCP_sigma_root_eq_imp_eq {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁)
    (hm₂ : 1 ≤ m₂) (hn₂ : 1 ≤ n₂) {q₁ : SArithCP m₁ n₁} {q₂ : SArithCP m₂ n₂}
    (h1 : q₁.1.1.1 ⟨0, hm₁⟩ = q₂.1.1.1 ⟨0, hm₂⟩)
    (h2 : q₁.1.1.2 ⟨0, hn₁⟩ = q₂.1.1.2 ⟨0, hn₂⟩) :
    (⟨(m₁, n₁), q₁⟩ : Σ k : ℕ × ℕ, SArithCP k.1 k.2) = ⟨(m₂, n₂), q₂⟩ := by
  have hm : m₁ = m₂ := by
    have hL1 := sArithCP_mcfLen_left hm₁ hn₁ q₁
    have hL2 := sArithCP_mcfLen_left hm₂ hn₂ q₂
    rw [h1, h2] at hL1
    omega
  have hn : n₁ = n₂ := by
    have hR1 := sArithCP_mcfLen_right hm₁ hn₁ q₁
    have hR2 := sArithCP_mcfLen_right hm₂ hn₂ q₂
    rw [h1, h2] at hR1
    omega
  subst hm hn
  have hq : q₁ = q₂ := sArithCP_root_eq_imp_eq hm₁ hn₁ h1 h2
  subst hq
  rfl

private lemma strictAnti_mcfSeq {x₁ x₂ k : ℕ} (hx₁ : 0 < x₁) (hk : k ≤ mcfLen x₁ x₂) :
    StrictAnti fun i : Fin k ↦ mcfSeq x₁ x₂ (i.1 + 1) := by
  intro i j hij
  have hind : ∀ d (a : ℕ), 0 < d → a + 1 + d ≤ mcfLen x₁ x₂ →
      mcfSeq x₁ x₂ (a + 1 + d) < mcfSeq x₁ x₂ (a + 1) := by
    intro d; induction d with
    | zero => intro _ h0; omega
    | succ d ih =>
      intro a _ hle
      have hstep : mcfSeq x₁ x₂ (a + 1 + (d + 1)) < mcfSeq x₁ x₂ (a + 1 + d) := by
        rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega]
        exact mcfSeq_succ_lt (by omega) ((mcfSeq_pos_iff_lt_mcfLen hx₁).mpr (by omega))
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact hstep
      · exact lt_trans hstep (ih a hd (by omega))
  have hij' : i.1 < j.1 := Fin.lt_def.mp hij
  dsimp only
  rw [show j.1 + 1 = i.1 + 1 + (j.1 - i.1) by omega]
  exact hind (j.1 - i.1) i.1 (by omega) (by omega)

private lemma mcfSeq_arm_valid {k x₁ x₂ : ℕ}
    (hx₁ : 0 < x₁) (hlen : mcfLen x₁ x₂ = k + 1) (i : Fin k) :
    mcfSeq x₁ x₂ (i.1 + 1) ∣
      armNeighborSum x₁ (fun t : Fin k ↦ mcfSeq x₁ x₂ (t.1 + 1)) i := by
  have hpos : 0 < mcfSeq x₁ x₂ (i.1 + 1) :=
    (mcfSeq_pos_iff_lt_mcfLen hx₁).mpr (by rw [hlen]; omega)
  have hleft : (if _ : i.1 = 0 then x₁ else mcfSeq x₁ x₂ ((i.1 - 1) + 1)) =
      mcfSeq x₁ x₂ i.1 := by
    split_ifs with h0
    · rw [h0, mcfSeq_zero]
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  have hright : (if h1 : i.1 + 1 < k then mcfSeq x₁ x₂ ((i.1 + 1) + 1) else 0) =
      mcfSeq x₁ x₂ (i.1 + 2) := by
    split_ifs with h1
    · rfl
    · have heq : i.1 + 2 = mcfLen x₁ x₂ := by rw [hlen]; omega
      rw [heq, mcfSeq_mcfLen_eq_zero]
  rw [armNeighborSum_def, hleft, hright]
  exact mcfSeq_dvd_add hpos

private def mkSArithOfMCF {m n a₁ b₁ : ℕ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hcop : Nat.Coprime a₁ b₁)
    (hlenA : mcfLen (2 * b₁) a₁ = m + 1) (hlenB : mcfLen (2 * a₁) b₁ = n + 1) :
    SArithCP m n := by
  have hm : 1 ≤ m := by have := two_le_mcfLen (x₁ := 2 * b₁) ha₁; omega
  have hn : 1 ≤ n := by have := two_le_mcfLen (x₁ := 2 * a₁) hb₁; omega
  have h2b : 0 < 2 * b₁ := by omega
  have h2a : 0 < 2 * a₁ := by omega
  let a : Fin m → ℕ := fun i ↦ mcfSeq (2 * b₁) a₁ (i.1 + 1)
  let b : Fin n → ℕ := fun j ↦ mcfSeq (2 * a₁) b₁ (j.1 + 1)
  have ha_pos : ∀ i : Fin m, 0 < a i :=
    fun i ↦ (mcfSeq_pos_iff_lt_mcfLen h2b).mpr (by rw [hlenA]; omega)
  have hb_pos : ∀ j : Fin n, 0 < b j :=
    fun j ↦ (mcfSeq_pos_iff_lt_mcfLen h2a).mpr (by rw [hlenB]; omega)
  have hgcd : Nat.gcd (Finset.univ.gcd a) (Finset.univ.gcd b) = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    rw [← hcop.gcd_eq_one]
    have ha0 : a ⟨0, hm⟩ = a₁ := by simp [a]
    have hb0 : b ⟨0, hn⟩ = b₁ := by simp [b]
    exact Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (ha0 ▸ Finset.gcd_dvd (Finset.mem_univ (⟨0, hm⟩ : Fin m))))
      ((Nat.gcd_dvd_right _ _).trans (hb0 ▸ Finset.gcd_dvd (Finset.mem_univ (⟨0, hn⟩ : Fin n))))
  refine ⟨⟨(a, b), (isArithCP_iff hm hn a b).mpr ⟨ha_pos, hb_pos, hgcd, fun i ↦ ?_, fun j ↦ ?_⟩⟩,
    (isSmoothCP_def _).mpr ⟨strictAnti_mcfSeq h2b (by omega), strictAnti_mcfSeq h2a (by omega)⟩⟩
  · simpa [b] using mcfSeq_arm_valid h2b hlenA i
  · simpa [a] using mcfSeq_arm_valid h2a hlenB j

/-- **Lemma 2.6**: Smooth arithmetical structures on $\mathcal{P}_{m,n}$ are in bijection with
coprime root pairs `(a_1, b_1)` satisfying `mcfLen (2 * b_1) a_1 = m + 1` and
`mcfLen (2 * a_1) b_1 = n + 1`. -/
def sArithCP_equiv_coprimeRootPair (m n : ℕ) :
    SArithCP m n ≃
      {ab : ℕ × ℕ // 0 < ab.1 ∧ 0 < ab.2 ∧ Nat.Coprime ab.1 ab.2 ∧
        mcfLen (2 * ab.2) ab.1 = m + 1 ∧ mcfLen (2 * ab.1) ab.2 = n + 1} where
  toFun q :=
    have hm : 1 ≤ m := ((isArithCP_def _ _ _ _).mp q.1.2).1
    have hn : 1 ≤ n := ((isArithCP_def _ _ _ _).mp q.1.2).2.1
    have ha := ((isArithCP_def _ _ _ _).mp q.1.2).2.2.1
    have hb := ((isArithCP_def _ _ _ _).mp q.1.2).2.2.2.1
    ⟨(q.1.1.1 ⟨0, hm⟩, q.1.1.2 ⟨0, hn⟩), ha ⟨0, hm⟩, hb ⟨0, hn⟩,
      arithCP_coprime_roots hm hn q.1, sArithCP_mcfLen_left hm hn q, sArithCP_mcfLen_right hm hn q⟩
  invFun p := mkSArithOfMCF p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  left_inv q := by
    have hm : 1 ≤ m := ((isArithCP_def _ _ _ _).mp q.1.2).1
    have hn : 1 ≤ n := ((isArithCP_def _ _ _ _).mp q.1.2).2.1
    exact sArithCP_root_eq_imp_eq hm hn (by simp [mkSArithOfMCF]) (by simp [mkSArithOfMCF])
  right_inv p := by ext <;> simp [mkSArithOfMCF]

end Lemma26

/-! ### Theorem 2.9 (`T:endpts`): elementary endpoint divisibility and `{1, 2}` dichotomy -/

section Theorem29

private lemma dvd_arm_of_dvd_leaf {front d k : ℕ} (hk : 1 ≤ k) {x : Fin k → ℕ}
    (hdvd : ∀ i : Fin k, x i ∣ armNeighborSum front x i) (hdl : d ∣ x ⟨k - 1, by omega⟩) :
    (∀ i : Fin k, d ∣ x i) ∧ d ∣ front := by
  have hdown : ∀ dist : ℕ, ∀ idx : ℕ, ∀ hi : idx < k, k - 1 - idx = dist → d ∣ x ⟨idx, hi⟩ := by
    intro dist; induction dist using Nat.strongRecOn with
    | ind dist ih =>
      intro idx hi hdist
      rcases (by omega : idx = k - 1 ∨ idx + 1 = k - 1 ∨ idx + 2 ≤ k - 1) with
        rfl | hpen | hint
      · exact hdl
      · have hstep := dvd_trans hdl (hdvd ⟨k - 1, by omega⟩)
        rw [armNeighborSum_leaf front (by omega) x rfl] at hstep
        have heq : x ⟨k - 1 - 1, by omega⟩ = x ⟨idx, hi⟩ :=
          congrArg x (Fin.ext (by dsimp only; omega))
        rwa [heq] at hstep
      · have h1 := ih (k - 1 - (idx + 1)) (by omega) (idx + 1) (by omega) rfl
        have h2 := ih (k - 1 - (idx + 2)) (by omega) (idx + 2) (by omega) rfl
        have hstep := dvd_trans h1 (hdvd ⟨idx + 1, by omega⟩)
        rw [armNeighborSum_interior front x (Nat.succ_pos idx) (show (idx + 1) + 1 < k by omega)]
          at hstep
        simp only [Nat.add_sub_cancel] at hstep
        exact (Nat.dvd_add_left h2).mp hstep
  have hall : ∀ i : Fin k, d ∣ x i := fun i ↦ hdown (k - 1 - i.1) i.1 i.2 rfl
  refine ⟨hall, ?_⟩
  have h0 := dvd_trans (hall ⟨0, hk⟩) (hdvd ⟨0, hk⟩)
  rw [armNeighborSum_zero] at h0
  split_ifs at h0 with h1
  · exact (Nat.dvd_add_left (hall ⟨1, h1⟩)).mp h0
  · simpa using h0

/-- Along any arithmetical structure on $\mathcal{P}_{m,n}$, the left endpoint `a_m` divides every
label `a_i` on the `a`-arm. -/
theorem arithCP_endpoint_dvd_left {m n : ℕ} (hm : 1 ≤ m) (p : ArithCP m n) (i : Fin m) :
    p.1.1 ⟨m - 1, by omega⟩ ∣ p.1.1 i := by
  obtain ⟨_, _, _, _, _, hdvdA, _⟩ := (isArithCP_def _ _ _ _).mp p.2
  exact (dvd_arm_of_dvd_leaf hm hdvdA dvd_rfl).1 i

/-- Along any arithmetical structure on $\mathcal{P}_{m,n}$, the left endpoint `a_m` divides
`2 * b_j` for every `b`-arm vertex `j`. -/
theorem arithCP_endpoint_dvd_two_right {m n : ℕ} (hm : 1 ≤ m) (p : ArithCP m n) (j : Fin n) :
    p.1.1 ⟨m - 1, by omega⟩ ∣ 2 * p.1.2 j := by
  obtain ⟨_, hn, _, _, _, hdvdA, hdvdB⟩ := (isArithCP_def _ _ _ _).mp p.2
  set d := p.1.1 ⟨m - 1, by omega⟩
  have ⟨hdA, hd2b⟩ := dvd_arm_of_dvd_leaf hm hdvdA (dvd_rfl : d ∣ d)
  have hdB2 : ∀ i : Fin n, 2 * p.1.2 i ∣ armNeighborSum (4 * p.1.1 ⟨0, hm⟩)
      (fun t ↦ 2 * p.1.2 t) i := by
    intro i; have hstep := mul_dvd_mul_left 2 (hdvdB i)
    rw [armNeighborSum_def, mul_add] at hstep; rw [armNeighborSum_def]
    convert hstep using 2 <;> split_ifs <;> ring
  exact dvd_arm_of_dvd_head hdB2 (dvd_mul_of_dvd_right (hdA ⟨0, hm⟩) 4) (fun _ ↦ hd2b) j

/-- Symmetric companion to `arithCP_endpoint_dvd_left`: `b_n` divides every `b_j`. -/
theorem arithCP_endpoint_dvd_right {m n : ℕ} (hn : 1 ≤ n) (p : ArithCP m n) (j : Fin n) :
    p.1.2 ⟨n - 1, by omega⟩ ∣ p.1.2 j := by
  simpa [arithCP_symm_equiv_apply] using arithCP_endpoint_dvd_left hn ((arithCP_symm_equiv m n) p) j

/-- Symmetric companion to `arithCP_endpoint_dvd_two_right`: `b_n` divides `2 * a_i`. -/
theorem arithCP_endpoint_dvd_two_left {m n : ℕ} (hn : 1 ≤ n) (p : ArithCP m n) (i : Fin m) :
    p.1.2 ⟨n - 1, by omega⟩ ∣ 2 * p.1.1 i := by
  simpa [arithCP_symm_equiv_apply] using
    arithCP_endpoint_dvd_two_right hn ((arithCP_symm_equiv m n) p) i

/-- The two arm endpoints `a_m` and `b_n` of any `p : ArithCP m n` are coprime. -/
theorem arithCP_endpoints_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (p : ArithCP m n) :
    Nat.Coprime (p.1.1 ⟨m - 1, by omega⟩) (p.1.2 ⟨n - 1, by omega⟩) := by
  obtain ⟨_, _, _, _, hgcd, _⟩ := (isArithCP_def _ _ _ _).mp p.2
  set d := Nat.gcd (p.1.1 ⟨m - 1, by omega⟩) (p.1.2 ⟨n - 1, by omega⟩)
  have h1 : d ∣ Finset.univ.gcd p.1.1 :=
    Finset.dvd_gcd fun i _ ↦ (Nat.gcd_dvd_left _ _).trans (arithCP_endpoint_dvd_left hm p i)
  have h2 : d ∣ Finset.univ.gcd p.1.2 :=
    Finset.dvd_gcd fun j _ ↦ (Nat.gcd_dvd_right _ _).trans (arithCP_endpoint_dvd_right hn p j)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd h1 h2).trans hgcd.dvd)

/-- **Theorem 2.9**: For any arithmetical structure on $\mathcal{P}_{m,n}$,
the endpoint label `a_m` equals `1` or `2`. -/
theorem arithCP_endpoint_mem_one_two {m n : ℕ} (hm : 1 ≤ m) (p : ArithCP m n) :
    p.1.1 ⟨m - 1, by omega⟩ = 1 ∨ p.1.1 ⟨m - 1, by omega⟩ = 2 := by
  obtain ⟨_, hn, ha, _, _⟩ := (isArithCP_def _ _ _ _).mp p.2
  have hdvd : p.1.1 ⟨m - 1, by omega⟩ ∣ 2 * p.1.2 ⟨n - 1, by omega⟩ :=
    arithCP_endpoint_dvd_two_right hm p ⟨n - 1, by omega⟩
  have h2 := (arithCP_endpoints_coprime hm hn p).dvd_of_dvd_mul_right hdvd
  have hpos := ha ⟨m - 1, by omega⟩
  have hle := Nat.le_of_dvd (by decide) h2
  omega

/-- Symmetric companion to `arithCP_endpoint_mem_one_two`: `b_n` equals `1` or `2`. -/
theorem arithCP_endpoint_right_mem_one_two {m n : ℕ} (hn : 1 ≤ n) (p : ArithCP m n) :
    p.1.2 ⟨n - 1, by omega⟩ = 1 ∨ p.1.2 ⟨n - 1, by omega⟩ = 2 := by
  simpa [arithCP_symm_equiv_apply] using
    arithCP_endpoint_mem_one_two hn ((arithCP_symm_equiv m n) p)

end Theorem29

/-! ### $\overline{\mathbf{r}}$-vector parameterizations for general, 1-arm, 2-arm, and 3-arm -/

section RBarParam

private lemma sArithCP_rbar_inv_data {m n A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hlenA : mcfLen (2 * B) A = m + 1) (hlenB : mcfLen (2 * A) B = n + 1) :
    let g := Nat.gcd A B
    0 < A / g ∧ 0 < B / g ∧ Nat.Coprime (A / g) (B / g) ∧
      mcfLen (2 * (B / g)) (A / g) = m + 1 ∧ mcfLen (2 * (A / g)) (B / g) = n + 1 := by
  intro g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hga : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hgb : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have ha' : 0 < A / g := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hga; omega
  have hb' : 0 < B / g := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgb; omega
  refine ⟨ha', hb', Nat.coprime_div_gcd_div_gcd hg, ?_, ?_⟩
  · rw [← mcfLen_mul hg, show g * (2 * (B / g)) = 2 * B by rw [← mul_left_comm, hgb], hga, hlenA]
  · rw [← mcfLen_mul hg, show g * (2 * (A / g)) = 2 * A by rw [← mul_left_comm, hga], hgb, hlenB]

/-- Bijection between `SArithCP m n` and normalized $\overline{\mathbf{r}}$-vector root pairs
`(a_1, b_1)` having `a_m = 2`. -/
def sArithCP_equiv_rbar (m n : ℕ) :
    SArithCP m n ≃
      {ab : ℕ × ℕ // 0 < ab.1 ∧ 0 < ab.2 ∧ mcfLen (2 * ab.2) ab.1 = m + 1 ∧
        mcfLen (2 * ab.1) ab.2 = n + 1 ∧ mcfSeq (2 * ab.2) ab.1 m = 2} :=
  (sArithCP_equiv_coprimeRootPair m n).trans
    { toFun := fun ⟨⟨a₁, b₁⟩, ha₁, hb₁, hcop, hlenA, hlenB⟩ ↦ by
        dsimp only at ha₁ hb₁ hlenA hlenB
        have hm : 1 ≤ m := by have := two_le_mcfLen (x₁ := 2 * b₁) ha₁; omega
        let q : SArithCP m n := mkSArithOfMCF ha₁ hb₁ hcop hlenA hlenB
        have ham_mem := arithCP_endpoint_mem_one_two hm q.1
        have ham_eq : q.1.1.1 ⟨m - 1, by omega⟩ = mcfSeq (2 * b₁) a₁ m := by
          simp [q, mkSArithOfMCF, Nat.sub_add_cancel hm]
        let c := 2 / mcfSeq (2 * b₁) a₁ m
        have hc : 0 < c ∧ c * mcfSeq (2 * b₁) a₁ m = 2 := by
          rcases ham_mem with h | h <;> rw [ham_eq] at h <;> simp [c, h]
        refine ⟨(c * a₁, c * b₁), Nat.mul_pos hc.1 ha₁, Nat.mul_pos hc.1 hb₁, ?_, ?_, ?_⟩
        · rw [show 2 * (c * b₁) = c * (2 * b₁) by ring, mcfLen_mul hc.1, hlenA]
        · rw [show 2 * (c * a₁) = c * (2 * a₁) by ring, mcfLen_mul hc.1, hlenB]
        · rw [show 2 * (c * b₁) = c * (2 * b₁) by ring, mcfSeq_mul, hc.2]
      invFun := fun ⟨⟨A, B⟩, hA, hB, hlenA, hlenB, _⟩ ↦ by
        dsimp only at hA hB hlenA hlenB
        exact ⟨(A / Nat.gcd A B, B / Nat.gcd A B), sArithCP_rbar_inv_data hA hB hlenA hlenB⟩
      left_inv := fun ⟨⟨a₁, b₁⟩, ha₁, hb₁, hcop, hlenA, hlenB⟩ ↦ by
        dsimp only at ha₁ hb₁ hcop hlenA hlenB
        have hm : 1 ≤ m := by have := two_le_mcfLen (x₁ := 2 * b₁) ha₁; omega
        let q : SArithCP m n := mkSArithOfMCF ha₁ hb₁ hcop hlenA hlenB
        have ham_mem := arithCP_endpoint_mem_one_two hm q.1
        have ham_eq : q.1.1.1 ⟨m - 1, by omega⟩ = mcfSeq (2 * b₁) a₁ m := by
          simp [q, mkSArithOfMCF, Nat.sub_add_cancel hm]
        let c := 2 / mcfSeq (2 * b₁) a₁ m
        have hc : 0 < c := by rcases ham_mem with h | h <;> rw [ham_eq] at h <;> simp [c, h]
        have hgcd : Nat.gcd (c * a₁) (c * b₁) = c := by
          rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
        apply Subtype.ext; dsimp only; rw [hgcd, Nat.mul_div_right _ hc, Nat.mul_div_right _ hc]
      right_inv := fun ⟨⟨A, B⟩, hA, hB, hlenA, hlenB, hm2⟩ ↦ by
        dsimp only at hA hB hlenA hlenB hm2
        let g := Nat.gcd A B
        have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
        have hga : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
        have hgb : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
        have hm_mul : g * mcfSeq (2 * (B / g)) (A / g) m = 2 := by
          rw [← mcfSeq_mul, show g * (2 * (B / g)) = 2 * B by rw [← mul_left_comm, hgb], hga, hm2]
        have hm_pos : 0 < mcfSeq (2 * (B / g)) (A / g) m :=
          Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_mul; omega
        have hc_eq : 2 / mcfSeq (2 * (B / g)) (A / g) m = g := by
          have h1 : 2 = g * mcfSeq (2 * (B / g)) (A / g) m := hm_mul.symm
          conv_lhs => arg 1; rw [h1]
          exact Nat.mul_div_left _ hm_pos
        apply Subtype.ext; dsimp only
        rw [hc_eq, hga, hgb] }

/-- Explicit $\overline{\mathbf{r}}$-vector bijection for $\mathcal{P}_{1,n}$: smooth structures
correspond to positive `b` with `mcfLen 4 b = n + 1`. -/
def sArithCP_equiv_rbar_one (n : ℕ) :
    SArithCP 1 n ≃ {b : ℕ // 0 < b ∧ mcfLen 4 b = n + 1} :=
  (sArithCP_equiv_rbar 1 n).trans
    { toFun := fun ⟨⟨a, b⟩, _, hb, _, hlenB, hm2⟩ ↦ by
        dsimp only at hb hlenB hm2
        have ha2 : a = 2 := by simpa [mcfSeq_one] using hm2
        exact ⟨b, hb, by simpa [ha2] using hlenB⟩
      invFun := fun ⟨b, hb, hlenB⟩ ↦ by
        refine ⟨(2, b), ?_, hb, ?_, ?_, ?_⟩ <;> dsimp only
        · exact Nat.zero_lt_succ 1
        · exact (mcfLen_eq_two_iff (Nat.mul_pos (by decide) hb)).mpr ⟨by decide, ⟨b, rfl⟩⟩
        · simpa using hlenB
        · simp
      left_inv := fun ⟨⟨a, b⟩, _, _, _, _, hm2⟩ ↦ by
        dsimp only at hm2
        have ha2 : a = 2 := by simpa [mcfSeq_one] using hm2
        exact Subtype.ext (Prod.ext ha2.symm rfl)
      right_inv := fun _ ↦ rfl }

/-- Divisibility equivalence `2 * a ∣ 2 * b + 2 ↔ a ∣ b + 1`. -/
theorem two_mul_dvd_two_mul_add_two_iff (a b : ℕ) : 2 * a ∣ 2 * b + 2 ↔ a ∣ b + 1 := by
  rw [show 2 * b + 2 = 2 * (b + 1) by ring]; exact Nat.mul_dvd_mul_iff_left (by decide)

/-- Explicit $\overline{\mathbf{r}}$-vector bijection for $\mathcal{P}_{2,n}$: smooth structures
correspond to pairs `(a, b)` with `2 ≤ a`, `0 < b`, `2 * a ∣ 2 * b + 2`, and
`mcfLen (4 * a) b = n + 1`. -/
def sArithCP_equiv_rbar_two (n : ℕ) :
    SArithCP 2 n ≃
      {p : ℕ × ℕ // 2 ≤ p.1 ∧ 0 < p.2 ∧ 2 * p.1 ∣ 2 * p.2 + 2 ∧ mcfLen (4 * p.1) p.2 = n + 1} :=
  (sArithCP_equiv_rbar 2 n).trans
    { toFun := fun ⟨⟨A, B⟩, hA, hB, hlenA, hlenB, hm2⟩ ↦ by
        dsimp only at hA hB hlenA hlenB hm2
        have hnm : negMod (2 * B) A = 2 := by simpa [mcfSeq_add_two] using hm2
        have hlen2 : mcfLen A 2 = 2 := by
          have := mcfLen_pos_right (x₁ := 2 * B) hA; rw [hnm] at this; omega
        have h2A : 2 ∣ A := ((mcfLen_eq_two_iff hA).mp hlen2).2
        have ha_ge : 2 ≤ A / 2 := by
          have hlt := negMod_lt (a := 2 * B) hA; rw [hnm] at hlt; omega
        have hdvd : 2 * (A / 2) ∣ 2 * B + 2 := by
          have hd := dvd_add_negMod (a := 2 * B) hA
          rw [Nat.mul_div_cancel' h2A]
          rwa [hnm] at hd
        refine ⟨(A / 2, B), ha_ge, hB, hdvd, ?_⟩
        rwa [show 4 * (A / 2) = 2 * A by omega]
      invFun := fun ⟨⟨a, b⟩, ha, hb, hdvd, hlen⟩ ↦ by
        dsimp only at ha hb hdvd hlen
        have h2a_pos : 0 < 2 * a := by omega
        have hnm : negMod (2 * b) (2 * a) = 2 := (eq_negMod_of_lt_of_dvd_add (by omega) hdvd).symm
        have hlenA : mcfLen (2 * b) (2 * a) = 3 := by
          rw [mcfLen_pos_right h2a_pos, hnm,
            (mcfLen_eq_two_iff h2a_pos).mpr ⟨by decide, ⟨a, rfl⟩⟩]
        exact ⟨(2 * a, b), h2a_pos, hb, hlenA, by rwa [show 2 * (2 * a) = 4 * a by ring],
          by simpa [mcfSeq_add_two] using hnm⟩
      left_inv := fun ⟨⟨A, B⟩, hA, _, hlenA, _, hm2⟩ ↦ by
        dsimp only at hA hlenA hm2
        have hnm : negMod (2 * B) A = 2 := by simpa [mcfSeq_add_two] using hm2
        have hlen2 : mcfLen A 2 = 2 := by
          have := mcfLen_pos_right (x₁ := 2 * B) hA; rw [hnm] at this; omega
        have h2A : 2 ∣ A := ((mcfLen_eq_two_iff hA).mp hlen2).2
        exact Subtype.ext (Prod.ext (Nat.mul_div_cancel' h2A) rfl)
      right_inv := fun ⟨⟨a, b⟩, _⟩ ↦
        Subtype.ext (Prod.ext (Nat.mul_div_right a (by decide : 0 < 2)) rfl) }

private lemma rbar3_decomp {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hlenA : mcfLen (2 * B) A = 4) (hm2 : mcfSeq (2 * B) A 3 = 2) :
    let T := negMod (2 * B) A
    2 ∣ T ∧ 2 ∣ A ∧ 2 ≤ T / 2 ∧ T / 2 ∣ A / 2 + 1 ∧ 2 ≤ (A / 2 + 1) / (T / 2) ∧
      A / 2 ∣ B + T / 2 ∧ 1 ≤ (B + T / 2) / (A / 2) := by
  intro T
  have hT_pos : 0 < T := by
    have hlt := (mcfSeq_pos_iff_lt_mcfLen (x₁ := 2 * B) (x₂ := A) (k := 2) (by omega)).mpr
      (by omega)
    simpa [mcfSeq_add_two, T] using hlt
  have hT_lt : T < A := negMod_lt hA
  have hnm2 : negMod A T = 2 := by simpa [mcfSeq_add_two, T] using hm2
  have h2_lt_T : 2 < T := by rw [← hnm2]; exact negMod_lt hT_pos
  have hlenT : mcfLen T 2 = 2 := by
    have h1 := mcfLen_pos_right (x₁ := 2 * B) hA
    have h2 := mcfLen_pos_right (x₁ := A) hT_pos
    rw [h1, h2, hnm2] at hlenA; omega
  have h2T : 2 ∣ T := ((mcfLen_eq_two_iff hT_pos).mp hlenT).2
  have ht2 : 2 ≤ T / 2 := by omega
  have hdvdT : T ∣ A + 2 := by simpa [hnm2] using dvd_add_negMod (a := A) hT_pos
  have h2A : 2 ∣ A := by
    obtain ⟨q, hq⟩ := dvd_trans h2T hdvdT
    exact ⟨q - 1, by omega⟩
  have hdvd_a : T / 2 ∣ A / 2 + 1 :=
    (two_mul_dvd_two_mul_add_two_iff _ _).mp
      (by rwa [Nat.mul_div_cancel' h2T, Nat.mul_div_cancel' h2A])
  have hl2 : 2 ≤ (A / 2 + 1) / (T / 2) := by
    have hmul : (T / 2) * ((A / 2 + 1) / (T / 2)) = A / 2 + 1 := Nat.mul_div_cancel' hdvd_a
    have hlt' : T / 2 < A / 2 := by omega
    by_contra hlt2; have hle1 : (A / 2 + 1) / (T / 2) ≤ 1 := by omega
    have := Nat.mul_le_mul_left (T / 2) hle1; omega
  have hdvd_b : A / 2 ∣ B + T / 2 := (Nat.mul_dvd_mul_iff_left (a := 2) (by decide)).mp (by
    rw [Nat.mul_div_cancel' h2A, mul_add, Nat.mul_div_cancel' h2T]; exact dvd_add_negMod hA)
  have hk1 : 1 ≤ (B + T / 2) / (A / 2) := by
    have hmul : (A / 2) * ((B + T / 2) / (A / 2)) = B + T / 2 := Nat.mul_div_cancel' hdvd_b
    exact Nat.pos_of_ne_zero fun hz ↦ by rw [hz, mul_zero] at hmul; omega
  exact ⟨h2T, h2A, ht2, hdvd_a, hl2, hdvd_b, hk1⟩

/-- Explicit $\overline{\mathbf{r}}$-vector bijection for $\mathcal{P}_{3,n}$: smooth structures
correspond to triples `(k, ℓ, t)` with `1 ≤ k`, `2 ≤ ℓ`, `2 ≤ t`, and
`mcfLen (4 * (ℓ * t - 1)) (k * (ℓ * t - 1) - t) = n + 1`. -/
def sArithCP_equiv_rbar_three (n : ℕ) :
    SArithCP 3 n ≃
      {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 2 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧
        mcfLen (4 * (p.2.1 * p.2.2 - 1)) (p.1 * (p.2.1 * p.2.2 - 1) - p.2.2) = n + 1} :=
  (sArithCP_equiv_rbar 3 n).trans
    { toFun := fun ⟨⟨A, B⟩, hA, hB, hlenA, hlenB, hm2⟩ ↦ by
        dsimp only at hA hB hlenA hlenB hm2
        obtain ⟨h2T, h2A, ht2, hdvd_a, hl2, hdvd_b, hk1⟩ := rbar3_decomp hA hB hlenA hm2
        set T := negMod (2 * B) A
        have hT_div : (A / 2 + 1) / (T / 2) * (T / 2) - 1 = A / 2 := by
          rw [Nat.div_mul_cancel hdvd_a, Nat.add_sub_cancel]
        have hB_eq : (B + T / 2) / (A / 2) * (A / 2) - T / 2 = B := by
          rw [Nat.div_mul_cancel hdvd_b, Nat.add_sub_cancel]
        refine ⟨((B + T / 2) / (A / 2), (A / 2 + 1) / (T / 2), T / 2), hk1, hl2, ht2, ?_⟩
        rw [hT_div, hB_eq, show 4 * (A / 2) = 2 * A by omega, hlenB]
      invFun := fun ⟨⟨k, l, t⟩, hk, hl, ht, hlen⟩ ↦ by
        dsimp only at hk hl ht hlen
        set a := l * t - 1
        have hlt_ge : 4 ≤ l * t := by nlinarith
        have ha_add : a + 1 = l * t := by omega
        have ha_ge : t + 1 ≤ a := by nlinarith
        have ha_pos : 0 < a := by omega
        have hka : t + 1 ≤ k * a := by nlinarith
        have hb_pos : 0 < k * a - t := by omega
        have hb_add : k * a - t + t = k * a := by omega
        have hdvd1 : 2 * a ∣ 2 * (k * a - t) + 2 * t := ⟨k, by
          rw [show 2 * (k * a - t) + 2 * t = 2 * (k * a - t + t) by ring, hb_add]; ring⟩
        have hnm1 : negMod (2 * (k * a - t)) (2 * a) = 2 * t :=
          (eq_negMod_of_lt_of_dvd_add (by omega) hdvd1).symm
        have hdvd2 : 2 * t ∣ 2 * a + 2 := ⟨l, by
          rw [show 2 * a + 2 = 2 * (a + 1) by ring, ha_add]; ring⟩
        have hnm2 : negMod (2 * a) (2 * t) = 2 :=
          (eq_negMod_of_lt_of_dvd_add (by omega) hdvd2).symm
        have hlenA : mcfLen (2 * (k * a - t)) (2 * a) = 4 := by
          rw [mcfLen_pos_right (by omega), hnm1, mcfLen_pos_right (by omega), hnm2,
            (mcfLen_eq_two_iff (show 0 < 2 * t by omega)).mpr ⟨by decide, ⟨t, rfl⟩⟩]
        have hm3 : mcfSeq (2 * (k * a - t)) (2 * a) 3 = 2 := by
          simpa [mcfSeq_add_two, hnm1] using hnm2
        exact ⟨(2 * a, k * a - t), by omega, hb_pos, hlenA,
          by simpa [show 2 * (2 * a) = 4 * a by ring, a] using hlen, hm3⟩
      left_inv := fun ⟨⟨A, B⟩, hA, hB, hlenA, hlenB, hm2⟩ ↦ by
        dsimp only at hA hB hlenA hlenB hm2
        obtain ⟨_, h2A, _, hdvd_a, _, hdvd_b, _⟩ := rbar3_decomp hA hB hlenA hm2
        set T := negMod (2 * B) A
        apply Subtype.ext; dsimp only
        rw [Nat.div_mul_cancel hdvd_a, Nat.add_sub_cancel, Nat.div_mul_cancel hdvd_b,
          Nat.add_sub_cancel, Nat.mul_div_cancel' h2A]
      right_inv := fun ⟨⟨k, l, t⟩, hk, hl, ht, hlen⟩ ↦ by
        dsimp only at hk hl ht hlen
        set a := l * t - 1
        have hlt_ge : 4 ≤ l * t := by nlinarith
        have ha_add : a + 1 = l * t := by omega
        have ha_ge : t + 1 ≤ a := by nlinarith
        have ha_pos : 0 < a := by omega
        have hka : t + 1 ≤ k * a := by nlinarith
        have hb_add : k * a - t + t = k * a := by omega
        have hdvd1 : 2 * a ∣ 2 * (k * a - t) + 2 * t := ⟨k, by
          rw [show 2 * (k * a - t) + 2 * t = 2 * (k * a - t + t) by ring, hb_add]; ring⟩
        have hnm1 : negMod (2 * (k * a - t)) (2 * a) = 2 * t :=
          (eq_negMod_of_lt_of_dvd_add (by omega) hdvd1).symm
        apply Subtype.ext; dsimp only
        rw [hnm1, Nat.mul_div_right t (by decide), Nat.mul_div_right a (by decide),
          ha_add, hb_add, Nat.mul_div_left l (by omega : 0 < t), Nat.mul_div_left k ha_pos] }

end RBarParam

end Papers.arxiv_1903_01398
