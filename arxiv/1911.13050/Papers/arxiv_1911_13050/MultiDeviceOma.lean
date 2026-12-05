module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Power and Blocklength Optimization for URLLC in a
   Factory Automation Scenario", arXiv:1911.13050 (v1), https://arxiv.org/abs/1911.13050.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_13050.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multi-Device OMA Resource Allocation, Theorem 3, Dual Decomposition, and Greedy Rounding

This module formalizes Section IV (`Extension to More Devices for the OMA Scheme`,
`\label{Ktarget}`--`\label{frgtftgf}`) and Appendix D of
Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, and Arumugam Nallanathan, *Joint Power and
Blocklength Optimization for URLLC in a Factory Automation Scenario* (`arXiv:1911.13050v1`),
under standard Lean axioms:

1. **Multi-Device OMA System Model & Problem**:
   `nonLastDevices`, `multiOmaErr`, `MultiOmaFeasible`, and `IsMultiOmaOptimal`.
2. **Problem Reformulation**:
   Tightness of the reliability constraints (`multiOma_optimal_err_eq`) and total energy budget
   (`multiOma_optimal_energy_eq`) at any global optimum, together with high-SNR transmit power
   `multiOmaHighSnrPower` ($\chi_k(m_k)$) and device energy cost `multiOmaDeviceEnergy`
   ($g_k(m_k) = m_k \chi_k(m_k)$).
3. **Theorem 3 (`\label{theorem3}`, Appendix D) & Repaired Monotonicity**:
   Strict convexity of $g_k(m_k)$ on $(0, s_+^2)$ (`strictConvexOn_multiOmaDeviceEnergy`), exact
   first derivative (`hasDerivAt_multiOmaEnergyFormula`), and repaired strict decrease on any
   interval $(0, m_{\max}]$ with $m_{\max} \le s_+^2$ and $g_k'(m_{\max}) \le 0$
   (`strictAntiOn_multiOmaDeviceEnergy_of_deriv_nonpos`).
4. **Coupled Blocklength Bounds, Lagrangian Dual
   (`\label{wdwf}`--`\label{efrshy}`), and Greedy Integer Rounding**:
   Monotonicity and finite-step stabilization of the coupled lower/upper bound iteration
   (`multiOma_coupled_bounds_step`), antitonicity of the dual sum $F(\lambda)$
   (`multiOma_dual_antitone`), and feasibility of greedy blocklength rounding
   (`multiOma_greedy_rounding_feasible`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_13050

open Filter Set
open scoped Topology

/-! ### Multi-Device OMA System Model and Resource Allocation Problem -/

/-- Finset of the first $K - 1$ devices $\mathcal{K} \setminus \{K\}$ indexed by `k.val + 1 < K`. -/
def nonLastDevices (K : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun k : Fin K ↦ k.val + 1 < K)

/-- Defining formula for `nonLastDevices`. -/
theorem nonLastDevices_def (K : ℕ) :
    nonLastDevices K = Finset.univ.filter (fun k : Fin K ↦ k.val + 1 < K) := by
  rw [nonLastDevices]

/-- Membership characterization for `nonLastDevices`. -/
@[simp]
theorem mem_nonLastDevices {K : ℕ} {k : Fin K} :
    k ∈ nonLastDevices K ↔ k.val + 1 < K := by
  rw [nonLastDevices_def, Finset.mem_filter]
  simp

/-- When $2 \le K$, `nonLastDevices K` is nonempty (containing device $0$). -/
theorem nonLastDevices_nonempty {K : ℕ} (hK : 2 ≤ K) :
    (nonLastDevices K).Nonempty :=
  ⟨⟨0, by omega⟩, mem_nonLastDevices.mpr (by simp; omega)⟩

/-- Decoding error probability $\varepsilon_k = Q(f(p_k h_k, m_k, D))$ of device $k \in \mathcal{K}$
in the multi-device OMA problem. -/
def multiOmaErr {K : ℕ} (h : Fin K → ℝ) (D : ℝ) (m : Fin K → ℕ) (p : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  fblErr (p k * h k) (m k) D

/-- Defining formula for `multiOmaErr`. -/
theorem multiOmaErr_def {K : ℕ} (h : Fin K → ℝ) (D : ℝ) (m : Fin K → ℕ) (p : Fin K → ℝ)
    (k : Fin K) :
    multiOmaErr h D m p k = fblErr (p k * h k) (m k) D := by
  rw [multiOmaErr]

/-- Feasibility predicate for the multi-device OMA problem: positive integer
blocklengths $1 \le m_k$ with $\sum_{k \in \mathcal{K}} m_k \le M$, positive powers $0 < p_k$,
reliability constraints $\varepsilon_k \le \varepsilon_k^{\max}$ for $k \in \mathcal{K} \setminus
\{K\}$, and total energy budget $\sum_{k \in \mathcal{K}} m_k p_k \le E_{\mathrm{tot}}$. -/
def MultiOmaFeasible {K : ℕ} (h : Fin K → ℝ) (D E_tot : ℝ) (εMax : Fin K → ℝ) (M : ℕ)
    (m : Fin K → ℕ) (p : Fin K → ℝ) : Prop :=
  (∀ k, 1 ≤ m k) ∧ (∑ k, m k) ≤ M ∧ (∀ k, 0 < p k) ∧
    (∀ k : Fin K, k.val + 1 < K → multiOmaErr h D m p k ≤ εMax k) ∧
    (∑ k, (m k : ℝ) * p k) ≤ E_tot

/-- Defining equivalence for `MultiOmaFeasible`. -/
theorem multiOmaFeasible_def {K : ℕ} (h : Fin K → ℝ) (D E_tot : ℝ) (εMax : Fin K → ℝ) (M : ℕ)
    (m : Fin K → ℕ) (p : Fin K → ℝ) :
    MultiOmaFeasible h D E_tot εMax M m p ↔
      (∀ k, 1 ≤ m k) ∧ (∑ k, m k) ≤ M ∧ (∀ k, 0 < p k) ∧
        (∀ k : Fin K, k.val + 1 < K → multiOmaErr h D m p k ≤ εMax k) ∧
        (∑ k, (m k : ℝ) * p k) ≤ E_tot := by
  rw [MultiOmaFeasible]

/-- Global optimality predicate for the multi-device OMA problem: `(m, p)` is
feasible and minimizes the decoding error probability $\varepsilon_K$ of the $K$-th device
`⟨K - 1, _⟩` over all feasible allocations. -/
def IsMultiOmaOptimal {K : ℕ} (hK : 2 ≤ K) (h : Fin K → ℝ) (D E_tot : ℝ) (εMax : Fin K → ℝ)
    (M : ℕ) (m : Fin K → ℕ) (p : Fin K → ℝ) : Prop :=
  MultiOmaFeasible h D E_tot εMax M m p ∧
    ∀ m' p', MultiOmaFeasible h D E_tot εMax M m' p' →
      multiOmaErr h D m p ⟨K - 1, by omega⟩ ≤ multiOmaErr h D m' p' ⟨K - 1, by omega⟩

/-- Defining equivalence for `IsMultiOmaOptimal`. -/
theorem isMultiOmaOptimal_def {K : ℕ} (hK : 2 ≤ K) (h : Fin K → ℝ) (D E_tot : ℝ)
    (εMax : Fin K → ℝ) (M : ℕ) (m : Fin K → ℕ) (p : Fin K → ℝ) :
    IsMultiOmaOptimal hK h D E_tot εMax M m p ↔
      MultiOmaFeasible h D E_tot εMax M m p ∧
        ∀ m' p', MultiOmaFeasible h D E_tot εMax M m' p' →
          multiOmaErr h D m p ⟨K - 1, by omega⟩ ≤ multiOmaErr h D m' p' ⟨K - 1, by omega⟩ := by
  rw [IsMultiOmaOptimal]

/-! ### Problem Reformulation and High-SNR Power-Blocklength Relation -/

/-- **Constraint tightness at optimality, part 1 (Section IV.B)**: at any global
optimum of the multi-device OMA problem with positive channel gains,
$D > 0$, and $\varepsilon_k^{\max} < 1$, every reliability constraint
$\varepsilon_k = \varepsilon_k^{\max}$ ($k \in \mathcal{K} \setminus \{K\}$) holds with equality. -/
theorem multiOma_optimal_err_eq {K : ℕ} {hK : 2 ≤ K} {h : Fin K → ℝ} {D E_tot : ℝ}
    {εMax : Fin K → ℝ} {M : ℕ} {m : Fin K → ℕ} {p : Fin K → ℝ}
    (hh : ∀ k, 0 < h k) (hD : 0 < D) (hεMax : ∀ k : Fin K, k.val + 1 < K → εMax k < 1)
    (hopt : IsMultiOmaOptimal hK h D E_tot εMax M m p)
    {k : Fin K} (hk : k.val + 1 < K) :
    multiOmaErr h D m p k = εMax k := by
  rw [isMultiOmaOptimal_def, multiOmaFeasible_def] at hopt
  obtain ⟨⟨hm, hm_sum, hp, herr, henergy⟩, hmin⟩ := hopt
  by_contra hne
  have hlt : fblErr (p k * h k) (m k) D < εMax k := by
    have herr_k := herr k hk
    rw [multiOmaErr_def] at herr_k hne
    exact lt_of_le_of_ne herr_k hne
  let kLast : Fin K := ⟨K - 1, by omega⟩
  have hne_last : k ≠ kLast := by
    intro heq
    have : k.val = K - 1 := congrArg Fin.val heq
    omega
  have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by have := hm k; omega)
  have hmLast_pos : (0 : ℝ) < (m kLast : ℝ) := Nat.cast_pos.mpr (by have := hm kLast; omega)
  obtain ⟨pk', hpk'_pos, hpk'_le, hpk'_eq⟩ :=
    exists_power_eq_fblErr_of_le (hh k) hmk_pos hD (hp k) (hεMax k hk) hlt.le
  have hpk'_lt : pk' < p k := by
    refine lt_of_le_of_ne hpk'_le ?_
    intro heq
    rw [heq] at hpk'_eq
    linarith
  set Δp : ℝ := p k - pk'
  have hΔp : 0 < Δp := sub_pos.mpr hpk'_lt
  set pLast' : ℝ := p kLast + ((m k : ℝ) / (m kLast : ℝ)) * Δp
  have hpLast_lt : p kLast < pLast' := by
    have hadd : 0 < ((m k : ℝ) / (m kLast : ℝ)) * Δp :=
      mul_pos (div_pos hmk_pos hmLast_pos) hΔp
    linarith
  have hpLast'_pos : 0 < pLast' := lt_trans (hp kLast) hpLast_lt
  set p' : Fin K → ℝ := Function.update (Function.update p k pk') kLast pLast'
  have hp'_last : p' kLast = pLast' := by
    dsimp [p']
    rw [Function.update_self]
  have hp'_k : p' k = pk' := by
    dsimp [p']
    rw [Function.update_of_ne hne_last, Function.update_self]
  have hp'_other : ∀ j : Fin K, j ≠ k → j ≠ kLast → p' j = p j := by
    intro j hjk hjLast
    dsimp [p']
    rw [Function.update_of_ne hjLast, Function.update_of_ne hjk]
  have henergy_eq : ∑ j : Fin K, (m j : ℝ) * p' j = ∑ j : Fin K, (m j : ℝ) * p j := by
    have hkLast_mem : kLast ∈ Finset.univ.erase k :=
      Finset.mem_erase.mpr ⟨hne_last.symm, Finset.mem_univ kLast⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (Finset.univ.erase k) _ hkLast_mem,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (m j : ℝ) * p j) (Finset.mem_univ k),
      ← Finset.add_sum_erase (Finset.univ.erase k) (fun j ↦ (m j : ℝ) * p j) hkLast_mem]
    have hsum_rest :
        ∑ j ∈ (Finset.univ.erase k).erase kLast, (m j : ℝ) * p' j =
          ∑ j ∈ (Finset.univ.erase k).erase kLast, (m j : ℝ) * p j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      rw [hp'_other j hj.2.1 hj.1]
    rw [hsum_rest, hp'_k, hp'_last]
    have hmLast_ne : (m kLast : ℝ) ≠ 0 := hmLast_pos.ne'
    have hpair :
        (m k : ℝ) * pk' + (m kLast : ℝ) * pLast' =
          (m k : ℝ) * p k + (m kLast : ℝ) * p kLast := by
      dsimp [pLast', Δp]
      field_simp [hmLast_ne]
      ring
    linarith
  have hfeas' : MultiOmaFeasible h D E_tot εMax M m p' := by
    rw [multiOmaFeasible_def]
    refine ⟨hm, hm_sum, ?_, ?_, by linarith⟩
    · intro j
      by_cases hjLast : j = kLast
      · rw [hjLast, hp'_last]; exact hpLast'_pos
      · by_cases hjk : j = k
        · rw [hjk, hp'_k]; exact hpk'_pos
        · rw [hp'_other j hjk hjLast]; exact hp j
    · intro j hj
      have hj_ne_last : j ≠ kLast := by
        intro heq
        have : j.val = K - 1 := congrArg Fin.val heq
        omega
      by_cases hjk : j = k
      · rw [hjk, multiOmaErr_def, hp'_k, hpk'_eq]
      · rw [multiOmaErr_def, hp'_other j hjk hj_ne_last]
        exact herr j hj
  have hle_err := hmin m p' hfeas'
  have hlt_err : multiOmaErr h D m p' kLast < multiOmaErr h D m p kLast := by
    rw [multiOmaErr_def, multiOmaErr_def, hp'_last]
    exact strictAntiOn_fblErr_snr hmLast_pos hD.le
      (mul_pos (hp kLast) (hh kLast)) (mul_pos hpLast'_pos (hh kLast))
      (mul_lt_mul_of_pos_right hpLast_lt (hh kLast))
  linarith

/-- **Constraint tightness at optimality, part 2 (Section IV.B)**: at any global
optimum of the multi-device OMA problem with $h_K > 0$ and $D > 0$, the total
energy constraint $\sum_{k \in \mathcal{K}} m_k p_k = E_{\mathrm{tot}}$ holds with equality. -/
theorem multiOma_optimal_energy_eq {K : ℕ} {hK : 2 ≤ K} {h : Fin K → ℝ} {D E_tot : ℝ}
    {εMax : Fin K → ℝ} {M : ℕ} {m : Fin K → ℕ} {p : Fin K → ℝ}
    (hhLast : 0 < h ⟨K - 1, by omega⟩) (hD : 0 < D)
    (hopt : IsMultiOmaOptimal hK h D E_tot εMax M m p) :
    (∑ k, (m k : ℝ) * p k) = E_tot := by
  rw [isMultiOmaOptimal_def, multiOmaFeasible_def] at hopt
  obtain ⟨⟨hm, hm_sum, hp, herr, henergy⟩, hmin⟩ := hopt
  by_contra hne
  have hlt : (∑ k, (m k : ℝ) * p k) < E_tot := lt_of_le_of_ne henergy hne
  let kLast : Fin K := ⟨K - 1, by omega⟩
  have hmLast_pos : (0 : ℝ) < (m kLast : ℝ) := Nat.cast_pos.mpr (by have := hm kLast; omega)
  have hmLast_ne : (m kLast : ℝ) ≠ 0 := hmLast_pos.ne'
  set δ : ℝ := (E_tot - ∑ k, (m k : ℝ) * p k) / (m kLast : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hmLast_pos
  set pLast' : ℝ := p kLast + δ
  have hpLast_lt : p kLast < pLast' := by linarith
  have hpLast'_pos : 0 < pLast' := lt_trans (hp kLast) hpLast_lt
  set p' : Fin K → ℝ := Function.update p kLast pLast'
  have hp'_last : p' kLast = pLast' := Function.update_self kLast pLast' p
  have hp'_other : ∀ j : Fin K, j ≠ kLast → p' j = p j :=
    fun j hj ↦ Function.update_of_ne hj pLast' p
  have henergy_eq : ∑ j : Fin K, (m j : ℝ) * p' j = E_tot := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
    have hsum_rest :
        ∑ j ∈ Finset.univ.erase kLast, (m j : ℝ) * p' j =
          ∑ j ∈ Finset.univ.erase kLast, (m j : ℝ) * p j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hp'_other j (Finset.mem_erase.mp hj).1]
    rw [hsum_rest, hp'_last]
    have hrest_eq :
        ∑ j ∈ Finset.univ.erase kLast, (m j : ℝ) * p j =
          (∑ j : Fin K, (m j : ℝ) * p j) - (m kLast : ℝ) * p kLast := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (m j : ℝ) * p j) (Finset.mem_univ kLast)]
      ring
    rw [hrest_eq]
    dsimp [pLast', δ]
    field_simp [hmLast_ne]
    ring
  have hfeas' : MultiOmaFeasible h D E_tot εMax M m p' := by
    rw [multiOmaFeasible_def]
    refine ⟨hm, hm_sum, ?_, ?_, by linarith⟩
    · intro j
      by_cases hj : j = kLast
      · rw [hj, hp'_last]; exact hpLast'_pos
      · rw [hp'_other j hj]; exact hp j
    · intro j hj
      have hj_ne : j ≠ kLast := by
        intro heq
        have : j.val = K - 1 := congrArg Fin.val heq
        omega
      rw [multiOmaErr_def, hp'_other j hj_ne]
      exact herr j hj
  have hle_err := hmin m p' hfeas'
  have hlt_err : multiOmaErr h D m p' kLast < multiOmaErr h D m p kLast := by
    rw [multiOmaErr_def, multiOmaErr_def, hp'_last]
    exact strictAntiOn_fblErr_snr hmLast_pos hD.le
      (mul_pos (hp kLast) hhLast) (mul_pos hpLast'_pos hhLast)
      (mul_lt_mul_of_pos_right hpLast_lt hhLast)
  linarith

/-- High-SNR ($V \approx 1$) required transmit power
$\chi_k(m_k) = (2^{D/m_k + Q^{-1}(\varepsilon_k^{\max})/(\ln 2 \sqrt{m_k})} - 1)/h_k$
from `\label{acfref}`. -/
def multiOmaHighSnrPower (h D εMax m : ℝ) : ℝ :=
  highSnrPower h m D εMax

/-- Defining formula for `multiOmaHighSnrPower`. -/
theorem multiOmaHighSnrPower_def (h D εMax m : ℝ) :
    multiOmaHighSnrPower h D εMax m = highSnrPower h m D εMax := by
  rw [multiOmaHighSnrPower]

/-- Positivity of `multiOmaHighSnrPower` for $h, D, m > 0$ and $\varepsilon^{\max} \in (0, 1/2)$. -/
theorem multiOmaHighSnrPower_pos {h D εMax m : ℝ} (hh : 0 < h) (hD : 0 < D) (hm : 0 < m)
    (hε : εMax ∈ Ioo 0 (1 / 2)) :
    0 < multiOmaHighSnrPower h D εMax m := by
  rw [multiOmaHighSnrPower_def]
  exact highSnrPower_pos hh hm hD hε

/-- High-SNR device energy cost $g_k(m_k) = m_k \chi_k(m_k)$ from Section IV.C. -/
def multiOmaDeviceEnergy (h D εMax m : ℝ) : ℝ :=
  m * multiOmaHighSnrPower h D εMax m

/-- Defining formula for `multiOmaDeviceEnergy`. -/
theorem multiOmaDeviceEnergy_def (h D εMax m : ℝ) :
    multiOmaDeviceEnergy h D εMax m = m * multiOmaHighSnrPower h D εMax m := by
  rw [multiOmaDeviceEnergy]

/-- Positivity of `multiOmaDeviceEnergy` for $h, D, m > 0$ and $\varepsilon^{\max} \in (0, 1/2)$. -/
theorem multiOmaDeviceEnergy_pos {h D εMax m : ℝ} (hh : 0 < h) (hD : 0 < D) (hm : 0 < m)
    (hε : εMax ∈ Ioo 0 (1 / 2)) :
    0 < multiOmaDeviceEnergy h D εMax m := by
  rw [multiOmaDeviceEnergy_def]
  exact mul_pos hm (multiOmaHighSnrPower_pos hh hD hm hε)

/-! ### Theorem 3 (Appendix D): Convexity Region and Repaired Monotonicity -/

/-- Reliability-quantile coefficient $A_k = Q^{-1}(\varepsilon_k^{\max}) / \ln 2$ from
Theorem 3. -/
def multiOmaCoeff (εMax : ℝ) : ℝ :=
  qInv εMax / Real.log 2

/-- Defining formula for `multiOmaCoeff`. -/
theorem multiOmaCoeff_def (εMax : ℝ) :
    multiOmaCoeff εMax = qInv εMax / Real.log 2 := by
  rw [multiOmaCoeff]

/-- Positivity of `multiOmaCoeff εMax` for $\varepsilon^{\max} \in (0, 1/2)$. -/
theorem multiOmaCoeff_pos {εMax : ℝ} (hε : εMax ∈ Ioo 0 (1 / 2)) :
    0 < multiOmaCoeff εMax := by
  rw [multiOmaCoeff_def]
  exact div_pos (qInv_pos_of_mem_Ioo hε) (Real.log_pos one_lt_two)

/-- Square-root blocklength convexity threshold
$s_+ = \frac{1}{2}(\frac{3}{4} A \ln 2 + \sqrt{\frac{9}{16}(\ln 2)^2 A^2 + 8 D \ln 2})$
from `\label{fdvtgxdtr}`. -/
def multiOmaConvexThreshold (A D : ℝ) : ℝ :=
  ((3 / 4) * A * Real.log 2 +
    Real.sqrt ((9 / 16) * (Real.log 2) ^ 2 * A ^ 2 + 8 * D * Real.log 2)) / 2

/-- Defining formula for `multiOmaConvexThreshold`. -/
theorem multiOmaConvexThreshold_def (A D : ℝ) :
    multiOmaConvexThreshold A D =
      ((3 / 4) * A * Real.log 2 +
        Real.sqrt ((9 / 16) * (Real.log 2) ^ 2 * A ^ 2 + 8 * D * Real.log 2)) / 2 := by
  rw [multiOmaConvexThreshold]

/-- Positivity of `multiOmaConvexThreshold A D` for $D > 0$ and $A \ge 0$. -/
theorem multiOmaConvexThreshold_pos {A D : ℝ} (hA : 0 ≤ A) (hD : 0 < D) :
    0 < multiOmaConvexThreshold A D := by
  rw [multiOmaConvexThreshold_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : 0 ≤ (3 / 4) * A * Real.log 2 := by positivity
  have hrad : 0 < (9 / 16) * (Real.log 2) ^ 2 * A ^ 2 + 8 * D * Real.log 2 := by positivity
  have hsqrt : 0 < Real.sqrt ((9 / 16) * (Real.log 2) ^ 2 * A ^ 2 + 8 * D * Real.log 2) :=
    Real.sqrt_pos.mpr hrad
  linarith

/-- Rewriting `multiOmaDeviceEnergy h D εMax m` in terms of `multiOmaCoeff εMax` for $m > 0$. -/
theorem multiOmaDeviceEnergy_eq_formula {h D εMax m : ℝ} (hm : 0 < m) :
    multiOmaDeviceEnergy h D εMax m =
      (m / h) * ((2 : ℝ) ^ (D / m + multiOmaCoeff εMax / Real.sqrt m) - 1) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  rw [multiOmaDeviceEnergy_def, multiOmaHighSnrPower_def, highSnrPower_def, multiOmaCoeff_def]
  have hexp :
      qInv εMax / (Real.log 2 * Real.sqrt m) = (qInv εMax / Real.log 2) / Real.sqrt m := by
    field_simp [hlog2, hsm]
  rw [hexp]
  ring

/-- Logarithmic auxiliary function $\tilde J(m) = \ln m + (D / m + A / \sqrt{m}) \ln 2$ from
`\label{asdcfrgat}` in Appendix D. -/
private def logAuxEnergy (D A m : ℝ) : ℝ :=
  Real.log m + (D / m + A / Real.sqrt m) * Real.log 2

private theorem hasDerivAt_logAuxEnergy {D A m : ℝ} (hm : 0 < m) :
    HasDerivAt (logAuxEnergy D A)
      (1 / m - (D * Real.log 2) / m ^ 2 - (A * Real.log 2) / (2 * m * Real.sqrt m)) m := by
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hs2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hlog : HasDerivAt Real.log (1 / m) m := by
    simpa [one_div] using Real.hasDerivAt_log hm.ne'
  have hdivD : HasDerivAt (fun x : ℝ ↦ D / x) (-D / m ^ 2) m := by
    simpa using (hasDerivAt_const m D).fun_div (hasDerivAt_id' m) hm.ne'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt m)) m := by
    simpa [one_div] using Real.hasDerivAt_sqrt hm.ne'
  have hdivA : HasDerivAt (fun x : ℝ ↦ A / Real.sqrt x)
      (-A * (1 / (2 * Real.sqrt m)) / Real.sqrt m ^ 2) m := by
    simpa using (hasDerivAt_const m A).fun_div hsqrt hsm
  have htot := hlog.fun_add ((hdivD.fun_add hdivA).mul_const (Real.log 2))
  refine htot.congr_deriv ?_
  rw [hs2]
  field_simp [hm.ne', hsm]
  ring

private theorem hasDerivAt_deriv_logAuxEnergy {D A m : ℝ} (hm : 0 < m) :
    HasDerivAt (deriv (logAuxEnergy D A))
      ((2 * D * Real.log 2 - m + (3 / 4) * A * Real.sqrt m * Real.log 2) / m ^ 3) m := by
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hs2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hev : deriv (logAuxEnergy D A) =ᶠ[𝓝 m]
      fun x : ℝ ↦ 1 / x - (D * Real.log 2) / x ^ 2 -
        (A * Real.log 2) / (2 * x * Real.sqrt x) := by
    filter_upwards [eventually_gt_nhds hm] with x hx
    exact (hasDerivAt_logAuxEnergy hx).deriv
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / m ^ 2) m := by
    simpa using (hasDerivAt_const m (1 : ℝ)).fun_div (hasDerivAt_id' m) hm.ne'
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * m) m := by
    simpa [sq, two_mul] using (hasDerivAt_id' m).fun_mul (hasDerivAt_id' m)
  have h2 : HasDerivAt (fun x : ℝ ↦ (D * Real.log 2) / x ^ 2)
      (-(D * Real.log 2) * (2 * m) / (m ^ 2) ^ 2) m := by
    simpa using (hasDerivAt_const m (D * Real.log 2)).fun_div hsq (pow_ne_zero 2 hm.ne')
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt m)) m := by
    simpa [one_div] using Real.hasDerivAt_sqrt hm.ne'
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.sqrt x)
      ((2 * 1) * Real.sqrt m + (2 * m) * (1 / (2 * Real.sqrt m))) m :=
    ((hasDerivAt_id' m).const_mul 2).fun_mul hsqrt
  have hden_ne : 2 * m * Real.sqrt m ≠ 0 := by positivity
  have h3 : HasDerivAt (fun x : ℝ ↦ (A * Real.log 2) / (2 * x * Real.sqrt x))
      (-(A * Real.log 2) * ((2 * 1) * Real.sqrt m + (2 * m) * (1 / (2 * Real.sqrt m))) /
        (2 * m * Real.sqrt m) ^ 2) m := by
    simpa using (hasDerivAt_const m (A * Real.log 2)).fun_div hden hden_ne
  refine (((h1.fun_sub h2).fun_sub h3).congr_of_eventuallyEq hev).congr_deriv ?_
  have hden_sq : (2 * m * Real.sqrt m) ^ 2 = 4 * m ^ 3 := by
    calc (2 * m * Real.sqrt m) ^ 2
        = 4 * m ^ 2 * (Real.sqrt m ^ 2) := by ring
      _ = 4 * m ^ 2 * m := by rw [hs2]
      _ = 4 * m ^ 3 := by ring
  rw [hden_sq]
  field_simp [hm.ne', hsm]
  have hs2' : Real.log 2 * Real.sqrt m ^ 2 * A = Real.log 2 * m * A := by rw [hs2]
  linarith

private theorem quadratic_pos_of_lt_threshold {A D m : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hm0 : 0 < m) (hm_lt : m < (multiOmaConvexThreshold A D) ^ 2) :
    0 < 2 * D * Real.log 2 - m + (3 / 4) * A * Real.sqrt m * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set b : ℝ := (3 / 4) * A * Real.log 2
  set c : ℝ := 2 * D * Real.log 2
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have hrad_eq : (9 / 16) * (Real.log 2) ^ 2 * A ^ 2 + 8 * D * Real.log 2 = b ^ 2 + 4 * c := by
    dsimp [b, c]; ring
  set r : ℝ := Real.sqrt (b ^ 2 + 4 * c)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = b ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
  have hb_lt_r : b < r := by nlinarith
  have hthr_eq : multiOmaConvexThreshold A D = (b + r) / 2 := by
    rw [multiOmaConvexThreshold_def, hrad_eq]
  have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hs_lt : Real.sqrt m < (b + r) / 2 := by
    rw [← hthr_eq, ← Real.sqrt_sq (multiOmaConvexThreshold_pos hA.le hD).le]
    exact Real.sqrt_lt_sqrt hm0.le hm_lt
  have h_abs : |2 * Real.sqrt m - b| < |r| := by
    rw [abs_of_pos hr_pos, abs_lt]
    constructor <;> linarith
  have h_sq : (2 * Real.sqrt m - b) ^ 2 < r ^ 2 := sq_lt_sq.mpr h_abs
  have hm_eq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have hquad : 4 * (Real.sqrt m ^ 2 - b * Real.sqrt m - c) < 0 := by
    calc 4 * (Real.sqrt m ^ 2 - b * Real.sqrt m - c)
        = (2 * Real.sqrt m - b) ^ 2 - (b ^ 2 + 4 * c) := by ring
      _ = (2 * Real.sqrt m - b) ^ 2 - r ^ 2 := by rw [hr_sq]
      _ < 0 := sub_neg.mpr h_sq
  rw [hm_eq] at hquad
  dsimp [b, c] at hquad
  linarith

/-- **Theorem 3, convexity (`\label{theorem3}`, Appendix D)**: for $h > 0$, $D > 0$, and $A > 0$,
the function $m \mapsto \frac{m}{h}(2^{D/m + A/\sqrt{m}} - 1)$ is strictly convex on the open
interval $(0, s_+^2)$, where $s_+ = \mathrm{multiOmaConvexThreshold}(A, D)$ is the right-hand
side of `\label{fdvtgxdtr}`. -/
theorem strictConvexOn_multiOmaDeviceEnergy {h D A : ℝ} (hh : 0 < h) (hD : 0 < D) (hA : 0 < A) :
    StrictConvexOn ℝ (Ioo 0 ((multiOmaConvexThreshold A D) ^ 2))
      (fun m ↦ (m / h) * ((2 : ℝ) ^ (D / m + A / Real.sqrt m) - 1)) := by
  set B : ℝ := (multiOmaConvexThreshold A D) ^ 2
  have hlogAux_conv : StrictConvexOn ℝ (Ioo 0 B) (logAuxEnergy D A) := by
    have hcont : ContinuousOn (logAuxEnergy D A) (Ioo 0 B) := fun m hm ↦
      (hasDerivAt_logAuxEnergy (mem_Ioo.mp hm).1).continuousAt.continuousWithinAt
    refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 B) hcont fun m hm ↦ ?_
    rw [interior_Ioo, mem_Ioo] at hm
    rw [Function.iterate_succ_apply', Function.iterate_one,
      (hasDerivAt_deriv_logAuxEnergy hm.1).deriv]
    exact div_pos (quadratic_pos_of_lt_threshold hA hD hm.1 hm.2) (pow_pos hm.1 3)
  have hJ_conv : StrictConvexOn ℝ (Ioo 0 B)
      (fun m ↦ m * (2 : ℝ) ^ (D / m + A / Real.sqrt m)) := by
    refine ⟨convex_Ioo 0 B, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    dsimp only
    simp only [smul_eq_mul]
    have hexp_eq : ∀ z : ℝ, 0 < z →
        z * (2 : ℝ) ^ (D / z + A / Real.sqrt z) = Real.exp (logAuxEnergy D A z) := by
      intro z hz
      rw [logAuxEnergy, Real.exp_add, Real.exp_log hz, Real.rpow_def_of_pos zero_lt_two]
      congr 2
      ring
    have hx0 : 0 < x := (mem_Ioo.mp hx).1
    have hy0 : 0 < y := (mem_Ioo.mp hy).1
    have hcomb0 : 0 < a * x + b * y := by positivity
    rw [hexp_eq (a * x + b * y) hcomb0, hexp_eq x hx0, hexp_eq y hy0]
    have hlt := hlogAux_conv.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hlt
    calc Real.exp (logAuxEnergy D A (a * x + b * y))
        < Real.exp (a * logAuxEnergy D A x + b * logAuxEnergy D A y) :=
          Real.exp_strictMono hlt
      _ ≤ a * Real.exp (logAuxEnergy D A x) + b * Real.exp (logAuxEnergy D A y) := by
          simpa [smul_eq_mul] using
            convexOn_exp.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  refine ⟨convex_Ioo 0 B, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hJ := hJ_conv.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hJ
  have hsplit : ∀ z : ℝ,
      (z / h) * ((2 : ℝ) ^ (D / z + A / Real.sqrt z) - 1) =
        (1 / h) * (z * (2 : ℝ) ^ (D / z + A / Real.sqrt z)) - (1 / h) * z := fun z ↦ by ring
  rw [hsplit (a * x + b * y), hsplit x, hsplit y]
  have hlin : (1 / h) * (a * x + b * y) = a * ((1 / h) * x) + b * ((1 / h) * y) := by ring
  have hmul := mul_lt_mul_of_pos_left hJ (one_div_pos.mpr hh)
  linarith

/-- Corollary of Theorem 3 directly for `multiOmaDeviceEnergy h D εMax` when
$\varepsilon^{\max} \in (0, 1/2)$. -/
theorem strictConvexOn_multiOmaDeviceEnergy_of_eps {h D εMax : ℝ} (hh : 0 < h) (hD : 0 < D)
    (hε : εMax ∈ Ioo 0 (1 / 2)) :
    StrictConvexOn ℝ (Ioo 0 ((multiOmaConvexThreshold (multiOmaCoeff εMax) D) ^ 2))
      (multiOmaDeviceEnergy h D εMax) := by
  have hconv := strictConvexOn_multiOmaDeviceEnergy hh hD (multiOmaCoeff_pos hε)
  refine ⟨hconv.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [multiOmaDeviceEnergy_eq_formula (mem_Ioo.mp hx).1,
    multiOmaDeviceEnergy_eq_formula (mem_Ioo.mp hy).1,
    multiOmaDeviceEnergy_eq_formula (mem_Ioo.mp (hconv.1 hx hy ha.le hb.le hab)).1]
  exact hconv.2 hx hy hxy ha hb hab

/-- Exact first derivative `\label{dfrefe}` of $m \mapsto \frac{m}{h}(2^{D/m + A/\sqrt{m}} - 1)$
at $m > 0$ (Appendix D). -/
theorem hasDerivAt_multiOmaEnergyFormula (h D A : ℝ) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (fun x : ℝ ↦ (x / h) * ((2 : ℝ) ^ (D / x + A / Real.sqrt x) - 1))
      ((1 / h) * ((2 : ℝ) ^ (D / m + A / Real.sqrt m) *
        (1 - (D * Real.log 2) / m - (A * Real.log 2) / (2 * Real.sqrt m)) - 1)) m := by
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hs2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hdivD : HasDerivAt (fun x : ℝ ↦ D / x) (-D / m ^ 2) m := by
    simpa using (hasDerivAt_const m D).fun_div (hasDerivAt_id' m) hm.ne'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt m)) m := by
    simpa [one_div] using Real.hasDerivAt_sqrt hm.ne'
  have hdivA : HasDerivAt (fun x : ℝ ↦ A / Real.sqrt x)
      (-A * (1 / (2 * Real.sqrt m)) / Real.sqrt m ^ 2) m := by
    simpa using (hasDerivAt_const m A).fun_div hsqrt hsm
  have hexp : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (D / x + A / Real.sqrt x))
      ((2 : ℝ) ^ (D / m + A / Real.sqrt m) *
        (Real.log 2 * (-D / m ^ 2 + -A * (1 / (2 * Real.sqrt m)) / Real.sqrt m ^ 2))) m := by
    have heq : (fun x : ℝ ↦ (2 : ℝ) ^ (D / x + A / Real.sqrt x)) =
        fun x : ℝ ↦ Real.exp (Real.log 2 * (D / x + A / Real.sqrt x)) :=
      funext fun x ↦ Real.rpow_def_of_pos zero_lt_two _
    rw [heq]
    refine (((hdivD.fun_add hdivA).const_mul (Real.log 2)).exp).congr_deriv ?_
    rw [← Real.rpow_def_of_pos zero_lt_two]
  have hprod := ((hasDerivAt_id' m).div_const h).fun_mul (hexp.sub_const 1)
  refine hprod.congr_deriv ?_
  rw [hs2]
  field_simp [hm.ne', hsm]
  ring

/-- **Theorem 3, repaired monotonicity (`\label{theorem3}`, Appendix D)**: on any interval
$(0, m_{\max}]$ with $0 < m_{\max} \le s_+^2$ where the derivative at the right endpoint is
nonpositive (`deriv g mMax ≤ 0`), $g(m) = \frac{m}{h}(2^{D/m + A/\sqrt{m}} - 1)$ is strictly
decreasing (`StrictAntiOn`) on $(0, m_{\max}]$. (Unlike the paper's unrestricted claim
$g'(m) < g'(\infty) = 0$, $g(m)$ grows like $\sqrt{m}$ as $m \to \infty$, so monotonicity holds
specifically up to any point in $(0, s_+^2]$ where $g'(m_{\max}) \le 0$.) -/
theorem strictAntiOn_multiOmaDeviceEnergy_of_deriv_nonpos {h D A mMax : ℝ}
    (hh : 0 < h) (hD : 0 < D) (hA : 0 < A) (hmMax_pos : 0 < mMax)
    (hmMax_le : mMax ≤ (multiOmaConvexThreshold A D) ^ 2)
    (hderiv_end :
      deriv (fun m ↦ (m / h) * ((2 : ℝ) ^ (D / m + A / Real.sqrt m) - 1)) mMax ≤ 0) :
    StrictAntiOn (fun m ↦ (m / h) * ((2 : ℝ) ^ (D / m + A / Real.sqrt m) - 1))
      (Ioc 0 mMax) := by
  let g : ℝ → ℝ := fun m ↦ (m / h) * ((2 : ℝ) ^ (D / m + A / Real.sqrt m) - 1)
  have hconv := strictConvexOn_multiOmaDeviceEnergy hh hD hA
  have hhasDeriv : ∀ x : ℝ, 0 < x → HasDerivAt g (deriv g x) x := by
    intro x hx
    have hd := hasDerivAt_multiOmaEnergyFormula h D A hx
    rwa [hd.deriv]
  have hcont_g : ContinuousOn g (Ioc 0 mMax) := fun x hx ↦
    (hhasDeriv x (mem_Ioc.mp hx).1).continuousAt.continuousWithinAt
  have hcont_deriv : ContinuousAt (deriv g) mMax := by
    let df : ℝ → ℝ := fun x ↦ (1 / h) * ((2 : ℝ) ^ (D / x + A / Real.sqrt x) *
      (1 - (D * Real.log 2) / x - (A * Real.log 2) / (2 * Real.sqrt x)) - 1)
    have hdf_cont : ContinuousAt df mMax := by
      dsimp [df]
      have h1 : ContinuousAt (fun x : ℝ ↦ D / x + A / Real.sqrt x) mMax :=
        (continuousAt_const.div continuousAt_id hmMax_pos.ne').add
          (continuousAt_const.div Real.continuous_sqrt.continuousAt
            (Real.sqrt_pos.mpr hmMax_pos).ne')
      have h2 : ContinuousAt (fun x : ℝ ↦ (2 : ℝ) ^ (D / x + A / Real.sqrt x)) mMax :=
        ContinuousAt.rpow continuousAt_const h1 (Or.inl two_ne_zero)
      have h3 : ContinuousAt
          (fun x : ℝ ↦ 1 - (D * Real.log 2) / x - (A * Real.log 2) / (2 * Real.sqrt x)) mMax :=
        (continuousAt_const.sub (continuousAt_const.div continuousAt_id hmMax_pos.ne')).sub
          (continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
            (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hmMax_pos).ne'))
      exact continuousAt_const.mul ((h2.mul h3).sub continuousAt_const)
    refine hdf_cont.congr ?_
    filter_upwards [eventually_gt_nhds hmMax_pos] with x hx
    exact (hasDerivAt_multiOmaEnergyFormula h D A hx).deriv.symm
  have hderiv_mono : StrictMonoOn (deriv g) (Ioo 0 ((multiOmaConvexThreshold A D) ^ 2)) :=
    hconv.strictMonoOn_deriv (fun x hx ↦ (hhasDeriv x (mem_Ioo.mp hx).1).differentiableAt)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 mMax) hcont_g
    (fun x hx ↦
      (hhasDeriv x (by rw [interior_Ioc] at hx; exact (mem_Ioo.mp hx).1)).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc, mem_Ioo] at hx
  let z : ℝ := (x + mMax) / 2
  have hxz : x < z := by dsimp only [z]; linarith
  have hzm : z < mMax := by dsimp only [z]; linarith
  have hx_mem : x ∈ Ioo 0 ((multiOmaConvexThreshold A D) ^ 2) :=
    ⟨hx.1, lt_of_lt_of_le hx.2 hmMax_le⟩
  have hz_mem : z ∈ Ioo 0 ((multiOmaConvexThreshold A D) ^ 2) :=
    ⟨by linarith, lt_of_lt_of_le hzm hmMax_le⟩
  have hlt_xz : deriv g x < deriv g z := hderiv_mono hx_mem hz_mem hxz
  have hle_zm : deriv g z ≤ deriv g mMax := by
    refine ge_of_tendsto (hcont_deriv.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio mMax))) ?_
    filter_upwards [Ioo_mem_nhdsLT hzm] with y hy
    have hy_mem : y ∈ Ioo 0 ((multiOmaConvexThreshold A D) ^ 2) :=
      ⟨by linarith [hy.1], lt_of_lt_of_le hy.2 hmMax_le⟩
    exact (hderiv_mono hz_mem hy_mem hy.1).le
  linarith

/-- Concrete sufficient condition for `strictAntiOn_multiOmaDeviceEnergy_of_deriv_nonpos`:
when $1 - \frac{D \ln 2}{m_{\max}} - \frac{A \ln 2}{2 \sqrt{m_{\max}}} \le 0$ and
$0 < m_{\max} \le s_+^2$, $g$ is strictly decreasing on $(0, m_{\max}]$. -/
theorem strictAntiOn_multiOmaDeviceEnergy_of_rate_bound {h D A mMax : ℝ}
    (hh : 0 < h) (hD : 0 < D) (hA : 0 < A) (hmMax_pos : 0 < mMax)
    (hmMax_le : mMax ≤ (multiOmaConvexThreshold A D) ^ 2)
    (hrate : 1 - (D / mMax) * Real.log 2 - (A * Real.log 2) / (2 * Real.sqrt mMax) ≤ 0) :
    StrictAntiOn (fun m ↦ (m / h) * ((2 : ℝ) ^ (D / m + A / Real.sqrt m) - 1))
      (Ioc 0 mMax) := by
  refine strictAntiOn_multiOmaDeviceEnergy_of_deriv_nonpos hh hD hA hmMax_pos hmMax_le ?_
  rw [(hasDerivAt_multiOmaEnergyFormula h D A hmMax_pos).deriv]
  have hpow : 0 < (2 : ℝ) ^ (D / mMax + A / Real.sqrt mMax) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hfac : 1 - (D * Real.log 2) / mMax - (A * Real.log 2) / (2 * Real.sqrt mMax) ≤ 0 := by
    linarith [show (D * Real.log 2) / mMax = (D / mMax) * Real.log 2 by ring]
  have hbr : (2 : ℝ) ^ (D / mMax + A / Real.sqrt mMax) *
      (1 - (D * Real.log 2) / mMax - (A * Real.log 2) / (2 * Real.sqrt mMax)) - 1 ≤ 0 := by
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hh).le hbr

/-! ### Coupled Blocklength Bounds, Lagrangian Dual, and Greedy Integer Rounding -/

/-- Least positive integer blocklength $m \ge 1$ satisfying $g(m) < E$, or `0` if none exists. -/
def multiOmaLeastBlocklength (g : ℝ → ℝ) (E : ℝ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ g m < E}

/-- Defining formula for `multiOmaLeastBlocklength`. -/
theorem multiOmaLeastBlocklength_def (g : ℝ → ℝ) (E : ℝ) :
    multiOmaLeastBlocklength g E = sInf {m : ℕ | 1 ≤ m ∧ g m < E} := by
  rw [multiOmaLeastBlocklength]

private theorem multiOmaLeastBlocklength_spec {g : ℝ → ℝ} {E : ℝ}
    (hex : ∃ m : ℕ, 1 ≤ m ∧ g m < E) :
    1 ≤ multiOmaLeastBlocklength g E ∧ g (multiOmaLeastBlocklength g E) < E ∧
      ∀ m : ℕ, 1 ≤ m → g m < E → multiOmaLeastBlocklength g E ≤ m := by
  rw [multiOmaLeastBlocklength_def]
  have hne : ({m : ℕ | 1 ≤ m ∧ g m < E}).Nonempty := hex
  obtain ⟨h1, h2⟩ := Nat.sInf_mem hne
  exact ⟨h1, h2, fun m hm1 hm2 ↦ Nat.sInf_le ⟨hm1, hm2⟩⟩

private theorem multiOmaLeastBlocklength_le_of_lt {g : ℝ → ℝ} {E : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hlt : g m < E) :
    multiOmaLeastBlocklength g E ≤ m :=
  (multiOmaLeastBlocklength_spec ⟨m, hm, hlt⟩).2.2 m hm hlt

private theorem multiOmaLeastBlocklength_anti {g : ℝ → ℝ} {E₁ E₂ : ℝ} (hle : E₁ ≤ E₂)
    (hex : ∃ m : ℕ, 1 ≤ m ∧ g m < E₁) :
    multiOmaLeastBlocklength g E₂ ≤ multiOmaLeastBlocklength g E₁ := by
  obtain ⟨h1, h2, _⟩ := multiOmaLeastBlocklength_spec hex
  exact multiOmaLeastBlocklength_le_of_lt h1 (lt_of_lt_of_le h2 hle)

/-- Coupled blocklength upper bound $m_k^{\mathrm{ub}} = M - \sum_{i \ne k} m_i^{\mathrm{lb}}$
from Section IV.C. -/
def multiOmaUpperBound {K : ℕ} (M : ℕ) (lb : Fin K → ℕ) (k : Fin K) : ℕ :=
  M - ∑ i ∈ Finset.univ.erase k, lb i

/-- Defining formula for `multiOmaUpperBound`. -/
theorem multiOmaUpperBound_def {K : ℕ} (M : ℕ) (lb : Fin K → ℕ) (k : Fin K) :
    multiOmaUpperBound M lb k = M - ∑ i ∈ Finset.univ.erase k, lb i := by
  rw [multiOmaUpperBound]

/-- One coupled lower-bound update step:
$m_k^{\mathrm{lb}(n+1)} = \min \{ m \ge 1 : g_k(m) < E_{\mathrm{tot}} - \sum_{i \ne k}
g_i(m_i^{\mathrm{ub}(n)}) \}$. -/
def multiOmaLowerBoundStep {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (M : ℕ)
    (lb : Fin K → ℕ) (k : Fin K) : ℕ :=
  multiOmaLeastBlocklength (g k)
    (E_tot - ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUpperBound M lb i : ℕ) : ℝ))

/-- Defining formula for `multiOmaLowerBoundStep`. -/
theorem multiOmaLowerBoundStep_def {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (M : ℕ)
    (lb : Fin K → ℕ) (k : Fin K) :
    multiOmaLowerBoundStep g E_tot M lb k =
      multiOmaLeastBlocklength (g k)
        (E_tot - ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUpperBound M lb i : ℕ) : ℝ)) := by
  rw [multiOmaLowerBoundStep]

/-- Iterative coupled blocklength lower-bound sequence $m_k^{\mathrm{lb}(n)}$ from Section IV.C. -/
def multiOmaLbSeq {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (M : ℕ) : ℕ → Fin K → ℕ
  | 0 => fun k ↦ multiOmaLeastBlocklength (g k) E_tot
  | n + 1 => multiOmaLowerBoundStep g E_tot M (multiOmaLbSeq g E_tot M n)

/-- Zero-step equation for `multiOmaLbSeq`. -/
theorem multiOmaLbSeq_zero {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (M : ℕ) :
    multiOmaLbSeq g E_tot M 0 = fun k ↦ multiOmaLeastBlocklength (g k) E_tot := by
  rw [multiOmaLbSeq]

/-- Recursive step equation for `multiOmaLbSeq`. -/
theorem multiOmaLbSeq_succ {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (M n : ℕ) :
    multiOmaLbSeq g E_tot M (n + 1) =
      multiOmaLowerBoundStep g E_tot M (multiOmaLbSeq g E_tot M n) := by
  rw [multiOmaLbSeq]

/-- Iterative coupled blocklength upper-bound sequence
$m_k^{\mathrm{ub}(n)} = M - \sum_{i \ne k} m_i^{\mathrm{lb}(n)}$. -/
def multiOmaUbSeq {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (M n : ℕ) : Fin K → ℕ :=
  multiOmaUpperBound M (multiOmaLbSeq g E_tot M n)

/-- Defining formula for `multiOmaUbSeq`. -/
theorem multiOmaUbSeq_def {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (M n : ℕ) :
    multiOmaUbSeq g E_tot M n = multiOmaUpperBound M (multiOmaLbSeq g E_tot M n) := by
  rw [multiOmaUbSeq]

/-- **Coupled blocklength bounds: soundness, monotonicity, and finite-step stabilization
(Section IV.C)**: if $2 \le K$, each device cost $g_k$ is
antitone on $[1, M]$ with $g_k(M) \ge 0$, and there exists a strictly energy-feasible integer
allocation $m \in \{1, \dots, M\}^K$ with $\sum_k m_k \le M$ and
$\sum_k g_k(m_k) < E_{\mathrm{tot}}$, then for every $n \in \mathbb{N}$ and $k \in \mathcal{K}$:
1. $m_k^{\mathrm{lb}(n)} \le m_k \le m_k^{\mathrm{ub}(n)} \le M$,
2. $m_k^{\mathrm{lb}(n)} \le m_k^{\mathrm{lb}(n+1)}$ and
   $m_k^{\mathrm{ub}(n+1)} \le m_k^{\mathrm{ub}(n)}$, and
3. there exists $n \le M$ at which both sequences stabilize:
   $m_k^{\mathrm{lb}(n)} = m_k^{\mathrm{lb}(n+1)}$ and
   $m_k^{\mathrm{ub}(n)} = m_k^{\mathrm{ub}(n+1)}$ for all $k \in \mathcal{K}$. -/
theorem multiOma_coupled_bounds_step {K : ℕ} (hK : 2 ≤ K) {g : Fin K → ℝ → ℝ}
    {E_tot : ℝ} {M : ℕ} {m : Fin K → ℕ}
    (hg_anti : ∀ k, AntitoneOn (g k) (Icc (1 : ℝ) (M : ℝ)))
    (hg_nonneg : ∀ k, 0 ≤ g k (M : ℝ))
    (hm1 : ∀ k, 1 ≤ m k) (hm_sum : (∑ k, m k) ≤ M)
    (henergy : (∑ k, g k (m k)) < E_tot) :
    (∀ n k, multiOmaLbSeq g E_tot M n k ≤ m k ∧ m k ≤ multiOmaUbSeq g E_tot M n k ∧
      multiOmaUbSeq g E_tot M n k ≤ M) ∧
    (∀ n k, multiOmaLbSeq g E_tot M n k ≤ multiOmaLbSeq g E_tot M (n + 1) k ∧
      multiOmaUbSeq g E_tot M (n + 1) k ≤ multiOmaUbSeq g E_tot M n k) ∧
    (∃ n ≤ M, ∀ k, multiOmaLbSeq g E_tot M n k = multiOmaLbSeq g E_tot M (n + 1) k ∧
      multiOmaUbSeq g E_tot M n k = multiOmaUbSeq g E_tot M (n + 1) k) := by
  have hm_le_M : ∀ k, m k ≤ M := fun k ↦
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)) hm_sum
  have h1_le_M : 1 ≤ M := le_trans (hm1 ⟨0, by omega⟩) (hm_le_M ⟨0, by omega⟩)
  have hm_mem : ∀ k, ((m k : ℕ) : ℝ) ∈ Icc (1 : ℝ) (M : ℝ) := fun k ↦
    ⟨by exact_mod_cast hm1 k, by exact_mod_cast hm_le_M k⟩
  have hg_m_nonneg : ∀ k, 0 ≤ g k (m k) := fun k ↦
    le_trans (hg_nonneg k) (hg_anti k (hm_mem k) ⟨by exact_mod_cast h1_le_M, le_rfl⟩
      (by exact_mod_cast hm_le_M k))
  have hub_of_lb : ∀ {lb : Fin K → ℕ}, (∀ j, lb j ≤ m j) →
      ∀ k, m k ≤ multiOmaUpperBound M lb k ∧ multiOmaUpperBound M lb k ≤ M := by
    intro lb hlb k
    rw [multiOmaUpperBound_def]
    have hsum_le : ∑ i ∈ Finset.univ.erase k, lb i ≤ ∑ i ∈ Finset.univ.erase k, m i :=
      Finset.sum_le_sum fun i _ ↦ hlb i
    have hsplit : m k + ∑ i ∈ Finset.univ.erase k, m i = ∑ i : Fin K, m i :=
      Finset.add_sum_erase Finset.univ m (Finset.mem_univ k)
    exact ⟨by omega, Nat.sub_le M _⟩
  have hsound : ∀ n k, multiOmaLbSeq g E_tot M n k ≤ m k ∧
      m k ≤ multiOmaUbSeq g E_tot M n k ∧ multiOmaUbSeq g E_tot M n k ≤ M := by
    intro n
    induction n with
    | zero =>
      have hlb0 : ∀ k, multiOmaLbSeq g E_tot M 0 k ≤ m k := by
        intro k
        rw [multiOmaLbSeq_zero]
        have hlt_k : g k (m k) < E_tot := by
          have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase k, g i (m i) :=
            Finset.sum_nonneg fun i _ ↦ hg_m_nonneg i
          have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ g i (m i)) (Finset.mem_univ k)
          linarith
        exact multiOmaLeastBlocklength_le_of_lt (hm1 k) hlt_k
      intro k
      obtain ⟨h1, h2⟩ := hub_of_lb hlb0 k
      rw [multiOmaUbSeq_def]
      exact ⟨hlb0 k, h1, h2⟩
    | succ n ih =>
      have hlb_succ : ∀ k, multiOmaLbSeq g E_tot M (n + 1) k ≤ m k := by
        intro k
        rw [multiOmaLbSeq_succ, multiOmaLowerBoundStep_def, ← multiOmaUbSeq_def]
        have hsum_ub :
            ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUbSeq g E_tot M n i : ℕ) : ℝ) ≤
              ∑ i ∈ Finset.univ.erase k, g i (m i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨_, hmi_ub, hub_M⟩ := ih i
          have hub_mem : ((multiOmaUbSeq g E_tot M n i : ℕ) : ℝ) ∈ Icc (1 : ℝ) (M : ℝ) :=
            ⟨by exact_mod_cast (le_trans (hm1 i) hmi_ub), by exact_mod_cast hub_M⟩
          exact hg_anti i (hm_mem i) hub_mem (by exact_mod_cast hmi_ub)
        have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ g i (m i)) (Finset.mem_univ k)
        have hlt_k : g k (m k) <
            E_tot - ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUbSeq g E_tot M n i : ℕ) : ℝ) := by
          linarith
        exact multiOmaLeastBlocklength_le_of_lt (hm1 k) hlt_k
      intro k
      obtain ⟨h1, h2⟩ := hub_of_lb hlb_succ k
      rw [multiOmaUbSeq_def]
      exact ⟨hlb_succ k, h1, h2⟩
  have hub_mem : ∀ n i, ((multiOmaUbSeq g E_tot M n i : ℕ) : ℝ) ∈ Icc (1 : ℝ) (M : ℝ) := by
    intro n i
    obtain ⟨_, hmi_ub, hub_M⟩ := hsound n i
    exact ⟨by exact_mod_cast (le_trans (hm1 i) hmi_ub), by exact_mod_cast hub_M⟩
  have hsum_ub : ∀ n k,
      ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUbSeq g E_tot M n i : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.univ.erase k, g i (m i) := by
    intro n k
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact hg_anti i (hm_mem i) (hub_mem n i) (by exact_mod_cast (hsound n i).2.1)
  have hex_step : ∀ n k, ∃ x : ℕ, 1 ≤ x ∧ g k x <
      E_tot - ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUbSeq g E_tot M n i : ℕ) : ℝ) := by
    intro n k
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ g i (m i)) (Finset.mem_univ k)
    exact ⟨m k, hm1 k, by linarith [hsum_ub n k]⟩
  have hmono : ∀ n k, multiOmaLbSeq g E_tot M n k ≤ multiOmaLbSeq g E_tot M (n + 1) k ∧
      multiOmaUbSeq g E_tot M (n + 1) k ≤ multiOmaUbSeq g E_tot M n k := by
    intro n
    induction n with
    | zero =>
      have hlb_01 : ∀ k, multiOmaLbSeq g E_tot M 0 k ≤ multiOmaLbSeq g E_tot M 1 k := by
        intro k
        rw [multiOmaLbSeq_zero, multiOmaLbSeq_succ, multiOmaLowerBoundStep_def,
          ← multiOmaUbSeq_def]
        have hsum_nonneg :
            0 ≤ ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUbSeq g E_tot M 0 i : ℕ) : ℝ) := by
          refine Finset.sum_nonneg fun i _ ↦ ?_
          have hM_mem : (M : ℝ) ∈ Icc (1 : ℝ) (M : ℝ) := ⟨by exact_mod_cast h1_le_M, le_rfl⟩
          exact le_trans (hg_nonneg i)
            (hg_anti i (hub_mem 0 i) hM_mem (by exact_mod_cast (hsound 0 i).2.2))
        exact multiOmaLeastBlocklength_anti (by linarith) (hex_step 0 k)
      intro k
      refine ⟨hlb_01 k, ?_⟩
      rw [multiOmaUbSeq_def, multiOmaUbSeq_def, multiOmaUpperBound_def, multiOmaUpperBound_def]
      exact Nat.sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ hlb_01 i) M
    | succ n ih =>
      have hlb_step :
          ∀ k, multiOmaLbSeq g E_tot M (n + 1) k ≤ multiOmaLbSeq g E_tot M (n + 2) k := by
        intro k
        rw [multiOmaLbSeq_succ, multiOmaLbSeq_succ, multiOmaLowerBoundStep_def,
          multiOmaLowerBoundStep_def, ← multiOmaUbSeq_def, ← multiOmaUbSeq_def]
        have hsum_le :
            ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUbSeq g E_tot M n i : ℕ) : ℝ) ≤
              ∑ i ∈ Finset.univ.erase k, g i ((multiOmaUbSeq g E_tot M (n + 1) i : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            hg_anti i (hub_mem (n + 1) i) (hub_mem n i) (by exact_mod_cast (ih i).2)
        exact multiOmaLeastBlocklength_anti (by linarith) (hex_step (n + 1) k)
      intro k
      refine ⟨hlb_step k, ?_⟩
      rw [multiOmaUbSeq_def, multiOmaUbSeq_def, multiOmaUpperBound_def, multiOmaUpperBound_def]
      exact Nat.sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ hlb_step i) M
  refine ⟨hsound, hmono, ?_⟩
  let a : ℕ → ℕ := fun n ↦ ∑ k : Fin K, multiOmaLbSeq g E_tot M n k
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦
    Finset.sum_le_sum fun k _ ↦ (hmono n k).1
  have ha_bdd : ∀ n, a n ≤ M := fun n ↦
    le_trans (Finset.sum_le_sum fun k _ ↦ (hsound n k).1) hm_sum
  obtain ⟨n, hn_le, hn_eq⟩ := exists_eq_succ_of_monotone_le ha_mono ha_bdd
  refine ⟨n, le_trans hn_le (Nat.sub_le M _), ?_⟩
  have hlb_eq : ∀ k, multiOmaLbSeq g E_tot M n k = multiOmaLbSeq g E_tot M (n + 1) k := by
    intro k
    by_contra hne
    have hlt_k : multiOmaLbSeq g E_tot M n k < multiOmaLbSeq g E_tot M (n + 1) k :=
      lt_of_le_of_ne (hmono n k).1 hne
    have hsum_lt : a n < a (n + 1) :=
      Finset.sum_lt_sum (fun i _ ↦ (hmono n i).1) ⟨k, Finset.mem_univ k, hlt_k⟩
    omega
  intro k
  refine ⟨hlb_eq k, ?_⟩
  rw [multiOmaUbSeq_def, multiOmaUbSeq_def, multiOmaUpperBound_def, multiOmaUpperBound_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hlb_eq i

/-- Partial Lagrangian function
$\mathcal{L}(\mathbf{m}, \lambda) = \sum_{k \in \mathcal{K} \setminus \{K\}} g_k(m_k) +
\lambda (\sum_{k \in \mathcal{K} \setminus \{K\}} m_k - (M - m_K))$ from `\label{wdwf}` (with the
corrected sign `-(M - mK)` corresponding to constraint `\label{edsawxs}`). -/
def multiOmaLagrangian {K : ℕ} (g : Fin K → ℝ → ℝ) (M mK : ℝ) (m : Fin K → ℝ) (lam : ℝ) : ℝ :=
  (∑ k ∈ nonLastDevices K, g k (m k)) + lam * ((∑ k ∈ nonLastDevices K, m k) - (M - mK))

/-- Defining formula for `multiOmaLagrangian`. -/
theorem multiOmaLagrangian_def {K : ℕ} (g : Fin K → ℝ → ℝ) (M mK : ℝ) (m : Fin K → ℝ) (lam : ℝ) :
    multiOmaLagrangian g M mK m lam =
      (∑ k ∈ nonLastDevices K, g k (m k)) +
        lam * ((∑ k ∈ nonLastDevices K, m k) - (M - mK)) := by
  rw [multiOmaLagrangian]

/-- Dual blocklength sum $F(\lambda) = \sum_{k \in \mathcal{K} \setminus \{K\}} m_k^\star(\lambda)$
from `\label{efrshy}`. -/
def multiOmaDualSum {K : ℕ} (mStar : ℝ → Fin K → ℝ) (lam : ℝ) : ℝ :=
  ∑ k ∈ nonLastDevices K, mStar lam k

/-- Defining formula for `multiOmaDualSum`. -/
theorem multiOmaDualSum_def {K : ℕ} (mStar : ℝ → Fin K → ℝ) (lam : ℝ) :
    multiOmaDualSum mStar lam = ∑ k ∈ nonLastDevices K, mStar lam k := by
  rw [multiOmaDualSum]

/-- Partial Lagrangian identity in coordinate $k \in \mathcal{K} \setminus \{K\}$: holding other
coordinates fixed, `multiOmaLagrangian g M mK (Function.update m k t) lam` differs from
$g_k(t) + \lambda t$ by an additive constant independent of $t$. -/
private theorem multiOmaLagrangian_update_eq {K : ℕ} (g : Fin K → ℝ → ℝ) (M mK : ℝ)
    (m : Fin K → ℝ) {k : Fin K} (hk : k ∈ nonLastDevices K) (t lam : ℝ) :
    multiOmaLagrangian g M mK (Function.update m k t) lam =
      (g k t + lam * t) +
        ((∑ j ∈ (nonLastDevices K).erase k, g j (m j)) +
          lam * ((∑ j ∈ (nonLastDevices K).erase k, m j) - (M - mK))) := by
  rw [multiOmaLagrangian_def,
    ← Finset.add_sum_erase (nonLastDevices K) (fun j ↦ g j (Function.update m k t j)) hk,
    ← Finset.add_sum_erase (nonLastDevices K) (fun j ↦ Function.update m k t j) hk,
    Function.update_self]
  have hrest_g :
      ∑ j ∈ (nonLastDevices K).erase k, g j (Function.update m k t j) =
        ∑ j ∈ (nonLastDevices K).erase k, g j (m j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hrest_m :
      ∑ j ∈ (nonLastDevices K).erase k, Function.update m k t j =
        ∑ j ∈ (nonLastDevices K).erase k, m j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 t m
  rw [hrest_g, hrest_m]
  ring

/-- Partial derivative of `multiOmaLagrangian` with respect to coordinate
$k \in \mathcal{K} \setminus \{K\}$:
$\frac{\partial \mathcal{L}(\mathbf{m}, \lambda)}{\partial m_k} = g_k'(m_k) + \lambda$. -/
theorem hasDerivAt_multiOmaLagrangian_update {K : ℕ} (g : Fin K → ℝ → ℝ) (M mK : ℝ)
    (m : Fin K → ℝ) (lam : ℝ) {k : Fin K} (hk : k ∈ nonLastDevices K) {df x : ℝ}
    (hd : HasDerivAt (g k) df x) :
    HasDerivAt (fun t : ℝ ↦ multiOmaLagrangian g M mK (Function.update m k t) lam)
      (df + lam) x := by
  have hfun : (fun t : ℝ ↦ multiOmaLagrangian g M mK (Function.update m k t) lam) =
      fun t : ℝ ↦ (g k t + lam * t) +
        ((∑ j ∈ (nonLastDevices K).erase k, g j (m j)) +
          lam * ((∑ j ∈ (nonLastDevices K).erase k, m j) - (M - mK))) :=
    funext fun t ↦ multiOmaLagrangian_update_eq g M mK m hk t lam
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
    simpa [mul_one] using (hasDerivAt_id' x).const_mul lam
  exact (hd.add hlin).add_const _

/-- Coordinatewise minimization equivalence between `multiOmaLagrangian` and
$g_k(x) + \lambda x$. -/
theorem multiOmaLagrangian_update_le_iff {K : ℕ} (g : Fin K → ℝ → ℝ) (M mK : ℝ)
    (m : Fin K → ℝ) (lam : ℝ) {k : Fin K} (hk : k ∈ nonLastDevices K) (x y : ℝ) :
    multiOmaLagrangian g M mK (Function.update m k x) lam ≤
        multiOmaLagrangian g M mK (Function.update m k y) lam ↔
      g k x + lam * x ≤ g k y + lam * y := by
  rw [multiOmaLagrangian_update_eq g M mK m hk x lam,
    multiOmaLagrangian_update_eq g M mK m hk y lam]
  exact add_le_add_iff_right _

/-- Exact first derivative of `multiOmaDeviceEnergy h D εMax` at $m > 0$. -/
theorem hasDerivAt_multiOmaDeviceEnergy (h D εMax : ℝ) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (multiOmaDeviceEnergy h D εMax)
      ((1 / h) * ((2 : ℝ) ^ (D / m + multiOmaCoeff εMax / Real.sqrt m) *
        (1 - (D * Real.log 2) / m -
          (multiOmaCoeff εMax * Real.log 2) / (2 * Real.sqrt m)) - 1)) m := by
  refine (hasDerivAt_multiOmaEnergyFormula h D (multiOmaCoeff εMax) hm).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hm] with x hx
  exact multiOmaDeviceEnergy_eq_formula hx

/-- Continuity of `deriv (multiOmaDeviceEnergy h D εMax)` at any $m > 0$. -/
private theorem continuousAt_deriv_multiOmaDeviceEnergy (h D εMax : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousAt (deriv (multiOmaDeviceEnergy h D εMax)) m := by
  set A : ℝ := multiOmaCoeff εMax
  let df : ℝ → ℝ := fun x ↦ (1 / h) * ((2 : ℝ) ^ (D / x + A / Real.sqrt x) *
    (1 - (D * Real.log 2) / x - (A * Real.log 2) / (2 * Real.sqrt x)) - 1)
  have hdf_cont : ContinuousAt df m := by
    dsimp [df]
    have h1 : ContinuousAt (fun x : ℝ ↦ D / x + A / Real.sqrt x) m :=
      (continuousAt_const.div continuousAt_id hm.ne').add
        (continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr hm).ne')
    have h2 : ContinuousAt (fun x : ℝ ↦ (2 : ℝ) ^ (D / x + A / Real.sqrt x)) m :=
      ContinuousAt.rpow continuousAt_const h1 (Or.inl two_ne_zero)
    have h3 : ContinuousAt
        (fun x : ℝ ↦ 1 - (D * Real.log 2) / x - (A * Real.log 2) / (2 * Real.sqrt x)) m :=
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id hm.ne')).sub
        (continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hm).ne'))
    exact continuousAt_const.mul ((h2.mul h3).sub continuousAt_const)
  refine hdf_cont.congr ?_
  filter_upwards [eventually_gt_nhds hm] with x hx
  exact (hasDerivAt_multiOmaDeviceEnergy h D εMax hx).deriv.symm

/-- **Antitonicity of the Lagrangian dual sum**: if on a multiplier set
$S \subseteq \mathbb{R}$ and coordinate domains $\mathrm{dom}_k \subseteq \mathbb{R}$, each
$m_k^\star(\lambda) \in \mathrm{dom}_k$ minimizes $x \mapsto g_k(x) + \lambda x$ over
$\mathrm{dom}_k$, then $F(\lambda) = \sum_{k \in \mathcal{K} \setminus \{K\}} m_k^\star(\lambda)$
is antitone on $S$. -/
theorem multiOma_dual_antitone {K : ℕ} {g : Fin K → ℝ → ℝ}
    {dom : Fin K → Set ℝ} {S : Set ℝ} {mStar : ℝ → Fin K → ℝ}
    (hfeas : ∀ lam ∈ S, ∀ k ∈ nonLastDevices K, mStar lam k ∈ dom k)
    (hopt : ∀ lam ∈ S, ∀ k ∈ nonLastDevices K, ∀ x ∈ dom k,
      g k (mStar lam k) + lam * mStar lam k ≤ g k x + lam * x) :
    AntitoneOn (multiOmaDualSum mStar) S := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlam
  rw [multiOmaDualSum_def, multiOmaDualSum_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  by_cases heq : lam₁ = lam₂
  · rw [heq]
  · have hlt : lam₁ < lam₂ := lt_of_le_of_ne hlam heq
    have h1 := hopt lam₁ hlam₁ k hk (mStar lam₂ k) (hfeas lam₂ hlam₂ k hk)
    have h2 := hopt lam₂ hlam₂ k hk (mStar lam₁ k) (hfeas lam₁ hlam₁ k hk)
    have hprod : 0 ≤ (lam₂ - lam₁) * (mStar lam₁ k - mStar lam₂ k) := by nlinarith
    have hdiff : 0 ≤ mStar lam₁ k - mStar lam₂ k :=
      nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlt)
    linarith

/-- **KKT boundary and stationarity characterization for `multiOmaDeviceEnergy`**: on
$[m_{\mathrm{lb}}, m_{\mathrm{ub}}] \subset (0, s_+^2)$, any minimizer
$x^\star$ of $x \mapsto g(x) + \lambda x$ satisfies:
1. if $g'(m_{\mathrm{lb}}) + \lambda \ge 0$, then $x^\star = m_{\mathrm{lb}}$;
2. if $g'(m_{\mathrm{lb}}) + \lambda < 0 \le g'(m_{\mathrm{ub}}) + \lambda$, then
   $x^\star \in (m_{\mathrm{lb}}, m_{\mathrm{ub}}]$ and $g'(x^\star) + \lambda = 0$;
3. if $g'(m_{\mathrm{ub}}) + \lambda \le 0$, then $x^\star = m_{\mathrm{ub}}$. -/
theorem multiOmaDeviceEnergy_kkt_char {h D εMax mLb mUb lam xStar : ℝ}
    (hh : 0 < h) (hD : 0 < D) (hε : εMax ∈ Ioo 0 (1 / 2))
    (hmLb_pos : 0 < mLb) (hm_le : mLb ≤ mUb)
    (hmUb_lt : mUb < (multiOmaConvexThreshold (multiOmaCoeff εMax) D) ^ 2)
    (hx_mem : xStar ∈ Icc mLb mUb)
    (hx_min : ∀ x ∈ Icc mLb mUb,
      multiOmaDeviceEnergy h D εMax xStar + lam * xStar ≤
        multiOmaDeviceEnergy h D εMax x + lam * x) :
    (0 ≤ deriv (multiOmaDeviceEnergy h D εMax) mLb + lam → xStar = mLb) ∧
      (deriv (multiOmaDeviceEnergy h D εMax) mLb + lam < 0 →
        0 ≤ deriv (multiOmaDeviceEnergy h D εMax) mUb + lam →
        mLb < xStar ∧ deriv (multiOmaDeviceEnergy h D εMax) xStar + lam = 0) ∧
      (deriv (multiOmaDeviceEnergy h D εMax) mUb + lam ≤ 0 → xStar = mUb) := by
  let g := multiOmaDeviceEnergy h D εMax
  let f : ℝ → ℝ := fun x ↦ g x + lam * x
  set B : ℝ := (multiOmaConvexThreshold (multiOmaCoeff εMax) D) ^ 2
  have hg_conv : StrictConvexOn ℝ (Ioo 0 B) g :=
    strictConvexOn_multiOmaDeviceEnergy_of_eps hh hD hε
  have hf_conv : StrictConvexOn ℝ (Ioo 0 B) f := by
    refine ⟨hg_conv.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hlt := hg_conv.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    dsimp [f]
    have hlin : lam * (a * x + b * y) = a * (lam * x) + b * (lam * y) := by ring
    linarith
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (deriv g x + lam) x := by
    intro x hx
    have hd := hasDerivAt_multiOmaDeviceEnergy h D εMax hx
    rw [← hd.deriv] at hd
    exact hd.add (by simpa [mul_one] using (hasDerivAt_id' x).const_mul lam)
  have hf_cont : ContinuousOn f (Icc mLb mUb) := fun x hx ↦
    (hf_deriv x (lt_of_lt_of_le hmLb_pos hx.1)).continuousAt.continuousWithinAt
  have hf_deriv_mono : StrictMonoOn (deriv f) (Ioo 0 B) :=
    hf_conv.strictMonoOn_deriv fun x hx ↦
      (hf_deriv x (mem_Ioo.mp hx).1).differentiableAt
  have hf_deriv_eq : ∀ x : ℝ, 0 < x → deriv f x = deriv g x + lam := fun x hx ↦
    (hf_deriv x hx).deriv
  have hsub : Icc mLb mUb ⊆ Ioo 0 B := fun x hx ↦
    ⟨lt_of_lt_of_le hmLb_pos hx.1, lt_of_le_of_lt hx.2 hmUb_lt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hleft
    by_contra hne
    have hlt_x : mLb < xStar := lt_of_le_of_ne hx_mem.1 (Ne.symm hne)
    have hmono : StrictMonoOn f (Icc mLb mUb) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc mLb mUb) hf_cont fun y hy ↦ ?_
      rw [interior_Icc, mem_Ioo] at hy
      have hy_pos : 0 < y := lt_trans hmLb_pos hy.1
      rw [hf_deriv_eq y hy_pos]
      have hdm := hf_deriv_mono (hsub ⟨le_rfl, hm_le⟩) (hsub ⟨hy.1.le, hy.2.le⟩) hy.1
      rw [hf_deriv_eq mLb hmLb_pos, hf_deriv_eq y hy_pos] at hdm
      linarith
    have hfl := hmono ⟨le_rfl, hm_le⟩ hx_mem hlt_x
    have hmin := hx_min mLb ⟨le_rfl, hm_le⟩
    dsimp [f] at hfl
    linarith
  · intro hleft hright
    have hm_lt : mLb < mUb := by
      by_contra hle
      have heq : mLb = mUb := le_antisymm hm_le (not_lt.mp hle)
      rw [heq] at hleft
      linarith
    have hdf_cont : ContinuousOn (fun x ↦ deriv g x + lam) (Icc mLb mUb) := fun x hx ↦
      ((continuousAt_deriv_multiOmaDeviceEnergy h D εMax
        (lt_of_lt_of_le hmLb_pos hx.1)).add continuousAt_const).continuousWithinAt
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
      intermediate_value_Icc hm_lt.le hdf_cont ⟨hleft.le, hright⟩
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hmLb_pos hx₀_mem.1
    have hx₀_lt : mLb < x₀ := by
      refine lt_of_le_of_ne hx₀_mem.1 fun heq ↦ ?_
      rw [← heq] at hx₀_eq
      linarith
    have hanti : StrictAntiOn f (Icc mLb x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc mLb x₀)
        (hf_cont.mono (Icc_subset_Icc_right hx₀_mem.2)) fun y hy ↦ ?_
      rw [interior_Icc, mem_Ioo] at hy
      have hy_pos : 0 < y := lt_trans hmLb_pos hy.1
      rw [hf_deriv_eq y hy_pos]
      have hdm := hf_deriv_mono
        (hsub ⟨hy.1.le, hy.2.le.trans hx₀_mem.2⟩) (hsub hx₀_mem) hy.2
      rw [hf_deriv_eq y hy_pos, hf_deriv_eq x₀ hx₀_pos] at hdm
      linarith
    have hmono : StrictMonoOn f (Icc x₀ mUb) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x₀ mUb)
        (hf_cont.mono (Icc_subset_Icc_left hx₀_mem.1)) fun y hy ↦ ?_
      rw [interior_Icc, mem_Ioo] at hy
      have hy_pos : 0 < y := lt_trans hx₀_pos hy.1
      rw [hf_deriv_eq y hy_pos]
      have hdm := hf_deriv_mono
        (hsub hx₀_mem) (hsub ⟨hx₀_mem.1.trans hy.1.le, hy.2.le⟩) hy.1
      rw [hf_deriv_eq x₀ hx₀_pos, hf_deriv_eq y hy_pos] at hdm
      linarith
    have hxStar_eq : xStar = x₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hfl := hanti ⟨hx_mem.1, hlt.le⟩ ⟨hx₀_lt.le, le_rfl⟩ hlt
        have hmin := hx_min x₀ hx₀_mem
        dsimp [f] at hfl
        linarith
      · have hfl := hmono ⟨le_rfl, hx₀_mem.2⟩ ⟨hgt.le, hx_mem.2⟩ hgt
        have hmin := hx_min x₀ hx₀_mem
        dsimp [f] at hfl
        linarith
    rw [hxStar_eq]
    exact ⟨hx₀_lt, hx₀_eq⟩
  · intro hright
    by_contra hne
    have hlt_x : xStar < mUb := lt_of_le_of_ne hx_mem.2 hne
    have hanti : StrictAntiOn f (Icc mLb mUb) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc mLb mUb) hf_cont fun y hy ↦ ?_
      rw [interior_Icc, mem_Ioo] at hy
      have hy_pos : 0 < y := lt_trans hmLb_pos hy.1
      rw [hf_deriv_eq y hy_pos]
      have hdm := hf_deriv_mono (hsub ⟨hy.1.le, hy.2.le⟩) (hsub ⟨hm_le, le_rfl⟩) hy.2
      rw [hf_deriv_eq y hy_pos, hf_deriv_eq mUb (lt_of_lt_of_le hmLb_pos hm_le)] at hdm
      linarith
    have hfl := hanti hx_mem ⟨hm_le, le_rfl⟩ hlt_x
    have hmin := hx_min mUb ⟨hm_le, le_rfl⟩
    dsimp [f] at hfl
    linarith

/-- **Joint instantiation of the Lagrangian dual and KKT conditions
(`\label{wdwf}`--`\label{efrshy}`) on `multiOmaDeviceEnergy`**: for every $K \ge 2$, channel
gains $h_k > 0$, payload $D > 0$, reliability targets $\varepsilon_k^{\max} \in (0, 1/2)$, and
positive blocklength brackets $0 < m_k^{\mathrm{lb}} \le m_k^{\mathrm{ub}}$, there exists a
dual-optimal choice `mStar : ℝ → Fin K → ℝ` minimizing $g_k(x) + \lambda x$ (equivalently
minimizing `multiOmaLagrangian`) over $[m_k^{\mathrm{lb}}, m_k^{\mathrm{ub}}]$ such that
`multiOmaDualSum mStar` is antitone on $\mathbb{R}$, and on
$[m_k^{\mathrm{lb}}, m_k^{\mathrm{ub}}] \subset (0, s_{k,+}^2)$ it obeys the KKT conditions. -/
theorem exists_multiOmaDeviceEnergy_dual_minimizer {K : ℕ} (h : Fin K → ℝ) (D : ℝ)
    (εMax mLb mUb : Fin K → ℝ) (M mK : ℝ)
    (hm_pos : ∀ k ∈ nonLastDevices K, 0 < mLb k ∧ mLb k ≤ mUb k) :
    ∃ mStar : ℝ → Fin K → ℝ,
      (∀ lam : ℝ, ∀ k ∈ nonLastDevices K, mStar lam k ∈ Icc (mLb k) (mUb k)) ∧
      (∀ lam : ℝ, ∀ k ∈ nonLastDevices K, ∀ x ∈ Icc (mLb k) (mUb k),
        multiOmaDeviceEnergy (h k) D (εMax k) (mStar lam k) + lam * mStar lam k ≤
          multiOmaDeviceEnergy (h k) D (εMax k) x + lam * x) ∧
      (∀ lam : ℝ, ∀ m : Fin K → ℝ, ∀ k ∈ nonLastDevices K, ∀ x ∈ Icc (mLb k) (mUb k),
        multiOmaLagrangian (fun i ↦ multiOmaDeviceEnergy (h i) D (εMax i)) M mK
            (Function.update m k (mStar lam k)) lam ≤
          multiOmaLagrangian (fun i ↦ multiOmaDeviceEnergy (h i) D (εMax i)) M mK
            (Function.update m k x) lam) ∧
      Antitone (multiOmaDualSum mStar) ∧
      (∀ lam : ℝ, ∀ k ∈ nonLastDevices K,
        0 < h k → 0 < D → εMax k ∈ Ioo 0 (1 / 2) →
        mUb k < (multiOmaConvexThreshold (multiOmaCoeff (εMax k)) D) ^ 2 →
        (0 ≤ deriv (multiOmaDeviceEnergy (h k) D (εMax k)) (mLb k) + lam →
          mStar lam k = mLb k) ∧
        (deriv (multiOmaDeviceEnergy (h k) D (εMax k)) (mLb k) + lam < 0 →
          0 ≤ deriv (multiOmaDeviceEnergy (h k) D (εMax k)) (mUb k) + lam →
          mLb k < mStar lam k ∧
            deriv (multiOmaDeviceEnergy (h k) D (εMax k)) (mStar lam k) + lam = 0) ∧
        (deriv (multiOmaDeviceEnergy (h k) D (εMax k)) (mUb k) + lam ≤ 0 →
          mStar lam k = mUb k)) := by
  have hmin_ex : ∀ lam : ℝ, ∀ k : Fin K,
      ∃ xStar : ℝ, k ∈ nonLastDevices K → xStar ∈ Icc (mLb k) (mUb k) ∧
        ∀ x ∈ Icc (mLb k) (mUb k),
          multiOmaDeviceEnergy (h k) D (εMax k) xStar + lam * xStar ≤
            multiOmaDeviceEnergy (h k) D (εMax k) x + lam * x := by
    intro lam k
    by_cases hk : k ∈ nonLastDevices K
    · obtain ⟨hmLb_pos, hm_le⟩ := hm_pos k hk
      let f : ℝ → ℝ := fun x ↦ multiOmaDeviceEnergy (h k) D (εMax k) x + lam * x
      have hf_cont : ContinuousOn f (Icc (mLb k) (mUb k)) := fun x hx ↦
        ((hasDerivAt_multiOmaDeviceEnergy (h k) D (εMax k)
          (lt_of_lt_of_le hmLb_pos hx.1)).continuousAt.add
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt
      have hne : (Icc (mLb k) (mUb k)).Nonempty := ⟨mLb k, le_rfl, hm_le⟩
      obtain ⟨xStar, hx_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn hne hf_cont
      exact ⟨xStar, fun _ ↦ ⟨hx_mem, fun x hx ↦ hx_min hx⟩⟩
    · exact ⟨0, fun hk' ↦ (hk hk').elim⟩
  let mStar : ℝ → Fin K → ℝ := fun lam k ↦ Classical.choose (hmin_ex lam k)
  have hmStar_spec : ∀ lam : ℝ, ∀ k ∈ nonLastDevices K, mStar lam k ∈ Icc (mLb k) (mUb k) ∧
      ∀ x ∈ Icc (mLb k) (mUb k),
        multiOmaDeviceEnergy (h k) D (εMax k) (mStar lam k) + lam * mStar lam k ≤
          multiOmaDeviceEnergy (h k) D (εMax k) x + lam * x :=
    fun lam k hk ↦ Classical.choose_spec (hmin_ex lam k) hk
  have hfeas : ∀ lam ∈ (univ : Set ℝ), ∀ k ∈ nonLastDevices K,
      mStar lam k ∈ Icc (mLb k) (mUb k) :=
    fun lam _ k hk ↦ (hmStar_spec lam k hk).1
  have hopt : ∀ lam ∈ (univ : Set ℝ), ∀ k ∈ nonLastDevices K, ∀ x ∈ Icc (mLb k) (mUb k),
      multiOmaDeviceEnergy (h k) D (εMax k) (mStar lam k) + lam * mStar lam k ≤
        multiOmaDeviceEnergy (h k) D (εMax k) x + lam * x :=
    fun lam _ k hk x hx ↦ (hmStar_spec lam k hk).2 x hx
  have hanti : Antitone (multiOmaDualSum mStar) := by
    intro lam₁ lam₂ hlam
    exact multiOma_dual_antitone hfeas hopt (mem_univ lam₁) (mem_univ lam₂) hlam
  refine ⟨mStar, fun lam k hk ↦ hfeas lam (mem_univ lam) k hk,
    fun lam k hk x hx ↦ hopt lam (mem_univ lam) k hk x hx, ?_, hanti, ?_⟩
  · intro lam m k hk x hx
    rw [multiOmaLagrangian_update_le_iff (fun i ↦ multiOmaDeviceEnergy (h i) D (εMax i))
      M mK m lam hk]
    exact hopt lam (mem_univ lam) k hk x hx
  · intro lam k hk hh hD hε hmUb_lt
    obtain ⟨hmLb_pos, hm_le⟩ := hm_pos k hk
    exact multiOmaDeviceEnergy_kkt_char hh hD hε hmLb_pos hm_le hmUb_lt
      (hfeas lam (mem_univ lam) k hk) (fun x hx ↦ hopt lam (mem_univ lam) k hk x hx)

private def greedyIdx {K : ℕ} (hK : 2 ≤ K) (g : Fin K → ℝ → ℝ) (m : Fin K → ℕ) : Fin K :=
  Classical.choose
    (Finset.exists_max_image (nonLastDevices K)
      (fun k : Fin K ↦ g k (m k) - g k ((m k + 1 : ℕ) : ℝ))
      (nonLastDevices_nonempty hK))

private theorem greedyIdx_spec {K : ℕ} (hK : 2 ≤ K) (g : Fin K → ℝ → ℝ) (m : Fin K → ℕ) :
    greedyIdx hK g m ∈ nonLastDevices K ∧
      ∀ k ∈ nonLastDevices K,
        g k (m k) - g k ((m k + 1 : ℕ) : ℝ) ≤
          g (greedyIdx hK g m) (m (greedyIdx hK g m)) -
            g (greedyIdx hK g m) ((m (greedyIdx hK g m) + 1 : ℕ) : ℝ) :=
  Classical.choose_spec
    (Finset.exists_max_image (nonLastDevices K)
      (fun k : Fin K ↦ g k (m k) - g k ((m k + 1 : ℕ) : ℝ))
      (nonLastDevices_nonempty hK))

/-- Greedy integer-rounding increment step: given current blocklengths
$m : \mathrm{Fin}\,K \to \mathbb{N}$ ($2 \le K$), select a device
$k^* \in \mathcal{K} \setminus \{K\}$ maximizing the single-blocklength cost decrement
$g_k(m_k) - g_k(m_k + 1)$ and increment $m_{k^*}$ by $1$. -/
def multiOmaGreedyStep {K : ℕ} (hK : 2 ≤ K) (g : Fin K → ℝ → ℝ) (m : Fin K → ℕ) :
    Fin K → ℕ :=
  Function.update m (greedyIdx hK g m) (m (greedyIdx hK g m) + 1)

/-- Iterated greedy integer-rounding sequence starting from initial integer
blocklengths $m_0$. -/
def multiOmaGreedyRound {K : ℕ} (hK : 2 ≤ K) (g : Fin K → ℝ → ℝ) (m₀ : Fin K → ℕ) :
    ℕ → Fin K → ℕ
  | 0 => m₀
  | n + 1 => multiOmaGreedyStep hK g (multiOmaGreedyRound hK g m₀ n)

/-- Recalculated transmit power $p_K = (E_{\mathrm{tot}} - \sum_{k \in \mathcal{K} \setminus \{K\}}
g_k(m_k^\star)) / m_K$ for the $K$-th device after greedy rounding. -/
def multiOmaRecalcLastPower {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (mK : ℕ)
    (mStar : Fin K → ℕ) : ℝ :=
  (E_tot - ∑ k ∈ nonLastDevices K, g k (mStar k)) / (mK : ℝ)

/-- Defining formula for `multiOmaRecalcLastPower`. -/
theorem multiOmaRecalcLastPower_def {K : ℕ} (g : Fin K → ℝ → ℝ) (E_tot : ℝ) (mK : ℕ)
    (mStar : Fin K → ℕ) :
    multiOmaRecalcLastPower g E_tot mK mStar =
      (E_tot - ∑ k ∈ nonLastDevices K, g k (mStar k)) / (mK : ℝ) := by
  rw [multiOmaRecalcLastPower]

private theorem multiOmaGreedyStep_spec {K : ℕ} (hK : 2 ≤ K) (g : Fin K → ℝ → ℝ)
    (m : Fin K → ℕ) :
    (∀ k, m k ≤ multiOmaGreedyStep hK g m k) ∧
      (∑ k ∈ nonLastDevices K, multiOmaGreedyStep hK g m k) =
        (∑ k ∈ nonLastDevices K, m k) + 1 ∧
      ∃ kStar ∈ nonLastDevices K,
        multiOmaGreedyStep hK g m = Function.update m kStar (m kStar + 1) ∧
        ∀ k ∈ nonLastDevices K,
          g k (m k) - g k ((m k + 1 : ℕ) : ℝ) ≤
            g kStar (m kStar) - g kStar ((m kStar + 1 : ℕ) : ℝ) := by
  obtain ⟨hkStar_mem, hkStar_max⟩ := greedyIdx_spec hK g m
  refine ⟨?_, ?_, greedyIdx hK g m, hkStar_mem, rfl, hkStar_max⟩
  · intro k
    rw [multiOmaGreedyStep]
    by_cases hk : k = greedyIdx hK g m
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · rw [multiOmaGreedyStep,
      ← Finset.add_sum_erase (nonLastDevices K)
        (fun k ↦ Function.update m (greedyIdx hK g m) (m (greedyIdx hK g m) + 1) k) hkStar_mem,
      ← Finset.add_sum_erase (nonLastDevices K) m hkStar_mem, Function.update_self]
    have hrest :
        ∑ k ∈ (nonLastDevices K).erase (greedyIdx hK g m),
            Function.update m (greedyIdx hK g m) (m (greedyIdx hK g m) + 1) k =
          ∑ k ∈ (nonLastDevices K).erase (greedyIdx hK g m), m k :=
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    rw [hrest]
    omega

/-- **Feasibility of greedy integer rounding**: starting from the floored
continuous relaxation $m_0(k) = \lfloor \bar m_k \rfloor_+$ where
$\sum_{k \in \mathcal{K} \setminus \{K\}} \bar m_k = M - m_K$ ($m_K < M$) and
$m_k^{\mathrm{lb}} \le \bar m_k$, we have $m_k^{\mathrm{lb}} \le m_0(k)$ and
$\sum_{k \in \mathcal{K} \setminus \{K\}} m_0(k) \le M - m_K$. Iterating
$N = (M - m_K) - \sum_{k \in \mathcal{K} \setminus \{K\}} m_0(k)$ greedy $+1$ steps produces an
integer allocation $m^\star$ satisfying $m_k^{\mathrm{lb}} \le m_k^\star$,
$\sum_{k \in \mathcal{K} \setminus \{K\}} m_k^\star = M - m_K$, and exact power balance
$\sum_{k \in \mathcal{K} \setminus \{K\}} g_k(m_k^\star) + m_K p_K^\star = E_{\mathrm{tot}}$
when $1 \le m_K$. -/
theorem multiOma_greedy_rounding_feasible {K : ℕ} (hK : 2 ≤ K) (g : Fin K → ℝ → ℝ)
    {E_tot : ℝ} {M mK : ℕ} (hmK : mK < M) {mLb : Fin K → ℕ} {mBar : Fin K → ℝ}
    (hmLb : ∀ k ∈ nonLastDevices K, (mLb k : ℝ) ≤ mBar k)
    (hsumBar : ∑ k ∈ nonLastDevices K, mBar k = ((M - mK : ℕ) : ℝ)) :
    let m₀ : Fin K → ℕ := fun k ↦ Nat.floor (mBar k)
    let N : ℕ := (M - mK) - ∑ k ∈ nonLastDevices K, m₀ k
    let mStar : Fin K → ℕ := multiOmaGreedyRound hK g m₀ N
    (∀ k ∈ nonLastDevices K, mLb k ≤ m₀ k) ∧
    (∑ k ∈ nonLastDevices K, m₀ k) ≤ M - mK ∧
    (∀ k ∈ nonLastDevices K, mLb k ≤ mStar k) ∧
    (∑ k ∈ nonLastDevices K, mStar k) = M - mK ∧
    (1 ≤ mK →
      (∑ k ∈ nonLastDevices K, g k (mStar k)) +
        (mK : ℝ) * multiOmaRecalcLastPower g E_tot mK mStar = E_tot) := by
  intro m₀ N mStar
  have hm₀_lb : ∀ k ∈ nonLastDevices K, mLb k ≤ m₀ k := by
    intro k hk
    exact Nat.le_floor (hmLb k hk)
  have hm₀_le_bar : ∀ k ∈ nonLastDevices K, (m₀ k : ℝ) ≤ mBar k := by
    intro k hk
    exact Nat.floor_le (le_trans (Nat.cast_nonneg (mLb k)) (hmLb k hk))
  have hm₀_sum : (∑ k ∈ nonLastDevices K, m₀ k) ≤ M - mK := by
    have hcast : ((∑ k ∈ nonLastDevices K, m₀ k : ℕ) : ℝ) ≤ ((M - mK : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← hsumBar]
      exact Finset.sum_le_sum hm₀_le_bar
    exact Nat.cast_le.mp hcast
  have hround : ∀ n : ℕ,
      (∀ k ∈ nonLastDevices K, m₀ k ≤ multiOmaGreedyRound hK g m₀ n k) ∧
      (∑ k ∈ nonLastDevices K, multiOmaGreedyRound hK g m₀ n k) =
        (∑ k ∈ nonLastDevices K, m₀ k) + n := by
    intro n
    induction n with
    | zero =>
      rw [multiOmaGreedyRound]
      exact ⟨fun _ _ ↦ le_rfl, by simp⟩
    | succ n ih =>
      rw [multiOmaGreedyRound]
      obtain ⟨hstep_le, hstep_sum, _⟩ :=
        multiOmaGreedyStep_spec hK g (multiOmaGreedyRound hK g m₀ n)
      exact ⟨fun k hk ↦ le_trans (ih.1 k hk) (hstep_le k), by rw [hstep_sum, ih.2]; omega⟩
  obtain ⟨hstar_ge0, hstar_sum⟩ := hround N
  refine ⟨hm₀_lb, hm₀_sum, fun k hk ↦ le_trans (hm₀_lb k hk) (hstar_ge0 k hk), ?_, ?_⟩
  · dsimp [mStar, N] at hstar_sum ⊢
    omega
  · intro hmK1
    have hmK_ne : (mK : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [multiOmaRecalcLastPower_def]
    field_simp [hmK_ne]
    ring

end Papers.arxiv_1911_13050

end
