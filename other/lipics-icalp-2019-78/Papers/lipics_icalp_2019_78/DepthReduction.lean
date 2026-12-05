module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Rafael Oliveira, and
   Ramprasad Saptharishi, "Towards Optimal Depth Reductions for Syntactically Multilinear
   Circuits", lipics-icalp-2019-78, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.78. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_78.MonomialExpansion
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth Reduction Theorems 7 and 8 and Corollary 9 (Section 6.1)

This module formalizes Section 6.1 and the main theorems of Kumar–Oliveira–Saptharishi (ICALP 2019):

1. **Inductive depth reduction (`depth_reduction_formula_of_balanced`)**: reduces any balanced
   circuit (`HasBalancedStepOn C P B`, `B ≥ 2`) to product depth `Δ ≥ 1` with node count at most
   `B ^ (100 * Δ * (|Var(w)| / log₂ B) ^ (1 / Δ))`.
2. **Theorem 8** (`theorem_8_depth_reduction`, `theorem_8_arithCircuit`): reduces any syntactically
   multi-`k`-ic circuit of edge count `≤ s` (`s ≥ 2`) to a syntactically multi-`k`-ic `(ΣΠ)^Δ`
   circuit (`productDepth ≤ Δ`) of gate count and edge count at most
   `s ^ (1100 * Δ * ((n * k) / log s) ^ (1 / Δ))`.
3. **Theorem 7** (`theorem_7_depth_four`): the `Δ = 2` depth-4 specialization with exponent
   `2200 * √(k * n / log s)`.
4. **Corollary 9** (`corollary_9_superpoly_lower_bound`, `corollary_9_arithCircuit`): an
   `n ^ (Ω(√d))` lower bound against syntactically multilinear `ΣΠΣΠ` circuits for
   `d = ω(n / log n)` implies superpolynomial lower bounds for general syntactically multilinear
   circuits.
-/

namespace Papers.lipics_icalp_2019_78

open Cslib
open Cslib.Circuits
open Cslib.Circuits.Arithmetic
open Filter

public section

universe u

variable {K : Type u} {n : ℕ}

/-! ### Higher-depth inductive reduction (Section 6.1, Theorem 8 & Theorem 7) -/

private theorem two_rpow_eq_base_rpow {B : ℕ} (hB : 2 ≤ B) (y : ℝ) :
    (2 : ℝ) ^ y = (B : ℝ) ^ (y / Real.logb 2 (B : ℝ)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hBgt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB_pos : (0 : ℝ) < Real.log (B : ℝ) := Real.log_pos hBgt1
  have hlb_pos : (0 : ℝ) < Real.logb 2 (B : ℝ) := by
    rw [Real.logb]; exact div_pos hlogB_pos hlog2_pos
  have hB_eq : (B : ℝ) = (2 : ℝ) ^ Real.logb 2 (B : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hBpos).symm
  calc
    (2 : ℝ) ^ y = (2 : ℝ) ^ (Real.logb 2 (B : ℝ) * (y / Real.logb 2 (B : ℝ))) := by
      congr 1; field_simp [hlb_pos.ne']
    _ = ((2 : ℝ) ^ Real.logb 2 (B : ℝ)) ^ (y / Real.logb 2 (B : ℝ)) :=
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _
    _ = (B : ℝ) ^ (y / Real.logb 2 (B : ℝ)) := by rw [← hB_eq]

private theorem rpow_step_nodeCount_bound {B q : ℕ} {S T E_ih r : ℝ} (hB : 2 ≤ B)
    (hE : 0 ≤ E_ih) (hr : 1 < r) (hq : (q : ℝ) ≤ 32 * r)
    (hT : T ≤ (B : ℝ) ^ q) (hS : S ≤ T * ((2 + 4 * (q : ℝ)) * (B : ℝ) ^ E_ih)) :
    S + 1 ≤ (B : ℝ) ^ (98 * r + E_ih) := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_E_ge1 : (1 : ℝ) ≤ (B : ℝ) ^ E_ih := Real.one_le_rpow hB1 hE
  have hBq_ge1 : (1 : ℝ) ≤ (B : ℝ) ^ q := by exact_mod_cast (Nat.one_le_pow q B (by omega))
  have hpref_nat : 2 * (2 + 4 * q) ≤ B ^ (2 + 2 * q) := by
    have h1 : 1 + 2 * q ≤ 2 ^ (2 * q) := by
      simpa [add_comm] using nat_add_one_le_two_pow (2 * q)
    have h2 : 2 * (2 + 4 * q) ≤ 2 ^ 2 * 2 ^ (2 * q) := by nlinarith
    have h3 : 2 ^ 2 * 2 ^ (2 * q) = 2 ^ (2 + 2 * q) := by rw [← pow_add]
    exact (h2.trans_eq h3).trans (Nat.pow_le_pow_left hB _)
  have hpref_r : (2 : ℝ) * (2 + 4 * (q : ℝ)) ≤ (B : ℝ) ^ (2 + 2 * q) := by
    exact_mod_cast hpref_nat
  have h1 : S + 1 ≤ ((B : ℝ) ^ q * (2 * (2 + 4 * (q : ℝ)))) * (B : ℝ) ^ E_ih := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h2q : (0 : ℝ) ≤ (2 + 4 * (q : ℝ)) * (B : ℝ) ^ E_ih := by positivity
    have hST : T * ((2 + 4 * (q : ℝ)) * (B : ℝ) ^ E_ih) ≤
        (B : ℝ) ^ q * ((2 + 4 * (q : ℝ)) * (B : ℝ) ^ E_ih) :=
      mul_le_mul_of_nonneg_right hT h2q
    have h1le : (1 : ℝ) ≤ (B : ℝ) ^ q * ((2 + 4 * (q : ℝ)) * (B : ℝ) ^ E_ih) := by nlinarith
    linarith
  have h2 : (B : ℝ) ^ q * (2 * (2 + 4 * (q : ℝ))) ≤ (B : ℝ) ^ (2 + 3 * q) := by
    calc
      (B : ℝ) ^ q * (2 * (2 + 4 * (q : ℝ)))
          ≤ (B : ℝ) ^ q * (B : ℝ) ^ (2 + 2 * q) :=
        mul_le_mul_of_nonneg_left hpref_r (by positivity)
      _ = (B : ℝ) ^ (2 + 3 * q) := by rw [← pow_add]; ring_nf
  have h3 : S + 1 ≤ (B : ℝ) ^ ((2 + 3 * q : ℕ) : ℝ) * (B : ℝ) ^ E_ih := by
    rw [Real.rpow_natCast]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  refine h3.trans ?_
  rw [← Real.rpow_add hBpos]
  refine Real.rpow_le_rpow_of_exponent_le hB1 ?_
  push_cast
  linarith

private theorem combine_balanced_terms_formula [CommSemiring K] (C : SPCircuit K n)
    (P : Wire n C.size → Prop) {B q t Δ' : ℕ} {E_ih r : ℝ}
    (hB : 2 ≤ B) (hE_ih_nonneg : 0 ≤ E_ih) (hr_gt1 : 1 < r) (hq_real : (q : ℝ) ≤ 32 * r)
    (w : Wire n C.size) (terms : List (K × List (Wire n C.size)))
    (hterms_len : terms.length ≤ B ^ q)
    (hterms_poly : spWirePoly C w =
      (terms.map fun p => MvPolynomial.C p.1 * (p.2.map (spWirePoly C)).prod).sum)
    (hterms_props : ∀ p ∈ terms,
      p.2.length ≤ 1 + 4 * q ∧
      (∀ i : Fin n, (p.2.map fun u => spCircuitWireVar C u i).sum ≤ spCircuitWireVar C w i) ∧
      (∀ u ∈ p.2, P u ∧ varNorm (spCircuitWireVar C u) ≤ t))
    (hfac_exists : ∀ (u : Wire n C.size),
      P u → varNorm (spCircuitWireVar C u) ≤ t →
      ∃ G : SPFormula K n,
        G.polynomial = spWirePoly C u ∧
        G.productDepth ≤ Δ' ∧
        (∀ i : Fin n, spFormulaVar G i ≤ spCircuitWireVar C u i) ∧
        (G.nodeCount : ℝ) ≤ (B : ℝ) ^ E_ih) :
    ∃ F : SPFormula K n,
      F.polynomial = spWirePoly C w ∧
      F.productDepth ≤ Δ' + 1 ∧
      (∀ i : Fin n, spFormulaVar F i ≤ spCircuitWireVar C w i) ∧
      (F.nodeCount : ℝ) ≤ (B : ℝ) ^ (98 * r + E_ih) := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  let facOf : ∀ (a : Fin terms.length) (b : Fin terms[a.1].2.length), SPFormula K n :=
    fun a b =>
      let hmem := hterms_props terms[a.1] (List.getElem_mem a.isLt)
      let hu := hmem.2.2 terms[a.1].2[b.1] (List.getElem_mem b.isLt)
      Classical.choose (hfac_exists terms[a.1].2[b.1] hu.1 hu.2)
  have hfac_spec : ∀ (a : Fin terms.length) (b : Fin terms[a.1].2.length),
      (facOf a b).polynomial = spWirePoly C terms[a.1].2[b.1] ∧
      (facOf a b).productDepth ≤ Δ' ∧
      (∀ i : Fin n, spFormulaVar (facOf a b) i ≤ spCircuitWireVar C terms[a.1].2[b.1] i) ∧
      ((facOf a b).nodeCount : ℝ) ≤ (B : ℝ) ^ E_ih := by
    intro a b
    let hmem := hterms_props terms[a.1] (List.getElem_mem a.isLt)
    let hu := hmem.2.2 terms[a.1].2[b.1] (List.getElem_mem b.isLt)
    exact Classical.choose_spec (hfac_exists terms[a.1].2[b.1] hu.1 hu.2)
  let F : SPFormula K n :=
    SPFormula.add (fun a : Fin terms.length => terms[a.1].1)
      (fun a => SPFormula.mul fun b => facOf a b)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [hterms_poly]
    dsimp only [F]
    rw [SPFormula.polynomial_add, Fin.sum_univ_def]
    have hmap : ((List.finRange terms.length).map fun a =>
        MvPolynomial.C terms[a.1].1 * (SPFormula.mul fun b => facOf a b).polynomial) =
        terms.map fun p => MvPolynomial.C p.1 * (p.2.map (spWirePoly C)).prod := by
      refine List.ext_getElem (by simp) fun a h₁ h₂ => ?_
      have ha_lt : a < terms.length := by simpa using h₂
      simp only [List.getElem_map, SPFormula.polynomial_mul, Fin.prod_univ_def]
      have hfr : (List.finRange terms.length)[a]'(by simpa using ha_lt) = ⟨a, ha_lt⟩ := by simp
      rw [hfr]
      congr 1
      have hm2 : ((List.finRange terms[a].2.length).map fun b =>
          (facOf ⟨a, ha_lt⟩ b).polynomial) = terms[a].2.map (spWirePoly C) := by
        refine List.ext_getElem (by simp) fun b hb₁ hb₂ => ?_
        have hb_lt : b < terms[a].2.length := by simpa using hb₂
        simp only [List.getElem_map, List.getElem_finRange]
        exact (hfac_spec ⟨a, ha_lt⟩ ⟨b, hb_lt⟩).1
      exact congrArg List.prod hm2
    rw [hmap]
  · dsimp only [F]
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun a _ => ?_
    rw [SPFormula.productDepth_mul]
    have hsup : (Finset.univ.sup fun b => (facOf a b).productDepth) ≤ Δ' :=
      Finset.sup_le fun b _ => (hfac_spec a b).2.1
    omega
  · intro i
    dsimp only [F]
    rw [spFormulaVar_add]
    refine Finset.sup_le fun a _ => ?_
    rw [spFormulaVar_mul]
    have hsum1 : (∑ b : Fin terms[a.1].2.length, spFormulaVar (facOf a b) i) ≤
        ∑ b : Fin terms[a.1].2.length, spCircuitWireVar C terms[a.1].2[b.1] i :=
      Finset.sum_le_sum fun b _ => (hfac_spec a b).2.2.1 i
    have hsum2 : (∑ b : Fin terms[a.1].2.length, spCircuitWireVar C terms[a.1].2[b.1] i) =
        (terms[a.1].2.map fun u => spCircuitWireVar C u i).sum := by
      rw [Fin.sum_univ_def]
      exact congrArg List.sum (List.ext_getElem (by simp) fun b hb₁ hb₂ => by simp)
    exact (hsum1.trans_eq hsum2).trans ((hterms_props terms[a.1] (List.getElem_mem a.isLt)).2.1 i)
  · dsimp only [F]
    rw [SPFormula.add, Formula.nodeCount_gate]
    have hB_E_ge1 : (1 : ℝ) ≤ (B : ℝ) ^ E_ih := Real.one_le_rpow hB1 hE_ih_nonneg
    have hmul_nc : ∀ a : Fin terms.length,
        ((SPFormula.mul fun b => facOf a b).nodeCount : ℝ) ≤
          (2 + 4 * (q : ℝ)) * (B : ℝ) ^ E_ih := by
      intro a
      rw [SPFormula.mul, Formula.nodeCount_gate]
      push_cast
      have hsum_a : (∑ b : Fin terms[a.1].2.length, ((facOf a b).nodeCount : ℝ)) ≤
          (terms[a.1].2.length : ℝ) * (B : ℝ) ^ E_ih :=
        (Finset.sum_le_sum fun b _ => (hfac_spec a b).2.2.2).trans_eq (by simp)
      have hlen_a : (terms[a.1].2.length : ℝ) ≤ 1 + 4 * (q : ℝ) := by
        exact_mod_cast (hterms_props terms[a.1] (List.getElem_mem a.isLt)).1
      have hmul_le : (terms[a.1].2.length : ℝ) * (B : ℝ) ^ E_ih ≤
          (1 + 4 * (q : ℝ)) * (B : ℝ) ^ E_ih :=
        mul_le_mul_of_nonneg_right hlen_a (by positivity)
      linarith
    have hsum_top : (∑ a : Fin terms.length,
        ((SPFormula.mul fun b => facOf a b).nodeCount : ℝ)) ≤
        (terms.length : ℝ) * ((2 + 4 * (q : ℝ)) * (B : ℝ) ^ E_ih) :=
      (Finset.sum_le_sum fun a _ => hmul_nc a).trans_eq (by simp)
    have hterms_r : (terms.length : ℝ) ≤ (B : ℝ) ^ q := by exact_mod_cast hterms_len
    push_cast
    exact rpow_step_nodeCount_bound hB hE_ih_nonneg hr_gt1 hq_real hterms_r hsum_top

/-- Core inductive depth reduction on any balanced circuit (`HasBalancedStepOn C P B`, `B ≥ 2`):
for every `Δ ≥ 1` and every wire `w` with `P w`, there is a formula `F` of `productDepth ≤ Δ`
computing `spWirePoly C w` with `spFormulaVar F ≤ spCircuitWireVar C w` and
`F.nodeCount ≤ B ^ (100 * Δ * (|Var(w)| / log₂ B) ^ (1 / Δ))`. -/
theorem depth_reduction_formula_of_balanced [CommSemiring K] (C : SPCircuit K n)
    (P : Wire n C.size → Prop) {B : ℕ} (hB : 2 ≤ B) (hstep : HasBalancedStepOn C P B) :
    ∀ (Δ : ℕ), 1 ≤ Δ → ∀ (w : Wire n C.size), P w →
      ∃ F : SPFormula K n,
        F.polynomial = spWirePoly C w ∧
        F.productDepth ≤ Δ ∧
        (∀ i : Fin n, spFormulaVar F i ≤ spCircuitWireVar C w i) ∧
        (F.nodeCount : ℝ) ≤
          (B : ℝ) ^ (100 * (Δ : ℝ) *
            (((varNorm (spCircuitWireVar C w) : ℝ) / Real.logb 2 (B : ℝ)) ^
              (1 / (Δ : ℝ)))) := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlb_ge1 : (1 : ℝ) ≤ Real.logb 2 (B : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hB2
  have hlb_pos : (0 : ℝ) < Real.logb 2 (B : ℝ) := lt_of_lt_of_le zero_lt_one hlb_ge1
  intro Δ
  induction Δ with
  | zero => intro h; omega
  | succ Δ' ih =>
    intro _ w hw
    set M := varNorm (spCircuitWireVar C w)
    set L := Real.logb 2 (B : ℝ)
    -- Case 1: `M = 0` — single constant gate of nodeCount 1.
    by_cases hM0 : M = 0
    · refine ⟨SPFormula.const ((spWirePoly C w).coeff 0), ?_, by simp, ?_, ?_⟩
      · rw [SPFormula.polynomial_const]
        exact (poly_eq_const_of_varNorm_eq_zero hM0
          (fun m hm => mem_support_spWirePoly_le_wireVar C w hm)).symm
      · intro i; simp
      · rw [SPFormula.nodeCount_const]
        have hexp_nonneg : 0 ≤ 100 * ((Δ' + 1 : ℕ) : ℝ) *
            (((M : ℝ) / L) ^ (1 / ((Δ' + 1 : ℕ) : ℝ))) := by positivity
        simpa using Real.one_le_rpow hB1 hexp_nonneg
    -- Case 2: `Δ' = 0` (`Δ = 1`) or `(M : ℝ) ≤ L` — direct monomial expansion (`productDepth ≤ 1`).
    have hMpos : 1 ≤ M := by omega
    by_cases hbase : Δ' = 0 ∨ (M : ℝ) ≤ L
    · let F := monomialExpandFormula (spWirePoly C w)
      refine ⟨F, monomialExpandFormula_polynomial _,
        (monomialExpandFormula_productDepth_le _).trans (by omega),
        monomialExpandFormula_var_le _ _ (fun m hm => mem_support_spWirePoly_le_wireVar C w hm), ?_⟩
      have hnc_nat : F.nodeCount ≤ 2 ^ (3 * M) := by
        have h1 := monomialExpandFormula_nodeCount_le (spWirePoly C w) (spCircuitWireVar C w)
          (fun m hm => mem_support_spWirePoly_le_wireVar C w hm)
        have h2 : M + 1 ≤ 2 ^ M := nat_add_one_le_two_pow M
        have h3 : 2 ^ M * 2 ^ M = 2 ^ (2 * M) := by rw [← pow_add, two_mul]
        have h4 : 1 ≤ 2 ^ (2 * M) := Nat.one_le_pow _ _ (by omega)
        have h5 : 2 ^ (2 * M) + 2 ^ (2 * M) = 2 ^ (2 * M + 1) := by rw [pow_succ']; ring
        have h6 : 2 ^ (2 * M + 1) ≤ 2 ^ (3 * M) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hnc_real : (F.nodeCount : ℝ) ≤ (B : ℝ) ^ (3 * ((M : ℝ) / L)) := by
        have hcast : (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ (3 * M) := by exact_mod_cast hnc_nat
        have hpow : (2 : ℝ) ^ (3 * M) = (2 : ℝ) ^ ((3 * M : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        rw [hpow, two_rpow_eq_base_rpow hB] at hcast
        simpa [Nat.cast_mul, mul_div_assoc] using hcast
      refine hnc_real.trans (Real.rpow_le_rpow_of_exponent_le hB1 ?_)
      set x : ℝ := (M : ℝ) / L
      have hx_pos : 0 < x := div_pos (by exact_mod_cast hMpos) hlb_pos
      rcases hbase with rfl | hML
      · simp only [zero_add, Nat.cast_one, div_one, Real.rpow_one, mul_one]
        linarith
      · have hx_le1 : x ≤ 1 := (div_le_one hlb_pos).mpr hML
        have hinv_le1 : 1 / ((Δ' + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity : (0 : ℝ) < ((Δ' + 1 : ℕ) : ℝ))]
          exact_mod_cast (by omega : 1 ≤ Δ' + 1)
        have hx_le_rpow : x ≤ x ^ (1 / ((Δ' + 1 : ℕ) : ℝ)) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 hinv_le1
        have hΔ1 : (1 : ℝ) ≤ ((Δ' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ' + 1)
        nlinarith
    -- Case 3: `Δ' ≥ 1` (`Δ ≥ 2`) and `L < (M : ℝ)` — balanced expansion + recursive reduction.
    · push Not at hbase
      obtain ⟨hΔ'ne, hLM⟩ := hbase
      have hΔ'pos : 1 ≤ Δ' := by omega
      set Δ : ℕ := Δ' + 1
      set x : ℝ := (M : ℝ) / L
      have hx_gt1 : 1 < x := (one_lt_div hlb_pos).mpr hLM
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
      set r : ℝ := x ^ (1 / (Δ : ℝ))
      have hr_gt1 : 1 < r := Real.one_lt_rpow hx_gt1 (by positivity)
      have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
      have hinv_lt1 : 1 / (Δ : ℝ) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (Δ : ℝ))]
        exact_mod_cast (by omega : 1 < Δ)
      have hr_lt_x : r < x := by
        dsimp only [r]
        simpa using Real.rpow_lt_rpow_of_exponent_lt hx_gt1 hinv_lt1
      -- Threshold `t = ⌊M / r⌋₊ ≥ 1`.
      have hMr_gt_L : L < (M : ℝ) / r := by
        rw [lt_div_iff₀ hr_pos]
        have : L * r < L * x := mul_lt_mul_of_pos_left hr_lt_x hlb_pos
        have hLx : L * x = (M : ℝ) := mul_div_cancel₀ (M : ℝ) hlb_pos.ne'
        linarith
      have hMr_gt1 : 1 < (M : ℝ) / r := lt_of_le_of_lt hlb_ge1 hMr_gt_L
      set t : ℕ := Nat.floor ((M : ℝ) / r)
      have ht_ge1 : 1 ≤ t := Nat.le_floor (by simpa using hMr_gt1.le)
      have ht_le : (t : ℝ) ≤ (M : ℝ) / r := Nat.floor_le (by positivity)
      have hMr_lt_t1 : (M : ℝ) / r < (t : ℝ) + 1 := Nat.lt_floor_add_one _
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_ge1
      have hMt_le_2r : (M : ℝ) / (t : ℝ) ≤ 2 * r := by
        have h1 : (M : ℝ) / r ≤ 2 * (t : ℝ) := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge1
          linarith
        rw [div_le_iff₀ ht_pos]
        have h2 : (M : ℝ) ≤ (2 * (t : ℝ)) * r := (div_le_iff₀ hr_pos).mp h1
        linarith
      -- Key exponent identity: `(t / L) ^ (1 / Δ') ≤ r`.
      have htL_rpow : ((t : ℝ) / L) ^ (1 / (Δ' : ℝ)) ≤ r := by
        have h1 : (t : ℝ) / L ≤ x / r := by
          calc
            (t : ℝ) / L ≤ ((M : ℝ) / r) / L := div_le_div_of_nonneg_right ht_le hlb_pos.le
            _ = x / r := by dsimp only [x]; ring
        have hxr : x / r = x ^ ((Δ' : ℝ) / (Δ : ℝ)) := by
          dsimp only [r]
          rw [← Real.rpow_one_sub' hx_pos.le]
          · congr 1
            have hΔ_cast : (Δ : ℝ) = (Δ' : ℝ) + 1 := by exact_mod_cast rfl
            field_simp [show (Δ : ℝ) ≠ 0 by positivity]
            linarith
          · have hΔ_cast : (Δ : ℝ) = (Δ' : ℝ) + 1 := by exact_mod_cast rfl
            have : (1 : ℝ) / (Δ : ℝ) < 1 := hinv_lt1
            linarith
        rw [hxr] at h1
        calc
          ((t : ℝ) / L) ^ (1 / (Δ' : ℝ))
              ≤ (x ^ ((Δ' : ℝ) / (Δ : ℝ))) ^ (1 / (Δ' : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
          _ = x ^ (((Δ' : ℝ) / (Δ : ℝ)) * (1 / (Δ' : ℝ))) :=
            (Real.rpow_mul hx_pos.le _ _).symm
          _ = r := by
            dsimp only [r]
            congr 1
            have hΔ'_ne : (Δ' : ℝ) ≠ 0 := by positivity
            field_simp [hΔ'_ne]
      -- Expand `w` via `expand_balanced_wire` at threshold `t`.
      obtain ⟨terms, hterms_len, hterms_poly, hterms_props⟩ :=
        expand_balanced_wire C P (by omega : 1 ≤ B) ht_ge1 hstep w hw
      set q : ℕ := 16 * M / t
      have hq_real : (q : ℝ) ≤ 32 * r := by
        have h1 : (q : ℝ) ≤ (16 * M : ℝ) / (t : ℝ) := by
          rw [le_div_iff₀ ht_pos]
          have : q * t ≤ 16 * M := Nat.div_mul_le_self (16 * M) t
          exact_mod_cast this
        calc
          (q : ℝ) ≤ (16 * M : ℝ) / (t : ℝ) := h1
          _ = 16 * ((M : ℝ) / (t : ℝ)) := by ring
          _ ≤ 16 * (2 * r) := by linarith
          _ = 32 * r := by ring
      -- Apply the induction hypothesis to every factor wire in `terms`.
      set E_ih : ℝ := 100 * (Δ' : ℝ) * r
      have hE_ih_nonneg : 0 ≤ E_ih := by positivity
      have hfac_exists : ∀ (u : Wire n C.size),
          P u → varNorm (spCircuitWireVar C u) ≤ t →
          ∃ G : SPFormula K n,
            G.polynomial = spWirePoly C u ∧
            G.productDepth ≤ Δ' ∧
            (∀ i : Fin n, spFormulaVar G i ≤ spCircuitWireVar C u i) ∧
            (G.nodeCount : ℝ) ≤ (B : ℝ) ^ E_ih := by
        intro u huP hut
        obtain ⟨G, hGp, hGd, hGv, hGnc⟩ := ih hΔ'pos u huP
        refine ⟨G, hGp, hGd, hGv, hGnc.trans (Real.rpow_le_rpow_of_exponent_le hB1 ?_)⟩
        have hu_div : (varNorm (spCircuitWireVar C u) : ℝ) / L ≤ (t : ℝ) / L :=
          div_le_div_of_nonneg_right (by exact_mod_cast hut) hlb_pos.le
        have hu_rpow : ((varNorm (spCircuitWireVar C u) : ℝ) / L) ^ (1 / (Δ' : ℝ)) ≤ r :=
          (Real.rpow_le_rpow (by positivity) hu_div (by positivity)).trans htL_rpow
        have h100 : 0 ≤ 100 * (Δ' : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hu_rpow h100
      -- Build the combined `(ΣΠ)^Δ` formula.
      obtain ⟨F, hFp, hFd, hFv, hFnc⟩ :=
        combine_balanced_terms_formula C P hB hE_ih_nonneg hr_gt1 hq_real w terms
          hterms_len hterms_poly hterms_props hfac_exists
      refine ⟨F, hFp, hFd, hFv, hFnc.trans (Real.rpow_le_rpow_of_exponent_le hB1 ?_)⟩
      have hΔ_cast : (Δ : ℝ) = (Δ' : ℝ) + 1 := by exact_mod_cast rfl
      dsimp only [E_ih]
      rw [hΔ_cast]
      linarith

private theorem log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  calc
    Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h
    _ = 1 := Real.log_exp 1

/-- **Theorem 8 (general `SPCircuit`)**: every syntactically multi-`k`-ic `SPCircuit` `C` of edge
count at most `s` (`2 ≤ s`) computing an `n`-variate polynomial over `K` admits, for every `Δ ≥ 1`,
an equivalent syntactically multi-`k`-ic `SPCircuit` `C'` of `productDepth ≤ Δ` with both gate
count and edge count bounded by `s ^ (1100 * Δ * ((n * k) / log s) ^ (1 / Δ))`. -/
theorem theorem_8_depth_reduction [CommSemiring K] (C : SPCircuit K n) {k s Δ : ℕ}
    (hmk : IsSyntacticallyMultiKic C k) (hs : spCircuitEdgeCount C ≤ s) (hs2 : 2 ≤ s)
    (hΔ : 1 ≤ Δ) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial ∧
      C'.productDepth ≤ Δ ∧
      IsSyntacticallyMultiKic C' k ∧
      (C'.size : ℝ) ≤
        (s : ℝ) ^ (1100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))) ∧
      (spCircuitEdgeCount C' : ℝ) ≤
        (s : ℝ) ^ (1100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))) := by
  obtain ⟨C_bal, hpoly_bal, hvar_bal, hmk_bal, hbal_gate, _, _⟩ := theorem_20_spCircuit C
  have hmk' : IsSyntacticallyMultiKic C_bal k := hmk_bal k hmk
  set B₀ := 92 * (spCircuitEdgeCount C + 1) ^ 2
  set B := 92 * (s + 1) ^ 2
  have hB0_le_B : B₀ ≤ B := by
    dsimp only [B₀, B]
    have : spCircuitEdgeCount C + 1 ≤ s + 1 := by omega
    nlinarith
  have hbal_B : IsGateBalanced C_bal B :=
    ⟨hbal_gate.1, fun g m c hop => (hbal_gate.2.1 g m c hop).trans hB0_le_B,
      hbal_gate.2.2.1, hbal_gate.2.2.2.1, hbal_gate.2.2.2.2⟩
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; nlinarith
  obtain ⟨F, hF_poly, hF_depth, hF_var, hF_nc⟩ :=
    depth_reduction_formula_of_balanced C_bal (IsNonMulWire C_bal) hB_ge2
      hbal_B.hasBalancedStepOn Δ hΔ (C_bal.outputs 0) hbal_B.1
  -- Bound `B ≤ s ^ 11` and `Real.log s ≤ Real.logb 2 B`.
  have hB_le_pow : B ≤ s ^ 11 := by
    have h1 : B ≤ 368 * s ^ 2 := by dsimp only [B]; nlinarith
    have h2 : 368 ≤ 2 ^ 9 := by norm_num
    have h3 : 2 ^ 9 ≤ s ^ 9 := Nat.pow_le_pow_left hs2 9
    have h4 : s ^ 9 * s ^ 2 = s ^ 11 := by rw [← pow_add]
    nlinarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := hs_gt1.le
  have hlog_s_pos : (0 : ℝ) < Real.log (s : ℝ) := Real.log_pos hs_gt1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le_logb : Real.log (s : ℝ) ≤ Real.logb 2 (B : ℝ) := by
    rw [Real.logb]
    have hsB : (s : ℝ) ≤ (B : ℝ) := by
      have : s ≤ B := by dsimp only [B]; nlinarith
      exact_mod_cast this
    have hls : Real.log (s : ℝ) ≤ Real.log (B : ℝ) := Real.log_le_log hs_pos hsB
    have hlt1 : Real.log 2 ≤ 1 := log_two_lt_one.le
    calc
      Real.log (s : ℝ) = Real.log (s : ℝ) / 1 := (div_one _).symm
      _ ≤ Real.log (s : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_left hlog_s_pos.le hlog2_pos hlt1
      _ ≤ Real.log (B : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right hls hlog2_pos.le
  have hM_le_nk : varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) ≤ n * k :=
    (varNorm_le_mul_of_le fun i => by rw [← spCircuitVar_eq]; exact hmk'.out_le i).trans_eq
      (Nat.mul_comm k n)
  have hdiv_le : (varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) : ℝ) / Real.logb 2 (B : ℝ) ≤
      ((n * k : ℝ) / Real.log (s : ℝ)) := by
    have hnum : (varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) : ℝ) ≤ (n * k : ℝ) := by
      exact_mod_cast hM_le_nk
    calc
      (varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) : ℝ) / Real.logb 2 (B : ℝ)
          ≤ (n * k : ℝ) / Real.logb 2 (B : ℝ) :=
        div_le_div_of_nonneg_right hnum (lt_of_lt_of_le hlog_s_pos hlog_le_logb).le
      _ ≤ (n * k : ℝ) / Real.log (s : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_s_pos hlog_le_logb
  have hnc_s : (F.nodeCount : ℝ) ≤
      (s : ℝ) ^ (1100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))) := by
    have hlogB_pos : 0 < Real.logb 2 (B : ℝ) := lt_of_lt_of_le hlog_s_pos hlog_le_logb
    set E₁ := 100 * (Δ : ℝ) *
      (((varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) : ℝ) / Real.logb 2 (B : ℝ)) ^
        (1 / (Δ : ℝ)))
    set E₂ := 100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))
    have hE1_nonneg : 0 ≤ E₁ := by positivity
    have hE1_le_E2 : E₁ ≤ E₂ := by
      dsimp only [E₁, E₂]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    have hB_r : (B : ℝ) ≤ (s : ℝ) ^ (11 : ℝ) := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hB_le_pow
    calc
      (F.nodeCount : ℝ) ≤ (B : ℝ) ^ E₁ := hF_nc
      _ ≤ ((s : ℝ) ^ (11 : ℝ)) ^ E₁ := Real.rpow_le_rpow (by positivity) hB_r hE1_nonneg
      _ = (s : ℝ) ^ (11 * E₁) := (Real.rpow_mul hs_pos.le 11 E₁).symm
      _ ≤ (s : ℝ) ^ (11 * E₂) := Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
      _ = (s : ℝ) ^ (1100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))) := by
        congr 1; dsimp only [E₂]; ring
  let C' : SPCircuit K n := F.toCircuit
  refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
  · rw [SPCircuit.polynomial_toCircuit, hF_poly, spWirePoly_output, hpoly_bal]
  · exact (SPCircuit.productDepth_toCircuit_le F).trans hF_depth
  · exact isSyntacticallyMultiKic_toCircuit
      (spFormulaIsMultiKic_of_root_le fun i => by
        rw [← spCircuitVar_eq] at hF_var
        exact (hF_var i).trans (hmk'.out_le i))
  · have hsz : (C'.size : ℝ) ≤ (F.nodeCount : ℝ) := by
      exact_mod_cast size_toCircuit_le_nodeCount F
    exact hsz.trans hnc_s
  · exact (by exact_mod_cast Nat.le_of_lt (spCircuitEdgeCount_toCircuit_lt F) :
      (spCircuitEdgeCount C' : ℝ) ≤ (F.nodeCount : ℝ)).trans hnc_s

/-- **Theorem 8 (fan-in-2 arithmetic circuits)**: every syntactically multi-`k`-ic fan-in-2 circuit
`C` of size `≤ s` (`2 ≤ s`) admits, for every `Δ ≥ 1`, an equivalent syntactically multi-`k`-ic
`SPCircuit` `C'` of `productDepth ≤ Δ` with gate count and edge count at most
`s ^ (1100 * Δ * ((n * k) / log s) ^ (1 / Δ))`. -/
theorem theorem_8_arithCircuit [CommSemiring K] (C : Circuit (arithSignature K) n 1) {k s Δ : ℕ}
    (hmk : ArithCircuitIsMultiKic C k) (hs : C.size ≤ s) (hs2 : 2 ≤ s) (hΔ : 1 ≤ Δ) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = wirePoly C.program (C.outputs 0) ∧
      C'.productDepth ≤ Δ ∧
      IsSyntacticallyMultiKic C' k ∧
      (C'.size : ℝ) ≤
        (s : ℝ) ^ (1100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))) ∧
      (spCircuitEdgeCount C' : ℝ) ≤
        (s : ℝ) ^ (1100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))) := by
  obtain ⟨C_bal, hpoly_bal, _, hmk_bal, hbal_gate, _, _⟩ := theorem_20_arithCircuit C
  have hmk' : IsSyntacticallyMultiKic C_bal k := hmk_bal k hmk
  set B₀ := 3 * C.size ^ 2 + 3 * C.size + 2
  set B := 3 * s ^ 2 + 3 * s + 2
  have hB0_le_B : B₀ ≤ B := by dsimp only [B₀, B]; nlinarith
  have hbal_B : IsGateBalanced C_bal B :=
    ⟨hbal_gate.1, fun g m c hop => (hbal_gate.2.1 g m c hop).trans hB0_le_B,
      hbal_gate.2.2.1, hbal_gate.2.2.2.1, hbal_gate.2.2.2.2⟩
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; omega
  obtain ⟨F, hF_poly, hF_depth, hF_var, hF_nc⟩ :=
    depth_reduction_formula_of_balanced C_bal (IsNonMulWire C_bal) hB_ge2
      hbal_B.hasBalancedStepOn Δ hΔ (C_bal.outputs 0) hbal_B.1
  have hB_le_pow : B ≤ s ^ 11 := by
    have h1 : B ≤ 8 * s ^ 2 := by dsimp only [B]; nlinarith
    have h2 : 8 ≤ 2 ^ 9 := by norm_num
    have h3 : 2 ^ 9 ≤ s ^ 9 := Nat.pow_le_pow_left hs2 9
    have h4 : s ^ 9 * s ^ 2 = s ^ 11 := by rw [← pow_add]
    nlinarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := hs_gt1.le
  have hlog_s_pos : (0 : ℝ) < Real.log (s : ℝ) := Real.log_pos hs_gt1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le_logb : Real.log (s : ℝ) ≤ Real.logb 2 (B : ℝ) := by
    rw [Real.logb]
    have hsB : (s : ℝ) ≤ (B : ℝ) := by
      have : s ≤ B := by dsimp only [B]; nlinarith
      exact_mod_cast this
    have hls : Real.log (s : ℝ) ≤ Real.log (B : ℝ) := Real.log_le_log hs_pos hsB
    calc
      Real.log (s : ℝ) = Real.log (s : ℝ) / 1 := (div_one _).symm
      _ ≤ Real.log (s : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_left hlog_s_pos.le hlog2_pos log_two_lt_one.le
      _ ≤ Real.log (B : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right hls hlog2_pos.le
  have hM_le_nk : varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) ≤ n * k :=
    (varNorm_le_mul_of_le fun i => by rw [← spCircuitVar_eq]; exact hmk'.out_le i).trans_eq
      (Nat.mul_comm k n)
  have hdiv_le : (varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) : ℝ) / Real.logb 2 (B : ℝ) ≤
      ((n * k : ℝ) / Real.log (s : ℝ)) := by
    have hnum : (varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) : ℝ) ≤ (n * k : ℝ) := by
      exact_mod_cast hM_le_nk
    calc
      (varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) : ℝ) / Real.logb 2 (B : ℝ)
          ≤ (n * k : ℝ) / Real.logb 2 (B : ℝ) :=
        div_le_div_of_nonneg_right hnum (lt_of_lt_of_le hlog_s_pos hlog_le_logb).le
      _ ≤ (n * k : ℝ) / Real.log (s : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_s_pos hlog_le_logb
  have hnc_s : (F.nodeCount : ℝ) ≤
      (s : ℝ) ^ (1100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))) := by
    have hlogB_pos : 0 < Real.logb 2 (B : ℝ) := lt_of_lt_of_le hlog_s_pos hlog_le_logb
    set E₁ := 100 * (Δ : ℝ) *
      (((varNorm (spCircuitWireVar C_bal (C_bal.outputs 0)) : ℝ) / Real.logb 2 (B : ℝ)) ^
        (1 / (Δ : ℝ)))
    set E₂ := 100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))
    have hE1_nonneg : 0 ≤ E₁ := by positivity
    have hE1_le_E2 : E₁ ≤ E₂ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdiv_le (by positivity))
        (by positivity)
    have hB_r : (B : ℝ) ≤ (s : ℝ) ^ (11 : ℝ) := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hB_le_pow
    calc
      (F.nodeCount : ℝ) ≤ (B : ℝ) ^ E₁ := hF_nc
      _ ≤ ((s : ℝ) ^ (11 : ℝ)) ^ E₁ := Real.rpow_le_rpow (by positivity) hB_r hE1_nonneg
      _ = (s : ℝ) ^ (11 * E₁) := (Real.rpow_mul hs_pos.le 11 E₁).symm
      _ ≤ (s : ℝ) ^ (11 * E₂) := Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
      _ = (s : ℝ) ^ (1100 * (Δ : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)))) := by
        congr 1; dsimp only [E₂]; ring
  let C' : SPCircuit K n := F.toCircuit
  refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
  · rw [SPCircuit.polynomial_toCircuit, hF_poly, spWirePoly_output, hpoly_bal]
  · exact (SPCircuit.productDepth_toCircuit_le F).trans hF_depth
  · exact isSyntacticallyMultiKic_toCircuit
      (spFormulaIsMultiKic_of_root_le fun i => by
        rw [← spCircuitVar_eq] at hF_var
        exact (hF_var i).trans (hmk'.out_le i))
  · have hsz : (C'.size : ℝ) ≤ (F.nodeCount : ℝ) := by
      exact_mod_cast size_toCircuit_le_nodeCount F
    exact hsz.trans hnc_s
  · exact (by exact_mod_cast Nat.le_of_lt (spCircuitEdgeCount_toCircuit_lt F) :
      (spCircuitEdgeCount C' : ℝ) ≤ (F.nodeCount : ℝ)).trans hnc_s

/-- **Theorem 7 (depth-4 reduction)**: every syntactically multi-`k`-ic `SPCircuit` `C` of edge
count at most `s` (`2 ≤ s`) computing an `n`-variate polynomial admits an equivalent syntactically
multi-`k`-ic `ΣΠΣΠ` circuit `C'` (`productDepth ≤ 2`) with both gate count and edge count at most
`s ^ (2200 * √(k * n / log s))`. -/
theorem theorem_7_depth_four [CommSemiring K] (C : SPCircuit K n) {k s : ℕ}
    (hmk : IsSyntacticallyMultiKic C k) (hs : spCircuitEdgeCount C ≤ s) (hs2 : 2 ≤ s) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial ∧
      C'.productDepth ≤ 2 ∧
      IsSyntacticallyMultiKic C' k ∧
      (C'.size : ℝ) ≤ (s : ℝ) ^ (2200 * Real.sqrt ((k * n : ℝ) / Real.log (s : ℝ))) ∧
      (spCircuitEdgeCount C' : ℝ) ≤
        (s : ℝ) ^ (2200 * Real.sqrt ((k * n : ℝ) / Real.log (s : ℝ))) := by
  obtain ⟨C', hpoly, hdepth, hmk', hsz, hed⟩ :=
    theorem_8_depth_reduction C hmk hs hs2 (Δ := 2) (by omega)
  have hexp : 1100 * ((2 : ℕ) : ℝ) * (((n * k : ℝ) / Real.log (s : ℝ)) ^ (1 / ((2 : ℕ) : ℝ))) =
      2200 * Real.sqrt ((k * n : ℝ) / Real.log (s : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    push_cast
    ring_nf
  rw [hexp] at hsz hed
  exact ⟨C', hpoly, hdepth, hmk', hsz, hed⟩

/-! ### Corollary 9: Conditional superpolynomial lower bounds for multilinear circuits -/

/-- **Corollary 9 (`SPCircuit`)**: if `d : ℕ → ℕ` satisfies `d = ω(n / log n)` and every
syntactically multilinear `ΣΠΣΠ` circuit (`productDepth ≤ 2`) computing `f n` eventually has size
(gate or edge count) at least `n ^ (c₂ * √(d n))` for some `c₂ > 0`, then `{f n}` cannot be
computed by any polynomially bounded family of syntactically multilinear circuits. -/
theorem corollary_9_superpoly_lower_bound [CommSemiring K]
    (f : ∀ n : ℕ, MvPolynomial (Fin n) K) (d : ℕ → ℕ)
    (hd : Tendsto (fun n : ℕ => (d n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop atTop)
    {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hlb : ∀ᶠ n in atTop, ∀ C' : SPCircuit K n,
      IsSyntacticallyMultilinear C' → C'.productDepth ≤ 2 → C'.polynomial = f n →
      (n : ℝ) ^ (c₂ * Real.sqrt (d n)) ≤ max (C'.size : ℝ) (spCircuitEdgeCount C' : ℝ)) :
    ¬ ∃ C : ∀ n : ℕ, SPCircuit K n,
      (∀ n, IsSyntacticallyMultilinear (C n) ∧ (C n).polynomial = f n) ∧
      PolynomiallyBounded (fun n => spCircuitEdgeCount (C n)) := by
  rintro ⟨C, hC_spec, hpoly_bd⟩
  obtain ⟨a, e, hbd⟩ := polynomiallyBounded_iff_le.mp hpoly_bd
  set D : ℕ := a + e + 3
  -- Wait for `n` large enough that: (1) `hlb` holds, (2) `n ≥ 4`, (3) `Real.log n > 1`,
  -- (4) `(a + 1) * (n + 1) ^ (e + 1) ≤ n ^ D`, and (5) `d n / (n / log n) > (2200 * D / c₂) ^ 2`.
  have hlog_ev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  have hbig_ev : ∀ᶠ n : ℕ in atTop,
      ((2200 * (D : ℝ) / c₂) ^ 2 + 1) < (d n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) :=
    hd.eventually_gt_atTop _
  have hge_ev : ∀ᶠ n : ℕ in atTop, max (a + 1) (2 ^ (e + 1) + 4) ≤ n :=
    eventually_ge_atTop _
  obtain ⟨n, hlb_n, hlog_n, hbig_n, hge_n⟩ :=
    (hlb.and (hlog_ev.and (hbig_ev.and hge_ev))).exists
  have hge_right : 2 ^ (e + 1) + 4 ≤ n := le_trans (le_max_right _ _) hge_n
  have hn4 : 4 ≤ n := le_trans (Nat.le_add_left 4 _) hge_right
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := hn_gt1.le
  set s : ℕ := max (spCircuitEdgeCount (C n)) n
  have hs_ge_edge : spCircuitEdgeCount (C n) ≤ s := le_max_left _ _
  have hs_ge_n : n ≤ s := le_max_right _ _
  have hs2 : 2 ≤ s := le_trans (by omega : 2 ≤ n) hs_ge_n
  have hs_le_pow : s ≤ n ^ D := by
    have h1 : spCircuitEdgeCount (C n) ≤ (a + 1) * (2 * n) ^ e := by
      have h0 := hbd n
      have hn1 : n + 1 ≤ 2 * n := by omega
      have hpow : (n + 1) ^ e ≤ (2 * n) ^ e := Nat.pow_le_pow_left hn1 e
      exact h0.trans ((Nat.mul_le_mul_left a hpow).trans (Nat.mul_le_mul_right _ (Nat.le_succ a)))
    have h2 : (a + 1) * (2 * n) ^ e ≤ n ^ D := by
      have ha_le : a + 1 ≤ n := le_trans (le_max_left _ _) hge_n
      have h2e_le : 2 ^ e ≤ n := by
        have hpow_le : 2 ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hmul : (a + 1) * (2 * n) ^ e = (a + 1) * 2 ^ e * n ^ e := by rw [mul_pow]; ring
      rw [hmul]
      have h3 : (a + 1) * 2 ^ e ≤ n * n := Nat.mul_le_mul ha_le h2e_le
      have h4 : n * n * n ^ e = n ^ (e + 2) := by ring
      have h5 : n ^ (e + 2) ≤ n ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
      calc
        (a + 1) * 2 ^ e * n ^ e ≤ (n * n) * n ^ e := Nat.mul_le_mul_right _ h3
        _ = n ^ (e + 2) := h4
        _ ≤ n ^ D := h5
    have hn_le_pow : n ≤ n ^ D := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ n) (show 1 ≤ D by dsimp only [D]; omega)
    exact max_le (h1.trans h2) hn_le_pow
  -- Apply Theorem 7 at `k = 1` with size bound `s`.
  have hmk_n : IsSyntacticallyMultiKic (C n) 1 :=
    (isSyntacticallyMultilinear_iff_multiKic_one (C n)).mp (hC_spec n).1
  obtain ⟨C', hC'_poly, hC'_depth, hC'_mk, hC'_sz, hC'_ed⟩ :=
    theorem_7_depth_four (C n) hmk_n hs_ge_edge hs2
  have hC'_ml : IsSyntacticallyMultilinear C' :=
    (isSyntacticallyMultilinear_iff_multiKic_one C').mpr hC'_mk
  have hlb_applied := hlb_n C' hC'_ml hC'_depth (hC'_poly.trans (hC_spec n).2)
  have hub : max (C'.size : ℝ) (spCircuitEdgeCount C' : ℝ) ≤
      (s : ℝ) ^ (2200 * Real.sqrt ((n : ℝ) / Real.log (s : ℝ))) := by
    have h1n : ((1 : ℕ) * (n : ℝ)) = (n : ℝ) := by simp
    rw [h1n] at hC'_sz hC'_ed
    exact max_le hC'_sz hC'_ed
  have hs_le_nD : (s : ℝ) ≤ (n : ℝ) ^ (D : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hs_le_pow
  have hlog_n_le_s : Real.log (n : ℝ) ≤ Real.log (s : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast hs_ge_n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlog_n
  have hlog_s_pos : 0 < Real.log (s : ℝ) := lt_of_lt_of_le hlog_n_pos hlog_n_le_s
  have hsqrt_le : Real.sqrt ((n : ℝ) / Real.log (s : ℝ)) ≤
      Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hn_pos.le hlog_n_pos hlog_n_le_s)
  have hchain : (n : ℝ) ^ (c₂ * Real.sqrt (d n)) ≤
      (n : ℝ) ^ (2200 * (D : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) := by
    calc
      (n : ℝ) ^ (c₂ * Real.sqrt (d n))
          ≤ max (C'.size : ℝ) (spCircuitEdgeCount C' : ℝ) := hlb_applied
      _ ≤ (s : ℝ) ^ (2200 * Real.sqrt ((n : ℝ) / Real.log (s : ℝ))) := hub
      _ ≤ ((n : ℝ) ^ (D : ℝ)) ^ (2200 * Real.sqrt ((n : ℝ) / Real.log (s : ℝ))) :=
        Real.rpow_le_rpow (by positivity) hs_le_nD (by positivity)
      _ = (n : ℝ) ^ ((D : ℝ) * (2200 * Real.sqrt ((n : ℝ) / Real.log (s : ℝ)))) :=
        (Real.rpow_mul hn_pos.le _ _).symm
      _ ≤ (n : ℝ) ^ (2200 * (D : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        have hD_nonneg : (0 : ℝ) ≤ 2200 * (D : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hsqrt_le hD_nonneg]
  have hexp_le : c₂ * Real.sqrt (d n) ≤
      2200 * (D : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) :=
    (Real.rpow_le_rpow_left_iff hn_gt1).mp hchain
  have hq_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_n_pos
  have hsq : (Real.sqrt (d n)) ^ 2 ≤
      ((2200 * (D : ℝ) / c₂) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) ^ 2 := by
    have hdiv : Real.sqrt (d n) ≤
        (2200 * (D : ℝ) / c₂) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₂]
      linarith
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt hq_pos.le] at hsq
  have hcontra : (d n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) ≤ (2200 * (D : ℝ) / c₂) ^ 2 :=
    (div_le_iff₀ hq_pos).mpr hsq
  linarith

/-- **Corollary 9 (fan-in-2 arithmetic circuits)**: if `d = ω(n / log n)` and every syntactically
multilinear `ΣΠΣΠ` circuit computing `f n` eventually has size at least `n ^ (c₂ * √(d n))`, then
`{f n}` cannot be computed by any polynomially bounded family of syntactically multilinear fan-in-2
arithmetic circuits. -/
theorem corollary_9_arithCircuit [CommSemiring K]
    (f : ∀ n : ℕ, MvPolynomial (Fin n) K) (d : ℕ → ℕ)
    (hd : Tendsto (fun n : ℕ => (d n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop atTop)
    {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hlb : ∀ᶠ n in atTop, ∀ C' : SPCircuit K n,
      IsSyntacticallyMultilinear C' → C'.productDepth ≤ 2 → C'.polynomial = f n →
      (n : ℝ) ^ (c₂ * Real.sqrt (d n)) ≤ max (C'.size : ℝ) (spCircuitEdgeCount C' : ℝ)) :
    ¬ ∃ C : ∀ n : ℕ, Circuit (arithSignature K) n 1,
      (∀ n, ArithCircuitIsMultiKic (C n) 1 ∧ wirePoly (C n).program ((C n).outputs 0) = f n) ∧
      PolynomiallyBounded (fun n => (C n).size) := by
  rintro ⟨C, hC_spec, hpoly_bd⟩
  have hconv : ∀ n : ℕ, ∃ C' : SPCircuit K n,
      IsSyntacticallyMultilinear C' ∧ C'.polynomial = f n ∧
      spCircuitEdgeCount C' ≤ 30 * ((C n).size + 1) ^ 4 := by
    intro n
    obtain ⟨C', hpo, _, hmk', _, _, hed⟩ := theorem_20_arithCircuit (C n)
    refine ⟨C', (isSyntacticallyMultilinear_iff_multiKic_one C').mpr (hmk' 1 (hC_spec n).1),
      hpo.trans (hC_spec n).2, ?_⟩
    set g := (C n).size
    have h1 : (g + g ^ 2) * (6 * (3 * g ^ 2 + 3 * g + 2) + 2) ≤ 30 * (g + 1) ^ 4 := by nlinarith
    exact hed.trans h1
  choose Csp hCsp_ml hCsp_poly hCsp_ed using hconv
  refine corollary_9_superpoly_lower_bound f d hd hc₂ hlb
    ⟨Csp, fun n => ⟨hCsp_ml n, hCsp_poly n⟩, ?_⟩
  obtain ⟨a, e, hbd⟩ := polynomiallyBounded_iff_le.mp hpoly_bd
  rw [polynomiallyBounded_iff_le]
  refine ⟨30 * (a + 1) ^ 4, 4 * e, fun n => ?_⟩
  have h0 : (C n).size + 1 ≤ (a + 1) * (n + 1) ^ e := by
    have h1 := hbd n
    have hpow : 1 ≤ (n + 1) ^ e := Nat.one_le_pow e _ (by omega)
    nlinarith
  have h4 : ((C n).size + 1) ^ 4 ≤ ((a + 1) * (n + 1) ^ e) ^ 4 := Nat.pow_le_pow_left h0 4
  have heq : ((a + 1) * (n + 1) ^ e) ^ 4 = (a + 1) ^ 4 * (n + 1) ^ (4 * e) := by
    rw [mul_pow, ← pow_mul, mul_comm e 4]
  rw [heq] at h4
  exact (hCsp_ed n).trans (by nlinarith)

end

end Papers.lipics_icalp_2019_78
