module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AR. Murugan, J. Dianavinnarasi, C. Ganesa
   Moorthy, "Statistical convergence of nets through directed sets", arXiv:1907.00777,
   https://arxiv.org/abs/1907.00777, DOI: https://doi.org/10.32323/ujma.539127. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.BoundedNetSpace
public import Papers.arxiv_1907_00777.Density

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# Statement Discrepancies and Repaired Formulations (`main.tex`)

Formal refutations and repaired statements for the two mathematical discrepancies in the compiled
text of AR. Murugan, J. Dianavinnarasi, and C. Ganesa Moorthy, *Statistical convergence of nets
through directed sets* (`arXiv:1907.00777`), verified under standard Lean axioms.

## Discrepancies covered

1. **Example 2.7 (`main.tex:175–177`, divisibility order `DivPNat = (ℕ+, ∣)`)**:
   - `erratum_ex27_dm_formula_false`: refutes `D_m = {1, k, 2k, ..., k^i}` and `A ∩ D_m = {1}`
     for `m = k^i` (`i > 1`) via `k = 6, i = 2, m = 36`.
   - `erratum_ex27_density_exists_zero`, `erratum_ex27_upper_density_zero`,
     `erratum_ex27_upper_density_ne_one`, `erratum_ex27_density_exists`: proves `(Set.Ici k)ᶜ`
     has asymptotic density `0` and `upperDensity = 0 ≠ 1` in `DivPNat`.
   - `erratum_ex27_usual_order_empirical_one`, `erratum_ex27_usual_order_cofinal_one`: explains
     `l. 176` (`empiricalDensity = 1` when `(k.val : ℕ) ∤ (m.val : ℕ)`, cofinal in usual `ℕ+`).
   - `erratum_ex27_k_one_set_empty`: proves `{n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} = ∅`
     (density `0 ≠ 1`), unlike `({⟨1⟩} : Set DivPNat)ᶜ` (density `1`).

2. **Section 5 (`main.tex:364–366`, reciprocal gauge neighborhood claim)**:
   - `erratum_sec5_not_nhds_zero`, `erratum_sec5_not_local_base`,
     `erratum_sec5_recip_lt_one_mem_iff`, `erratum_sec5_recip_lt_one_iff`: proves `N_U ∉ 𝓝 0`
     (since `p_U(0) = ⊤`), `{N_U}` is not a basis at `0`, and `N_U = {x | 1 < q_U(x)}`.
   - `erratum_sec5_real_witness`, `erratum_sec5_real_witness_not_balanced`: concrete witness on
     `D = ℕ+`, `X = ℝ`, `U = Metric.ball 0 1` (also showing `N_U` is not balanced).
   - `erratum_sec5_corrected_basis`: verifies `{x | 1 < netRecipGauge 𝕜 D X U x}` equals
     `{x | netGauge 𝕜 D X U x < 1}` and forms a neighborhood basis at `0`.
-/

public section

open Filter PaperLib.Order Set
open scoped Pointwise Topology ENNReal PaperLib.Order

namespace Papers.arxiv_1907_00777

/-! ### Erratum 1: Example 2.7 (`main.tex:175–177`, divisibility order `DivPNat`) -/

section ErratumExample27

/-- Refutation of the `D_m` and `A ∩ D_m` formulas in Example 2.7 (`main.tex:177`) for `m = k^i`
(`i > 1`): at `k = 6`, `i = 2`, `m = 36`, the element `2` divides `36` (`⟨2⟩ ∈ D_36`) without
being `1` or divisible by `6` (`⟨2⟩ ∈ A ∩ D_36`, so `A ∩ D_36 ≠ {1}`), while `24 = 4 * 6 ≤ 36`
fails to divide `36` (`⟨24⟩ ∉ D_36`), refuting `D_36 = {1, 6, 12, ..., 36}`. -/
theorem erratum_ex27_dm_formula_false :
    ((⟨36⟩ : DivPNat).val : ℕ) = ((⟨6⟩ : DivPNat).val : ℕ) ^ 2 ∧
      (⟨2⟩ : DivPNat) ∈ Set.Iic (⟨36⟩ : DivPNat) ∧
      (⟨2⟩ : DivPNat) ∈ (Set.Ici (⟨6⟩ : DivPNat))ᶜ ∧
      (⟨2⟩ : DivPNat) ≠ (⟨1⟩ : DivPNat) ∧
      (Set.Ici (⟨6⟩ : DivPNat))ᶜ ∩ Set.Iic (⟨36⟩ : DivPNat) ≠ {⟨1⟩} ∧
      (¬ (6 ∣ 2) ∧ (2 : ℕ) ≠ 1) ∧
      (24 = 4 * 6 ∧ 24 ≤ 36 ∧ (⟨24⟩ : DivPNat) ∉ Set.Iic (⟨36⟩ : DivPNat)) ∧
      Set.Iic (⟨36⟩ : DivPNat) ≠
        {d : DivPNat | d = ⟨1⟩ ∨ (6 ∣ (d.val : ℕ) ∧ (d.val : ℕ) ≤ 36)} := by
  have h2_mem_Iic : (⟨2⟩ : DivPNat) ∈ Set.Iic (⟨36⟩ : DivPNat) := by
    simp only [Set.mem_Iic, DivPNat.le_iff]; decide
  have h2_mem_compl : (⟨2⟩ : DivPNat) ∈ (Set.Ici (⟨6⟩ : DivPNat))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_Ici, DivPNat.le_iff]; decide
  have h2_ne_1 : (⟨2⟩ : DivPNat) ≠ (⟨1⟩ : DivPNat) := fun h ↦ by
    have hv := congrArg (fun x : DivPNat ↦ (x.val : ℕ)) h; norm_num at hv
  have h24_not_mem : (⟨24⟩ : DivPNat) ∉ Set.Iic (⟨36⟩ : DivPNat) := by
    simp only [Set.mem_Iic, DivPNat.le_iff]; decide
  refine ⟨by decide, h2_mem_Iic, h2_mem_compl, h2_ne_1, ?_, by decide,
    ⟨by norm_num, by norm_num, h24_not_mem⟩, ?_⟩
  · intro heq
    exact h2_ne_1 <| Set.mem_singleton_iff.mp <| heq ▸ ⟨h2_mem_compl, h2_mem_Iic⟩
  · intro heq
    have hmem : (⟨2⟩ : DivPNat) ∈
        {d : DivPNat | d = ⟨1⟩ ∨ (6 ∣ (d.val : ℕ) ∧ (d.val : ℕ) ≤ 36)} := heq ▸ h2_mem_Iic
    rcases hmem with h1 | ⟨h6, _⟩
    · exact h2_ne_1 h1
    · revert h6; decide

/-- For every `k : DivPNat`, the complement `A = (Set.Ici k)ᶜ = {n ∈ ℕ+ | ¬ k ∣ n}` has
asymptotic density `0` in `DivPNat = (ℕ+, ∣)` (refuting the nonexistence claim on `l. 177`). -/
theorem erratum_ex27_density_exists_zero (k : DivPNat) :
    HasDensity DivPNat (Set.Ici k)ᶜ 0 := by
  simpa only [sub_self] using (divPNat_hasDensity_Ici_one k).compl

/-- For every `k : DivPNat`, the upper asymptotic density of `(Set.Ici k)ᶜ` along `DivPNat` is
`0`, refuting the paper's claim `limsup = 1` on `l. 176`. -/
theorem erratum_ex27_upper_density_zero (k : DivPNat) :
    upperDensity DivPNat (Set.Ici k)ᶜ = 0 :=
  ((hasAsymptoticDensity_iff_lower_eq_upper (Set.Ici k)ᶜ 0).mp
    (erratum_ex27_density_exists_zero k)).2

/-- For every `k : DivPNat`, `upperDensity DivPNat (Set.Ici k)ᶜ ≠ 1`, directly contradicting
`main.tex:176`. -/
theorem erratum_ex27_upper_density_ne_one (k : DivPNat) :
    upperDensity DivPNat (Set.Ici k)ᶜ ≠ 1 := by
  rw [erratum_ex27_upper_density_zero k]
  norm_num

/-- Refutation of "`δ(A; N)` does not exist" in `main.tex:177`: `(Set.Ici k)ᶜ` admits an
asymptotic density in `DivPNat` (namely `0`). On `l. 176`, the paper mistakenly took `m → ∞`
along the usual order `≤` on `ℕ+` rather than along `(D, ≤) = DivPNat` from Definition 2.1. -/
theorem erratum_ex27_density_exists (k : DivPNat) :
    ∃ d : ℝ, HasDensity DivPNat (Set.Ici k)ᶜ d :=
  ⟨0, erratum_ex27_density_exists_zero k⟩

/-- Root cause of `main.tex:176`: whenever `(k.val : ℕ) ∤ (m.val : ℕ)`, every divisor `d ≤ m`
in `DivPNat` lies in `(Set.Ici k)ᶜ`, so the empirical density of `(Set.Ici k)ᶜ` at `m` equals `1`.
Taking `m → ∞` along the usual order on `ℕ+` therefore sees `1` cofinally, whereas along
`DivPNat` (`Filter.atTop` for `∣`) the tail `Set.Ici k` consists solely of multiples of `k`. -/
theorem erratum_ex27_usual_order_empirical_one {k m : DivPNat}
    (hndvd : ¬ ((k.val : ℕ) ∣ (m.val : ℕ))) :
    (∀ d ∈ Set.Iic m, d ∈ (Set.Ici k)ᶜ) ∧
      PaperLib.Order.empiricalDensity DivPNat (Set.Ici k)ᶜ m = 1 := by
  have hsub : ∀ d ∈ Set.Iic m, d ∈ (Set.Ici k)ᶜ := by
    intro d hd hkd
    exact hndvd (dvd_trans (DivPNat.le_iff k d |>.mp hkd) (DivPNat.le_iff d m |>.mp hd))
  refine ⟨hsub, ?_⟩
  have hinter : (Set.Ici k)ᶜ ∩ Set.Iic m = Set.Iic m :=
    Set.inter_eq_right.mpr hsub
  rw [PaperLib.Order.empiricalDensity_def, hinter]
  exact div_self (Nat.cast_ne_zero.mpr (PaperLib.Order.ncard_Iic_ne_zero m))

/-- Cofinality contrast between the usual order on `ℕ+` and the divisibility order `DivPNat`:
for `1 < (k.val : ℕ)` and any `N : ℕ+`, there exists `m` with `N ≤ m` in the usual order having
empirical density `1`, yet every `m` on the divisibility tail `Set.Ici k` satisfies
`(k.val : ℕ) ∣ (m.val : ℕ)`. -/
theorem erratum_ex27_usual_order_cofinal_one {k : DivPNat} (hk : 1 < (k.val : ℕ)) (N : ℕ+) :
    (∃ m : DivPNat, (N : ℕ) ≤ (m.val : ℕ) ∧
        PaperLib.Order.empiricalDensity DivPNat (Set.Ici k)ᶜ m = 1) ∧
      (∀ m ∈ Set.Ici k, (k.val : ℕ) ∣ (m.val : ℕ)) := by
  refine ⟨?_, fun m hm ↦ hm⟩
  let mval : ℕ := (N : ℕ) * (k.val : ℕ) + 1
  have hmpos : 0 < mval := Nat.succ_pos _
  let m : DivPNat := ⟨⟨mval, hmpos⟩⟩
  have hndvd : ¬ ((k.val : ℕ) ∣ (m.val : ℕ)) := by
    intro hdvd
    have h1 : (k.val : ℕ) ∣ 1 := (Nat.dvd_add_right (dvd_mul_left _ _)).mp hdvd
    have hle : (k.val : ℕ) ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one h1
    omega
  have hNle : (N : ℕ) ≤ (m.val : ℕ) :=
    (Nat.le_mul_of_pos_right _ k.val.pos).trans (Nat.le_succ _)
  exact ⟨m, hNle, (erratum_ex27_usual_order_empirical_one hndvd).2⟩

/-- Refutation of the `k = 1` claim in `main.tex:177`: in `DivPNat = (ℕ+, ∣)`, `1 ≤ n` for all
`n`, so `{n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} = ∅` (NOT `ℕ+ \ {1}`) and has density `0 ≠ 1`,
whereas `({⟨1⟩} : Set DivPNat)ᶜ` has density `1`. -/
theorem erratum_ex27_k_one_set_empty :
    {n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} = ∅ ∧
      {n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} ≠ ({⟨1⟩} : Set DivPNat)ᶜ ∧
      HasDensity DivPNat {n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} 0 ∧
      ¬ HasDensity DivPNat {n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} 1 ∧
      HasDensity DivPNat ({⟨1⟩} : Set DivPNat)ᶜ 1 := by
  have hempty : {n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, DivPNat.le_iff, PNat.val_ofNat, one_dvd, not_true_eq_false,
      Set.mem_empty_iff_false]
  have hne : {n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} ≠ ({⟨1⟩} : Set DivPNat)ᶜ := by
    rw [hempty]
    intro h
    have h2 : (⟨2⟩ : DivPNat) ∈ ({⟨1⟩} : Set DivPNat)ᶜ := by
      intro hmem
      have hv := congrArg (fun x : DivPNat ↦ (x.val : ℕ)) (Set.mem_singleton_iff.mp hmem)
      norm_num at hv
    rw [← h] at h2
    exact h2
  have hd0 : HasDensity DivPNat {n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} 0 := by
    rw [hempty]
    exact hasDensity_empty DivPNat
  have hd_not1 : ¬ HasDensity DivPNat {n : DivPNat | ¬ ((⟨1⟩ : DivPNat) ≤ n)} 1 := by
    intro hd1
    have h01 : (0 : ℝ) = 1 := hd0.unique hd1
    norm_num at h01
  exact ⟨hempty, hne, hd0, hd_not1, divPNat_hasDensity_compl_one⟩

end ErratumExample27

/-! ### Erratum 2: Section 5 (`main.tex:364–366`, reciprocal gauge `N_U`) -/

section ErratumSection5

/-- Refutation of `main.tex:364–366`: for every scalar field `𝕜` (`ℝ` or `ℂ`), indexing type `D`,
topological vector space `X`, and balanced neighborhood `U ∈ 𝓝 0`, `netRecipGauge 𝕜 D X U 0 = ⊤`,
so `0 ∉ {x | netRecipGauge 𝕜 D X U x < 1}` and `{x | netRecipGauge 𝕜 D X U x < 1} ∉ 𝓝 0`. -/
theorem erratum_sec5_not_nhds_zero (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) :
    PaperLib.UniformFun.netRecipGauge 𝕜 D X U 0 = ⊤ ∧
      (0 : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X) ∉
        {x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X |
          PaperLib.UniformFun.netRecipGauge 𝕜 D X U x < 1} ∧
      {x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X |
          PaperLib.UniformFun.netRecipGauge 𝕜 D X U x < 1} ∉
        𝓝 (0 : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X) :=
  PaperLib.UniformFun.not_mem_netRecipGauge_lt_one_zero hU hUbal

/-- Direct consequence of `erratum_sec5_not_nhds_zero`: the family of sublevel sets
`{x | netRecipGauge 𝕜 D X U x < 1}` indexed by balanced `U ∈ 𝓝 0` cannot form a neighborhood
basis at `0` in `PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X`. -/
theorem erratum_sec5_not_local_base (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X] :
    ¬ (𝓝 (0 : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U)
      (fun U ↦ {x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X |
        PaperLib.UniformFun.netRecipGauge 𝕜 D X U x < 1}) := by
  intro hbasis
  have huniv : Set.univ ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 (Set.univ : Set X) :=
    ⟨Filter.univ_mem, fun _ _ ↦ Set.subset_univ _⟩
  have hmem := hbasis.mem_of_mem huniv
  exact (erratum_sec5_not_nhds_zero 𝕜 D X huniv.1 huniv.2).2.2 hmem

/-- Pointwise equivalence behind `erratum_sec5_recip_lt_one_iff`: for balanced `U ∈ 𝓝 0`,
`netRecipGauge 𝕜 D X U x < 1` if and only if `1 < netGauge 𝕜 D X U x`. -/
theorem erratum_sec5_recip_lt_one_mem_iff {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U)
    (x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X) :
    PaperLib.UniformFun.netRecipGauge 𝕜 D X U x < 1 ↔
      1 < PaperLib.UniformFun.netGauge 𝕜 D X U x := by
  rw [PaperLib.UniformFun.netRecipGauge_eq_inv hU hUbal]
  have hinv : (ENNReal.ofReal (PaperLib.UniformFun.netGauge 𝕜 D X U x))⁻¹ < 1 ↔
      1 < ENNReal.ofReal (PaperLib.UniformFun.netGauge 𝕜 D X U x) := by
    simpa only [inv_one] using
      (ENNReal.inv_lt_iff_inv_lt
        (a := ENNReal.ofReal (PaperLib.UniformFun.netGauge 𝕜 D X U x)) (b := 1))
  rw [hinv]
  constructor
  · intro h; by_contra! hle
    exact not_lt_of_ge (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hle) h
  · intro h
    exact ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans h)).mpr h

/-- Exact algebraic diagnosis of `main.tex:364`: whenever `U ∈ 𝓝 0` is balanced, the paper's set
`{x | netRecipGauge 𝕜 D X U x < 1}` equals `{x | 1 < netGauge 𝕜 D X U x}` (the exterior of the
closed unit Minkowski ball), explaining why reversing `< 1` to `1 <` repairs Section 5. -/
theorem erratum_sec5_recip_lt_one_iff {𝕜 D X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) :
    {x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X |
        PaperLib.UniformFun.netRecipGauge 𝕜 D X U x < 1} =
      {x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X |
        1 < PaperLib.UniformFun.netGauge 𝕜 D X U x} := by
  ext x
  exact erratum_sec5_recip_lt_one_mem_iff hU hUbal x

/-- Concrete real witness for Erratum 2 on `D = ℕ+`, `X = ℝ`, `U = Metric.ball (0 : ℝ) 1`:
`Metric.ball 0 1` is a balanced neighborhood of `0` in `ℝ`, yet `netRecipGauge ... 0 = ⊤`, `0`
is outside `{x | netRecipGauge ... x < 1}`, and that set is not in `𝓝 0`. -/
theorem erratum_sec5_real_witness :
    (Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) ∧ Balanced ℝ (Metric.ball (0 : ℝ) 1)) ∧
      PaperLib.UniformFun.netRecipGauge ℝ ℕ+ ℝ (Metric.ball (0 : ℝ) 1) 0 = ⊤ ∧
      (0 : PaperLib.UniformFun.boundedNetSubmodule ℝ ℕ+ ℝ) ∉
        {x : PaperLib.UniformFun.boundedNetSubmodule ℝ ℕ+ ℝ |
          PaperLib.UniformFun.netRecipGauge ℝ ℕ+ ℝ (Metric.ball (0 : ℝ) 1) x < 1} ∧
      {x : PaperLib.UniformFun.boundedNetSubmodule ℝ ℕ+ ℝ |
          PaperLib.UniformFun.netRecipGauge ℝ ℕ+ ℝ (Metric.ball (0 : ℝ) 1) x < 1} ∉
        𝓝 (0 : PaperLib.UniformFun.boundedNetSubmodule ℝ ℕ+ ℝ) := by
  have hU : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  have hbal : Balanced ℝ (Metric.ball (0 : ℝ) 1) := by
    intro a ha y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc ‖a • z‖ = ‖a‖ * ‖z‖ := norm_smul a z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz
  exact ⟨⟨hU, hbal⟩, erratum_sec5_not_nhds_zero ℝ ℕ+ ℝ hU hbal⟩

/-- Additional concrete witness on `D = ℕ+`, `X = ℝ`, `U = Metric.ball 0 1`: the constant net
`x₂ = (2)` belongs to `{x | netRecipGauge ... x < 1}`, while its scaled half `(1 / 2) • x₂ = (1)`
does not, showing the paper's `N_U` is nonempty yet fails to be balanced. -/
theorem erratum_sec5_real_witness_not_balanced :
    ∃ x₂ : PaperLib.UniformFun.boundedNetSubmodule ℝ ℕ+ ℝ,
      PaperLib.UniformFun.netRecipGauge ℝ ℕ+ ℝ (Metric.ball (0 : ℝ) 1) x₂ < 1 ∧
        ¬ (PaperLib.UniformFun.netRecipGauge ℝ ℕ+ ℝ
          (Metric.ball (0 : ℝ) 1) ((2⁻¹ : ℝ) • x₂) < 1) := by
  have hU : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  have hbal := (erratum_sec5_real_witness).1.2
  have hbdd2 : Bornology.IsVonNBounded ℝ
      (Set.range (UniformFun.toFun (UniformFun.ofFun fun _ : ℕ+ ↦ (2 : ℝ)))) :=
    (Bornology.isVonNBounded_singleton (2 : ℝ)).subset fun _ ⟨_, h⟩ ↦ h ▸ Set.mem_singleton 2
  let x₂ : PaperLib.UniformFun.boundedNetSubmodule ℝ ℕ+ ℝ :=
    ⟨UniformFun.ofFun fun _ : ℕ+ ↦ (2 : ℝ), hbdd2⟩
  refine ⟨x₂, ?_, ?_⟩
  · rw [erratum_sec5_recip_lt_one_mem_iff hU hbal]
    have hne : {r : ℝ | 0 < r ∧ ∀ α : ℕ+,
        UniformFun.toFun (x₂ : UniformFun ℕ+ ℝ) α ∈ (r : ℝ) • Metric.ball (0 : ℝ) 1}.Nonempty :=
      ⟨3, by norm_num, fun _ ↦ Set.mem_smul_set.mpr ⟨(2 / 3 : ℝ), by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]; norm_num,
        by simp [x₂, smul_eq_mul]; norm_num⟩⟩
    have hle : 2 ≤ PaperLib.UniformFun.netGauge ℝ ℕ+ ℝ (Metric.ball (0 : ℝ) 1) x₂ := by
      rw [PaperLib.UniformFun.netGauge_def]
      refine le_csInf hne fun r ⟨hr, hr_mem⟩ ↦ ?_
      obtain ⟨w, hw, hwr⟩ := Set.mem_smul_set.mp (hr_mem 1)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
      have h2eq : (2 : ℝ) = r * w := by simpa [x₂, smul_eq_mul] using hwr.symm
      have hlt_r : (2 : ℝ) < r := by
        calc (2 : ℝ) = |r * w| := by rw [← h2eq]; norm_num
          _ = r * |w| := by rw [abs_mul, abs_of_pos hr]
          _ < r * 1 := mul_lt_mul_of_pos_left hw hr
          _ = r := mul_one r
      exact hlt_r.le
    linarith
  · rw [erratum_sec5_recip_lt_one_mem_iff hU hbal]
    push Not
    rw [PaperLib.UniformFun.netGauge_def]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : (1 + ε) ∈ {r : ℝ | 0 < r ∧ ∀ α : ℕ+,
        UniformFun.toFun (((2⁻¹ : ℝ) • x₂ :
          PaperLib.UniformFun.boundedNetSubmodule ℝ ℕ+ ℝ) :
          UniformFun ℕ+ ℝ) α ∈ (r : ℝ) • Metric.ball (0 : ℝ) 1} := by
      refine ⟨by linarith, fun _ ↦ Set.mem_smul_set.mpr ⟨(1 + ε)⁻¹, ?_, ?_⟩⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (by linarith))]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      · change (1 + ε) * (1 + ε)⁻¹ = (2⁻¹ : ℝ) * 2
        rw [mul_inv_cancel₀ (by linarith)]
        norm_num
    exact csInf_le ⟨0, fun r hr ↦ hr.1.le⟩ hmem

/-- Repaired statement for Section 5 (`main.tex:364–366`): for every balanced neighborhood `U` of
`0` in `X`, the superlevel set `{x | 1 < netRecipGauge 𝕜 D X U x}` equals
`{x | netGauge 𝕜 D X U x < 1}` and does form a neighborhood basis at `0` in
`PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X`. -/
theorem erratum_sec5_corrected_basis (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X] :
    (∀ {U : Set X}, U ∈ 𝓝 (0 : X) → Balanced 𝕜 U →
      {x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X |
          (1 : ℝ≥0∞) < PaperLib.UniformFun.netRecipGauge 𝕜 D X U x} =
        {x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X |
          PaperLib.UniformFun.netGauge 𝕜 D X U x < 1}) ∧
      (𝓝 (0 : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X)).HasBasis
        (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U)
        (fun U ↦ {x : PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X |
          (1 : ℝ≥0∞) < PaperLib.UniformFun.netRecipGauge 𝕜 D X U x}) :=
  ⟨fun hU hUbal ↦ (PaperLib.UniformFun.netGauge_lt_one_eq_netRecipGauge hU hUbal).symm,
    PaperLib.UniformFun.boundedNetSubmodule.hasBasis_nhds_zero_netRecipGauge 𝕜 D X⟩

end ErratumSection5

end Papers.arxiv_1907_00777
