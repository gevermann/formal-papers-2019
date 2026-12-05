module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Stefanie Jegelka, "Optimal
   approximation for unconstrained non-submodular minimization", arXiv:1905.12145 (v4),
   https://arxiv.org/abs/1905.12145. Original paper copyright (c) 2019-2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.HiddenSubgroup
public import PaperLib.Probability.Concentration.Serfling
public import Papers.arxiv_1905_12145.Decomposition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Information-Theoretic Inapproximability in the Value-Oracle Model

Section 3.4 (`algorithm.tex:232-270`) and Appendix B.4 (`appendix.tex:149-192`) of El Halabi &
Jegelka (`arXiv:1905.12145 (v4)`), under standard Lean axioms, using canonical
`QueryComplexity.OracleAlg` value-oracle decision trees.

## Main declarations

* `oracleAlg_run_eq_of_zero`: zero-oracle transcript agreement for `QueryComplexity.OracleAlg`
  over queried subsets `alg.queriedFinset 0` and final output `alg.run 0`.
* `hardInstanceH`, `hardInstanceG`, `hardInstanceF`, `hardInstance_decomposition`: hard family
  `H_C = F_C - G_C` (`V^- = ∅`, minima `C`, `Cᶜ`).
* `them_lowerbd_unscaled_sign_error`, `them_lowerbd_unscaled_sign_error_fin4`: refutation of
  `v_neg = 2 * α * δ / (2 - d)` (and `Fin 4` witness).
* `serfling_balance_tail_uniformOn`, `uniformOn_zeroOracle_balanced_ge`,
  `them_lowerbd_det_uniformOn`, `them_lowerbd_repaired`, `them_lowerbd_exp_queries`,
  `them_lowerbd_repaired_witness_fin32`: Serfling tail and repaired deterministic/randomized
  lower bounds.

## Source correspondence

* `algorithm.tex:244-246`, `appendix.tex:166-190`: `QueryComplexity.OracleAlg`,
  `QueryComplexity.OracleAlg.HasQueryBound`, `oracleAlg_run_eq_of_zero`.
* `algorithm.tex:244-260`, Appendix B.4 (`appendix.tex:151-192`), Theorem 2: `hardInstanceH`,
  `hardInstance_decomposition`, `serfling_balance_tail_uniformOn`,
  `them_lowerbd_unscaled_sign_error`, `them_lowerbd_det_uniformOn`, `them_lowerbd_repaired`,
  `them_lowerbd_exp_queries`.
-/

public section

namespace Papers.arxiv_1905_12145

universe u v

open scoped BigOperators
open QueryComplexity

section ValueOracleModel

/-- If `H` vanishes on `alg.queriedFinset 0` and at the constant-zero output `alg.run 0`, then
`alg.run H = alg.run 0` and `H (alg.run H) = 0`. -/
theorem oracleAlg_run_eq_of_zero {V : Type u} [DecidableEq V]
    (alg : OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V)) {H : Finset V → ℝ}
    (hzero : ∀ S ∈ insert (alg.run (0 : Finset V → ℝ)) (alg.queriedFinset 0), H S = 0) :
    alg.run H = alg.run 0 ∧ H (alg.run H) = 0 := by
  have hrun : alg.run H = alg.run (0 : Finset V → ℝ) :=
    (alg.run_eq_of_eqOn_queriedFinset (f₁ := (0 : Finset V → ℝ)) (f₂ := H) fun S hS ↦
      (hzero S (Finset.mem_insert_of_mem hS)).symm).symm
  exact ⟨hrun, hrun ▸ hzero (alg.run 0) (Finset.mem_insert_self _ _)⟩

end ValueOracleModel

section HardFamily

/-- Partition-balance hard function `H_C(S)` taking value `0` on `ε`-balanced sets and `v_neg`
outside the balanced strip. -/
noncomputable def hardInstanceH {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (ε v_neg : ℝ) (S : Finset V) : ℝ :=
  if |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)| ≤ ε * (Fintype.card V : ℝ) then 0 else v_neg

theorem hardInstanceH_def {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) (ε v_neg : ℝ) :
    hardInstanceH C ε v_neg = fun S ↦
      if |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)| ≤ ε * (Fintype.card V : ℝ) then 0
      else v_neg := by rfl

@[simp] theorem hardInstanceH_apply {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (ε v_neg : ℝ) (S : Finset V) : hardInstanceH C ε v_neg S =
      if |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)| ≤ ε * (Fintype.card V : ℝ) then 0
      else v_neg := by rfl

/-- Evaluation of `hardInstanceH` on a balanced subset. -/
theorem hardInstanceH_eq_zero_of_le {V : Type*} [Fintype V] [DecidableEq V] {C S : Finset V}
    {ε v_neg : ℝ}
    (hbal : |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)| ≤ ε * (Fintype.card V : ℝ)) :
    hardInstanceH C ε v_neg S = 0 := by simp only [hardInstanceH_apply, hbal, ↓reduceIte]

/-- Evaluation of `hardInstanceH` on an unbalanced subset. -/
theorem hardInstanceH_eq_of_lt {V : Type*} [Fintype V] [DecidableEq V] {C S : Finset V}
    {ε v_neg : ℝ}
    (hunbal : ε * (Fintype.card V : ℝ) < |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)|) :
    hardInstanceH C ε v_neg S = v_neg := by
  simp only [hardInstanceH_apply, not_le_of_gt hunbal, ↓reduceIte]

/-- When `0 ≤ ε`, `hardInstanceH` is normalized at `∅`. -/
theorem hardInstanceH_empty {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    {ε : ℝ} (hε : 0 ≤ ε) (v_neg : ℝ) : hardInstanceH C ε v_neg ∅ = 0 :=
  hardInstanceH_eq_zero_of_le <| by simpa using mul_nonneg hε (Nat.cast_nonneg (Fintype.card V))

/-- When `v_neg ≤ 0`, every value of `hardInstanceH` lies in `[v_neg, 0]`. -/
theorem hardInstanceH_bounds {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (ε : ℝ) {v_neg : ℝ} (hv : v_neg ≤ 0) (S : Finset V) :
    v_neg ≤ hardInstanceH C ε v_neg S ∧ hardInstanceH C ε v_neg S ≤ 0 := by
  rw [hardInstanceH_apply]; split_ifs <;> [exact ⟨hv, le_rfl⟩; exact ⟨le_rfl, hv⟩]

/-- Auxiliary strictly `α`-weakly DR-submodular, `(α, β)`-weakly DR-modular base function `G'`:
cardinality when `α < 1`, and `canonQuadraticMod V β` when `α = 1`. -/
noncomputable def hardInstanceAuxG (V : Type*) [Fintype V] (α β : ℝ) (S : Finset V) : ℝ :=
  if α < 1 then (S.card : ℝ) else canonQuadraticMod V β S

theorem hardInstanceAuxG_def (V : Type*) [Fintype V] (α β : ℝ) : hardInstanceAuxG V α β =
    fun S ↦ if α < 1 then (S.card : ℝ) else canonQuadraticMod V β S := by rfl

@[simp] theorem hardInstanceAuxG_apply (V : Type*) [Fintype V] (α β : ℝ) (S : Finset V) :
    hardInstanceAuxG V α β S = if α < 1 then (S.card : ℝ) else canonQuadraticMod V β S := by rfl

/-- Strict `α`-weak DR-submodularity violation gap `ε_{G'}` of `hardInstanceAuxG`. -/
noncomputable def hardInstanceAuxGap (V : Type*) [Fintype V] (α β : ℝ) : ℝ :=
  if α < 1 then 1 - α else (1 - β) / ((Fintype.card V : ℝ) - 1)

theorem hardInstanceAuxGap_def (V : Type*) [Fintype V] (α β : ℝ) : hardInstanceAuxGap V α β =
    if α < 1 then 1 - α else (1 - β) / ((Fintype.card V : ℝ) - 1) := by rfl

/-- Scaling factor `(1 + α) * η / ε_{G'}` used in the decomposition of `hardInstanceH`. -/
noncomputable def hardInstanceScale (V : Type*) [Fintype V] (α β η : ℝ) : ℝ :=
  (1 + α) * η / hardInstanceAuxGap V α β

theorem hardInstanceScale_def (V : Type*) [Fintype V] (α β η : ℝ) :
    hardInstanceScale V α β η = (1 + α) * η / hardInstanceAuxGap V α β := by rfl

/-- Scaled `(α, β)`-weakly DR-modular component `G_C` in the decomposition of `hardInstanceH`. -/
noncomputable def hardInstanceG (V : Type*) [Fintype V] (α β η : ℝ) (S : Finset V) : ℝ :=
  hardInstanceScale V α β η * hardInstanceAuxG V α β S

theorem hardInstanceG_def (V : Type*) [Fintype V] (α β η : ℝ) : hardInstanceG V α β η =
    fun S ↦ hardInstanceScale V α β η * hardInstanceAuxG V α β S := by rfl

theorem hardInstanceG_apply (V : Type*) [Fintype V] (α β η : ℝ) (S : Finset V) :
    hardInstanceG V α β η S = hardInstanceScale V α β η * hardInstanceAuxG V α β S := by rfl

/-- Non-decreasing `α`-weakly DR-submodular component `F_C = H_C + G_C` in the decomposition of
`hardInstanceH`. -/
noncomputable def hardInstanceF {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (ε α β η : ℝ) (S : Finset V) : ℝ :=
  hardInstanceH C ε (-η) S + hardInstanceG V α β η S

theorem hardInstanceF_def {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (ε α β η : ℝ) : hardInstanceF C ε α β η =
      fun S ↦ hardInstanceH C ε (-η) S + hardInstanceG V α β η S := by rfl

theorem hardInstanceF_apply {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (ε α β η : ℝ) (S : Finset V) :
    hardInstanceF C ε α β η S = hardInstanceH C ε (-η) S + hardInstanceG V α β η S := by rfl

private lemma hardInstanceAuxGap_pos {V : Type*} [Fintype V] (hd : 2 ≤ Fintype.card V)
    {α β : ℝ} (hα1 : α ≤ 1) (hαβ : α * β < 1) : 0 < hardInstanceAuxGap V α β := by
  rw [hardInstanceAuxGap_def]; split_ifs with hαlt
  · linarith
  · have : α = 1 := le_antisymm hα1 (not_lt.mp hαlt); subst this
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hd
    exact div_pos (sub_pos.mpr (by linarith)) (by linarith)

private lemma hardInstanceAuxG_props {V : Type*} [Fintype V] [DecidableEq V]
    (hd : 2 ≤ Fintype.card V) {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hαβ : α * β < 1) :
    hardInstanceAuxG V α β ∅ = 0 ∧ Monotone (hardInstanceAuxG V α β) ∧
    IsWeaklyDRModular (hardInstanceAuxG V α β) α β ∧
    ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊂ B → i ∉ B → hardInstanceAuxGap V α β ≤
      marginalReturn (hardInstanceAuxG V α β) i A -
        α * marginalReturn (hardInstanceAuxG V α β) i B := by
  by_cases hαlt : α < 1
  · have haux : hardInstanceAuxG V α β = fun S ↦ ∑ _j ∈ S, (1 : ℝ) := by ext S; simp [hαlt]
    have hmono : Monotone (hardInstanceAuxG V α β) := by
      rw [haux]
      exact fun _ _ hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ zero_le_one
    have h11 := isWeaklyDRModular_finsetSum (fun _ : V ↦ (1 : ℝ))
    have hmod : IsWeaklyDRModular (hardInstanceAuxG V α β) α β := by
      rw [haux]
      exact isWeaklyDRModular_iff.mpr
        ⟨h11.submodular.mono_param_of_monotone (by rwa [← haux]) hα0 hα1,
         h11.supermodular.mono_param_of_monotone (by rwa [← haux]) hβ0 hβ1⟩
    refine ⟨by simp, hmono, hmod, fun A B i hAB hiB ↦ ?_⟩
    rw [haux, marginalReturn_finsetSum_of_notMem _ (fun h ↦ hiB (hAB.subset h)),
      marginalReturn_finsetSum_of_notMem _ hiB, hardInstanceAuxGap_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hαlt h)]; linarith
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.mp hαlt); subst hα_eq
    have hprops := canonQuadraticMod_properties (V := V) hd hβ0 (by linarith)
    have haux : hardInstanceAuxG V 1 β = canonQuadraticMod V β := by ext S; simp
    refine ⟨by rw [haux]; exact hprops.1, by rw [haux]; exact hprops.2.1,
      by rw [haux]; exact hprops.2.2.1, fun A B i hAB hiB ↦ ?_⟩
    rw [haux, hardInstanceAuxGap_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
      show (1 - β) / ((Fintype.card V : ℝ) - 1) =
        -((β - 1) / ((Fintype.card V : ℝ) - 1)) by ring, one_mul]
    exact hprops.2.2.2.2.2 hAB hiB

private lemma erase_inter_sdiff_diff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hd : Fintype.card V = 2 * m) {C : Finset V}
    (hC : C ∈ (Finset.univ : Finset V).powersetCard m) (i : V) :
    |(((Finset.univ.erase i ∩ C).card : ℝ) - ((Finset.univ.erase i \ C).card : ℝ))| = 1 := by
  have hCcard : C.card = m := (Finset.mem_powersetCard.mp hC).2
  have hCc_card : Cᶜ.card = m := by rw [Finset.card_compl, hd, hCcard]; omega
  have hm1 : 1 ≤ m := by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega
  rw [show Finset.univ.erase i ∩ C = C.erase i by ext x; simp,
    show Finset.univ.erase i \ C = Cᶜ.erase i by ext x; simp [Finset.mem_compl]]
  by_cases hi : i ∈ C
  · rw [Finset.card_erase_of_mem hi, Finset.erase_eq_self.mpr (Finset.notMem_compl.mpr hi),
      hCcard, hCc_card, Nat.cast_sub hm1]; norm_num
  · rw [Finset.erase_eq_self.mpr hi, Finset.card_erase_of_mem (Finset.mem_compl.mpr hi),
      hCcard, hCc_card, Nat.cast_sub hm1]; norm_num

/-- Decomposition and optimality properties of the balanced-partition hard family `hardInstanceH`:
`H_C = F_C - G_C` with `F_C` normalized monotone `α`-weakly DR-submodular, `G_C` normalized
monotone `(α, β)`-weakly DR-modular, zero negative marginal elements at `V \ {i}`, and global
minima at `C` and `Cᶜ` with value `-η`. -/
theorem hardInstance_decomposition {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {C : Finset V} (hC : C ∈ (Finset.univ : Finset V).powersetCard m)
    {ε η α β : ℝ} (hε_lo : 1 / (Fintype.card V : ℝ) ≤ ε) (hε_hi : ε < 1 / 2)
    (hη : 0 < η) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hαβ : α * β < 1) :
    hardInstanceF C ε α β η ∅ = 0 ∧ hardInstanceG V α β η ∅ = 0 ∧
    (hardInstanceH C ε (-η) = fun S ↦ hardInstanceF C ε α β η S - hardInstanceG V α β η S) ∧
    (∀ i : V,
      |(((Finset.univ.erase i ∩ C).card : ℝ) - ((Finset.univ.erase i \ C).card : ℝ))| = 1 ∧
      1 ≤ ε * (Fintype.card V : ℝ) ∧
      hardInstanceH C ε (-η) (Finset.univ.erase i) = 0 ∧
      marginalReturn (hardInstanceH C ε (-η)) i (Finset.univ.erase i) = 0) ∧
    |(((Finset.univ ∩ C).card : ℝ) - ((Finset.univ \ C).card : ℝ))| = 0 ∧
    hardInstanceH C ε (-η) Finset.univ = 0 ∧
    Monotone (hardInstanceF C ε α β η) ∧ IsWeaklyDRSubmodular (hardInstanceF C ε α β η) α ∧
    Monotone (hardInstanceG V α β η) ∧ IsWeaklyDRModular (hardInstanceG V α β η) α β ∧
    hardInstanceH C ε (-η) C = -η ∧ hardInstanceH C ε (-η) Cᶜ = -η ∧
    (∀ S : Finset V, hardInstanceH C ε (-η) C ≤ hardInstanceH C ε (-η) S) ∧
    (∀ S : Finset V, hardInstanceH C ε (-η) Cᶜ ≤ hardInstanceH C ε (-η) S) := by
  have hd_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_le_εd : 1 ≤ ε * (Fintype.card V : ℝ) := (div_le_iff₀ hd_pos).mp hε_lo
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos one_pos hd_pos) hε_lo
  have hG'_props := hardInstanceAuxG_props (V := V) (by omega) hα0 hα1 hβ0 hβ1 hαβ
  have hgap_pos := hardInstanceAuxGap_pos (V := V) (by omega) hα1 hαβ
  have hc_pos : 0 < hardInstanceScale V α β η := by rw [hardInstanceScale_def]; positivity
  have hc_gap : hardInstanceScale V α β η * hardInstanceAuxGap V α β = (1 + α) * η :=
    hardInstanceScale_def V α β η ▸ div_mul_cancel₀ _ hgap_pos.ne'
  have hG0 : hardInstanceG V α β η ∅ = 0 := by rw [hardInstanceG_apply, hG'_props.1, mul_zero]
  have hCcard : C.card = m := (Finset.mem_powersetCard.mp hC).2
  have huniv_diff : |(((Finset.univ ∩ C).card : ℝ) - ((Finset.univ \ C).card : ℝ))| = 0 := by
    rw [Finset.univ_inter, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, hd, hCcard,
      show 2 * m - m = m by omega]; norm_num
  have huniv_val : hardInstanceH C ε (-η) Finset.univ = 0 :=
    hardInstanceH_eq_zero_of_le <| by rw [huniv_diff]; positivity
  have herase_prop : ∀ i : V,
      |(((Finset.univ.erase i ∩ C).card : ℝ) - ((Finset.univ.erase i \ C).card : ℝ))| = 1 ∧
      1 ≤ ε * (Fintype.card V : ℝ) ∧ hardInstanceH C ε (-η) (Finset.univ.erase i) = 0 ∧
      marginalReturn (hardInstanceH C ε (-η)) i (Finset.univ.erase i) = 0 := fun i ↦ by
    have hdiff := erase_inter_sdiff_diff hd hC i
    have hval := hardInstanceH_eq_zero_of_le (ε := ε) (v_neg := -η) (hdiff ▸ h1_le_εd)
    refine ⟨hdiff, h1_le_εd, hval, ?_⟩
    rw [marginalReturn_def, Finset.insert_erase (Finset.mem_univ i), huniv_val, hval, sub_zero]
  have hGmono : Monotone (hardInstanceG V α β η) :=
    fun _ _ hAB ↦ mul_le_mul_of_nonneg_left (hG'_props.2.1 hAB) hc_pos.le
  have hF_ssub : ∀ ⦃A B : Finset V⦄ ⦃i : V⦄, A ⊂ B → i ∉ B →
      α * marginalReturn (hardInstanceF C ε α β η) i B ≤
        marginalReturn (hardInstanceF C ε α β η) i A := fun A B i hAB hiB ↦ by
    have hH := hardInstanceH_bounds C ε (v_neg := -η) (by linarith)
    have hscale := hc_gap ▸ mul_le_mul_of_nonneg_left (hG'_props.2.2.2 hAB hiB) hc_pos.le
    have hmG (S : Finset V) : marginalReturn (hardInstanceG V α β η) i S =
        hardInstanceScale V α β η * marginalReturn (hardInstanceAuxG V α β) i S := by
      simp only [hardInstanceG_def, marginalReturn_def]; ring
    have hmHA : -η ≤ marginalReturn (hardInstanceH C ε (-η)) i A := by
      rw [marginalReturn_def]; linarith [(hH (insert i A)).1, (hH A).2]
    have hαB := mul_le_mul_of_nonneg_left (by
      rw [marginalReturn_def]; linarith [(hH (insert i B)).2, (hH B).1] :
      marginalReturn (hardInstanceH C ε (-η)) i B ≤ η) hα0.le
    rw [hardInstanceF_def, marginalReturn_add, marginalReturn_add, hmG A, hmG B]
    rw [mul_sub, mul_left_comm (hardInstanceScale V α β η) α] at hscale
    linarith
  have hF_marg_nn : ∀ (S : Finset V) (i : V), i ∉ S →
      0 ≤ marginalReturn (hardInstanceF C ε α β η) i S := fun S i hiS ↦ by
    have huniv_nn : 0 ≤ marginalReturn (hardInstanceF C ε α β η) i (Finset.univ.erase i) := by
      rw [hardInstanceF_def, marginalReturn_add, (herase_prop i).2.2.2, zero_add]
      exact hGmono.marginalReturn_nonneg i (Finset.univ.erase i)
    exact (eq_or_ssubset_of_subset (Finset.subset_erase.mpr ⟨Finset.subset_univ S, hiS⟩)).elim
      (fun h ↦ h ▸ huniv_nn)
      (fun h ↦ by have := hF_ssub h (Finset.notMem_erase i Finset.univ); nlinarith)
  have hεd_lt_m : ε * (Fintype.card V : ℝ) < (m : ℝ) := by
    nlinarith [show (Fintype.card V : ℝ) = 2 * m by exact_mod_cast hd,
      show (0 : ℝ) < m by exact_mod_cast (by omega : 0 < m)]
  have hHC : hardInstanceH C ε (-η) C = -η := hardInstanceH_eq_of_lt <| by
    rw [Finset.inter_self, Finset.sdiff_self, Finset.card_empty, hCcard, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg m)]; exact hεd_lt_m
  have hHCc : hardInstanceH C ε (-η) Cᶜ = -η := hardInstanceH_eq_of_lt <| by
    have hCc_card : Cᶜ.card = m := by rw [Finset.card_compl, hd, hCcard]; omega
    rw [show Cᶜ ∩ C = ∅ by ext x; simp, show Cᶜ \ C = Cᶜ by ext x; simp, Finset.card_empty,
      hCc_card, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
    exact hεd_lt_m
  refine ⟨by rw [hardInstanceF_apply, hardInstanceH_empty C hε_pos.le (-η), hG0, add_zero], hG0,
    by ext S; rw [hardInstanceF_apply]; ring, herase_prop, huniv_diff, huniv_val,
    monotone_iff_marginalReturn_nonneg.mpr hF_marg_nn, isWeaklyDRSubmodular_iff.mpr ⟨hα0,
      fun A B i hAB hiB ↦ (eq_or_ssubset_of_subset hAB).elim
        (fun h ↦ by subst h; exact mul_le_of_le_one_left (hF_marg_nn A i hiB) hα1)
        (fun h ↦ hF_ssub h hiB)⟩,
    hGmono, by simpa [hardInstanceG_def] using hG'_props.2.2.1.smul_pos hc_pos, hHC, hHCc,
    fun S ↦ by rw [hHC]; exact (hardInstanceH_bounds C ε (v_neg := -η) (by linarith) S).1,
    fun S ↦ by rw [hHCc]; exact (hardInstanceH_bounds C ε (v_neg := -η) (by linarith) S).1⟩

private lemma one_sub_factor_lt_one_sub_half_d {V : Type*} [Fintype V] {m : ℕ}
    (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {C : Finset V} (hC : C ∈ (Finset.univ : Finset V).powersetCard m)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α * β < 1) :
    (Fintype.card V : ℝ) / 2 <
      (1 - α * β) * (1 + α) * (hardInstanceAuxG V α β C / hardInstanceAuxGap V α β) := by
  have hCcard : C.card = m := (Finset.mem_powersetCard.mp hC).2
  have hdv : (Fintype.card V : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hd
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  by_cases hαlt : α < 1
  · have hpos : 0 < α * ((1 - β) + (1 - α * β)) := mul_pos hα0 (by linarith)
    have hnum_gt : 1 - α < (1 - α * β) * (1 + α) := by
      linarith [show (1 - α * β) * (1 + α) - (1 - α) = α * ((1 - β) + (1 - α * β)) by ring]
    have hratio := (one_lt_div (sub_pos.mpr hαlt)).mpr hnum_gt
    rw [hardInstanceAuxG_apply, hardInstanceAuxGap_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hαlt h), ite_eq_left_iff.mpr (fun h ↦ absurd hαlt h),
      hCcard, hdv]
    linarith [mul_lt_mul_of_pos_right hratio (by linarith : (0 : ℝ) < m),
      show (1 - α * β) * (1 + α) * ((m : ℝ) / (1 - α)) =
        ((1 - α * β) * (1 + α) / (1 - α)) * (m : ℝ) by ring]
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.mp hαlt); subst hα_eq
    have hd1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hG'C : hardInstanceAuxG V 1 β C =
        (m : ℝ) * (1 - (1 - β) * ((m : ℝ) - 1) / (2 * ((Fintype.card V : ℝ) - 1))) := by
      rw [hardInstanceAuxG_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
        canonQuadraticMod_def, hCcard]; field_simp [hd1.ne']; ring
    have hfrac_lt : (1 - β) * ((m : ℝ) - 1) / (2 * ((Fintype.card V : ℝ) - 1)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hG'C_gt : (3 / 4 : ℝ) * (m : ℝ) < hardInstanceAuxG V 1 β C := by rw [hG'C]; nlinarith
    rw [hardInstanceAuxGap_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
      show (1 - 1 * β) * (1 + 1) *
          (hardInstanceAuxG V 1 β C / ((1 - β) / ((Fintype.card V : ℝ) - 1))) =
        2 * ((Fintype.card V : ℝ) - 1) * hardInstanceAuxG V 1 β C by
          field_simp [(sub_pos.mpr (by linarith : β < 1)).ne', hd1.ne']; ring, hdv]
    nlinarith

/-- Refutation of the unscaled choice `v_neg = 2 * α * δ / (2 - d)`
(`η_paper = 2 * α * δ / (d - 2)`): for every even `d = 2 * m ≥ 4`, `α, β ∈ (0, 1]` with
`α * β < 1`, `δ > 0`, and `m`-subset `C`, `0 < α⁻¹ * F_C(C) - β * G_C(C) - δ`, so the zero-query
constant algorithm `OracleAlg.pure ∅` strictly beats the target bound on every instance `C`. -/
theorem them_lowerbd_unscaled_sign_error {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {C : Finset V} (hC : C ∈ (Finset.univ : Finset V).powersetCard m)
    {ε α β δ : ℝ} (hε_lo : 1 / (Fintype.card V : ℝ) ≤ ε) (hε_hi : ε < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α * β < 1)
    (hδ : 0 < δ) :
    let η_paper : ℝ := 2 * α * δ / ((Fintype.card V : ℝ) - 2)
    let zeroAlg : OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V) := OracleAlg.pure ∅
    0 < η_paper ∧
    zeroAlg.HasQueryBound id 0 ∧
    hardInstanceH C ε (2 * α * δ / (2 - (Fintype.card V : ℝ))) = hardInstanceH C ε (-η_paper) ∧
    0 < α⁻¹ * hardInstanceF C ε α β η_paper C - β * hardInstanceG V α β η_paper C - δ ∧
    zeroAlg.run (hardInstanceH C ε (-η_paper)) = ∅ ∧
    hardInstanceH C ε (-η_paper) (zeroAlg.run (hardInstanceH C ε (-η_paper))) = 0 ∧
    hardInstanceH C ε (-η_paper) (zeroAlg.run (hardInstanceH C ε (-η_paper))) <
      α⁻¹ * hardInstanceF C ε α β η_paper C - β * hardInstanceG V α β η_paper C - δ := by
  intro η_paper zeroAlg
  have hd2_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by
    linarith [show (4 : ℝ) ≤ Fintype.card V by exact_mod_cast (by omega : 4 ≤ Fintype.card V)]
  have hη_pos : 0 < η_paper := by dsimp only [η_paper]; positivity
  have hqb : zeroAlg.HasQueryBound id 0 :=
    (OracleAlg.hasQueryBound_iff _ _ _).mpr fun _ ↦ (OracleAlg.queries_pure _ _).le
  have hv_eq : hardInstanceH C ε (2 * α * δ / (2 - (Fintype.card V : ℝ))) =
      hardInstanceH C ε (-η_paper) := by
    congr 1; dsimp only [η_paper]
    field_simp [hd2_pos.ne', (by linarith : 2 - (Fintype.card V : ℝ) ≠ 0)]; ring
  have hdecomp := hardInstance_decomposition hm hd hC hε_lo hε_hi hη_pos hα0 hα1 hβ0 hβ1 hαβ
  have hgap_lt := one_sub_factor_lt_one_sub_half_d hm hd hC hα0 hα1 hβ0 hβ1 hαβ
  have hgap_pos := hardInstanceAuxGap_pos (V := V) (by omega) hα1 hαβ
  have hpos_gap : 0 < α⁻¹ * hardInstanceF C ε α β η_paper C -
      β * hardInstanceG V α β η_paper C - δ := by
    rw [hardInstanceF_apply, hdecomp.2.2.2.2.2.2.2.2.2.2.1, hardInstanceG_apply,
      hardInstanceScale_def]
    rw [show α⁻¹ * (-η_paper + (1 + α) * η_paper / hardInstanceAuxGap V α β *
        hardInstanceAuxG V α β C) - β * ((1 + α) * η_paper / hardInstanceAuxGap V α β *
        hardInstanceAuxG V α β C) - δ = -(2 * δ / ((Fintype.card V : ℝ) - 2)) *
        (1 - (1 - α * β) * (1 + α) * (hardInstanceAuxG V α β C / hardInstanceAuxGap V α β)) - δ
      by dsimp only [η_paper]; field_simp [hα0.ne', hd2_pos.ne', hgap_pos.ne']; ring]
    have hmul_gt := mul_lt_mul_of_neg_left (show 1 - (1 - α * β) * (1 + α) *
      (hardInstanceAuxG V α β C / hardInstanceAuxGap V α β) < 1 - (Fintype.card V : ℝ) / 2
      by linarith)
      (show -(2 * δ / ((Fintype.card V : ℝ) - 2)) < 0 by rw [neg_lt_zero]; positivity)
    linarith [show -(2 * δ / ((Fintype.card V : ℝ) - 2)) *
      (1 - (Fintype.card V : ℝ) / 2) = δ by field_simp [hd2_pos.ne']; ring]
  have hrun0 : zeroAlg.run (hardInstanceH C ε (-η_paper)) = ∅ :=
    OracleAlg.run_pure (∅ : Finset V) (hardInstanceH C ε (-η_paper))
  have hval0 : hardInstanceH C ε (-η_paper) (zeroAlg.run (hardInstanceH C ε (-η_paper))) = 0 := by
    rw [hrun0]
    exact hardInstanceH_empty C (lt_of_lt_of_le (div_pos one_pos (by linarith)) hε_lo).le (-η_paper)
  exact ⟨hη_pos, hqb, hv_eq, hpos_gap, hrun0, hval0, by linarith⟩

/-- Concrete `Fin 4` witness (`α = 1 / 2`, `β = 1 / 2`, `δ = 1`, `ε = 1 / 4`, `C = {0, 1}`) for
`them_lowerbd_unscaled_sign_error`, showing both the valid decomposition properties and
`α⁻¹ * F_C(C) - β * G_C(C) - δ = 5 / 2 > 0 = H_C(∅)`. -/
theorem them_lowerbd_unscaled_sign_error_fin4 :
    let C : Finset (Fin 4) := {0, 1}
    let ε : ℝ := 1 / 4
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let δ : ℝ := 1
    let η_paper : ℝ := 2 * α * δ / ((Fintype.card (Fin 4) : ℝ) - 2)
    let zeroAlg : OracleAlg (Finset (Fin 4)) (fun _ ↦ ℝ) (Finset (Fin 4)) := OracleAlg.pure ∅
    η_paper = 1 / 2 ∧
    zeroAlg.HasQueryBound id 0 ∧
    Monotone (hardInstanceF C ε α β η_paper) ∧
    IsWeaklyDRSubmodular (hardInstanceF C ε α β η_paper) α ∧
    Monotone (hardInstanceG (Fin 4) α β η_paper) ∧
    IsWeaklyDRModular (hardInstanceG (Fin 4) α β η_paper) α β ∧
    (∀ S : Finset (Fin 4), hardInstanceH C ε (-η_paper) C ≤ hardInstanceH C ε (-η_paper) S) ∧
    α⁻¹ * hardInstanceF C ε α β η_paper C - β * hardInstanceG (Fin 4) α β η_paper C - δ =
      5 / 2 ∧
    hardInstanceH C ε (-η_paper) (zeroAlg.run (hardInstanceH C ε (-η_paper))) = 0 ∧
    hardInstanceH C ε (-η_paper) (zeroAlg.run (hardInstanceH C ε (-η_paper))) <
      α⁻¹ * hardInstanceF C ε α β η_paper C - β * hardInstanceG (Fin 4) α β η_paper C - δ := by
  intro C ε α β δ η_paper zeroAlg
  have hC : C ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
  have hη_eq : η_paper = 1 / 2 := by dsimp only [η_paper, α, δ]; norm_num
  have hdec := hardInstance_decomposition (m := 2) (by decide) (by decide) hC (ε := ε)
    (η := η_paper) (α := α) (β := β) (by norm_num [ε]) (by norm_num [ε]) (hη_eq ▸ by norm_num)
    (by norm_num [α]) (by norm_num [α]) (by norm_num [β]) (by norm_num [β]) (by norm_num [α, β])
  obtain ⟨_, hqb, _, _, _, herr_val, herr_lt⟩ := them_lowerbd_unscaled_sign_error (m := 2)
    (by decide) (by decide) hC (ε := ε) (α := α) (β := β) (δ := δ) (by norm_num [ε])
    (by norm_num [ε]) (by norm_num [α]) (by norm_num [α]) (by norm_num [β]) (by norm_num [β])
    (by norm_num [α, β]) (by norm_num [δ])
  have hobj_val : α⁻¹ * hardInstanceF C ε α β η_paper C -
      β * hardInstanceG (Fin 4) α β η_paper C - δ = 5 / 2 := by
    have hαlt : α < 1 := by norm_num [α]
    rw [hardInstanceF_apply, hdec.2.2.2.2.2.2.2.2.2.2.1, hardInstanceG_apply,
      hardInstanceScale_def, hardInstanceAuxG_apply, hardInstanceAuxGap_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hαlt h), ite_eq_left_iff.mpr (fun h ↦ absurd hαlt h),
      hη_eq, show C.card = 2 by decide]
    norm_num [α, β, δ]
  exact ⟨hη_eq, hqb, hdec.2.2.2.2.2.2.1, hdec.2.2.2.2.2.2.2.1, hdec.2.2.2.2.2.2.2.2.1,
    hdec.2.2.2.2.2.2.2.2.2.1, hdec.2.2.2.2.2.2.2.2.2.2.2.2.1, hobj_val, herr_val, herr_lt⟩

end HardFamily

section RepairedLowerBound

/-- Cardinality-evaluated auxiliary function `hardInstanceAuxG` on any subset of size `m`. -/
noncomputable def hardInstanceAuxGCard (V : Type*) [Fintype V] (α β : ℝ) (m : ℕ) : ℝ :=
  if α < 1 then (m : ℝ)
  else (1 / 2 : ℝ) * ((β - 1) / ((Fintype.card V : ℝ) - 1)) * (m : ℝ) ^ 2 +
    (1 - (1 / 2 : ℝ) * ((β - 1) / ((Fintype.card V : ℝ) - 1))) * (m : ℝ)

theorem hardInstanceAuxGCard_def (V : Type*) [Fintype V] (α β : ℝ) (m : ℕ) :
    hardInstanceAuxGCard V α β m = if α < 1 then (m : ℝ)
      else (1 / 2 : ℝ) * ((β - 1) / ((Fintype.card V : ℝ) - 1)) * (m : ℝ) ^ 2 +
        (1 - (1 / 2 : ℝ) * ((β - 1) / ((Fintype.card V : ℝ) - 1))) * (m : ℝ) := by rfl

/-- Constant `K` (independent of the partition `C`) such that
`α⁻¹ * F_C(C) - β * G_C(C) = η * K` for every `m`-subset `C`. -/
noncomputable def hardInstanceGapCoeff (V : Type*) [Fintype V] (m : ℕ) (α β : ℝ) : ℝ :=
  (α⁻¹ - β) * (1 + α) * (hardInstanceAuxGCard V α β m / hardInstanceAuxGap V α β) - α⁻¹

theorem hardInstanceGapCoeff_def (V : Type*) [Fintype V] (m : ℕ) (α β : ℝ) :
    hardInstanceGapCoeff V m α β = (α⁻¹ - β) * (1 + α) *
      (hardInstanceAuxGCard V α β m / hardInstanceAuxGap V α β) - α⁻¹ := by rfl

/-- Repaired height parameter `η = min (δ / 2) (δ / (2 * max 1 K)) > 0`, ensuring
`α⁻¹ * F_C(C) - β * G_C(C) - δ ≤ -δ / 2` for every `m`-subset `C`. -/
noncomputable def repairedEta (V : Type*) [Fintype V] (m : ℕ) (α β δ : ℝ) : ℝ :=
  min (δ / 2) (δ / (2 * max 1 (hardInstanceGapCoeff V m α β)))

theorem repairedEta_def (V : Type*) [Fintype V] (m : ℕ) (α β δ : ℝ) :
    repairedEta V m α β δ =
      min (δ / 2) (δ / (2 * max 1 (hardInstanceGapCoeff V m α β))) := by rfl

/-- `repairedEta` is strictly positive whenever `δ > 0`. -/
theorem repairedEta_pos (V : Type*) [Fintype V] (m : ℕ) (α β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < repairedEta V m α β δ :=
  repairedEta_def V m α β δ ▸
    lt_min (by positivity) (div_pos hδ (mul_pos two_pos (lt_max_of_lt_left one_pos)))

/-- `repairedEta` satisfies `η ≤ δ / 2`. -/
theorem repairedEta_le_half (V : Type*) [Fintype V] (m : ℕ) (α β δ : ℝ) :
    repairedEta V m α β δ ≤ δ / 2 := by rw [repairedEta_def]; exact min_le_left _ _

private lemma repairedEta_obj_le {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {C : Finset V} (hC : C ∈ (Finset.univ : Finset V).powersetCard m)
    {ε α β δ : ℝ} (hε_lo : 1 / (Fintype.card V : ℝ) ≤ ε) (hε_hi : ε < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α * β < 1)
    (hδ : 0 < δ) :
    let η : ℝ := repairedEta V m α β δ
    α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ ≤ -δ / 2 := by
  intro η
  have hη_pos := repairedEta_pos V m α β hδ
  have hdecomp := hardInstance_decomposition hm hd hC hε_lo hε_hi hη_pos hα0 hα1 hβ0 hβ1 hαβ
  have hCcard : C.card = m := (Finset.mem_powersetCard.mp hC).2
  have hobj_eq : α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C =
      η * hardInstanceGapCoeff V m α β := by
    rw [hardInstanceF_apply, hdecomp.2.2.2.2.2.2.2.2.2.2.1, hardInstanceG_apply,
      hardInstanceScale_def, show hardInstanceAuxG V α β C = hardInstanceAuxGCard V α β m by
        rw [hardInstanceAuxG_apply, hardInstanceAuxGCard_def]
        split_ifs <;> [rw [hCcard]; rw [canonQuadraticMod_def, hCcard]],
      hardInstanceGapCoeff_def]; ring
  set K : ℝ := hardInstanceGapCoeff V m α β
  by_cases hK : K ≤ 0
  · linarith [mul_nonpos_of_nonneg_of_nonpos hη_pos.le hK]
  · push Not at hK
    have h1 : η ≤ δ / (2 * max 1 K) := by
      dsimp [η]; rw [repairedEta_def]; exact min_le_right _ _
    have h2 : η * K ≤ δ / 2 := (mul_le_mul h1 (le_max_right _ _) hK.le (by positivity)).trans_eq
      (by field_simp [(lt_max_of_lt_left one_pos : (0 : ℝ) < max 1 K).ne'])
    linarith

private lemma uniformOn_powersetCard_real_eq {V : Type*}
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (P_m : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p] :
    (ProbabilityTheory.uniformOn (P_m : Set (Finset V))).real {C : Finset V | p C} =
      ((P_m.filter p).card : ℝ) / (P_m.card : ℝ) := by
  classical
  have hreal := Finset.measureReal_map_uniformOn_finset_apply P_m id
    (P_m.filter p).finite_toSet.measurableSet
  rw [MeasureTheory.Measure.map_id] at hreal
  rw [MeasureTheory.measureReal_def, ← ProbabilityTheory.uniformOn_inter_self P_m.finite_toSet,
    show (P_m : Set (Finset V)) ∩ {C : Finset V | p C} = (P_m.filter p : Set (Finset V)) by
      ext C; simp, ← MeasureTheory.measureReal_def, hreal]
  congr 2; exact congrArg Finset.card (by ext C; simp)

/-- Two-sided Serfling tail bound on `uniformOn (Finset.univ.powersetCard m)` for the balance
deviation `|(S ∩ C).card - (S \ C).card| > ε * d`. -/
theorem serfling_balance_tail_uniformOn {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    {m : ℕ} (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {ε : ℝ} (hε : 0 ≤ ε) (S : Finset V) :
    (ProbabilityTheory.uniformOn
      ((Finset.univ : Finset V).powersetCard m : Set (Finset V))).real
      {C : Finset V | ε * (Fintype.card V : ℝ) < |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)|} ≤
      2 * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) := by
  let x : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  have hx : ∀ u ∈ (Finset.univ : Finset V), (0 : ℝ) ≤ x u ∧ x u ≤ 1 := fun u _ ↦ by
    dsimp [x]; split_ifs <;> norm_num
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdv : (Fintype.card V : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hd
  have hdev_eq : ∀ C : Finset V, ((S ∩ C).card : ℝ) - ((S \ C).card : ℝ) =
      2 * ((∑ u ∈ C, x u) - (m : ℝ) * ((∑ u ∈ (Finset.univ : Finset V), x u) /
        ((Finset.univ : Finset V).card : ℝ))) := fun C ↦ by
    rw [show ∑ u ∈ C, x u = ((S ∩ C).card : ℝ) by simp [x, Finset.inter_comm],
      show ∑ u ∈ (Finset.univ : Finset V), x u = (S.card : ℝ) by simp [x], Finset.card_univ, hdv,
      show (m : ℝ) * ((S.card : ℝ) / (2 * (m : ℝ))) = (S.card : ℝ) / 2 by field_simp [hm_pos.ne']]
    linarith [show ((S ∩ C).card : ℝ) + ((S \ C).card : ℝ) = (S.card : ℝ) by
      exact_mod_cast Finset.card_inter_add_card_sdiff S C]
  rw [show {C : Finset V | ε * (Fintype.card V : ℝ) < |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)|} =
      {C : Finset V | ε * (Fintype.card V : ℝ) / 2 < |(∑ u ∈ C, x u) - (m : ℝ) *
        ((∑ u ∈ (Finset.univ : Finset V), x u) / ((Finset.univ : Finset V).card : ℝ))|} from by
    ext C; simp only [Set.mem_ofPred_eq, hdev_eq C, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  have hm1 : 1 ≤ m := by omega
  refine (ProbabilityTheory.powersetCard_serfling_tail_lt (A := (Finset.univ : Finset V))
    hm1 (by rw [Finset.card_univ, hd]; omega) zero_le_one hx (by positivity)).trans ?_
  gcongr; rw [Finset.card_univ, hdv]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [show 1 - ((m : ℝ) - 1) / (2 * (m : ℝ)) = ((m : ℝ) + 1) / (2 * (m : ℝ)) by
      field_simp [hm_pos.ne']; ring,
    show -2 * (ε * (2 * (m : ℝ)) / 2) ^ 2 /
        ((m : ℝ) * (1 - 0) ^ 2 * (((m : ℝ) + 1) / (2 * (m : ℝ)))) =
      -(4 * ε ^ 2 * (m : ℝ) ^ 2) / ((m : ℝ) + 1) by field_simp [hm_pos.ne', hm1_pos.ne']; ring,
    div_le_iff₀ hm1_pos]
  nlinarith [mul_nonneg (sq_nonneg ε) (show (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) by
    nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1])]

/-- Finite counting form of `serfling_balance_tail_uniformOn`, avoiding any `MeasurableSpace`
assumption on `Finset V`. -/
theorem serfling_balance_tail_card {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {ε : ℝ} (hε : 0 ≤ ε) (S : Finset V) :
    ((((Finset.univ : Finset V).powersetCard m).filter fun C ↦
        ε * (Fintype.card V : ℝ) < |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)|).card : ℝ) /
      (((Finset.univ : Finset V).powersetCard m).card : ℝ) ≤
      2 * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) := by
  classical
  let _ : MeasurableSpace (Finset V) := ⊤
  let _ : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  rw [← uniformOn_powersetCard_real_eq ((Finset.univ : Finset V).powersetCard m)]
  exact serfling_balance_tail_uniformOn hm hd hε S

private lemma powersetCard_univ_card_pos {V : Type*} [Fintype V] {m : ℕ}
    (hd : Fintype.card V = 2 * m) :
    (0 : ℝ) < (((Finset.univ : Finset V).powersetCard m).card : ℝ) := by
  rw [Finset.card_powersetCard, Finset.card_univ]
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

private lemma card_zeroTranscript_unbalanced_div_le {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {ε : ℝ} (hε : 0 ≤ ε) {q : ℕ}
    (alg : OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V)) (hq : alg.queries 0 ≤ q) :
    let qs := insert (alg.run (0 : Finset V → ℝ)) (alg.queriedFinset 0)
    ((((Finset.univ : Finset V).powersetCard m).filter fun C ↦
        ∃ S ∈ qs,
          ε * (Fintype.card V : ℝ) < |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)|).card : ℝ) /
      (((Finset.univ : Finset V).powersetCard m).card : ℝ) ≤
      2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) := by
  classical
  intro qs
  let P_m := (Finset.univ : Finset V).powersetCard m
  let bad := P_m.filter fun C ↦
    ∃ S ∈ qs, ε * (Fintype.card V : ℝ) < |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)|
  have hsub : bad ⊆ qs.biUnion fun S ↦ P_m.filter fun C ↦
      ε * (Fintype.card V : ℝ) < |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)| := fun C hC ↦ by
    rcases Finset.mem_filter.mp hC with ⟨hCP, S, hSmem, hSunbal⟩
    exact Finset.mem_biUnion.mpr ⟨S, hSmem, Finset.mem_filter.mpr ⟨hCP, hSunbal⟩⟩
  have hP_pos : (0 : ℝ) < (P_m.card : ℝ) := powersetCard_univ_card_pos (V := V) hd
  have hterm : (bad.card : ℝ) / (P_m.card : ℝ) ≤ ∑ _S ∈ qs,
      (2 * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ))) := by
    refine (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le))
      hP_pos.le).trans ?_
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun S _ ↦ serfling_balance_tail_card hm hd hε S
  rw [Finset.sum_const, nsmul_eq_mul] at hterm
  have hcard : qs.card ≤ q + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((alg.card_queriedFinset_le_queries 0).trans hq) 1)
  linarith [mul_le_mul_of_nonneg_right (show (qs.card : ℝ) ≤ (q : ℝ) + 1 by exact_mod_cast hcard)
    (by positivity : 0 ≤ 2 * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)))]

private lemma det_good_and_avg_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) {q : ℕ}
    (alg : OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V)) (hq : alg.queries 0 ≤ q) :
    let P_m := (Finset.univ : Finset V).powersetCard m
    1 - 2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) ≤
      ((P_m.filter fun C ↦
        hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0).card : ℝ) /
        (P_m.card : ℝ) ∧
    -η * (2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ))) ≤
      (P_m.card : ℝ)⁻¹ *
        ∑ C ∈ P_m, hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) := by
  classical
  intro P_m
  let qs := insert (alg.run (0 : Finset V → ℝ)) (alg.queriedFinset 0)
  let bad := P_m.filter fun C ↦
    ∃ S ∈ qs, ε * (Fintype.card V : ℝ) < |((S ∩ C).card : ℝ) - ((S \ C).card : ℝ)|
  let good := P_m.filter fun C ↦ hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0
  have hbad_div := card_zeroTranscript_unbalanced_div_le hm hd hε alg hq
  have hgood_comp : P_m \ bad ⊆ good := fun C hC ↦ by
    rcases Finset.mem_sdiff.mp hC with ⟨hCP, hCn⟩
    refine Finset.mem_filter.mpr ⟨hCP, (oracleAlg_run_eq_of_zero alg fun S hSmem ↦ ?_).2⟩
    apply hardInstanceH_eq_zero_of_le
    by_contra hlt; push Not at hlt; exact hCn (Finset.mem_filter.mpr ⟨hCP, S, hSmem, hlt⟩)
  have hP_pos : (0 : ℝ) < (P_m.card : ℝ) := powersetCard_univ_card_pos (V := V) hd
  have hbad_sub : bad ⊆ P_m := Finset.filter_subset _ _
  have hgood_ge : 1 - 2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) ≤
      (good.card : ℝ) / (P_m.card : ℝ) := by
    have hr : (P_m.card : ℝ) - (bad.card : ℝ) ≤ (good.card : ℝ) := by
      rw [← Nat.cast_sub (Finset.card_le_card hbad_sub)]
      exact_mod_cast (Nat.sub_eq_of_eq_add
        (Finset.card_sdiff_add_card_eq_card hbad_sub).symm).trans_le
        (Finset.card_le_card hgood_comp)
    have hdiv := div_le_div_of_nonneg_right hr hP_pos.le
    rw [sub_div, div_self hP_pos.ne'] at hdiv; linarith
  have hsum_ge : -(bad.card : ℝ) * η ≤
      ∑ C ∈ P_m, hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) := by
    rw [show -(bad.card : ℝ) * η = ∑ C ∈ P_m, (if C ∈ bad then -η else 0) by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hbad_sub, nsmul_eq_mul]; ring]
    refine Finset.sum_le_sum fun C hCP ↦ ?_
    split_ifs with hCb
    · exact (hardInstanceH_bounds C ε (v_neg := -η) (by linarith) _).1
    · rw [(Finset.mem_filter.mp (hgood_comp (Finset.mem_sdiff.mpr ⟨hCP, hCb⟩))).2]
  refine ⟨hgood_ge, ?_⟩
  linarith [mul_le_mul_of_nonpos_left hbad_div (by linarith : -η ≤ 0),
    mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hP_pos.le),
    show (P_m.card : ℝ)⁻¹ * (-(bad.card : ℝ) * η) =
      -η * ((bad.card : ℝ) / (P_m.card : ℝ)) by ring]

/-- Under `uniformOn (Finset.univ.powersetCard m)`, any `q`-query deterministic algorithm returns
`0` with probability at least `1 - 2 * (q + 1) * exp (-ε ^ 2 * d)`. -/
theorem uniformOn_zeroOracle_balanced_ge {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    {m : ℕ} (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) {q : ℕ}
    (alg : OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V)) (hq : alg.HasQueryBound id q) :
    1 - 2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) ≤
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset V).powersetCard m : Set (Finset V))).real
        {C : Finset V | hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0} := by
  classical
  rw [uniformOn_powersetCard_real_eq ((Finset.univ : Finset V).powersetCard m)]
  exact (det_good_and_avg_bounds hm hd hε hη alg (hq 0)).1

/-- Deterministic `uniformOn` high-probability lower bound for the repaired hard family using
`η = repairedEta V m α β δ`. -/
theorem them_lowerbd_det_uniformOn {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    {m : ℕ} (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {ε α β δ : ℝ} (hε_lo : 1 / (Fintype.card V : ℝ) ≤ ε) (hε_hi : ε < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α * β < 1)
    (hδ : 0 < δ) {q : ℕ}
    (alg : OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V)) (hq : alg.HasQueryBound id q) :
    let η : ℝ := repairedEta V m α β δ
    1 - 2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) ≤
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset V).powersetCard m : Set (Finset V))).real
        {C : Finset V |
          C ∈ (Finset.univ : Finset V).powersetCard m ∧
          hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0 ∧
          α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ <
            hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η)))} := by
  classical
  intro η
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr (by omega))) hε_lo
  refine (uniformOn_zeroOracle_balanced_ge
    hm hd hε_pos.le (repairedEta_pos V m α β hδ) alg hq).trans_eq ?_
  let P_m := (Finset.univ : Finset V).powersetCard m
  rw [uniformOn_powersetCard_real_eq P_m, uniformOn_powersetCard_real_eq P_m, show
    P_m.filter (fun C ↦ hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0) =
      P_m.filter (fun C ↦ C ∈ P_m ∧
        hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0 ∧
        α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ <
          hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η)))) from by
    ext C; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hCP, h0⟩ ↦ ⟨hCP, hCP, h0, by
      linarith [show α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ ≤ -δ / 2
        from repairedEta_obj_le hm hd hCP hε_lo hε_hi hα0 hα1 hβ0 hβ1 hαβ hδ]⟩,
      fun ⟨hCP, _, h0, _⟩ ↦ ⟨hCP, h0⟩⟩]

/-- Repaired information-theoretic inapproximability theorem: there exists `η > 0` (independent of
the algorithm and query budget) such that every `C ∈ Finset.univ.powersetCard m` defines a valid
normalized monotone instance `(F_C, G_C)` with global minimizer `C`, and whenever
`2 * (q + 1) * exp (-ε ^ 2 * d) ≤ 1 / 2`, no deterministic `q`-query algorithm (with high
probability and on average) and no randomized `q`-query algorithm (by Yao's minimax principle)
can guarantee expected objective at most `α⁻¹ * F_C(C) - β * G_C(C) - δ`. -/
theorem them_lowerbd_repaired {V : Type v} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {ε α β δ : ℝ} (hε_lo : 1 / (Fintype.card V : ℝ) ≤ ε) (hε_hi : ε < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α * β < 1)
    (hδ : 0 < δ) :
    ∃ η > 0,
      (∀ C ∈ (Finset.univ : Finset V).powersetCard m,
        hardInstanceF C ε α β η ∅ = 0 ∧ hardInstanceG V α β η ∅ = 0 ∧
        (∀ S, hardInstanceH C ε (-η) S = hardInstanceF C ε α β η S - hardInstanceG V α β η S) ∧
        Monotone (hardInstanceF C ε α β η) ∧ IsWeaklyDRSubmodular (hardInstanceF C ε α β η) α ∧
        Monotone (hardInstanceG V α β η) ∧ IsWeaklyDRModular (hardInstanceG V α β η) α β ∧
        (∀ S, hardInstanceH C ε (-η) C ≤ hardInstanceH C ε (-η) S) ∧
        α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ ≤ -δ / 2) ∧
      (∀ {q : ℕ}, 2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) ≤ 1 / 2 →
        (∀ alg : OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V), alg.HasQueryBound id q →
          1 - 2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) ≤
            ((((Finset.univ : Finset V).powersetCard m).filter fun C ↦
              hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0).card : ℝ) /
            (((Finset.univ : Finset V).powersetCard m).card : ℝ) ∧
          -η * (2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ))) ≤
            (((Finset.univ : Finset V).powersetCard m).card : ℝ)⁻¹ *
              ∑ C ∈ (Finset.univ : Finset V).powersetCard m,
                hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) ∧
          (∀ C ∈ (Finset.univ : Finset V).powersetCard m,
            α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ <
              (((Finset.univ : Finset V).powersetCard m).card : ℝ)⁻¹ *
                ∑ C' ∈ (Finset.univ : Finset V).powersetCard m,
                  hardInstanceH C' ε (-η) (alg.run (hardInstanceH C' ε (-η)))) ∧
          (∃ C ∈ (Finset.univ : Finset V).powersetCard m,
            hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0 ∧
            α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ <
              hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))))) ∧
        (∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ_alg : MeasureTheory.Measure Ω)
            [MeasureTheory.IsProbabilityMeasure ℙ_alg]
            (alg : Ω → OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V)),
          (∀ ω, (alg ω).HasQueryBound id q) →
          (∀ C ∈ (Finset.univ : Finset V).powersetCard m,
            MeasureTheory.Integrable
              (fun ω ↦ hardInstanceH C ε (-η) ((alg ω).run (hardInstanceH C ε (-η)))) ℙ_alg) →
          ∃ C ∈ (Finset.univ : Finset V).powersetCard m,
            α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ <
              ∫ ω, hardInstanceH C ε (-η) ((alg ω).run (hardInstanceH C ε (-η))) ∂ℙ_alg)) := by
  let P_m := (Finset.univ : Finset V).powersetCard m
  let η : ℝ := repairedEta V m α β δ
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr (by omega))) hε_lo
  have hη_pos := repairedEta_pos V m α β hδ
  have hη_le := repairedEta_le_half V m α β δ
  have hP_pos : (0 : ℝ) < (P_m.card : ℝ) := powersetCard_univ_card_pos (V := V) hd
  have hobj (C : Finset V) (hC : C ∈ P_m) :=
    repairedEta_obj_le hm hd hC hε_lo hε_hi hα0 hα1 hβ0 hβ1 hαβ hδ
  refine ⟨η, hη_pos, fun C hC ↦
    let d := hardInstance_decomposition hm hd hC hε_lo hε_hi hη_pos hα0 hα1 hβ0 hβ1 hαβ
    ⟨d.1, d.2.1, congrFun d.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.1,
      d.2.2.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.2.2.2.2.1, hobj C hC⟩,
    fun {q} hq ↦ ⟨fun alg halg ↦ ?_, fun {Ω} _ ℙ_alg _ alg halg hint ↦ ?_⟩⟩
  · obtain ⟨hgood_ge, havg_ge⟩ := det_good_and_avg_bounds hm hd hε_pos.le hη_pos alg (halg 0)
    have havg_gt : -δ / 2 < (P_m.card : ℝ)⁻¹ *
        ∑ C ∈ P_m, hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) := by
      linarith [mul_le_mul_of_nonpos_left hq (by linarith : -η ≤ 0)]
    have hgood_ne : (P_m.filter fun C ↦
        hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0).Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div] at hgood_ge; linarith
    obtain ⟨C0, hC0⟩ := hgood_ne; rcases Finset.mem_filter.mp hC0 with ⟨hC0P, hC0val⟩
    exact ⟨hgood_ge, havg_ge, fun C hC ↦ lt_of_le_of_lt (hobj C hC) havg_gt,
      C0, hC0P, hC0val, by linarith [hobj C0 hC0P]⟩
  · have hint_mono := MeasureTheory.integral_mono (MeasureTheory.integrable_const (-δ / 4))
      ((MeasureTheory.integrable_finsetSum P_m fun C hC ↦ hint C hC).const_mul (P_m.card : ℝ)⁻¹)
      fun ω ↦ by
        linarith [(det_good_and_avg_bounds hm hd hε_pos.le hη_pos (alg ω) (halg ω 0)).2,
          mul_le_mul_of_nonpos_left hq (by linarith : -η ≤ 0)]
    rw [show ∫ _ω : Ω, (-δ / 4 : ℝ) ∂ℙ_alg = -δ / 4 by simp [MeasureTheory.integral_const],
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum P_m fun C hC ↦ hint C hC] at hint_mono
    by_contra hnot; push Not at hnot
    have havg_le := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun C hC ↦
      (hnot C hC).trans (hobj C hC)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])) (inv_nonneg.mpr hP_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hP_pos.ne', one_mul] at havg_le; linarith

private lemma exp_query_bound_one_fifth {x : ℝ} {q : ℕ} (hx : 3 ≤ x)
    (hq : (q : ℝ) ≤ (1 / 5 : ℝ) * Real.exp x) : 2 * ((q : ℝ) + 1) * Real.exp (-x) ≤ 1 / 2 := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h20 : (20 : ℝ) < Real.exp x := lt_of_lt_of_le (by
    rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    linarith [pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 3 ≠ 0),
      show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]) (Real.exp_le_exp.mpr hx)
  calc 2 * ((q : ℝ) + 1) * Real.exp (-x)
    _ ≤ 2 * ((1 / 5 : ℝ) * Real.exp x + 1) * Real.exp (-x) := by gcongr
    _ = 2 / 5 + 2 * Real.exp (-x) := by rw [Real.exp_neg]; field_simp [(Real.exp_pos x).ne']
    _ ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 20) h20]

private lemma exp_query_bound_eighth {x : ℝ} {q : ℕ} (hx : 3 ≤ x)
    (hq : (q : ℝ) ≤ Real.exp (x / 8)) :
    2 * ((q : ℝ) + 1) * Real.exp (-x) ≤ 2 * Real.exp (-x / 8) ∧
    2 * ((q : ℝ) + 1) * Real.exp (-x) ≤ 1 / 2 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hstep : 2 * ((q : ℝ) + 1) * Real.exp (-x) ≤ 4 * Real.exp (-7 * x / 8) := by
    have hmul : 2 * ((q : ℝ) + 1) * Real.exp (-x) ≤ 4 * Real.exp (x / 8) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right
        (by linarith [Real.one_le_exp (by linarith : 0 ≤ x / 8)]) (Real.exp_pos (-x)).le
    rwa [mul_assoc 4, ← Real.exp_add, show x / 8 + -x = -7 * x / 8 by ring] at hmul
  have h8 : (8 : ℝ) < Real.exp (7 * x / 8) := lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2
    (Real.exp_pos _).le (by
      rw [show (Real.exp (5 / 2)) ^ 2 = (Real.exp 1) ^ 5 by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num]
      exact lt_trans (by norm_num) (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))))
    (Real.exp_le_exp.mpr (by linarith))
  have hinv : Real.exp (-7 * x / 8) < 1 / 8 := by
    rw [show -7 * x / 8 = -(7 * x / 8) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h8
  have h34 : Real.exp (-3 * x / 4) ≤ 1 / 2 := by
    rw [show -3 * x / 4 = -(3 * x / 4) by ring, Real.exp_neg, inv_eq_one_div]
    linarith [one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.exp_le_exp.mpr (by linarith : 1 ≤ 3 * x / 4)] :
        (2 : ℝ) ≤ Real.exp (3 * x / 4))]
  exact ⟨hstep.trans (by
    rw [show -7 * x / 8 = -3 * x / 4 + -x / 8 by ring, Real.exp_add]
    nlinarith [Real.exp_pos (-x / 8)]), hstep.trans (by linarith)⟩

/-- Exponential-query specialization of `them_lowerbd_repaired` when `3 ≤ ε ^ 2 * d` and
`q ≤ ⌊(1 / 5) * exp (ε ^ 2 * d)⌋₊` or `q ≤ ⌊exp (ε ^ 2 * d / 8)⌋₊` (also yielding the
`1 - 2 * exp (-ε ^ 2 * d / 8)` deterministic success-failure lower bound). -/
theorem them_lowerbd_exp_queries {V : Type v} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (hd : Fintype.card V = 2 * m)
    {ε α β δ : ℝ} (hε_lo : 1 / (Fintype.card V : ℝ) ≤ ε) (hε_hi : ε < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α * β < 1)
    (hδ : 0 < δ) (hεd : 3 ≤ ε ^ 2 * (Fintype.card V : ℝ)) {q : ℕ}
    (hq : q ≤ ⌊(1 / 5 : ℝ) * Real.exp (ε ^ 2 * (Fintype.card V : ℝ))⌋₊ ∨
      q ≤ ⌊Real.exp (ε ^ 2 * (Fintype.card V : ℝ) / 8)⌋₊) :
    ∃ η > 0,
      (∀ C ∈ (Finset.univ : Finset V).powersetCard m,
        Monotone (hardInstanceF C ε α β η) ∧ IsWeaklyDRSubmodular (hardInstanceF C ε α β η) α ∧
        Monotone (hardInstanceG V α β η) ∧ IsWeaklyDRModular (hardInstanceG V α β η) α β ∧
        (∀ S, hardInstanceH C ε (-η) C ≤ hardInstanceH C ε (-η) S)) ∧
      (∀ alg : OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V), alg.HasQueryBound id q →
        1 - 2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) ≤
          ((((Finset.univ : Finset V).powersetCard m).filter fun C ↦
            hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0).card : ℝ) /
          (((Finset.univ : Finset V).powersetCard m).card : ℝ) ∧
        ((q : ℝ) ≤ Real.exp (ε ^ 2 * (Fintype.card V : ℝ) / 8) →
          1 - 2 * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ) / 8) ≤
            ((((Finset.univ : Finset V).powersetCard m).filter fun C ↦
              hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0).card : ℝ) /
            (((Finset.univ : Finset V).powersetCard m).card : ℝ)) ∧
        ∃ C ∈ (Finset.univ : Finset V).powersetCard m,
          α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ <
            hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η)))) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (ℙ_alg : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure ℙ_alg]
          (alg : Ω → OracleAlg (Finset V) (fun _ ↦ ℝ) (Finset V)),
        (∀ ω, (alg ω).HasQueryBound id q) →
        (∀ C ∈ (Finset.univ : Finset V).powersetCard m,
          MeasureTheory.Integrable
            (fun ω ↦ hardInstanceH C ε (-η) ((alg ω).run (hardInstanceH C ε (-η)))) ℙ_alg) →
        ∃ C ∈ (Finset.univ : Finset V).powersetCard m,
          α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG V α β η C - δ <
            ∫ ω, hardInstanceH C ε (-η) ((alg ω).run (hardInstanceH C ε (-η))) ∂ℙ_alg) := by
  have hq_le : 2 * ((q : ℝ) + 1) * Real.exp (-ε ^ 2 * (Fintype.card V : ℝ)) ≤ 1 / 2 := by
    simpa only [neg_mul] using hq.elim
      (fun hq1 ↦ exp_query_bound_one_fifth hεd ((Nat.le_floor_iff (by positivity)).mp hq1))
      (fun hq2 ↦ (exp_query_bound_eighth hεd ((Nat.le_floor_iff (Real.exp_pos _).le).mp hq2)).2)
  obtain ⟨η, hη_pos, hinst, hmain⟩ :=
    them_lowerbd_repaired.{u, v} hm hd hε_lo hε_hi hα0 hα1 hβ0 hβ1 hαβ hδ
  obtain ⟨hdet, hrand⟩ := hmain hq_le
  refine ⟨η, hη_pos, fun C hC ↦ let hc := hinst C hC
    ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩,
    fun alg halg ↦ ?_, hrand⟩
  obtain ⟨hprob, _, _, C, hCP, _, hlt⟩ := hdet alg halg
  refine ⟨hprob, fun hq8 ↦ ?_, C, hCP, hlt⟩
  have h8 := (exp_query_bound_eighth hεd hq8).1; rw [← neg_mul] at h8; linarith

/-- Concrete joint-satisfiability witness on `Fin 32` (`m = 16`, `ε = 1 / 3`, `α = 1 / 2`,
`β = 1 / 2`, `δ = 1`, `q = 1`), demonstrating a non-trivial 1-query algorithm witness (`alg1`),
query budget (`1 ≤ ⌊exp (ε² d / 8)⌋₊`), and both deterministic and randomized
`them_lowerbd_exp_queries` conclusions. -/
theorem them_lowerbd_repaired_witness_fin32 :
    let ε : ℝ := 1 / 3
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let δ : ℝ := 1
    let q : ℕ := 1
    let alg1 : OracleAlg (Finset (Fin 32)) (fun _ ↦ ℝ) (Finset (Fin 32)) :=
      OracleAlg.query ({0} : Finset (Fin 32)) fun _ ↦ OracleAlg.pure ∅
    alg1.HasQueryBound id q ∧
    alg1.queries (0 : Finset (Fin 32) → ℝ) = 1 ∧
    ∃ η > 0,
      (∀ C ∈ (Finset.univ : Finset (Fin 32)).powersetCard 16,
        Monotone (hardInstanceF C ε α β η) ∧ IsWeaklyDRSubmodular (hardInstanceF C ε α β η) α ∧
        Monotone (hardInstanceG (Fin 32) α β η) ∧
        IsWeaklyDRModular (hardInstanceG (Fin 32) α β η) α β ∧
        (∀ S, hardInstanceH C ε (-η) C ≤ hardInstanceH C ε (-η) S)) ∧
      (∀ alg : OracleAlg (Finset (Fin 32)) (fun _ ↦ ℝ) (Finset (Fin 32)),
        alg.HasQueryBound id q →
        1 - 2 * Real.exp (-ε ^ 2 * (Fintype.card (Fin 32) : ℝ) / 8) ≤
          ((((Finset.univ : Finset (Fin 32)).powersetCard 16).filter fun C ↦
            hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η))) = 0).card : ℝ) /
          (((Finset.univ : Finset (Fin 32)).powersetCard 16).card : ℝ) ∧
        ∃ C ∈ (Finset.univ : Finset (Fin 32)).powersetCard 16,
          α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG (Fin 32) α β η C - δ <
            hardInstanceH C ε (-η) (alg.run (hardInstanceH C ε (-η)))) ∧
      (∀ (alg : Bool → OracleAlg (Finset (Fin 32)) (fun _ ↦ ℝ) (Finset (Fin 32))),
        (∀ b, (alg b).HasQueryBound id q) →
        ∃ C ∈ (Finset.univ : Finset (Fin 32)).powersetCard 16,
          α⁻¹ * hardInstanceF C ε α β η C - β * hardInstanceG (Fin 32) α β η C - δ <
            ∫ b, hardInstanceH C ε (-η) ((alg b).run (hardInstanceH C ε (-η)))
              ∂(MeasureTheory.Measure.dirac true)) := by
  intro ε α β δ q alg1
  have halg1_qb : alg1.HasQueryBound id q := (OracleAlg.hasQueryBound_iff _ _ _).mpr fun O ↦ by
    simp only [alg1, q, OracleAlg.queries_query, OracleAlg.queries_pure, add_zero, le_rfl]
  have halg1_eq : alg1.queries (0 : Finset (Fin 32) → ℝ) = 1 := by
    simp only [alg1, OracleAlg.queries_query, OracleAlg.queries_pure, add_zero]
  have hd : Fintype.card (Fin 32) = 2 * 16 := by norm_num
  have hq8 : (q : ℝ) ≤ Real.exp (ε ^ 2 * (Fintype.card (Fin 32) : ℝ) / 8) := by
    dsimp only [q]; rw [Nat.cast_one]; exact Real.one_le_exp (by positivity)
  obtain ⟨η, hη_pos, hinst, hdet, hrand⟩ :=
    them_lowerbd_exp_queries.{0, 0} (m := 16) (ε := ε) (α := α) (β := β) (δ := δ)
      (by decide) hd (by rw [hd]; norm_num [ε]) (by norm_num [ε]) (by norm_num [α])
      (by norm_num [α]) (by norm_num [β]) (by norm_num [β]) (by norm_num [α, β])
      (by norm_num [δ]) (by rw [hd]; norm_num [ε])
      (Or.inr <| (Nat.le_floor_iff (Real.exp_pos _).le).mpr hq8)
  exact ⟨halg1_qb, halg1_eq, η, hη_pos, hinst,
    fun alg halg ↦ let ⟨_, hprob8, C, hCP, hlt⟩ := hdet alg halg
      ⟨hprob8 hq8, C, hCP, hlt⟩,
    fun alg halg ↦ hrand (MeasureTheory.Measure.dirac true) alg halg
      fun _ _ ↦ MeasureTheory.integrable_dirac eNorm_lt_top⟩

end RepairedLowerBound

end Papers.arxiv_1905_12145
